import OMAStatements.S_oeis_a173951
import Mathlib

namespace OMA.A173951Proof

lemma rep (k : ℕ) : Nat.ofDigits 3 (List.replicate k 2) + 1 = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

lemma b_closed (n : ℕ) : OMA.S_oeis_a173951.b n + 4 = 4 * 9 ^ n := by
  induction n with
  | zero => simp [OMA.S_oeis_a173951.b]
  | succ k ih =>
    simp only [OMA.S_oeis_a173951.b]
    rw [pow_succ]
    omega

/-- Base-3 digits (least significant first) of `b (m+1)`. -/
def L (m : ℕ) : List ℕ := 2 :: 1 :: (List.replicate (2 * m) 2 ++ [0, 1])

lemma nine_pow (m : ℕ) : (3 : ℕ) ^ (2 * m) = 9 ^ m := by
  rw [pow_mul]; norm_num

lemma ofDigits_L (m : ℕ) : Nat.ofDigits 3 (L m) = OMA.S_oeis_a173951.b (m + 1) := by
  have h1 := rep (2 * m)
  have h2 := b_closed (m + 1)
  rw [nine_pow] at h1
  rw [pow_succ] at h2
  simp only [L, Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate, nine_pow,
    Nat.ofDigits_nil]
  omega

lemma rev_L (m : ℕ) : (L m).reverse = 1 :: 0 :: (List.replicate (2 * m) 2 ++ [1, 2]) := by
  simp [L]

lemma ofDigits_rev (m : ℕ) :
    Nat.ofDigits 3 (L m).reverse = 2 * OMA.S_oeis_a173951.b (m + 1) := by
  have h1 := rep (2 * m)
  have h2 := b_closed (m + 1)
  rw [nine_pow] at h1
  rw [pow_succ] at h2
  rw [rev_L]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate, nine_pow,
    Nat.ofDigits_nil]
  omega

lemma digits_b (m : ℕ) : Nat.digits 3 (OMA.S_oeis_a173951.b (m + 1)) = L m := by
  rw [← ofDigits_L]
  apply Nat.digits_ofDigits 3 (by norm_num)
  · intro l hl
    simp [L] at hl
    omega
  · intro h
    simp [L]

end OMA.A173951Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a173951.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have := OMA.A173951Proof.b_closed (m + 1)
    have h9 : 9 ≤ 9 ^ (m + 1) := by
      calc 9 = 9 ^ 1 := by norm_num
        _ ≤ 9 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rw [OMA.A173951Proof.digits_b, OMA.A173951Proof.ofDigits_rev]
