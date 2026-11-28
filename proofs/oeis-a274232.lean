import OMAStatements.S_oeis_a274232
import Mathlib

namespace OMA.A274232Proof

open Finset

/-- The partial double sum, cut off at `c < K`. -/
def F (N K : ℕ) : ℕ := ∑ c ∈ range K, ∑ _b ∈ Icc c ((N - c) / 2), 1

lemma a_eq (n : ℕ) : OMA.S_oeis_a274232.a n = F (2 ^ n) (2 ^ n / 3 + 1) := rfl

lemma F_succ (N K : ℕ) : F N (K + 1) = F N K + ((N - K) / 2 + 1 - K) := by
  unfold F
  rw [sum_range_succ]
  simp

lemma F_even (M : ℕ) : ∀ J : ℕ, 3 * J ≤ M + 2 →
    (F (2 * M) (2 * J) : ℤ) = 2 * J * M - 3 * J * (J - 1) := by
  intro J
  induction J with
  | zero => intro _; simp [F]
  | succ j ih =>
    intro h
    have ih' := ih (by omega)
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e, F_succ, F_succ]
    have h1 : (2 * M - 2 * j) / 2 + 1 - 2 * j = M - 3 * j + 1 := by omega
    have h2 : (2 * M - (2 * j + 1)) / 2 + 1 - (2 * j + 1) = M - 3 * j - 1 := by omega
    rw [h1, h2]
    have h3 : ((M - 3 * j + 1 : ℕ) : ℤ) = (M : ℤ) - 3 * j + 1 := by omega
    have h4 : ((M - 3 * j - 1 : ℕ) : ℤ) = (M : ℤ) - 3 * j - 1 := by omega
    push_cast [h3, h4] at ih' ⊢
    linear_combination ih'

lemma pow_mod (n : ℕ) : ∃ q : ℕ, 2 ^ (n + 1) = 6 * q + 2 ∨ 2 ^ (n + 1) = 6 * q + 4 := by
  induction n with
  | zero => exact ⟨0, Or.inl (by norm_num)⟩
  | succ k ih =>
    obtain ⟨q, h | h⟩ := ih
    · exact ⟨2 * q, Or.inr (by rw [pow_succ, h]; ring)⟩
    · exact ⟨2 * q + 1, Or.inl (by rw [pow_succ, h]; ring)⟩

lemma closed (n : ℕ) :
    12 * (OMA.S_oeis_a274232.a (n + 1) : ℤ) = 8 + 6 * 2 ^ (n + 1) + (2 ^ (n + 1)) ^ 2 := by
  obtain ⟨q, h | h⟩ := pow_mod n
  · have hN : ((2 : ℤ) ^ (n + 1)) = 6 * q + 2 := by exact_mod_cast h
    rw [a_eq, h, hN]
    have e1 : (6 * q + 2) / 3 + 1 = 2 * q + 1 := by omega
    have e2 : 6 * q + 2 = 2 * (3 * q + 1) := by ring
    rw [e1, F_succ]
    have e3 : (6 * q + 2 - 2 * q) / 2 + 1 - 2 * q = 2 := by omega
    rw [e3, e2]
    have hF := F_even (3 * q + 1) q (by omega)
    push_cast at hF ⊢
    rw [hF]
    ring
  · have hN : ((2 : ℤ) ^ (n + 1)) = 6 * q + 4 := by exact_mod_cast h
    rw [a_eq, h, hN]
    have e1 : (6 * q + 4) / 3 + 1 = 2 * (q + 1) := by omega
    have e2 : 6 * q + 4 = 2 * (3 * q + 2) := by ring
    rw [e1, e2]
    have hF := F_even (3 * q + 2) (q + 1) (by omega)
    push_cast at hF ⊢
    rw [hF]
    ring

end OMA.A274232Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a274232.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := OMA.A274232Proof.closed m
    have e : (4 : ℤ) ^ (m + 1) = (2 ^ (m + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h' : (12 * (OMA.S_oeis_a274232.a (m + 1) : ℤ)) = 8 + 3 * 2 ^ (m + 1 + 1) + 4 ^ (m + 1) := by
      rw [h, e]; ring
    exact_mod_cast h'
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    rw [e1, e2, e3]
    have h4 := OMA.A274232Proof.closed (m + 3)
    have h3 := OMA.A274232Proof.closed (m + 2)
    have h2 := OMA.A274232Proof.closed (m + 1)
    have h1 := OMA.A274232Proof.closed m
    have p4 : (2 : ℤ) ^ (m + 3 + 1) = 8 * 2 ^ (m + 1) := by ring
    have p3 : (2 : ℤ) ^ (m + 2 + 1) = 4 * 2 ^ (m + 1) := by ring
    have p2 : (2 : ℤ) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    rw [p4] at h4; rw [p3] at h3; rw [p2] at h2
    have key : 12 * ((OMA.S_oeis_a274232.a (m + 4) : ℤ)
        - (7 * OMA.S_oeis_a274232.a (m + 3) - 14 * OMA.S_oeis_a274232.a (m + 2)
          + 8 * OMA.S_oeis_a274232.a (m + 1))) = 0 := by
      linear_combination h4 - 7 * h3 + 14 * h2 - 8 * h1
    have key2 := (mul_eq_zero.mp key).resolve_left (by norm_num)
    linarith
