import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4
import Mathlib
/-! Both halves are Kummer's theorem via Mathlib's `Nat.factorization_choose'` (the exponent of `p` in
`C(2n,n)` is the number of `i ≥ 1` with `p^i ≤ 2 (n % p^i)`).
(1) `(2m+1) p^j ≤ 2n < (2m+2) p^j` forces `p^j ≤ 2 (n % p^j)`, a carry at position `j`.
(2) If `2n < p^2` only `i = 1` can carry; `p ∣ n.descFactorial (k+1)` gives `n % p ≤ k` (the reduction's
own lemma `prime_dvd_descFactorial_iff_mod_le`), and `2k < p` then rules that carry out. -/

open Finset

namespace E396aux

theorem fact_cb {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Ico 1 b).filter fun i => p ^ i ≤ 2 * (n % p ^ i)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [two_mul]

theorem fact_cb_small {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (h : 2 * n < p ^ 2) :
    (Nat.centralBinom n).factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
  have hb : Nat.log p (n + n) < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  rw [fact_cb hp hb]
  have : Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [this, Finset.filter_singleton]
  simp only [pow_one]
  split_ifs <;> simp

theorem dvd_cb_of_carry {p n j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    fact_cb hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, h⟩⟩

end E396aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4.H1 := by
  refine ⟨?_, ?_⟩
  · intro n p j m hp hj h1 h2
    apply E396aux.dvd_cb_of_carry hp hj
    by_contra hc
    push Not at hc
    have hq : 0 < p ^ j := pow_pos hp.pos j
    have hdm := Nat.div_add_mod n (p ^ j)
    generalize p ^ j = q at *
    generalize n / q = d at *
    generalize n % q = r at *
    subst hdm
    rcases Nat.lt_or_ge m d with hmd | hmd
    · have : (2 * m + 2) * q ≤ (2 * d) * q := Nat.mul_le_mul_right q (by omega)
      nlinarith
    · have : (2 * d) * q ≤ (2 * m) * q := Nat.mul_le_mul_right q (by omega)
      nlinarith
  · intro k n p hp hk hkn hd h2 hdvd
    have hle : n % p ≤ k := (OMA.R_Erdos396_erdos_396_R2_H2_R4.prime_dvd_descFactorial_iff_mod_le hp (by omega) hkn).1 hd
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp at hdvd
      have := hp.two_le
      omega
    · rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
        E396aux.fact_cb_small hp hn h2] at hdvd
      split_ifs at hdvd with h
      · omega
      · omega
