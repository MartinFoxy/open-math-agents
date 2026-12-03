import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1
import Mathlib

/-!
No even almost perfect number `2^a p² q²`: the equation
`1 + (A-1)(p²+p+1)(q²+q+1) = A p² q²` has no integer solutions with `1 ≤ A < p < q`
(primality of `p, q` and `A` being a power of two are not used).

Proof. Put `e = A p² - (p² - (A-1)p - (A-1)) q` and `c = A(p+q-1) - pq + 1`. The equation gives
the polynomial identities
* `e (q+1) = (p+1)(p-A)`, so `e ≥ 1`;
* `e (q²+q+1) + q = A p²`, so `(q+1)² ≤ A p² < A (p+1)²`;
* `c ((p+1)(q+1)+1) = (p+1)² + (q+1)² - 3A`, so `c ≥ 2` and `(c-1)(p+1) < q+1`,
  hence `(c-1)² < A`;
* `(p+q-1) (p+q+3 - (c+2)A - c) = 3A - (c-1)² - 2`.
The right side of the last identity is positive, so the second factor `z` is `≥ 1`; then
`p+q-1 ≤ 3A - 2`, while `z ≥ 1` and `c ≥ 2` give `p+q-1 ≥ 4A - 1`. Contradiction.
-/

namespace OMA.A215926H1

/-- Integer core: no solutions with `1 ≤ A < p < q` (primality is not needed). -/
theorem core (A p q : ℤ) (hA : 1 ≤ A) (hp : A < p) (hpq : p < q)
    (h : 1 + (A - 1) * ((p ^ 2 + p + 1) * (q ^ 2 + q + 1)) = A * (p ^ 2 * q ^ 2)) : False := by
  -- `e = A p² - D q` with `D = p² - (A-1)p - (A-1)`
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = A * p ^ 2 - (p ^ 2 - (A - 1) * p - (A - 1)) * q := ⟨_, rfl⟩
  have I1 : e * (q + 1) = (p + 1) * (p - A) := by rw [he]; linear_combination h
  have I2 : e * (q ^ 2 + q + 1) + q = A * p ^ 2 := by rw [he]; linear_combination q * h
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have he1 : 1 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : e * (q + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h2 : 0 < (p + 1) * (p - A) := mul_pos (by linarith) (by linarith)
    linarith
  -- `q² < A p²`
  have hqq : q ^ 2 + 2 * q + 1 ≤ A * p ^ 2 := by
    have : 1 * (q ^ 2 + q + 1) ≤ e * (q ^ 2 + q + 1) :=
      mul_le_mul_of_nonneg_right he1 (by positivity)
    linarith
  -- `Q² < A P²`
  have hQP : (q + 1) ^ 2 < A * (p + 1) ^ 2 := by
    have : 0 < A * (2 * p + 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = A * (p + q - 1) - p * q + 1 := ⟨_, rfl⟩
  have I3 : c * ((p + 1) * (q + 1) + 1) = (p + 1) ^ 2 + (q + 1) ^ 2 - 3 * A := by
    rw [hc]; linear_combination h
  have I4 : (p + q - 1) * (p + q + 3 - (c + 2) * A - c) = 3 * A - (c - 1) ^ 2 - 2 := by
    rw [hc]; linear_combination -h
  have hPQ : 0 < (p + 1) * (q + 1) := by positivity
  have hc2 : 2 ≤ c := by
    by_contra hcc
    push Not at hcc
    have h1 : c * ((p + 1) * (q + 1) + 1) ≤ 1 * ((p + 1) * (q + 1) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 := mul_pos (show (0:ℤ) < p - A by linarith) (show (0:ℤ) < q - A by linarith)
    have h3 := mul_nonneg (show (0:ℤ) ≤ A by linarith) (show (0:ℤ) ≤ p + q - 2 * A - 3 by linarith)
    have h4 := mul_nonneg (show (0:ℤ) ≤ A by linarith) (show (0:ℤ) ≤ A by linarith)
    nlinarith [sq_nonneg (q - p)]
  have hcA : (c - 1) ^ 2 < A := by
    have h1 : (c - 1) * ((p + 1) * (q + 1)) < (q + 1) ^ 2 := by
      have := mul_pos (show (0:ℤ) < p + 1 by linarith) (show (0:ℤ) < q - p by linarith)
      nlinarith
    have h2 : (c - 1) * (p + 1) < q + 1 := by
      by_contra hcc
      push Not at hcc
      have := mul_le_mul_of_nonneg_right hcc (show (0:ℤ) ≤ q + 1 by linarith)
      nlinarith
    have h3 : ((c - 1) * (p + 1)) ^ 2 < (q + 1) ^ 2 :=
      pow_lt_pow_left₀ h2 (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have h4 : (c - 1) ^ 2 * (p + 1) ^ 2 < A * (p + 1) ^ 2 := by
      have : (c - 1) ^ 2 * (p + 1) ^ 2 = ((c - 1) * (p + 1)) ^ 2 := by ring
      linarith
    exact lt_of_mul_lt_mul_right h4 (by positivity)
  have hz : 1 ≤ p + q + 3 - (c + 2) * A - c := by
    by_contra hcc
    push Not at hcc
    have : (p + q - 1) * (p + q + 3 - (c + 2) * A - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have h5 : (p + q - 1) * 1 ≤ (p + q - 1) * (p + q + 3 - (c + 2) * A - c) :=
    mul_le_mul_of_nonneg_left hz (by linarith)
  have h6 : 2 * A ≤ c * A := mul_le_mul_of_nonneg_right hc2 (by linarith)
  nlinarith [sq_nonneg (c - 1)]

end OMA.A215926H1

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1.H1 := by
  intro a p q _ _ _ hAp hpq h
  have hA1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hZ := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast [Nat.cast_sub hA1] at hZ
  exact OMA.A215926H1.core ((2 : ℤ) ^ (a + 1)) p q (by exact_mod_cast hA1) (by exact_mod_cast hAp)
    (by exact_mod_cast hpq) hZ

