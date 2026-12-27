import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Analytic estimates for the upper bound in §2. -/

namespace P30

open Real

/-- Apply the logarithm tangent inequality at scale two. -/
theorem upperLogSqrt {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have hr := Real.sqrt_pos.mpr hx
  have h := log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
  rw [log_div hr.ne' (by norm_num), log_sqrt hx.le] at h
  linarith only [h, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The tangent inequality for exp at the larger argument yields the error bound. -/
theorem upperExpShift {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    exp (-2 + t) ≤ exp (-2) + t := by
  have he := exp_le_one_iff.mpr (show -2 + t ≤ 0 by linarith)
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos (-2 + t)).le
  rw [← exp_add, add_neg_cancel_right] at h
  linarith only [h, mul_le_of_le_one_left ht he]

/-- Convert the bound on the number of tree components to the normalized error. -/
theorem upperComponentError {x a : ℝ} (hx : 1 < x)
    (ha : a ≤ √x + 6 * log 2 * x / log x) : 2 * a / x ≤ 14 / log x := by
  have hx' : 0 < x := lt_trans zero_lt_one hx
  have hl := log_pos hx
  have hs : √x * log x ≤ x := by
    calc
      _ ≤ √x * √x := mul_le_mul_of_nonneg_left (upperLogSqrt hx') (sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx'.le
  have h₂ : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h := mul_le_mul_of_nonneg_right ha hl.le
  rw [add_mul, div_mul_cancel₀ _ hl.ne'] at h
  apply (div_le_div_iff₀ hx' hl).mpr
  linarith only [h, hs, mul_le_mul_of_nonneg_right h₂ hx'.le]

/-- The analytic part of the upper bound after the spectral identity (3) and the
tree component count. Zero factors are allowed. -/
theorem upperProduct {N a m s : ℕ} (lam : Fin (N - 1) → ℝ) (hN : 512 ≤ N)
    (ha : a ≤ N) (hcount : (a : ℝ) ≤ √(N : ℝ) + 6 * log 2 * N / log N)
    (hm : N - a ≤ m) (_hlo : ∀ i, 0 ≤ lam i) (hhi : ∀ i, lam i ≤ N)
    (hsum : ∑ i, lam i = 2 * (m : ℝ)) (hs : s ≤ N) :
    (s : ℝ) / N * ∏ i, (1 - lam i / N) ≤ exp (-2) + 14 / log N := by
  have h1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn := lt_trans zero_lt_one h1
  have hfac (i) : 0 ≤ 1 - lam i / N :=
    sub_nonneg.mpr ((div_le_one hn).mpr (hhi i))
  have hmass : (N : ℝ) ≤ m + (a : ℝ) := by exact_mod_cast Nat.sub_le_iff_le_add.mp hm
  have hstep : 2 * (a : ℝ) / N ≤ 2 := by
    apply (div_le_iff₀ hn).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by norm_num)
  calc
    _ ≤ ∏ i, (1 - lam i / N) :=
      mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ hfac i)
        ((div_le_one hn).mpr (by exact_mod_cast hs))
    _ ≤ ∏ i, exp (-(lam i / N)) := by
      apply Finset.prod_le_prod (fun i _ ↦ hfac i)
      intro i _
      rw [sub_eq_neg_add]
      exact add_one_le_exp _
    _ = exp (-(2 * (m : ℝ) / N)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum]
    _ ≤ exp (-2 + 2 * (a : ℝ) / N) := by
      apply Real.exp_le_exp.mpr
      rw [← neg_div, ← sub_le_iff_le_add, div_sub_div_same]
      apply (div_le_iff₀ hn).mpr
      linarith only [hmass]
    _ ≤ exp (-2) + 2 * (a : ℝ) / N := upperExpShift (by positivity) hstep
    _ ≤ exp (-2) + 14 / log N := add_le_add_right (upperComponentError h1 hcount) _

end P30
