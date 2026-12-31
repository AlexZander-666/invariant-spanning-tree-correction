import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Arithmetic and analytic comparison for the orbit counts in §4. -/

namespace P30

open Real

/-- A bound on the encoding count for fixed vertices and nontrivial orbits.
For zero or one fixed vertex the truncated exponent is zero. -/
theorem orbit_power_le {n f h : ℕ} (hn : 514 ≤ n) (hf : f ≤ n - 3)
    (hh : 2 * h ≤ n - f) :
    f ^ (f - 2) * n ^ h ≤ n ^ (n - 4) := by
  calc
    _ ≤ n ^ (f - 2) * n ^ h :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = n ^ (f - 2 + h) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- When there is no fixed vertex, the center edge has at most h choices. -/
theorem center_power_le {n h : ℕ} (hn : 514 ≤ n) (hh : 2 * h ≤ n) :
    h * n ^ (h - 1) ≤ n ^ (n - 4) := by
  calc
    _ ≤ n * n ^ (h - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ (h - 1 + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- The normalized count of all other actions is strictly below the leading term. -/
theorem other_action_lt {N : ℕ} (hN : 512 ≤ N) :
    ((N : ℝ) + 2) ^ (N - 2) / (N : ℝ) ^ (N - 1) < exp (-2) := by
  have hn : (512 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have h₂ : 0 ≤ 2 / (N : ℝ) := by positivity
  have h₄ : exp 4 < (N : ℝ) := by
    calc
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ < _ := by norm_num; linarith
  have hpow : (1 + 2 / (N : ℝ)) ^ (N - 2) ≤ exp 2 := by
    calc
      _ ≤ exp (2 / (N : ℝ)) ^ (N - 2) := by
        apply pow_le_pow_left₀ (by linarith)
        rw [add_comm]
        exact add_one_le_exp _
      _ = exp (↑(N - 2) * (2 / (N : ℝ))) := (exp_nat_mul _ _).symm
      _ ≤ exp ((N : ℝ) * (2 / (N : ℝ))) := exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) h₂)
      _ = exp 2 := by rw [mul_div_cancel₀ _ hp.ne']
  calc
    _ = (1 + 2 / (N : ℝ)) ^ (N - 2) / N := by
      have h : N - 1 = (N - 2) + 1 := by omega
      rw [h, pow_succ, div_mul_eq_div_div, ← div_pow, add_div, div_self hp.ne']
    _ ≤ exp 2 / N := div_le_div_of_nonneg_right hpow hp.le
    _ < exp (-2) := by
      rw [div_lt_iff₀ hp, ← div_lt_iff₀' (exp_pos _), ← exp_sub]
      norm_num
      exact h₄

end P30
