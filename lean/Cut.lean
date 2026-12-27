import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Integer truncation for the component count in §2. -/

namespace P30

open Real

/-- The cutoff, computed entirely in natural numbers. -/
def upperCut (N : ℕ) : ℕ := Nat.log 2 N / 6

theorem upperCut_eq_log (N : ℕ) : upperCut N = Nat.log 64 N := by
  simpa only [show (2 : ℕ) ^ 6 = 64 by norm_num, upperCut] using (Nat.log_pow_left 2 6 N).symm

theorem upperCut_pos {N : ℕ} (hN : 512 ≤ N) : 1 ≤ upperCut N := by
  rw [upperCut_eq_log]
  exact Nat.log_pos (by norm_num) (by omega)

theorem upperCut_pow_le_sqrt {N : ℕ} (hN : 512 ≤ N) :
    (8 : ℝ) ^ upperCut N ≤ √(N : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (8 : ℝ) ^ 2 = 64 by norm_num, upperCut_eq_log]
  exact_mod_cast Nat.pow_log_le_self 64 (show N ≠ 0 by omega)

/-- The successor cutoff is strictly above the real logarithmic threshold. -/
theorem upperCut_log_lt {N : ℕ} (hN : 512 ≤ N) :
    log N < 6 * log 2 * ((upperCut N : ℝ) + 1) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : (N : ℝ) < (64 : ℝ) ^ (upperCut N + 1) := by
    rw [upperCut_eq_log]
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 64 by norm_num) N
  have hb : log 64 = 6 * log 2 := by
    simpa only [show (2 : ℝ) ^ 6 = 64 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 6
  have h := Real.log_lt_log hn hp
  rw [Real.log_pow, hb, Nat.cast_add, Nat.cast_one, mul_comm] at h
  exact h

/-- Insert the cutoff in the short/long component estimate. -/
theorem upperCut_count {N a : ℕ} (hN : 512 ≤ N)
    (ha : (a : ℝ) ≤ (8 : ℝ) ^ upperCut N + N / ((upperCut N : ℝ) + 1)) :
    (a : ℝ) ≤ √(N : ℝ) + 6 * log 2 * N / log N := by
  have hl := Real.log_pos (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega))
  refine ha.trans (add_le_add (upperCut_pow_le_sqrt hN) ?_)
  apply (div_le_div_iff₀ (by positivity) hl).mpr
  calc
    _ ≤ (N : ℝ) * (6 * log 2 * ((upperCut N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (upperCut_log_lt hN).le (by positivity)
    _ = _ := by ring

end P30
