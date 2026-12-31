import InvariantTrees
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace G29Limits
open P30 Filter Real Set Topology

theorem gap_pos (N : ℕ) (hN : 512 ≤ N) : 0 < gap N := by
  have hl := log_pos (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega))
  exact lt_of_lt_of_le (div_pos (exp_pos _) (mul_pos (by norm_num) hl)) (explicit_bound N hN).1

theorem gap_eventually_pos : ∀ᶠ N in atTop, 0 < gap N :=
  (eventually_ge_atTop 512).mono gap_pos

theorem gap_tendsto : Tendsto gap atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ ↦ log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := (14 : ℝ)) hl)
    (gap_eventually_pos.mono fun _ h ↦ h.le) ?_
  exact (eventually_ge_atTop 512).mono fun N h ↦ (explicit_bound N h).2

theorem normalized_tendsto :
    Tendsto (fun N : ℕ ↦ (M (N + 2) : ℝ) / (N : ℝ) ^ (N - 1)) atTop (𝓝 (exp (-2))) := by
  simpa only [gap, sub_add_cancel, zero_add] using gap_tendsto.add_const (exp (-2))

theorem exp_deriv_le_one {t : ℝ} (ht : t ∈ Icc (-2) 0) : deriv exp t ≤ 1 := by
  rw [Real.deriv_exp]
  exact exp_le_one_iff.mpr ht.2

theorem slope {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ log y / √y) ((2 - log x) / (2 * x * √x)) x := by
  have hs := sqrt_pos.mpr hx
  convert! (hasDerivAt_log hx.ne').div (hasDerivAt_sqrt hx.ne') hs.ne' using 1
  field_simp
  rw [sq_sqrt hx.le]
  ring

theorem variation :
    StrictMonoOn (fun x : ℝ ↦ log x / √x) (Ioc 0 (exp 2)) ∧
    StrictAntiOn (fun x : ℝ ↦ log x / √x) (Ici (exp 2)) := by
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ioc ..)
      (fun x hx ↦ (slope hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    have h : 0 < x ∧ x < exp 2 := by simpa using hx
    rw [(slope h.1).deriv]
    exact div_pos (sub_pos.mpr ((log_lt_iff_lt_exp h.1).mpr h.2))
      (mul_pos (mul_pos (by norm_num) h.1) (sqrt_pos.mpr h.1))
  · refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x hx ↦ (slope ((exp_pos _).trans_le hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    have h : exp 2 < x := by simpa using hx
    have hp := (exp_pos _).trans h
    rw [(slope hp).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr ((lt_log_iff_exp_lt hp).mpr h))
      (by positivity)

theorem sharp {x : ℝ} (hx : 0 < x) :
    log x / √x ≤ 2 / exp 1 ∧ (log x / √x = 2 / exp 1 ↔ x = exp 2) := by
  have atPeak : log (exp 2) / √(exp 2) = 2 / exp 1 := by
    rw [log_exp, show √(exp 2) = exp 1 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, sqrt_mul_self (exp_pos _).le]]
  rcases lt_trichotomy x (exp 2) with h | h | h
  · have lt := (variation.1 ⟨hx,h.le⟩ ⟨exp_pos _,le_rfl⟩ h).trans_eq atPeak
    exact ⟨lt.le, iff_of_false lt.ne h.ne⟩
  · subst x
    exact ⟨atPeak.le, iff_of_true atPeak rfl⟩
  · have lt := (variation.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h).trans_eq atPeak
    exact ⟨lt.le, iff_of_false lt.ne h.ne'⟩

/-- The intermediate scalar comparisons in the displayed substitution. -/
theorem substitution {x a : ℝ} (hx : 1 < x)
    (ha : a ≤ √x + 6 * log 2 * x / log x) :
    2 * a / x ≤ 2 / √x + 12 * log 2 / log x ∧
    2 / √x + 12 * log 2 / log x ≤ (2 + 12 * log 2) / log x ∧
    (2 + 12 * log 2) / log x ≤ 14 / log x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have hs := sqrt_pos.mpr hp
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * (√x + 6 * log 2 * x / log x) / x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hp.le
      _ = _ := by
        field_simp
        nlinarith only [congrArg (fun y ↦ y * log x) (sq_sqrt hp.le)]
  · rw [add_div]
    exact add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hl (upperLogSqrt hp)) _
  · exact div_le_div_of_nonneg_right
      (by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]) hl.le

/-- Signs at the two ends of the scalar error interval only. -/
theorem error_endpoints {N : ℕ} (hN : 512 ≤ N) :
    let f := fun δ : ℝ ↦ 4 / (N : ℝ) + log (1 - 1 / (N : ℝ)) - δ
    0 < f 0 ∧ f (12 / N) < 0 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hp : (0 : ℝ) < N := by linarith
  have hu : 0 < 1 / (N : ℝ) := by positivity
  have hh : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
  have lo := lower_log_factor hu.le hh
  have hi := log_le_sub_one_of_pos (show 0 < 1 - 1 / (N : ℝ) by linarith)
  dsimp only
  rw [show 4 / (N : ℝ) = 4 * (1 / N : ℝ) by ring, show 12 / (N : ℝ) = 12 * (1 / N : ℝ) by ring]
  constructor
  · linarith only [lo, hu, mul_le_mul_of_nonneg_left hh hu.le]
  · linarith only [hi, hu]

end G29Limits
