import G29Limits
import G29Boundary

open G29Limits P30 Filter Real Set Topology

#print P30.gap
#check P30.explicit_bound
#print axioms P30.explicit_bound
#check P30.logarithmic_correction
#print axioms P30.logarithmic_correction
#check P30.upperExpShift
#print axioms P30.upperExpShift
#check P30.upperComponentError
#print axioms P30.upperComponentError
#check P30.G29.one_missing_mark
#print axioms P30.G29.one_missing_mark

#check G29Limits.gap_pos
#print axioms G29Limits.gap_pos
#check G29Limits.gap_eventually_pos
#print axioms G29Limits.gap_eventually_pos
#check G29Limits.gap_tendsto
#print axioms G29Limits.gap_tendsto
#check G29Limits.normalized_tendsto
#print axioms G29Limits.normalized_tendsto
#check G29Limits.exp_deriv_le_one
#print axioms G29Limits.exp_deriv_le_one
#check G29Limits.slope
#print axioms G29Limits.slope
#check G29Limits.variation
#print axioms G29Limits.variation
#check G29Limits.sharp
#print axioms G29Limits.sharp
#check G29Limits.substitution
#print axioms G29Limits.substitution
#check G29Limits.error_endpoints
#print axioms G29Limits.error_endpoints

example : Tendsto (fun N : ℕ ↦ (M (N+2) : ℝ) / (N : ℝ)^(N-1) - exp (-2))
    atTop (𝓝 0) := gap_tendsto

example (n : ℕ) (h : 514 ≤ n) :
    exp (-2) < (M n : ℝ) / ((n-2 : ℕ) : ℝ)^(n-3) := by
  have g := sub_pos.mp (show 0 < (M (n-2+2) : ℝ) / ((n-2 : ℕ) : ℝ)^(n-2-1) - exp (-2)
    from gap_pos (n-2) (by omega))
  rwa [show n-2+2 = n by omega, show n-2-1 = n-3 by omega] at g

-- The peak precludes any strictly smaller global bound.
example {c : ℝ} (hc : c < 2 / exp 1) :
    ¬ ∀ x : ℝ, 0 < x → log x / √x ≤ c := by
  intro h
  exact hc.not_ge (((sharp (exp_pos 2)).2.mpr rfl).symm.trans_le (h _ (exp_pos 2)))

-- Both a strict bound at zero and an extension to positive inputs fail.
example : deriv exp 0 = 1 ∧ ∀ t : ℝ, 0 < t → 1 < deriv exp t := by
  rw [Real.deriv_exp, exp_zero]
  exact ⟨rfl, fun _ h ↦ one_lt_exp_iff.mpr h⟩

-- Neither weak sign follows uniformly from the given interval.
example (N : ℕ) (h : 512 ≤ N) :
    let f := fun δ : ℝ ↦ 4 / (N : ℝ) + log (1 - 1 / (N : ℝ)) - δ
    ¬ ((∀ δ ∈ Icc 0 (12 / (N : ℝ)), 0 ≤ f δ) ∨
      (∀ δ ∈ Icc 0 (12 / (N : ℝ)), f δ ≤ 0)) := by
  have hi : 0 ≤ 12 / (N : ℝ) := by positivity
  dsimp only
  rintro (hp | hn)
  · exact (error_endpoints h).2.not_ge (hp _ (right_mem_Icc.mpr hi))
  · exact (error_endpoints h).1.not_ge (hn _ (left_mem_Icc.mpr hi))
