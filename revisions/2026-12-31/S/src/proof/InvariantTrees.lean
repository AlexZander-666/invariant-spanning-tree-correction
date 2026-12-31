import TargetSemantics
import Assembly
import ComponentBound
import SpectrumLower

/-! The original existence question and the uniform bound for every N ≥ 512. -/
namespace P30

theorem all_components : ComponentBound := by
  intro N _ F _ c h
  exact Coloured.component_bound F c h

theorem explicit_bound (N : ℕ) (hN : 512 ≤ N) :
    Real.exp (-2) / (8 * Real.log N) ≤
      (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - Real.exp (-2) ∧
    (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - Real.exp (-2) ≤ 14 / Real.log N :=
  from_components all_components N hN

theorem logarithmic_correction :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c / Real.log N ≤ (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - Real.exp (-2) ∧
      (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - Real.exp (-2) ≤ C / Real.log N :=
  answer_of_explicit explicit_bound

end P30
