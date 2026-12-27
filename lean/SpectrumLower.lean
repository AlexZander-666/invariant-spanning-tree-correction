import Lower
import Spectrum

/-! Combining the graph spectrum with the analytic lower estimate in §3. -/

namespace P30

open Real

/-- Normalized determinant bound for the constructed complement of the fixed graph. -/
theorem lap_shift_lower {N b q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 512 ≤ N) (hb : 1 ≤ b) (h14 : 14 * b ≤ N)
    (hlog : (b : ℝ) ≤ 8 * log N) (hq : (N : ℝ) / b - 1 ≤ q)
    (hd : G.maxDegree ≤ 3) (he : G.edgeFinset.card + q = N) :
    exp (-2) + exp (-2) / (8 * log N) ≤
      (Matrix.scalar (Fin N) (N : ℝ) - G.lapMatrix ℝ).det / (N : ℝ) ^ N := by
  have hp : 0 < N := by omega
  obtain ⟨μ, hμ, h6, hs, hprod⟩ := exists_reduced_lapEigen G hp
  have he' : (G.edgeFinset.card : ℝ) = (N : ℝ) - q := by
    apply eq_sub_of_add_eq
    exact_mod_cast he
  rw [he'] at hs
  rw [lap_shift_normalized G hp, hprod (fun x ↦ 1 - x / N), zero_div, sub_zero, one_mul]
  exact lower_product hN hb h14 hlog hq μ hμ (h6 hd) hs

end P30
