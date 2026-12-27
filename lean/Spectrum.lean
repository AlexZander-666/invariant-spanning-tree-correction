import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! The Laplacian spectrum of the old vertices in §3, with multiplicities. -/

namespace P30

open Matrix Finset

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- All N real Laplacian eigenvalues, indexed using the Hermitian spectral theorem. -/
noncomputable def lapEigen (i : Fin N) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues i

/-- A maximum-coordinate estimate for any nonzero Laplacian eigenvector. -/
theorem lap_eigenvector_le_six (hd : G.maxDegree ≤ 3) {x : Fin N → ℝ} (hx : x ≠ 0)
    {z : ℝ} (he : G.lapMatrix ℝ *ᵥ x = z • x) : z ≤ 6 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨v, _, hv⟩ := univ.exists_max_image (fun i ↦ |x i|) ⟨j, mem_univ j⟩
  have hv' : 0 < |x v| := lt_of_lt_of_le (abs_pos.mpr hj) (hv j (mem_univ _))
  have hsum : |∑ u ∈ G.neighborFinset v, x u| ≤ G.degree v * |x v| := by
    apply (abs_sum_le_sum_abs x _).trans
    simpa only [SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] using
      (G.neighborFinset v).sum_le_card_nsmul (fun i ↦ |x i|) |x v|
        (fun i _ ↦ hv i (mem_univ _))
  have hvEq := congrFun he v
  rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hvEq
  have hd' : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast (G.degree_le_maxDegree v).trans hd
  apply le_of_mul_le_mul_right _ hv'
  calc
    _ ≤ |z| * |x v| := mul_le_mul_of_nonneg_right (le_abs_self _) hv'.le
    _ = |G.degree v * x v - ∑ u ∈ G.neighborFinset v, x u| := by rw [hvEq, abs_mul]
    _ ≤ |G.degree v * x v| + |∑ u ∈ G.neighborFinset v, x u| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      linarith [mul_le_mul_of_nonneg_right hd' hv'.le]

/-- Nonnegativity holds without a maximum-degree bound. -/
theorem lapEigen_nonneg (i : Fin N) : 0 ≤ lapEigen G i :=
  (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i

/-- Maximum degree three implies that every Laplacian eigenvalue is at most six. -/
theorem lapEigen_le_six (hd : G.maxDegree ≤ 3) (i : Fin N) : lapEigen G i ≤ 6 := by
  have h := G.isHermitian_lapMatrix ℝ
  exact lap_eigenvector_le_six G hd
    ((WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i))
    (h.mulVec_eigenvectorBasis i)

/-- The trace counts every edge twice. -/
theorem lap_trace : (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
  have h : (G.lapMatrix ℝ).trace = ∑ i, (G.degree i : ℝ) := by
    simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  rw [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The sum counts each eigenvalue with its multiplicity. -/
theorem lapEigen_sum : ∑ i, lapEigen G i = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← lap_trace G, (G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues]
  simp [lapEigen]

/-- The shifted determinant contains one factor per eigenvalue. -/
theorem lap_shift_det (t : ℝ) :
    (Matrix.scalar (Fin N) t - G.lapMatrix ℝ).det = ∏ i, (t - lapEigen G i) := by
  rw [← Matrix.eval_charpoly, (G.isHermitian_lapMatrix ℝ).charpoly_eq, Polynomial.eval_prod]
  simp [lapEigen]

/-- Divide the shifted determinant by N to the power N. -/
theorem lap_shift_normalized (hN : 0 < N) :
    (Matrix.scalar (Fin N) (N : ℝ) - G.lapMatrix ℝ).det / (N : ℝ) ^ N =
      ∏ i, (1 - lapEigen G i / N) := by
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [lap_shift_det]
  simp_rw [show ∀ i, 1 - lapEigen G i / N = ((N : ℝ) - lapEigen G i) / N from
    fun i ↦ by rw [sub_div, div_self hp]]
  rw [Finset.prod_div_distrib]
  simp

/-- Remove precisely one zero eigenvalue. The formula for every test function
records all remaining multiplicities, including any other zero eigenvalues. -/
theorem exists_reduced_lapEigen (hN : 0 < N) :
    ∃ μ : Fin (N - 1) → ℝ,
      (∀ i, 0 ≤ μ i) ∧
      (G.maxDegree ≤ 3 → ∀ i, μ i ≤ 6) ∧
      (∑ i, μ i = 2 * (G.edgeFinset.card : ℝ)) ∧
      ∀ f : ℝ → ℝ, (∏ i, f (lapEigen G i)) = f 0 * ∏ i, f (μ i) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hz : ∏ i, lapEigen G i = 0 := by
    have h := G.det_lapMatrix_eq_zero
    rw [(G.isHermitian_lapMatrix ℝ).det_eq_prod_eigenvalues] at h
    simpa [lapEigen] using h
  obtain ⟨j, hj, hzero⟩ := Finset.prod_eq_zero_iff.mp hz
  let s := univ.erase j
  have hc : Fintype.card ↥s = N - 1 := by
    simp [s]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i ↦ lapEigen G (e i), fun i ↦ lapEigen_nonneg G (e i),
    fun hd i ↦ lapEigen_le_six G hd (e i), ?_, ?_⟩
  · have hsum := univ.sum_erase_add (lapEigen G) hj
    rw [hzero, add_zero, lapEigen_sum] at hsum
    exact (e.sum_comp (fun i ↦ lapEigen G i.val)).trans
      ((Finset.sum_coe_sort s (lapEigen G)).trans hsum)
  · intro f
    have hprod := univ.prod_erase_mul (fun i ↦ f (lapEigen G i)) hj
    rw [hzero, mul_comm] at hprod
    rw [← hprod]
    exact congrArg (f 0 * ·) ((e.prod_comp (fun i ↦ f (lapEigen G i.val))).trans
      (Finset.prod_coe_sort s (fun i ↦ f (lapEigen G i)))).symm

end P30
