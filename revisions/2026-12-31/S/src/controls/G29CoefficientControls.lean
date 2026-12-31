import G29Coefficient

/-! Small separating tests. The two-by-two computation does not use the
spectral factorization or a complete-graph tree count. -/
namespace G29Coefficient
open Matrix Polynomial P30

theorem k2_det :
    plusPoly (⊤ : SimpleGraph (Fin 2)) = X * (X + 2) := by
  have hd (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
    have he : (⊤ : SimpleGraph (Fin 2)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
    simp
  rw [plusPoly_det, Matrix.det_fin_two]
  norm_num [scalar_apply, SimpleGraph.lapMatrix, SimpleGraph.adjMatrix,
    SimpleGraph.degMatrix, hd]
  ring

theorem k2_check :
    tau (⊤ : SimpleGraph (Fin 2)) = 1 ∧
    (plusPoly (⊤ : SimpleGraph (Fin 2))).coeff 1 = 2 ∧
    (plusPoly (⊤ : SimpleGraph (Fin 2))).coeff 1 ≠
      (tau (⊤ : SimpleGraph (Fin 2)) : ℝ) ∧
    (plusPoly (⊤ : SimpleGraph (Fin 2))).coeff 1 ≠ -2 := by
  rw [k2_det, coeff_X_mul _ 0, (complete (s := 2) (by decide)).2]
  norm_num

theorem isolates_check :
    plusPoly (⊥ : SimpleGraph (Fin 2)) = X ^ 2 ∧
    tau (⊥ : SimpleGraph (Fin 2)) = 0 ∧
    (plusPoly (⊥ : SimpleGraph (Fin 2))).coeff 1 = 0 ∧
    ∃ ν : Fin 1 → ℝ, Reduced (⊥ : SimpleGraph (Fin 2)) ν ∧
      ν 0 = 0 ∧ (∏ i, ν i) ≠ 1 := by
  obtain ⟨ν, hν, _⟩ := normalization (⊥ : SimpleGraph (Fin 2)) (by decide)
  obtain ⟨_, ht, hc, hp, i, hi⟩ :=
    disconnected (by decide) hν SimpleGraph.not_connected_bot
  have hv : ∀ j, ν j = 0 := fun j ↦ (congrArg ν (show j = i by omega)).trans hi
  refine ⟨?_, ht, hc, ν, hν, hv _, hp.trans_ne zero_ne_one⟩
  rw [factorization hν]
  simp [hv, pow_two]


/-- K₂ has even order. An odd number of isolates detects the missing
overall factor (-1)^s when using t = -z. -/
theorem odd_shift_check :
    (Matrix.scalar (Fin 3) (1 : ℝ) + (⊥ : SimpleGraph (Fin 3)).lapMatrix ℝ).det = 1 ∧
    (Matrix.scalar (Fin 3) (-1 : ℝ) - (⊥ : SimpleGraph (Fin 3)).lapMatrix ℝ).det = -1 := by
  have hz : (⊥ : SimpleGraph (Fin 3)).lapMatrix ℝ = 0 := by
    ext i j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  norm_num [hz, scalar_apply, det_diagonal]

end G29Coefficient
