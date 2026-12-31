import MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The linear coefficient in the matrix-tree normalization, for the full
labelled graph, with exactly one zero removed from its Laplacian spectrum. -/
namespace G29Coefficient

open P30 Matrix Finset Polynomial
noncomputable section
variable {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]

/-- The plus sign is implemented by taking the characteristic polynomial of -L. -/
def plusPoly : ℝ[X] := (-(G.lapMatrix ℝ)).charpoly

theorem plusPoly_det :
    plusPoly G = (Matrix.scalar (Fin s) (X : ℝ[X]) + (G.lapMatrix ℝ).map C).det := by
  unfold plusPoly Matrix.charpoly
  congr 1
  ext i j
  simp [charmatrix_apply, scalar_apply]

/-- The sign of each order-(s-1) principal subdeterminant cancels the sign of
the coefficient formula. Deleting a vertex indexes these subdeterminants once. -/
theorem coeff_eq_sum (hs : 2 ≤ s) :
    (plusPoly G).coeff 1 = ∑ r, lapMinor G r := by
  have hc := Matrix.charpoly_coeff_eq_sum_minors (-(G.lapMatrix ℝ)) (s - 1)
    (by simp)
  rw [Fintype.card_fin, show s - (s - 1) = 1 by omega, Finset.mul_sum] at hc
  refine hc.trans ?_
  symm
  refine Finset.sum_bij (fun r _ ↦ univ.erase r) ?_ ?_ ?_ ?_
  · intro r _
    simp [mem_powersetCard]
  · intro a _ b _ hab
    exact (erase_inj univ (mem_univ a)).mp hab
  · intro t ht
    have hc' : tᶜ.card = 1 := by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp ht).2]
      omega
    obtain ⟨r, hr⟩ := card_eq_one.mp hc'
    exact ⟨r, mem_univ _, by rw [← compl_singleton, ← hr, compl_compl]⟩
  · intro r _
    let e : ↥(univ.erase r) ≃ {i // i ≠ r} :=
      Equiv.subtypeEquivRight (fun i ↦ by simp)
    rw [submatrix_neg, Pi.neg_apply, Pi.neg_apply, det_neg, Fintype.card_coe, card_erase_of_mem (mem_univ r),
      card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_mul]
    unfold lapMinor
    rw [← det_submatrix_equiv_self e]
    rfl

/-- Count labelled spanning trees in exactly the subtype used in MatrixTree. -/
def tau (H : SimpleGraph (Fin s)) : ℕ :=
  Nat.card {T : SimpleGraph (Fin s) // T ≤ H ∧ T.IsTree}

theorem sum_eq_order_mul :
    (∑ r, lapMinor G r) = (s : ℝ) * tau G := by
  simp [lapMinor_eq_card_trees, tau]

/-- No sign convention about the shifted determinant is implicit. -/
theorem plus_eval (z : ℝ) :
    (plusPoly G).eval z = (Matrix.scalar (Fin s) z + G.lapMatrix ℝ).det := by
  rw [plusPoly, Matrix.eval_charpoly, sub_neg_eq_add]

theorem plus_shift (z : ℝ) :
    (Matrix.scalar (Fin s) z + G.lapMatrix ℝ).det =
      (-1 : ℝ) ^ s * (Matrix.scalar (Fin s) (-z) - G.lapMatrix ℝ).det := by
  rw [show Matrix.scalar (Fin s) z + G.lapMatrix ℝ =
      -(Matrix.scalar (Fin s) (-z) - G.lapMatrix ℝ) by
        rw [map_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg],
      det_neg, Fintype.card_fin]

theorem full_eval (z : ℝ) :
    (plusPoly G).eval z = ∏ i, (z + lapEigen G i) := by
  rw [plus_eval, plus_shift, lap_shift_det,
    show (-1 : ℝ) ^ s = ∏ _i : Fin s, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- This is the all-test-functions clause in P30.exists_reduced_lapEigen. -/
def Reduced (μ : Fin (s - 1) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, (∏ i, f (lapEigen G i)) = f 0 * ∏ i, f (μ i)

variable {G} {μ : Fin (s - 1) → ℝ}

theorem factorization (h : Reduced G μ) :
    plusPoly G = X * ∏ i, (X + C (μ i)) := by
  apply Polynomial.funext
  intro z
  rw [full_eval, h (fun y ↦ z + y), add_zero, eval_mul, eval_X, eval_prod]
  simp

theorem coeff_eq_product (h : Reduced G μ) :
    (plusPoly G).coeff 1 = ∏ i, μ i := by
  rw [factorization h, coeff_X_mul _ 0, coeff_zero_eq_eval_zero, eval_prod]
  simp

theorem order_mul_eq_product (hs : 2 ≤ s) (h : Reduced G μ) :
    (s : ℝ) * tau G = ∏ i, μ i := by
  rw [← sum_eq_order_mul G, ← coeff_eq_sum G hs, coeff_eq_product h]

theorem disconnected (hs : 2 ≤ s) (h : Reduced G μ) (hd : ¬G.Connected) :
    (∀ r, lapMinor G r = 0) ∧ tau G = 0 ∧ (plusPoly G).coeff 1 = 0 ∧
    (∏ i, μ i) = 0 ∧ ∃ i, μ i = 0 := by
  have hz (r : Fin s) : lapMinor G r = 0 :=
    Classical.byContradiction fun hn ↦ hd (connected_of_lapMinor_ne_zero G r hn)
  have ht := hz ⟨0, by omega⟩
  rw [lapMinor_eq_card_trees, Nat.cast_eq_zero] at ht
  have hc : (plusPoly G).coeff 1 = 0 := by rw [coeff_eq_sum G hs]; simp [hz]
  have hp := (coeff_eq_product h).symm.trans hc
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨hz, ht, hc, hp, i, hi⟩

/-- No spectral hypothesis is required by the terminal statement. -/
theorem normalization (H : SimpleGraph (Fin s)) [DecidableRel H.Adj] (hs : 2 ≤ s) :
    ∃ ν : Fin (s - 1) → ℝ, Reduced H ν ∧
      (Matrix.scalar (Fin s) (X : ℝ[X]) + (H.lapMatrix ℝ).map C).det =
        X * ∏ i, (X + C (ν i)) ∧
      (plusPoly H).coeff 1 = ∑ r, lapMinor H r ∧
      (∑ r, lapMinor H r) = (s : ℝ) * tau H ∧
      (s : ℝ) * tau H = ∏ i, ν i ∧
      (¬H.Connected → tau H = 0 ∧ ∃ i, ν i = 0) := by
  obtain ⟨ν, _, _, _, hν⟩ := exists_reduced_lapEigen H (by omega)
  refine ⟨ν, hν, (plusPoly_det H).symm.trans (factorization hν),
    coeff_eq_sum H hs, sum_eq_order_mul H, order_mul_eq_product hs hν, fun hd ↦ ?_⟩
  obtain ⟨_, ht, _, _, hz⟩ := disconnected hs hν hd
  exact ⟨ht, hz⟩

/-- An entry of any reduced list is an entry of the old spectrum. -/
theorem reduced_mem (h : Reduced G μ) (i : Fin (s - 1)) :
    ∃ j, lapEigen G j = μ i := by
  have hz : ∏ j, (lapEigen G j - μ i) = 0 := by
    rw [h (fun a ↦ a - μ i), Finset.prod_eq_zero (mem_univ i) (sub_self _), mul_zero]
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨j, sub_eq_zero.mp hj⟩

/-- The upper bound is saturated at every index for the complete graph. -/
theorem complete_witness (hs : 2 ≤ s) :
    ∃ ν : Fin (s - 1) → ℝ, Reduced (⊤ : SimpleGraph (Fin s)) ν ∧ ∀ i, ν i = s := by
  let K : SimpleGraph (Fin s) := ⊤
  have hd (v : Fin s) : K.degree v = s - 1 := by
    have he : K.neighborFinset v = univ.erase v := by
      ext w
      simp [K, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
    simp
  obtain ⟨ν, _, _, hsum, hν⟩ := exists_reduced_lapEigen K (by omega)
  have hu (i : Fin (s - 1)) (_ : i ∈ univ) : ν i ≤ (s : ℝ) := by
    obtain ⟨j, hj⟩ := reduced_mem hν i
    exact hj ▸ lapEigen_le_card K j
  have heq : (∑ i, ν i) = ∑ _i : Fin (s - 1), (s : ℝ) := by
    rw [hsum, ← lap_trace]
    have hdeg : (K.lapMatrix ℝ).trace = ∑ i, (K.degree i : ℝ) := by
      simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    rw [hdeg]
    simp [hd, mul_comm]
  exact ⟨ν, hν, fun i ↦ (Finset.sum_eq_sum_iff_of_le hu).mp heq i (mem_univ _)⟩

/-- This statement is independent of the choice and ordering of the list. -/
theorem complete_entries (hs : 2 ≤ s) (h : Reduced (⊤ : SimpleGraph (Fin s)) μ)
    (i : Fin (s - 1)) : μ i = s := by
  obtain ⟨ν, hν, hK⟩ := complete_witness hs
  have he := (factorization h).symm.trans (factorization hν)
  have he' := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℝ)) he
  have hp := congrArg (Polynomial.eval (-μ i)) he'
  simp only [eval_prod, eval_add, eval_X, eval_C] at hp
  rw [Finset.prod_eq_zero (mem_univ i) (neg_add_cancel (μ i))] at hp
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp.symm
  rw [hK] at hj
  exact neg_add_eq_zero.mp hj

/-- Derive Cayley by cancelling one nonzero order factor, including s=2. -/
theorem complete (hs : 2 ≤ s) :
    plusPoly (⊤ : SimpleGraph (Fin s)) = X * (X + C (s : ℝ)) ^ (s - 1) ∧
    tau (⊤ : SimpleGraph (Fin s)) = s ^ (s - 2) := by
  obtain ⟨ν, hν, hK⟩ := complete_witness hs
  constructor
  · rw [factorization hν]
    simp [hK]
  · have he := order_mul_eq_product hs hν
    simp only [hK, prod_const, card_univ, Fintype.card_fin] at he
    have hn : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ', mul_right_inj' hn] at he
    exact_mod_cast he

end
end G29Coefficient
