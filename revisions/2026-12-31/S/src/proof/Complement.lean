import Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! The complement identity for a graph Laplacian, its spectrum and its principal minors. -/

namespace P30

open Matrix Finset

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Subtracting the Laplacian from the scalar matrix gives the complement's
Laplacian plus the all-ones matrix. -/
theorem lap_compl_shift :
    Matrix.scalar (Fin N) (N : ℝ) - G.lapMatrix ℝ =
      Gᶜ.lapMatrix ℝ + Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [Matrix.scalar_apply]
  ext i j
  by_cases hij : i = j
  · subst j
    have hd : G.degree i < N := by simpa using G.degree_lt_card_verts i
    have hc : Gᶜ.degree i + 1 + G.degree i = N := by
      rw [SimpleGraph.degree_compl, Fintype.card_fin]
      omega
    have hc' : (Gᶜ.degree i : ℝ) + 1 + G.degree i = N := by exact_mod_cast hc
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, sub_eq_iff_eq_add, hc']
  · by_cases h : G.Adj i j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, hij, h, SimpleGraph.compl_adj]

/-- The shift is positive semidefinite without any degree or connectivity restriction. -/
theorem lap_shift_posSemidef :
    (Matrix.scalar (Fin N) (N : ℝ) - G.lapMatrix ℝ).PosSemidef := by
  rw [lap_compl_shift]
  apply (Gᶜ.posSemidef_lapMatrix ℝ).add
  have h : (Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ))) =
      vecMulVec (fun _ ↦ (1 : ℝ)) (star (fun _ ↦ 1)) := by
    ext
    simp [vecMulVec]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

/-- No Laplacian eigenvalue exceeds the number of vertices. -/
theorem lapEigen_le_card (i : Fin N) : lapEigen G i ≤ N := by
  have h := G.isHermitian_lapMatrix ℝ
  let v := (h.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have he : G.lapMatrix ℝ *ᵥ v = lapEigen G i • v := h.mulVec_eigenvectorBasis i
  have hdiag : Matrix.scalar (Fin N) (N : ℝ) *ᵥ v = (N : ℝ) • v := by
    ext j
    rw [Matrix.scalar_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have hn := (lap_shift_posSemidef G).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, hdiag, he, ← sub_smul, dotProduct_smul, smul_eq_mul] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hn (dotProduct_star_self_pos_iff.mpr hv))

/-- With a row of ones in place, subtracting one from every other entry
amounts to determinant-preserving row operations. -/
theorem det_updateRow_ones (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N) :
    ((A + Matrix.of (fun _ _ ↦ (1 : ℝ))).updateRow r (fun _ ↦ 1)).det =
      (A.updateRow r (fun _ ↦ 1)).det := by
  let B := fun (s : Finset (Fin N)) ↦ Matrix.of fun i j ↦
    if i = r then (1 : ℝ) else A i j + if i ∈ s then 1 else 0
  have h (s : Finset (Fin N)) (hr : r ∉ s) : (B s).det = (B ∅).det := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      have hir : i ≠ r := fun he ↦ hr (he ▸ mem_insert_self i s)
      have hu : B (insert i s) = (B s).updateRow i (B s i + (1 : ℝ) • B s r) := by
        ext a b
        by_cases ha : a = i
        · subst a
          simp [B, hir, hi, updateRow_apply]
        · simp [B, ha, updateRow_apply]
      rw [hu, det_updateRow_add_smul_self _ hir, ih (fun h ↦ hr (mem_insert_of_mem h))]
  have ha : B (univ.erase r) =
      (A + Matrix.of (fun _ _ ↦ (1 : ℝ))).updateRow r (fun _ ↦ 1) := by
    ext i j
    by_cases hi : i = r <;> simp [B, hi, updateRow_apply]
  have hb : B ∅ = A.updateRow r (fun _ ↦ 1) := by
    ext i j
    simp [B, updateRow_apply]
  rw [← ha, ← hb]
  exact h _ (notMem_erase _ _)

/-- All row sums of a graph Laplacian vanish. -/
theorem lap_row_sum (i : Fin N) : ∑ j, G.lapMatrix ℝ i j = 0 := by
  simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) i

/-- All column sums of a graph Laplacian vanish. -/
theorem lap_col_sum (j : Fin N) : ∑ i, G.lapMatrix ℝ i j = 0 := by
  have hs : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix ℝ
  change ∑ i, (G.lapMatrix ℝ)ᵀ j i = 0
  rw [hs, lap_row_sum]

/-- A determinant with one row replaced by ones is the size times the
corresponding principal minor. This includes the one-vertex case. -/
theorem lap_ones_row_det {n : ℕ} (H : SimpleGraph (Fin (n + 1))) [DecidableRel H.Adj]
    (r : Fin (n + 1)) :
    ((H.lapMatrix ℝ).updateRow r (fun _ ↦ 1)).det =
      ((n + 1 : ℕ) : ℝ) * ((H.lapMatrix ℝ).submatrix r.succAbove r.succAbove).det := by
  rw [det_eq_sum_row_mul_submatrix_succAbove_succAbove_det _ r r,
    submatrix_updateRow_succAbove]
  · have hpar : (-1 : ℝ) ^ (r.val + r.val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpar]
    simp [updateRow_apply]
  · intro i hi
    simp only [updateRow_apply, if_neg hi, lap_row_sum]

/-- For any chosen deleted vertex, det(L + J) equals the square of the
number of vertices times that principal minor of L. -/
theorem lap_add_ones_det (r : Fin N) :
    (G.lapMatrix ℝ + Matrix.of (fun _ _ ↦ (1 : ℝ))).det =
      (N : ℝ) ^ 2 *
        ((G.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
          (fun i : {i // i ≠ r} ↦ i.val)).det := by
  let M := G.lapMatrix ℝ + Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hsum : (∑ i, (1 : ℝ) • M i) = (N : ℝ) • (fun _ ↦ (1 : ℝ) : Fin N → ℝ) := by
    ext j
    rw [Finset.sum_apply]
    simp [M, Finset.sum_add_distrib, lap_col_sum]
  have hd := det_updateRow_sum M r (fun _ ↦ (1 : ℝ))
  rw [hsum, det_updateRow_smul, one_smul] at hd
  change M.det = _
  rw [← hd]
  dsimp only [M]
  rw [det_updateRow_ones, sq, mul_assoc]
  congr 1
  cases N with
  | zero => exact Fin.elim0 r
  | succ n =>
    rw [lap_ones_row_det, ← det_submatrix_equiv_self (finSuccAboveEquiv r)
      ((G.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
        (fun i : {i // i ≠ r} ↦ i.val))]
    rfl

/-- The normalized shift of the original Laplacian is controlled by any
principal cofactor of the complement, without a connectivity premise. -/
theorem lap_shift_eq_compl_minor (r : Fin N) :
    (Matrix.scalar (Fin N) (N : ℝ) - G.lapMatrix ℝ).det =
      (N : ℝ) ^ 2 *
        ((Gᶜ.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
          (fun i : {i // i ≠ r} ↦ i.val)).det := by
  rw [lap_compl_shift, lap_add_ones_det Gᶜ r]

/-- Principal cofactor with vertex r deleted, in the real Laplacian. -/
noncomputable def lapMinor (r : Fin N) : ℝ :=
  ((G.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
    (fun i : {i // i ≠ r} ↦ i.val)).det

/-- The normalized formula needed for a fixed pair with s common fixed neighbors.
The spectrum is chosen once for all cofactors and all possible values of s. -/
theorem exists_lap_minor_formula (hN : 0 < N) :
    ∃ μ : Fin (N - 1) → ℝ,
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ N) ∧
      (G.maxDegree ≤ 3 → ∀ i, μ i ≤ 6) ∧
      (∑ i, μ i = 2 * (G.edgeFinset.card : ℝ)) ∧
      ∀ (r : Fin N) (s : ℕ), (s : ℝ) * lapMinor Gᶜ r / (N : ℝ) ^ (N - 1) =
        (s : ℝ) / N * ∏ i, (1 - μ i / N) := by
  obtain ⟨μ, hμ, h6, hs, hp⟩ := exists_reduced_lapEigen G hN
  have hupper (i : Fin (N - 1)) : μ i ≤ N := by
    by_contra h
    let f := fun x : ℝ ↦ if x ≤ N then (1 : ℝ) else 0
    have h1 : ∏ j, f (lapEigen G j) = 1 :=
      Finset.prod_eq_one fun j _ ↦ if_pos (lapEigen_le_card G j)
    have h0 : ∏ j, f (μ j) = 0 := Finset.prod_eq_zero (mem_univ i) (if_neg h)
    rw [hp, h0, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨μ, hμ, hupper, h6, hs, fun r s ↦ ?_⟩
  have hdet := lap_shift_normalized G hN
  rw [lap_shift_eq_compl_minor G r, hp (fun x ↦ 1 - x / N), zero_div, sub_zero, one_mul] at hdet
  change (N : ℝ) ^ 2 * lapMinor Gᶜ r / (N : ℝ) ^ N = _ at hdet
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N : ℝ) ^ N = (N : ℝ) ^ (N - 1) * N := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  rw [← hdet, he]
  field_simp

end P30
