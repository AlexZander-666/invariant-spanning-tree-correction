import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-! Finite Cauchy–Binet for a Gram determinant, grouped by column set. -/

namespace P30

open Matrix Finset
noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- Gram matrix formed from the selected columns. -/
def colGram (B : Matrix ι E ℝ) (S : Finset E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑ e ∈ S, B i e * B j e

/-- Leibniz expansion grouped by the ordered choice of columns. -/
theorem det_colGram_expand (B : Matrix ι E ℝ) (S : Finset E) :
    (colGram B S).det = ∑ f ∈ Fintype.piFinset (fun _ : ι ↦ S),
      (B.submatrix id f).det * ∏ i, B i (f i) := by
  simp only [colGram, det_apply', Matrix.of_apply, prod_univ_sum, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  simp only [prod_mul_distrib, sum_mul, mul_assoc, submatrix_apply, id_eq]

/-- Only injective choices of columns survive. -/
theorem det_colGram_inj [DecidableEq E] (B : Matrix ι E ℝ) (S : Finset E) :
    (colGram B S).det =
      ∑ f ∈ Fintype.piFinset (fun _ : ι ↦ S) with Function.Injective f,
        (B.submatrix id f).det * ∏ i, B i (f i) := by
  classical
  rw [det_colGram_expand]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro f hf h
  have hn : ¬Function.Injective f := fun hi ↦ h (mem_filter.mpr ⟨hf, hi⟩)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, heq, hne⟩ := hn
  have hzero : (B.submatrix id f).det = 0 :=
    det_zero_of_column_eq hne (fun k ↦ by simp [heq])
  rw [hzero, zero_mul]

/-- Each column subset of size equal to the row count contributes its own
Gram determinant. No assumption is needed on the number of available columns. -/
theorem cauchy_gram [DecidableEq E] (B : Matrix ι E ℝ) (S : Finset E) :
    (colGram B S).det = ∑ T ∈ S.powersetCard (Fintype.card ι), (colGram B T).det := by
  classical
  let choices := fun s : Finset E ↦
    (Fintype.piFinset (fun _ : ι ↦ s)).filter Function.Injective
  have hmem {s : Finset E} {f : ι → E} :
      f ∈ choices s ↔ univ.image f ⊆ s ∧ Function.Injective f := by
    simp [choices, image_subset_iff]
  have him {f : ι → E} (hi : Function.Injective f) :
      (univ.image f).card = Fintype.card ι := by rw [card_image_of_injective _ hi, card_univ]
  have hmaps : ∀ f ∈ choices S, univ.image f ∈ S.powersetCard (Fintype.card ι) :=
    fun _ hf ↦ mem_powersetCard.mpr ⟨(hmem.mp hf).1, him (hmem.mp hf).2⟩
  rw [det_colGram_inj, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  rw [det_colGram_inj]
  have heq : (choices S).filter (fun f ↦ univ.image f = T) = choices T := by
    ext f
    rw [mem_filter, hmem, hmem]
    constructor
    · rintro ⟨⟨_, hi⟩, rfl⟩
      exact ⟨Subset.rfl, hi⟩
    · rintro ⟨hft, hi⟩
      exact ⟨⟨hft.trans hsub, hi⟩, eq_of_subset_of_card_le hft (by rw [him hi, hcard])⟩
  rw [heq]

/-- In the square case each summand is the square of a determinant. -/
theorem colGram_square (B : Matrix ι E ℝ) (S : Finset E) (e : ι ≃ ↥S) :
    (colGram B S).det = (B.submatrix id (fun i ↦ (e i).val)).det ^ 2 := by
  let C := B.submatrix id (fun i ↦ (e i).val)
  have h : colGram B S = C * Cᵀ := by
    ext i j
    rw [mul_apply]
    exact ((e.sum_comp (fun a ↦ B i a.val * B j a.val)).trans
      (sum_coe_sort S (fun a ↦ B i a * B j a))).symm
  rw [h, det_mul, det_transpose, sq]
end
end P30
