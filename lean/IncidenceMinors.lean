import SignedIncidence

/-! Signed incidence minors have determinant 0 or ±1, by column expansion. -/

namespace P30
open Matrix Finset SimpleGraph

variable {N : ℕ}

/-- A column whose sum does not vanish has exactly one nonzero entry. -/
theorem signed_pivot {n : ℕ} (u : Fin n → Fin N) (hu : Function.Injective u)
    (e : Sym2 (Fin N)) (h : ∑ i, signedInc (u i) e ≠ 0) :
    ∃ j, signedInc (u j) e ^ 2 = 1 ∧ ∀ i, i ≠ j → signedInc (u i) e = 0 := by
  by_cases h1 : ∃ i, u i = (endpoints e).1
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ∃ i, u i = (endpoints e).2
    · obtain ⟨b, hb⟩ := h2
      simp [signedInc, ← ha, ← hb, hu.eq_iff, sum_sub_distrib] at h
    · push Not at h2
      refine ⟨a, ?_, fun i hi ↦ ?_⟩
      · simp [signedInc, h2, ← ha]
      · simp [signedInc, h2, ← ha, hu.eq_iff, hi]
  · push Not at h1
    by_cases h2 : ∃ i, u i = (endpoints e).2
    · obtain ⟨b, hb⟩ := h2
      refine ⟨b, ?_, fun i hi ↦ ?_⟩
      · simp [signedInc, h1, ← hb]
      · simp [signedInc, h1, ← hb, hu.eq_iff, hi]
    · push Not at h2
      simp [signedInc, h1, h2] at h

/-- A square submatrix of the signed incidence matrix is either singular
or has determinant of absolute value one. -/
theorem signed_minor_square {n : ℕ} (u : Fin n → Fin N) (hu : Function.Injective u)
    (e : Fin n → Sym2 (Fin N)) :
    let A := Matrix.of fun i j ↦ signedInc (u i) (e j)
    A.det = 0 ∨ A.det ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := Matrix.of fun i j ↦ signedInc (u i) (e j)
    change A.det = 0 ∨ A.det ^ 2 = 1
    by_cases h : ∀ j, ∑ i, A i j = 0
    · left
      refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun _ ↦ (1 : ℝ), ?_, ?_⟩
      · exact fun he ↦ one_ne_zero (congrFun he 0)
      · funext j
        simpa [vecMul, dotProduct] using h j
    push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨k, hk, hk'⟩ := signed_pivot u hu (e j) hj
    have hdet : A.det = (-1 : ℝ) ^ (k.val + j.val) * A k j *
        (A.submatrix k.succAbove j.succAbove).det := by
      rw [det_succ_column A j, sum_eq_single k]
      · intro i _ hi
        have h0 : A i j = 0 := hk' i hi
        rw [h0, mul_zero, zero_mul]
      · simp
    have hminor : (A.submatrix k.succAbove j.succAbove).det = 0 ∨
        (A.submatrix k.succAbove j.succAbove).det ^ 2 = 1 :=
      ih (u ∘ k.succAbove) (hu.comp Fin.succAbove_right_injective) (e ∘ j.succAbove)
    rcases hminor with hs | hs
    · left; rw [hdet, hs, mul_zero]
    · right
      change A k j ^ 2 = 1 at hk
      rw [hdet, mul_pow, mul_pow, hk, hs, ← pow_mul, mul_comm (k.val + j.val), pow_mul]
      norm_num

/-- Any square selection of columns of the root-deleted incidence matrix
has Gram determinant either zero or one. -/
theorem rooted_gram_zero_one (r : Fin N) (S : Finset (Sym2 (Fin N)))
    (hS : S.card = Fintype.card {i // i ≠ r}) :
    (colGram (rootedInc r) S).det = 0 ∨ (colGram (rootedInc r) S).det = 1 := by
  let D := {i // i ≠ r}
  let e : D ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS])
  let a := (Fintype.equivFin D).symm
  rw [colGram_square _ _ e, ← det_submatrix_equiv_self a]
  have h := signed_minor_square (fun i ↦ (a i).val)
    (Subtype.val_injective.comp a.injective) (fun j ↦ (e (a j)).val)
  exact h.imp (fun hz ↦ (congrArg (fun t : ℝ ↦ t ^ 2) hz).trans (by norm_num)) id

end P30
