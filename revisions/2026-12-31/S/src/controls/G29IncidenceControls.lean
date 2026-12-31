import G29IncidenceLeaf

namespace G29Incidence
open SimpleGraph Matrix
noncomputable section

def increasing {N : ℕ} : Flip N := fun e => decide ((P30.endpoints e).2 < (P30.endpoints e).1)

theorem increasing_entry {N : ℕ} (i : Fin N) {a b : Fin N} (h : a < b) :
    entry increasing i s(a,b) = (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  rcases Sym2.eq_iff.mp (P30.endpoints_spec s(a,b)) with q | q
  · simp [entry, increasing, P30.signedInc, q.1, q.2, not_lt_of_ge h.le]
  · simp [entry, increasing, P30.signedInc, q.1, q.2, h, neg_sub]

/-- On K₂ changing just one endpoint changes the off-diagonal product.
Deleting root 0 already removes that leaf's row. -/
theorem k2_control :
    let e := s((0 : Fin 2),1)
    let a := entry increasing 0 e
    let b := entry increasing 1 e
    a*b = -1 ∧ (-a)*(-b) = -1 ∧ a*(-b) ≠ -1 ∧
    ¬∃ i : {v : Fin 2 // v ≠ 0}, i.val = 0 := by
  dsimp only
  rw [increasing_entry 0 (by decide : (0 : Fin 2) < 1),
      increasing_entry 1 (by decide : (0 : Fin 2) < 1)]
  norm_num

/-- In the increasing orientation the third edge of the triangle has
to be taken backwards. The error survives deleting root 2. -/
theorem triangle_control :
    let a (i : Fin 3) := entry increasing i s(0,1)
    let b (i : Fin 3) := entry increasing i s(1,2)
    let c (i : Fin 3) := entry increasing i s(0,2)
    (∀ i, a i + b i - c i = 0) ∧ a 0 + b 0 + c 0 ≠ 0 := by
  dsimp only
  simp only [(fun i => increasing_entry i (by decide : (0 : Fin 3) < 1)),
    (fun i => increasing_entry i (by decide : (1 : Fin 3) < 2)),
    (fun i => increasing_entry i (by decide : (0 : Fin 3) < 2))]
  constructor
  · intro i
    rw [sub_add_sub_cancel, sub_self]
  · norm_num [show (0 : Fin 3) ≠ 2 by decide]

/-- Path 0--1--2 rooted at 0. Row 0 is vertex 1. Its second pivot is
a unit but deleting it loses the determinant. Row 1 (vertex 2) works. -/
theorem path_control :
    let A := minor increasing (Fin.succ : Fin 2 → Fin 3) (fun j => s(j.castSucc,j.succ))
    |A.det| = 1 ∧ |A 0 1| = 1 ∧ |(A.submatrix (0 : Fin 2).succAbove (1 : Fin 2).succAbove).det| = 0 ∧
      |(A.submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove).det| = 1 := by
  dsimp only
  rw [det_fin_two, det_fin_one, det_fin_one]
  change |entry increasing (1 : Fin 3) s(0,1) * entry increasing (2 : Fin 3) s(1,2) -
    entry increasing (1 : Fin 3) s(1,2) * entry increasing (2 : Fin 3) s(0,1)| = 1 ∧
    |entry increasing (1 : Fin 3) s(1,2)| = 1 ∧ |entry increasing (2 : Fin 3) s(0,1)| = 0 ∧
    |entry increasing (1 : Fin 3) s(0,1)| = 1
  norm_num [show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, (fun i => increasing_entry i (by decide : (0 : Fin 3) < 1)),
    (fun i => increasing_entry i (by decide : (1 : Fin 3) < 2))]
end
end G29Incidence
