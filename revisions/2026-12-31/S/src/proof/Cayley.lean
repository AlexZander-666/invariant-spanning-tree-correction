import Orbit
import Complement

/-! The complete-graph specialization of the principal-minor matrix-tree identity. -/

namespace P30.Orbit

open SimpleGraph Matrix

/-- The matrix-tree input, including disconnected graphs and every choice of deleted vertex. -/
def MatrixTreeInput : Prop :=
  ∀ (N : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (r : Fin N),
    (Nat.card {T : SimpleGraph (Fin N) // T ≤ H ∧ T.IsTree} : ℝ) = lapMinor H r

/-- Relabelling is a bijection of all spanning trees, preserving all vertex labels
through a fixed equivalence. -/
def treeEquiv {V W : Type*} (e : V ≃ W) : TreeSpace V ≃ TreeSpace W :=
  e.simpleGraph.subtypeEquiv fun T ↦ by
    have i := Iso.comap e.symm T
    exact (isTree_iff _).trans ((and_congr i.connected_iff i.isAcyclic_iff).symm.trans
      (isTree_iff _).symm)

theorem empty_laplacian (N : ℕ) : (⊥ : SimpleGraph (Fin N)).lapMatrix ℝ = 0 := by
  ext i j
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

theorem top_minor_times_sq {N : ℕ} (r : Fin N) :
    (N : ℝ) ^ 2 * lapMinor (⊤ : SimpleGraph (Fin N)) r = (N : ℝ) ^ N := by
  have h := lap_shift_eq_compl_minor (⊥ : SimpleGraph (Fin N)) r
  change _ = _ * lapMinor (⊥ : SimpleGraph (Fin N))ᶜ r at h
  rw [empty_laplacian, sub_zero, scalar_apply, det_diagonal] at h
  simpa using h.symm

theorem top_minor {N : ℕ} (r : Fin N) (hN : 2 ≤ N) :
    lapMinor (⊤ : SimpleGraph (Fin N)) r = (N : ℝ) ^ (N - 2) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply mul_left_cancel₀ (show (N : ℝ) ^ 2 ≠ 0 by positivity)
  rw [top_minor_times_sq, ← pow_add, Nat.add_sub_of_le hN]

theorem fin_tree_minor (mt : MatrixTreeInput) {N : ℕ} (r : Fin N) :
    (Nat.card (TreeSpace (Fin N)) : ℝ) = lapMinor (⊤ : SimpleGraph (Fin N)) r := by
  have h := mt N ⊤ r
  simpa [TreeSpace] using h

theorem tree_card (mt : MatrixTreeInput) (V : Type*) [Finite V] (h : 2 ≤ Nat.card V) :
    Nat.card (TreeSpace V) = Nat.card V ^ (Nat.card V - 2) := by
  rw [Nat.card_congr (treeEquiv (Finite.equivFin V))]
  let r : Fin (Nat.card V) := ⟨0, by omega⟩
  have e := (fin_tree_minor mt r).trans (top_minor r h)
  exact_mod_cast e

theorem tree_card_all (mt : MatrixTreeInput) (V : Type*) [Finite V] :
    Nat.card (TreeSpace V) = if Nat.card V = 0 then 0 else Nat.card V ^ (Nat.card V - 2) := by
  split
  next h0 =>
    apply Finite.card_eq_zero_iff.mpr
    exact ⟨fun T ↦ (Finite.card_eq_zero_iff.mp h0).false T.property.connected.nonempty.some⟩
  next hn =>
    by_cases h : 2 ≤ Nat.card V
    · exact tree_card mt V h
    have h1 : Nat.card V = 1 := by omega
    rw [Nat.card_congr (treeEquiv (Finite.equivFin V)), h1]
    have e := fin_tree_minor mt (0 : Fin 1)
    have u := top_minor_times_sq (0 : Fin 1)
    norm_num at e u ⊢
    exact_mod_cast e.trans u

/-- Orbit reduction with the labelled tree count discharged using only the matrix-tree input. -/
theorem split_of_matrixTree (mt : MatrixTreeInput) {n : ℕ} (G : SimpleGraph (Fin n))
    (hg : Eligible G) :
    (∃ f h : ℕ, f ≤ n - 3 ∧ 2 * h ≤ n - f ∧ count G ≤ f ^ (f - 2) * n ^ h) ∨
    (∃ u v : Fin n, u ≠ v ∧ ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) :=
  P30.Orbit.split G hg fun h ↦ (tree_card mt (F G) h).le

end P30.Orbit
