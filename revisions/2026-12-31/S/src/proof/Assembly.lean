import Colour
import Orbit
import Cayley
import MatrixTree

namespace P30
open SimpleGraph
open scoped Classical

theorem matrixTree_proved : MatrixTree := by
  intro N H dec r
  exact (lapMinor_eq_card_trees H r).symm

theorem construction_all (N : ℕ) (hN : 512 ≤ N) : Construction N :=
  build_all matrixTree_proved N hN

def ComponentBound : Prop := ∀ (N : ℕ), 512 ≤ N →
    ∀ (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (c : Fin N → Bool),
    (∀ p : Equiv.Perm (Fin N), Preserves F p → (∀ i, c (p i) = c i) → ∀ i, p i = i) →
    ∃ a : ℕ, a ≤ N ∧ N-a ≤ F.edgeFinset.card ∧
      (a : ℝ) ≤ (8 : ℝ) ^ upperCut N + N / ((upperCut N : ℝ) + 1)

theorem from_components (hc : ComponentBound) : Explicit := by
  refine reduce_explicit construction_all ?_
  intro N hN G he
  rcases Orbit.split_of_matrixTree matrixTree_proved G he with small | ⟨u,v,h,hg⟩
  · exact .inl small
  right
  let e := labels h
  let F := missingOld G e
  obtain ⟨a,ha,hm,hu⟩ := hc N hN F (colour G e) (rigid_colour hg e)
  let r : Fin N := ⟨0,by omega⟩
  refine pairData_of_minor G F r ha hu hm (shared_bound (G := G) h) ?_
  rw [count_labelled (by omega) h hg e, Nat.cast_mul, lapMinor_eq_card_trees]
  simp only [F, missingOld, compl_compl, Spanning]
end P30
