import G29Trim
import Mathlib.Combinatorics.SimpleGraph.Star

namespace P30.G29Trim.Controls
open SimpleGraph MulAction Orbit

/-- P₃: a simultaneous cut keeps just the centre. Its singleton is stable under
    the full group, so deleting the no-fixed-vertex hypothesis would be wrong. -/
theorem three :
    let T := starGraph (0 : Fin 3)
    Trace (aut T) (isTree_starGraph (0 : Fin 3)) 1 ∧ stage T 1 = {0} ∧
      (0 : Fin 3) ∈ fixedPoints (aut T) (Fin 3) ∧ (stage T 1).ncard ≠ 2 := by
  let T := starGraph (0 : Fin 3)
  have one : stage T 1 = {0} := by
    ext x
    constructor
    · rintro ⟨_,y,_,z,_,hxy,hxz,hyz⟩
      change x = 0
      by_contra h
      exact hyz (((starGraph_adj.mp hxy).2.resolve_left h).trans
        ((starGraph_adj.mp hxz).2.resolve_left h).symm)
    · rintro (rfl : x = 0)
      exact ⟨trivial,1,trivial,2,trivial,starGraph_adj_center_iff.mpr (by decide),
        starGraph_adj_center_iff.mpr (by decide),by decide⟩
  have inv : Invariant (aut T) (Fin 3) T := fun g x y e ↦ (g.property x y).mpr e
  obtain ⟨k,tr⟩ := terminates (isTree_starGraph _) inv
  have hk : k = 1 := by
    have first : (stage T 0).ncard = 3 := by simp [stage]
    have last : (stage T 1).ncard = 1 := by rw [one,Set.ncard_singleton]
    by_cases h : k = 0
    · subst k
      have : (stage T 0).ncard ≤ 2 := tr.2.2
      omega
    by_contra e
    have : 2 < (stage T 1).ncard := (tr.2.1 1 (by omega)).1
    omega
  subst k
  refine ⟨tr,one,mem_fixedPoints.mpr ?_,by rw [one,Set.ncard_singleton]; decide⟩
  intro g
  have h := (tr.1 1 le_rfl).1.2.1 g 0 (by rw [one]; exact Set.mem_singleton _)
  rwa [one,Set.mem_singleton_iff] at h

/-- K₂: the swap moves both vertices. Stop before the first cut, which would
    incorrectly delete both endpoints. -/
theorem two :
    let T := starGraph (0 : Fin 2)
    Trace (aut T) (isTree_starGraph (0 : Fin 2)) 0 ∧ stage T 1 = ∅ ∧
      (∀ x : Fin 2, x ∉ fixedPoints (aut T) (Fin 2)) ∧
      ∃ q : H T, Central T q ∧ orbit (aut T) q.val.out = stage T 0 := by
  let T := starGraph (0 : Fin 2)
  let p := Equiv.swap (0 : Fin 2) 1
  have edge (x y : Fin 2) : T.Adj x y ↔ x ≠ y := by
    rw [show T = starGraph (0 : Fin 2) from rfl,starGraph_adj]
    exact ⟨And.left,fun h ↦ ⟨h,by omega⟩⟩
  have hp : Preserves T p := fun x y ↦ by simp only [edge,ne_eq,Equiv.apply_eq_iff_eq]
  have hf (x : Fin 2) : x ∉ fixedPoints (aut T) (Fin 2) := by
    intro hx
    have h := (fixed_iff T x).mp hx p hp
    have e : x = 0 ∨ x = 1 := by omega
    rcases e with rfl | rfl
    · exact (by decide : p 0 ≠ 0) h
    · exact (by decide : p 1 ≠ 1) h
  have inv : Invariant (aut T) (Fin 2) T := fun g x y e ↦ (g.property x y).mpr e
  obtain ⟨k,tr⟩ := terminates (isTree_starGraph _) inv
  have size : (stage T 0).ncard = 2 := by simp [stage]
  have hk : k = 0 := by
    by_contra e
    have : 2 < (stage T 0).ncard := (tr.2.1 0 (by omega)).1
    omega
  subst k
  obtain ⟨q,_,_,_,ho,_,hc⟩ := last_edge hf tr
  refine ⟨tr,Set.not_nonempty_iff_eq_empty.mp ?_,hf,q,hc,ho⟩
  exact mt (live_iff (tr.1 0 le_rfl).1).mp (by omega)

end P30.G29Trim.Controls
