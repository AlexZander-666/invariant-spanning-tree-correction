import G29TypesControls

namespace P30.G29Types
open SimpleGraph Coloured Real
set_option pp.fullNames true

example (t : ℕ) : Nonempty (Shape t ↪ ShortCode t) := ⟨embedding t⟩
example {V : Type*} [Fintype V] (F : SimpleGraph V) (c : V → Bool)
    (h : Rigid F c) (t : ℕ) :
    (Nat.card (Trees F) : ℝ) ≤ (C t : ℝ) + (Fintype.card V : ℝ) / ((t : ℝ)+1) :=
  component_count h t
example {N : ℕ} {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}
    (h : 512 ≤ N) (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) :
    let t := ⌊log (N : ℝ) / log 2 / 6⌋₊
    let a := Nat.card (Trees (missingOld G e))
    (a : ℝ) ≤ C t + (N : ℝ) / ((t : ℝ) + 1) ∧
    (C t : ℝ) + (N : ℝ) / ((t : ℝ) + 1) ≤ √(N : ℝ) + 6 * log 2 * N / log N := by
  rw [← (cutoff h).1]
  exact manuscript h hg e

#check P30.G29Types.Same
#print axioms P30.G29Types.Same
#check P30.G29Types.Same.symm
#print axioms P30.G29Types.Same.symm
#check P30.G29Types.Same.trans
#print axioms P30.G29Types.Same.trans
#check P30.G29Types.collision
#print axioms P30.G29Types.collision
#check P30.G29Types.Labelled
#print axioms P30.G29Types.Labelled
#check P30.G29Types.byIso
#print axioms P30.G29Types.byIso
#check P30.G29Types.Shape
#print axioms P30.G29Types.Shape
#check P30.G29Types.shape
#print axioms P30.G29Types.shape
#check P30.G29Types.shape_eq
#print axioms P30.G29Types.shape_eq
#check P30.G29Types.label
#print axioms P30.G29Types.label
#check P30.G29Types.label_same
#print axioms P30.G29Types.label_same
#check P30.G29Types.classify
#print axioms P30.G29Types.classify
#check P30.G29Types.Presents
#print axioms P30.G29Types.Presents
#check P30.G29Types.presentable
#print axioms P30.G29Types.presentable
#check P30.G29Types.shape_collision
#print axioms P30.G29Types.shape_collision
#check P30.G29Types.order_le
#print axioms P30.G29Types.order_le
#check P30.G29Types.encode
#print axioms P30.G29Types.encode
#check P30.G29Types.readback
#print axioms P30.G29Types.readback
#check P30.G29Types.encode_injective
#print axioms P30.G29Types.encode_injective
#check P30.G29Types.embedding
#print axioms P30.G29Types.embedding
#check P30.G29Types.finiteShape
#print axioms P30.G29Types.finiteShape
#check P30.G29Types.C
#print axioms P30.G29Types.C
#check P30.G29Types.C_le
#print axioms P30.G29Types.C_le
#check P30.G29Types.geometric
#print axioms P30.G29Types.geometric
#check P30.G29Types.geometric_real
#print axioms P30.G29Types.geometric_real
#check P30.G29Types.Small
#print axioms P30.G29Types.Small
#check P30.G29Types.actual
#print axioms P30.G29Types.actual
#check P30.G29Types.actual_injective
#print axioms P30.G29Types.actual_injective
#check P30.G29Types.small_le
#print axioms P30.G29Types.small_le
#check P30.G29Types.component_count
#print axioms P30.G29Types.component_count
#check P30.G29Types.coarse_count
#print axioms P30.G29Types.coarse_count
#check P30.G29Types.cutoff
#print axioms P30.G29Types.cutoff
#check P30.G29Types.manuscript
#print axioms P30.G29Types.manuscript
#check P30.G29Types.C_zero
#print axioms P30.G29Types.C_zero
#check P30.G29Types.point
#print axioms P30.G29Types.point
#check P30.G29Types.point_injective
#print axioms P30.G29Types.point_injective
#check P30.G29Types.point_bits
#print axioms P30.G29Types.point_bits
#check P30.G29Types.C_one
#print axioms P30.G29Types.C_one
#check P30.G29Types.unused_type
#print axioms P30.G29Types.unused_type
#check P30.G29Types.edge
#print axioms P30.G29Types.edge
#check P30.G29Types.edge_tree
#print axioms P30.G29Types.edge_tree
#check P30.G29Types.pair
#print axioms P30.G29Types.pair
#check P30.G29Types.rootMap
#print axioms P30.G29Types.rootMap
#check P30.G29Types.pair_rep
#print axioms P30.G29Types.pair_rep
#check P30.G29Types.reroot
#print axioms P30.G29Types.reroot
#check P30.G29Types.extra_marker
#print axioms P30.G29Types.extra_marker
#check P30.G29Types.sentinel_test
#print axioms P30.G29Types.sentinel_test
#check P30.G29Types.Labelled.mk
#print axioms P30.G29Types.Labelled.mk
#check P30.G29Types.Labelled.n
#print axioms P30.G29Types.Labelled.n
#check P30.G29Types.Labelled.pos
#print axioms P30.G29Types.Labelled.pos
#check P30.G29Types.Labelled.le
#print axioms P30.G29Types.Labelled.le
#check P30.G29Types.Labelled.G
#print axioms P30.G29Types.Labelled.G
#check P30.G29Types.Labelled.tree
#print axioms P30.G29Types.Labelled.tree
#check P30.G29Types.Labelled.c
#print axioms P30.G29Types.Labelled.c
end P30.G29Types
