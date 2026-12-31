import Encoding
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! From finite coloured trees to the ordered codes in Encoding. -/

namespace P30.Coloured
open SimpleGraph
universe u v

/-- A concrete rooted, coloured adjacency relation read from a code. -/
structure Frame where
  V : Type
  root : V
  adj : V → V → Prop
  colour : V → Bool

/-- Join the roots, retaining the first root as root of the result. -/
def join (A B : Frame) : Frame where
  V := A.V ⊕ B.V
  root := .inl A.root
  adj
    | .inl a, .inl b => A.adj a b
    | .inr a, .inr b => B.adj a b
    | .inl a, .inr b => a = A.root ∧ b = B.root
    | .inr b, .inl a => a = A.root ∧ b = B.root
  colour := Sum.elim A.colour B.colour

/-- The first child is joined to the root carrying the remaining children. -/
def model : PlaneForest → Bool → Frame
  | .nil, c => ⟨Unit, (), fun _ _ ↦ False, fun _ ↦ c⟩
  | .cons d f g, c => join (model g c) (model f d)

def frame (T : PlaneTree) := model T.children T.colour

/-- A representation is an exact isomorphism, including the root and all colours. -/
def Represents {V : Type u} (G : SimpleGraph V) (colour : V → Bool) (r : V) (T : PlaneTree) : Prop :=
  T.size = Nat.card V ∧ ∃ e : (frame T).V ≃ V, e (frame T).root = r ∧
    (∀ u v, G.Adj (e u) (e v) ↔ (frame T).adj u v) ∧
    ∀ u, colour (e u) = (frame T).colour u

theorem recover {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V → Bool} {d : W → Bool} {u : V} {v : W} {T : PlaneTree}
    (h : Represents G c u T) (h' : Represents H d v T) :
    ∃ e : G ≃g H, e u = v ∧ ∀ a, d (e a) = c a := by
  obtain ⟨_, p, hp, ha, hc⟩ := h
  obtain ⟨_, q, hq, hb, hd⟩ := h'
  let f := p.symm.trans q
  have hf : ∀ {a b}, H.Adj (f a) (f b) ↔ G.Adj a b := by
    intro a b
    obtain ⟨a, rfl⟩ := p.surjective a
    obtain ⟨b, rfl⟩ := p.surjective b
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply, ha, hb]
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · change q (p.symm u) = v
    rw [← hp, p.symm_apply_apply, hq]
  · intro a
    change d (q (p.symm a)) = c a
    rw [hd, ← hc, p.apply_symm_apply]

/-- Removing a bridge at the root gives two smaller trees, with precisely one cross edge. -/
structure Parts {V : Type u} (G : SimpleGraph V) (r : V) where
  A : Type u
  B : Type u
  finiteA : Finite A
  finiteB : Finite B
  L : SimpleGraph A
  R : SimpleGraph B
  a : A
  b : B
  e : A ⊕ B ≃ V
  root : e (.inl a) = r
  treeL : L.IsTree
  treeR : R.IsTree
  left : ∀ u v, G.Adj (e (.inl u)) (e (.inl v)) ↔ L.Adj u v
  right : ∀ u v, G.Adj (e (.inr u)) (e (.inr v)) ↔ R.Adj u v
  cross : ∀ u v, G.Adj (e (.inl u)) (e (.inr v)) ↔ u = a ∧ v = b

theorem split {V : Type u} [Finite V] [Nontrivial V] (G : SimpleGraph V) (h : G.IsTree)
    (r : V) : Nonempty (Parts G r) := by
  obtain ⟨s, hrs⟩ := h.connected.preconnected.exists_adj_of_nontrivial r
  let D := G.deleteEdges {s(r,s)}
  let A := D.connectedComponentMk r
  let B := D.connectedComponentMk s
  have hab : A ≠ B := by
    intro he
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic hrs))
      (ConnectedComponent.exact he)
  have cover : ∀ x, D.connectedComponentMk x = A ∨ D.connectedComponentMk x = B := by
    intro x
    have hr := h.connected.preconnected r x
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl rfl
    | @tail u v _ huv ih =>
      by_cases hh : s(u,v) = s(r,s)
      · rcases Sym2.eq_iff.mp hh with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hd : D.Adj u v := deleteEdges_adj.mpr ⟨huv, hh⟩
        rw [← ConnectedComponent.connectedComponentMk_eq_of_adj hd]
        exact ih
  let f : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  have hf : Function.Bijective f := by
    constructor
    · rintro (u|u) (v|v) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · have he' : u.val = v.val := he
        exact (hab (u.property.symm.trans ((congrArg D.connectedComponentMk he').trans
          v.property))).elim
      · have he' : u.val = v.val := he
        exact (hab (v.property.symm.trans ((congrArg D.connectedComponentMk he'.symm).trans
          u.property))).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    · intro v
      rcases cover v with hv | hv
      · exact ⟨.inl ⟨v,hv⟩, rfl⟩
      · exact ⟨.inr ⟨v,hv⟩, rfl⟩
  have tree (C : D.ConnectedComponent) : (G.induce C.supp).IsTree := by
    refine ⟨Connected.mono ?_ C.connected_toSimpleGraph, h.isAcyclic.induce _⟩
    exact fun _ _ huv ↦ (deleteEdges_adj.mp huv).1
  refine ⟨⟨A, B, inferInstance, inferInstance, G.induce A.supp, G.induce B.supp, ⟨r,rfl⟩,
    ⟨s,rfl⟩, Equiv.ofBijective f hf, rfl, tree A, tree B, fun _ _ ↦ Iff.rfl,
    fun _ _ ↦ Iff.rfl, ?_⟩⟩
  intro u v
  change G.Adj u.val v.val ↔ u = ⟨r,rfl⟩ ∧ v = ⟨s,rfl⟩
  constructor
  · intro huv
    have he : s(u.val,v.val) = s(r,s) := by
      by_contra hn
      have hd : D.Adj u.val v.val := deleteEdges_adj.mpr ⟨huv, hn⟩
      exact hab ((show D.connectedComponentMk u.val = A from u.property).symm.trans
        ((ConnectedComponent.connectedComponentMk_eq_of_adj hd).trans v.property))
    rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, _⟩
    · exact ⟨Subtype.ext hu, Subtype.ext hv⟩
    · exact (hab ((show D.connectedComponentMk u.val = A from u.property).symm.trans
        (congrArg D.connectedComponentMk hu))).elim
  · rintro ⟨rfl, rfl⟩
    exact hrs

theorem parts_card {V : Type u} {G : SimpleGraph V} {r : V} (P : Parts G r) :
    Nat.card V = Nat.card P.A + Nat.card P.B := by
  have := P.finiteA
  have := P.finiteB
  rw [← Nat.card_congr P.e, Nat.card_sum]

/-- Add the second tree as first child of the root of the first tree. -/
theorem combine {V : Type u} {G : SimpleGraph V} {r : V} (P : Parts G r)
    (colour : V → Bool) {U W : PlaneTree}
    (hu : Represents P.L (fun x ↦ colour (P.e (.inl x))) P.a U)
    (hw : Represents P.R (fun y ↦ colour (P.e (.inr y))) P.b W) :
    Represents G colour r ⟨U.colour, .cons W.colour W.children U.children⟩ := by
  obtain ⟨hU, p, hp, hL, hc⟩ := hu
  obtain ⟨hW, q, hq, hR, hd⟩ := hw
  constructor
  · rw [parts_card P, ← hU, ← hW]
    simp only [PlaneTree.size, PlaneForest.size]
    omega
  · let e := (Equiv.sumCongr p q).trans P.e
    change ∃ f : (frame U).V ⊕ (frame W).V ≃ V, _
    refine ⟨e, ?_, ?_, ?_⟩
    · change P.e (.inl (p (frame U).root)) = r
      rw [hp, P.root]
    · rintro (a|a) (b|b)
      · exact (P.left _ _).trans (hL _ _)
      · change G.Adj (P.e (.inl (p a))) (P.e (.inr (q b))) ↔
          a = (frame U).root ∧ b = (frame W).root
        rw [P.cross, ← hp, ← hq]
        exact and_congr p.injective.eq_iff q.injective.eq_iff
      · change G.Adj (P.e (.inr (q a))) (P.e (.inl (p b))) ↔
          b = (frame U).root ∧ a = (frame W).root
        rw [adj_comm, P.cross, ← hp, ← hq]
        exact and_congr p.injective.eq_iff q.injective.eq_iff
      · exact (P.right _ _).trans (hR _ _)
    · rintro (a|b)
      · exact hc a
      · exact hd b

theorem exists_rep_size (n : ℕ) :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (colour : V → Bool) (r : V),
      Nat.card V = n → G.IsTree → ∃ T, Represents G colour r T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G colour r hcard hG
    rcases subsingleton_or_nontrivial V with hs | hn
    · have : Nonempty V := ⟨r⟩
      let e : Unit ≃ V := ⟨fun _ ↦ r, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
      refine ⟨⟨colour r, .nil⟩, Nat.card_unique.symm, e, rfl, ?_, fun _ ↦ rfl⟩
      intro a b
      change G.Adj r r ↔ False
      simp
    · obtain ⟨P⟩ := split G hG r
      have hA := P.finiteA
      have hB := P.finiteB
      have nA : Nonempty P.A := ⟨P.a⟩
      have nB : Nonempty P.B := ⟨P.b⟩
      have ha : 0 < Nat.card P.A := Nat.card_pos
      have hb : 0 < Nat.card P.B := Nat.card_pos
      have hp := parts_card P
      obtain ⟨U, hU⟩ := ih (Nat.card P.A) (by omega) P.L (fun v ↦ colour (P.e (.inl v)))
        P.a rfl P.treeL
      obtain ⟨W, hW⟩ := ih (Nat.card P.B) (by omega) P.R (fun v ↦ colour (P.e (.inr v)))
        P.b rfl P.treeR
      exact ⟨_, combine P colour hU hW⟩

/-- Every choice of root and colouring admits a representation of exactly the same order. -/
theorem exists_rep {V : Type u} [Finite V] (G : SimpleGraph V) (colour : V → Bool)
    (r : V) (hG : G.IsTree) : ∃ T, Represents G colour r T :=
  exists_rep_size _ G colour r rfl hG

end P30.Coloured
