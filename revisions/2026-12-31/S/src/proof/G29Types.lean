import ComponentBound
import Colour

/-! G29, lines 319–347. The universe counted here is independent of the input graph. -/
namespace P30.G29Types
open SimpleGraph Coloured
noncomputable section
universe u v w

/-- No permutation of the colour names is allowed. -/
def Same {V : Type u} {W : Type v} (G : SimpleGraph V) (c : V → Bool)
    (H : SimpleGraph W) (d : W → Bool) : Prop :=
  ∃ e : G ≃g H, ∀ x, d (e x) = c x

section
variable {V : Type u} {W : Type v} {X : Type w}
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
  {c : V → Bool} {d : W → Bool} {f : X → Bool}

theorem Same.symm (h : Same G c H d) : Same H d G c := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm, fun x ↦ ?_⟩
  rw [← he, e.apply_symm_apply]

theorem Same.trans (h : Same G c H d) (h' : Same H d K f) : Same G c K f := by
  obtain ⟨e,he⟩ := h
  obtain ⟨p,hp⟩ := h'
  exact ⟨e.trans p, fun x ↦ (hp (e x)).trans (he x)⟩

/-- Collision implies isomorphism even for unrelated choices of roots and orders. -/
theorem collision {r : V} {s : W} {T U : PlaneTree}
    (h : Represents G c r T) (k : Represents H d s U) (he : T.bits = U.bits) :
    Same G c H d := by
  obtain rfl := PlaneTree.bits_injective he
  obtain ⟨e,_,hc⟩ := recover h k
  exact ⟨e,hc⟩
end

/-- Finite labels only. IsTree includes connectedness, hence nonemptiness. -/
structure Labelled (t : ℕ) where
  n : ℕ
  pos : 1 ≤ n
  le : n ≤ t
  G : SimpleGraph (Fin n)
  tree : G.IsTree
  c : Fin n → Bool

def byIso (t : ℕ) : Setoid (Labelled t) where
  r A B := Same A.G A.c B.G B.c
  iseqv := ⟨fun _ ↦ ⟨Iso.refl, fun _ ↦ rfl⟩, fun h ↦ Same.symm h, fun h k ↦ Same.trans h k⟩

abbrev Shape (t : ℕ) := Quotient (byIso t)

variable {t : ℕ}

def shape (A : Labelled t) : Shape t := Quotient.mk (byIso t) A

theorem shape_eq (A B : Labelled t) : shape A = shape B ↔ Same A.G A.c B.G B.c :=
  Quotient.eq

/-- Any finite vertex type can be relabelled without changing its coloured graph. -/
def label {V : Type u} [Finite V] (G : SimpleGraph V) (c : V → Bool)
    (h : G.IsTree) (ht : Nat.card V ≤ t) : Labelled t :=
  let e := (Finite.equivFin V).symm
  { n := Nat.card V
    pos := by have := h.connected.nonempty; exact Nat.card_pos
    le := ht
    G := G.comap e
    tree := (Iso.comap e G).isTree_iff.mpr h
    c := c ∘ e }

theorem label_same {V : Type u} [Finite V] (G : SimpleGraph V) (c : V → Bool)
    (h : G.IsTree) (ht : Nat.card V ≤ t) :
    Same (label G c h ht).G (label G c h ht).c G c :=
  ⟨Iso.comap (Finite.equivFin V).symm G, fun _ ↦ rfl⟩

theorem classify {V : Type u} {W : Type v} [Finite V] [Finite W]
    (G : SimpleGraph V) (c : V → Bool) (h : G.IsTree) (ht : Nat.card V ≤ t)
    (H : SimpleGraph W) (d : W → Bool) (k : H.IsTree) (kt : Nat.card W ≤ t) :
    shape (label G c h ht) = shape (label H d k kt) ↔ Same G c H d := by
  have a := label_same G c h ht
  have b := label_same H d k kt
  rw [shape_eq]
  exact ⟨fun p ↦ a.symm.trans (p.trans b), fun p ↦ a.trans (p.trans b.symm)⟩

/-- Allow any representative and any planar presentation of that representative. -/
def Presents (q : Shape t) (T : PlaneTree) : Prop :=
  ∃ A : Labelled t, shape A = q ∧ ∃ r, Represents A.G A.c r T

theorem presentable (q : Shape t) : ∃ T, Presents q T := by
  let A := q.out
  obtain ⟨r⟩ := A.tree.connected.nonempty
  obtain ⟨T,h⟩ := exists_rep A.G A.c r A.tree
  exact ⟨T,A,q.out_eq,r,h⟩

theorem shape_collision {q p : Shape t} {T U : PlaneTree}
    (h : Presents q T) (k : Presents p U) (he : T.bits = U.bits) : q = p := by
  obtain ⟨A,rfl,_,hA⟩ := h
  obtain ⟨B,rfl,_,hB⟩ := k
  exact (shape_eq A B).mpr (collision hA hB he)

theorem order_le {q : Shape t} {T : PlaneTree} (h : Presents q T) : T.size ≤ t := by
  obtain ⟨A,_,_,hr⟩ := h
  rw [hr.1, Nat.card_fin]
  exact A.le

def encode (T : Shape t → PlaneTree) (h : ∀ q, Presents q (T q)) (q : Shape t) :
    ShortCode t :=
  packCode ⟨(T q).size - 1, by
    have := order_le (h q)
    have : 0 < (T q).size := Nat.succ_pos _
    omega⟩ (T q).bits (T q).bits_length

theorem readback (T : Shape t → PlaneTree) (h : ∀ q, Presents q (T q)) (q : Shape t) :
    List.ofFn (encode T h q).2 = (T q).bits :=
  unpack_packCode _ _ _

theorem encode_injective (T : Shape t → PlaneTree) (h : ∀ q, Presents q (T q)) :
    Function.Injective (encode T h) := by
  intro q p he
  apply shape_collision (h q) (h p)
  rw [← readback T h q, ← readback T h p, he]

def embedding (t : ℕ) : Shape t ↪ ShortCode t :=
  let T := fun q : Shape t ↦ Classical.choose (presentable q)
  let h := fun q : Shape t ↦ Classical.choose_spec (presentable q)
  ⟨encode T h, encode_injective T h⟩

instance finiteShape (t : ℕ) : Finite (Shape t) :=
  Finite.of_injective (embedding t) (embedding t).injective

def C (t : ℕ) := Nat.card (Shape t)

theorem C_le (t : ℕ) : C t ≤ Fintype.card (ShortCode t) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (embedding t) (embedding t).injective

theorem geometric (t : ℕ) :
    C t ≤ ∑ k : Fin t, 2 ^ (1 + 3 * k.val) ∧
    (∑ k : Fin t, 2 ^ (1 + 3 * k.val)) = 2 * (8 ^ t - 1) / 7 ∧
    2 * (8 ^ t - 1) / 7 < 8 ^ t := by
  have e : Fintype.card (ShortCode t) = ∑ k : Fin t, 2 ^ (1 + 3 * k.val) := by
    simp only [ShortCode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.add_comm 1]
  have eq : Fintype.card (ShortCode t) = 2 * (8 ^ t - 1) / 7 := by
    have := shortCode_card t
    omega
  rw [← e, ← eq]
  exact ⟨C_le t,rfl,shortCode_card_lt t⟩

end
end P30.G29Types
