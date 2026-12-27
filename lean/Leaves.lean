import Twins

namespace P30
open SimpleGraph
variable {n : ℕ} {T G : SimpleGraph (Fin n)} {u v : Fin n}

def oldSet (u v : Fin n) : Set (Fin n) := {x | x ≠ u ∧ x ≠ v}

def Leaves (T : SimpleGraph (Fin n)) (u v w : Fin n) : Prop :=
  (∀ x, T.Adj u x ↔ x = w) ∧ (∀ x, T.Adj v x ↔ x = w)

section LeafProofs
variable {w : oldSet u v}

def retract (w : oldSet u v) (x : Fin n) : oldSet u v :=
  if h : x ≠ u ∧ x ≠ v then ⟨x, h⟩ else w

@[simp] theorem retract_old (x : oldSet u v) : retract w x = x := by
  simp [retract, show x.val ≠ u ∧ x.val ≠ v from x.property]

theorem old_connected (h : Leaves T u v w.val) (hc : T.Connected) :
    (T.induce (oldSet u v)).Connected := by
  let H := T.induce (oldSet u v)
  have step {x y : Fin n} (e : T.Adj x y) :
      H.Reachable (retract w x) (retract w y) := by
    by_cases a : x ≠ u ∧ x ≠ v
    · by_cases b : y ≠ u ∧ y ≠ v
      · rw [retract, dif_pos a, retract, dif_pos b]
        exact (show H.Adj ⟨x,a⟩ ⟨y,b⟩ from e).reachable
      have eq : x = w.val := by
        by_cases hy : y = u
        · subst y; exact (h.1 _).mp e.symm
        have : y = v := by by_contra hh; exact b ⟨hy,hh⟩
        subst y; exact (h.2 _).mp e.symm
      rw [eq, retract_old, retract, dif_neg b]
    have eq : y = w.val := by
      by_cases hx : x = u
      · subst x; exact (h.1 _).mp e
      have : x = v := by by_contra hh; exact a ⟨hx,hh⟩
      subst x; exact (h.2 _).mp e
    rw [eq, retract_old, retract, dif_neg a]
  have walk {x y : Fin n} (p : T.Walk x y) :
      H.Reachable (retract w x) (retract w y) := by
    induction p with
    | nil => exact .refl _
    | cons a _ ih => exact (step a).trans ih
  let _ : Nonempty (oldSet u v) := ⟨w⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := hc x.val y.val
  simpa using walk p

theorem tree_of_old (h : Leaves T u v w.val)
    (ht : (T.induce (oldSet u v)).IsTree) : T.IsTree := by
  let inc : T.induce (oldSet u v) →g T := ⟨Subtype.val, fun {_ _} e ↦ e⟩
  have toW (x : Fin n) : T.Reachable x w.val := by
    by_cases hu : x = u
    · subst x; exact ((h.1 _).mpr rfl).reachable
    by_cases hv : x = v
    · subst x; exact ((h.2 _).mpr rfl).reachable
    exact (ht.connected ⟨x,hu,hv⟩ w).map inc
  let _ : Nonempty (Fin n) := ⟨u⟩
  let _ : Nontrivial (Fin n) := ⟨w.val, u, w.property.1⟩
  refine isTree_of_minimal_connected ⟨⟨fun x y ↦ (toW x).trans (toW y).symm⟩, ?_⟩
  intro D dc dl
  have keep (x : Fin n) (hx : ∀ z, T.Adj x z ↔ z = w.val) :
      ∀ z, D.Adj x z ↔ z = w.val := by
    obtain ⟨z, e⟩ := dc.preconnected.exists_adj_of_nontrivial x
    have he := (hx z).mp (dl e)
    subst z
    exact fun y ↦ ⟨fun a ↦ (hx y).mp (dl a), by rintro rfl; exact e⟩
  have hd : Leaves D u v w.val := ⟨keep _ h.1, keep _ h.2⟩
  have back : T.induce (oldSet u v) ≤ D.induce (oldSet u v) :=
    (isTree_iff_minimal_connected.mp ht).2 (old_connected hd dc) (fun _ _ e ↦ dl e)
  intro x y e
  by_cases xu : x = u
  · subst x; exact (hd.1 _).mpr ((h.1 _).mp e)
  by_cases xv : x = v
  · subst x; exact (hd.2 _).mpr ((h.2 _).mp e)
  by_cases yu : y = u
  · subst y; exact ((hd.1 _).mpr ((h.1 _).mp e.symm)).symm
  by_cases yv : y = v
  · subst y; exact ((hd.2 _).mpr ((h.2 _).mp e.symm)).symm
  exact back (show (T.induce (oldSet u v)).Adj ⟨x,xu,xv⟩ ⟨y,yu,yv⟩ from e)

def attach (w : oldSet u v) (H : SimpleGraph (oldSet u v)) : SimpleGraph (Fin n) where
  Adj x y := (∃ a b : oldSet u v, x = a.val ∧ y = b.val ∧ H.Adj a b) ∨
    ((x = u ∨ x = v) ∧ y = w.val) ∨ ((y = u ∨ y = v) ∧ x = w.val)
  symm := by
    constructor
    rintro x y (⟨a,b,rfl,rfl,e⟩ | h | h)
    · exact .inl ⟨b,a,rfl,rfl,e.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless := by
    constructor
    rintro x (⟨a,b,ha,hb,e⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact e.ne (Subtype.ext (ha.symm.trans hb))
    · exact (not_or.mpr w.property) h
    · exact (not_or.mpr w.property) h

theorem attach_leaves (w : oldSet u v) (H : SimpleGraph (oldSet u v)) :
    Leaves (attach w H) u v w.val := by
  constructor
  · intro x
    refine ⟨?_, fun hx ↦ .inr (.inl ⟨.inl rfl, hx⟩)⟩
    rintro (⟨a,b,ha,_,_⟩ | ⟨_,hx⟩ | ⟨_,hw⟩)
    · exact False.elim (a.property.1 ha.symm)
    · exact hx
    · exact False.elim (w.property.1 hw.symm)
  · intro x
    refine ⟨?_, fun hx ↦ .inr (.inl ⟨.inr rfl, hx⟩)⟩
    rintro (⟨a,b,ha,_,_⟩ | ⟨_,hx⟩ | ⟨_,hw⟩)
    · exact False.elim (a.property.2 ha.symm)
    · exact hx
    · exact False.elim (w.property.2 hw.symm)

theorem restrict_attach (w : oldSet u v) (H : SimpleGraph (oldSet u v)) :
    (attach w H).induce (oldSet u v) = H := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  refine ⟨?_, fun h ↦ .inl ⟨x,y,rfl,rfl,h⟩⟩
  rw [induce_adj]
  rintro (⟨a,b,ha,hb,e⟩ | ⟨h,_⟩ | ⟨h,_⟩)
  · rw [show x = a from Subtype.ext ha, show y = b from Subtype.ext hb]; exact e
  · exact False.elim ((not_or.mpr x.property) h)
  · exact False.elim ((not_or.mpr y.property) h)

theorem attach_restrict (h : Leaves T u v w.val) :
    attach w (T.induce (oldSet u v)) = T := by
  apply le_antisymm
  · intro x y he
    rcases he with ⟨a,b,rfl,rfl,e⟩ | ⟨(rfl | rfl),rfl⟩ | ⟨(rfl | rfl),rfl⟩
    · exact e
    · exact (h.1 _).mpr rfl
    · exact (h.2 _).mpr rfl
    · exact ((h.1 _).mpr rfl).symm
    · exact ((h.2 _).mpr rfl).symm
  intro x y e
  by_cases xu : x = u
  · subst x; exact .inr (.inl ⟨.inl rfl,(h.1 _).mp e⟩)
  by_cases xv : x = v
  · subst x; exact .inr (.inl ⟨.inr rfl,(h.2 _).mp e⟩)
  by_cases yu : y = u
  · subst y; exact .inr (.inr ⟨.inl rfl,(h.1 _).mp e.symm⟩)
  by_cases yv : y = v
  · subst y; exact .inr (.inr ⟨.inr rfl,(h.2 _).mp e.symm⟩)
  exact .inl ⟨⟨x,xu,xv⟩,⟨y,yu,yv⟩,rfl,rfl,e⟩

theorem attach_swap (w : oldSet u v) (H : SimpleGraph (oldSet u v)) :
    Preserves (attach w H) (Equiv.swap u v) := by
  have h := attach_leaves w H
  have step (x y : Fin n) (e : (attach w H).Adj x y) :
      (attach w H).Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
    have fix (a : oldSet u v) := Equiv.swap_apply_of_ne_of_ne a.property.1 a.property.2
    rcases e with ⟨a,b,rfl,rfl,he⟩ | ⟨(rfl | rfl),rfl⟩ | ⟨(rfl | rfl),rfl⟩
    · rw [fix a, fix b]; exact .inl ⟨a,b,rfl,rfl,he⟩
    · rw [Equiv.swap_apply_left, fix w]; exact (h.2 _).mpr rfl
    · rw [Equiv.swap_apply_right, fix w]; exact (h.1 _).mpr rfl
    · rw [Equiv.swap_apply_left, fix w]; exact ((h.2 _).mpr rfl).symm
    · rw [Equiv.swap_apply_right, fix w]; exact ((h.1 _).mpr rfl).symm
  exact fun x y ↦ ⟨fun e ↦ by simpa using step _ _ e, step x y⟩

end LeafProofs
abbrev Shared (G : SimpleGraph (Fin n)) (u v : Fin n) :=
  {w : oldSet u v // G.Adj u w.val ∧ G.Adj v w.val}

abbrev Spanning {V : Type} (H : SimpleGraph V) := {T : SimpleGraph V // T ≤ H ∧ T.IsTree}

def extendTree (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (z : Shared G u v × Spanning (G.induce (oldSet u v))) : {T // FixedTree G T} := by
  obtain ⟨⟨w,hw⟩,⟨H,hl,ht⟩⟩ := z
  refine ⟨attach w H, (fixedTree_iff_swap hg).mpr ⟨?_, ?_, attach_swap w H⟩⟩
  · intro x y he
    rcases he with ⟨a,b,rfl,rfl,e⟩ | ⟨(rfl | rfl),rfl⟩ | ⟨(rfl | rfl),rfl⟩
    · exact hl e
    · exact hw.1
    · exact hw.2
    · exact hw.1.symm
    · exact hw.2.symm
  · exact tree_of_old (attach_leaves w H) (by rw [restrict_attach]; exact ht)

theorem extend_bijective (hne : u ≠ v) (old : ∃ x, x ≠ u ∧ x ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) :
    Function.Bijective (extendTree hg) := by
  constructor
  · rintro ⟨⟨w,hw⟩,⟨H,hl,hH⟩⟩ ⟨⟨z,hz⟩,⟨K,kl,hK⟩⟩ he
    have eq : attach w H = attach z K := by
      simpa [extendTree] using congrArg Subtype.val he
    have a := ((attach_leaves w H).1 _).mpr rfl
    rw [eq] at a
    have ew : w = z := Subtype.ext (((attach_leaves z K).1 _).mp a)
    have h := congrArg (fun T : SimpleGraph (Fin n) ↦ T.induce (oldSet u v)) eq
    simp only [restrict_attach] at h
    subst z; subst K; rfl
  · rintro ⟨T,hT⟩
    obtain ⟨leG, ht, hp⟩ := (fixedTree_iff_swap hg).mp hT
    obtain ⟨a, hu, hv, ha, hb⟩ := twin_leaves ht hne hp old
    let z : oldSet u v := ⟨a,hu,hv⟩
    have h : Leaves T u v z.val := ⟨ha,hb⟩
    have tree : (T.induce (oldSet u v)).IsTree :=
      ⟨old_connected h ht.connected, ht.isAcyclic.induce _⟩
    refine ⟨⟨⟨z, leG ((ha a).mpr rfl), leG ((hb a).mpr rfl)⟩,
      ⟨T.induce (oldSet u v), fun _ _ e ↦ leG e, tree⟩⟩, ?_⟩
    exact Subtype.ext (attach_restrict h)

theorem count_pair (hne : u ≠ v) (old : ∃ x, x ≠ u ∧ x ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) :
    count G = Nat.card (Shared G u v) * Nat.card (Spanning (G.induce (oldSet u v))) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (extend_bijective hne old hg)).symm
end P30
