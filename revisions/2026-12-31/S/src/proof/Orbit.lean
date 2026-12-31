import Target
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Orbit representatives, equivariant parents and invariant trees in §4. -/

namespace P30.Orbit

open SimpleGraph MulAction

variable (Γ V : Type*) [Group Γ] [MulAction Γ V]

abbrev Fixed := ↥(fixedPoints Γ V)

abbrev Q := Quotient (orbitRel Γ V)

/-- Non-singleton orbits, indexed by the actual orbit quotient. -/
abbrev Moving := {q : Q Γ V // q.out ∉ fixedPoints Γ V}

def Equivariant (p : V → V) : Prop := ∀ (g : Γ) (x : V), p (g • x) = g • p x

def Invariant (T : SimpleGraph V) : Prop :=
  ∀ (g : Γ) ⦃x y : V⦄, T.Adj x y → T.Adj (g • x) (g • y)

variable {Γ V}

theorem eq_of_reps {p q : V → V} (hp : Equivariant Γ V p) (hq : Equivariant Γ V q)
    (h : ∀ a : Q Γ V, p a.out = q a.out) : p = q := by
  funext x
  let a : Q Γ V := Quotient.mk _ x
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact a.out_eq.symm))
  change g • a.out = x at hg
  rw [← hg, hp, hq, h a]

theorem eq_of_moving_reps {p q : V → V} (hp : Equivariant Γ V p) (hq : Equivariant Γ V q)
    (h : ∀ a : Moving Γ V, p a.val.out = q a.val.out)
    {x : V} (hx : x ∉ fixedPoints Γ V) : p x = q x := by
  let a : Q Γ V := Quotient.mk _ x
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact a.out_eq.symm))
  change g • a.out = x at hg
  have ha : a.out ∉ fixedPoints Γ V := by
    intro hf
    have he : x = a.out := hg.symm.trans (mem_fixedPoints.mp hf g)
    exact hx (he.symm ▸ hf)
  rw [← hg, hp, hq, show p a.out = q a.out from h ⟨a,ha⟩]

theorem fixed_image {p : V → V} (hp : Equivariant Γ V p) {x : V}
    (hx : x ∈ fixedPoints Γ V) : p x ∈ fixedPoints Γ V := by
  exact mem_fixedPoints.mpr fun g ↦ by rw [← hp, mem_fixedPoints.mp hx g]

theorem orbit_split (Γ V : Type*) [Group Γ] [MulAction Γ V] [Finite V] :
    Nat.card (Fixed Γ V) + 2 * Nat.card (Moving Γ V) ≤ Nat.card V := by
  classical
  have hex (q : Moving Γ V) : ∃ g : Γ, g • q.val.out ≠ q.val.out := by
    by_contra! h
    exact q.property (mem_fixedPoints.mpr h)
  choose g hg using hex
  let s (q : Moving Γ V) (b : Bool) := if b then g q • q.val.out else q.val.out
  have hs (q : Moving Γ V) (b : Bool) : Quotient.mk (orbitRel Γ V) (s q b) = q.val := by
    cases b with
    | false => exact q.val.out_eq
    | true =>
      exact (Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g q, rfl⟩))).trans q.val.out_eq
  have hmov (q : Moving Γ V) (b : Bool) : s q b ∉ fixedPoints Γ V := by
    cases b with
    | false => exact q.property
    | true =>
      intro h
      have he := mem_fixedPoints.mp h (g q)⁻¹
      simp [s] at he
      exact hg q he.symm
  let pack : Fixed Γ V ⊕ Bool × Moving Γ V → V :=
    Sum.elim Subtype.val (fun z ↦ s z.2 z.1)
  have hi : Function.Injective pack := by
    rintro (x | ⟨b,q⟩) (y | ⟨c,r⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hmov r c (h ▸ x.property : pack (.inr (c,r)) ∈ fixedPoints Γ V)).elim
    · exact (hmov q b (h.symm ▸ y.property : pack (.inr (b,q)) ∈ fixedPoints Γ V)).elim
    · change s q b = s r c at h
      have he : q = r := Subtype.ext (by rw [← hs q b, h, hs])
      subst r
      cases b <;> cases c
      · rfl
      · exact (hg q h.symm).elim
      · exact (hg q h).elim
      · rfl
  have h := Nat.card_le_card_of_injective pack hi
  rw [Nat.card_sum, Nat.card_prod, show Nat.card Bool = 2 by simp] at h
  exact h

theorem moving_le (Γ V : Type*) [Group Γ] [MulAction Γ V] [Finite V] :
    2 * Nat.card (Moving Γ V) ≤ Nat.card V - Nat.card (Fixed Γ V) := by
  have := orbit_split Γ V
  omega

variable {T U : SimpleGraph V}

/-- The unique simple path in the actual tree. -/
noncomputable def route (ht : T.IsTree) (r x : V) : T.Walk r x :=
  (ht.existsUnique_path r x).exists.choose

theorem route_path (ht : T.IsTree) (r x : V) : (route ht r x).IsPath :=
  (ht.existsUnique_path r x).exists.choose_spec

noncomputable def parent (ht : T.IsTree) (r x : V) := (route ht r x).penultimate

theorem parent_adj (ht : T.IsTree) {r x : V} (hx : x ≠ r) : T.Adj x (parent ht r x) :=
  (Walk.adj_penultimate (p := route ht r x) fun h ↦ hx h.eq.symm).symm

theorem parent_of_adj (ht : T.IsTree) (r : V) {x y : V} (h : T.Adj x y) :
    parent ht r x = y ∨ parent ht r y = x := by
  by_cases hy : y ∈ (route ht r x).support
  · exact Or.inl (ht.isAcyclic.eq_penultimate_of_adj_end (route_path ht r x) h hy).symm
  · have hx := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (route_path ht r y) (route_path ht r x) h.symm hy
    exact Or.inr (ht.isAcyclic.eq_penultimate_of_adj_end (route_path ht r y) h.symm hx).symm

abbrev actHom (h : Invariant Γ V T) (g : Γ) : T →g T :=
  ⟨(g • ·), fun ha ↦ h g ha⟩

theorem route_map (ht : T.IsTree) (h : Invariant Γ V T) (g : Γ) (r x : V)
    {r' x' : V} (hr : g • r = r') (hx : g • x = x') :
    ((route ht r x).map (actHom h g)).copy hr hx = route ht r' x' := by
  apply (ht.existsUnique_path r' x').unique _ (route_path ht r' x')
  rw [Walk.isPath_copy]
  exact Walk.IsPath.map (MulAction.injective g) (route_path ht r x)

theorem parent_map (ht : T.IsTree) (h : Invariant Γ V T) (g : Γ) (r x : V) :
    parent ht (g • r) (g • x) = g • parent ht r x := by
  unfold parent Walk.penultimate
  rw [← route_map ht h g r x rfl rfl, Walk.getVert_copy, Walk.length_copy, Walk.length_map,
    Walk.getVert_map]
  rfl

theorem parent_eqvt (ht : T.IsTree) (h : Invariant Γ V T) (r : Fixed Γ V) :
    Equivariant Γ V (parent ht r.val) := by
  intro g x
  have e := parent_map ht h g r.val x
  rwa [mem_fixedPoints.mp r.property g] at e

theorem route_fixed (ht : T.IsTree) (h : Invariant Γ V T) (r x : Fixed Γ V) :
    ∀ v ∈ (route ht r.val x.val).support, v ∈ fixedPoints Γ V := by
  intro v hv
  obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  apply mem_fixedPoints.mpr
  intro g
  have e := route_map ht h g r.val x.val (mem_fixedPoints.mp r.property g)
    (mem_fixedPoints.mp x.property g)
  have e' := congrArg (fun w ↦ w.getVert i) e
  rw [Walk.getVert_copy, Walk.getVert_map] at e'
  exact e'

theorem fixed_tree (ht : T.IsTree) (h : Invariant Γ V T) (r : Fixed Γ V) :
    (T.induce (fixedPoints Γ V)).IsTree := by
  let _ : Nonempty (Fixed Γ V) := ⟨r⟩
  refine ⟨⟨?_⟩, ht.isAcyclic.induce _⟩
  intro u v
  exact ⟨(route ht u.val v.val).induce (fixedPoints Γ V) (route_fixed ht h u v)⟩


/-- A parent edge is recovered either from the fixed subtree or from a moving representative. -/
theorem recover_le (ht : T.IsTree) (hu : U.IsTree) (it : Invariant Γ V T) (iu : Invariant Γ V U)
    (r : Fixed Γ V) (hf : T.induce (fixedPoints Γ V) = U.induce (fixedPoints Γ V))
    (hp : ∀ a : Moving Γ V, parent ht r.val a.val.out = parent hu r.val a.val.out) :
    T ≤ U := by
  have edge (x y : V) (h : T.Adj x y) (he : parent ht r.val x = y) : U.Adj x y := by
    by_cases hx : x ∈ fixedPoints Γ V
    · have hy : y ∈ fixedPoints Γ V := he ▸ fixed_image (parent_eqvt ht it r) hx
      have ha : (T.induce (fixedPoints Γ V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := h
      rw [hf] at ha
      exact ha
    · have hv := eq_of_moving_reps (parent_eqvt ht it r) (parent_eqvt hu iu r) hp hx
      rw [← he, hv]
      exact parent_adj hu (fun e ↦ hx (e.symm ▸ r.property))
  intro x y h
  rcases parent_of_adj ht r.val h with hx | hy
  · exact edge x y h hx
  · exact (edge y x h.symm hy).symm

abbrev TreeSpace (W : Type*) := {T : SimpleGraph W // T.IsTree}

variable {ι : Type*}

/-- Counting any family of distinct invariant spanning trees, even without imposing
containment in an ambient graph. -/
theorem rooted_count [Finite V] (A : ι → SimpleGraph V) (hi : Function.Injective A)
    (ht : ∀ i, (A i).IsTree) (ha : ∀ i, Invariant Γ V (A i)) (r : Fixed Γ V) :
    Nat.card ι ≤ Nat.card (TreeSpace (Fixed Γ V)) * Nat.card V ^ Nat.card (Moving Γ V) := by
  let code (i : ι) : TreeSpace (Fixed Γ V) × (Moving Γ V → V) :=
    (⟨(A i).induce (fixedPoints Γ V), fixed_tree (ht i) (ha i) r⟩,
      fun q ↦ parent (ht i) r.val q.val.out)
  have hc : Function.Injective code := by
    intro i j h
    apply hi
    have hf := congrArg (fun z ↦ z.1.val) h
    have hp (a : Moving Γ V) := congrFun (congrArg Prod.snd h) a
    exact le_antisymm (recover_le (ht i) (ht j) (ha i) (ha j) r hf hp)
      (recover_le (ht j) (ht i) (ha j) (ha i) r hf.symm (fun q ↦ (hp q).symm))
  have h := Nat.card_le_card_of_injective code hc
  rwa [Nat.card_prod, Nat.card_fun] at h

theorem tree_count_one {W : Type*} [Finite W] (h : Nat.card W ≤ 1) :
    Nat.card (TreeSpace W) ≤ 1 := by
  have hw := Finite.card_le_one_iff_subsingleton.mp h
  apply Finite.card_le_one_iff_subsingleton.mpr
  constructor
  intro a b
  apply Subtype.ext
  apply SimpleGraph.ext
  funext x y
  have e : x = y := hw.elim _ _
  subst y
  exact propext ⟨fun ha ↦ (ha.ne rfl).elim, fun hb ↦ (hb.ne rfl).elim⟩

theorem orbit_power {n f h : ℕ} (hn : 8 ≤ n) (hf : f + 3 ≤ n) (hs : f + 2 * h ≤ n) :
    f ^ (f - 2) * n ^ h ≤ n ^ (n - 4) := by
  calc
    _ ≤ n ^ (f - 2) * n ^ h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = n ^ (f - 2 + h) := (pow_add _ _ _).symm
    _ ≤ n ^ (n - 4) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Only Cayley's estimate on at least two fixed vertices is an external counting input. -/
theorem rooted_bound [Finite V] (A : ι → SimpleGraph V) (hi : Function.Injective A)
    (ht : ∀ i, (A i).IsTree) (ha : ∀ i, Invariant Γ V (A i)) (r : Fixed Γ V)
    (hn : 8 ≤ Nat.card V) (hf : Nat.card (Fixed Γ V) + 3 ≤ Nat.card V)
    (hc : 2 ≤ Nat.card (Fixed Γ V) →
      Nat.card (TreeSpace (Fixed Γ V)) ≤ Nat.card (Fixed Γ V) ^ (Nat.card (Fixed Γ V) - 2)) :
    Nat.card ι ≤ Nat.card V ^ (Nat.card V - 4) := by
  apply (rooted_count A hi ht ha r).trans
  refine le_trans (Nat.mul_le_mul_right _ ?_) (orbit_power hn hf (orbit_split Γ V))
  by_cases h : 2 ≤ Nat.card (Fixed Γ V)
  · exact hc h
  rw [show Nat.card (Fixed Γ V) - 2 = 0 by omega, pow_zero]
  exact tree_count_one (by omega)

/-- A nonempty invariant subtree, expressed by closure under the unique paths. -/
def Stable (Γ : Type*) [Group Γ] [MulAction Γ V] (ht : T.IsTree) (S : Set V) : Prop :=
  S.Nonempty ∧ (∀ (g : Γ) (x : V), x ∈ S → g • x ∈ S) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ (route ht x y).support, z ∈ S

/-- Remove all leaves simultaneously. -/
def trim (T : SimpleGraph V) (S : Set V) : Set V :=
  {x | x ∈ S ∧ ∃ y ∈ S, ∃ z ∈ S, T.Adj x y ∧ T.Adj x z ∧ y ≠ z}

theorem internal_mem_trim {x y z : V} {S : Set V} {p : T.Walk x y} (hp : p.IsPath)
    (hs : ∀ v ∈ p.support, v ∈ S) (hz : z ∈ p.support) (hx : x ≠ z) (hy : y ≠ z) :
    z ∈ trim T S := by
  obtain ⟨a, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
  have ha := a.adj_penultimate (Walk.not_nil_of_ne hx)
  have hb := b.adj_snd (Walk.not_nil_of_ne hy.symm)
  have hpa : a.penultimate ∈ a.support := a.getVert_mem_support _
  have hpb : b.snd ∈ b.support := b.getVert_mem_support _
  refine ⟨hs z hz, a.penultimate, hs _ ?_, b.snd, hs _ ?_, ha.symm, hb,
    hp.ne_of_mem_support_of_append hb.ne.symm hpa hpb⟩
  · rw [Walk.support_append]
    exact List.mem_append_left _ hpa
  · rw [Walk.support_append]
    exact List.mem_append_right _ (b.snd_mem_tail_support (Walk.not_nil_of_ne hy.symm))

theorem trim_stable {ht : T.IsTree} (ha : Invariant Γ V T) {S : Set V} (hs : Stable Γ ht S)
    (hne : (trim T S).Nonempty) : Stable Γ ht (trim T S) := by
  refine ⟨hne, ?_, ?_⟩
  · rintro g x ⟨hx, y, hy, z, hz, hxy, hxz, hyz⟩
    exact ⟨hs.2.1 g x hx, g • y, hs.2.1 g y hy, g • z, hs.2.1 g z hz,
      ha g hxy, ha g hxz, fun e ↦ hyz (MulAction.injective g e)⟩
  · intro x hx y hy z hz
    by_cases h : x = z
    · exact h ▸ hx
    by_cases h' : y = z
    · exact h' ▸ hy
    exact internal_mem_trim (route_path ht x y) (hs.2.2 x hx.1 y hy.1) hz h h'

theorem stable_tree {ht : T.IsTree} {S : Set V} (hs : Stable Γ ht S) : (T.induce S).IsTree := by
  let _ : Nonempty S := hs.1.to_subtype
  refine ⟨⟨?_⟩, ht.isAcyclic.induce _⟩
  intro u v
  exact ⟨(route ht u.val v.val).induce S (hs.2.2 _ u.property _ v.property)⟩

theorem trim_proper [Finite V] {ht : T.IsTree} {S : Set V} (hs : Stable Γ ht S)
    [Nontrivial S] : trim T S ⊂ S := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨x,hx⟩ := (stable_tree hs).exists_vert_degree_one_of_nontrivial
  refine ⟨fun _ h ↦ h.1, fun h ↦ ?_⟩
  obtain ⟨_,y,hy,z,hz,hay,haz,hn⟩ := h x.property
  have u := degree_eq_one_iff_existsUnique_adj.mp hx
  exact hn (congrArg Subtype.val (u.unique
    (show (T.induce S).Adj x ⟨y,hy⟩ from hay) (show (T.induce S).Adj x ⟨z,hz⟩ from haz)))

theorem adj_of_trim_empty {x y : V} {S : Set V} (p : T.Walk x y) (hp : p.IsPath)
    (hs : ∀ v ∈ p.support, v ∈ S) (he : ¬(trim T S).Nonempty) (h : x ≠ y) :
    T.Adj x y := by
  have ha := p.adj_snd (Walk.not_nil_of_ne h)
  by_cases h' : y = p.snd
  · exact h'.symm ▸ ha
  exact (he ⟨p.snd, internal_mem_trim hp hs (p.getVert_mem_support 1) ha.ne h'⟩).elim

theorem invariant_edge [Finite V] (ht : T.IsTree) (ha : Invariant Γ V T)
    (hf : ∀ x : V, x ∉ fixedPoints Γ V) :
    ∃ r s : V, T.Adj r s ∧ ∀ g : Γ, g • r = r ∧ g • s = s ∨ g • r = s ∧ g • s = r := by
  classical
  let P (n : ℕ) := ∃ S : Set V, Stable Γ ht S ∧ S.ncard = n
  have hP : ∃ n, P n := by
    refine ⟨Set.univ.ncard, Set.univ, ?_, rfl⟩
    exact ⟨⟨ht.connected.nonempty.some, trivial⟩, fun _ _ _ ↦ trivial,
      fun _ _ _ _ _ _ ↦ trivial⟩
  obtain ⟨S, hs, hmin⟩ := Nat.find_spec hP
  obtain ⟨r, hr⟩ := hs.1
  have hm : ∃ g : Γ, g • r ≠ r := by
    by_contra! h
    exact hf r (mem_fixedPoints.mpr h)
  obtain ⟨g, hg⟩ := hm
  let s := g • r
  have hsr : s ≠ r := hg
  have hss : s ∈ S := hs.2.1 g r hr
  let _ : Nontrivial S := ⟨⟨⟨s,hss⟩, ⟨r,hr⟩, fun e ↦ hsr (congrArg Subtype.val e)⟩⟩
  have he : ¬(trim T S).Nonempty := by
    intro h
    have hl := Nat.find_min' hP (show P (trim T S).ncard from
      ⟨trim T S, trim_stable ha hs h, rfl⟩)
    exact (Set.ncard_lt_ncard (trim_proper hs)).not_ge (hmin ▸ hl)
  have adj (x : V) (hx : x ∈ S) (hne : r ≠ x) : T.Adj r x :=
    adj_of_trim_empty _ (route_path ht r x) (hs.2.2 r hr x hx) he hne
  have hrs := adj s hss hsr.symm
  have two (x : V) (hx : x ∈ S) : x = r ∨ x = s := by
    by_cases h : x = r
    · exact Or.inl h
    right
    by_contra hx'
    exact he ⟨r, hr, x, hx, s, hss, adj x hx (Ne.symm h), hrs, hx'⟩
  refine ⟨r,s,hrs,fun a ↦ ?_⟩
  have hne : a • r ≠ a • s := fun e ↦ hsr.symm (MulAction.injective a e)
  rcases two _ (hs.2.1 a r hr) with h₁ | h₁ <;> rcases two _ (hs.2.1 a s hss) with h₂ | h₂
  · exact (hne (h₁.trans h₂.symm)).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁,h₂⟩
  · exact (hne (h₁.trans h₂.symm)).elim

theorem parent_reverse (ht : T.IsTree) (r x : V) :
    parent ht r x = (route ht x r).snd := by
  have h := (ht.existsUnique_path x r).unique (route_path ht r x).reverse (route_path ht x r)
  rw [← h, Walk.snd_reverse]
  rfl

theorem parent_change_aux (ht : T.IsTree) {r s x : V}
    (ha : T.Adj r s) (hx : x ≠ r) (he : r ∈ (route ht x s).support) :
    parent ht r x = parent ht s x := by
  rw [parent_reverse, parent_reverse ht s]
  apply ht.isAcyclic.eq_snd_of_adj_start (route_path ht x s)
    ((route ht x r).adj_snd (Walk.not_nil_of_ne hx))
  rw [ht.isAcyclic.path_concat (route_path ht x r) (route_path ht x s) ha he,
    Walk.support_concat]
  exact List.mem_append_left _ ((route ht x r).getVert_mem_support 1)

theorem parent_change (ht : T.IsTree) {r s x : V}
    (ha : T.Adj r s) (hr : x ≠ r) (hs : x ≠ s) : parent ht r x = parent ht s x := by
  by_cases h : r ∈ (route ht x s).support
  · exact parent_change_aux ht ha hr h
  · have e := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (route_path ht x r) (route_path ht x s) ha h
    exact (parent_change_aux ht ha.symm hs e).symm

theorem parent_root (ht : T.IsTree) (r : V) : parent ht r r = r := by
  unfold parent
  rw [(ht.existsUnique_path r r).unique (route_path ht r r) Walk.IsPath.nil]
  rfl

theorem parent_adj_root (ht : T.IsTree) {r s : V} (h : T.Adj r s) :
    parent ht r s = r :=
  (ht.isAcyclic.eq_penultimate_of_adj_end (route_path ht r s) h.symm
    (route ht r s).start_mem_support).symm

/-- A central two-point orbit is encoded by a single orbit index. -/
def Central (T : SimpleGraph V) (q : Moving Γ V) : Prop :=
  ∃ s : V, T.Adj q.val.out s ∧ ∀ g : Γ, g • q.val.out = q.val.out ∨ g • q.val.out = s

theorem central_exists [Finite V] (ht : T.IsTree) (ha : Invariant Γ V T)
    (hf : ∀ x : V, x ∉ fixedPoints Γ V) : ∃ q : Moving Γ V, Central T q := by
  obtain ⟨r,s,hrs,h⟩ := invariant_edge ht ha hf
  let a : Q Γ V := Quotient.mk _ r
  let q : Moving Γ V := ⟨a, hf a.out⟩
  refine ⟨q, ?_⟩
  change ∃ w, T.Adj a.out w ∧ ∀ g : Γ, g • a.out = a.out ∨ g • a.out = w
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact a.out_eq))
  change g • r = a.out at hg
  rcases h g with h₁ | h₂
  · rw [show a.out = r from hg.symm.trans h₁.1]
    exact ⟨s, hrs, fun b ↦ (h b).imp And.left And.left⟩
  · rw [show a.out = s from hg.symm.trans h₂.1]
    exact ⟨r, hrs.symm, fun b ↦ (h b).imp And.right And.right⟩

/-- Once the central orbit is specified, its two endpoint parents require no data.
Every other orbit needs just one parent. -/
theorem central_parent_eq (ht : T.IsTree) (hu : U.IsTree)
    (it : Invariant Γ V T) (iu : Invariant Γ V U) (hf : ∀ x : V, x ∉ fixedPoints Γ V)
    (q : Moving Γ V) (ct : Central T q) (cu : Central U q)
    (hp : ∀ a : Moving Γ V, a ≠ q →
      parent ht q.val.out a.val.out = parent hu q.val.out a.val.out) :
    parent ht q.val.out = parent hu q.val.out := by
  obtain ⟨s,hs,gs⟩ := ct
  obtain ⟨t,ht',gt⟩ := cu
  have hm : ∃ g : Γ, g • q.val.out ≠ q.val.out := by
    by_contra! h
    exact q.property (mem_fixedPoints.mpr h)
  obtain ⟨g,hg⟩ := hm
  have est : s = t := ((gs g).resolve_left hg).symm.trans ((gt g).resolve_left hg)
  subst t
  funext x
  by_cases hr : x = q.val.out
  · rw [hr, parent_root, parent_root]
  by_cases hs' : x = s
  · rw [hs', parent_adj_root ht hs, parent_adj_root hu ht']
  let a : Q Γ V := Quotient.mk _ x
  let b : Moving Γ V := ⟨a, hf a.out⟩
  obtain ⟨k,hk⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact a.out_eq.symm))
  change k • b.val.out = x at hk
  have hn : b ≠ q := by
    intro e
    rw [e] at hk
    exact (gs k).elim (fun h ↦ hr (hk.symm.trans h)) (fun h ↦ hs' (hk.symm.trans h))
  have h : parent ht (k • q.val.out) x = parent hu (k • q.val.out) x := by
    rw [← hk, parent_map ht it, parent_map hu iu, hp b hn]
  rcases gs k with h₁ | h₂
  · rwa [h₁] at h
  · rw [h₂] at h
    exact (parent_change ht hs hr hs').trans (h.trans (parent_change hu ht' hr hs').symm)

theorem tree_eq_of_parent_eq (ht : T.IsTree) (hu : U.IsTree)
    {r : V} (he : parent ht r = parent hu r) : T = U := by
  have le {X Y : SimpleGraph V} (hx : X.IsTree) (hy : Y.IsTree) (h : parent hx r = parent hy r) :
      X ≤ Y := by
    have edge (x y : V) (ha : X.Adj x y) (hp : parent hx r x = y) : Y.Adj x y := by
      have hn : x ≠ r := by
        intro e
        subst x
        rw [parent_root] at hp
        exact ha.ne hp
      rw [← hp, h]
      exact parent_adj hy hn
    intro x y ha
    rcases parent_of_adj hx r ha with h₁ | h₂
    · exact edge x y ha h₁
    · exact (edge y x ha.symm h₂).symm
  exact le_antisymm (le ht hu he) (le hu ht he.symm)

abbrev EdgeCode (J W : Type*) := Σ q : J, {a : J // a ≠ q} → W

theorem edgeCode_card (J W : Type*) [Finite J] [Finite W] :
    Nat.card (EdgeCode J W) = Nat.card J * Nat.card W ^ (Nat.card J - 1) := by
  classical
  let _ := Fintype.ofFinite J
  have hcard (q : J) : Nat.card {a : J // a ≠ q} = Nat.card J - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_compl (fun a : J ↦ a = q)).trans
      (by rw [Fintype.card_subtype_eq])
  rw [Nat.card_sigma]
  simp only [Nat.card_fun, hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

theorem centre_count [Finite V] (A : ι → SimpleGraph V) (hi : Function.Injective A)
    (ht : ∀ i, (A i).IsTree) (ha : ∀ i, Invariant Γ V (A i))
    (hf : ∀ x : V, x ∉ fixedPoints Γ V) :
    Nat.card ι ≤ Nat.card (Moving Γ V) * Nat.card V ^ (Nat.card (Moving Γ V) - 1) := by
  choose q hq using fun i ↦ central_exists (ht i) (ha i) hf
  let code (i : ι) : EdgeCode (Moving Γ V) V :=
    ⟨q i, fun a ↦ parent (ht i) (q i).val.out a.val.val.out⟩
  have hc : Function.Injective code := by
    intro i j h
    have e : q i = q j := congrArg Sigma.fst h
    apply hi
    apply tree_eq_of_parent_eq (ht i) (ht j) (r := (q i).val.out)
    apply central_parent_eq (ht i) (ht j) (ha i) (ha j) hf (q i) (hq i) (e.symm ▸ hq j)
    intro a hne
    unfold code at h
    rw [← e] at h
    exact congrFun (eq_of_heq (Sigma.mk.inj h).2) ⟨a,hne⟩
  rw [← edgeCode_card]
  exact Nat.card_le_card_of_injective code hc

theorem unrooted_power {n h : ℕ} (hs : 2 * h ≤ n) : h * n ^ (h - 1) ≤ n ^ h := by
  by_cases h0 : h = 0
  · simp [h0]
  calc
    _ ≤ n * n ^ (h - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ h := by rw [mul_comm, ← pow_succ, Nat.sub_one_add_one h0]

theorem invariant_count [Finite V] (A : ι → SimpleGraph V) (hi : Function.Injective A)
    (ht : ∀ i, (A i).IsTree) (ha : ∀ i, Invariant Γ V (A i))
    (hc : 2 ≤ Nat.card (Fixed Γ V) →
      Nat.card (TreeSpace (Fixed Γ V)) ≤ Nat.card (Fixed Γ V) ^ (Nat.card (Fixed Γ V) - 2)) :
    Nat.card ι ≤ Nat.card (Fixed Γ V) ^ (Nat.card (Fixed Γ V) - 2) *
      Nat.card V ^ Nat.card (Moving Γ V) := by
  by_cases hr : Nonempty (Fixed Γ V)
  · apply (rooted_count A hi ht ha hr.some).trans
    apply Nat.mul_le_mul_right
    by_cases h : 2 ≤ Nat.card (Fixed Γ V)
    · exact hc h
    rw [show Nat.card (Fixed Γ V) - 2 = 0 by omega, pow_zero]
    exact tree_count_one (by omega)
  · have hf : ∀ x : V, x ∉ fixedPoints Γ V := fun x hx ↦ hr ⟨⟨x,hx⟩⟩
    have hzero : Nat.card (Fixed Γ V) = 0 := by
      by_contra! h
      exact hr (Finite.card_pos_iff.mp (Nat.pos_of_ne_zero h))
    rw [hzero, Nat.zero_sub, pow_zero, one_mul]
    have h := moving_le Γ V
    rw [hzero, Nat.sub_zero] at h
    exact (centre_count A hi ht ha hf).trans (unrooted_power h)

variable {n : ℕ}

/-- The full automorphism group as specified by the problem's own predicate. -/
def aut (G : SimpleGraph (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {p | Preserves G p}
  one_mem' := fun _ _ ↦ Iff.rfl
  mul_mem' := by
    intro p q hp hq x y
    exact (hp (q x) (q y)).trans (hq x y)
  inv_mem' := by
    intro p hp x y
    simpa using (hp (p⁻¹ x) (p⁻¹ y)).symm

abbrev F (G : SimpleGraph (Fin n)) := Fixed (aut G) (Fin n)
abbrev H (G : SimpleGraph (Fin n)) := Moving (aut G) (Fin n)

theorem fixed_iff (G : SimpleGraph (Fin n)) (x : Fin n) :
    x ∈ fixedPoints (aut G) (Fin n) ↔ ∀ p, Preserves G p → p x = x := by
  rw [mem_fixedPoints]
  exact ⟨fun h p hp ↦ h ⟨p,hp⟩, fun h g ↦ h g.val g.property⟩

theorem fixedTree_count (G : SimpleGraph (Fin n))
    (hc : 2 ≤ Nat.card (F G) →
      Nat.card (TreeSpace (F G)) ≤ Nat.card (F G) ^ (Nat.card (F G) - 2)) :
    count G ≤ Nat.card (F G) ^ (Nat.card (F G) - 2) * n ^ Nat.card (H G) := by
  let A (i : {T // FixedTree G T}) := i.val
  have ha (i : {T // FixedTree G T}) : Invariant (aut G) (Fin n) (A i) := by
    intro g x y h
    exact (i.property.2.2 g.val g.property x y).mpr h
  have h := invariant_count A Subtype.val_injective (fun i ↦ i.property.2.1) ha hc
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
  exact h

theorem swap_of_few_moved (G : SimpleGraph (Fin n)) (hg : Eligible G)
    (hf : n - Nat.card (F G) ≤ 2) :
    ∃ u v : Fin n, u ≠ v ∧ ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v := by
  classical
  obtain ⟨_,p,hp,u,hm⟩ := hg
  let v := p u
  have hv : v ≠ u := hm
  let S := fixedPoints (aut G) (Fin n)
  have hu' : u ∉ S := fun h ↦ hm ((fixed_iff G u).mp h p hp)
  have hv' : v ∉ S := fun h ↦ hv (p.injective ((fixed_iff G v).mp h p hp))
  have hsmall : (Finset.univ.filter (fun x : Fin n ↦ x ∉ S)).card ≤ 2 := by
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl (fun x ↦ x ∈ S), Fintype.card_fin]
    rw [Nat.card_eq_fintype_card] at hf
    exact hf
  have pair (x : Fin n) (hx : x ∉ S) : x = u ∨ x = v := by
    by_contra hh
    have sub : insert x ({u,v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun y ↦ y ∉ S) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hz with rfl | rfl | rfl
      · exact hx
      · exact hu'
      · exact hv'
    have hk := (Finset.card_le_card sub).trans hsmall
    rw [Finset.card_insert_of_notMem (by simpa using hh), Finset.card_pair hv.symm] at hk
    omega
  have dichotomy (q : Equiv.Perm (Fin n)) (hq : Preserves G q) :
      q = 1 ∨ q = Equiv.swap u v := by
    have stay (x : Fin n) (hx : x ∉ S) : q x = u ∨ q x = v := by
      apply pair
      intro hf'
      have he := q.injective ((fixed_iff G _).mp hf' q hq)
      exact hx (he ▸ hf')
    have rest (x : Fin n) (h₁ : x ≠ u) (h₂ : x ≠ v) : q x = x := by
      apply (fixed_iff G x).mp _ q hq
      by_contra h
      exact (pair x h).elim h₁ h₂
    rcases stay u hu' with h | h
    · have e := (stay v hv').resolve_left (fun a ↦ hv (q.injective (a.trans h.symm)))
      left
      apply Equiv.ext
      intro x
      by_cases h₁ : x = u
      · subst x
        exact h
      by_cases h₂ : x = v
      · subst x
        exact e
      exact rest x h₁ h₂
    · have e := (stay v hv').resolve_right (fun a ↦ hv (q.injective (a.trans h.symm)))
      right
      apply Equiv.ext
      intro x
      by_cases h₁ : x = u
      · subst x
        rw [Equiv.swap_apply_left, h]
      by_cases h₂ : x = v
      · subst x
        rw [Equiv.swap_apply_right, e]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, rest x h₁ h₂]
  refine ⟨u,v,hv.symm,fun q ↦ ⟨dichotomy q, ?_⟩⟩
  rintro (rfl | rfl)
  · exact fun _ _ ↦ Iff.rfl
  · have pe := (dichotomy p hp).resolve_left (fun a ↦ hm (by rw [a]; rfl))
    exact pe ▸ hp

/-- The first disjunct unfolds to the paper's small-action certificate. The only external
input is the labelled tree count on the fixed vertex set when it has at least two vertices. -/
theorem split (G : SimpleGraph (Fin n)) (hg : Eligible G)
    (hc : 2 ≤ Nat.card (F G) →
      Nat.card (TreeSpace (F G)) ≤ Nat.card (F G) ^ (Nat.card (F G) - 2)) :
    (∃ f h : ℕ, f ≤ n - 3 ∧ 2 * h ≤ n - f ∧ count G ≤ f ^ (f - 2) * n ^ h) ∨
    (∃ u v : Fin n, u ≠ v ∧ ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) := by
  by_cases hf : n - Nat.card (F G) ≤ 2
  · exact Or.inr (swap_of_few_moved G hg hf)
  · have hm := moving_le (aut G) (Fin n)
    rw [Nat.card_fin] at hm
    exact Or.inl ⟨Nat.card (F G), Nat.card (H G), by omega, hm, fixedTree_count G hc⟩

end P30.Orbit
