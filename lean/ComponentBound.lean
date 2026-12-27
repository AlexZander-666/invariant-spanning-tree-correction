import PlaneRep

/-! Coloured rigidity, counting tree components, and the edge cost in §2. -/

namespace P30.Coloured
open SimpleGraph
universe u

variable {V : Type u} {F : SimpleGraph V} {colour : V → Bool}

def Rigid (F : SimpleGraph V) (colour : V → Bool) : Prop :=
  ∀ p : Equiv.Perm V, (∀ i j, F.Adj (p i) (p j) ↔ F.Adj i j) →
    (∀ i, colour (p i) = colour i) → ∀ i, p i = i

/-- Distinct components cannot admit a colour-preserving isomorphism: swap them and fix the rest. -/
theorem component_unique (hr : Rigid F colour) (A B : F.ConnectedComponent)
    (e : A.toSimpleGraph ≃g B.toSimpleGraph) (hc : ∀ x : A, colour (e x).val = colour x.val) :
    A = B := by
  classical
  by_contra hab
  have separate {x : V} (hx : x ∈ A.supp) (hy : x ∈ B.supp) : False :=
    hab (ConnectedComponent.eq_of_common_vertex hx hy)
  let p : V → V := fun x ↦
    if hx : x ∈ A.supp then (e ⟨x,hx⟩).val
    else if hy : x ∈ B.supp then (e.symm ⟨x,hy⟩).val else x
  have pA (a : A) : p a.val = (e a).val := by
    unfold p
    rw [dif_pos (show a.val ∈ A.supp from a.property)]
  have pB (b : B) : p b.val = (e.symm b).val := by
    unfold p
    rw [dif_neg (fun h ↦ separate h b.property), dif_pos (show b.val ∈ B.supp from b.property)]
  have pC {x} (ha : x ∉ A.supp) (hb : x ∉ B.supp) : p x = x := by
    unfold p
    rw [dif_neg ha, dif_neg hb]
  have hi : Function.Involutive p := by
    intro x
    by_cases ha : x ∈ A.supp
    · rw [pA ⟨x,ha⟩, pB, e.symm_apply_apply]
    by_cases hb : x ∈ B.supp
    · rw [pB ⟨x,hb⟩, pA, e.apply_symm_apply]
    · rw [pC ha hb, pC ha hb]
  have hp : ∀ x y, F.Adj x y → F.Adj (p x) (p y) := by
    intro x y h
    by_cases ha : x ∈ A.supp
    · have ha' := A.mem_supp_of_adj_mem_supp ha h
      rw [pA ⟨x,ha⟩, pA ⟨y,ha'⟩]
      exact (e.map_adj_iff (v := ⟨x,ha⟩) (w := ⟨y,ha'⟩)).mpr h
    by_cases hb : x ∈ B.supp
    · have hb' := B.mem_supp_of_adj_mem_supp hb h
      rw [pB ⟨x,hb⟩, pB ⟨y,hb'⟩]
      exact (e.symm.map_adj_iff (v := ⟨x,hb⟩) (w := ⟨y,hb'⟩)).mpr h
    · rw [pC ha hb, pC (mt (A.mem_supp_congr_adj h).mpr ha) (mt (B.mem_supp_congr_adj h).mpr hb)]
      exact h
  have hadj : ∀ x y, F.Adj (p x) (p y) ↔ F.Adj x y := by
    intro x y
    refine ⟨fun h ↦ ?_, hp x y⟩
    simpa only [hi x, hi y] using hp _ _ h
  have hcol : ∀ x, colour (p x) = colour x := by
    intro x
    by_cases ha : x ∈ A.supp
    · rw [pA ⟨x,ha⟩]
      exact hc _
    by_cases hb : x ∈ B.supp
    · rw [pB ⟨x,hb⟩]
      have h := hc (e.symm ⟨x,hb⟩)
      rw [e.apply_symm_apply] at h
      exact h.symm
    · rw [pC ha hb]
  have fixed : ∀ x, p x = x := hr ⟨p,p,hi,hi⟩ hadj hcol
  obtain ⟨a⟩ := A.connected_toSimpleGraph.nonempty
  have hfix : (e a).val = a.val := (pA a).symm.trans (fixed _)
  exact separate a.property (hfix ▸ (e a).property)

/-- The connected components which really are trees, including singleton components. -/
abbrev Trees (F : SimpleGraph V) := {A : F.ConnectedComponent // A.toSimpleGraph.IsTree}

theorem codes [Finite V] (hr : Rigid F colour) :
    ∃ T : Trees F → PlaneTree, Function.Injective T ∧
      ∀ i, (T i).size = Nat.card (i.val : Type u) := by
  classical
  let root (i : Trees F) : i.val := Classical.choice i.val.connected_toSimpleGraph.nonempty
  let col (i : Trees F) : i.val → Bool := fun v ↦ colour v.val
  choose T hT using fun i : Trees F ↦ exists_rep _ (col i) (root i) i.property
  refine ⟨T, ?_, fun i ↦ (hT i).1⟩
  intro i j he
  have hj := hT j
  rw [← he] at hj
  obtain ⟨f, _, hf⟩ := recover (hT i) hj
  exact Subtype.ext (component_unique hr _ _ f hf)

/-- All neighbours of a vertex lie in its connected component. -/
theorem neighbor_card (A : F.ConnectedComponent) (v : A) :
    Nat.card (A.toSimpleGraph.neighborSet v) = Nat.card (F.neighborSet v.val) := by
  let f : A.toSimpleGraph.neighborSet v → F.neighborSet v.val :=
    fun u ↦ ⟨u.val.val, u.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u w h
      have hh := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hh)
    · rintro ⟨w, hw⟩
      exact ⟨⟨⟨w, A.mem_supp_of_adj_mem_supp v.property hw⟩, hw⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

theorem handshaking [Fintype V] (G : SimpleGraph V) :
    (∑ v, Nat.card (G.neighborSet v)) = 2 * Nat.card G.edgeSet := by
  classical
  simp_rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  rw [← edgeFinset_card, sum_degrees_eq_twice_card_edges]

section Sum
variable [Fintype V] [Fintype F.ConnectedComponent]

theorem vertex_sum (F : SimpleGraph V) [Fintype F.ConnectedComponent] :
    ∑ C : F.ConnectedComponent, Nat.card (C : Type u) = Fintype.card V := by
  classical
  have h := Fintype.sum_fiberwise F.connectedComponentMk (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.card_eq_fintype_card (α := {v // F.connectedComponentMk v = i})

theorem edge_sum (F : SimpleGraph V) [Fintype F.ConnectedComponent] :
    ∑ C : F.ConnectedComponent, Nat.card C.toSimpleGraph.edgeSet = Nat.card F.edgeSet := by
  classical
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Finset.mul_sum, ← handshaking]
  have h := Fintype.sum_fiberwise F.connectedComponentMk (fun v ↦ Nat.card (F.neighborSet v))
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro C _
  let _ : Fintype C := Fintype.ofFinite C
  rw [← handshaking]
  let e : C ≃ {v // F.connectedComponentMk v = C} := Equiv.refl _
  exact Fintype.sum_equiv e _ _ (fun v ↦ neighbor_card C v)

open scoped Classical in
theorem cost (F : SimpleGraph V) [Fintype F.ConnectedComponent] :
    (∑ i : Trees F, Nat.card (i.val : Type u)) ≤ Fintype.card V ∧
    Fintype.card V ≤ Nat.card F.edgeSet + Fintype.card (Trees F) := by
  let P := fun C : F.ConnectedComponent ↦ C.toSimpleGraph.IsTree
  let nv := fun C : F.ConnectedComponent ↦ Nat.card (C : Type u)
  let ne := fun C : F.ConnectedComponent ↦ Nat.card C.toSimpleGraph.edgeSet
  have hv : (∑ i : Subtype P, nv i.val) + (∑ i : {C // ¬ P C}, nv i.val) = Fintype.card V :=
    (Fintype.sum_subtype_add_sum_subtype P nv).trans (vertex_sum F)
  have he : (∑ i : Subtype P, ne i.val) + (∑ i : {C // ¬ P C}, ne i.val) = Nat.card F.edgeSet :=
    (Fintype.sum_subtype_add_sum_subtype P ne).trans (edge_sum F)
  have ht : (∑ i : Subtype P, nv i.val) =
      (∑ i : Subtype P, ne i.val) + Fintype.card (Subtype P) := by
    calc
      _ = ∑ i : Subtype P, (ne i.val + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (isTree_iff_connected_and_card.mp i.property).2.symm
      _ = _ := by simp [Finset.sum_add_distrib]
  have hn : (∑ i : {C // ¬ P C}, nv i.val) ≤ ∑ i : {C // ¬ P C}, ne i.val := by
    apply Finset.sum_le_sum
    intro i _
    have hl : nv i.val ≤ ne i.val + 1 :=
      i.val.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    by_contra! hbad
    apply i.property
    exact isTree_iff_connected_and_card.mpr ⟨i.val.connected_toSimpleGraph,
      show ne i.val + 1 = nv i.val by omega⟩
  change (∑ i : Subtype P, nv i.val) ≤ Fintype.card V ∧
    Fintype.card V ≤ Nat.card F.edgeSet + Fintype.card (Subtype P)
  omega

end Sum
/-- The actual tree-component count controls the edge deficit for every cutoff. -/
theorem tree_count [Fintype V] (hr : Rigid F colour) (t : ℕ) :
    Nat.card (Trees F) ≤ Fintype.card V ∧
    Fintype.card V - Nat.card (Trees F) ≤ Nat.card F.edgeSet ∧
    (Nat.card (Trees F) : ℝ) ≤ (8 : ℝ)^t + (Fintype.card V : ℝ) / ((t : ℝ) + 1) := by
  classical
  let _ := Fintype.ofFinite F.ConnectedComponent
  obtain ⟨T, hi, hs⟩ := codes hr
  have hsum : (∑ i, (T i).size) ≤ Fintype.card V := by
    simp_rw [hs]
    exact (cost F).1
  have hp : ∀ i, 0 < (T i).size := fun _ ↦ Nat.succ_pos _
  rw [Nat.card_eq_fintype_card (α := Trees F)]
  refine ⟨component_card_le _ hp hsum, ?_, ?_⟩
  · exact Nat.sub_le_iff_le_add.mpr (cost F).2
  · exact encoded_card_le t (fun i ↦ (T i).size) (PlaneTree.bits ∘ T) hp
      (fun i ↦ (T i).bits_length) (PlaneTree.bits_injective.comp hi) hsum

/-- The graph-level estimate for the upper bound, with no auxiliary encoding hypotheses. -/
theorem component_bound {N : ℕ} (F : SimpleGraph (Fin N)) [Fintype F.edgeSet]
    (colour : Fin N → Bool)
    (hr : ∀ p : Equiv.Perm (Fin N), (∀ i j, F.Adj (p i) (p j) ↔ F.Adj i j) →
      (∀ i, colour (p i) = colour i) → ∀ i, p i = i) :
    ∃ a ≤ N, N - a ≤ F.edgeFinset.card ∧
      (a : ℝ) ≤ (8 : ℝ) ^ upperCut N + (N : ℝ) / ((upperCut N : ℝ) + 1) := by
  refine ⟨Nat.card (Trees F), ?_⟩
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using
    tree_count (F := F) (colour := colour) hr (upperCut N)

end P30.Coloured
