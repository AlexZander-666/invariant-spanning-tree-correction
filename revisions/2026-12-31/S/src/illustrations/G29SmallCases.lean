import G29Small

namespace G29Small
open P30 SimpleGraph

abbrev K4 := (⊤ : SimpleGraph (Fin 4))

theorem omit_iff (A : SimpleGraph (Fin 4)) : A ≤ H ↔ ¬ A.Adj 2 3 := by
  constructor
  · exact fun h e ↦ (show ¬ H.Adj 2 3 from by
      simp [H, compl_adj, fromRel_adj]) (h e)
  · intro h i j a
    rw [H, compl_adj, fromRel_adj]
    refine ⟨a.ne, fun b ↦ ?_⟩
    rcases b.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h a
    · exact h a.symm

theorem k4_split :
    Nat.card (Spanning K4) = 16 ∧
    Nat.card {A : Spanning K4 // ¬ A.val.Adj 2 3} = 8 ∧
    Nat.card {A : Spanning K4 // A.val.Adj 2 3} = 8 := by
  classical
  have all : Nat.card (Spanning K4) = 16 := completeTrees 3 (by decide)
  let f : {A : Spanning K4 // ¬ A.val.Adj 2 3} ≃ Spanning H :=
    ⟨fun a ↦ ⟨a.val.val, (omit_iff _).mpr a.property, a.val.property.2⟩,
     fun b ↦ ⟨⟨b.val, le_top, b.property.2⟩, (omit_iff _).mp b.property.1⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have omitCount := (Nat.card_congr f).trans treesH
  refine ⟨all,omitCount,?_⟩
  let _ := Fintype.ofFinite (Spanning K4)
  rw [Nat.card_eq_fintype_card] at all ⊢
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl
    (fun A : Spanning K4 ↦ A.val.Adj 2 3)] at omitCount
  omega

/-- Transport an arbitrary ordered edge to 34. No search over permutations. -/
theorem edge_to_34 (i j : Fin 4) (h : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 4), p i = 2 ∧ p j = 3 := by
  let q := Equiv.swap i 2
  have a : q i = 2 := Equiv.swap_apply_left _ _
  have b : 2 ≠ q j := a ▸ q.injective.ne h
  refine ⟨q.trans (Equiv.swap (q j) 3), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, a, Equiv.swap_apply_of_ne_of_ne b (by decide)]

theorem each_edge (i j : Fin 4) (h : i ≠ j) :
    Nat.card {A : Spanning K4 // A.val.Adj i j} = 8 := by
  obtain ⟨p,a,b⟩ := edge_to_34 i j h
  let e : Spanning K4 ≃ Spanning K4 := p.simpleGraph.subtypeEquiv fun A ↦ by
    change A ≤ ⊤ ∧ A.IsTree ↔ A.comap p.symm ≤ ⊤ ∧ (A.comap p.symm).IsTree
    simp only [le_top, true_and, (Iso.comap p.symm A).isTree_iff]
  refine Eq.trans (Nat.card_congr (e.subtypeEquiv (q := fun A ↦ A.val.Adj 2 3) ?_))
    k4_split.2.2
  intro A
  change A.val.Adj i j ↔ A.val.Adj (p.symm 2) (p.symm 3)
  rw [← a, ← b, p.symm_apply_apply, p.symm_apply_apply]

theorem edge_sizes :
    K4.edgeFinset.card = 6 ∧ ∀ A : Spanning K4, Nat.card A.val.edgeSet = 3 := by
  constructor
  · have h := K4.sum_degrees_eq_twice_card_edges
    have d : ∑ i, K4.degree i = 12 := by decide
    omega
  · intro A
    have h := (isTree_iff_connected_and_card.mp A.property.2).2
    rw [Nat.card_fin] at h
    omega

theorem mark_control :
    Preserves (missingOld G lab) (Equiv.swap 0 1) ∧
    colour G lab (Equiv.swap 0 1 0) ≠ colour G lab 0 ∧
    ¬Preserves G (Equiv.swap 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Preserves
    simp only [centre.1]
    decide
  · intro h
    have eq := (centre.2.1 (Equiv.swap 0 1 0)).mp
      (h.trans ((centre.2.1 0).mpr (.inl rfl)))
    revert eq
    decide
  · intro hp
    exact (show ¬ G.Adj 4 1 by simp [G, compl_adj, fromRel_adj, Fin.ext_iff])
      (by simpa [Equiv.swap_apply_def, Fin.ext_iff] using
        (hp 4 0).mpr (centre.2.2 0 |>.mpr (.inl rfl)).1)

variable {N : ℕ}

theorem star_data (c : Fin N) :
    (starGraph c).edgeFinset.card = N - 1 ∧
    ((starGraph c).degree c)^2 = (N-1)^2 ∧
    ((starGraph c).lapMatrix ℝ c c)^2 = ((N:ℝ) - 1)^2 ∧
    (∀ p : Equiv.Perm (Fin N), p c = c → Preserves (starGraph c) p) := by
  have d : (starGraph c).degree c = N-1 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  refine ⟨?_, by rw [d], ?_, ?_⟩
  · have h := (isTree_starGraph c).card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  · have hn : 1 ≤ N := Nat.zero_lt_of_lt c.isLt
    simp [lapMatrix, degMatrix, adjMatrix, d, Nat.cast_sub hn]
  · intro p hp i j
    have e (x : Fin N) : p x = c ↔ x = c :=
      ⟨fun h ↦ p.injective (h.trans hp.symm), fun h ↦ h.symm ▸ hp⟩
    simp only [starGraph_adj, ne_eq, Equiv.apply_eq_iff_eq, e]

theorem distinct_leaves (c : Fin N) (hn : 3 ≤ N) :
    ∃ i j : Fin N, i ≠ c ∧ j ≠ c ∧ i ≠ j := by
  have h : 1 < Fintype.card {i : Fin N // i ≠ c} := by
    rw [Fintype.card_subtype_compl (fun i ↦ i = c), Fintype.card_subtype_eq,
      Fintype.card_fin]
    omega
  obtain ⟨i,j,hij⟩ := nontrivial_iff.mp (Fintype.one_lt_card_iff_nontrivial.mp h)
  exact ⟨i.val,j.val,i.property,j.property,fun e ↦ hij (Subtype.ext e)⟩

theorem star_symmetry (c : Fin N) (hn : 3 ≤ N) :
    ∃ i j : Fin N, i ≠ c ∧ j ≠ c ∧ i ≠ j ∧ Preserves (starGraph c) (Equiv.swap i j) := by
  obtain ⟨i,j,hi,hj,h⟩ := distinct_leaves c hn
  exact ⟨i,j,hi,hj,h,(star_data c).2.2.2 _ (Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm)⟩

abbrev K3 := (⊤ : SimpleGraph (Fin 3))

def centred (c : Fin 3) : Spanning K3 := ⟨starGraph c, le_top, isTree_starGraph c⟩

theorem triangle_classification : Function.Bijective centred := by
  rw [Nat.bijective_iff_injective_and_card, Nat.card_fin,
    show Nat.card (Spanning K3) = 3 from completeTrees 2 (by decide)]
  refine ⟨?_,rfl⟩
  intro i j h
  by_contra n
  have e : starGraph i = starGraph j := congrArg Subtype.val h
  obtain ⟨x,y,hx,hy,ne⟩ := distinct_leaves i (by decide)
  have bad (z : Fin 3) (hz : z ≠ i) : z = j := by
    have a : (starGraph j).Adj i z := e ▸ starGraph_center_adj hz.symm
    exact (starGraph_adj.mp a).2.resolve_left n
  exact ne ((bad x hx).trans (bad y hy).symm)

theorem triangle_reflections (A : Spanning K3) :
    (∃ i j : Fin 3, i ≠ j ∧ Preserves K3 (Equiv.swap i j) ∧
      Preserves A.val (Equiv.swap i j)) ∧
    (∃ i j : Fin 3, i ≠ j ∧ Preserves K3 (Equiv.swap i j) ∧
      ¬Preserves A.val (Equiv.swap i j)) := by
  obtain ⟨c,rfl⟩ := triangle_classification.2 A
  obtain ⟨i,j,hi,hj,h,s⟩ := star_symmetry c (by decide)
  have all (p : Equiv.Perm (Fin 3)) : Preserves K3 p := by
    intro x y
    simp only [top_adj, ne_eq, Equiv.apply_eq_iff_eq]
  refine ⟨⟨i,j,h,all _,s⟩, c,i,hi.symm,all _,?_⟩
  intro hp
  have a : (starGraph c).Adj (Equiv.swap c i c) (Equiv.swap c i j) :=
    (hp c j).mpr (starGraph_center_adj hj.symm)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj h.symm] at a
  exact (starGraph_adj.mp a).2.elim hi hj

theorem triangle_none : count K3 = 0 := by
  have : IsEmpty {A // FixedTree K3 A} := by
    constructor
    rintro ⟨A,h,t,f⟩
    obtain ⟨i,j,_,hp,hq⟩ := (triangle_reflections ⟨A,h,t⟩).2
    exact hq (f _ hp)
  simp [count]

abbrev P3 := starGraph (0 : Fin 3)

theorem delete_edge :
    (∀ i j, P3.Adj i j ↔ K3.Adj i j ∧ ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) ∧
    FixedTree P3 P3 ∧ Preserves P3 (Equiv.swap 1 2) ∧
    s(0,1) ∈ P3.edgeSet ∧ s(0,2) ∈ P3.edgeSet ∧
    Sym2.map (Equiv.swap (1 : Fin 3) 2) s(0,1) = s(0,2) ∧
    Sym2.map (Equiv.swap (1 : Fin 3) 2) s(0,2) = s(0,1) ∧
    s((0 : Fin 3),1) ≠ s(0,2) := by
  refine ⟨by decide, ⟨le_rfl,isTree_starGraph _,fun _ hp ↦ hp⟩,
    (star_data 0).2.2.2 _ (by decide), ?_⟩
  decide

/-- The two full rows also check uv is absent and neither row has a private neighbour. -/
theorem six_rows :
    (∀ i : Fin 6, (G.Adj 4 i ↔ i = 0 ∨ i = 2) ∧ (G.Adj 5 i ↔ i = 0 ∨ i = 2)) ∧
    (∀ i : Fin 6, Gᶜ.Adj 2 i ↔ i = 3) ∧ Leaves T 4 5 2 := by
  simp only [G,T,Leaves,compl_adj,fromRel_adj]
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> fin_cases i <;> decide

theorem pictured :
    Eligible G ∧ count G = 16 ∧ Semantics.invariantSpanning G T ∧
    T.edgeSet = {s(4,2),s(5,2),s(2,0),s(0,3),s(3,1)} := by
  refine ⟨⟨left_tree.connected.mono left_fixed.1, Equiv.swap 4 5,
    (group _).mpr (.inr rfl),4,by decide⟩,six_count,
    (Semantics.fixedTree_iff _ _).mp left_fixed, ?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    change T.Adj i j ↔ _
    simp only [T,fromRel_adj,Set.mem_insert_iff,Set.mem_singleton_iff]
    revert i j
    decide

end G29Small
