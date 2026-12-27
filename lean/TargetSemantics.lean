import Target
import Mathlib.Combinatorics.SimpleGraph.Star

/-! An edge-set reading of the manuscript, independent of the adjacency formulation. -/

namespace P30.Semantics

open SimpleGraph

variable {n : ℕ}

theorem preserves_edges (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) :
    Preserves G p ↔ Sym2.map p '' G.edgeSet = G.edgeSet := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact (h x y).mpr he
    · intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨a, rfl⟩ := p.surjective x
        obtain ⟨b, rfl⟩ := p.surjective y
        exact fun he ↦ ⟨s(a,b), (h a b).mp he, rfl⟩
  · intro h x y
    change Sym2.map p s(x,y) ∈ G.edgeSet ↔ s(x,y) ∈ G.edgeSet
    constructor
    · intro he
      rw [← h] at he
      obtain ⟨e,hmem,heq⟩ := he
      exact Sym2.map.injective p.injective heq ▸ hmem
    · intro he
      rw [← h]
      exact Set.mem_image_of_mem _ he

def admissible (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∃ γ : G ≃g G, γ ≠ Iso.refl

theorem eligible_iff (G : SimpleGraph (Fin n)) : Eligible G ↔ admissible G := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p,hp,x,hx⟩
    exact ⟨⟨p, fun {i j} ↦ hp i j⟩, fun e ↦ hx (congrArg (fun γ : G ≃g G ↦ γ x) e)⟩
  · rintro ⟨γ,hγ⟩
    refine ⟨γ.toEquiv, fun _ _ ↦ γ.map_adj_iff, ?_⟩
    by_contra! h
    exact hγ (RelIso.ext h)

def invariantSpanning (G T : SimpleGraph (Fin n)) : Prop :=
  T.edgeSet ⊆ G.edgeSet ∧ (T.Connected ∧ T.IsAcyclic) ∧
    ∀ γ : G ≃g G, Sym2.map γ '' T.edgeSet = T.edgeSet

theorem fixedTree_iff (G T : SimpleGraph (Fin n)) : FixedTree G T ↔ invariantSpanning G T := by
  unfold FixedTree invariantSpanning
  rw [edgeSet_subset_edgeSet, isTree_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h γ
    exact (preserves_edges T γ.toEquiv).mp (h _ fun _ _ ↦ γ.map_adj_iff)
  · intro h p hp
    exact (preserves_edges T p).mpr (h ⟨p, fun {i j} ↦ hp i j⟩)

theorem count_eq (G : SimpleGraph (Fin n)) :
    count G = Nat.card {T // invariantSpanning G T} :=
  Nat.card_congr (Equiv.subtypeEquivProp (funext fun T ↦ propext (fixedTree_iff G T)))

theorem maximum_spec (hn : 5 ≤ n) :
    IsGreatest {k : ℕ | ∃ G : SimpleGraph (Fin n), admissible G ∧
      k = Nat.card {T // invariantSpanning G T}} (M n) := by
  constructor
  · obtain ⟨G,h,e⟩ := attained (show 2 ≤ n by omega)
    exact ⟨G, (eligible_iff G).mp h, e.trans (count_eq G)⟩
  · rintro _ ⟨G,h,rfl⟩
    rw [← count_eq]
    exact count_le_M ((eligible_iff G).mpr h)

theorem statement_iff : Explicit ↔ ∀ N : ℕ, 512 ≤ N →
    Real.exp (-2) / (8 * Real.log N) ≤
      (M (N + 2) : ℝ) / (N : ℝ) ^ (N - 1) - Real.exp (-2) ∧
    (M (N + 2) : ℝ) / (N : ℝ) ^ (N - 1) - Real.exp (-2) ≤ 14 / Real.log N := Iff.rfl

theorem star_swap : Preserves (starGraph (0 : Fin 5)) (Equiv.swap 1 2) := by
  let p := Equiv.swap (1 : Fin 5) 2
  intro x y
  have h (a : Fin 5) : p a = 0 ↔ a = 0 := by
    exact ⟨fun e ↦ p.injective (e.trans (show p 0 = 0 by decide).symm),
      fun e ↦ e.symm ▸ (show p 0 = 0 by decide)⟩
  change (starGraph (0 : Fin 5)).Adj (p x) (p y) ↔ _
  simp only [starGraph_adj, ne_eq, Equiv.apply_eq_iff_eq, h]

/-- Two individual edges can be exchanged in a tree fixed by every graph automorphism. -/
theorem edgewise_wrong :
    ∃ (G T : SimpleGraph (Fin 5)) (p : Equiv.Perm (Fin 5)) (e : Sym2 (Fin 5)),
      Eligible G ∧ FixedTree G T ∧ Preserves G p ∧ e ∈ T.edgeSet ∧ Sym2.map p e ≠ e := by
  let T := starGraph (0 : Fin 5)
  let p := Equiv.swap (1 : Fin 5) 2
  have hp : Preserves T p := star_swap
  exact ⟨T,T,p,s(0,1),⟨connected_starGraph _, p, hp, 1, by decide⟩,
    ⟨le_rfl, isTree_starGraph _, fun _ a ↦ a⟩, hp, by decide, by decide⟩

/-- A nontrivial subgroup can preserve a spanning tree while the full group does not. -/
theorem subgroup_wrong :
    ∃ (G T : SimpleGraph (Fin 5)) (p : Equiv.Perm (Fin 5)),
      Eligible G ∧ T ≤ G ∧ T.IsTree ∧ p ≠ 1 ∧ Preserves G p ∧ Preserves T p ∧ ¬FixedTree G T := by
  let U := starGraph (0 : Fin 5)
  let q := Equiv.swap (1 : Fin 5) 2
  have allp (r : Equiv.Perm (Fin 5)) : Preserves ⊤ r := by simp [Preserves]
  have hq : Preserves U q := star_swap
  refine ⟨⊤, U, q, ⟨connected_top,q,allp q,1,by decide⟩, le_top, isTree_starGraph _,
    fun e ↦ (show q 1 ≠ 1 by decide) (by rw [e]; rfl), allp q, hq, ?_⟩
  intro hf
  have h := hf.2.2 _ (allp (Equiv.swap (0 : Fin 5) 1)) 0 2
  exact (show ¬U.Adj (Equiv.swap 0 1 0) (Equiv.swap 0 1 2) by decide) (h.mpr (by decide))

end P30.Semantics
