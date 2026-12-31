import Blocks
import Spine

/-! Disjoint union of indexed trees and its relabelling on Fin N. -/

namespace P30.Forest

open SimpleGraph

section Union

variable {I : Type} {V : I → Type} (G : ∀ i, SimpleGraph (V i))

/-- Edges stay in a single summand. -/
def disj : SimpleGraph (Σ i, V i) where
  Adj u v := ∃ i, ∃ a b : V i, u = ⟨i, a⟩ ∧ v = ⟨i, b⟩ ∧ (G i).Adj a b
  symm := by
    constructor
    rintro u v ⟨i, a, b, rfl, rfl, h⟩
    exact ⟨i, b, a, rfl, rfl, h.symm⟩
  loopless := by
    constructor
    rintro u ⟨i, a, b, rfl, he, h⟩
    exact h.ne (sigma_mk_injective he)

theorem same {i : I} {a b : V i} :
    (disj G).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).Adj a b := by
  constructor
  · rintro ⟨j, c, d, hc, hd, h⟩
    have he := (Sigma.mk.inj hc).1
    subst j
    rwa [sigma_mk_injective hc, sigma_mk_injective hd]
  · exact fun h ↦ ⟨i, a, b, rfl, rfl, h⟩

theorem adj_index {a b : Sigma V} (h : (disj G).Adj a b) : a.1 = b.1 := by
  obtain ⟨i, u, v, rfl, rfl, _⟩ := h
  rfl

theorem reach_index {a b : Sigma V} (h : (disj G).Reachable a b) : a.1 = b.1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (adj_index G h)

def inc (i : I) : G i →g disj G where
  toFun := Sigma.mk i
  map_rel' := fun h ↦ (same G).mpr h

theorem reach (hc : ∀ i, (G i).Connected) (i : I) (a b : V i) :
    (disj G).Reachable ⟨i, a⟩ ⟨i, b⟩ := ((hc i).preconnected a b).map (inc G i)

/-- A whole connected block is mapped isomorphically onto the block of an image vertex. -/
theorem block_iso (hc : ∀ i, (G i).Connected) (e : disj G ≃g disj G)
    {i j : I} {a : V i} {b : V j} (hab : e ⟨i, a⟩ = ⟨j, b⟩) :
    ∃ f : G i ≃g G j, ∀ u, e ⟨i, u⟩ = ⟨j, f u⟩ := by
  have hfor : ∀ u : V i, ∃ v : V j, e ⟨i, u⟩ = ⟨j, v⟩ := by
    intro u
    have hr := (reach G hc i a u).map e.toHom
    change (disj G).Reachable (e ⟨i, a⟩) (e ⟨i, u⟩) at hr
    rw [hab] at hr
    generalize e ⟨i, u⟩ = z at hr ⊢
    obtain ⟨l, w⟩ := z
    have h : j = l := reach_index G hr
    subst l
    exact ⟨w, rfl⟩
  choose f hf using hfor
  have inj : Function.Injective f := by
    intro u v h
    exact sigma_mk_injective (e.injective ((hf u).trans (by rw [h, hf v])))
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨⟨l, w⟩, hw⟩ := e.surjective ⟨j, v⟩
    have hr := reach G hc j b v
    rw [← hab, ← hw] at hr
    have hr' := hr.map e.symm.toHom
    change (disj G).Reachable (e.symm (e ⟨i, a⟩)) (e.symm (e ⟨l, w⟩)) at hr'
    rw [e.symm_apply_apply, e.symm_apply_apply] at hr'
    have h : i = l := reach_index G hr'
    subst l
    exact ⟨w, sigma_mk_injective ((hf w).symm.trans hw)⟩
  have rel : ∀ {u v : V i}, (G j).Adj (f u) (f v) ↔ (G i).Adj u v := by
    intro u v
    rw [← same G, ← hf, ← hf, e.map_adj_iff, same]
  exact ⟨⟨Equiv.ofBijective f ⟨inj, sur⟩, rel⟩, hf⟩

/-- Rigidity is preserved by a disjoint union of pairwise nonisomorphic connected rigid graphs. -/
theorem disj_fixed (hc : ∀ i, (G i).Connected)
    (sep : ∀ i j, (G i ≃g G j) → i = j)
    (fix : ∀ i (f : G i ≃g G i) u, f u = u) (e : disj G ≃g disj G) (v : Sigma V) :
    e v = v := by
  obtain ⟨i, a⟩ := v
  rcases he : e ⟨i, a⟩ with ⟨l, c⟩
  obtain ⟨f, hf⟩ := block_iso G hc e he
  have hil := sep i l f
  subst l
  rw [← he, hf, fix]

/-- A path avoiding a given edge in one summand stays in that summand. -/
theorem local_delete {i : I} (a b : V i) (z : Sigma V)
    (hz : ((disj G).deleteEdges {s(⟨i,a⟩, ⟨i,b⟩)}).Reachable ⟨i,a⟩ z) :
    ∃ w : V i, z = ⟨i,w⟩ ∧ ((G i).deleteEdges {s(a,b)}).Reachable a w := by
  rw [reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact ⟨a, rfl, Reachable.refl _⟩
  | @tail u v _ h ih =>
    obtain ⟨w, rfl, hr⟩ := ih
    obtain ⟨j, y⟩ := v
    obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
    have he : i = j := adj_index G h1
    subst j
    refine ⟨y, rfl, hr.trans (Adj.reachable (deleteEdges_adj.mpr ⟨(same G).mp h1, ?_⟩))⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at h2 ⊢
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h2 (.inl ⟨rfl, rfl⟩)
    · exact h2 (.inr ⟨rfl, rfl⟩)

theorem disj_acyclic (ha : ∀ i, (G i).IsAcyclic) : (disj G).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro u v ⟨i, a, b, rfl, rfl, h⟩
  apply isBridge_iff.mpr
  intro hr
  obtain ⟨w, hw, hw'⟩ := local_delete G a b _ hr
  have : b = w := sigma_mk_injective hw
  subst w
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (ha i) h)) hw'

/-- A vertex has exactly its original neighbours after inclusion. -/
theorem neighbor_card (i : I) (a : V i) :
    Nat.card ((disj G).neighborSet ⟨i,a⟩) = Nat.card ((G i).neighborSet a) := by
  let f : (G i).neighborSet a → (disj G).neighborSet ⟨i,a⟩ :=
    fun v ↦ ⟨⟨i,v.val⟩, (same G).mpr v.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      exact Subtype.ext (sigma_mk_injective (congrArg Subtype.val h))
    · rintro ⟨⟨j,b⟩, hb⟩
      have h : i = j := adj_index G hb
      subst j
      exact ⟨⟨b, (same G).mp hb⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem sum_neighbor_card {α : Type} [Fintype α] (H : SimpleGraph α) :
    (∑ a, Nat.card (H.neighborSet a)) = 2 * Nat.card H.edgeSet := by
  classical
  simp_rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  rw [← edgeFinset_card, sum_degrees_eq_twice_card_edges]

theorem disj_edges [Fintype I] [∀ i, Fintype (V i)] :
    Nat.card (disj G).edgeSet = ∑ i, Nat.card (G i).edgeSet := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← sum_neighbor_card, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [neighbor_card, sum_neighbor_card]

theorem disj_components (hc : ∀ i, (G i).Connected) :
    Nat.card (disj G).ConnectedComponent = Nat.card I := by
  let v := fun i ↦ Classical.choice (hc i).nonempty
  let f := fun i ↦ (disj G).connectedComponentMk ⟨i, v i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact reach_index G (ConnectedComponent.exact h)
    · intro c
      induction c using ConnectedComponent.ind with
      | _ w =>
        obtain ⟨i, a⟩ := w
        exact ⟨i, ConnectedComponent.sound (reach G hc i _ _)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem disj_compl_connected [Nontrivial I] (hc : ∀ i, (G i).Connected) :
    (disj G)ᶜ.Connected := by
  have hn : Nonempty (Sigma V) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨u⟩ := (hc i).nonempty
    exact ⟨⟨i,u⟩⟩
  have across : ∀ {u v : Sigma V}, u.1 ≠ v.1 → (disj G)ᶜ.Adj u v := by
    intro u v huv
    exact ((disj G).compl_adj u v).mpr
      ⟨fun he ↦ huv (congrArg Sigma.fst he), fun h ↦ huv (adj_index G h)⟩
  constructor
  intro u v
  by_cases huv : u.1 = v.1
  · obtain ⟨j, hj⟩ := exists_ne u.1
    obtain ⟨w⟩ := (hc j).nonempty
    have hw : (disj G)ᶜ.Adj u ⟨j,w⟩ := across hj.symm
    have hw' : (disj G)ᶜ.Adj ⟨j,w⟩ v := across (by rw [← huv]; exact hj)
    exact hw.reachable.trans hw'.reachable
  · exact (across huv).reachable

end Union

/-- All forest data are attached to a single graph. -/
structure Good {α : Type} (F : SimpleGraph α) (N q : ℕ) : Prop where
  order : Nat.card α = N
  acyclic : F.IsAcyclic
  components : Nat.card F.ConnectedComponent = q
  edges : Nat.card F.edgeSet = N - q
  fixed : ∀ (e : F ≃g F) v, e v = v
  bounds : ∀ v, 1 ≤ Nat.card (F.neighborSet v) ∧ Nat.card (F.neighborSet v) ≤ 3
  attained : ∃ v, Nat.card (F.neighborSet v) = 3
  complement : Fᶜ.Connected

namespace Good
variable {α β : Type} {F : SimpleGraph α} {H : SimpleGraph β} {N q : ℕ} (h : Good F N q)
include h

theorem no_isolates (v : α) : ∃ w, F.Adj v w := by
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp (h.bounds v).1).1
  exact ⟨w.val, w.property⟩

theorem degree (v : α) [Fintype (F.neighborSet v)] : 1 ≤ F.degree v ∧ F.degree v ≤ 3 := by
  simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using h.bounds v

theorem rigid (e : F ≃g F) : e = Iso.refl := DFunLike.ext _ _ (h.fixed e)

theorem transfer (e : F ≃g H) : Good H N q := by
  have ec : Fᶜ ≃g Hᶜ := by
    refine ⟨e.toEquiv, ?_⟩
    intro u v
    change Hᶜ.Adj (e u) (e v) ↔ Fᶜ.Adj u v
    rw [compl_adj, compl_adj, e.map_adj_iff, e.injective.ne_iff]
  refine ⟨(Nat.card_congr e.toEquiv).symm.trans h.order,
    e.isAcyclic_iff.mp h.acyclic, (Nat.card_congr e.connectedComponentEquiv).symm.trans h.components,
    (Nat.card_congr e.mapEdgeSet).symm.trans h.edges, ?_, ?_, ?_, ec.connected_iff.mp h.complement⟩
  · intro f w
    obtain ⟨v, rfl⟩ := e.surjective w
    have he := h.fixed ((e.trans f).trans e.symm) v
    change e.symm (f (e v)) = v at he
    exact e.symm.injective (he.trans (e.symm_apply_apply v).symm)
  · intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← Nat.card_congr (e.mapNeighborSet v)]
    exact h.bounds v
  · obtain ⟨v, hv⟩ := h.attained
    exact ⟨e v, (Nat.card_congr (e.mapNeighborSet v)).symm.trans hv⟩

end Good
section Assembly

open Spine
variable {N k b q r : ℕ}

/-- All excess vertices go to the single distinguished index. -/
def extra (last : Fin q) (r : ℕ) (i : Fin q) := if i = last then r else 0

/-- The word and the extra length are always used on the very same summand. -/
def blocks (code : Fin q ↪ (Fin k → Bool)) (last : Fin q) (r : ℕ) :
    ∀ i, SimpleGraph (Vertex k (extra last r i)) :=
  fun i ↦ graph (code i) (extra last r i)

theorem assembly (h : BlockBounds N k b q r) (code : Fin q ↪ (Fin k → Bool)) (last : Fin q) :
    Good (disj (blocks code last r)) N q := by
  classical
  let G := blocks code last r
  have hc : ∀ i, (G i).Connected := fun i ↦ connected _ _
  have hn : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    have := h.hq
    omega)
  refine ⟨?_, disj_acyclic G (fun i ↦ (tree _ _).isAcyclic),
    (disj_components G hc).trans (by simp), ?_, ?_, ?_, ?_, disj_compl_connected G hc⟩
  · rw [Nat.card_eq_fintype_card]
    apply h.card_blocks last
    intro i
    rw [card_vertex, h.hb]
    rfl
  · rw [disj_edges]
    refine Eq.trans ?_ (h.sum_edges last)
    apply Finset.sum_congr rfl
    intro i _
    rw [h.hb]
    exact edge_count (code i) (extra last r i)
  · apply disj_fixed G hc
    · intro i j e
      exact code.injective (classify e).2
    · exact fun _ f v ↦ fixed f v
  · rintro ⟨i,v⟩
    rw [neighbor_card]
    have hd := degree_bounds (code i) v
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact hd
  · refine ⟨⟨last, sp k (extra last r last) 2⟩, ?_⟩
    rw [neighbor_card, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact marker_degree _ _

/-- Relabel the disjoint union on Fin N without changing any of its properties. -/
theorem assemble_fin (h : BlockBounds N k b q r) :
    ∃ F : SimpleGraph (Fin N), Good F N q := by
  obtain ⟨code⟩ := h.codes
  let last : Fin q := ⟨q - 1, by have := h.hq; omega⟩
  have hs := assembly h code last
  let e := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hs.order : Fintype.card (Σ i, Vertex k (extra last r i)) = N)
  exact ⟨_, hs.transfer (Iso.map e _)⟩

/-- For every admissible N, the prescribed q components meet all the forest requirements. -/
theorem exists_forest (N : ℕ) (hN : 512 ≤ N) :
    ∃ F : SimpleGraph (Fin N), Good F N (N / (3 * Nat.log 2 N + 7)) :=
  assemble_fin (blockBounds N hN)

end Assembly
end P30.Forest
