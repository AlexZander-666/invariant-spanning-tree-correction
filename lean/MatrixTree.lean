import IncidenceMinors
import MinorConnected

/-! Kirchhoff's matrix-tree theorem for finite labelled simple graphs.
The cofactor and the tree count use the same vertex set and graph. -/

namespace P30
open Matrix Finset SimpleGraph

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- The root-deleted incidence Gram determinant is the chosen cofactor. -/
theorem rooted_gram_det (r : Fin N) :
    (colGram (rootedInc r) G.edgeFinset).det = lapMinor G r := by
  rw [rooted_gram_lap]
  rfl

/-- Subsets of the original edge set contain no loops. -/
theorem edgeFinset_from_subset (S : Finset (Sym2 (Fin N))) (hs : S ⊆ G.edgeFinset)
    [Fintype (fromEdgeSet (S : Set (Sym2 (Fin N)))).edgeSet] :
    (fromEdgeSet (S : Set (Sym2 (Fin N)))).edgeFinset = S := by
  ext e
  rw [mem_edgeFinset, edgeSet_fromEdgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.edgeSet_subset_compl_diagSet (mem_edgeFinset.mp (hs h))⟩⟩

/-- For an edge set of size N−1, being a tree is equivalent to the
nonvanishing of its root-deleted incidence Gram determinant. -/
theorem tree_iff_gram_ne_zero (r : Fin N)
    (hc : G.edgeFinset.card = Fintype.card {i // i ≠ r}) :
    G.IsTree ↔ (colGram (rootedInc r) G.edgeFinset).det ≠ 0 := by
  rw [rooted_gram_det, SimpleGraph.isTree_iff_connected_and_card]
  have hv : Fintype.card {i // i ≠ r} + 1 = N := by
    change Fintype.card {i // ¬i = r} + 1 = N
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin, Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Nat.zero_le r.val |>.trans_lt r.isLt)
  refine ⟨fun h ↦ lapMinor_ne_zero_of_connected G r h.1,
    fun h ↦ ⟨connected_of_lapMinor_ne_zero G r h, ?_⟩⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hc, hv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The matrix-tree theorem, including disconnected graphs and the singleton graph. -/
theorem lapMinor_eq_card_trees (r : Fin N) :
    lapMinor G r = (Nat.card {T : SimpleGraph (Fin N) // T ≤ G ∧ T.IsTree} : ℝ) := by
  classical
  let D := {i // i ≠ r}
  let Trees := {T : SimpleGraph (Fin N) // T ≤ G ∧ T.IsTree}
  let _ := Fintype.ofFinite Trees
  let w := fun S ↦ (colGram (rootedInc r) S).det
  let subsets := G.edgeFinset.powersetCard (Fintype.card D)
  have hcount (T : Trees) : T.val.edgeFinset.card = Fintype.card D := by
    have h := T.property.2.card_edgeFinset
    change T.val.edgeFinset.card = Fintype.card {i // ¬i = r}
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hsum : (∑ T : Trees, (1 : ℝ)) = ∑ S ∈ subsets with w S ≠ 0, w S := by
    refine Finset.sum_bij (fun T _ ↦ T.val.edgeFinset) ?_ ?_ ?_ ?_
    · intro T _
      have hc := hcount T
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨edgeFinset_subset_edgeFinset.mpr T.property.1, hc⟩,
        (tree_iff_gram_ne_zero T.val r hc).mp T.property.2⟩
    · intro A _ B _ hab
      exact Subtype.ext (edgeFinset_inj.mp hab)
    · intro S hS
      obtain ⟨hsub, hn⟩ := mem_filter.mp hS
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hsub
      obtain ⟨T, hT⟩ : ∃ T : SimpleGraph (Fin N), T.edgeSet = (S : Set (Sym2 (Fin N))) := by
        refine ⟨fromEdgeSet (S : Set (Sym2 (Fin N))), ?_⟩
        rw [← coe_edgeFinset, edgeFinset_from_subset G S hs]
      have he : T.edgeFinset = S := Finset.coe_injective ((coe_edgeFinset T).trans hT)
      have ht : T ≤ G := edgeFinset_subset_edgeFinset.mp (he.symm ▸ hs)
      have tr : T.IsTree := by
        rw [tree_iff_gram_ne_zero T r (by rw [he]; exact hc), he]
        exact hn
      exact ⟨⟨T, ht, tr⟩, mem_univ _, he⟩
    · intro T _
      have hc := hcount T
      exact ((rooted_gram_zero_one r T.val.edgeFinset hc).resolve_left
        ((tree_iff_gram_ne_zero T.val r hc).mp T.property.2)).symm
  rw [sum_filter_of_ne (fun _ _ h ↦ h)] at hsum
  rw [← rooted_gram_det G r, cauchy_gram]
  change (∑ S ∈ subsets, w S) = (Nat.card Trees : ℝ)
  rw [← hsum, Nat.card_eq_fintype_card]
  simp

end P30
