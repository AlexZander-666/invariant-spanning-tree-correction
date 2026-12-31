import G29IncidenceLeaf

namespace G29Incidence
open SimpleGraph P30 Matrix Finset
noncomputable section

variable {N k : ℕ} {V : Type} {G : SimpleGraph V} {r : V} {f : V → Fin N}
  [Fintype V] [DecidableRel G.Adj]

theorem nonroot_leaf [Nontrivial V] (T : G.IsTree) (r : V) :
    ∃ l, l ≠ r ∧ G.degree l = 1 := by
  obtain ⟨a,b,hn,ha,hb⟩ := T.exists_ne_and_degree_eq_one
  by_cases h : a = r
  · exact ⟨b, h ▸ hn.symm, hb⟩
  · exact ⟨a,h,ha⟩

/-- Induct on the number of surviving nonroot rows, not on the ambient order. -/
theorem tree_minor (σ : Flip N) {u : Fin k → Fin N} {e : Fin k → Sym2 (Fin N)}
    (L : Layout G r f u e) (T : G.IsTree) : |(minor σ u e).det| = 1 := by
  induction k generalizing V with
  | zero => simp
  | succ k ih =>
    obtain ⟨x,hx,_⟩ := L.vertices 0
    let _ : Nontrivial V := ⟨x,r,hx⟩
    obtain ⟨l, hl, hd⟩ := nonroot_leaf T r
    obtain ⟨T', _, _, _, _, _, _, _, _, L', step⟩ := leaf_step σ L T l hl hd
    rw [step]
    classical
    exact ih L' T'

variable (X : SimpleGraph (Fin N)) [DecidableRel X.Adj] (w : Fin N)

theorem rooted_layout (a : Fin k ≃ {i // i ≠ w}) (b : Fin k ≃ ↥X.edgeFinset) :
    Layout X w id (fun i => (a i).val) (fun j => (b j).val) := by
  refine ⟨Function.injective_id, Subtype.val_injective.comp a.injective,
    Subtype.val_injective.comp b.injective, fun i => ⟨_, (a i).property, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨a.symm ⟨x,hx⟩, by simp⟩
  · intro j
    have h := mem_edgeFinset.mp (b j).property
    have hp := endpoints_spec (b j).val
    exact ⟨_, _, X.mem_edgeSet.mp (hp.symm ▸ h), hp.symm⟩
  · intro x y h
    exact ⟨b.symm ⟨s(x,y), mem_edgeFinset.mpr (X.mem_edgeSet.mpr h)⟩, by simp⟩

theorem tree_order (T : X.IsTree) : Nonempty ({i // i ≠ w} ≃ ↥X.edgeFinset) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  have h := T.card_edgeFinset
  change Fintype.card {i // ¬i = w} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
  omega

/-- Arbitrary root and arbitrary column order, including the singleton tree. -/
theorem tree_det (σ : Flip N) (T : X.IsTree) (b : {i // i ≠ w} ≃ ↥X.edgeFinset) :
    |((rooted σ w).submatrix id (fun j => (b j).val)).det| = 1 := by
  let a := (Fintype.equivFin {i // i ≠ w}).symm
  rw [← Matrix.det_submatrix_equiv_self a]
  exact tree_minor σ (rooted_layout X w a (a.trans b)) T

theorem reference_tree_det (T : X.IsTree) (b : {i // i ≠ w} ≃ ↥X.edgeFinset) :
    |((rootedInc w).submatrix id (fun j => (b j).val)).det| = 1 :=
  tree_det X w (fun _ => false) T b

/-- Direct return from leaf expansion to the Cauchy–Binet summand. -/
theorem tree_gram (σ : Flip N) (T : X.IsTree) :
    (colGram (rooted σ w) X.edgeFinset).det = 1 := by
  obtain ⟨b⟩ := tree_order X w T
  rw [colGram_square _ _ b, ← sq_abs, tree_det X w σ T b, one_pow]
end
end G29Incidence
