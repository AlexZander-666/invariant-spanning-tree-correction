import G29Incidence

namespace G29Incidence
open SimpleGraph P30 Matrix Finset
noncomputable section
variable {N : ℕ} {G : SimpleGraph (Fin N)}
  (σ : Flip N) (S : Finset (Sym2 (Fin N)))

/-- A trail has a signed unit coefficient on each of its edges, zero
elsewhere. Its boundary consists of the two endpoint indicators. -/
theorem trail_boundary {a b : Fin N} (p : G.Walk a b) (hp : p.IsTrail)
    (hs : ∀ e ∈ p.edges, e ∈ S) :
    ∃ c : Sym2 (Fin N) → ℝ,
      (∀ e ∈ p.edges, |c e| = 1) ∧ (∀ e ∉ p.edges, c e = 0) ∧
      ∀ i, ∑ e ∈ S, entry σ i e * c e =
        (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  induction p with
  | nil => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @cons a b d h p ih =>
    obtain ⟨ht, hf⟩ := (Walk.isTrail_cons h p).mp hp
    have hm : s(a,b) ∈ S := hs _ (by simp)
    obtain ⟨c, hc, hz, hb⟩ := ih ht (fun e he => hs e (by simp [he]))
    obtain ⟨t, hu, he⟩ := stepSign σ a b
    refine ⟨fun e => (if e = s(a,b) then t else 0) + c e, ?_, ?_, ?_⟩
    · intro e hmem
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hm'
      · simp [hz _ hf, hu]
      · have hn : e ≠ s(a,b) := fun eq => hf (eq ▸ hm')
        simp [hn, hc _ hm']
    · intro e hmem
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hmem
      simp [hmem.1, hz _ hmem.2]
    · intro i
      simp only [mul_add, sum_add_distrib, hb, mul_ite, mul_zero, sum_ite_eq', if_pos hm]
      rw [mul_comm, he, sub_add_sub_cancel]

/-- The same nonzero relation before and after removing any root.
The selected set may contain extra edges. -/
theorem cycle_dependence {a : Fin N} (p : G.Walk a a) (hp : p.IsCycle)
    (hs : ∀ e ∈ p.edges, e ∈ S) :
    ∃ c : ↥S → ℝ, c ≠ 0 ∧
      (∀ e : ↥S, |c e| = if e.val ∈ p.edges then 1 else 0) ∧
      (∀ i, ∑ e : ↥S, entry σ i e.val * c e = 0) ∧
      ∀ r i, ∑ e : ↥S, rooted σ r i e.val * c e = 0 := by
  obtain ⟨c, hc, hz, hb⟩ := trail_boundary σ S p hp.isTrail hs
  have bal (i : Fin N) : ∑ e : ↥S, entry σ i e.val * c e.val = 0 := by
    rw [sum_coe_sort S (fun e => entry σ i e * c e), hb, sub_self]
  refine ⟨fun e => c e.val, ?_, ?_, bal, ?_⟩
  · have hn := Walk.edges_eq_nil.not.mpr hp.not_nil
    have hm := List.head_mem hn
    intro he
    have h0 : c (p.edges.head hn) = 0 := congrFun he ⟨_, hs _ hm⟩
    have := hc _ hm
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  · intro e
    split
    · exact hc _ (by assumption)
    · exact (congrArg abs (hz e.val (by assumption))).trans abs_zero
  · exact fun _ i => bal i.val

theorem cycle_minor_zero {a : Fin N} (p : G.Walk a a) (hp : p.IsCycle)
    (hs : ∀ e ∈ p.edges, e ∈ S) (r : Fin N) (f : {i // i ≠ r} ≃ ↥S) :
    ((rooted σ r).submatrix id (fun j => (f j).val)).det = 0 := by
  obtain ⟨c, hc, _, bal, _⟩ := cycle_dependence σ S p hp hs
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c ∘ f, ?_, ?_⟩
  · intro hz
    apply hc
    funext e
    obtain ⟨j, rfl⟩ := f.surjective e
    exact congrFun hz j
  · funext i
    exact (f.sum_comp (fun e => entry σ i.val e.val * c e)).trans (bal i.val)

theorem cycle_graph [DecidableRel G.Adj] {a : Fin N} (p : G.Walk a a) (hp : p.IsCycle) :
    ∃ c : ↥G.edgeFinset → ℝ, c ≠ 0 ∧ full G σ *ᵥ c = 0 := by
  obtain ⟨c, hc, _, bal, _⟩ := cycle_dependence σ G.edgeFinset p hp
    (fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet he))
  exact ⟨c, hc, funext bal⟩
end
end G29Incidence
