import G29IncidenceCycle
import G29IncidenceTree

namespace G29Incidence
open SimpleGraph P30 Matrix Finset
noncomputable section
variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Representatives only have to be specified on actual edges. -/
theorem directed_gram (o : ↥G.edgeFinset → Fin N × Fin N)
    (ho : ∀ e, s((o e).1, (o e).2) = e.val) :
    let B : Matrix (Fin N) ↥G.edgeFinset ℝ := Matrix.of fun i e =>
      (if i = (o e).1 then 1 else 0) - (if i = (o e).2 then 1 else 0)
    (∃ σ : Flip N, B = full G σ) ∧ B * Bᵀ = G.lapMatrix ℝ := by
  let extO := fun e => if h : e ∈ G.edgeFinset then o ⟨e,h⟩ else endpoints e
  have spec (e) : s((extO e).1,(extO e).2) = e := by
    unfold extO
    split
    · exact ho _
    · exact endpoints_spec _
  obtain ⟨σ,hσ⟩ := realize extO spec
  intro B
  have eq : B = full G σ := by
    ext i e
    have h := (hσ i e.val).symm
    simp only [extO, dif_pos e.property] at h
    exact h
  exact ⟨⟨σ,eq⟩, by rw [eq,full_gram]⟩

/-- The cycle branch of the same Cauchy–Binet sum as tree_gram. -/
theorem cycle_gram (σ : Flip N) (r : Fin N)
    (hs : G.edgeFinset.card = Fintype.card {i // i ≠ r}) (hc : ¬ G.IsAcyclic) :
    (colGram (rooted σ r) G.edgeFinset).det = 0 := by
  unfold SimpleGraph.IsAcyclic at hc
  push Not at hc
  obtain ⟨a,p,hp⟩ := hc
  let f : {i // i ≠ r} ≃ ↥G.edgeFinset :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])
  rw [colGram_square _ _ f, cycle_minor_zero σ G.edgeFinset p hp
    (fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet he)) r f]
  norm_num
end
end G29Incidence
