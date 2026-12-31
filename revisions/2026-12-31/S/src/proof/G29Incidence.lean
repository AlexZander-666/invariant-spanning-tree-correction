import MatrixTree

/-! All pairs have reference endpoints in P30. A Boolean on a pair reverses
its entire column. Values on unused pairs are immaterial. -/
namespace G29Incidence
open SimpleGraph P30 Matrix Finset
noncomputable section
variable {N : ℕ}
abbrev Flip (N : ℕ) := Sym2 (Fin N) → Bool

def entry (σ : Flip N) (i : Fin N) (e : Sym2 (Fin N)) : ℝ :=
  if σ e then -signedInc i e else signedInc i e

theorem reference (i : Fin N) (e : Sym2 (Fin N)) :
    entry (fun _ => false) i e = signedInc i e := rfl

theorem reverse (σ : Flip N) (i : Fin N) (e : Sym2 (Fin N)) :
    entry (fun a => !(σ a)) i e = -entry σ i e := by
  cases h : σ e <;> simp [entry, h]

/-- Any prescribed ordered representatives are realized by a mask. -/
theorem realize (o : Sym2 (Fin N) → Fin N × Fin N)
    (ho : ∀ e, s((o e).1, (o e).2) = e) :
    ∃ σ : Flip N, ∀ i e, entry σ i e =
      (if i = (o e).1 then 1 else 0) - (if i = (o e).2 then 1 else 0) := by
  refine ⟨fun e => decide ((endpoints e).1 ≠ (o e).1), fun i e => ?_⟩
  rcases Sym2.eq_iff.mp ((endpoints_spec e).trans (ho e).symm) with h | h
  · simp [entry, signedInc, h.1, h.2]
  · by_cases he : (o e).2 = (o e).1
    · simp [entry, signedInc, h.1, h.2, he]
    · simp [entry, signedInc, h.1, h.2, he, neg_sub]

theorem stepSign (σ : Flip N) (a b : Fin N) :
    ∃ t : ℝ, |t| = 1 ∧ ∀ i, t * entry σ i s(a,b) =
      (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  rcases Sym2.eq_iff.mp (endpoints_spec s(a,b)) with h | h <;>
    cases hb : σ s(a,b)
  · exact ⟨1, by simp, fun i => by simp [entry, signedInc, h.1, h.2, hb]⟩
  · exact ⟨-1, by simp, fun i => by simp [entry, signedInc, h.1, h.2, hb]⟩
  · exact ⟨-1, by simp, fun i => by simp [entry, signedInc, h.1, h.2, hb, neg_sub]⟩
  · exact ⟨1, by simp, fun i => by simp [entry, signedInc, h.1, h.2, hb, neg_sub]⟩

theorem product (σ : Flip N) (i j : Fin N) (e : Sym2 (Fin N)) :
    entry σ i e * entry σ j e = signedInc i e * signedInc j e := by
  cases h : σ e <;> simp [entry,h]

def rooted (σ : Flip N) (r : Fin N) : Matrix {i // i ≠ r} (Sym2 (Fin N)) ℝ :=
  Matrix.of fun i e => entry σ i.val e

theorem rooted_reference (r : Fin N) : rooted (fun _ => false) r = rootedInc r := rfl

theorem rooted_flip (σ : Flip N) (r : Fin N) (S : Finset (Sym2 (Fin N))) :
    colGram (rooted σ r) S = colGram (rootedInc r) S := by
  ext i j
  exact sum_congr rfl fun e _ => product σ i.val j.val e

variable (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

def full (σ : Flip N) : Matrix (Fin N) ↥G.edgeFinset ℝ :=
  Matrix.of fun i e => entry σ i e.val

theorem full_gram (σ : Flip N) : full G σ * (full G σ)ᵀ = G.lapMatrix ℝ := by
  ext i j
  have h : ∑ e ∈ G.edgeFinset, G.incMatrix ℝ i e * G.incMatrix ℝ j e =
      (G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ) i j := by
    rw [mul_apply]
    refine sum_subset (subset_univ _) ?_
    intro e _ he
    have hne : e ∉ G.incidenceSet i := fun hi => he (mem_edgeFinset.mpr hi.1)
    rw [SimpleGraph.incMatrix_of_notMem_incidenceSet G hne, zero_mul]
  rw [mul_apply]
  change ∑ e : ↥G.edgeFinset, entry σ i e.val * entry σ j e.val = _
  rw [sum_coe_sort G.edgeFinset (fun e => entry σ i e * entry σ j e),
    sum_congr rfl (fun e he => (product σ i j e).trans
      (signedInc_mul G i j e (mem_edgeFinset.mp he))),
    ← Finset.mul_sum, h, SimpleGraph.incMatrix_mul_transpose]
  by_cases hij : i = j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij]
  split <;> simp

theorem full_flip (σ τ : Flip N) :
    full G σ * (full G σ)ᵀ = full G τ * (full G τ)ᵀ :=
  (full_gram G σ).trans (full_gram G τ).symm

theorem oriented_cofactor (σ : Flip N) (r : Fin N) :
    (colGram (rooted σ r) G.edgeFinset).det =
      (Nat.card {T : SimpleGraph (Fin N) // T ≤ G ∧ T.IsTree} : ℝ) := by
  rw [rooted_flip, rooted_gram_det, lapMinor_eq_card_trees]
end
end G29Incidence
