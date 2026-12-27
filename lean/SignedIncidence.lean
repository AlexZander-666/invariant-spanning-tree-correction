import CauchyGram
import Complement
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A single choice of orientation is used for every subgraph of the same complete graph. -/

namespace P30

open Matrix Finset SimpleGraph
noncomputable section

variable {N : ℕ}

/-- Choose an ordered representative for each unordered pair. -/
def endpoints (e : Sym2 (Fin N)) : Fin N × Fin N :=
  Classical.choose (show ∃ p : Fin N × Fin N, s(p.1, p.2) = e by
    induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩)

/-- Forgetting the orientation recovers the original edge. -/
theorem endpoints_spec (e : Sym2 (Fin N)) : s((endpoints e).1, (endpoints e).2) = e :=
  Classical.choose_spec (show ∃ p : Fin N × Fin N, s(p.1, p.2) = e by
    induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩)

/-- Signed vertex-edge incidence, independent of the graph. -/
def signedInc (v : Fin N) (e : Sym2 (Fin N)) : ℝ :=
  (if v = (endpoints e).1 then 1 else 0) - (if v = (endpoints e).2 then 1 else 0)

/-- Remove the root row. -/
def rootedInc (r : Fin N) : Matrix {i // i ≠ r} (Sym2 (Fin N)) ℝ :=
  Matrix.of fun i e ↦ signedInc i.val e

variable (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Diagonal incidence products are unchanged and off-diagonal products change sign. -/
theorem signedInc_mul (i j : Fin N) (e : Sym2 (Fin N)) (he : e ∈ G.edgeSet) :
    signedInc i e * signedInc j e =
      (if i = j then (1 : ℝ) else -1) * (G.incMatrix ℝ i e * G.incMatrix ℝ j e) := by
  let a := (endpoints e).1
  let b := (endpoints e).2
  have h : s(a, b) = e := endpoints_spec e
  have hadj : G.Adj a b := G.mem_edgeSet.mp (h.symm ▸ he)
  have hab := hadj.ne
  have hba := hab.symm
  have hi (x : Fin N) : G.incMatrix ℝ x e = if x = a ∨ x = b then 1 else 0 := by
    rw [← h, SimpleGraph.incMatrix_apply']
    simp [SimpleGraph.mk'_mem_incidenceSet_iff, hadj]
  rw [hi, hi]
  change ((if i = a then 1 else 0) - (if i = b then 1 else 0)) *
    ((if j = a then 1 else 0) - (if j = b then 1 else 0)) = _
  rcases eq_or_ne i a with rfl | hia <;> rcases eq_or_ne j a with rfl | hja <;>
    simp_all <;> split_ifs <;> simp_all

/-- The selected Gram matrix is exactly the principal Laplacian submatrix. -/
theorem rooted_gram_lap (r : Fin N) :
    colGram (rootedInc r) G.edgeFinset =
      (G.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
        (fun i : {i // i ≠ r} ↦ i.val) := by
  ext i j
  have h : ∑ e ∈ G.edgeFinset, G.incMatrix ℝ i.val e * G.incMatrix ℝ j.val e =
      (G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ) i.val j.val := by
    rw [mul_apply]
    refine sum_subset (subset_univ _) ?_
    intro e _ he
    have hne : e ∉ G.incidenceSet i.val := fun hi ↦ he (mem_edgeFinset.mpr hi.1)
    rw [SimpleGraph.incMatrix_of_notMem_incidenceSet G hne, zero_mul]
  change (∑ e ∈ G.edgeFinset, signedInc i.val e * signedInc j.val e) = _
  rw [sum_congr rfl (fun e he ↦ signedInc_mul G i.val j.val e (mem_edgeFinset.mp he)),
    ← Finset.mul_sum, h, SimpleGraph.incMatrix_mul_transpose]
  by_cases hij : i.val = j.val <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij]
  split <;> simp

end
end P30
