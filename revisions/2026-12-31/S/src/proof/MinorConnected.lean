import Complement
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A principal Laplacian cofactor vanishes precisely for disconnected graphs. -/

namespace P30

open Matrix Finset SimpleGraph

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- For a vector vanishing at the root, the missing Laplacian equation follows
from the other equations, since all column sums vanish. -/
theorem lap_restrict_kernel (r : Fin N) (x : Fin N → ℝ) (hr : x r = 0) :
    (G.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
      (fun i : {i // i ≠ r} ↦ i.val) *ᵥ (fun i ↦ x i.val) = 0 ↔
      G.lapMatrix ℝ *ᵥ x = 0 := by
  let A := (G.lapMatrix ℝ).submatrix (fun i : {i // i ≠ r} ↦ i.val)
    (fun i : {i // i ≠ r} ↦ i.val)
  have h (i : {i // i ≠ r}) :
      (G.lapMatrix ℝ *ᵥ x) i.val = (A *ᵥ fun j ↦ x j.val) i := by
    simp only [mulVec, dotProduct, A, submatrix_apply]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ r, hr, mul_zero, zero_add]
  constructor
  · intro hz
    have ht (i : {i // i ≠ r}) : (G.lapMatrix ℝ *ᵥ x) i.val = 0 :=
      (h i).trans (congrFun hz i)
    have hsum : ∑ i, (G.lapMatrix ℝ *ᵥ x) i = 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, lap_col_sum]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ r, sum_eq_zero (fun i _ ↦ ht i), add_zero] at hsum
    ext i
    by_cases hi : i = r
    · exact hi.symm ▸ hsum
    · exact ht ⟨i, hi⟩
  · intro hz
    funext i
    exact (h i).symm.trans (congrFun hz i.val)

/-- In a connected graph a reduced Laplacian has no nonzero kernel vector. -/
theorem lapMinor_ne_zero_of_connected (r : Fin N) (hg : G.Connected) :
    lapMinor G r ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let x : Fin N → ℝ := fun i ↦ if hi : i ≠ r then v ⟨i, hi⟩ else 0
  have hr : x r = 0 := by simp [x]
  have hx : (fun i : {i // i ≠ r} ↦ x i.val) = v := by
    funext i
    simp [x, i.property]
  have h := (lap_restrict_kernel G r x hr).mp (by rw [hx]; exact hker)
  apply hv
  rw [← hx]
  funext i
  exact ((G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp h) i.val r
    (hg.preconnected _ _)).trans hr

/-- A component missing the root gives a nonzero vector in the kernel. -/
theorem connected_of_lapMinor_ne_zero (r : Fin N) (hne : lapMinor G r ≠ 0) :
    G.Connected := by
  classical
  have hreach (j : Fin N) : G.Reachable r j := by
    by_contra hn
    let x : Fin N → ℝ := fun i ↦ if G.Reachable r i then 0 else 1
    have hr : x r = 0 := by simp [x]
    have hz : G.lapMatrix ℝ *ᵥ x = 0 := by
      rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      intro a b hab
      have hiff : G.Reachable r a ↔ G.Reachable r b :=
        ⟨fun h ↦ h.trans hab, fun h ↦ h.trans hab.symm⟩
      simp [x, hiff]
    apply hne
    refine Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨fun i : {i // i ≠ r} ↦ x i.val, ?_, (lap_restrict_kernel G r x hr).mpr hz⟩
    intro h
    have hj : j ≠ r := by rintro rfl; exact hn (.refl _)
    have he := congrFun h ⟨j, hj⟩
    simp [x, hn] at he
  exact (connected_iff G).mpr ⟨fun i j ↦ (hreach i).symm.trans (hreach j), ⟨r⟩⟩

end P30
