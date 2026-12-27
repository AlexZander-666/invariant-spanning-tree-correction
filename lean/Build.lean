import Transport
import Forest
import ComplementBridge

namespace P30
open SimpleGraph

def MatrixTree : Prop := ∀ (N : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (r : Fin N), (Nat.card (Spanning H) : ℝ) = lapMinor H r

theorem build_all (mt : MatrixTree) (N : ℕ) (hN : 512 ≤ N) : Construction N := by
  classical
  obtain ⟨F,hF⟩ := Forest.exists_forest N hN
  let u : Fin (N+2) := ⟨0,by omega⟩
  let v : Fin (N+2) := ⟨1,by omega⟩
  have huv : u ≠ v := by simp [u,v]
  let e := labels huv
  let G := (missingGraph F e)ᶜ
  obtain ⟨hu, hv⟩ := universal_pair F e
  have hd : F.maxDegree ≤ 3 := F.maxDegree_le_of_forall_degree_le _ fun i ↦ (hF.degree i).2
  have he : F.edgeFinset.card + N / (3 * Nat.log 2 N + 7) = N := by
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, hF.edges]
    exact Nat.sub_add_cancel (Nat.div_le_self _ _)
  let r : Fin N := ⟨0, by omega⟩
  refine construction_of_minor G F r huv hu hv (lift_missing F e hF.no_isolates)
    (lift_rigid F e hF.fixed) hd he ?_
  intro hg
  rw [count_labelled (by omega) huv hg e, shared_full huv hu hv]
  change (↑(N * Nat.card (Spanning (((missingGraph F e)ᶜ.induce (oldSet u v)).comap e))) : ℝ) = _
  rw [old_compl, Nat.cast_mul, mt N Fᶜ r]
end P30
