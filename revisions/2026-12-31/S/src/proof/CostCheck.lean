import InvariantTrees
open SimpleGraph Real
open scoped Classical
namespace P30.G29Q
variable {N : ℕ} {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}
/-- Keep all graph parameters tied to the same graph and pair. -/
theorem costCheck (hn : 512 ≤ N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) :
    let F := missingOld G e
    ratio G - exp (-2) ≤ 2 * (Nat.card (Coloured.Trees F) : ℝ) / N ∧
    (Nat.card (Shared G u v) = N → F.maxDegree ≤ 3 →
      (∀ C : F.ConnectedComponent, C.toSimpleGraph.IsTree) →
      0 < ratio G ∧
      0 ≤ -2 + 2 * (Nat.card F.ConnectedComponent : ℝ) / N - log (ratio G) ∧
      -2 + 2 * (Nat.card F.ConnectedComponent : ℝ) / N - log (ratio G) ≤ 12 / N) := by
  intro F
  let a := Nat.card (Coloured.Trees F)
  let s := Nat.card (Shared G u v)
  let m := F.edgeFinset.card
  have hN : 0 < N := by omega
  have hp : (0:ℝ) < N := by positivity
  let r : Fin N := ⟨0,hN⟩
  obtain ⟨μ,lo,hi,h6,hsum,hprod⟩ := exists_lap_minor_formula F hN
  have hr : ratio G = (s : ℝ) / N * ∏ i, (1 - μ i / N) := by
    rw [ratio, count_labelled hN h hg e, Nat.cast_mul, matrixTree_proved]
    simpa only [F, missingOld, compl_compl, s] using hprod r s
  have hex : ratio G ≤ exp (-(2 * (m : ℝ) / N)) := by
    have hf (i) : 0 ≤ 1 - μ i / N :=
      sub_nonneg.mpr ((div_le_one hp).mpr (hi i))
    rw [hr]
    calc
      _ ≤ ∏ i, (1 - μ i / N) := mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ hf i)
          ((div_le_one hp).mpr (by exact_mod_cast shared_bound (G := G) h))
      _ ≤ ∏ i, exp (-(μ i / N)) := by
        apply Finset.prod_le_prod (fun i _ ↦ hf i)
        intro i _
        rw [sub_eq_neg_add]
        exact add_one_le_exp _
      _ = _ := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum,m]
  constructor
  · have ht : a ≤ N ∧ N-a ≤ m := by
      rw [show m = Nat.card F.edgeSet by rw [Nat.card_eq_fintype_card, ← edgeFinset_card]]
      have ht := Coloured.tree_count (F := F) (colour := colour G e) (rigid_colour hg e) 1
      simpa only [Fintype.card_fin] using And.intro ht.1 ht.2.1
    have hmass : (N : ℝ) ≤ m + (a : ℝ) := by exact_mod_cast Nat.sub_le_iff_le_add.mp ht.2
    have hstep : 2 * (a : ℝ) / N ≤ 2 := by
      apply (div_le_iff₀ hp).mpr
      linarith only [show (a : ℝ) ≤ N by exact_mod_cast ht.1]
    apply sub_le_iff_le_add'.mpr
    refine hex.trans (le_trans (Real.exp_le_exp.mpr ?_) (upperExpShift (by positivity) hstep))
    rw [← neg_div, ← sub_le_iff_le_add, div_sub_div_same]
    apply (div_le_iff₀ hp).mpr
    linarith only [hmass]
  intro hfull hd htrees
  let _ := Fintype.ofFinite F.ConnectedComponent
  let q := Nat.card F.ConnectedComponent
  have he : m + q = N := by
    change F.edgeFinset.card + Nat.card F.ConnectedComponent = N
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, ← Coloured.edge_sum, Nat.card_eq_fintype_card]
    calc
      _ = ∑ C : F.ConnectedComponent, (Nat.card C.toSimpleGraph.edgeSet + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ C : F.ConnectedComponent, Nat.card (C : Type) :=
        Finset.sum_congr rfl fun C _ ↦ (isTree_iff_connected_and_card.mp (htrees C)).2
      _ = N := by rw [Coloured.vertex_sum, Fintype.card_fin]
  have hm : (m : ℝ) = N - (q : ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast he
  have h12 : (12:ℝ) ≤ N := by exact_mod_cast (show 12 ≤ N by omega)
  have hrpos : 0 < ratio G := by
    rw [hr, show s = N from hfull, div_self hp.ne', one_mul]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr ((div_lt_one hp).mpr (by linarith [h6 hd i]))
  refine ⟨hrpos,sub_nonneg.mpr ?_,?_⟩
  · have hx := Real.log_le_log hrpos hex
    rw [Real.log_exp, hm] at hx
    convert hx using 1
    field_simp
    ring
  · rw [hr, show s = N from hfull, div_self hp.ne', one_mul]
    have hsum' : ∑ i, μ i = 2 * ((N:ℝ) - q) := by rw [hsum, ← hm]
    linarith only [lower_log_spectrum h12 (Nat.cast_nonneg q) μ lo (h6 hd) hsum']
#print axioms costCheck
end P30.G29Q
