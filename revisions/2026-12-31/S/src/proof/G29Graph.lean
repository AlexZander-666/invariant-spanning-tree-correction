import InvariantTrees
import G29Log
import G29Words

/-! The same missing graph supplies the component count, spectrum, and
normalised invariant tree count, including the explicit construction. -/
namespace P30.G29
open SimpleGraph Real
open scoped Classical

variable {N : ℕ} {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}

/-- Component summation as in the G29Q cost check, now with acyclicity
as the only graph hypothesis. -/
theorem forest_sum (F : SimpleGraph (Fin N)) (ht : F.IsAcyclic) :
    F.edgeFinset.card + Nat.card F.ConnectedComponent = N := by
  let _ := Fintype.ofFinite F.ConnectedComponent
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, ← Coloured.edge_sum, Nat.card_eq_fintype_card]
  calc
    _ = ∑ C : F.ConnectedComponent, (Nat.card C.toSimpleGraph.edgeSet + 1) := by
      simp [Finset.sum_add_distrib]
    _ = ∑ C : F.ConnectedComponent, Nat.card (C : Type) :=
      Finset.sum_congr rfl fun C _ ↦
        (isTree_iff_connected_and_card.mp (ht.isTree_connectedComponent C)).2
    _ = N := by rw [Coloured.vertex_sum, Fintype.card_fin]

/-- With a full common neighbourhood the unreduced product includes one
extra factor equal to one. No connectivity of the induced graph is needed. -/
theorem full_product (hn : 0 < N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) (hs : Nat.card (Shared G u v) = N) :
    ratio G = ∏ i, (1 - lapEigen (missingOld G e) i / N) := by
  let F := missingOld G e
  let t : Fin N := ⟨0, hn⟩
  have pos : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (N : ℝ)^N = (N : ℝ)^(N-1) * N := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hc : (count G : ℝ) = (N : ℝ) * lapMinor Fᶜ t := by
    rw [count_labelled hn h hg e, hs, Nat.cast_mul, matrixTree_proved N _ t]
    simp only [F, missingOld, compl_compl]
  rw [← lap_shift_normalized F hn, lap_shift_eq_compl_minor F t, ratio, hc, hp]
  change _ = (N : ℝ)^2 * lapMinor Fᶜ t / _
  field_simp

/-- Removing exactly one zero leaves every other eigenvalue, including
zeros of higher multiplicity. The product identity is for all test functions. -/
def Certified (F : SimpleGraph (Fin N)) (q : ℕ) (R : ℝ) : Prop :=
  ∃ μ : Fin (N-1) → ℝ,
    (∀ f : ℝ → ℝ, (∏ i, f (lapEigen F i)) = f 0 * ∏ j, f (μ j)) ∧
    Estimate N q R μ

theorem graph_estimate (hn : 512 ≤ N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) (hs : Nat.card (Shared G u v) = N)
    (ht : (missingOld G e).IsAcyclic) (hd : (missingOld G e).maxDegree ≤ 3) :
    Certified (missingOld G e) (Nat.card (missingOld G e).ConnectedComponent) (ratio G) := by
  let F := missingOld G e
  have hN : 0 < N := by omega
  have hm : (F.edgeFinset.card : ℝ) = N - (Nat.card F.ConnectedComponent : ℝ) :=
    eq_sub_of_add_eq (by exact_mod_cast forest_sum F ht)
  obtain ⟨μ, lo, hi, tr, spec⟩ := exists_reduced_lapEigen F hN
  have prod := full_product hN h hg e hs
  rw [spec (fun x ↦ 1 - x / N), zero_div, sub_zero, one_mul] at prod
  exact ⟨μ, spec, estimate (by exact_mod_cast (show 12 ≤ N by omega))
    (Nat.cast_nonneg _) lo (hi hd) (tr.trans (congrArg (2 * ·) hm)) prod⟩

/-- The lower estimate of Lemma "gain", with the intermediate sharp bound. -/
theorem gain (hn : 512 ≤ N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) (hs : Nat.card (Shared G u v) = N)
    (ht : (missingOld G e).IsAcyclic) (hd : (missingOld G e).maxDegree ≤ 3) :
    let q : ℝ := Nat.card (missingOld G e).ConnectedComponent
    let err := -2 + 2*q/N - log (ratio G)
    0 < ratio G ∧ 0 ≤ err ∧ err ≤ 12*(N-q)/N^2 ∧ err ≤ 12/N := by
  obtain ⟨_, _, H⟩ := graph_estimate hn h hg e hs ht hd
  exact ⟨H.positive, H.sign, H.sharp, H.coarse⟩

variable {k b q r : ℕ}

/-- Recover the actual missing graph after adjoining the two vertices.
The graph used in the estimate is identified up to labelled isomorphism
with the disjoint union of the prescribed words. -/
theorem restore (hn : 512 ≤ N) (hb : BlockBounds N k b q r) (h : u ≠ v)
    (e : Fin N ≃ oldSet u v) :
    ∃ G : SimpleGraph (Fin (N+2)), Eligible G ∧ Universal G u ∧ Universal G v ∧
      (∀ x, Universal G x ↔ x = u ∨ x = v) ∧
      (∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) ∧
      Nat.card (Shared G u v) = N ∧
      Nonempty (prescribed hb ≃g missingOld G e) ∧ Forest.Good (missingOld G e) N q ∧
      Certified (missingOld G e) q (ratio G) := by
  obtain ⟨F, iso, good⟩ := fin_copy hb
  let H := (missingGraph F e)ᶜ
  have old : missingOld H e = F := by rw [missingOld, old_compl, compl_compl]
  obtain ⟨hu, hv⟩ := universal_pair F e
  have hm := lift_missing F e good.no_isolates
  have group := full_group h hu hv hm (lift_rigid F e good.fixed)
  have hs := shared_full h hu hv
  have hgood : Forest.Good (missingOld H e) N q := old.symm ▸ good
  have hd := (missingOld H e).maxDegree_le_of_forall_degree_le 3
    (fun i ↦ (hgood.degree i).2)
  have cert := graph_estimate hn h group e hs hgood.acyclic hd
  rw [hgood.components] at cert
  refine ⟨H, eligible_of_pair h hu hv, hu, hv, ?_, group, hs, ?_, hgood, cert⟩
  · intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun a ↦ a.symm ▸ hu) (fun a ↦ a.symm ▸ hv)⟩
    by_contra hne
    obtain ⟨y, hy⟩ := hm x (not_or.mp hne).1 (not_or.mp hne).2
    exact (compl_adj H x y |>.mp hy).2 (hx y hy.ne)
  · rw [old]
    exact iso

/-- A single witness for each order, with no free choice of code, component
order, extension site, spectral assumptions or logarithm-domain assumptions. -/
theorem prescribed_lower (N : ℕ) (hn : 512 ≤ N) :
    let b := 3 * Nat.log 2 N + 7
    let q := N / b
    ∃ (G : SimpleGraph (Fin (N+2))) (u v : Fin (N+2)) (e : Fin N ≃ oldSet u v),
      u ≠ v ∧ Eligible G ∧ (∀ x, Universal G x ↔ x = u ∨ x = v) ∧
      (∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) ∧
      Nat.card (Shared G u v) = N ∧
      Nonempty (prescribed (blockBounds N hn) ≃g missingOld G e) ∧
      Forest.Good (missingOld G e) N q ∧ Certified (missingOld G e) q (ratio G) ∧
      0 < ratio G ∧ (2*(q : ℝ)-12)/N ≤ log (ratio G) + 2 ∧
      2/(b : ℝ) - 14/N ≤ (2*(q : ℝ)-12)/N ∧ 1/(b : ℝ) ≤ 2/(b : ℝ) - 14/N ∧
      1/(8*log N) ≤ 1/(b : ℝ) ∧ exp (-2)/(8*log N) ≤ ratio G - exp (-2) ∧
      ratio G - exp (-2) ≤ gap N := by
  let u : Fin (N+2) := ⟨0, by omega⟩
  let v : Fin (N+2) := ⟨1, by omega⟩
  have h : u ≠ v := by simp [u, v]
  have hb := blockBounds N hn
  obtain ⟨G, elig, _, _, univ, grp, hs, iso, good, cert⟩ := restore hn hb h (labels h)
  obtain ⟨μ, spec, est⟩ := cert
  obtain ⟨a, c, d, f, g⟩ := rounding (by exact_mod_cast (show 0 < N by omega))
    (by exact_mod_cast hb.hbPos) (by exact_mod_cast hb.hbN) hb.hbLog hb.hqReal est
  have hc : (count G : ℝ) ≤ M (N+2) := by exact_mod_cast count_le_M elig
  exact ⟨G, u, v, labels h, h, elig, univ, grp, hs, iso, good, ⟨μ, spec, est⟩, est.positive,
    a, c, d, f, g, sub_le_sub (div_le_div_of_nonneg_right hc (by positivity)) le_rfl⟩

end P30.G29
