import G29TypesBound
import G29Graph
import CostCheck
import G29Limits
import G29Trim
import G29Restriction
import G29Coefficient
import G29IncidenceBridge

/- Independent typed interface checks, separate from the submitted tree. -/
namespace Join
open P30 SimpleGraph Real
open scoped Classical
variable {N : ℕ}

theorem coefficient (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (hn : 2 ≤ N) :
    let μ := G29Restriction.values F (by omega)
    (G29Coefficient.plusPoly F).coeff 1 = ∑ r, lapMinor F r ∧
    (G29Coefficient.plusPoly F).coeff 1 = ∏ i, μ i ∧
    (N : ℝ) * (Nat.card (Spanning F) : ℝ) = ∏ i, μ i := by
  have h : G29Coefficient.Reduced F (G29Restriction.values F (by omega)) :=
    G29Restriction.product_test F (by omega)
  exact ⟨G29Coefficient.coeff_eq_sum F hn, G29Coefficient.coeff_eq_product h,
    G29Coefficient.order_mul_eq_product hn h⟩

variable {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}

theorem product (hn : 0 < N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) :
    let F := missingOld G e
    let s := Nat.card (Shared G u v)
    let μ := G29Restriction.values F hn
    count G = s * Nat.card (Spanning Fᶜ) ∧
    (∀ i, 0 ≤ μ i ∧ μ i ≤ N) ∧
    (∑ i, μ i = 2 * (F.edgeFinset.card : ℝ)) ∧
    ratio G = (s : ℝ) / N * ∏ i, (1 - μ i / N) := by
  intro F s μ
  have count_eq : count G = s * Nat.card (Spanning Fᶜ) := by
    simpa only [F, missingOld, compl_compl, s] using count_labelled hn h hg e
  have b := G29Restriction.bounds_trace F hn
  refine ⟨count_eq, b.1, b.2.2, ?_⟩
  let r : Fin N := ⟨0, hn⟩
  have det := lap_shift_normalized F hn
  rw [lap_shift_eq_compl_minor F r, G29Restriction.product_test F hn (fun x ↦ 1 - x / N),
      zero_div, sub_zero, one_mul] at det
  change (N : ℝ) ^ 2 * lapMinor Fᶜ r / (N : ℝ) ^ N = ∏ i, (1 - μ i / N) at det
  have nz : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (N : ℝ)^N = (N : ℝ)^(N-1) * N := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have ct : (Nat.card (Spanning Fᶜ) : ℝ) = lapMinor Fᶜ r :=
    matrixTree_proved N _ r
  rw [ratio, count_eq, Nat.cast_mul, ct, ← det, hp]
  field_simp

theorem upper (hn : 512 ≤ N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) : ratio G - exp (-2) ≤ 14 / log N := by
  have c := G29Types.manuscript hn hg e
  have l := G29Limits.substitution
    (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega)) (c.1.trans c.2)
  exact (G29Q.costCheck hn h hg e).1.trans (l.1.trans (l.2.1.trans l.2.2))

theorem from_count (hn : 512 ≤ N) (hc : count G ≤ (N+2)^(N+2-4)) :
    ratio G - exp (-2) ≤ 14 / log N := by
  rw [show N + 2 - 4 = N - 2 by omega] at hc
  have h : (count G : ℝ) ≤ ((N : ℝ) + 2) ^ (N-2) := by exact_mod_cast hc
  have low : ratio G < exp (-2) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right h (by positivity)) (other_action_lt hn)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  exact (sub_nonpos.mpr low.le).trans (by positivity)

open P30.Orbit MulAction
theorem trace_count {n : ℕ} (A : SimpleGraph (Fin n)) (hf : Nat.card (F A) = 0) :
    count A ≤ Nat.card (H A) * n ^ (Nat.card (H A) - 1) := by
  let I := {T // FixedTree A T}
  have none (x : Fin n) : x ∉ fixedPoints (aut A) (Fin n) := fun hx ↦
    (Nat.ne_of_gt (Finite.card_pos_iff.mpr (show Nonempty (F A) from ⟨⟨x,hx⟩⟩))) hf
  have inv (i : I) : Invariant (aut A) (Fin n) i.val :=
    fun g x y e ↦ (i.property.2.2 g.val g.property x y).mpr e
  have ht (i : I) := i.property.2.1
  choose k tr using fun i : I ↦ G29Trim.terminates (ht i) (inv i)
  choose q s data using fun i : I ↦ G29Trim.last_edge none (tr i)
  have central (i : I) : Central i.val (q i) := (data i).2.2.2.2
  let code (i : I) : EdgeCode (H A) (Fin n) :=
    ⟨q i, fun a ↦ parent (ht i) (q i).val.out a.val.val.out⟩
  have hc : Function.Injective code := by
    intro i j h
    have e : q i = q j := congrArg Sigma.fst h
    apply Subtype.ext
    apply tree_eq_of_parent_eq (ht i) (ht j) (r := (q i).val.out)
    apply central_parent_eq (ht i) (ht j) (inv i) (inv j) none (q i) (central i) (e.symm ▸ central j)
    intro a hne
    unfold code at h
    rw [← e] at h
    exact congrFun (eq_of_heq (Sigma.mk.inj h).2) ⟨a,hne⟩
  have h := Nat.card_le_card_of_injective code hc
  rw [edgeCode_card, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
  exact h

theorem integrated : Explicit := by
  intro N hn
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,low,le⟩ := G29.prescribed_lower N hn
    exact low.trans le
  · obtain ⟨G,he,hm⟩ := attained (n := N+2) (by omega)
    rw [gap, hm]
    change ratio G - exp (-2) ≤ _
    by_cases hf : Nat.card (Orbit.F G) = 0
    · obtain ⟨_,_,b,c⟩ := G29Trim.appendix G (by omega) hf
      exact from_count hn ((trace_count G hf).trans (b.trans c))
    rcases Orbit.split_of_matrixTree matrixTree_proved G he with ⟨f,k,hf',hk,hc⟩ | ⟨u,v,h,hg⟩
    · exact from_count hn (hc.trans (orbit_power_le (by omega) hf' hk))
    · exact upper hn h hg (labels h)

example : Question := answer_of_explicit integrated
#check coefficient
#print axioms coefficient
#check product
#print axioms product
#check upper
#print axioms upper
#check from_count
#print axioms from_count
#check trace_count
#print axioms trace_count
#check integrated
#print axioms integrated
end Join
