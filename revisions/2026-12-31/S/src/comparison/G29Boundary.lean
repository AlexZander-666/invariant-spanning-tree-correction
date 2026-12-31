import G29Graph
/-! Boundary checks in the comparison at the beginning of §4. -/
namespace P30.G29
open SimpleGraph Real
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}

theorem isolate_obstruction (F : SimpleGraph (Fin N)) (e : Fin N ≃ oldSet u v)
    (i : Fin N) (isolated : ∀ j, ¬ F.Adj i j) :
    let H := (missingGraph F e)ᶜ
    Universal H (e i).val ∧ Preserves H (Equiv.swap u (e i).val) ∧
    ¬ (∀ p, Preserves H p ↔ p = 1 ∨ p = Equiv.swap u v) := by
  have hu := (universal_pair F e).1
  have hi : Universal (missingGraph F e)ᶜ (e i).val := by
    intro y hy
    refine (compl_adj _ _ _).mpr ⟨hy, ?_⟩
    rintro ⟨j,l,h,_,a⟩
    exact isolated l (e.injective (Subtype.ext h) ▸ a)
  have hs := swap_universal hu hi
  refine ⟨hi,hs,fun h ↦ ?_⟩
  rcases (h _).mp hs with he | he
  · exact (e i).property.1 (by simpa using DFunLike.congr_fun he u)
  · exact (e i).property.2 (by simpa using DFunLike.congr_fun he u)

/-- In the comparison with two tree components and one missing mark, the
extra logarithm cannot be omitted. No assertion about the sign of the
total excess is made here. -/
theorem one_missing_mark (hn : 512 ≤ N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) (hs : Nat.card (Shared G u v) = N - 1)
    (ht : (missingOld G e).IsAcyclic) (hd : (missingOld G e).maxDegree ≤ 3)
    (hq : Nat.card (missingOld G e).ConnectedComponent = 2) :
    0 < 1 - 1/(N : ℝ) ∧ 0 < ratio G ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 12 / N ∧
      log (ratio G) + 2 = 4/N + log (1 - 1/(N : ℝ)) - δ := by
  let F := missingOld G e
  have hp : 0 < N := by omega
  have pos : (0 : ℝ) < N := by exact_mod_cast hp
  have one : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have ha : 0 < 1 - 1/(N : ℝ) := sub_pos.mpr ((div_lt_one pos).mpr one)
  have hc : (F.edgeFinset.card : ℝ) = N - 2 := by
    have hsum := forest_sum F ht
    rw [hq] at hsum
    exact eq_sub_of_add_eq (by exact_mod_cast hsum)
  obtain ⟨μ,lo,_,hi,tr,prod⟩ := exists_lap_minor_formula F hp
  let A := ∏ i, (1 - μ i / N)
  have ha' : Estimate N 2 A μ := estimate (by exact_mod_cast (show 12 ≤ N by omega))
    (by norm_num) lo (hi hd) (tr.trans (congrArg (2 * ·) hc)) rfl
  let t : Fin N := ⟨0,hp⟩
  have hr : ratio G = (1 - 1/(N : ℝ)) * A := by
    rw [ratio, count_labelled hp h hg e, hs, Nat.cast_mul, matrixTree_proved N _ t]
    have eq := prod t (N-1)
    rw [Nat.cast_sub hp, Nat.cast_one, sub_div, div_self pos.ne'] at eq
    simpa only [F, missingOld, compl_compl, Nat.cast_sub hp, Nat.cast_one] using eq
  refine ⟨ha, hr.symm ▸ mul_pos ha ha'.positive, _, ha'.sign, ha'.coarse, ?_⟩
  rw [hr, log_mul ha.ne' ha'.positive.ne']
  ring

end P30.G29

namespace P30.G29
open Real

/-- Dropping the bit bound loses the entire leading digit. -/
theorem truncation_control :
    readWord (fun i : Fin 1 ↦ (2 : ℕ).testBit i.val) =
      readWord (fun i : Fin 1 ↦ (0 : ℕ).testBit i.val) := rfl

/-- Mere positivity of a factor does not ensure the quadratic estimate. -/
theorem remainder_control :
    let x := (15 : ℝ)/16
    0 < 1-x ∧ x^2 < -x - log (1-x) := by
  have ht : 1/(2 : ℝ) ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  dsimp only
  rw [show 1 - (15:ℝ)/16 = ((2:ℝ)^4)⁻¹ by norm_num, log_inv, log_pow]
  norm_num
  linarith only [ht]

end P30.G29
