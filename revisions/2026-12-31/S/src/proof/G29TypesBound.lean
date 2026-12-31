import G29Types

namespace P30.G29Types
open SimpleGraph Coloured Real
open scoped Classical
noncomputable section
universe u

/-- A version in the reals, where division by seven is exact. -/
theorem geometric_real (t : ℕ) :
    (C t : ℝ) ≤ ∑ k : Fin t, (2 : ℝ) ^ (1 + 3 * k.val) ∧
    (∑ k : Fin t, (2 : ℝ) ^ (1 + 3 * k.val)) = 2 * (8 ^ t - 1) / 7 ∧
    2 * ((8 : ℝ) ^ t - 1) / 7 < 8 ^ t := by
  have h : (Fintype.card (ShortCode t) : ℝ) =
      ∑ k : Fin t, (2 : ℝ) ^ (1 + 3 * k.val) := by
    simp only [ShortCode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.add_comm 1, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  have h7 : 7 * (Fintype.card (ShortCode t) : ℝ) + 2 = 2 * 8 ^ t := by
    exact_mod_cast shortCode_card t
  have eq : (Fintype.card (ShortCode t) : ℝ) = 2 * (8 ^ t - 1) / 7 := by
    linarith only [h7]
  rw [← h, ← eq]
  exact ⟨by exact_mod_cast C_le t, rfl, by exact_mod_cast shortCode_card_lt t⟩

section
variable {V : Type u} {F : SimpleGraph V} {c : V → Bool} {t : ℕ}

abbrev Small (F : SimpleGraph V) (t : ℕ) :=
  {i : Trees F // Nat.card (i.val : Type u) ≤ t}

def actual [Finite V] (c : V → Bool) (i : Small F t) : Shape t :=
  shape (label i.val.val.toSimpleGraph (fun x ↦ c x.val) i.val.property i.property)

theorem actual_injective [Finite V] (hr : Rigid F c) (t : ℕ) :
    Function.Injective (actual (F := F) (t := t) c) := by
  intro i j he
  obtain ⟨e,h⟩ := (classify i.val.val.toSimpleGraph (fun x ↦ c x.val) i.val.property i.property
    j.val.val.toSimpleGraph (fun x ↦ c x.val) j.val.property j.property).mp he
  exact Subtype.ext (Subtype.ext (component_unique hr _ _ e h))

theorem small_le [Finite V] (hr : Rigid F c) (t : ℕ) : Nat.card (Small F t) ≤ C t :=
  Nat.card_le_card_of_injective _ (actual_injective hr t)

/-- Only the short part needs rigidity. The long part uses the total vertex cost. -/
theorem component_count [Fintype V] (hr : Rigid F c) (t : ℕ) :
    (Nat.card (Trees F) : ℝ) ≤ C t + (Fintype.card V : ℝ) / ((t : ℝ) + 1) := by
  let _ := Fintype.ofFinite F.ConnectedComponent
  let sz := fun i : Trees F ↦ Nat.card (i.val : Type u)
  have hs : Fintype.card {i // sz i ≤ t} ≤ C t := by
    rw [← Nat.card_eq_fintype_card]
    exact small_le hr t
  have split : Fintype.card {i // sz i ≤ t} + Fintype.card {i // ¬ sz i ≤ t} =
      Fintype.card (Trees F) := by
    simpa using Fintype.sum_subtype_add_sum_subtype (fun i ↦ sz i ≤ t) (fun _ ↦ (1 : ℕ))
  rw [Nat.card_eq_fintype_card, ← split, Nat.cast_add]
  refine add_le_add (by exact_mod_cast hs) ?_
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast large_card_le t sz (cost F).1

theorem coarse_count [Fintype V] (hr : Rigid F c) (ht : 0 < t) :
    (Nat.card (Trees F) : ℝ) ≤ C t + (Fintype.card V : ℝ) / (t : ℝ) := by
  apply (component_count hr t).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast ht) (by linarith))
end

theorem cutoff {N : ℕ} (hN : 512 ≤ N) :
    upperCut N = ⌊log (N : ℝ) / log 2 / 6⌋₊ ∧ 1 ≤ upperCut N ∧
    (8 : ℝ) ^ upperCut N ≤ √(N : ℝ) ∧
    log (N : ℝ) / (6 * log 2) < (upperCut N : ℝ) + 1 := by
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hu : log (N : ℝ) / (6 * log 2) < (upperCut N : ℝ) + 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact upperCut_log_lt hN
  refine ⟨?_, upperCut_pos hN, upperCut_pow_le_sqrt hN, hu⟩
  rw [show log (N : ℝ) / log 2 / 6 = log (N : ℝ) / (6 * log 2) by ring]
  symm
  have hlog := log_pos hn
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_,hu⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have hp : (64 : ℝ) ^ upperCut N ≤ (N : ℝ) := by
    rw [upperCut_eq_log]
    exact_mod_cast Nat.pow_log_le_self 64 (show N ≠ 0 by omega)
  have low := log_le_log (by positivity) hp
  have hb : log 64 = 6 * log 2 := by
    simpa only [show (2 : ℝ) ^ 6 = 64 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 6
  rw [Real.log_pow, hb] at low
  exact low

/-- Lines 344–347, with a tied to the missing graph of the given transposition. -/
theorem manuscript {N : ℕ} {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}
    (hn : 512 ≤ N) (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) :
    let t := upperCut N
    let a := Nat.card (Trees (missingOld G e))
    (a : ℝ) ≤ C t + (N : ℝ) / ((t : ℝ) + 1) ∧
    (C t : ℝ) + (N : ℝ) / ((t : ℝ) + 1) ≤ √(N : ℝ) + 6 * log 2 * N / log N := by
  intro t a
  have hr : Rigid (missingOld G e) (colour G e) := rigid_colour hg e
  constructor
  · simpa only [Fintype.card_fin] using component_count hr t
  · have hC : (C t : ℝ) ≤ (8 : ℝ) ^ t := by
      exact_mod_cast (C_le t).trans (shortCode_card_lt t).le
    refine (add_le_add hC le_rfl).trans (add_le_add (upperCut_pow_le_sqrt hn) ?_)
    have hl := log_pos (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega))
    apply (div_le_div_iff₀ (by positivity) hl).mpr
    calc
      _ ≤ (N : ℝ) * (6 * log 2 * ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (upperCut_log_lt hn).le (by positivity)
      _ = _ := by ring
end
end P30.G29Types
