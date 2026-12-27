import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lower estimate of §3 for a spectrum with entries in [0, 6]. -/

namespace P30

open Real

/-- A quadratic lower bound for the logarithm of a single factor. -/
theorem lower_log_factor {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ log (1 - x) := by
  let f : ℝ → ℝ := fun t ↦ log (1 - t) + t + t ^ 2
  let g : ℝ → ℝ := fun t ↦ t * (1 - 2 * t) / (1 - t)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (g t) t := by
    intro t ht
    have hp : 0 < 1 - t := by linarith [ht.2]
    have h : HasDerivAt f (-1 / (1 - t) + 1 + ↑(2 : ℕ) * t ^ (2 - 1)) t :=
      ((((hasDerivAt_id t).const_sub 1).log hp.ne').add (hasDerivAt_id t)).add
        (hasDerivAt_pow 2 t)
    convert! h using 1
    dsimp [g]
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Set.mem_Icc.mp (interior_subset ht)
    exact div_nonneg (mul_nonneg ht₁ (by linarith)) (by linarith)
  have h := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx, hx'⟩ hx
  simp [f] at h
  linarith

/-- The sum of squared eigenvalues costs at most 12/N in the logarithm. -/
theorem lower_log_spectrum {ι : Type*} [Fintype ι] {n q : ℝ}
    (hn : 12 ≤ n) (hq : 0 ≤ q) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h6 : ∀ i, μ i ≤ 6) (hs : ∑ i, μ i = 2 * (n - q)) :
    -2 + 2 * q / n - 12 / n ≤ log (∏ i, (1 - μ i / n)) := by
  have hn' : 0 < n := by linarith
  have hhalf (i : ι) : μ i / n ≤ 1 / 2 :=
    (div_le_iff₀ hn').mpr (by linarith [h6 i])
  have hsquare : ∑ i, (μ i) ^ 2 ≤ 12 * n := by
    calc
      _ ≤ ∑ i, 6 * μ i := Finset.sum_le_sum fun i _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h6 i) (hμ i)
      _ ≤ _ := by rw [← Finset.mul_sum, hs]; linarith
  rw [Real.log_prod (fun i _ ↦ ne_of_gt (show 0 < 1 - μ i / n by linarith [hhalf i]))]
  calc
    _ = -(2 * (n - q) / n) - 12 * n / n ^ 2 := by field_simp; ring
    _ ≤ -(2 * (n - q) / n) - (∑ i, μ i ^ 2) / n ^ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hsquare (sq_nonneg n)) _
    _ = ∑ i, (-(μ i / n) - (μ i / n) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      simp only [div_pow]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hs]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      lower_log_factor (div_nonneg (hμ i) hn'.le) (hhalf i)

/-- The floor loss and the quadratic error together cost at most one reciprocal block. -/
theorem lower_log_margin {n b q : ℝ} (hn : 0 < n) (hb : 0 < b) (h14 : 14 * b ≤ n)
    (hlog : b ≤ 8 * log n) (hq : n / b - 1 ≤ q) :
    -2 + 1 / (8 * log n) ≤ -2 + 2 * q / n - 12 / n := by
  have h' : 14 / n ≤ 1 / b := by
    rw [div_le_div_iff₀ hn hb]
    simpa using h14
  calc
    _ ≤ -2 + 1 / b := add_le_add_right (one_div_le_one_div_of_le hb hlog) _
    _ ≤ -2 + 2 / b - 14 / n := by
      rw [show (2 : ℝ) / b = 1 / b + 1 / b by ring]
      linarith
    _ = -2 + 2 * (n / b - 1) / n - 12 / n := by field_simp; ring
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq
        (show (0 : ℝ) ≤ 2 by norm_num)) hn.le
      linarith

/-- Lower estimate for the normalized spanning-tree product in §3. -/
theorem lower_product {N b q : ℕ} (hN : 512 ≤ N) (hb : 1 ≤ b) (h14 : 14 * b ≤ N)
    (hlog : (b : ℝ) ≤ 8 * log N) (hq : (N : ℝ) / b - 1 ≤ q)
    (μ : Fin (N - 1) → ℝ) (hμ : ∀ i, 0 ≤ μ i) (h6 : ∀ i, μ i ≤ 6)
    (hs : ∑ i, μ i = 2 * ((N : ℝ) - q)) :
    exp (-2) + exp (-2) / (8 * log N) ≤ ∏ i, (1 - μ i / N) := by
  have hn : (512 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_succ_le hb
  have h14' : 14 * (b : ℝ) ≤ N := by exact_mod_cast h14
  have hpos : 0 < ∏ i, (1 - μ i / N) := by
    refine Finset.prod_pos fun i _ ↦ sub_pos.mpr ((div_lt_iff₀ hn').mpr ?_)
    linarith [h6 i]
  have h := (lower_log_margin hn' hb' h14' hlog hq).trans
    (lower_log_spectrum (by linarith) (Nat.cast_nonneg q) μ hμ h6 hs)
  calc
    _ = exp (-2) * (1 / (8 * log N) + 1) := by ring
    _ ≤ exp (-2) * exp (1 / (8 * log N)) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = exp (-2 + 1 / (8 * log N)) := (exp_add _ _).symm
    _ ≤ _ := (exp_le_exp.mpr h).trans_eq (exp_log hpos)

end P30
