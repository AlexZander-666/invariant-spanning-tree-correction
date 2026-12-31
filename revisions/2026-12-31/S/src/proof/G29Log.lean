import Lower
/-! Sign and size of the logarithmic remainder, before dropping the q term. -/
namespace P30.G29
open Real

theorem factor {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1 / 2) :
    0 < 1 - x ∧ 0 ≤ -x - log (1-x) ∧ -x - log (1-x) ≤ x ^ 2 :=
  have hp : 0 < 1 - x := by linarith only [h']
  ⟨hp, by linarith only [log_le_sub_one_of_pos hp],
    by linarith only [lower_log_factor h h']⟩

variable {ι : Type*} [Fintype ι]

/-- The trace, squared trace bound, factor domain and exact additive error
all refer to one tuple. The ratio is an explicit argument. -/
structure Estimate (n q R : ℝ) (μ : ι → ℝ) : Prop where
  spectrum : ∀ i, 0 ≤ μ i ∧ μ i ≤ 6
  traceSum : ∑ i, μ i = 2 * (n - q)
  squareSum : ∑ i, μ i ^ 2 ≤ 12 * (n - q)
  domain : ∀ i, 0 ≤ μ i / n ∧ μ i / n ≤ 1 / 2 ∧ 0 < 1 - μ i / n
  product : R = ∏ i, (1 - μ i / n)
  positive : 0 < R
  exactError : -2 + 2*q/n - log R = ∑ i, (-(μ i/n) - log (1 - μ i/n))
  sign : 0 ≤ -2 + 2*q/n - log R
  quadratic : -2 + 2*q/n - log R ≤ (∑ i, μ i ^ 2) / n ^ 2
  sharp : -2 + 2*q/n - log R ≤ 12*(n-q) / n ^ 2
  coarse : -2 + 2*q/n - log R ≤ 12/n

variable {n q R : ℝ} {μ : ι → ℝ}

theorem error_sum (hn : 0 < n) (hs : ∑ i, μ i = 2*(n-q))
    (hp : ∀ i, 0 < 1 - μ i / n) (he : R = ∏ i, (1 - μ i/n)) :
    -2 + 2*q/n - log R = ∑ i, (-(μ i/n) - log (1 - μ i/n)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, he,
    Real.log_prod (fun i _ ↦ (hp i).ne'), sub_left_inj]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hs]
  field_simp
  ring

theorem estimate (hn : 12 ≤ n) (hq : 0 ≤ q)
    (lo : ∀ i, 0 ≤ μ i) (hi : ∀ i, μ i ≤ 6)
    (hs : ∑ i, μ i = 2*(n-q)) (he : R = ∏ i, (1 - μ i/n)) : Estimate n q R μ :=
  have pos : 0 < n := by linarith only [hn]
  have l (i) := div_nonneg (lo i) pos.le
  have u (i) : μ i / n ≤ 1 / 2 :=
    (div_le_iff₀ pos).mpr (by linarith only [hn, hi i])
  have p (i) := factor (l i) (u i)
  have hp (i) := (p i).1
  have hr : 0 < R := he.symm ▸ Finset.prod_pos (fun i _ ↦ hp i)
  have e := error_sum pos hs hp he
  have sqs : ∑ i, μ i ^ 2 ≤ 12*(n-q) :=
    calc
      _ ≤ ∑ i, 6 * μ i := Finset.sum_le_sum fun i _ ↦
        (sq (μ i)).trans_le (mul_le_mul_of_nonneg_right (hi i) (lo i))
      _ = _ := by rw [← Finset.mul_sum, hs]; ring
  have quad : -2 + 2*q/n - log R ≤ (∑ i, μ i ^ 2) / n ^ 2 :=
    calc
      _ = _ := e
      _ ≤ ∑ i, (μ i / n)^2 := Finset.sum_le_sum fun i _ ↦ (p i).2.2
      _ = _ := by simp only [mul_pow, inv_pow, div_eq_mul_inv, Finset.sum_mul]
  have sharp := quad.trans (div_le_div_of_nonneg_right sqs (sq_nonneg n))
  ⟨fun i ↦ ⟨lo i, hi i⟩, hs, sqs, fun i ↦ ⟨l i, u i, hp i⟩, he, hr, e,
    (Finset.sum_nonneg fun i _ ↦ (p i).2.1).trans_eq e.symm, quad, sharp,
    sharp.trans <| calc
      _ ≤ 12*n / n^2 := div_le_div_of_nonneg_right (by linarith only [hq]) (sq_nonneg n)
      _ = 12/n := by field_simp⟩

/-- Keep the two losses separate, then pass to the exponential only at a
positive argument of the logarithm. -/
theorem rounding {b : ℝ} (hn : 0 < n) (hb : 0 < b)
    (h14 : 14*b ≤ n) (hl : b ≤ 8*log n) (hq : n/b - 1 ≤ q)
    (h : Estimate n q R μ) :
    (2*q-12)/n ≤ log R + 2 ∧ 2/b - 14/n ≤ (2*q-12)/n ∧
    1/b ≤ 2/b - 14/n ∧ 1/(8*log n) ≤ 1/b ∧
    exp (-2)/(8*log n) ≤ R - exp (-2) :=
  have a : (2*q-12)/n ≤ log R + 2 := by
    rw [sub_div]
    linarith only [h.coarse]
  have c : 2/b - 14/n ≤ (2*q-12)/n :=
    calc
      _ = (2*(n/b-1)-12)/n := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hq]) hn.le
  have d : 1/b ≤ 2/b - 14/n := by
    have ha : 14/n ≤ 1/b := (div_le_div_iff₀ hn hb).mpr (by simpa using h14)
    linarith only [ha, show 2/b = 1/b + 1/b by ring]
  have e := one_div_le_one_div_of_le hb hl
  have he : 1/(8*log n) ≤ log R + 2 := e.trans (d.trans (c.trans a))
  ⟨a,c,d,e,le_sub_iff_add_le.mpr <| calc
    _ = exp (-2) * (1/(8*log n) + 1) := by ring
    _ ≤ exp (-2) * exp (log R + 2) :=
      mul_le_mul_of_nonneg_left ((add_le_add_left he 1).trans (add_one_le_exp _)) (exp_pos _).le
    _ = R := by rw [← exp_add, show -2 + (log R + 2) = log R by ring, exp_log h.positive]⟩

end P30.G29
