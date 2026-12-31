import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Arithmetic and disjoint block sizes for the construction of §3. -/

namespace P30

/-- Arithmetic facts for the one choice of parameters used throughout the lower bound. -/
structure BlockBounds (N k b q r : ℕ) : Prop where
  hk : 9 ≤ k
  hkN : 2 ^ k ≤ N
  hNk : N < 2 ^ (k + 1)
  hb : b = 3 * k + 7
  hqDef : q = N / b
  hrDef : r = N % b
  hbPos : 0 < b
  hr : r < b
  hkPow : 56 * k ≤ 2 ^ k
  hbk : b ≤ 4 * k
  hbPow : 14 * b ≤ 2 ^ k
  hbN : 14 * b ≤ N
  hq : 14 ≤ q
  hqN : q ≤ N / 2
  hhalf : N / 2 < 2 ^ k
  hqPow : q < 2 ^ k
  hbLog : (b : ℝ) ≤ 8 * Real.log N
  hqReal : (N : ℝ) / b - 1 ≤ q
  decomp : q * b + r = N
  total : (q - 1) * b + (b + r) = N

/-- The dyadic estimate starts at the first permitted exponent. -/
theorem block_pow (k : ℕ) (hk : 9 ≤ k) : 56 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Transfer the integer lower dyadic bound to a natural logarithm. -/
theorem block_log {N k b : ℕ} (hkN : 2 ^ k ≤ N) (hbk : b ≤ 4 * k) :
    (b : ℝ) ≤ 8 * Real.log N := by
  have hp : (2 : ℝ) ^ k ≤ N := by exact_mod_cast hkN
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have hb : (b : ℝ) ≤ 4 * k := by exact_mod_cast hbk
  linarith only [hb, hlog, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) k)]

/-- A lower bound for the real value of a natural quotient. -/
theorem block_quotient (N b : ℕ) (hb : 0 < b) : (N : ℝ) / b - 1 ≤ ↑(N / b) := by
  have h : (N : ℝ) < ↑(N / b) * (b : ℝ) + b := by
    exact_mod_cast Nat.lt_div_mul_add (a := N) hb
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).mpr
  rw [add_mul, one_mul]
  exact h.le

/-- Equation (5) and the exact vertex count, for every integer in the claimed range. -/
theorem blockBounds (N : ℕ) (hN : 512 ≤ N) :
    let k := Nat.log 2 N
    let b := 3 * k + 7
    BlockBounds N k b (N / b) (N % b) := by
  let k := Nat.log 2 N
  let b := 3 * k + 7
  let q := N / b
  let r := N % b
  have hk : 9 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
  have hkN : 2 ^ k ≤ N := Nat.pow_log_le_self _ (by omega)
  have hNk : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hbp : 0 < b := by omega
  have hkPow := block_pow k hk
  have hbk : b ≤ 4 * k := by omega
  have hbPow : 14 * b ≤ 2 ^ k := by omega
  have hbN := hbPow.trans hkN
  have hq : 14 ≤ q := (Nat.le_div_iff_mul_le hbp).mpr hbN
  have hqN : q ≤ N / 2 := Nat.div_le_div_left (by omega) (by decide)
  have hhalf : N / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
    rwa [pow_succ] at hNk)
  have hd : q * b + r = N := by rw [mul_comm]; exact Nat.div_add_mod N b
  refine ⟨hk, hkN, hNk, rfl, rfl, rfl, hbp, Nat.mod_lt N hbp, hkPow, hbk, hbPow, hbN, hq, hqN,
    hhalf, hqN.trans_lt hhalf, block_log hkN hbk, block_quotient N b hbp, hd, ?_⟩
  change (q - 1) * b + (b + r) = N
  rw [← add_assoc, ← Nat.succ_mul, show (q - 1).succ = q by omega]
  exact hd

namespace BlockBounds

variable {N k b q r : ℕ} (h : BlockBounds N k b q r)
include h

/-- Distinct binary words can be assigned to all the blocks at once. -/
theorem codes : Nonempty (Fin q ↪ (Fin k → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_fun] using h.hqPow.le

/-- The order of the distinguished final block in all three residue cases. -/
theorem last_cases :
    (r = 0 ∧ b + r = b) ∨ (r = 1 ∧ b + r = b + 1) ∨
      (2 ≤ r ∧ r < b ∧ b < b + r) := by
  have := h.hr
  omega

/-- The blocks are indexed by Fin q, with all excess vertices placed at one distinguished index. -/
theorem sum_sizes (last : Fin q) : (∑ i : Fin q, (b + if i = last then r else 0)) = N := by
  simpa [Finset.sum_add_distrib] using h.decomp

/-- Summing one fewer edge than vertices per component gives the trace input. -/
theorem sum_edges (last : Fin q) : (∑ i : Fin q, (b + (if i = last then r else 0) - 1)) =
    N - q := by
  have hs : (∑ i : Fin q, (b + (if i = last then r else 0) - 1)) + q = N := by
    calc
      _ = ∑ i : Fin q, (b + (if i = last then r else 0) - 1 + 1) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ i : Fin q, (b + if i = last then r else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have := h.hbPos
        omega
      _ = N := h.sum_sizes last
  omega

/-- Any disjoint union with these component orders has exactly N vertices. -/
theorem card_blocks (last : Fin q) (V : Fin q → Type*) [∀ i, Fintype (V i)]
    (hc : ∀ i, Fintype.card (V i) = b + if i = last then r else 0) :
    Fintype.card (Σ i, V i) = N := by
  rw [Fintype.card_sigma]
  simp_rw [hc]
  exact h.sum_sizes last

end BlockBounds
end P30
