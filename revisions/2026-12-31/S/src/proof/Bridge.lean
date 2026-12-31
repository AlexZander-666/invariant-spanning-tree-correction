import Pair
import Blocks
import Upper
import Lower
import Compare
import Cut

/-! Conditional reduction. The inputs are discharged in Build, Assembly and InvariantTrees. -/
noncomputable section
namespace P30
open Real

def ratio {N : ℕ} (G : SimpleGraph (Fin (N + 2))) :=
  (count G : ℝ) / (N : ℝ) ^ (N - 1)

def SmallAction {N : ℕ} (G : SimpleGraph (Fin (N + 2))) : Prop :=
  ∃ f h : ℕ, f ≤ N + 2 - 3 ∧ 2*h ≤ N + 2 - f ∧
    count G ≤ f ^ (f-2) * (N+2) ^ h

def PairData {N : ℕ} (G : SimpleGraph (Fin (N + 2))) : Prop :=
  ∃ (a m s : ℕ) (l : Fin (N-1) → ℝ),
    a ≤ N ∧ (a : ℝ) ≤ (8 : ℝ) ^ upperCut N + N / ((upperCut N : ℝ) + 1) ∧
    N - a ≤ m ∧ (∀ i, 0 ≤ l i) ∧ (∀ i, l i ≤ N) ∧
    ∑ i, l i = 2 * (m : ℝ) ∧ s ≤ N ∧
    ratio G = (s : ℝ) / N * ∏ i, (1 - l i / N)

def Construction (N : ℕ) : Prop :=
  let b := 3 * Nat.log 2 N + 7
  ∃ (G : SimpleGraph (Fin (N+2))) (u v : Fin (N+2)) (l : Fin (N-1) → ℝ),
    u ≠ v ∧ Universal G u ∧ Universal G v ∧
    (∀ x, x ≠ u → x ≠ v → ∃ y, Gᶜ.Adj x y) ∧ RigidOld G u v ∧
    (∀ i, 0 ≤ l i) ∧ (∀ i, l i ≤ 6) ∧
    ∑ i, l i = 2 * ((N : ℝ) - ↑(N / b)) ∧
    ((∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) →
      ratio G = ∏ i, (1 - l i / N))

theorem reduce_upper {N : ℕ} (hn : 512 ≤ N) (G : SimpleGraph (Fin (N+2)))
    (h : SmallAction G ∨ PairData G) : ratio G ≤ exp (-2) + 14 / log N := by
  rcases h with ⟨f, k, hf, hk, hu⟩ | ⟨a, m, s, l, ha, hc, hm, hl, hhi, hs, hsn, he⟩
  · have hcount := hu.trans (orbit_power_le (by omega) hf hk)
    have heq : N + 2 - 4 = N - 2 := by omega
    rw [heq] at hcount
    have hcast : (count G : ℝ) ≤ ((N : ℝ) + 2) ^ (N-2) := by exact_mod_cast hcount
    have hlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
    exact (div_le_div_of_nonneg_right hcast (by positivity : 0 ≤ (N : ℝ) ^ (N-1))).trans
      ((other_action_lt hn).le.trans (le_add_of_nonneg_right (by positivity)))
  · rw [he]
    exact upperProduct l hn ha (upperCut_count hn hc) hm hl hhi hs hsn

theorem reduce_explicit
    (build : ∀ N, 512 ≤ N → Construction N)
    (split : ∀ N, 512 ≤ N → ∀ G : SimpleGraph (Fin (N+2)), Eligible G →
      SmallAction G ∨ PairData G) : Explicit := by
  intro N hN
  constructor
  · obtain ⟨G, u, v, l, hn, hu, hv, hm, hr, hl, hh, hs, he⟩ := build N hN
    have bounds := blockBounds N hN
    have low := lower_product hN bounds.hbPos bounds.hbN bounds.hbLog bounds.hqReal l hl hh hs
    rw [← he (full_group hn hu hv hm hr)] at low
    have hc : (count G : ℝ) ≤ M (N+2) := by exact_mod_cast count_le_M (eligible_of_pair hn hu hv)
    rw [gap, le_sub_iff_add_le, add_comm]
    exact low.trans (div_le_div_of_nonneg_right hc (by positivity))
  · obtain ⟨G, hg, hm⟩ := attained (n := N+2) (by omega)
    rw [gap, hm, sub_le_iff_le_add, add_comm (14 / log (N : ℝ))]
    exact reduce_upper hN G (split N hN G hg)
end P30
