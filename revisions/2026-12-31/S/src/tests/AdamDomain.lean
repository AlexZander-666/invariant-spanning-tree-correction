import G29Graph
import G29Limits

namespace AdamDomain
open P30 Real
open scoped Classical

theorem main (N : ℕ) (hn : 512 ≤ N) :
    0 < log (N : ℝ) ∧ 0 < gap N ∧
    exp (-2) / (8 * log N) ≤ (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - exp (-2) ∧
    (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - exp (-2) ≤ 14 / log N :=
  ⟨log_pos (by exact_mod_cast (show 1 < N by omega)), G29Limits.gap_pos N hn,
   explicit_bound N hn⟩

theorem log_domain {N : ℕ} {G : SimpleGraph (Fin (N+2))} {u v : Fin (N+2)}
    (hn : 512 ≤ N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) (hs : Nat.card (Shared G u v) = N)
    (ht : (missingOld G e).IsAcyclic) (hd : (missingOld G e).maxDegree ≤ 3) :
    let q : ℝ := Nat.card (missingOld G e).ConnectedComponent
    0 < ratio G ∧ exp (log (ratio G)) = ratio G ∧
    0 ≤ -2 + 2*q/N - log (ratio G) ∧ -2 + 2*q/N - log (ratio G) ≤ 12/N := by
  obtain ⟨p, a, _, b⟩ := G29.gain hn h hg e hs ht hd
  exact ⟨p, exp_log p, a, b⟩

theorem zero_control : exp (log 0) ≠ 0 := (exp_pos _).ne'
#check main
#check log_domain
#print axioms main
#print axioms log_domain
#print axioms zero_control
end AdamDomain
