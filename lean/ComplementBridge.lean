import Bridge
import Complement

/-! Cofactor versions of the two remaining graph inputs in Bridge. -/

namespace P30

variable {N : ℕ} (G : SimpleGraph (Fin (N + 2))) (F : SimpleGraph (Fin N))
  [DecidableRel F.Adj]

/-- The component estimate and the cofactor count give the spectral upper input. -/
theorem pairData_of_minor {a s : ℕ} (r : Fin N)
    (ha : a ≤ N)
    (hc : (a : ℝ) ≤ (8 : ℝ) ^ upperCut N + N / ((upperCut N : ℝ) + 1))
    (hm : N - a ≤ F.edgeFinset.card) (hs : s ≤ N)
    (he : (count G : ℝ) = s * lapMinor Fᶜ r) :
    PairData G := by
  obtain ⟨μ, hμ, hN, _, hsum, hp⟩ := exists_lap_minor_formula F (Nat.zero_le r.val |>.trans_lt r.isLt)
  refine ⟨a, F.edgeFinset.card, s, μ, ha, hc, hm, hμ, hN, hsum, hs, ?_⟩
  rw [ratio, he, hp]

/-- The component estimate and the cofactor count imply the requested upper bound. -/
theorem upper_of_minor {a s : ℕ} (hN : 512 ≤ N) (r : Fin N)
    (ha : a ≤ N)
    (hc : (a : ℝ) ≤ (8 : ℝ) ^ upperCut N + N / ((upperCut N : ℝ) + 1))
    (hm : N - a ≤ F.edgeFinset.card) (hs : s ≤ N)
    (he : (count G : ℝ) = s * lapMinor Fᶜ r) :
    ratio G ≤ Real.exp (-2) + 14 / Real.log N :=
  reduce_upper hN G (.inr (pairData_of_minor G F r ha hc hm hs he))

/-- For the lower construction, the same cofactor formula supplies the spectrum
and its normalization. The graph assumptions remain explicit. -/
theorem construction_of_minor {u v : Fin (N + 2)} (r : Fin N)
    (huv : u ≠ v) (hu : Universal G u) (hv : Universal G v)
    (hmiss : ∀ x, x ≠ u → x ≠ v → ∃ y, Gᶜ.Adj x y)
    (hrig : RigidOld G u v) (hd : F.maxDegree ≤ 3)
    (hm : F.edgeFinset.card + N / (3 * Nat.log 2 N + 7) = N)
    (he : (∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) →
      (count G : ℝ) = N * lapMinor Fᶜ r) :
    Construction N := by
  have hN : 0 < N := (Nat.zero_le r.val).trans_lt r.isLt
  obtain ⟨μ, hμ, _, h6, hsum, hp⟩ := exists_lap_minor_formula F hN
  refine ⟨G, u, v, μ, huv, hu, hv, hmiss, hrig, hμ, h6 hd, ?_, fun hgroup ↦ ?_⟩
  · have hm' : (F.edgeFinset.card : ℝ) = (N : ℝ) - ↑(N / (3 * Nat.log 2 N + 7)) := by
      apply eq_sub_of_add_eq
      exact_mod_cast hm
    rw [hsum, hm']
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [ratio, he hgroup, hp, div_self hn, one_mul]

end P30
