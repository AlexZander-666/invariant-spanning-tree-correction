import Pair

/-! An invariant tree on at least three vertices has twin leaves at a swapped pair. -/
namespace P30
open SimpleGraph
variable {n : ℕ} {T G : SimpleGraph (Fin n)} {u v : Fin n}

theorem crossing {x y : Fin n} (p : T.Walk x y) (hx : x = u ∨ x = v)
    (hy : y ≠ u ∧ y ≠ v) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ (T.Adj u w ∨ T.Adj v w) := by
  induction p with
  | nil => exact False.elim ((not_or.mpr hy) hx)
  | @cons a b c hab p ih =>
    by_cases h : b = u ∨ b = v
    · exact ih h hy
    refine ⟨b, (not_or.mp h).1, (not_or.mp h).2, ?_⟩
    rcases hx with rfl | rfl
    · exact Or.inl hab
    · exact Or.inr hab

theorem swap_row (hp : Preserves T (Equiv.swap u v)) {x : Fin n} (hu : x ≠ u)
    (hv : x ≠ v) : T.Adj v x ↔ T.Adj u x := by
  simpa only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu hv] using hp u x

theorem common_unique (ht : T.IsTree) (hn : u ≠ v) {w z : Fin n}
    (hw : T.Adj u w) (hv : T.Adj v w) (hz : T.Adj u z) (hzv : T.Adj v z) : w = z := by
  let path (y : Fin n) (a : T.Adj u y) (b : T.Adj v y) : T.Path u v :=
    ⟨.cons a (.cons b.symm .nil), by simp [Walk.cons_isPath_iff, hn, a.ne, b.symm.ne]⟩
  have eq := (ht.isAcyclic.subsingleton_path u v).allEq (path w hw hv) (path z hz hzv)
  simpa [path] using congrArg (fun q : T.Path u v ↦ q.val.snd) eq

theorem twin_leaves (ht : T.IsTree) (hn : u ≠ v) (hp : Preserves T (Equiv.swap u v))
    (old : ∃ x, x ≠ u ∧ x ≠ v) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ (∀ x, T.Adj u x ↔ x = w) ∧ (∀ x, T.Adj v x ↔ x = w) := by
  obtain ⟨x, hx⟩ := old
  obtain ⟨p⟩ := ht.connected u x
  obtain ⟨w, a, b, hedge⟩ := crossing p (.inl rfl) hx
  have hu : T.Adj u w := hedge.elim id (swap_row hp a b).mp
  have hv := (swap_row hp a b).mpr hu
  have huv : ¬ T.Adj u v := by
    intro h
    have hd := ht.isAcyclic.dist_ne_of_adj h hu.symm.reachable
    exact hd ((dist_eq_one_iff_adj.mpr hu.symm).trans (dist_eq_one_iff_adj.mpr hv.symm).symm)
  have first (z : Fin n) : T.Adj u z ↔ z = w := by
    refine ⟨fun hz ↦ ?_, by rintro rfl; exact hu⟩
    have hnv : z ≠ v := fun eq ↦ huv (eq ▸ hz)
    exact common_unique ht hn hz ((swap_row hp hz.symm.ne hnv).mpr hz) hu hv
  refine ⟨w, a, b, first, fun z ↦ ?_⟩
  refine ⟨fun hz ↦ ?_, by rintro rfl; exact hv⟩
  have hnu : z ≠ u := fun eq ↦ huv (eq ▸ hz.symm)
  exact (first z).mp ((swap_row hp hnu hz.symm.ne).mp hz)

theorem fixedTree_iff_swap (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v) :
    FixedTree G T ↔ T ≤ G ∧ T.IsTree ∧ Preserves T (Equiv.swap u v) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2 _ ((hg _).mpr (.inr rfl))⟩, ?_⟩
  rintro ⟨hl, ht, hs⟩
  refine ⟨hl, ht, fun p hp ↦ ?_⟩
  rcases (hg p).mp hp with rfl | rfl
  · exact fun _ _ ↦ Iff.rfl
  · exact hs
end P30
