import G29Incidence

namespace G29Incidence
open SimpleGraph P30 Matrix Finset
noncomputable section

variable {N k : ℕ} {V : Type} {G : SimpleGraph V} {r : V} {f : V → Fin N}

/-- The original labels and edge orders survive recursive restrictions.
The row and column lists are injective and have exactly the indicated ranges. -/
structure Layout (G : SimpleGraph V) (r : V) (f : V → Fin N)
    (u : Fin k → Fin N) (e : Fin k → Sym2 (Fin N)) : Prop where
  lab : Function.Injective f
  row : Function.Injective u
  col : Function.Injective e
  vertices : ∀ i, ∃ x, x ≠ r ∧ u i = f x
  rows : ∀ x, x ≠ r → ∃ i, u i = f x
  edges : ∀ j, ∃ a b, G.Adj a b ∧ e j = s(f a, f b)
  cols : ∀ a b, G.Adj a b → ∃ j, e j = s(f a, f b)

def minor (σ : Flip N) (u : Fin k → Fin N) (e : Fin k → Sym2 (Fin N)) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => entry σ (u i) (e j)

/-- Laplace expansion at the requested row, with the surviving orders unchanged. -/
theorem expand_leaf (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (i j : Fin (k+1)) (hp : |A i j| = 1) (hz : ∀ t, t ≠ j → A i t = 0) :
    |A.det| = |(A.submatrix i.succAbove j.succAbove).det| := by
  rw [det_succ_row A i, sum_eq_single j]
  · simp [abs_mul, abs_pow, hp]
  · intro t _ ht
    rw [hz _ ht, mul_zero, zero_mul]
  · simp

variable {u : Fin (k+1) → Fin N} {e : Fin (k+1) → Sym2 (Fin N)}
  {l b : V} {i j : Fin (k+1)}

/-- No other edge touches the specified leaf. -/
theorem avoids (L : Layout G r f u e) (uniq : ∀ x, G.Adj l x → x = b)
    (hj : e j = s(f l, f b)) {t} (ht : t ≠ j) {x y} (h : G.Adj x y)
    (he : e t = s(f x, f y)) : x ≠ l ∧ y ≠ l := by
  constructor
  · rintro rfl
    exact ht (L.col (by rw [he, hj, uniq _ h]))
  · rintro rfl
    exact ht (L.col (by rw [he, hj, uniq _ h.symm, Sym2.eq_swap]))

/-- The deleted minor lists every remaining nonroot vertex and every
edge of the induced tree, with no repetitions. -/
theorem reduced_layout (L : Layout G r f u e) (hl : l ≠ r)
    (uniq : ∀ x, G.Adj l x → x = b)
    (hi : u i = f l) (hj : e j = s(f l, f b)) :
    Layout (G.induce {l}ᶜ) ⟨r, hl.symm⟩ (fun x => f x.val)
      (u ∘ i.succAbove) (e ∘ j.succAbove) := by
  refine ⟨L.lab.comp Subtype.val_injective, L.row.comp Fin.succAbove_right_injective,
    L.col.comp Fin.succAbove_right_injective, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨x, hx, hu⟩ := L.vertices (i.succAbove t)
    have hn : x ≠ l := fun eq => i.succAbove_ne t (L.row (by rw [hu, hi, eq]))
    exact ⟨⟨x, hn⟩, fun eq => hx (congrArg Subtype.val eq), hu⟩
  · intro x hx
    obtain ⟨t, ht⟩ := L.rows x.val (fun eq => hx (Subtype.ext eq))
    have hn : t ≠ i := by
      rintro rfl
      exact x.property (L.lab (ht.symm.trans hi))
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hn
    exact ⟨q, by simp only [Function.comp_apply, hq, ht]⟩
  · intro q
    obtain ⟨x,y,h,he⟩ := L.edges (j.succAbove q)
    obtain ⟨hx,hy⟩ := avoids L uniq hj (j.succAbove_ne q) h he
    exact ⟨⟨x,hx⟩, ⟨y,hy⟩, h, he⟩
  · intro x y h
    obtain ⟨t, ht⟩ := L.cols x.val y.val h
    have hn : t ≠ j := by
      rintro rfl
      rcases Sym2.eq_iff.mp (ht.symm.trans hj) with a | a
      · exact x.property (L.lab a.1)
      · exact y.property (L.lab a.2)
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hn
    exact ⟨q, by simp only [Function.comp_apply, hq, ht]⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Every nonroot leaf is admissible. This simultaneously identifies the
smaller tree, its root, the original labels and the exact determinant step. -/
theorem leaf_step (σ : Flip N) (L : Layout G r f u e) (T : G.IsTree)
    (l : V) (hl : l ≠ r) (hd : G.degree l = 1) :
    (G.induce {l}ᶜ).IsTree ∧
    ∃ i j b, u i = f l ∧ G.Adj l b ∧ e j = s(f l, f b) ∧
      |minor σ u e i j| = 1 ∧ (∀ t, t ≠ j → minor σ u e i t = 0) ∧
      Layout (G.induce {l}ᶜ) ⟨r, hl.symm⟩ (fun x => f x.val)
        (u ∘ i.succAbove) (e ∘ j.succAbove) ∧
      |(minor σ u e).det| =
        |(minor σ (u ∘ i.succAbove) (e ∘ j.succAbove)).det| := by
  obtain ⟨b, hb, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  obtain ⟨i, hi⟩ := L.rows l hl
  obtain ⟨j, hj⟩ := L.cols l b hb
  have hp : |minor σ u e i j| = 1 := by
    change |entry σ (u i) (e j)| = 1
    rw [hi, hj]
    obtain ⟨t, ht, he⟩ := stepSign σ (f l) (f b)
    have h := congrArg abs (he (f l))
    simpa [abs_mul, ht, L.lab.ne hb.ne] using h
  have hz (t) (ht : t ≠ j) : minor σ u e i t = 0 := by
    obtain ⟨x,y,h,he⟩ := L.edges t
    obtain ⟨hx,hy⟩ := avoids L uniq hj ht h he
    change entry σ (u i) (e t) = 0
    rw [hi, he]
    obtain ⟨z, hu, heq⟩ := stepSign σ (f x) (f y)
    have hn : z ≠ 0 := by intro eq; simp [eq] at hu
    exact (mul_eq_zero.mp (show z * entry σ (f l) s(f x,f y) = 0 by
      rw [heq]; simp [L.lab.ne hx.symm, L.lab.ne hy.symm])).resolve_left hn
  exact ⟨⟨T.connected.induce_compl_singleton_of_degree_eq_one hd, T.isAcyclic.induce _⟩,
    i, j, b, hi, hb, hj, hp, hz, reduced_layout L hl uniq hi hj,
    expand_leaf (minor σ u e) i j hp hz⟩

end
end G29Incidence
