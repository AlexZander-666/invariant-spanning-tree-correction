import SignedIncidence
/-! The quadratic form in the proof of the gain lemma. -/
namespace P30.G29
open Finset SimpleGraph Matrix
variable {N : ℕ} (F : SimpleGraph (Fin N)) [DecidableRel F.Adj]

theorem orientations (e : Sym2 (Fin N)) (he : e ∈ F.edgeFinset) :
    let a := (endpoints e).1
    let b := (endpoints e).2
    a ≠ b ∧
    ((univ.filter (fun p : Fin N × Fin N ↦ F.Adj p.1 p.2)).filter
      (fun p ↦ s(p.1,p.2) = e)) = {(a,b),(b,a)} := by
  let a := (endpoints e).1
  let b := (endpoints e).2
  have eq : s(a,b) = e := endpoints_spec e
  have ha : F.Adj a b := F.mem_edgeSet.mp (eq.symm ▸ mem_edgeFinset.mp he)
  refine ⟨ha.ne, ?_⟩
  ext ⟨i,j⟩
  change _ ↔ (i,j) ∈ ({(a,b),(b,a)} : Finset _)
  rw [← eq]
  simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert,
    mem_singleton, Prod.mk.injEq]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ha
  · exact ha.symm

theorem edge_average (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if F.Adj i j then f i j else 0) / 2 =
    ∑ e ∈ F.edgeFinset, f (endpoints e).1 (endpoints e).2 := by
  let s₀ := univ.filter fun p : Fin N × Fin N ↦ F.Adj p.1 p.2
  have hm : ∀ p ∈ s₀, s(p.1,p.2) ∈ F.edgeFinset :=
    fun _ h ↦ mem_edgeFinset.mpr (F.mem_edgeSet.mpr (mem_filter.mp h).2)
  have eq : (∑ i, ∑ j, if F.Adj i j then f i j else 0) = ∑ p ∈ s₀, f p.1 p.2 := by
    rw [sum_filter, Fintype.sum_prod_type]
  rw [eq, ← sum_fiberwise_of_maps_to hm, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), sum_mul]
  refine sum_congr rfl fun e he ↦ ?_
  obtain ⟨hne,hpair⟩ := orientations F e he
  have hne' : ((endpoints e).1,(endpoints e).2) ≠ ((endpoints e).2,(endpoints e).1) :=
    fun h ↦ hne (congrArg Prod.fst h)
  rw [hpair, sum_insert (by simpa using hne'), sum_singleton, hf _ _, mul_two]

theorem endpoint_sum (f : Fin N → ℝ) :
    (∑ e ∈ F.edgeFinset, (f (endpoints e).1 + f (endpoints e).2)) =
      ∑ i, F.degree i * f i := by
  have ha : (∑ i, ∑ j, if F.Adj i j then f i else 0) = ∑ i, F.degree i * f i := by
    simp only [degree_eq_sum_if_adj, sum_mul, ite_mul, one_mul, zero_mul]
  have hb : (∑ i, ∑ j, if F.Adj i j then f j else 0) = ∑ i, F.degree i * f i := by
    rw [sum_comm, ← ha]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ if_congr (F.adj_comm j i) rfl rfl
  rw [← edge_average F (fun i j ↦ f i + f j) (fun _ _ ↦ add_comm _ _)]
  simp only [ite_add_zero, sum_add_distrib, ha, hb, add_self_div_two]

theorem energy (hd : F.maxDegree ≤ 3) (z : Fin N → ℝ) :
    let Q := toLinearMap₂' ℝ (F.lapMatrix ℝ) z z
    Q = (∑ e ∈ F.edgeFinset, (z (endpoints e).1 - z (endpoints e).2)^2) ∧
    Q ≤ 2 * (∑ i, F.degree i * z i ^ 2) ∧
    2 * (∑ i, F.degree i * z i ^ 2) ≤ 6 * ∑ i, z i ^ 2 := by
  dsimp only
  rw [lapMatrix_toLinearMap₂', edge_average F (fun i j ↦ (z i - z j)^2)
    (fun _ _ ↦ by ring)]
  refine ⟨rfl, ?_, ?_⟩
  · rw [← endpoint_sum F (fun i ↦ z i ^ 2), Finset.mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    nlinarith only [sq_nonneg (z (endpoints e).1 + z (endpoints e).2)]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h : (F.degree i : ℝ) ≤ 3 := by exact_mod_cast (F.degree_le_maxDegree i).trans hd
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (z i))]

theorem square_row (i : Fin N) :
    (∑ j, F.lapMatrix ℝ i j ^ 2) = (F.degree i : ℝ)^2 + F.degree i := by
  have entry (j : Fin N) : F.lapMatrix ℝ i j ^ 2 =
      (if i = j then (F.degree i : ℝ)^2 else 0) + (if F.Adj i j then 1 else 0) := by
    by_cases h : i = j
    · subst j
      simp [lapMatrix, degMatrix, adjMatrix]
    · by_cases a : F.Adj i j <;> simp [lapMatrix, degMatrix, adjMatrix, h, a]
  simp only [entry, sum_add_distrib, ← degree_eq_sum_if_adj, sum_ite_eq, mem_univ, if_true]

theorem trace_square :
    (F.lapMatrix ℝ ^ 2).trace = ∑ i, ∑ j, F.lapMatrix ℝ i j ^ 2 ∧
    (∑ i, ∑ j, F.lapMatrix ℝ i j ^ 2) =
      (∑ i, (F.degree i : ℝ)^2) + 2 * F.edgeFinset.card := by
  constructor
  · rw [sq, Matrix.trace]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ ↦ by rw [(F.isSymm_lapMatrix ℝ).apply i j, sq]
  · simp_rw [square_row, sum_add_distrib]
    exact congrArg (_ + ·) (by exact_mod_cast F.sum_degrees_eq_twice_card_edges)

end P30.G29
