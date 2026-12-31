import MatrixTree
import Cayley

/-! Restricting the real Laplacian, with multiplicities and a common complement basis. -/
noncomputable section
namespace G29Restriction
open Matrix P30 Finset Polynomial
open scoped InnerProductSpace

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)
def ones (N : ℕ) : E N := WithLp.toLp 2 fun _ ↦ 1
def W (N : ℕ) : Submodule ℝ (E N) := (ℝ ∙ ones N)ᗮ

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

theorem mem_W (x : E N) : x ∈ W N ↔ ∑ i, x i = 0 := by
  simp [W, Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ones]

theorem dim_W (hn : 0 < N) : Module.finrank ℝ (W N) = N - 1 := by
  have : Fact (Module.finrank ℝ (E N) = N - 1 + 1) :=
    ⟨by simp [E, Nat.sub_add_cancel hn]⟩
  have h : ones N ≠ 0 := fun e ↦ one_ne_zero (congrArg (fun x : E N ↦ x ⟨0, hn⟩) e)
  exact Submodule.finrank_orthogonal_span_singleton h

abbrev lap := (G.lapMatrix ℝ).toEuclideanLin

theorem range_W (x : E N) : lap G x ∈ W N := by
  rw [mem_W]
  change ∑ i, (G.lapMatrix ℝ *ᵥ x.ofLp) i = 0
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, lap_col_sum]

def restricted : Module.End ℝ (W N) := (lap G).restrict (fun x _ ↦ range_W G x)

theorem symmetric : (restricted G).IsSymmetric :=
  (isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)).restrict_invariant
    (fun x _ ↦ range_W G x)

/-- The two compositions are the full and restricted operators. -/
theorem split_charpoly (hn : 0 < N) :
    (G.lapMatrix ℝ).charpoly = X * (restricted G).charpoly := by
  let a := (W N).subtype
  let b := (lap G).codRestrict (W N) (range_W G)
  let u := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let v := Module.finBasisOfFinrankEq ℝ (W N) (dim_W hn)
  have hf : (G.lapMatrix ℝ).charpoly = (a.comp b).charpoly := by
    change _ = (G.lapMatrix ℝ).toEuclideanLin.charpoly
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  rw [hf]
  change _ = X * (b.comp a).charpoly
  rw [← LinearMap.charpoly_toMatrix _ u, ← LinearMap.charpoly_toMatrix (b.comp a) v,
    LinearMap.toMatrix_comp u v u, LinearMap.toMatrix_comp v u v,
    Matrix.charpoly_mul_comm_of_le _ _ (by simp)]
  simp [show N - (N - 1) = 1 by omega]

def values (hn : 0 < N) := (symmetric G).eigenvalues (dim_W hn)

def basis (hn : 0 < N) := (symmetric G).eigenvectorBasis (dim_W hn)

theorem diagonal (hn : 0 < N) (i : Fin (N - 1)) :
    restricted G (basis G hn i) = values G hn i • basis G hn i :=
  (symmetric G).apply_eigenvectorBasis (dim_W hn) i

theorem roots (hn : 0 < N) :
    (restricted G).charpoly.roots = univ.val.map (values G hn) := by
  simpa [values, RCLike.ofReal_real_eq_id] using
    (symmetric G).roots_charpoly_eq_eigenvalues (dim_W hn)

theorem delete_one (hn : 0 < N) :
    univ.val.map (lapEigen G) = 0 ::ₘ univ.val.map (values G hn) := by
  have h : (G.lapMatrix ℝ).charpoly.roots = univ.val.map (lapEigen G) := by
    rw [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id]
    rfl
  rw [← h, split_charpoly G hn, Polynomial.roots_mul
    (mul_ne_zero X_ne_zero (LinearMap.charpoly_monic _).ne_zero), roots G hn]
  simp

theorem reduced_unique (hn : 0 < N) (μ : Fin (N - 1) → ℝ)
    (hp : ∀ f : ℝ → ℝ, ∏ i, f (lapEigen G i) = f 0 * ∏ i, f (μ i)) :
    univ.val.map μ = univ.val.map (values G hn) := by
  have he : (G.lapMatrix ℝ).charpoly = X * ∏ i, (X - C (μ i)) := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, lap_shift_det, hp (fun x ↦ t - x)]
    simp [Polynomial.eval_prod]
  rw [split_charpoly G hn] at he
  have h := mul_left_cancel₀ X_ne_zero he
  rw [← roots G hn, h, Polynomial.roots_prod _ _ (by
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp

theorem complement_action (x : W N) :
    restricted Gᶜ x = (N : ℝ) • x - restricted G x := by
  have hz := (mem_W x.val).mp x.property
  have he := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A *ᵥ x.val.ofLp)
    (lap_compl_shift G)
  have hj : Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ)) *ᵥ x.val.ofLp = 0 := by
    ext i
    simpa [mulVec, dotProduct] using hz
  simp only [sub_mulVec, add_mulVec, hj, add_zero] at he
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  change Gᶜ.lapMatrix ℝ *ᵥ x.val.ofLp = (N : ℝ) • x.val.ofLp - G.lapMatrix ℝ *ᵥ x.val.ofLp
  rw [← he]
  ext i
  simp

theorem complement_diagonal (hn : 0 < N) (i : Fin (N - 1)) :
    restricted Gᶜ (basis G hn i) = ((N : ℝ) - values G hn i) • basis G hn i := by
  rw [complement_action, diagonal, sub_smul]

theorem complement_multiset (hn : 0 < N) :
    univ.val.map (values Gᶜ hn) =
      univ.val.map (fun i ↦ (N : ℝ) - values G hn i) := by
  let b := (basis G hn).toBasis
  have h : LinearMap.toMatrix b b (restricted Gᶜ) =
      Matrix.diagonal (fun i ↦ (N : ℝ) - values G hn i) := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, complement_diagonal, Matrix.diagonal_apply]
    grind
  rw [← roots Gᶜ hn, ← LinearMap.charpoly_toMatrix _ b, h, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (by
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp [-map_sub]

theorem appears (hn : 0 < N) (i : Fin (N - 1)) :
    ∃ j, lapEigen G j = values G hn i := by
  have h : values G hn i ∈ univ.val.map (lapEigen G) := by
    rw [delete_one G hn]
    exact Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp h
  exact ⟨j, hj⟩

theorem product_test (hn : 0 < N) (f : ℝ → ℝ) :
    ∏ i, f (lapEigen G i) = f 0 * ∏ i, f (values G hn i) := by
  have h := congrArg (fun s : Multiset ℝ ↦ (s.map f).prod) (delete_one G hn)
  simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_map, Function.comp_def]
    using! h

theorem bounds_trace (hn : 0 < N) :
    (∀ i, 0 ≤ values G hn i ∧ values G hn i ≤ N) ∧
    (G.maxDegree ≤ 3 → ∀ i, values G hn i ≤ 6) ∧
    ∑ i, values G hn i = 2 * (G.edgeFinset.card : ℝ) := by
  obtain ⟨μ, _, _, hs, hp⟩ := exists_reduced_lapEigen G hn
  refine ⟨fun i ↦ ?_, fun hd i ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := appears G hn i
    rw [← hj]
    exact ⟨lapEigen_nonneg G j, lapEigen_le_card G j⟩
  · obtain ⟨j, hj⟩ := appears G hn i
    rw [← hj]
    exact lapEigen_le_six G hd j
  · exact (congrArg Multiset.sum (reduced_unique G hn μ hp)).symm.trans hs

/-- Exact nullity, without assuming that the eigensolver orders equal roots in any way. -/
theorem full_zeros :
    (univ.val.map (lapEigen G)).count 0 = Fintype.card G.ConnectedComponent := by
  have hr := (G.lapMatrix ℝ).toLin'.finrank_range_add_finrank_ker
  rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    Module.finrank_pi, Fintype.card_fin] at hr
  change (G.lapMatrix ℝ).rank + _ = _ at hr
  rw [(G.isHermitian_lapMatrix ℝ).rank_eq_card_non_zero_eigs] at hr
  have hs : (univ.val.map (lapEigen G)).count 0 =
      Fintype.card {i // lapEigen G i = 0} := by
    rw [Multiset.count_map, Fintype.card_subtype]
    simp only [eq_comm (a := (0 : ℝ))]
    rfl
  rw [hs]
  have hd := Fintype.card_subtype_compl (fun i ↦ lapEigen G i = 0)
  rw [Fintype.card_fin] at hd
  have hb := Fintype.card_subtype_le (fun i ↦ lapEigen G i = 0)
  rw [Fintype.card_fin] at hb
  change Fintype.card {i // ¬lapEigen G i = 0} + _ = _ at hr
  omega

theorem remaining_zeros (hn : 0 < N) :
    (univ.val.map (values G hn)).count 0 + 1 = Fintype.card G.ConnectedComponent := by
  rw [← full_zeros, delete_one G hn, Multiset.count_cons_self]

theorem shift_tree (hn : 0 < N) :
    ∏ i, ((N : ℝ) - values G hn i) =
      (N : ℝ) * (Nat.card {T : SimpleGraph (Fin N) // T ≤ Gᶜ ∧ T.IsTree} : ℝ) := by
  let r : Fin N := ⟨0, hn⟩
  have h := lap_shift_eq_compl_minor G r
  change _ = (N : ℝ) ^ 2 * lapMinor Gᶜ r at h
  rw [lap_shift_det, product_test G hn (fun t ↦ (N : ℝ) - t), sub_zero,
    lapMinor_eq_card_trees, sq, mul_assoc] at h
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N : ℝ) ≠ 0) h

theorem tree_product (hn : 0 < N) :
    ∏ i, values G hn i =
      (N : ℝ) * (Nat.card {T : SimpleGraph (Fin N) // T ≤ G ∧ T.IsTree} : ℝ) := by
  have hm := congrArg Multiset.prod (complement_multiset Gᶜ hn)
  have h := hm.trans (shift_tree Gᶜ hn)
  simpa only [compl_compl] using! h

theorem shifted_zeros (hn : 0 < N) :
    (univ.val.map (fun i ↦ (N : ℝ) - values G hn i)).count 0 + 1 =
      Fintype.card Gᶜ.ConnectedComponent := by
  rw [← complement_multiset, remaining_zeros]

theorem disconnected (hn : 0 < N) (hd : ¬Gᶜ.Connected) :
    (∃ i, (N : ℝ) - values G hn i = 0) ∧
    Nat.card {T : SimpleGraph (Fin N) // T ≤ Gᶜ ∧ T.IsTree} = 0 := by
  let r : Fin N := ⟨0, hn⟩
  have hz : lapMinor Gᶜ r = 0 := by
    by_contra h
    exact hd (connected_of_lapMinor_ne_zero Gᶜ r h)
  rw [lapMinor_eq_card_trees, Nat.cast_eq_zero] at hz
  have hp := shift_tree G hn
  rw [hz, Nat.cast_zero, mul_zero] at hp
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨⟨i, hi⟩, hz⟩

theorem empty_values (hn : 0 < N) (i : Fin (N - 1)) :
    values (⊥ : SimpleGraph (Fin N)) hn i = 0 := by
  obtain ⟨j, hj⟩ := appears (⊥ : SimpleGraph (Fin N)) hn i
  rw [← hj, lapEigen, ((⊥ : SimpleGraph (Fin N)).isHermitian_lapMatrix ℝ).eigenvalues_eq_zero_iff.mpr
    (Orbit.empty_laplacian N)]
  rfl

theorem complete_values (hn : 0 < N) (i : Fin (N - 1)) :
    values (⊤ : SimpleGraph (Fin N)) hn i = N := by
  have h := complement_multiset (⊥ : SimpleGraph (Fin N)) hn
  simp only [compl_bot, empty_values, sub_zero] at h
  have hi : values (⊤ : SimpleGraph (Fin N)) hn i ∈
      univ.val.map (values (⊤ : SimpleGraph (Fin N)) hn) :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [h] at hi
  obtain ⟨_, _, he⟩ := Multiset.mem_map.mp hi
  exact he.symm

/-- K₂ witnesses both failure of deleting every zero in the complement and
failure of shifting the full spectrum without first removing one zero. -/
theorem two_vertex_control :
    let K : SimpleGraph (Fin 2) := ⊤
    let O : SimpleGraph (Fin 2) := ⊥
    univ.val.map (lapEigen K) = {0, 2} ∧
    univ.val.map (lapEigen O) = {0, 0} ∧
    univ.val.map (values K (by decide)) = {2} ∧
    univ.val.map (values O (by decide)) = {0} ∧
    univ.val.map (values O (by decide)) ≠ 0 ∧
    univ.val.map (fun i ↦ 2 - lapEigen K i) ≠ univ.val.map (lapEigen O) := by
  let K : SimpleGraph (Fin 2) := ⊤
  let O : SimpleGraph (Fin 2) := ⊥
  have hk : univ.val.map (values K (by decide)) = {2} := by
    simp [K, complete_values]
  have ho : univ.val.map (values O (by decide)) = {0} := by
    simp [O, empty_values]
  have fk : univ.val.map (lapEigen K) = {0, 2} := by
    rw [delete_one K (by decide), hk]
    rfl
  have fo : univ.val.map (lapEigen O) = {0, 0} := by
    rw [delete_one O (by decide), ho]
    rfl
  refine ⟨fk, fo, hk, ho, by rw [ho]; simp, ?_⟩
  change (univ.val.map (lapEigen K)).map (fun x ↦ 2 - x) ≠ univ.val.map (lapEigen O)
  rw [fk, fo]
  intro h
  have he := congrArg Multiset.sum h
  norm_num at he

/-- All conclusions refer to the same basis and the same reduced list.
No order is asserted for the complement's independently sorted list. -/
theorem common_basis (hn : 0 < N) :
    ∃ (b : OrthonormalBasis (Fin (N - 1)) ℝ (W N)) (μ : Fin (N - 1) → ℝ),
      (∀ i, restricted G (b i) = μ i • b i ∧
        restricted Gᶜ (b i) = ((N : ℝ) - μ i) • b i) ∧
      (restricted G).charpoly.roots = univ.val.map μ ∧
      (restricted Gᶜ).charpoly.roots = univ.val.map (fun i ↦ (N : ℝ) - μ i) ∧
      univ.val.map (lapEigen G) = 0 ::ₘ univ.val.map μ ∧
      (∀ i, 0 ≤ μ i ∧ μ i ≤ N) ∧
      (∑ i, μ i = 2 * (G.edgeFinset.card : ℝ)) ∧
      (∀ f : ℝ → ℝ, ∏ i, f (lapEigen G i) = f 0 * ∏ i, f (μ i)) ∧
      ∏ i, ((N : ℝ) - μ i) =
        (N : ℝ) * (Nat.card {T : SimpleGraph (Fin N) // T ≤ Gᶜ ∧ T.IsTree} : ℝ) :=
  ⟨basis G hn, values G hn, fun i ↦ ⟨diagonal G hn i, complement_diagonal G hn i⟩,
    roots G hn, (roots Gᶜ hn).trans (complement_multiset G hn), delete_one G hn,
    (bounds_trace G hn).1, (bounds_trace G hn).2.2, product_test G hn, shift_tree G hn⟩

end G29Restriction
