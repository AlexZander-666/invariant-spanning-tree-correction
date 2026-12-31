import Orbit

/-! Simultaneous leaf removal for the fixed-point-free case of the appendix. -/

namespace P30.G29Trim

open SimpleGraph MulAction Orbit

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] [Finite V]
  {T : SimpleGraph V} {ht : T.IsTree} {S : Set V}

/-- In a stable subtree the raw simultaneous cut is empty exactly at stop size. -/
theorem live_iff (hs : Stable Γ ht S) : (trim T S).Nonempty ↔ 2 < S.ncard := by
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩
    exact (Set.two_lt_ncard_iff).mpr ⟨x,y,z,hx,hy,hz,hxy.ne,hxz.ne,hyz⟩
  · intro h
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := (Set.two_lt_ncard_iff).mp h
    by_contra he
    have adj (u : V) (hu : u ∈ S) (hne : x ≠ u) : T.Adj x u :=
      adj_of_trim_empty _ (route_path ht x u) (hs.2.2 x hx u hu) he hne
    exact he ⟨x,hx,y,hy,z,hz,adj y hy hxy,adj z hz hxz,hyz⟩

theorem step (ha : Invariant Γ V T) (hs : Stable Γ ht S) (h : 2 < S.ncard) :
    Stable Γ ht (trim T S) ∧ (T.induce (trim T S)).IsTree ∧ (trim T S).ncard < S.ncard := by
  have h' := trim_stable ha hs ((live_iff hs).mpr h)
  let _ : Nontrivial S := (Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < S.ncard)).coe_sort
  exact ⟨h', stable_tree h', Set.ncard_lt_ncard (trim_proper hs)⟩

/-- Only the prefix through the first stop belongs to the algorithm. -/
def stage (T : SimpleGraph V) : ℕ → Set V
  | 0 => Set.univ
  | i + 1 => trim T (stage T i)

def Trace (Γ : Type*) [Group Γ] [MulAction Γ V] (ht : T.IsTree) (k : ℕ) : Prop :=
  (∀ i ≤ k, Stable Γ ht (stage T i) ∧ (T.induce (stage T i)).IsTree) ∧
  (∀ i < k, 2 < (stage T i).ncard ∧ (stage T (i+1)).ncard < (stage T i).ncard) ∧
  (stage T k).ncard ≤ 2

theorem terminates (ht : T.IsTree) (ha : Invariant Γ V T) : ∃ k, Trace Γ ht k := by
  by_contra never
  have progress (k : ℕ) :
      (∀ i ≤ k, Stable Γ ht (stage T i) ∧ (T.induce (stage T i)).IsTree) ∧
      (∀ i < k, 2 < (stage T i).ncard ∧ (stage T (i+1)).ncard < (stage T i).ncard) ∧
      (stage T k).ncard + k ≤ Nat.card V := by
    induction k with
    | zero =>
      have h : Stable Γ ht (stage T 0) :=
        ⟨⟨ht.connected.nonempty.some, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩
      refine ⟨?_, fun i hi ↦ by omega, by simp [stage]⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨h, stable_tree h⟩
    | succ k ih =>
      obtain ⟨trees,cuts,bound⟩ := ih
      have big : 2 < (stage T k).ncard := lt_of_not_ge fun he ↦ never ⟨k,trees,cuts,he⟩
      obtain ⟨h,t,d⟩ := step ha (trees k le_rfl).1 big
      change (stage T (k+1)).ncard < (stage T k).ncard at d
      refine ⟨?_, ?_, by omega⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact ⟨h,t⟩
        · exact trees i (by omega)
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact ⟨big,d⟩
        · exact cuts i hlt
  have := (progress (Nat.card V + 1)).2.2
  omega

/-- The quotient representative belongs to the actual last stage.
    The same moving orbit therefore works as the key of the existing edge code. -/
theorem last_edge (hf : ∀ x : V, x ∉ fixedPoints Γ V) {k : ℕ} (tr : Trace Γ ht k) :
    ∃ (q : Moving Γ V) (s : V), T.Adj q.val.out s ∧ stage T k = {q.val.out, s} ∧
      orbit Γ q.val.out = stage T k ∧ (stage T k).ncard = 2 ∧ Central T q := by
  have hs := (tr.1 k le_rfl).1
  obtain ⟨x,hx⟩ := hs.1
  let a : Q Γ V := Quotient.mk _ x
  let q : Moving Γ V := ⟨a,hf a.out⟩
  obtain ⟨b,hb⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact a.out_eq))
  change b • x = a.out at hb
  have hr : a.out ∈ stage T k := hb ▸ hs.2.1 b x hx
  obtain ⟨g,hg⟩ : ∃ g : Γ, g • a.out ≠ a.out := by
    by_contra! h
    exact hf _ (mem_fixedPoints.mpr h)
  let s := g • a.out
  have hs' : s ∈ stage T k := hs.2.1 g a.out hr
  have he := mt (live_iff hs).mp (not_lt.mpr tr.2.2)
  have hadj := adj_of_trim_empty _ (route_path ht a.out s) (hs.2.2 _ hr _ hs') he hg.symm
  have pair : stage T k = {a.out, s} := by
    symm
    apply Set.eq_of_subset_of_ncard_le (Set.pair_subset hr hs')
    rw [Set.ncard_pair hadj.ne]
    exact tr.2.2
  have acts (c : Γ) : c • a.out = a.out ∨ c • a.out = s := by
    have h := hs.2.1 c a.out hr
    rwa [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  refine ⟨q,s,hadj,pair,?_,by rw [pair, Set.ncard_pair hadj.ne],s,hadj,acts⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨c,rfl⟩ := mem_orbit_iff.mp hy
    exact hs.2.1 c _ hr
  · rw [pair]
    exact Set.pair_subset (mem_orbit_iff.mpr ⟨1,one_smul _ _⟩) (mem_orbit_iff.mpr ⟨g,rfl⟩)

/-- Recover the tree from the recorded parents for the representative of the last orbit. -/
theorem recovery {Γ V : Type*} [Group Γ] [MulAction Γ V] [Finite V] {T U : SimpleGraph V}
    {ht : T.IsTree} {hu : U.IsTree} (it : Invariant Γ V T) (iu : Invariant Γ V U)
    (hf : ∀ x : V, x ∉ fixedPoints Γ V) {k : ℕ} (tr : Trace Γ ht k) :
    ∃ q : Moving Γ V, orbit Γ q.val.out = stage T k ∧ Central T q ∧
      (Central U q → (∀ a : Moving Γ V, a ≠ q →
        parent ht q.val.out a.val.out = parent hu q.val.out a.val.out) → T = U) := by
  obtain ⟨q,_,_,_,ho,_,hc⟩ := last_edge hf tr
  exact ⟨q,ho,hc,fun cu hp ↦ tree_eq_of_parent_eq ht hu
    (central_parent_eq ht hu it iu hf q hc cu hp)⟩

/-- The manuscript's labelled trees and full ambient group. No extra assumption on G
    is needed once the group has no globally fixed vertex. -/
theorem appendix {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 514 ≤ n) (hf : Nat.card (F G) = 0) :
    (∀ T, ∀ h : FixedTree G T, ∃ k, Trace (aut G) h.2.1 k ∧
      ∃ (q : H G) (s : Fin n), T.Adj q.val.out s ∧ stage T k = {q.val.out, s} ∧
        orbit (aut G) q.val.out = stage T k ∧ (stage T k).ncard = 2 ∧ Central T q) ∧
    count G ≤ Nat.card (H G) * n ^ (Nat.card (H G) - 1) ∧
    Nat.card (H G) * n ^ (Nat.card (H G) - 1) ≤ n ^ Nat.card (H G) ∧
    n ^ Nat.card (H G) ≤ n ^ (n - 4) := by
  have none (x : Fin n) : x ∉ fixedPoints (aut G) (Fin n) := fun hx ↦
    (Nat.ne_of_gt (Finite.card_pos_iff.mpr (show Nonempty (F G) from ⟨⟨x,hx⟩⟩))) hf
  have inv (T) (h : FixedTree G T) : Invariant (aut G) (Fin n) T :=
    fun g x y e ↦ (h.2.2 g.val g.property x y).mpr e
  have hm : 2 * Nat.card (H G) ≤ n := by
    simpa [H, Nat.card_eq_fintype_card (α := Fin n)] using
      (moving_le (aut G) (Fin n)).trans (Nat.sub_le _ _)
  refine ⟨?_, ?_, unrooted_power hm, Nat.pow_le_pow_right (by omega) (by omega)⟩
  · intro T h
    obtain ⟨k,tr⟩ := terminates h.2.1 (inv T h)
    exact ⟨k,tr,last_edge none tr⟩
  · have h := centre_count (fun i : {T // FixedTree G T} ↦ i.val) Subtype.val_injective
      (fun i ↦ i.property.2.1) (fun i ↦ inv _ i.property) none
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
    exact h

end P30.G29Trim
