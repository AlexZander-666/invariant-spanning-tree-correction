import G29Words
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Metric details of the word lemma. Projecting any walk to the spine
moves its coordinate by at most one at each step. -/
namespace P30.G29
open SimpleGraph Spine
variable {k d : ℕ} {x : Fin k → Bool} {u v : Vertex k d}

def foot (x : Fin k → Bool) : Vertex k d → ℕ
  | .inl i => i.val
  | .inr a => pos x a

theorem walk_bound (w : (graph x d).Walk u v) :
    foot x v ≤ foot x u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c h _ ih =>
    have hstep : foot x b ≤ foot x a + 1 := by
      cases a <;> cases b <;> simp only [graph, adj, foot] at h ⊢ <;> omega
    rw [Walk.length_cons]
    omega

theorem along (x : Fin k → Bool) {i j : ℕ} (h : i ≤ j) (hj : j ≤ len k d) :
    (graph x d).dist (sp k d i) (sp k d j) + i = j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ha : (graph x d).Adj (sp k d j) (sp k d (j+1)) :=
      (sp_adj (by omega) hj).mpr (.inl rfl)
    have hu := (connected x d).dist_triangle
      (u := sp k d i) (v := sp k d j) (w := sp k d (j+1))
    rw [dist_eq_one_iff_adj.mpr ha] at hu
    obtain ⟨p,hp⟩ := (connected x d).exists_walk_length_eq_dist (sp k d i) (sp k d (j+1))
    have hl := walk_bound p
    rw [hp] at hl
    change min (j+1) (len k d) ≤ min i (len k d) + _ at hl
    specialize ih (by omega)
    omega

theorem path_distance (x : Fin k → Bool) {i j : ℕ} (hi : i ≤ len k d) (hj : j ≤ len k d) :
    (graph x d).dist (sp k d i) (sp k d j) = (j-i) + (i-j) := by
  rcases le_total i j with h | h
  · have := along x h hj
    omega
  · rw [dist_comm]
    have := along x h hi
    omega

theorem from_leaf (x : Fin k → Bool) (a : Option (Fin k)) (i : ℕ) (hi : i ≤ len k d) :
    (graph x d).dist (.inr a) (sp k d i) ≤ 1 + ((i - pos x a) + (pos x a - i)) := by
  have hp : pos x a ≤ len k d := (Nat.le_add_right _ 3).trans (pos_bounds x d a).2.2
  have ha : (graph x d).Adj (sp k d (pos x a)) (.inr a) := (sp_leaf hp a).mpr rfl
  exact ((connected x d).dist_triangle (v := sp k d (pos x a))).trans_eq
    (congrArg₂ (· + ·) (dist_eq_one_iff_adj.mpr ha.symm) (path_distance x hp hi))

theorem leaf_path (x : Fin k → Bool) (a : Option (Fin k)) (i : Fin (len k d + 1)) :
    (graph x d).dist (.inr a) (.inl i) ≤ 1 + max (pos x a) (len k d - pos x a) ∧
    1 + max (pos x a) (len k d - pos x a) ≤ len k d - 1 := by
  have h := from_leaf x a i.val (Nat.le_of_lt_succ i.isLt)
  rw [sp_val] at h
  have := pos_bounds x d a
  omega

theorem leaf_leaf (x : Fin k → Bool) (d : ℕ) (a b : Option (Fin k)) :
    (graph x d).dist (.inr a) (.inr b) ≤ len k d - 3 := by
  have ha := pos_bounds x d a
  have hb := pos_bounds x d b
  have hp : pos x b ≤ len k d := by omega
  have he : (graph x d).Adj (sp k d (pos x b)) (.inr b) := (sp_leaf hp b).mpr rfl
  have h := (connected x d).dist_triangle (u := .inr a) (v := sp k d (pos x b)) (w := .inr b)
  rw [dist_eq_one_iff_adj.mpr he] at h
  have := from_leaf x a _ hp
  omega

/-- Equality is attained by exactly one unordered pair. -/
theorem unique_diameter (x : Fin k → Bool) (u v : Vertex k d) :
    let L := len k d
    (graph x d).dist u v ≤ L ∧
    ((graph x d).dist u v = L ↔
      (u = sp k d 0 ∧ v = sp k d L) ∨ (v = sp k d 0 ∧ u = sp k d L)) := by
  have hL : 5 ≤ len k d := by unfold len; omega
  dsimp only
  rcases u with i | a <;> rcases v with j | b
  · have h := path_distance x (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    rw [sp_val, sp_val] at h
    simp only [h, sp, Sum.inl.injEq, Fin.ext_iff]
    omega
  · rw [dist_comm]
    have := leaf_path x b i
    simp only [sp, reduceCtorEq, and_false, false_and, or_self, iff_false]
    omega
  · have := leaf_path x a j
    simp only [sp, reduceCtorEq, and_false, false_and, or_self, iff_false]
    omega
  · have := leaf_leaf x d a b
    simp only [sp, reduceCtorEq, and_false, or_self, iff_false]
    omega

end P30.G29
