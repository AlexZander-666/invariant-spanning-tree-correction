import G29Diameter
import G29Examples

/-! The metric route in lines 419–424. The older interior-path proof is not
used for deciding the orientation. -/
namespace G29Small
open SimpleGraph P30.Spine P30.G29
variable {k d : ℕ} {x y : Fin k → Bool}

theorem iso_distance (e : graph x d ≃g graph y d) (a b : Vertex k d) :
    (graph y d).dist (e a) (e b) = (graph x d).dist a b := by
  obtain ⟨p,hp⟩ := (connected x d).exists_walk_length_eq_dist a b
  obtain ⟨q,hq⟩ := (connected y d).exists_walk_length_eq_dist (e a) (e b)
  apply le_antisymm
  · exact (dist_le (p.map e.toHom)).trans_eq ((Walk.length_map _ _).trans hp)
  · have h := dist_le (q.map e.symm.toHom)
    rw [Walk.length_map, hq] at h
    simpa using h

/-- The extremal pair controls the image of the entire indexed path. -/
theorem path_order (e : graph x d ≃g graph y d) :
    (∀ i, i ≤ len k d → e (sp k d i) = sp k d i) ∨
    (∀ i, i ≤ len k d → e (sp k d i) = sp k d (len k d - i)) := by
  have hd := iso_distance e (sp k d 0) (sp k d (len k d))
  rw [path_distance x (Nat.zero_le _) le_rfl, Nat.sub_zero, Nat.zero_sub, add_zero] at hd
  have endpoints := (unique_diameter y _ _).2.mp hd
  have step (i : ℕ) (hi : 0 < i) (hl : i < len k d) :
      ∃ j, j ≤ len k d ∧ e (sp k d i) = sp k d j ∧
        (graph y d).dist (e (sp k d 0)) (sp k d j) = i := by
    obtain ⟨_,hj,eq⟩ := map_internal e i hi hl
    refine ⟨_,hj.le,eq,?_⟩
    rw [← eq, iso_distance e, path_distance x (Nat.zero_le _) hl.le]
    simp
  rcases endpoints with ⟨a,b⟩ | ⟨b,a⟩
  · left
    intro i hi
    by_cases h : i = 0
    · exact h.symm ▸ a
    rcases hi.eq_or_lt with rfl | lt
    · exact b
    obtain ⟨j,hj,eq,m⟩ := step i (by omega) lt
    rw [a,path_distance y (Nat.zero_le _) hj] at m
    rw [eq,show j = i by omega]
  · right
    intro i hi
    by_cases h : i = 0
    · simpa only [h, Nat.sub_zero] using a
    rcases hi.eq_or_lt with rfl | lt
    · simpa only [Nat.sub_self] using b
    obtain ⟨j,hj,eq,m⟩ := step i (by omega) lt
    rw [a,path_distance y le_rfl hj] at m
    rw [eq,show j = len k d - i by omega]

theorem marker_orientation (e : graph x d ≃g graph y d) :
    (∀ i, i ≤ len k d → e (sp k d i) = sp k d i) ∧
    (∀ a, e (.inr a) = .inr a ∧ pos y a = pos x a) ∧ x = y := by
  have hL : 5 ≤ len k d := by unfold len; omega
  have path : ∀ i, i ≤ len k d → e (sp k d i) = sp k d i := by
    rcases path_order e with h | h
    · exact h
    obtain ⟨b,_,hb⟩ := map_leaf e none (len k d - 2) (by omega) (by omega)
      (h 2 (by omega))
    have := (pos_bounds y d b).2.2
    omega
  have leaf (a : Option (Fin k)) : e (.inr a) = .inr a ∧ pos y a = pos x a := by
    have ha := pos_bounds x d a
    obtain ⟨b,hb,h⟩ := map_leaf e a (pos x a) ha.1 (by omega) (path _ (by omega))
    have := pos_slot h
    subst b
    exact ⟨hb,h⟩
  refine ⟨path,leaf,pos_decode ?_⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨a,(leaf a).2⟩

end G29Small
