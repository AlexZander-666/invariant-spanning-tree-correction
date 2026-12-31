import G29Examples
import TargetSemantics

namespace G29Small
open SimpleGraph P30

-- The old labels 1,...,4 are 0,...,3. The new labels u,v are 4,5.
abbrev G : SimpleGraph (Fin 6) := (fromRel fun i j ↦
  (i = 2 ∧ j = 3) ∨ ((i = 1 ∨ i = 3) ∧ (j = 4 ∨ j = 5)) ∨ (i = 4 ∧ j = 5))ᶜ

abbrev H : SimpleGraph (Fin 4) := (fromRel fun i j ↦ i = 2 ∧ j = 3)ᶜ

abbrev T : SimpleGraph (Fin 6) := fromRel fun i j ↦
  ((i = 4 ∨ i = 5 ∨ i = 0) ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 3)

local instance : DecidableRel G.Adj := fun i j ↦ by
  simp only [G, compl_adj, fromRel_adj]
  infer_instance

local instance : DecidableRel H.Adj := fun i j ↦ by
  simp only [H, compl_adj, fromRel_adj]
  infer_instance

local instance : DecidableRel T.Adj := fun i j ↦ by
  simp only [T, fromRel_adj]
  infer_instance

theorem degrees :
    ∀ i : Fin 6, Gᶜ.degree i =
      if i = 0 then 0 else if i = 2 then 1 else if i = 1 then 2 else 3 := by
  decide

theorem group (p : Equiv.Perm (Fin 6)) :
    Preserves G p ↔ p = 1 ∨ p = Equiv.swap 4 5 := by
  constructor
  · intro hp
    let f : Gᶜ ≃g Gᶜ := ⟨p, by
      intro i j
      exact and_congr (not_congr p.apply_eq_iff_eq) (not_congr (hp i j))⟩
    have d (i : Fin 6) : Gᶜ.degree (p i) = Gᶜ.degree i := f.degree_eq i
    have a : p 0 = 0 := by
      have h := d 0
      rw [degrees, degrees] at h
      split_ifs at h <;> omega
    have b : p 1 = 1 := by
      have h := d 1
      rw [degrees, degrees] at h
      split_ifs at h <;> omega
    have c : p 2 = 2 := by
      have h := d 2
      rw [degrees, degrees] at h
      split_ifs at h <;> omega
    have unique : ∀ i, Gᶜ.Adj 2 i ↔ i = 3 := by decide
    have e : p 3 = 3 := by
      have h : Gᶜ.Adj (p 2) (p 3) := f.map_adj_iff.mpr ((unique 3).mpr rfl)
      rw [c] at h
      exact (unique _).mp h
    have last (i : Fin 6) (hi : 4 ≤ i) : p i = 4 ∨ p i = 5 := by
      have h₀ := p.injective.ne (show i ≠ 0 by omega)
      have h₁ := p.injective.ne (show i ≠ 1 by omega)
      have h₂ := p.injective.ne (show i ≠ 2 by omega)
      have h₃ := p.injective.ne (show i ≠ 3 by omega)
      omega
    have ne := p.injective.ne (show (4 : Fin 6) ≠ 5 by decide)
    have h := last 5 (by decide)
    rcases last 4 le_rfl with i | i
    · have j : p 5 = 5 := by omega
      left
      ext x
      fin_cases x <;> simp [a,b,c,e,i,j]
    · have j : p 5 = 4 := by omega
      right
      ext x
      fin_cases x <;> simp [a,b,c,e,i,j,Equiv.swap_apply_def]
  · rintro (rfl | rfl)
    · exact fun _ _ ↦ Iff.rfl
    · unfold Preserves
      decide

def lab : Fin 4 ≃ oldSet (4 : Fin 6) 5 where
  toFun i := ⟨⟨i.val, by omega⟩, by constructor <;> simp [Fin.ext_iff] <;> omega⟩
  invFun i := ⟨i.val.val, by obtain ⟨i,hu,hv⟩ := i; simp only; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem old : (G.induce (oldSet 4 5)).comap lab = H := by
  have h : ∀ i j, G.Adj (lab i).val (lab j).val ↔ H.Adj i j := by decide
  ext i j
  exact h i j

theorem centre :
    (∀ i j, (missingOld G lab).Adj i j ↔ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧
    (∀ i, colour G lab i = true ↔ i = 0 ∨ i = 2) ∧
    (∀ i, (G.Adj 4 (lab i).val ∧ G.Adj 5 (lab i).val) ↔ i = 0 ∨ i = 2) := by
  unfold missingOld
  rw [old]
  refine ⟨by decide, ?_, by decide⟩
  simp only [colour, decide_eq_true_eq]
  decide

theorem shared : Nat.card (Shared G 4 5) = 2 := by
  let f : Bool → Shared G 4 5 := fun b ↦
    ⟨lab (if b then 2 else 0), (centre.2.2 _).mpr (by cases b <;> simp)⟩
  have inj : Function.Injective f := by
    intro x y h
    have t := lab.injective (congrArg Subtype.val h)
    cases x <;> cases y <;> simp at t ⊢
  have surj : Function.Surjective f := by
    rintro ⟨x,h⟩
    obtain ⟨i,rfl⟩ := lab.surjective x
    rcases (centre.2.2 i).mp h with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)]
  simp

def keep : Fin 3 ≃ {i : Fin 4 // i ≠ 3} where
  toFun i := ⟨i.castSucc, by simp [Fin.ext_iff]; omega⟩
  invFun i := ⟨i.val.val, by obtain ⟨i,h⟩ := i; simp only; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem minorH : lapMinor H 3 = 8 := by
  have hd : ∀ i : Fin 3, H.degree (keep i).val = if i = 2 then 2 else 3 := by decide
  have ha : ∀ i j : Fin 3, H.Adj (keep i).val (keep j).val ↔ i ≠ j := by decide
  unfold lapMinor
  rw [← Matrix.det_submatrix_equiv_self keep, Matrix.det_fin_three]
  have he (i j : Fin 3) : H.lapMatrix ℝ (keep i).val (keep j).val =
      if i = j then (if i = 2 then 2 else 3) else -1 := by
    by_cases h : i = j
    · subst j
      simp [lapMatrix, degMatrix, adjMatrix, hd, apply_ite]
    · have n : (keep i).val ≠ (keep j).val :=
        fun e ↦ h (keep.injective (Subtype.ext e))
      simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply, ha, h, n, ne_eq, not_false_eq_true, if_true, if_false, zero_sub]
  simp only [Matrix.submatrix_apply, he]
  norm_num [Fin.ext_iff]

theorem treesH : Nat.card (Spanning H) = 8 := by
  have h := minorH
  rw [lapMinor_eq_card_trees] at h
  exact_mod_cast h

theorem completeTrees {n : ℕ} (r : Fin n) (hn : 2 ≤ n) :
    Nat.card (Spanning (⊤ : SimpleGraph (Fin n))) = n ^ (n-2) := by
  have h := Orbit.top_minor r hn
  rw [lapMinor_eq_card_trees] at h
  exact_mod_cast h

theorem six_count : count G = 16 := by
  rw [count_labelled (N := 4) (by decide) (by decide) group lab, shared, old, treesH]

theorem left_tree : T.IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have r (x : Fin 6) : T.Reachable x 2 := by
      have a := (show T.Adj 0 2 by decide).reachable
      have b := (show T.Adj 3 0 by decide).reachable.trans a
      fin_cases x
      · exact a
      · exact (show T.Adj 1 3 by decide).reachable.trans b
      · exact .refl _
      · exact b
      · exact (show T.Adj 4 2 by decide).reachable
      · exact (show T.Adj 5 2 by decide).reachable
    exact ⟨fun x y ↦ (r x).trans (r y).symm⟩
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_fin]
    have h := T.sum_degrees_eq_twice_card_edges
    have d : ∑ i, T.degree i = 10 := by decide
    omega

theorem left_fixed : FixedTree G T := by
  have h : ∀ i j, T.Adj i j → G.Adj i j := by decide
  refine ⟨fun {i j} ↦ h i j, left_tree, ?_⟩
  intro p hp
  rcases (group p).mp hp with rfl | rfl
  · exact fun _ _ ↦ Iff.rfl
  · unfold Preserves
    decide
end G29Small
