import G29TypesBound

namespace P30.G29Types
open SimpleGraph Coloured
noncomputable section

theorem C_zero : C 0 = 0 := by
  have := (C_le 0).trans_lt (shortCode_card_lt 0)
  simpa using this

def point (b : Bool) : Labelled 1 :=
  ⟨1, le_rfl, le_rfl, ⊥, IsTree.of_subsingleton, fun _ ↦ b⟩

theorem point_injective : Function.Injective (fun b ↦ shape (point b)) := by
  intro b d h
  obtain ⟨_,hc⟩ := (shape_eq (point b) (point d)).mp h
  exact (hc (0 : Fin 1)).symm

theorem point_bits (b : Bool) :
    Presents (shape (point b)) ⟨b,.nil⟩ ∧ (PlaneTree.mk b .nil).bits = [b] := by
  let e : Unit ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  exact ⟨⟨point b,rfl,(0 : Fin 1),(Nat.card_fin 1).symm,e,rfl,fun _ _ ↦ Iff.rfl,
    fun _ ↦ rfl⟩,rfl⟩

theorem C_one : C 1 = 2 := by
  have h : Nat.card Bool ≤ C 1 := Nat.card_le_card_of_injective _ point_injective
  rw [Nat.card_eq_fintype_card,Fintype.card_bool] at h
  have h' := C_le 1
  have h7 := shortCode_card 1
  rw [pow_one] at h7
  omega

/-- A rigid graph with fewer short components than types. -/
theorem unused_type : ∃ (F : SimpleGraph (Fin 1)) (c : Fin 1 → Bool),
    Rigid F c ∧ Nat.card (Small F 1) < C 1 := by
  let F : SimpleGraph (Fin 1) := ⊥
  let c := fun _ : Fin 1 ↦ false
  have hr : Rigid F c := fun _ _ _ _ ↦ Subsingleton.elim _ _
  refine ⟨F,c,hr,?_⟩
  have h := (tree_count hr 1).1
  have hs : Nat.card (Small F 1) ≤ Nat.card (Trees F) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_fin] at h
  rw [C_one]
  omega

/-- A single labelled two-colour edge. -/
def edge : SimpleGraph Bool := ⊤

theorem edge_tree : edge.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected_top,?_⟩
  unfold edge
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

def pair (b : Bool) : PlaneTree := ⟨b, .cons (!b) .nil .nil⟩

def rootMap (b : Bool) : Unit ⊕ Unit ≃ Bool where
  toFun := Sum.elim (fun _ ↦ b) (fun _ ↦ !b)
  invFun := fun x ↦ if x = b then .inl () else .inr ()
  left_inv := by rintro (⟨⟩|⟨⟩) <;> cases b <;> rfl
  right_inv := by intro x; cases x <;> cases b <;> rfl

theorem pair_rep (b : Bool) : Represents edge id b (pair b) := by
  refine ⟨?_,rootMap b,rfl,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_bool]; rfl
  · change ∀ x y : Unit ⊕ Unit, (rootMap b x ≠ rootMap b y) ↔ (frame (pair b)).adj x y
    intro x y
    rw [(rootMap b).injective.ne_iff]
    change x ≠ y ↔ (join (model .nil b) (model .nil (!b))).adj x y
    rcases x with ⟨⟩|⟨⟩ <;> rcases y with ⟨⟩|⟨⟩ <;> simp [join,model]
  · change ∀ x : Unit ⊕ Unit, rootMap b x = (frame (pair b)).colour x
    rintro (⟨⟩|⟨⟩) <;> rfl

theorem reroot :
    ∃ q : Shape 2, Presents q (pair false) ∧ Presents q (pair true) ∧
      (pair false).bits = [false,true,true,false] ∧
      (pair true).bits = [true,true,false,false] ∧
      (pair false).bits ≠ (pair true).bits := by
  have ht : Nat.card Bool ≤ 2 := by simp [Nat.card_eq_fintype_card]
  let A := label edge id edge_tree ht
  have present (b : Bool) : Presents (shape A) (pair b) := by
    obtain ⟨hs,e,hr,ha,hc⟩ := pair_rep b
    let l := Finite.equivFin Bool
    refine ⟨A,rfl,l b,?_,e.trans l,?_,?_,?_⟩
    · rw [Nat.card_fin]; exact hs
    · exact congrArg l hr
    · intro x y
      change edge.Adj (l.symm (l (e x))) (l.symm (l (e y))) ↔ _
      rw [l.symm_apply_apply, l.symm_apply_apply]
      exact ha x y
    · intro x
      change id (l.symm (l (e x))) = _
      rw [l.symm_apply_apply]
      exact hc x
  exact ⟨shape A,present false,present true,rfl,rfl,by decide⟩

/-- The parser supplies its own end marker. A stored marker cannot be a tree code. -/
theorem extra_marker (T U : PlaneTree) : T.bits ++ [false] ≠ U.bits := by
  intro h
  have hl := congrArg List.length h
  rw [List.length_append, List.length_singleton, T.bits_length, U.bits_length] at hl
  omega

theorem sentinel_test :
    PlaneTree.decode (pair false).bits = some (pair false) ∧
    PlaneTree.decode ((pair false).bits ++ [false]) = none :=
  ⟨PlaneTree.decode_bits _, rfl⟩
end
end P30.G29Types
