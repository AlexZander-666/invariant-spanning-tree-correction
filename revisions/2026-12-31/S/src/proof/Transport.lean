import Leaves

namespace P30
open SimpleGraph

theorem count_transport {V W : Type} (H : SimpleGraph W) (e : V ≃ W) :
    Nat.card (Spanning H) = Nat.card (Spanning (H.comap e)) := by
  apply Nat.card_congr
  refine ⟨fun T ↦ ⟨T.val.comap e, fun _ _ h ↦ T.property.1 h,
    (Iso.comap e T.val).isTree_iff.mpr T.property.2⟩,
    fun T ↦ ⟨T.val.comap e.symm, ?_, (Iso.comap e.symm T.val).isTree_iff.mpr T.property.2⟩,
      ?_, ?_⟩
  · intro x y h
    have a : H.Adj (e (e.symm x)) (e (e.symm y)) := T.property.1 (comap_adj.mp h)
    simpa using a
  · intro T
    apply Subtype.ext
    change (T.val.comap e).comap e.symm = T.val
    simp [comap_comap]
  · intro T
    apply Subtype.ext
    change (T.val.comap e.symm).comap e = T.val
    simp [comap_comap]

variable {N : ℕ} {u v : Fin (N+2)} {G : SimpleGraph (Fin (N+2))}

theorem old_card (h : u ≠ v) : Nat.card (oldSet u v) = N := by
  have eq : oldSet u v = ({u,v} : Set (Fin (N+2)))ᶜ := by
    ext x
    simp [oldSet, not_or]
  rw [Nat.card_coe_set_eq, eq, Set.ncard_compl, Set.ncard_pair h, Nat.card_fin]
  omega

noncomputable def labels (h : u ≠ v) : Fin N ≃ oldSet u v := by
  let _ := Fintype.ofFinite (oldSet u v)
  exact (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, old_card h])).symm

theorem shared_bound (h : u ≠ v) : Nat.card (Shared G u v) ≤ N := by
  exact (Nat.card_le_card_of_injective (fun z : Shared G u v ↦ z.val)
    Subtype.val_injective).trans_eq (old_card h)

theorem shared_full (h : u ≠ v) (hu : Universal G u) (hv : Universal G v) :
    Nat.card (Shared G u v) = N := by
  refine Eq.trans (Nat.card_congr (Equiv.ofBijective (fun x : Shared G u v ↦ x.val)
    ⟨Subtype.val_injective, ?_⟩)) (old_card h)
  exact fun x ↦ ⟨⟨x, hu _ (Ne.symm x.property.1), hv _ (Ne.symm x.property.2)⟩, rfl⟩

theorem count_labelled (hn : 0 < N) (h : u ≠ v)
    (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) :
    count G = Nat.card (Shared G u v) *
      Nat.card (Spanning ((G.induce (oldSet u v)).comap e)) := by
  have old : ∃ x, x ≠ u ∧ x ≠ v := ⟨_, (e ⟨0, hn⟩).property⟩
  rw [count_pair h old hg, count_transport _ e]

def missingGraph (F : SimpleGraph (Fin N)) (e : Fin N ≃ oldSet u v) :
    SimpleGraph (Fin (N+2)) where
  Adj x y := ∃ i j, x = (e i).val ∧ y = (e j).val ∧ F.Adj i j
  symm := by
    constructor
    rintro x y ⟨i,j,rfl,rfl,h⟩
    exact ⟨j,i,rfl,rfl,h.symm⟩
  loopless := by
    constructor
    rintro x ⟨i,j,h,k,a⟩
    exact a.ne (e.injective (Subtype.ext (h.symm.trans k)))

variable (F : SimpleGraph (Fin N)) (e : Fin N ≃ oldSet u v)

theorem old_adj (i j : Fin N) :
    (missingGraph F e).Adj (e i).val (e j).val ↔ F.Adj i j := by
  refine ⟨?_, fun a ↦ ⟨i,j,rfl,rfl,a⟩⟩
  rintro ⟨x,y,h,k,a⟩
  rw [e.injective (Subtype.ext h), e.injective (Subtype.ext k)]
  exact a

theorem old_compl :
    ((missingGraph F e)ᶜ.induce (oldSet u v)).comap e = Fᶜ := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  change (missingGraph F e)ᶜ.Adj (e i).val (e j).val ↔ _
  simp only [compl_adj, old_adj, ne_eq, Subtype.val_inj,
    Equiv.apply_eq_iff_eq]

theorem universal_pair :
    Universal (missingGraph F e)ᶜ u ∧ Universal (missingGraph F e)ᶜ v := by
  constructor
  · intro x hx
    refine (compl_adj _ _ _).mpr ⟨hx, ?_⟩
    rintro ⟨i,j,h,_,_⟩
    exact (e i).property.1 h.symm
  · intro x hx
    refine (compl_adj _ _ _).mpr ⟨hx, ?_⟩
    rintro ⟨i,j,h,_,_⟩
    exact (e i).property.2 h.symm

theorem lift_missing (h : ∀ i, ∃ j, F.Adj i j) (x : Fin (N+2))
    (hu : x ≠ u) (hv : x ≠ v) : ∃ y, ((missingGraph F e)ᶜ)ᶜ.Adj x y := by
  rw [compl_compl]
  obtain ⟨i, hi⟩ := e.surjective ⟨x,hu,hv⟩
  obtain ⟨j,hj⟩ := h i
  exact ⟨_, i, j, (congrArg Subtype.val hi).symm, rfl, hj⟩

theorem lift_rigid (h : ∀ (p : F ≃g F) i, p i = i) :
    RigidOld (missingGraph F e)ᶜ u v := by
  intro p hp x
  rw [compl_compl] at hp
  let q := (e.trans p).trans e.symm
  have eq (i : Fin N) : e (q i) = p (e i) := e.apply_symm_apply _
  have iso : ∀ i j, F.Adj (q i) (q j) ↔ F.Adj i j := by
    intro i j
    rw [← old_adj F e (q i) (q j), eq, eq]
    exact (hp (e i) (e j)).trans (old_adj F e i j)
  obtain ⟨i, rfl⟩ := e.surjective x
  have fixed : q i = i := h ⟨q, fun {a b} ↦ iso a b⟩ i
  exact (eq i).symm.trans (congrArg e fixed)
end P30
