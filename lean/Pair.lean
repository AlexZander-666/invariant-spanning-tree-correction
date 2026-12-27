import Target
namespace P30
variable {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}

def Universal (G : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ y, x ≠ y → G.Adj x y

theorem universal_image {p : Equiv.Perm (Fin n)} (hp : Preserves G p) (x : Fin n) :
    Universal G (p x) ↔ Universal G x := by
  constructor
  · intro h y hxy
    exact (hp _ _).mp (h _ (p.injective.ne hxy))
  · intro h y hxy
    obtain ⟨z, rfl⟩ := p.surjective y
    exact (hp _ _).mpr (h _ (fun he ↦ hxy (congrArg p he)))

theorem swap_universal (hu : Universal G u) (hv : Universal G v) :
    Preserves G (Equiv.swap u v) := by
  let p := Equiv.swap u v
  have row (x y : Fin n) (hx : x = u ∨ x = v) : G.Adj (p x) (p y) ↔ G.Adj x y := by
    have h : Universal G x ∧ Universal G (p x) := by
      rcases hx with rfl | rfl
      · simpa [p] using And.intro hu hv
      · simpa [p] using And.intro hv hu
    exact ⟨fun a ↦ h.1 _ (fun he ↦ a.ne (congrArg p he)),
      fun a ↦ h.2 _ (p.injective.ne a.ne)⟩
  intro x y
  by_cases hx : x = u ∨ x = v
  · exact row x y hx
  by_cases hy : y = u ∨ y = v
  · exact ⟨fun a ↦ ((row y x hy).mp a.symm).symm, fun a ↦ ((row y x hy).mpr a.symm).symm⟩
  rw [Equiv.swap_apply_of_ne_of_ne (not_or.mp hx).1 (not_or.mp hx).2,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hy).1 (not_or.mp hy).2]

theorem eligible_of_pair (hne : u ≠ v) (hu : Universal G u) (hv : Universal G v) :
    Eligible G := by
  let _ : Nonempty (Fin n) := ⟨u⟩
  have reach (y : Fin n) : G.Reachable u y := by
    by_cases h : u = y
    · subst y; exact .refl _
    exact (hu y h).reachable
  exact ⟨⟨fun x y ↦ (reach x).symm.trans (reach y)⟩,
    Equiv.swap u v, swap_universal hu hv, u, by simpa using hne.symm⟩

def RigidOld (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∀ e : Equiv.Perm {x // x ≠ u ∧ x ≠ v},
    (∀ x y, Gᶜ.Adj (e x).val (e y).val ↔ Gᶜ.Adj x.val y.val) → ∀ x, e x = x

theorem full_group (hne : u ≠ v) (hu : Universal G u) (hv : Universal G v)
    (missing : ∀ x, x ≠ u → x ≠ v → ∃ y, Gᶜ.Adj x y)
    (rigid : RigidOld G u v) (p : Equiv.Perm (Fin n)) :
    Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have old (x : Fin n) : (x ≠ u ∧ x ≠ v) ↔ ¬Universal G x := by
      constructor
      · rintro ⟨h, k⟩ hh
        obtain ⟨y, hy⟩ := missing x h k
        rw [SimpleGraph.compl_adj] at hy
        exact hy.2 (hh y hy.1)
      · exact fun h ↦ ⟨fun eq ↦ h (eq.symm ▸ hu), fun eq ↦ h (eq.symm ▸ hv)⟩
    have ho (x : Fin n) : (x ≠ u ∧ x ≠ v) ↔ (p x ≠ u ∧ p x ≠ v) :=
      (old x).trans ((not_congr (universal_image hp x).symm).trans (old _).symm)
    let e : Equiv.Perm {x // x ≠ u ∧ x ≠ v} := p.subtypeEquiv ho
    have fixed (x : Fin n) (h : x ≠ u) (k : x ≠ v) : p x = x := by
      have eh : ∀ a b, Gᶜ.Adj (e a).val (e b).val ↔ Gᶜ.Adj a.val b.val := by
        intro a b
        change Gᶜ.Adj (p a.val) (p b.val) ↔ _
        simp only [SimpleGraph.compl_adj, hp a.val b.val, ne_eq, Equiv.apply_eq_iff_eq]
      exact congrArg Subtype.val (rigid e eh ⟨x, h, k⟩)
    have pair (x : Fin n) (h : Universal G x) : p x = u ∨ p x = v :=
      or_iff_not_imp_left.mpr fun ha ↦ Classical.byContradiction fun hb ↦
        (old _).mp ⟨ha, hb⟩ ((universal_image hp x).mpr h)
    have nd := p.injective.ne hne
    rcases pair u hu with au | au <;> rcases pair v hv with av | av
    · exact False.elim (nd (au.trans av.symm))
    · left; apply Equiv.Perm.ext; intro x
      by_cases h : x = u
      · subst x; exact au
      by_cases k : x = v
      · subst x; exact av
      exact fixed x h k
    · right; apply Equiv.Perm.ext; intro x
      by_cases h : x = u
      · subst x; simpa using au
      by_cases k : x = v
      · subst x; simpa using av
      rw [Equiv.swap_apply_of_ne_of_ne h k]; exact fixed x h k
    · exact False.elim (nd (au.trans av.symm))
  · rintro (rfl | rfl)
    · exact fun _ _ ↦ Iff.rfl
    · exact swap_universal hu hv
end P30
