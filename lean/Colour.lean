import Build

namespace P30
open SimpleGraph
open scoped Classical
noncomputable section

variable {N : ℕ} {u v : Fin (N+2)} {G : SimpleGraph (Fin (N+2))}

def colour (G : SimpleGraph (Fin (N+2))) (e : Fin N ≃ oldSet u v) (i : Fin N) : Bool :=
  decide (G.Adj u (e i).val)

def missingOld (G : SimpleGraph (Fin (N+2))) (e : Fin N ≃ oldSet u v) :=
  ((G.induce (oldSet u v)).comap e)ᶜ

theorem rigid_colour (hg : ∀ p, Preserves G p ↔ p = 1 ∨ p = Equiv.swap u v)
    (e : Fin N ≃ oldSet u v) (p : Equiv.Perm (Fin N))
    (hp : Preserves (missingOld G e) p)
    (hc : ∀ i, colour G e (p i) = colour G e i) (i : Fin N) : p i = i := by
  have sw := (hg _).mpr (.inr rfl)
  let q : Equiv.Perm (Fin (N+2)) := p.extendDomain e
  have qu : q u = u := p.extendDomain_apply_not_subtype e fun h ↦ h.1 rfl
  have qv : q v = v := p.extendDomain_apply_not_subtype e fun h ↦ h.2 rfl
  have qe (j : Fin N) : q (e j).val = (e (p j)).val := p.extendDomain_apply_image e j
  have casesOld (x : Fin (N+2)) : x = u ∨ x = v ∨ ∃ j, x = (e j).val := by
    by_cases h : x = u
    · exact .inl h
    by_cases k : x = v
    · exact .inr (.inl k)
    obtain ⟨j,hj⟩ := e.surjective ⟨x,h,k⟩
    exact .inr (.inr ⟨j,(congrArg Subtype.val hj).symm⟩)
  have rowU (j : Fin N) : G.Adj u (e (p j)).val ↔ G.Adj u (e j).val := by
    simpa [colour] using hc j
  have rowV (j : Fin N) : G.Adj v (e (p j)).val ↔ G.Adj v (e j).val :=
    (swap_row sw (e (p j)).property.1 (e (p j)).property.2).trans
      ((rowU j).trans (swap_row sw (e j).property.1 (e j).property.2).symm)
  have inside (j k : Fin N) :
      G.Adj (e (p j)).val (e (p k)).val ↔ G.Adj (e j).val (e k).val := by
    have a := hp j k
    by_cases h : j = k
    · subst k; simp
    unfold missingOld at a
    rw [compl_adj, compl_adj, and_iff_right (p.injective.ne h), and_iff_right h,
      not_iff_not] at a
    exact a
  have extend : Preserves G q := by
    intro x y
    rcases casesOld x with rfl | rfl | ⟨j,rfl⟩ <;>
      rcases casesOld y with rfl | rfl | ⟨k,rfl⟩ <;> simp only [qu, qv, qe]
    · exact rowU k
    · exact rowV k
    · exact (G.adj_comm _ _).trans ((rowU j).trans (G.adj_comm _ _))
    · exact (G.adj_comm _ _).trans ((rowV j).trans (G.adj_comm _ _))
    · exact inside j k
  apply e.injective
  apply Subtype.ext
  rw [← qe]
  rcases (hg q).mp extend with h | h
  · rw [h]; rfl
  · rw [h, Equiv.swap_apply_of_ne_of_ne (e i).property.1 (e i).property.2]
end
end P30
