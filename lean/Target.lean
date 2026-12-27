import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The graph variable always refers to the ambient graph, including in the
automorphism quantifier. Trees are counted as labelled spanning subgraphs. -/
open SimpleGraph
open scoped Classical
noncomputable section
namespace P30
variable {n : ℕ}

def Preserves (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, G.Adj (p i) (p j) ↔ G.Adj i j

def Eligible (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∃ p, Preserves G p ∧ ∃ i, p i ≠ i

def FixedTree (G T : SimpleGraph (Fin n)) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ p, Preserves G p → Preserves T p

def count (G : SimpleGraph (Fin n)) : ℕ := Nat.card {T // FixedTree G T}

def domain (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  letI := Fintype.ofFinite (SimpleGraph (Fin n))
  Finset.univ.filter Eligible

def M (n : ℕ) : ℕ := (domain n).sup count

theorem mem_domain {G : SimpleGraph (Fin n)} : G ∈ domain n ↔ Eligible G := by
  simp [domain]

theorem nonempty_domain (hn : 2 ≤ n) : (domain n).Nonempty := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : j ≠ i := by simp [i, j, Fin.ext_iff]
  let _ : Nonempty (Fin n) := ⟨i⟩
  refine ⟨⊤, mem_domain.mpr ⟨connected_top, Equiv.swap i j, ?_, i, ?_⟩⟩
  · intro x y
    simp only [top_adj, ne_eq, Equiv.apply_eq_iff_eq]
  · simpa using hne

theorem count_le_M {G : SimpleGraph (Fin n)} (h : Eligible G) : count G ≤ M n :=
  Finset.le_sup (f := count) (mem_domain.mpr h)

theorem attained (hn : 2 ≤ n) : ∃ G : SimpleGraph (Fin n), Eligible G ∧ M n = count G := by
  obtain ⟨G, h, eq⟩ := Finset.exists_mem_eq_sup _ (nonempty_domain hn) count
  exact ⟨G, mem_domain.mp h, eq⟩

def gap (N : ℕ) : ℝ := (M (N+2) : ℝ) / (N : ℝ) ^ (N-1) - Real.exp (-2)

def Explicit : Prop := ∀ N : ℕ, 512 ≤ N →
  Real.exp (-2) / (8 * Real.log N) ≤ gap N ∧ gap N ≤ 14 / Real.log N

def Question : Prop := ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → c / Real.log N ≤ gap N ∧ gap N ≤ C / Real.log N

theorem answer_of_explicit (h : Explicit) : Question := by
  refine ⟨Real.exp (-2) / 8, 14, div_pos (Real.exp_pos _) (by norm_num), ?_, 512,
    by norm_num, fun N hN ↦ ?_⟩
  · have hu : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mpr (hu.trans (by norm_num))
  · rw [div_div]
    exact h N hN
end P30
