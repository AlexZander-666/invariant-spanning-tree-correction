import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! The indexed caterpillars of §3 and their intrinsic orientation. -/

namespace P30.Spine

open SimpleGraph
variable {k d : ℕ}

/-- Number of edges of the designated path. -/
def len (k d : ℕ) := 2 * k + 5 + d

/-- The extra index none designates the orientation marker. -/
def pos (x : Fin k → Bool) : Option (Fin k) → ℕ
  | none => 2
  | some i => 3 + 2 * i.val + (x i).toNat

theorem pos_bounds (x : Fin k → Bool) (d : ℕ) (a : Option (Fin k)) :
    2 ≤ pos x a ∧ pos x a ≤ 2 * k + 2 ∧ pos x a + 3 ≤ len k d := by
  cases a with
  | none => simp only [pos, len]; omega
  | some i => cases h : x i <;> simp [pos, h, len] <;> omega

/-- Equality of two attachment positions determines the slot, even for different words. -/
theorem pos_slot {x y : Fin k → Bool} {a b : Option (Fin k)} (h : pos x a = pos y b) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => simp only [pos] at h; omega
  | some i =>
    cases b with
    | none => simp only [pos] at h; omega
    | some j =>
      have hij : i = j := by
        apply Fin.ext
        cases hx : x i <;> cases hy : y j <;> simp [pos, hx, hy] at h <;> omega
      rw [hij]

theorem pos_injective (x : Fin k → Bool) : Function.Injective (pos x) :=
  fun _ _ h ↦ pos_slot h

theorem pos_decode {x y : Fin k → Bool} (h : Set.range (pos x) ⊆ Set.range (pos y)) :
    x = y := by
  funext i
  obtain ⟨a, ha⟩ := h ⟨some i, rfl⟩
  have := pos_slot ha
  subst a
  cases hx : x i <;> cases hy : y i <;> simp_all [pos]

theorem no_reflection (x y : Fin k → Bool) (d : ℕ) :
    ¬ ∀ a, len k d - pos x a ∈ Set.range (pos y) := by
  intro h
  obtain ⟨b, hb⟩ := h none
  have := (pos_bounds y d b).2.2
  change pos y b = len k d - 2 at hb
  omega

/-- Original path vertices on the left and added leaves on the right. -/
abbrev Vertex (k d : ℕ) := Fin (len k d + 1) ⊕ Option (Fin k)

theorem card_vertex (k d : ℕ) : Fintype.card (Vertex k d) = 3 * k + 7 + d := by
  unfold Vertex
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  unfold len
  omega

def adj (x : Fin k → Bool) : Vertex k d → Vertex k d → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr a => i.val = pos x a
  | .inr a, .inl i => i.val = pos x a
  | .inr _, .inr _ => False

/-- The block with word x and extra length d. -/
def graph (x : Fin k → Bool) (d : ℕ) : SimpleGraph (Vertex k d) where
  Adj := adj x
  symm := by
    constructor
    rintro (i | a) (j | b) <;> simp [adj, or_comm]
  loopless := by
    constructor
    rintro (i | a) <;> simp [adj]

/-- Indexing is only used for n at most len k d. -/
def sp (k d n : ℕ) : Vertex k d := .inl ⟨min n (len k d), by omega⟩

def idx : Vertex k d → ℕ
  | .inl i => i.val
  | .inr _ => 0

theorem idx_sp {n : ℕ} (h : n ≤ len k d) : idx (sp k d n) = n := min_eq_left h

theorem sp_adj {x : Fin k → Bool} {m n : ℕ} (hm : m ≤ len k d) (hn : n ≤ len k d) :
    (graph x d).Adj (sp k d m) (sp k d n) ↔ m + 1 = n ∨ n + 1 = m := by
  simp [graph, sp, adj, min_eq_left hm, min_eq_left hn]

theorem sp_leaf {x : Fin k → Bool} {n : ℕ} (hn : n ≤ len k d) (a : Option (Fin k)) :
    (graph x d).Adj (sp k d n) (.inr a) ↔ n = pos x a := by
  simp [graph, sp, adj, min_eq_left hn]

/-- A vertex with two distinct neighbours lies strictly inside the path. -/
theorem internal {x : Fin k → Bool} {v u w : Vertex k d}
    (hu : (graph x d).Adj v u) (hw : (graph x d).Adj v w) (hne : u ≠ w) :
    1 ≤ idx v ∧ idx v < len k d ∧ v = sp k d (idx v) := by
  rcases v with i | a
  · have hi := i.isLt
    refine ⟨?_, ?_, ?_⟩
    · rcases u with j | b <;> rcases w with l | c <;>
        simp only [graph, adj, idx, ne_eq, Sum.inl.injEq, Fin.ext_iff] at *
      · omega
      · have := pos_bounds x d c; omega
      · have := pos_bounds x d b; omega
      · have := pos_bounds x d b; omega
    · rcases u with j | b <;> rcases w with l | c <;>
        simp only [graph, adj, idx, ne_eq, Sum.inl.injEq, Fin.ext_iff] at *
      · omega
      · have := pos_bounds x d c; omega
      · have := pos_bounds x d b; omega
      · have := pos_bounds x d b; omega
    · simp [idx, sp, min_eq_left (show i.val ≤ len k d by omega)]
  · rcases u with j | b <;> rcases w with l | c <;> simp [graph, adj] at hu hw
    exact (hne (congrArg Sum.inl (Fin.ext (hu.trans hw.symm)))).elim

/-- All injective nearest-neighbour traversals of the interior have a single direction. -/
theorem direction {L : ℕ} (hL : 5 ≤ L) (f : ℕ → ℕ)
    (bound : ∀ i, 1 ≤ i → i < L → 1 ≤ f i ∧ f i < L)
    (step : ∀ i, 1 ≤ i → i + 1 < L → f i + 1 = f (i+1) ∨ f (i+1) + 1 = f i)
    (turn : ∀ i, 1 ≤ i → i + 2 < L → f i ≠ f (i+2)) :
    (∀ i, 1 ≤ i → i < L → f i = i) ∨ (∀ i, 1 ≤ i → i < L → f i + i = L) := by
  have seq : ∀ i, 1 ≤ i → i + 1 < L →
      (f 1 + 1 = f 2 ∧ f i + 1 = f (i+1) ∧ f 1 + i = f (i+1)) ∨
      (f 2 + 1 = f 1 ∧ f (i+1) + 1 = f i ∧ f (i+1) + i = f 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro h; have := step 1 le_rfl h; simp only [show 1 + 1 = (2 : ℕ) by rfl] at this ⊢; omega
    | succ i hi ih =>
      intro h
      have hnext := step (i+1) (by omega) h
      have hturn := turn i hi h
      rw [show i + 1 + 1 = i + 2 by rfl] at hnext ⊢
      specialize ih (by omega)
      omega
  have hfirst := bound 1 le_rfl (by omega)
  have hlast := bound (L-1) (by omega) (by omega)
  have hh := seq (L-2) (by omega) (by omega)
  rw [show L - 2 + 1 = L - 1 by omega] at hh
  rcases hh with h | h
  · left
    intro i hi hiL
    by_cases hi' : i = 1
    · subst i; omega
    have := seq (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hi] at this
    omega
  · right
    intro i hi hiL
    by_cases hi' : i = 1
    · subst i; omega
    have := seq (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hi] at this
    omega

variable {x y : Fin k → Bool}

theorem sp_val (i : Fin (len k d + 1)) : sp k d i.val = .inl i := by
  simp [sp, min_eq_left (show i.val ≤ len k d by omega)]

theorem map_internal (e : graph x d ≃g graph y d) (i : ℕ) (hi : 1 ≤ i)
    (hiL : i < len k d) :
    1 ≤ idx (e (sp k d i)) ∧ idx (e (sp k d i)) < len k d ∧
    e (sp k d i) = sp k d (idx (e (sp k d i))) := by
  have h1 : (graph x d).Adj (sp k d i) (sp k d (i-1)) :=
    (sp_adj hiL.le (by omega)).mpr (by omega)
  have h2 : (graph x d).Adj (sp k d i) (sp k d (i+1)) :=
    (sp_adj hiL.le (by omega)).mpr (by omega)
  apply internal (e.map_adj_iff.mpr h1) (e.map_adj_iff.mpr h2)
  intro heq
  have h := congrArg idx (e.injective heq)
  rw [idx_sp (by omega), idx_sp (by omega)] at h
  omega

/-- The graph isomorphism restricts to the forward or reverse path on interior vertices. -/
theorem map_direction (e : graph x d ≃g graph y d) :
    (∀ i, 1 ≤ i → i < len k d → e (sp k d i) = sp k d i) ∨
    (∀ i, 1 ≤ i → i < len k d → e (sp k d i) = sp k d (len k d - i)) := by
  let f := fun i ↦ idx (e (sp k d i))
  have hin : ∀ i, 1 ≤ i → i < len k d → 1 ≤ f i ∧ f i < len k d := by
    intro i h h'
    exact ⟨(map_internal e i h h').1, (map_internal e i h h').2.1⟩
  have he : ∀ i, 1 ≤ i → i < len k d → e (sp k d i) = sp k d (f i) :=
    fun i h h' ↦ (map_internal e i h h').2.2
  have step : ∀ i, 1 ≤ i → i + 1 < len k d → f i + 1 = f (i+1) ∨ f (i+1) + 1 = f i := by
    intro i hi hiL
    have ha : (graph x d).Adj (sp k d i) (sp k d (i+1)) :=
      (sp_adj (by omega) hiL.le).mpr (by omega)
    have hb := e.map_adj_iff.mpr ha
    rw [he i hi (by omega), he (i+1) (by omega) hiL] at hb
    exact (sp_adj (hin i hi (by omega)).2.le (hin (i+1) (by omega) hiL).2.le).mp hb
  have turn : ∀ i, 1 ≤ i → i + 2 < len k d → f i ≠ f (i+2) := by
    intro i hi hiL hf
    have hi' := he i hi (by omega)
    rw [hf, ← he (i+2) (by omega) hiL] at hi'
    have h := congrArg idx (e.injective hi')
    rw [idx_sp (by omega), idx_sp hiL.le] at h
    omega
  rcases direction (by unfold len; omega) f hin step turn with h | h
  · left
    intro i hi hiL
    rw [he i hi hiL, h i hi hiL]
  · right
    intro i hi hiL
    have := h i hi hiL
    rw [he i hi hiL, show f i = len k d - i by omega]

/-- A leaf on an interior slot with one spare vertex on either side maps to an added leaf. -/
theorem map_leaf (e : graph x d ≃g graph y d) (a : Option (Fin k)) (j : ℕ)
    (hj : 2 ≤ j) (hjL : j + 2 ≤ len k d) (he : e (sp k d (pos x a)) = sp k d j) :
    ∃ b, e (.inr a) = .inr b ∧ pos y b = j := by
  have hx := pos_bounds x d a
  have ha : (graph x d).Adj (sp k d (pos x a)) (.inr a) :=
    (sp_leaf (by omega) a).mpr rfl
  have hb := e.map_adj_iff.mpr ha
  rw [he] at hb
  rcases hv : e (.inr a) with i | b
  · rw [hv, ← sp_val i, sp_adj (by omega) (by omega)] at hb
    have h := (map_internal e.symm i.val (by omega) (by omega)).1
    rw [sp_val, ← hv, e.symm_apply_apply] at h
    exact absurd h (by simp [idx])
  · rw [hv, sp_leaf (by omega)] at hb
    exact ⟨b, rfl, hb.symm⟩

/-- The marker at position 2 rules out reversal for every pair of words. -/
theorem map_forward (e : graph x d ≃g graph y d) :
    ∀ i, 1 ≤ i → i < len k d → e (sp k d i) = sp k d i := by
  rcases map_direction e with h | h
  · exact h
  exfalso
  apply no_reflection x y d
  intro a
  have ha := pos_bounds x d a
  obtain ⟨b, _, hb⟩ := map_leaf e a (len k d - pos x a) (by omega) (by omega)
    (h (pos x a) (by omega) (by omega))
  exact ⟨b, hb⟩

/-- Isomorphic blocks of the same order have identical binary words. -/
theorem decode_iso (e : graph x d ≃g graph y d) : x = y := by
  apply pos_decode
  rintro _ ⟨a, rfl⟩
  have ha := pos_bounds x d a
  obtain ⟨b, _, hb⟩ := map_leaf e a (pos x a) ha.1 (by omega)
    (map_forward e _ (by omega) (by omega))
  exact ⟨b, hb⟩

/-- Every isomorphism of blocks with equal lengths fixes every vertex. -/
theorem fixed (e : graph x d ≃g graph y d) (v : Vertex k d) : e v = v := by
  rcases v with i | a
  · by_cases hin : 1 ≤ i.val ∧ i.val < len k d
    · rw [← sp_val i]
      exact map_forward e _ hin.1 hin.2
    have hL : 5 ≤ len k d := by unfold len; omega
    let j := if i.val = 0 then 1 else len k d - 1
    have hj : j = 1 ∨ j = len k d - 1 := by unfold j; split <;> simp
    have hij : j + 1 = i.val ∨ i.val + 1 = j := by unfold j; split <;> omega
    have ha : (graph x d).Adj (sp k d j) (.inl i) := by
      rw [← sp_val i, sp_adj (by omega) (by omega)]
      exact hij
    have hb := e.map_adj_iff.mpr ha
    rw [map_forward e j (by omega) (by omega)] at hb
    rcases hv : e (.inl i) with l | b
    · rw [hv, ← sp_val l, sp_adj (by omega) (by omega)] at hb
      have hnot : ¬ (1 ≤ l.val ∧ l.val < len k d) := by
        rintro ⟨hl, hl'⟩
        have hlfix := map_forward e l.val hl hl'
        rw [sp_val] at hlfix
        have := Sum.inl.inj (e.injective (hv.trans hlfix.symm))
        exact hin (this.symm ▸ And.intro hl hl')
      have : l = i := Fin.ext (by omega)
      rw [this]
    · rw [hv, sp_leaf (by omega)] at hb
      have := pos_bounds y d b
      omega
  · have ha := pos_bounds x d a
    obtain ⟨b, he, hb⟩ := map_leaf e a (pos x a) ha.1 (by omega)
      (map_forward e _ (by omega) (by omega))
    rw [he, pos_slot hb]

theorem rigid (e : graph x d ≃g graph x d) : e = Iso.refl := by
  apply DFunLike.ext
  intro v
  exact fixed e v

/-- Different extensions are detected by vertex count before decoding the word. -/
theorem classify {d' : ℕ} (e : graph x d ≃g graph y d') : d = d' ∧ x = y := by
  have h := e.card_eq
  rw [card_vertex, card_vertex] at h
  have hd : d = d' := by omega
  subst d'
  exact ⟨rfl, decode_iso e⟩

/-- Every vertex is accessible by following the original path, then at most one pendant edge. -/
theorem reachable (x : Fin k → Bool) (v : Vertex k d) :
    (graph x d).Reachable (sp k d 0) v := by
  have path : ∀ n, n ≤ len k d → (graph x d).Reachable (sp k d 0) (sp k d n) := by
    intro n hn
    induction n with
    | zero => exact Reachable.refl _
    | succ n ih =>
      have ha : (graph x d).Adj (sp k d n) (sp k d (n+1)) :=
        (sp_adj (by omega) hn).mpr (by omega)
      exact (ih (by omega)).trans ha.reachable
  rcases v with i | a
  · rw [← sp_val i]
    exact path i.val (by omega)
  · have h := pos_bounds x d a
    have ha : (graph x d).Adj (sp k d (pos x a)) (.inr a) :=
      (sp_leaf (by omega) a).mpr rfl
    exact (path _ (by omega)).trans ha.reachable

theorem connected (x : Fin k → Bool) (d : ℕ) : (graph x d).Connected := by
  have : Nonempty (Vertex k d) := ⟨sp k d 0⟩
  exact ⟨fun u v ↦ (reachable x u).symm.trans (reachable x v)⟩

/-- Each path step and each pendant edge supplies one index for the edge set. -/
def edge (x : Fin k → Bool) (d : ℕ) : Fin (len k d) ⊕ Option (Fin k) → (graph x d).edgeSet
  | .inl i => ⟨s(sp k d i.val, sp k d (i.val + 1)),
      (mem_edgeSet _).mpr ((sp_adj (by omega) (by omega)).mpr (by omega))⟩
  | .inr a => ⟨s(sp k d (pos x a), .inr a),
      (mem_edgeSet _).mpr ((sp_leaf (by have := pos_bounds x d a; omega) a).mpr rfl)⟩

theorem edge_surjective (x : Fin k → Bool) (d : ℕ) : Function.Surjective (edge x d) := by
  rintro ⟨s, hs⟩
  induction s using Sym2.inductionOn with
  | _ v w =>
    rw [mem_edgeSet] at hs
    rcases v with i | a <;> rcases w with j | b <;> simp only [graph, adj] at hs
    · rcases hs with h | h
      · refine ⟨.inl ⟨i.val, by omega⟩, Subtype.ext ?_⟩
        change s(sp k d i.val, sp k d (i.val + 1)) = s(.inl i, .inl j)
        rw [h, sp_val, sp_val]
      · refine ⟨.inl ⟨j.val, by omega⟩, Subtype.ext ?_⟩
        change s(sp k d j.val, sp k d (j.val + 1)) = s(.inl i, .inl j)
        rw [h, sp_val, sp_val, Sym2.eq_swap]
    · refine ⟨.inr b, Subtype.ext ?_⟩
      change s(sp k d (pos x b), .inr b) = s(.inl i, .inr b)
      rw [← hs, sp_val]
    · refine ⟨.inr a, Subtype.ext ?_⟩
      change s(sp k d (pos x a), .inr a) = s(.inr a, .inl j)
      rw [← hs, sp_val, Sym2.eq_swap]

/-- The connected graph has at most one fewer edge than vertices, so is a tree. -/
theorem tree (x : Fin k → Bool) (d : ℕ) : (graph x d).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected x d,
    le_antisymm ?_ (connected x d).card_vert_le_card_edgeSet_add_one⟩
  have hc := Nat.card_le_card_of_surjective (edge x d) (edge_surjective x d)
  rw [Nat.card_eq_fintype_card (α := Fin (len k d) ⊕ Option (Fin k)), Fintype.card_sum,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hc
  rw [Nat.card_eq_fintype_card (α := Vertex k d), card_vertex]
  unfold len at hc
  omega

theorem edge_count (x : Fin k → Bool) (d : ℕ) :
    Nat.card (graph x d).edgeSet = 3 * k + 7 + d - 1 := by
  have h := (isTree_iff_connected_and_card.mp (tree x d)).2
  rw [Nat.card_eq_fintype_card (α := Vertex k d), card_vertex] at h
  omega

theorem no_isolates (x : Fin k → Bool) (v : Vertex k d) : ∃ w, (graph x d).Adj v w := by
  have : Nontrivial (Vertex k d) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_vertex]
    omega)
  exact (connected x d).preconnected.exists_adj_of_nontrivial v

/-- Each neighbour is the preceding or following path vertex, or the unique extra leaf. -/
theorem neighbors (x : Fin k → Bool) (v : Vertex k d) :
    ∃ u w z, ∀ t, (graph x d).Adj v t → t = u ∨ t = w ∨ t = z := by
  rcases v with i | a
  · have existsSlot : ∃ b, ∀ c, pos x c = i.val → c = b := by
      by_cases h : ∃ b, pos x b = i.val
      · obtain ⟨b, hb⟩ := h
        exact ⟨b, fun c hc ↦ pos_slot (hc.trans hb.symm)⟩
      · exact ⟨none, fun c hc ↦ (h ⟨c, hc⟩).elim⟩
    obtain ⟨b, hb⟩ := existsSlot
    refine ⟨sp k d (i.val - 1), sp k d (i.val + 1), .inr b, ?_⟩
    rintro (j | c) h
    · change i.val + 1 = j.val ∨ j.val + 1 = i.val at h
      rcases h with h | h
      · right; left; rw [h, sp_val]
      · left; rw [show i.val - 1 = j.val by omega, sp_val]
    · change i.val = pos x c at h
      exact Or.inr (Or.inr (congrArg Sum.inr (hb c h.symm)))
  · refine ⟨sp k d (pos x a), .inr a, .inr a, ?_⟩
    rintro (j | c) h
    · change j.val = pos x a at h
      left; rw [← h, sp_val]
    · exact False.elim h

theorem degree_bounds (x : Fin k → Bool) (v : Vertex k d) [Fintype ((graph x d).neighborSet v)] :
    1 ≤ (graph x d).degree v ∧ (graph x d).degree v ≤ 3 := by
  classical
  refine ⟨((graph x d).degree_pos_iff_exists_adj v).mpr (no_isolates x v), ?_⟩
  obtain ⟨u, w, z, hw⟩ := neighbors x v
  rw [← card_neighborFinset_eq_degree]
  have hsub : (graph x d).neighborFinset v ⊆ ({u, w, z} : Finset (Vertex k d)) := by
    intro t ht
    simpa using hw t (((graph x d).mem_neighborFinset v t).mp ht)
  apply (Finset.card_le_card hsub).trans
  have h1 := Finset.card_insert_le u ({w, z} : Finset (Vertex k d))
  have h2 := Finset.card_insert_le w ({z} : Finset (Vertex k d))
  rw [Finset.card_singleton] at h2
  exact h1.trans (Nat.succ_le_succ h2)

/-- At the orientation marker, the upper degree bound is attained. -/
theorem marker_degree (x : Fin k → Bool) (d : ℕ)
    [Fintype ((graph x d).neighborSet (sp k d 2))] : (graph x d).degree (sp k d 2) = 3 := by
  classical
  have hL : 5 ≤ len k d := by unfold len; omega
  apply le_antisymm (degree_bounds x _).2
  rw [← card_neighborFinset_eq_degree]
  let s : Finset (Vertex k d) := {sp k d 1, sp k d 3, .inr none}
  have h13 : sp k d 1 ≠ sp k d 3 := by
    intro h
    have hh := congrArg idx h
    rw [idx_sp (by omega), idx_sp (by omega)] at hh
    omega
  have hc : s.card = 3 := by
    have h1 : sp k d 1 ≠ .inr none := by simp [sp]
    have h3 : sp k d 3 ≠ .inr none := by simp [sp]
    simp [s, h13, h1, h3]
  rw [← hc]
  apply Finset.card_le_card
  intro t ht
  rw [mem_neighborFinset]
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact (sp_adj (by omega) (by omega)).mpr (by omega)
  · exact (sp_adj (by omega) (by omega)).mpr (by omega)
  · exact (sp_leaf (by omega) none).mpr rfl

end P30.Spine
