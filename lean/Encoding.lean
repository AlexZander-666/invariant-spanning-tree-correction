import Cut
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Codes for ordered rooted two-coloured trees and the component estimate in §2. -/

namespace P30

/-- A list of rooted ordered trees. Each nonempty node has a colour, a forest of
children and a forest of subsequent siblings. -/
inductive PlaneForest where
  | nil
  | cons (colour : Bool) (children siblings : PlaneForest)

namespace PlaneForest

def size : PlaneForest → ℕ
  | nil => 0
  | cons _ f g => f.size + g.size + 1

/-- A downward step carries the colour of the new vertex. A return has one bit. -/
def bits : PlaneForest → List Bool
  | nil => []
  | cons c f g => true :: c :: (f.bits ++ false :: g.bits)

theorem bits_length (f : PlaneForest) : f.bits.length = 3 * f.size := by
  induction f with
  | nil => rfl
  | cons c f g hf hg =>
    simp only [bits, List.length_cons, List.length_append, hf, hg, size]
    omega

/-- Read down to and including the first return to the parent of this forest. -/
def read : ℕ → List Bool → Option (PlaneForest × List Bool)
  | 0, _ => none
  | _ + 1, false :: tail => some (nil, tail)
  | k + 1, true :: c :: tail => do
    let (f, r) ← read k tail
    let (g, s) ← read k r
    return (cons c f g, s)
  | _ + 1, _ => none

theorem read_bits (f : PlaneForest) (tail : List Bool) (k : ℕ) (hk : f.size < k) :
    read k (f.bits ++ false :: tail) = some (f, tail) := by
  induction f generalizing k tail with
  | nil =>
    cases k with
    | zero => omega
    | succ k => rfl
  | cons c f g hf hg =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [size] at hk
      simp [bits, read, List.append_assoc, hf _ k (by omega), hg _ k (by omega)]

end PlaneForest

structure PlaneTree where
  colour : Bool
  children : PlaneForest

namespace PlaneTree

def size (T : PlaneTree) : ℕ := T.children.size + 1

def bits (T : PlaneTree) : List Bool := T.colour :: T.children.bits

theorem bits_length (T : PlaneTree) : T.bits.length = 3 * (T.size - 1) + 1 := by
  simp [bits, size, PlaneForest.bits_length]

/-- Supply a sentinel return bit after the root's last child. -/
def decode : List Bool → Option PlaneTree
  | [] => none
  | c :: rest =>
    match PlaneForest.read (rest.length + 1) (rest ++ [false]) with
    | some (f, []) => some ⟨c, f⟩
    | _ => none

theorem decode_bits (T : PlaneTree) : decode T.bits = some T := by
  obtain ⟨c, f⟩ := T
  have hk : f.size < f.bits.length + 1 := by rw [PlaneForest.bits_length]; omega
  simp only [bits, decode, PlaneForest.read_bits f [] _ hk]

theorem bits_injective : Function.Injective bits := by
  intro x y h
  exact Option.some.inj (by rw [← decode_bits x, ← decode_bits y, h])

end PlaneTree

/-- At size k + 1 the root colour and k descent/colour/return triples use 3k + 1 bits. -/
abbrev ShortCode (t : ℕ) := Σ k : Fin t, Fin (3 * k.val + 1) → Bool

theorem shortCode_card (t : ℕ) : 7 * Fintype.card (ShortCode t) + 2 = 2 * 8 ^ t := by
  simp only [ShortCode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ (8 : ℕ), pow_succ (2 : ℕ), pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]
    omega

theorem shortCode_card_lt (t : ℕ) : Fintype.card (ShortCode t) < 8 ^ t := by
  have h := shortCode_card t
  omega

/-- Put a list with the required length into the corresponding finite code space. -/
def packCode {t : ℕ} (k : Fin t) (b : List Bool) (h : b.length = 3 * k.val + 1) :
    ShortCode t :=
  ⟨k, fun j ↦ b[j.val]'(h.symm ▸ j.isLt)⟩

theorem unpack_packCode {t : ℕ} (k : Fin t) (b : List Bool)
    (h : b.length = 3 * k.val + 1) : List.ofFn (packCode k b h).2 = b := by
  apply List.ext_getElem
  · simp [packCode, h]
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    rfl

section Components

variable {ι : Type*} [Fintype ι]

/-- Count the small components using only the prescribed code lengths and uniqueness. -/
theorem small_card_lt (t : ℕ) (sz : ι → ℕ) (code : ι → List Bool)
    (hpos : ∀ i, 0 < sz i) (hlen : ∀ i, (code i).length = 3 * (sz i - 1) + 1)
    (hinj : Function.Injective code) :
    Fintype.card {i // sz i ≤ t} < 8 ^ t := by
  let enc : {i // sz i ≤ t} → ShortCode t := fun i ↦
    packCode ⟨sz i.val - 1, by have := i.property; have := hpos i.val; omega⟩
      (code i.val) (hlen i.val)
  have recover (i : {i // sz i ≤ t}) : List.ofFn (enc i).2 = code i.val :=
    unpack_packCode _ _ _
  have hi : Function.Injective enc := by
    intro i j h
    apply Subtype.ext
    apply hinj
    rw [← recover i, ← recover j, h]
  exact lt_of_le_of_lt (Fintype.card_le_of_injective enc hi) (shortCode_card_lt t)

/-- Component sizes control the total count independently of the encoding. -/
theorem component_card_le {N : ℕ} (sz : ι → ℕ) (hpos : ∀ i, 0 < sz i)
    (hsum : ∑ i, sz i ≤ N) : Fintype.card ι ≤ N := by
  calc
    _ = ∑ _i : ι, (1 : ℕ) := by simp
    _ ≤ ∑ i, sz i := Finset.sum_le_sum fun i _ ↦ hpos i
    _ ≤ N := hsum

/-- Every component larger than the cutoff consumes at least t + 1 vertices. -/
theorem large_card_le {N : ℕ} (t : ℕ) (sz : ι → ℕ) (hsum : ∑ i, sz i ≤ N) :
    Fintype.card {i // ¬ sz i ≤ t} * (t + 1) ≤ N := by
  have hall := Fintype.sum_subtype_add_sum_subtype (fun i ↦ sz i ≤ t) sz
  calc
    _ = ∑ _i : {i // ¬ sz i ≤ t}, (t + 1) := by simp
    _ ≤ ∑ i : {i // ¬ sz i ≤ t}, sz i.val :=
      Finset.sum_le_sum fun i _ ↦ Nat.lt_of_not_ge i.property
    _ ≤ N := by omega

/-- Split the finite component family at an arbitrary nonnegative cutoff. -/
theorem encoded_card_le {N : ℕ} (t : ℕ) (sz : ι → ℕ) (code : ι → List Bool)
    (hpos : ∀ i, 0 < sz i) (hlen : ∀ i, (code i).length = 3 * (sz i - 1) + 1)
    (hinj : Function.Injective code) (hsum : ∑ i, sz i ≤ N) :
    (Fintype.card ι : ℝ) ≤ (8 : ℝ) ^ t + N / ((t : ℝ) + 1) := by
  have hsplit : Fintype.card {i // sz i ≤ t} + Fintype.card {i // ¬ sz i ≤ t} =
      Fintype.card ι := by
    simpa using Fintype.sum_subtype_add_sum_subtype (fun i ↦ sz i ≤ t) (fun _ ↦ (1 : ℕ))
  rw [← hsplit, Nat.cast_add]
  apply add_le_add
  · exact_mod_cast (small_card_lt t sz code hpos hlen hinj).le
  · apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast large_card_le t sz hsum

/-- Counting interface for arbitrary distinct fixed-length codes. -/
theorem encoded_count {N : ℕ} (hN : 512 ≤ N) (sz : ι → ℕ) (code : ι → List Bool)
    (hpos : ∀ i, 0 < sz i) (hlen : ∀ i, (code i).length = 3 * (sz i - 1) + 1)
    (hinj : Function.Injective code) (hsum : ∑ i, sz i ≤ N) :
    (Fintype.card ι : ℝ) ≤ √(N : ℝ) + 6 * Real.log 2 * N / Real.log N :=
  upperCut_count hN (encoded_card_le (upperCut N) sz code hpos hlen hinj hsum)

/-- Use ordered rooted representatives instead of postulating uniqueness of their bit strings. -/
theorem planeTree_count {N : ℕ} (hN : 512 ≤ N) (T : ι → PlaneTree)
    (hinj : Function.Injective T) (hsum : ∑ i, (T i).size ≤ N) :
    (Fintype.card ι : ℝ) ≤ √(N : ℝ) + 6 * Real.log 2 * N / Real.log N :=
  encoded_count hN (fun i ↦ (T i).size) (PlaneTree.bits ∘ T)
    (fun _ ↦ Nat.succ_pos _) (fun i ↦ (T i).bits_length) (PlaneTree.bits_injective.comp hinj) hsum

end Components

end P30
