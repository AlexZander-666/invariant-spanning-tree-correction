import Forest
/-! The actual digits, indexing and padding of the forest in G29 §4. -/
namespace P30.G29
open SimpleGraph Spine Forest
open scoped Classical

/-- Retain the discarded quotient until the final bit has been read. -/
theorem bit_split (n k : ℕ) :
    (∑ i : Fin k, (n.testBit i.val).toNat * 2 ^ i.val) + n / 2 ^ k * 2 ^ k = n :=
  Nat.rec (motive := fun t ↦
    (∑ i : Fin t, (n.testBit i.val).toNat * 2 ^ i.val) + n / 2 ^ t * 2 ^ t = n)
    (by simp) (fun t ih ↦
      calc
        _ = (∑ i : Fin t, (n.testBit i.val).toNat * 2 ^ i.val) +
            ((n / 2 ^ t % 2 + 2 * (n / 2 ^ t / 2)) * 2 ^ t) := by
              rw [Fin.sum_univ_castSucc, Nat.div_div_eq_div_mul, pow_succ,
                add_assoc, add_mul, mul_assoc, mul_comm 2 (_ * _), mul_assoc,
                Nat.toNat_testBit]
              rfl
        _ = n := (congrArg (fun a ↦ (∑ i : Fin t, (n.testBit i.val).toNat * 2 ^ i.val)
          + a * 2 ^ t) (Nat.mod_add_div (n / 2 ^ t) 2)).trans ih) k

variable {N k b q r : ℕ}

def readWord (x : Fin k → Bool) := ∑ i, (x i).toNat * 2 ^ i.val

theorem read_bits {n : ℕ} (hn : n < 2 ^ k) :
    readWord (fun i : Fin k ↦ n.testBit i.val) = n := by
  simpa only [readWord, Nat.div_eq_of_lt hn, zero_mul, add_zero] using bit_split n k

/-- The order of coordinates is fixed, starting at the units bit. -/
def words (h : BlockBounds N k b q r) : Fin q ↪ (Fin k → Bool) where
  toFun j i := j.val.testBit i.val
  inj' := fun {i j} he ↦ Fin.ext <|
    (read_bits (i.isLt.trans h.hqPow)).symm.trans
      ((congrArg readWord he).trans (read_bits (j.isLt.trans h.hqPow)))

def lastIndex (h : BlockBounds N k b q r) : Fin q :=
  ⟨q - 1, Nat.sub_lt (lt_of_lt_of_le (by decide) h.hq) (by decide)⟩

theorem expansion (h : BlockBounds N k b q r) (j : Fin q) :
    (∑ i : Fin k, (words h j i).toNat * 2 ^ i.val) = j.val :=
  read_bits (j.isLt.trans h.hqPow)

def piece (h : BlockBounds N k b q r) (j : Fin q) :=
  graph (words h j) (extra (lastIndex h) r j)

def prescribed (h : BlockBounds N k b q r) := disj (piece h)

theorem piece_order (h : BlockBounds N k b q r) (j : Fin q) :
    Fintype.card (Vertex k (extra (lastIndex h) r j)) =
      b + if j.val = q - 1 then r else 0 := by
  simp only [card_vertex, h.hb, extra, ← Fin.val_inj, lastIndex]

/-- Recovery also works when the tail vanishes. -/
theorem piece_unique (h : BlockBounds N k b q r) {i j : Fin q}
    (f : piece h i ≃g piece h j) : i = j :=
  (words h).injective (classify f).2

theorem exact_forest (h : BlockBounds N k b q r) : Good (prescribed h) N q :=
  assembly h (words h) (lastIndex h)

/-- Lemma on reading a component, also valid for the empty word. -/
theorem word_lemma (x : Fin k → Bool) (d : ℕ) :
    (graph x d).IsTree ∧ Fintype.card (Vertex k d) = 3*k+7+d ∧
    (graph x d).maxDegree = 3 ∧
    (∀ f : graph x d ≃g graph x d, f = Iso.refl) ∧
    (∀ (y : Fin k → Bool) (d' : ℕ), (graph x d ≃g graph y d') → x = y ∧ d = d') :=
  ⟨tree x d, card_vertex k d,
    le_antisymm ((graph x d).maxDegree_le_of_forall_degree_le 3 fun v ↦ (degree_bounds x v).2)
      ((marker_degree x d).ge.trans ((graph x d).degree_le_maxDegree _)),
    fun f ↦ rigid f, fun _ _ f ↦ (classify f).symm⟩

theorem fin_copy (h : BlockBounds N k b q r) :
    ∃ F : SimpleGraph (Fin N), Nonempty (prescribed h ≃g F) ∧ Good F N q :=
  let e := Fintype.equivFinOfCardEq
    ((Nat.card_eq_fintype_card.symm).trans (exact_forest h).order)
  ⟨_, ⟨Iso.map e (prescribed h)⟩, (exact_forest h).transfer (Iso.map e _)⟩

end P30.G29
