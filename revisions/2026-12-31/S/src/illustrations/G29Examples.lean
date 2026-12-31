import G29Graph
/-! Only the component data displayed in the figures and rounding table.
These facts are downstream of the uniform proof. -/
namespace P30.G29
open Spine

def digits {k : ℕ} (x : Fin k → Bool) := List.ofFn fun i ↦ (x i).toNat

def sites {k : ℕ} (x : Fin k → Bool) :=
  pos x none :: List.ofFn fun i ↦ pos x (some i)

def finalData (N : ℕ) (h : 512 ≤ N) :=
  let hb := blockBounds N h
  let k := Nat.log 2 N
  let b := 3*k+7
  let q := N / b
  let r := N % b
  let x := words hb (lastIndex hb)
  (k, b, q, r, digits x, b+r, len k r, sites x)

theorem first_figure :
    len 1 1 = 8 ∧ sites (fun _ : Fin 1 ↦ false) = [2,3] := by decide

theorem last_figure :
    finalData 512 (by decide) =
      (9,34,15,2,[0,1,1,1,0,0,0,0,0],36,25,[2,3,6,8,10,11,13,15,17,19]) := rfl

theorem zero_tail :
    finalData 544 (by decide) =
      (9,34,16,0,[1,1,1,1,0,0,0,0,0],34,23,[2,4,6,8,10,11,13,15,17,19]) := rfl

theorem one_tail :
    finalData 545 (by decide) =
      (9,34,16,1,[1,1,1,1,0,0,0,0,0],35,24,[2,4,6,8,10,11,13,15,17,19]) := rfl

noncomputable def tableEntry (N : ℕ) : ℝ :=
  (2 * ((N / (3 * Nat.log 2 N + 7) : ℕ) : ℝ) - 12) / N

theorem table_bound (N : ℕ) (h : 512 ≤ N) :
    ∃ (G : SimpleGraph (Fin (N+2))) (u v : Fin (N+2)) (e : Fin N ≃ oldSet u v),
      Eligible G ∧ Nonempty (prescribed (blockBounds N h) ≃g missingOld G e) ∧
      0 < ratio G ∧ tableEntry N ≤ Real.log (ratio G) + 2 := by
  obtain ⟨G,u,v,e,_,elig,_,_,_,iso,_,_,pos,low,_⟩ := prescribed_lower N h
  exact ⟨G,u,v,e,elig,iso,pos,low⟩

theorem table_values :
    tableEntry 512 = 9/256 ∧ tableEntry 544 = 5/136 ∧ tableEntry 545 = 4/109 := by
  change (2 * ((15 : ℕ) : ℝ) - 12) / (512 : ℕ) = 9/256 ∧
    (2 * ((16 : ℕ) : ℝ) - 12) / (544 : ℕ) = 5/136 ∧
    (2 * ((16 : ℕ) : ℝ) - 12) / (545 : ℕ) = 4/109
  norm_num

end P30.G29
