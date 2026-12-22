import OMAReductions.R_oeis_a303462_R1
import Mathlib.Tactic

/-! The decimal repunits provide an initial valid witness. At every later
stage the old infinite witness gives an admissible next digit block.
This implements the construction in the registered reduction.
Credit: @RGerhardt-Pressmind. -/
namespace RepunitPrefix
open OMA.S_oeis_a303462

private def repunit (i : ℕ) := Nat.ofDigits 10 (List.replicate (i+1) 1)

private theorem digits (i : ℕ) : Nat.digits 10 (repunit i) = List.replicate (i+1) 1 := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro l hl
    have := (List.mem_replicate.mp hl).2
    omega
  · intro hn
    simp

private theorem seed : Valid repunit := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have eq := congrArg (fun x => (Nat.digits 10 x).length) h
    simpa [digits] using eq
  · intro i
    by_contra! h
    have hz : repunit i = 0 := by omega
    have eq := digits i
    rw [hz] at eq
    simpa using congrArg List.length eq
  · intro N i hi
    have allOnes : ∀ x ∈ digitStr repunit N, x = 1 := by
      intro x hx
      obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      simpa [digits] using (List.mem_replicate.mp (by simpa [digits] using hx : x ∈ List.replicate (j+1) 1)).2
    have atPos (j : ℕ) (hj : j < (digitStr repunit N).length) :
        (digitStr repunit N).getD j 0 = 1 := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
        allOnes _ (List.getElem_mem (l:=digitStr repunit N) hj)
    exact (atPos _ hi).trans (atPos _ (by omega)).symm

private theorem extend {l : List ℕ} (h : Extendable l) : ∃ v, Extendable (l ++ [v]) := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨f l.length, f, hf, ?_⟩
  intro i hi
  by_cases lt : i < l.length
  · rw [List.getD_append _ _ _ _ lt]
    exact ha i lt
  · have eq : i = l.length := by simp at hi; omega
    subst i
    simp [List.getD_eq_getElem?_getD]

theorem solve : OMA.R_oeis_a303462_R1.H1 := by
  intro k
  induction k with
  | zero => exact ⟨repunit, seed, by simp [terms]⟩
  | succ k ih =>
    change Extendable (terms k ++ [sInf {v | Extendable (terms k ++ [v])}])
    exact Nat.sInf_mem (extend ih)
end RepunitPrefix

theorem OMA.solution : OMA.R_oeis_a303462_R1.H1 := RepunitPrefix.solve
