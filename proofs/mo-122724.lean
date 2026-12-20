import OMAStatements.S_mo_122724
import Mathlib

-- Problem: mo-122724
-- Upstream: https://mathoverflow.net/questions/122724
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_122724
namespace OMA.Aux_mo_122724

lemma asSum (f : ℕ → ℤ) (n : ℕ) :
    sumUpTo f n = ∑ j ∈ Finset.range (n+1), f j := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n+1)]

lemma reflectSign {d j : ℕ} (h : j ≤ 2*d) :
    signPow (2*d-j) = signPow j := by
  unfold signPow
  rw [show (2*d-j)%2 = j%2 by omega]

lemma signs (j : ℕ) : signPow j = 1 ∨ signPow j = -1 := by
  unfold signPow
  split <;> simp

end OMA.Aux_mo_122724
open OMA.Aux_mo_122724

theorem OMA.solution : type_of% @OMA.S_mo_122724.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro d p m
    by_cases h : m ≤ 2*d
    · rcases signs m with e | e <;>
        simp [actS, actConj, h, Nat.sub_sub_self h, reflectSign h, e]
    · rcases signs m with e | e <;> simp [actS, actConj, h, e]
  · intro d p m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold evenPart oddPart
      omega
    · rcases signs m with e | e <;> simp [actConj, evenPart, e]
    · rcases signs m with e | e <;> simp [actConj, oddPart, e]
    · intro h
      simp [evenPart, actConj, signPow, h]
    · intro h
      simp [oddPart, actConj, signPow, h]
    · intro hp
      have hm := hp m
      by_cases h : m ≤ 2*d
      · rcases signs m with e | e <;>
          simp [evenPart, oddPart, actConj, actS, h, reflectSign h, e] at hm ⊢ <;> omega
      · simp [actS, h] at hm
        simp [actS, h, evenPart, oddPart, actConj, hm]
  · intro d p q
    simp only [periodPairing, asSum]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_range_reflect (fun j => signPow j * p j * q (2*d-j))]
      apply Finset.sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self h, reflectSign h]
      ring
    · rw [← Finset.sum_range_reflect (fun j => signPow j * p j * q (2*d-j))]
      apply Finset.sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases signs j with e | e <;>
        simp [actS, h, Nat.sub_sub_self h, reflectSign h, e]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases signs j with e | e <;> simp [actConj, reflectSign h, e]
    · intro hp hq
      apply Finset.sum_eq_zero
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have a := hp j
      have b := hq (2*d-j)
      rcases signs j with e | e
      · simp [actConj, reflectSign h, e] at b
        rw [show q (2*d-j) = 0 by omega, mul_zero]
      · simp [actConj, e] at a
        simp [show p j = 0 by omega]
  · intro w x y p q
    simp only [periodPairing, asSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro d p
    have h : d ≤ 2*d := by omega
    constructor <;> intro e <;>
      simp [actS, h, show 2*d-d = d by omega, signPow, e]
