import OMAStatements.S_mo_221885
import Mathlib

namespace OMA.P_mo_221885
open OMA.S_mo_221885

theorem L (n : Nat) (c d : Int) :
    natSumInt n (fun k => if (2 * k : Int) - c = d then 1 else 0) =
      if 0 ≤ d + c ∧ d + c < 2 * n ∧ (d + c) % 2 = 0 then 1 else 0 := by
  induction n with
  | zero => simp [natSumInt]; omega
  | succ n ih =>
    simp only [natSumInt, ih]
    split_ifs <;> omega

theorem K (M : Nat) (d : Int) : kauffmanSOCoeff M d =
    (if d = 0 then 1 else 0) +
      (if 0 ≤ d + ((M - 2 : Nat) : Int) ∧ d + ((M - 2 : Nat) : Int) < 2 * ((M - 1 : Nat) : Int) ∧
        (d + ((M - 2 : Nat) : Int)) % 2 = 0 then 1 else 0) := by
  unfold kauffmanSOCoeff
  rw [L]

theorem congr' (n : Nat) (f g : Nat → Int) (h : ∀ k < n, f k = g k) :
    natSumInt n f = natSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSumInt]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem add' (n : Nat) (f g : Nat → Int) :
    natSumInt n (fun k => f k + g k) = natSumInt n f + natSumInt n g := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih => simp only [natSumInt, ih]; ring

theorem E (n : Nat) : natSumInt n (fun j => if (j : Int) % 2 = 0 then 1 else 0) = ((n + 1) / 2 : Nat) := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih =>
    simp only [natSumInt, ih]
    split_ifs <;> omega

theorem Z (n : Nat) (c : Int) : natSumInt n (fun j => if (j : Int) - c = 0 then 1 else 0) =
    if 0 ≤ c ∧ c < n then 1 else 0 := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih =>
    simp only [natSumInt, ih]
    split_ifs <;> omega

end OMA.P_mo_221885

open OMA.S_mo_221885 OMA.P_mo_221885 in
/-- Every coefficient reduces to explicit indicator conditions (the SO(M) sum counts one lattice point), then omega. -/
theorem OMA.solution : type_of% @OMA.S_mo_221885.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    cases j with
    | zero => simp only [mulOneMinusQ, homflyUnknotCoeff]; split_ifs <;> (try simp_all) <;> omega
    | succ j => simp only [mulOneMinusQ, homflyUnknotCoeff]; split_ifs <;> (try simp_all) <;> omega
  · intro N j
    simp only [homflyEulerSpec, homflyUnknotCoeff]; split_ifs <;> (try simp_all) <;> omega
  · intro i j k
    rcases j with _ | _ | j
    · simp only [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]; split_ifs <;> (try simp_all) <;> omega
    · simp only [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]; split_ifs <;> (try simp_all) <;> omega
    · simp only [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]; split_ifs <;> (try simp_all) <;> omega
  · intro M hM d
    simp only [mulQMinusQInv, K]
    split_ifs <;> omega
  · intro M hM d
    simp only [K]
    split_ifs <;> omega
  · intro M hM
    unfold kauffmanSOTotalDim
    rw [congr' _ _ (fun j => (if (j : Int) - ((M - 2 : Nat) : Int) = 0 then 1 else 0) +
        (if (j : Int) % 2 = 0 then 1 else 0)) (by
      intro k hk
      rw [K]
      congr 1
      split_ifs <;> omega)]
    rw [add', E, Z]
    split_ifs <;> omega
  · intro N hN
    refine ⟨?_, fun d hd => ?_⟩
    · simp only [K]; split_ifs <;> omega
    · simp only [K]; split_ifs <;> omega
  · intro N hN
    refine ⟨?_, fun d hd hd2 => ?_⟩
    · simp only [K]; split_ifs <;> omega
    · simp only [K]; split_ifs <;> omega
