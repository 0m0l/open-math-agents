import OMAStatements.S_mo_221885
import Mathlib

namespace OMA.MO221885

open OMA.S_mo_221885

open OMA.S_mo_221885

theorem main' : 
    (∀ i j k : Nat,
        mulOneMinusQ homflyUnknotCoeff i j k =
          (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) +
          (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0)) ∧
    (∀ N j : Nat,
        homflyEulerSpec N j = if j < N then 1 else 0) ∧
    (∀ i j k : Nat,
        mulOneMinusQ kauffmanUnknotCoeff i j k =
          (if i = 0 ∧ j = 0 ∧ k = 0 then 2 else 0) -
          (if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0) +
          (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0)) ∧
    (∀ M : Nat, M ≥ 2 → ∀ d : Int,
        mulQMinusQInv (kauffmanSOCoeff M) d =
          (if d = 1 then 1 else 0) - (if d = -1 then 1 else 0) +
          (if d = ((M - 1 : Nat) : Int) then 1 else 0) -
          (if d = -((M - 1 : Nat) : Int) then 1 else 0)) ∧
    (∀ M : Nat, M ≥ 2 → ∀ d : Int,
        kauffmanSOCoeff M (-d) = kauffmanSOCoeff M d) ∧
    (∀ M : Nat, M ≥ 2 → kauffmanSOTotalDim M = (M : Int)) ∧
    (∀ N : Nat, N ≥ 1 →
        kauffmanSOCoeff (2 * N) 0 = 2 ∧
        (∀ d : Int, d % 2 ≠ 0 → kauffmanSOCoeff (2 * N) d = 0)) ∧
    (∀ N : Nat, N ≥ 1 →
        kauffmanSOCoeff (2 * N + 1) 0 = 1 ∧
        (∀ d : Int, d ≠ 0 → d % 2 = 0 → kauffmanSOCoeff (2 * N + 1) d = 0))
    := by
  have S : ∀ (n : Nat) (c d : Int),
      OMA.S_mo_221885.natSumInt n (fun k => if 2 * (k : Int) - c = d then 1 else 0)
        = if 0 ≤ d + c ∧ (d + c) % 2 = 0 ∧ d + c < 2 * (n : Int) then 1 else 0 := by
    intro n c d
    induction n with
    | zero =>
      show (0 : Int) = _
      rw [if_neg (by omega)]
    | succ n ih =>
      show OMA.S_mo_221885.natSumInt n (fun k => if 2 * (k : Int) - c = d then 1 else 0)
          + (if 2 * (n : Int) - c = d then 1 else 0) = _
      rw [ih]
      split_ifs <;> omega
  have K : ∀ (M : Nat) (d : Int), OMA.S_mo_221885.kauffmanSOCoeff M d
      = (if d = 0 then 1 else 0)
        + (if 0 ≤ d + ((M - 2 : Nat) : Int) ∧ (d + ((M - 2 : Nat) : Int)) % 2 = 0
            ∧ d + ((M - 2 : Nat) : Int) < 2 * ((M - 1 : Nat) : Int) then 1 else 0) := by
    intro M d
    show (if d = 0 then (1 : Int) else 0)
        + OMA.S_mo_221885.natSumInt (M - 1)
          (fun k => if 2 * (k : Int) - ((M - 2 : Nat) : Int) = d then 1 else 0) = _
    rw [S (M - 1) ((M - 2 : Nat) : Int) d]
  have T : ∀ (M n : Nat), 2 ≤ M → n ≤ 2 * M - 2 →
      OMA.S_mo_221885.natSumInt n (fun j => OMA.S_mo_221885.kauffmanSOCoeff M ((j : Int) - ((M - 2 : Nat) : Int)))
        = (if M - 2 < n then 1 else 0) + (((n + 1) / 2 : Nat) : Int) := by
    intro M n hM
    induction n with
    | zero =>
      intro _
      show (0 : Int) = _
      split_ifs <;> omega
    | succ n ih =>
      intro hn
      show OMA.S_mo_221885.natSumInt n
            (fun j => OMA.S_mo_221885.kauffmanSOCoeff M ((j : Int) - ((M - 2 : Nat) : Int)))
          + OMA.S_mo_221885.kauffmanSOCoeff M ((n : Int) - ((M - 2 : Nat) : Int)) = _
      rw [ih (by omega), K]
      split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    cases j with
    | zero =>
      show (if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then (1 : Int) else 0)
        = (if i = 0 ∧ (0 : Nat) = 0 ∧ k = 0 then 1 else 0)
          + (if i = 1 ∧ (0 : Nat) = 0 ∧ k = 1 then 1 else 0)
      split_ifs <;> omega
    | succ j' =>
      show (if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then (1 : Int) else 0)
          - (if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then (1 : Int) else 0)
        = (if i = 0 ∧ j' + 1 = 0 ∧ k = 0 then 1 else 0)
          + (if i = 1 ∧ j' + 1 = 0 ∧ k = 1 then 1 else 0)
      split_ifs <;> first | omega | simp_all
  · intro N j
    show (if ((0 : Nat) = 0 ∧ (0 : Nat) = 0) ∨ ((0 : Nat) = 1 ∧ (0 : Nat) = 1)
          then (1 : Int) else 0)
        - (if j ≥ N then
            (if ((1 : Nat) = 0 ∧ (1 : Nat) = 0) ∨ ((1 : Nat) = 1 ∧ (1 : Nat) = 1)
              then (1 : Int) else 0)
          else 0)
      = if j < N then 1 else 0
    split_ifs <;> omega
  · intro i j k
    cases j with
    | zero =>
      show (if i = 0 ∧ (0 : Nat) = 0 ∧ k = 0 then (1 : Int) else 0)
          + (if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then (1 : Int) else 0)
        = (if i = 0 ∧ (0 : Nat) = 0 ∧ k = 0 then 2 else 0)
          - (if i = 0 ∧ (0 : Nat) = 1 ∧ k = 0 then 1 else 0)
          + (if i = 1 ∧ (0 : Nat) = 0 ∧ k = 1 then 1 else 0)
      split_ifs <;> first | omega | simp_all
    | succ j' =>
      show ((if i = 0 ∧ j' + 1 = 0 ∧ k = 0 then (1 : Int) else 0)
            + (if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then (1 : Int) else 0))
          - ((if i = 0 ∧ j' = 0 ∧ k = 0 then (1 : Int) else 0)
            + (if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then (1 : Int) else 0))
        = (if i = 0 ∧ j' + 1 = 0 ∧ k = 0 then 2 else 0)
          - (if i = 0 ∧ j' + 1 = 1 ∧ k = 0 then 1 else 0)
          + (if i = 1 ∧ j' + 1 = 0 ∧ k = 1 then 1 else 0)
      split_ifs <;> first | omega | simp_all
  · intro M hM d
    show OMA.S_mo_221885.kauffmanSOCoeff M (d - 1) - OMA.S_mo_221885.kauffmanSOCoeff M (d + 1) = _
    rw [K, K]
    split_ifs <;> omega
  · intro M hM d
    rw [K, K]
    split_ifs <;> omega
  · intro M hM
    show OMA.S_mo_221885.natSumInt (2 * M - 3)
        (fun j => OMA.S_mo_221885.kauffmanSOCoeff M ((j : Int) - ((M - 2 : Nat) : Int))) = (M : Int)
    rw [T M (2 * M - 3) hM (by omega)]
    split_ifs <;> omega
  · intro N hN
    constructor
    · rw [K]
      split_ifs <;> omega
    · intro d hd
      rw [K]
      split_ifs <;> omega
  · intro N hN
    constructor
    · rw [K]
      split_ifs <;> omega
    · intro d hd0 hd
      rw [K]
      split_ifs <;> omega

end OMA.MO221885

theorem OMA.solution : type_of% @OMA.S_mo_221885.main := by
  exact OMA.MO221885.main'
