import OMAStatements.S_mo_256073
import Mathlib

namespace OMA.MO256073

open OMA.S_mo_256073

open OMA.S_mo_256073

theorem main' : 
    (∀ (lam : Int) (u : Nat → Int) (k : Nat),
      (hAct lam (eAct lam u) k - eAct lam (hAct lam u) k = 2 * eAct lam u k) ∧
      (hAct lam (fAct u) k - fAct (hAct lam u) k = -2 * fAct u k) ∧
      (eAct lam (fAct u) k - fAct (eAct lam u) k = hAct lam u k) ∧
      (casimirAct lam u k = lam * (lam + 2) * u k)) ∧
    ((∀ lam : Int, (-lam - 2 = lam ↔ lam = -1)) ∧
      (∀ lam : Int, (-lam - 2) * ((-lam - 2) + 2) = lam * (lam + 2)) ∧
      (∀ lam : Int, -1 ≤ lam * (lam + 2)) ∧
      (∀ lam : Int, lam * (lam + 2) = -1 ↔ lam = -1)) ∧
    (∀ (lam : Int) (N : Nat) (u w : Nat → Int),
      (∀ k, N ≤ k → u k = 0) →
      (∀ k, N ≤ k → w k = 0) →
      diagForm (N + 1) (shapDiag lam) (eAct lam u) w =
        diagForm (N + 1) (shapDiag lam) u (fAct w) ∧
      diagForm (N + 1) (unitaryDiag lam) (eAct lam u) w =
        -diagForm (N + 1) (unitaryDiag lam) u (fAct w) ∧
      diagForm N (shapDiag lam) (hAct lam u) w =
        diagForm N (shapDiag lam) u (hAct lam w) ∧
      diagForm N (unitaryDiag lam) (hAct lam u) w =
        diagForm N (unitaryDiag lam) u (hAct lam w)) ∧
    ((∀ n k : Nat, k ≤ n → 0 < shapDiag (n : Int) k) ∧
      (∀ n k : Nat, n < k → shapDiag (n : Int) k = 0)) ∧
    ((∀ k : Nat, shapDiag (-1) k = (-1) ^ k * (intFact k) ^ 2) ∧
      (∀ k : Nat, shapDiag (-1) k ≠ 0) ∧
      (∀ k : Nat, unitaryDiag (-1) k = (intFact k) ^ 2) ∧
      (∀ k : Nat, 0 < unitaryDiag (-1) k) ∧
      (∀ (N : Nat) (u : Nat → Int),
        (∃ k, k < N ∧ u k ≠ 0) → 0 < diagForm N (unitaryDiag (-1)) u u))
    := by
  have dsucc : ∀ (M : Nat) (d u w : Nat → Int),
      OMA.S_mo_256073.diagForm (M + 1) d u w = OMA.S_mo_256073.diagForm M d u w + d M * u M * w M := by
    intro M d u w
    unfold OMA.S_mo_256073.diagForm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have adjS : ∀ (lam : Int) (u w : Nat → Int) (M : Nat),
      OMA.S_mo_256073.diagForm M (OMA.S_mo_256073.shapDiag lam) (OMA.S_mo_256073.eAct lam u) w
        = OMA.S_mo_256073.diagForm (M + 1) (OMA.S_mo_256073.shapDiag lam) u (OMA.S_mo_256073.fAct w) := by
    intro lam u w M
    induction M with
    | zero =>
      rw [dsucc 0]
      show (0 : Int) = 0 + OMA.S_mo_256073.shapDiag lam 0 * u 0 * 0
      ring
    | succ M ih =>
      rw [dsucc M, dsucc (M + 1), ih]
      show OMA.S_mo_256073.diagForm (M + 1) (OMA.S_mo_256073.shapDiag lam) u (OMA.S_mo_256073.fAct w)
          + OMA.S_mo_256073.shapDiag lam M * (((M + 1 : Nat) : Int) * (lam - (M : Int)) * u (M + 1)) * w M
        = OMA.S_mo_256073.diagForm (M + 1) (OMA.S_mo_256073.shapDiag lam) u (OMA.S_mo_256073.fAct w)
          + ((M + 1 : Nat) : Int) * (lam - (M : Int)) * OMA.S_mo_256073.shapDiag lam M * u (M + 1) * w M
      ring
  have adjU : ∀ (lam : Int) (u w : Nat → Int) (M : Nat),
      OMA.S_mo_256073.diagForm M (OMA.S_mo_256073.unitaryDiag lam) (OMA.S_mo_256073.eAct lam u) w
        = -OMA.S_mo_256073.diagForm (M + 1) (OMA.S_mo_256073.unitaryDiag lam) u (OMA.S_mo_256073.fAct w) := by
    intro lam u w M
    induction M with
    | zero =>
      rw [dsucc 0]
      show (0 : Int) = -(0 + OMA.S_mo_256073.unitaryDiag lam 0 * u 0 * 0)
      ring
    | succ M ih =>
      rw [dsucc M, dsucc (M + 1), ih]
      show -OMA.S_mo_256073.diagForm (M + 1) (OMA.S_mo_256073.unitaryDiag lam) u (OMA.S_mo_256073.fAct w)
          + OMA.S_mo_256073.unitaryDiag lam M * (((M + 1 : Nat) : Int) * (lam - (M : Int)) * u (M + 1)) * w M
        = -(OMA.S_mo_256073.diagForm (M + 1) (OMA.S_mo_256073.unitaryDiag lam) u (OMA.S_mo_256073.fAct w)
          + ((M + 1 : Nat) : Int) * ((M : Int) - lam) * OMA.S_mo_256073.unitaryDiag lam M * u (M + 1) * w M)
      ring
  have hsym : ∀ (d : Nat → Int) (lam : Int) (u w : Nat → Int) (M : Nat),
      OMA.S_mo_256073.diagForm M d (OMA.S_mo_256073.hAct lam u) w = OMA.S_mo_256073.diagForm M d u (OMA.S_mo_256073.hAct lam w) := by
    intro d lam u w M
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [dsucc M, dsucc M, ih]
      show OMA.S_mo_256073.diagForm M d u (OMA.S_mo_256073.hAct lam w) + d M * ((lam - 2 * (M : Int)) * u M) * w M
        = OMA.S_mo_256073.diagForm M d u (OMA.S_mo_256073.hAct lam w) + d M * u M * ((lam - 2 * (M : Int)) * w M)
      ring
  have fpos : ∀ k : Nat, 0 < OMA.S_mo_256073.intFact k := by
    intro k
    induction k with
    | zero => exact Int.one_pos
    | succ j ih =>
      show 0 < ((j + 1 : Nat) : Int) * OMA.S_mo_256073.intFact j
      exact mul_pos (by omega) ih
  have shapF : ∀ k : Nat, OMA.S_mo_256073.shapDiag (-1) k = (-1) ^ k * (OMA.S_mo_256073.intFact k) ^ 2 := by
    intro k
    induction k with
    | zero =>
      show (1 : Int) = (-1) ^ 0 * 1 ^ 2
      norm_num
    | succ j ih =>
      show ((j + 1 : Nat) : Int) * (-1 - (j : Int)) * OMA.S_mo_256073.shapDiag (-1) j
        = (-1) ^ (j + 1) * (((j + 1 : Nat) : Int) * OMA.S_mo_256073.intFact j) ^ 2
      rw [ih]
      push_cast
      ring
  have uniF : ∀ k : Nat, OMA.S_mo_256073.unitaryDiag (-1) k = (OMA.S_mo_256073.intFact k) ^ 2 := by
    intro k
    induction k with
    | zero =>
      show (1 : Int) = 1 ^ 2
      norm_num
    | succ j ih =>
      show ((j + 1 : Nat) : Int) * ((j : Int) - (-1)) * OMA.S_mo_256073.unitaryDiag (-1) j
        = (((j + 1 : Nat) : Int) * OMA.S_mo_256073.intFact j) ^ 2
      rw [ih]
      push_cast
      ring
  have upos : ∀ k : Nat, 0 < OMA.S_mo_256073.unitaryDiag (-1) k := by
    intro k
    rw [uniF]
    exact pow_pos (fpos k) 2
  have nn : ∀ (u : Nat → Int) (M : Nat), 0 ≤ OMA.S_mo_256073.diagForm M (OMA.S_mo_256073.unitaryDiag (-1)) u u := by
    intro u M
    induction M with
    | zero => exact le_refl (0 : Int)
    | succ M ih =>
      rw [dsucc M, mul_assoc]
      exact add_nonneg ih (mul_nonneg (le_of_lt (upos M)) (mul_self_nonneg (u M)))
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨shapF, ?_, uniF, upos, ?_⟩⟩
  · intro lam u k
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (lam - 2 * (k : Int)) * (((k + 1 : Nat) : Int) * (lam - (k : Int)) * u (k + 1))
          - ((k + 1 : Nat) : Int) * (lam - (k : Int))
            * ((lam - 2 * ((k + 1 : Nat) : Int)) * u (k + 1))
          = 2 * (((k + 1 : Nat) : Int) * (lam - (k : Int)) * u (k + 1))
      push_cast
      ring
    · cases k with
      | zero =>
        show (lam - 2 * ((0 : Nat) : Int)) * 0 - 0 = -2 * 0
        ring
      | succ j =>
        show (lam - 2 * ((j + 1 : Nat) : Int)) * u j - (lam - 2 * (j : Int)) * u j = -2 * u j
        push_cast
        ring
    · cases k with
      | zero =>
        show ((0 + 1 : Nat) : Int) * (lam - ((0 : Nat) : Int)) * u 0 - 0
          = (lam - 2 * ((0 : Nat) : Int)) * u 0
        push_cast
        ring
      | succ j =>
        show ((j + 1 + 1 : Nat) : Int) * (lam - ((j + 1 : Nat) : Int)) * u (j + 1)
            - ((j + 1 : Nat) : Int) * (lam - (j : Int)) * u (j + 1)
          = (lam - 2 * ((j + 1 : Nat) : Int)) * u (j + 1)
        push_cast
        ring
    · cases k with
      | zero =>
        show 4 * 0 + (lam - 2 * ((0 : Nat) : Int)) * ((lam - 2 * ((0 : Nat) : Int)) * u 0)
            + 2 * ((lam - 2 * ((0 : Nat) : Int)) * u 0)
          = lam * (lam + 2) * u 0
        push_cast
        ring
      | succ j =>
        show 4 * (((j + 1 : Nat) : Int) * (lam - (j : Int)) * u (j + 1))
            + (lam - 2 * ((j + 1 : Nat) : Int)) * ((lam - 2 * ((j + 1 : Nat) : Int)) * u (j + 1))
            + 2 * ((lam - 2 * ((j + 1 : Nat) : Int)) * u (j + 1))
          = lam * (lam + 2) * u (j + 1)
        push_cast
        ring
  · intro lam
    constructor <;> intro h <;> omega
  · intro lam
    ring
  · intro lam
    nlinarith [sq_nonneg (lam + 1)]
  · intro lam
    constructor
    · intro h
      have h2 : (lam + 1) * (lam + 1) = 0 := by linear_combination h
      have h3 := mul_self_eq_zero.mp h2
      omega
    · intro h
      rw [h]
      norm_num
  · intro lam N u w hu _
    have h0 : u (N + 1) = 0 := hu (N + 1) (by omega)
    have hz : OMA.S_mo_256073.eAct lam u N = 0 := by
      show ((N + 1 : Nat) : Int) * (lam - (N : Int)) * u (N + 1) = 0
      rw [h0, mul_zero]
    refine ⟨?_, ?_, hsym _ lam u w N, hsym _ lam u w N⟩
    · rw [← adjS lam u w N, dsucc N, hz]
      ring
    · rw [← adjU lam u w N, dsucc N, hz]
      ring
  · intro n k
    induction k with
    | zero => exact fun _ => Int.one_pos
    | succ j ih =>
      intro h
      have ih' := ih (by omega)
      have h1 : (0 : Int) < ((j + 1 : Nat) : Int) := by omega
      have h2 : (0 : Int) < (n : Int) - (j : Int) := by omega
      show 0 < ((j + 1 : Nat) : Int) * ((n : Int) - (j : Int)) * OMA.S_mo_256073.shapDiag (n : Int) j
      exact mul_pos (mul_pos h1 h2) ih'
  · intro n k
    induction k with
    | zero =>
      intro h
      exact absurd h (Nat.not_lt_zero n)
    | succ j ih =>
      intro h
      show ((j + 1 : Nat) : Int) * ((n : Int) - (j : Int)) * OMA.S_mo_256073.shapDiag (n : Int) j = 0
      by_cases hj : n < j
      · rw [ih hj, mul_zero]
      · have e : (n : Int) - (j : Int) = 0 := by omega
        rw [e, mul_zero, zero_mul]
  · intro k
    rw [shapF k]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero 2 (ne_of_gt (fpos k)))
  · intro N u
    induction N with
    | zero =>
      rintro ⟨k, hk, _⟩
      exact absurd hk (Nat.not_lt_zero k)
    | succ M ih =>
      rintro ⟨k, hk, hne⟩
      rw [dsucc M, mul_assoc]
      by_cases hkM : k < M
      · have h1 := ih ⟨k, hkM, hne⟩
        have h2 := mul_nonneg (le_of_lt (upos M)) (mul_self_nonneg (u M))
        linarith
      · have e : k = M := by omega
        rw [e] at hne
        have h1 := nn u M
        have h2 := mul_pos (upos M) (mul_self_pos.mpr hne)
        linarith

end OMA.MO256073

theorem OMA.solution : type_of% @OMA.S_mo_256073.main := by
  exact OMA.MO256073.main'
