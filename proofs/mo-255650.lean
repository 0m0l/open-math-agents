import OMAStatements.S_mo_255650
import Mathlib

namespace OMA.MO255650

open OMA.S_mo_255650

open OMA.S_mo_255650

theorem main' : 
    (∀ (dInt dBd : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      4 * dInt.length + 2 * dBd.length = 4 * A + 4 ∧
      negCurvExcess dInt + listSum dBd + 4 = 2 * dBd.length) ∧
    (∀ (dInt dBd : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      (∀ d ∈ dBd, 1 ≤ d) →
      negCurvExcess dInt + 4 ≤ dBd.length ∧
      countGe5 dInt + 4 ≤ dBd.length ∧
      4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length ∧
      (∀ p q : Nat,
        3 * q ≤ p * dBd.length →
        p * dBd.length * dBd.length < q * A →
        p * dBd.length * dBd.length < 2 * q * countEq4 dInt)) ∧
    ((∀ blocks : List Nat, listSum blocks < blocks.length → ∃ b ∈ blocks, b = 0) ∧
     (∀ (dInt dBd blocks : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      (∀ d ∈ dBd, 1 ≤ d) →
      listSum blocks ≤ countGe5 dInt →
      dBd.length ≤ blocks.length + 3 →
      ∃ b ∈ blocks, b = 0)) ∧
    (∀ (blocks : List Nat) (A n p q k s r : Nat),
      blocks.length = k →
      listSum blocks < k →
      A ≤ k * s + r →
      r ≤ k →
      p * n * n < q * A →
      2 * q * k ≤ p * n * n →
      (∃ b ∈ blocks, b = 0) ∧ p * n * n < 2 * q * k * s)
    := by
  have L1 : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) →
      OMA.S_mo_255650.listSum l = 4 * l.length + OMA.S_mo_255650.negCurvExcess l := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a as ih =>
      intro h
      rw [List.forall_mem_cons] at h
      have ih' := ih h.2
      have ha := h.1
      show a + OMA.S_mo_255650.listSum as
        = 4 * (as.length + 1) + ((a - 4) + OMA.S_mo_255650.negCurvExcess as)
      omega
  have L2 : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) →
      OMA.S_mo_255650.countGe5 l ≤ OMA.S_mo_255650.negCurvExcess l := by
    intro l
    induction l with
    | nil => exact fun _ => Nat.le_refl 0
    | cons a as ih =>
      intro h
      rw [List.forall_mem_cons] at h
      have ih' := ih h.2
      have ha := h.1
      show (if 5 ≤ a then 1 else 0) + OMA.S_mo_255650.countGe5 as
        ≤ (a - 4) + OMA.S_mo_255650.negCurvExcess as
      by_cases h5 : 5 ≤ a
      · rw [if_pos h5]
        omega
      · rw [if_neg h5]
        omega
  have L3 : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) →
      OMA.S_mo_255650.countEq4 l + OMA.S_mo_255650.countGe5 l = l.length := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a as ih =>
      intro h
      rw [List.forall_mem_cons] at h
      have ih' := ih h.2
      have ha := h.1
      show ((if a = 4 then 1 else 0) + OMA.S_mo_255650.countEq4 as)
        + ((if 5 ≤ a then 1 else 0) + OMA.S_mo_255650.countGe5 as) = as.length + 1
      by_cases h4 : a = 4
      · rw [if_pos h4, if_neg (by omega)]
        omega
      · rw [if_neg h4, if_pos (by omega)]
        omega
  have L4 : ∀ l : List Nat, (∀ d ∈ l, 1 ≤ d) →
      l.length ≤ OMA.S_mo_255650.listSum l := by
    intro l
    induction l with
    | nil => exact fun _ => Nat.le_refl 0
    | cons a as ih =>
      intro h
      rw [List.forall_mem_cons] at h
      have ih' := ih h.2
      have ha := h.1
      show as.length + 1 ≤ a + OMA.S_mo_255650.listSum as
      omega
  have L5 : ∀ l : List Nat, OMA.S_mo_255650.listSum l < l.length → ∃ b ∈ l, b = 0 := by
    intro l
    induction l with
    | nil =>
      intro h
      exact absurd h (Nat.lt_irrefl 0)
    | cons a as ih =>
      intro h
      have h' : a + OMA.S_mo_255650.listSum as < as.length + 1 := h
      by_cases ha : a = 0
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩
      · obtain ⟨b, hb, hb0⟩ := ih (by omega)
        exact ⟨b, List.mem_cons.mpr (Or.inr hb), hb0⟩
  refine ⟨?_, ?_, ⟨L5, ?_⟩, ?_⟩
  · intro dInt dBd A eInt h1 h2 h3 h4
    have e1 := L1 dInt h4
    constructor
    · omega
    · omega
  · intro dInt dBd A eInt h1 h2 h3 h4 h5
    have e1 := L1 dInt h4
    have e2 := L2 dInt h4
    have e3 := L3 dInt h4
    have e4 := L4 dBd h5
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p q hq hX
    have hc : 4 * A + 20 ≤ 4 * OMA.S_mo_255650.countEq4 dInt + 6 * dBd.length := by omega
    have ha := Nat.mul_le_mul_left q hc
    have hb := Nat.mul_le_mul_right dBd.length hq
    nlinarith [ha, hb, hX]
  · intro dInt dBd blocks A eInt h1 h2 h3 h4 h5 h6 h7
    have e1 := L1 dInt h4
    have e2 := L2 dInt h4
    have e4 := L4 dBd h5
    exact L5 blocks (by omega)
  · intro blocks A n p q k s r hk hlt hA hr hX h2
    constructor
    · exact L5 blocks (by omega)
    · have ha := Nat.mul_le_mul_left q hA
      have hb := Nat.mul_le_mul_left q hr
      nlinarith [ha, hb, hX, h2]

end OMA.MO255650

theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  exact OMA.MO255650.main'
