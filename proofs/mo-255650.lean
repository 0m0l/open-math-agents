import OMAStatements.S_mo_255650
import Mathlib

namespace OMA.P_mo_255650
open OMA.S_mo_255650

theorem neg_eq (l : List Nat) (h : ∀ d ∈ l, 4 ≤ d) :
    negCurvExcess l + 4 * l.length = listSum l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun d hd => h d (by simp [hd]))
    unfold negCurvExcess at *
    simp only [List.map_cons, listSum, List.length_cons] at *
    omega

theorem ge5_le (l : List Nat) : countGe5 l ≤ negCurvExcess l := by
  induction l with
  | nil => simp [countGe5, negCurvExcess, listSum]
  | cons x xs ih =>
    unfold negCurvExcess at *
    simp only [List.map_cons, listSum, countGe5] at *
    split_ifs <;> omega

theorem cnt (l : List Nat) (h : ∀ d ∈ l, 4 ≤ d) : countEq4 l + countGe5 l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun d hd => h d (by simp [hd]))
    simp only [countEq4, countGe5, List.length_cons]
    split_ifs <;> omega

theorem sum_ge (l : List Nat) (h : ∀ d ∈ l, 1 ≤ d) : l.length ≤ listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun d hd => h d (by simp [hd]))
    simp only [listSum, List.length_cons]
    omega

theorem zero_mem (blocks : List Nat) (h : listSum blocks < blocks.length) : ∃ b ∈ blocks, b = 0 := by
  by_contra hc
  push Not at hc
  have := sum_ge blocks (fun d hd => Nat.one_le_iff_ne_zero.2 (hc d hd))
  omega

end OMA.P_mo_255650

open OMA.S_mo_255650 OMA.P_mo_255650 in
/-- Euler/Gauss-Bonnet counting identities with list induction lemmas, a pigeonhole on blocks, and linear arithmetic with products. -/
theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  refine ⟨?_, ?_, ⟨zero_mem, ?_⟩, ?_⟩
  · intro dInt dBd A eInt h1 h2 h3 h4
    have := neg_eq dInt h4
    constructor <;> omega
  · intro dInt dBd A eInt h1 h2 h3 h4 h5
    have hn := neg_eq dInt h4
    have hg := ge5_le dInt
    have hc := cnt dInt h4
    have hs := sum_ge dBd h5
    have a1 : negCurvExcess dInt + 4 ≤ dBd.length := by omega
    have a3 : 4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length := by omega
    refine ⟨a1, by omega, a3, fun p q hq hpq => ?_⟩
    have b1 : 3 * q * dBd.length ≤ p * dBd.length * dBd.length := Nat.mul_le_mul_right _ hq
    have b2 : q * (2 * A + 10) ≤ q * (2 * countEq4 dInt + 3 * dBd.length) :=
      Nat.mul_le_mul_left _ (by omega)
    have e1 : q * (2 * A + 10) = 2 * (q * A) + 10 * q := by ring
    have e2 : q * (2 * countEq4 dInt + 3 * dBd.length) = 2 * q * countEq4 dInt + 3 * q * dBd.length := by ring
    omega
  · intro dInt dBd blocks A eInt h1 h2 h3 h4 h5 h6 h7
    have hn := neg_eq dInt h4
    have hg := ge5_le dInt
    have hs := sum_ge dBd h5
    exact zero_mem blocks (by omega)
  · intro blocks A n p q k s r hl hs hA hr h1 h2
    refine ⟨zero_mem blocks (by omega), ?_⟩
    have b1 : q * A ≤ q * (k * s + r) := Nat.mul_le_mul_left _ hA
    have b2 : q * r ≤ q * k := Nat.mul_le_mul_left _ hr
    have e : q * (k * s + r) = q * k * s + q * r := by ring
    have e2 : 2 * q * k * s = 2 * (q * k * s) := by ring
    have e3 : 2 * q * k = 2 * (q * k) := by ring
    omega
