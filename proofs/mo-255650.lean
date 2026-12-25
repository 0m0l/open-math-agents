import OMAStatements.S_mo_255650
import Mathlib.Tactic.Ring

namespace OMA.S_mo_255650_Proof

open OMA.S_mo_255650

private lemma negCurvExcess_add (dInt : List Nat) (h : ∀ d ∈ dInt, 4 ≤ d) :
    negCurvExcess dInt + 4 * dInt.length = listSum dInt := by
  induction dInt with
  | nil => rfl
  | cons x xs ih =>
    have hx : 4 ≤ x := h x (List.mem_cons_self ..)
    have hxs := ih (fun d hd => h d (List.mem_cons_of_mem x hd))
    simp only [negCurvExcess, List.map_cons, listSum, List.length_cons] at hxs ⊢
    omega

private lemma listSum_ge_length (l : List Nat) (h : ∀ d ∈ l, 1 ≤ d) :
    l.length ≤ listSum l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx : 1 ≤ x := h x (List.mem_cons_self ..)
    have hxs := ih (fun d hd => h d (List.mem_cons_of_mem x hd))
    simp only [listSum, List.length_cons]
    omega

private lemma countGe5_le_negCurvExcess (dInt : List Nat) :
    countGe5 dInt ≤ negCurvExcess dInt := by
  induction dInt with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countGe5, negCurvExcess, List.map_cons, listSum] at ih ⊢
    split <;> omega

private lemma countEq4_add_countGe5 (dInt : List Nat) (h : ∀ d ∈ dInt, 4 ≤ d) :
    countEq4 dInt + countGe5 dInt = dInt.length := by
  induction dInt with
  | nil => rfl
  | cons x xs ih =>
    have hx : 4 ≤ x := h x (List.mem_cons_self ..)
    have hxs := ih (fun d hd => h d (List.mem_cons_of_mem x hd))
    simp only [countEq4, countGe5, List.length_cons]
    split <;> split <;> omega

private lemma exists_zero_of_sum_lt_len (blocks : List Nat)
    (h : listSum blocks < blocks.length) : ∃ b ∈ blocks, b = 0 := by
  induction blocks with
  | nil => simp [listSum] at h
  | cons x xs ih =>
    simp only [listSum, List.length_cons] at h
    by_cases hx : x = 0
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have hxs : listSum xs < xs.length := by omega
      rcases ih hxs with ⟨b, hb, rfl⟩
      exact ⟨0, List.mem_cons_of_mem x hb, rfl⟩

end OMA.S_mo_255650_Proof

theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  open OMA.S_mo_255650 OMA.S_mo_255650_Proof in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro dInt dBd A eInt hEuler hEdge hSum hInt
    have hNeg := negCurvExcess_add dInt hInt
    omega
  · intro dInt dBd A eInt hEuler hEdge hSum hInt hBd
    have hNeg := negCurvExcess_add dInt hInt
    have hBdLen := listSum_ge_length dBd hBd
    have hGe5 := countGe5_le_negCurvExcess dInt
    have hEq4 := countEq4_add_countGe5 dInt hInt
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p q h1 h2
    have h3 : 4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length := by omega
    have h4 : 4 * (q * A) + 20 * q ≤ 4 * (q * countEq4 dInt) + 6 * q * dBd.length := by
      have hmul := Nat.mul_le_mul_left q h3
      have hL : q * (4 * A + 20) = 4 * (q * A) + 20 * q := by ring
      have hR : q * (4 * countEq4 dInt + 6 * dBd.length) =
          4 * (q * countEq4 dInt) + 6 * q * dBd.length := by ring
      omega
    have h5 : 6 * q * dBd.length ≤ 2 * (p * dBd.length * dBd.length) := by
      have hmul := Nat.mul_le_mul_right dBd.length (Nat.mul_le_mul_left 2 h1)
      have hL : 2 * (3 * q) * dBd.length = 6 * q * dBd.length := by ring
      have hR : 2 * (p * dBd.length) * dBd.length = 2 * (p * dBd.length * dBd.length) := by ring
      omega
    have h6 : 2 * (q * countEq4 dInt) = 2 * q * countEq4 dInt := by ring
    omega
  · exact exists_zero_of_sum_lt_len
  · intro dInt dBd blocks A eInt hEuler hEdge hSum hInt hBd hBlk hBdBlk
    have hNeg := negCurvExcess_add dInt hInt
    have hBdLen := listSum_ge_length dBd hBd
    have hGe5 := countGe5_le_negCurvExcess dInt
    exact exists_zero_of_sum_lt_len blocks (by omega)
  · intro blocks A n p q k s r hLen hSum hA hr h1 h2
    refine ⟨exists_zero_of_sum_lt_len blocks (by omega), ?_⟩
    have h3 : q * A ≤ q * (k * s) + q * r := by
      have := Nat.mul_le_mul_left q hA
      rwa [Nat.mul_add] at this
    have h4 : q * r ≤ q * k := Nat.mul_le_mul_left q hr
    have h5 : 2 * (q * (k * s)) = 2 * q * k * s := by ring
    have h6 : 2 * (q * k) = 2 * q * k := by ring
    omega
