import OMAStatements.S_mo_141165
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace OMA.S_mo_141165_aux

open OMA.S_mo_141165
open scoped BigOperators

private theorem choose_eq (n k : Nat) : natChoose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k <;> simp only [natChoose, Nat.choose_zero_right, Nat.choose_succ_succ, ih]

private theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < natChoose n k := by
  rw [choose_eq]
  exact Nat.choose_pos h

private theorem choose_mono {a b k : Nat} (h : a ≤ b) : natChoose a k ≤ natChoose b k := by
  simp only [choose_eq]
  exact Nat.choose_le_choose k h

private theorem choose_zero {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  rw [choose_eq]
  exact Nat.choose_eq_zero_of_lt h

private theorem choose_right (n k : Nat) :
    natChoose n (k + 1) * (k + 1) = natChoose n k * (n - k) := by
  simpa only [choose_eq] using Nat.choose_succ_right_eq n k

private theorem choose_left (n k : Nat) :
    natChoose n k * (n + 1) = natChoose (n + 1) k * (n + 1 - k) := by
  simpa only [choose_eq] using Nat.choose_mul_succ_eq n k

private theorem choose_right_int (j k : Nat) :
    ((k : Int) + 1) * (natChoose j (k + 1) : Int) =
      ((j : Int) - k) * (natChoose j k : Int) := by
  by_cases h : k ≤ j
  · have hr := choose_right j k
    zify [h] at hr
    simpa only [mul_comm] using hr
  · rw [choose_zero (show j < k + 1 by omega), choose_zero (show j < k by omega)]
    simp

private def half (n : Nat) : Nat := (n - 1) / 2

private theorem half_cases {n : Nat} (h : 0 < n) :
    n = 2 * half n + 1 ∨ n = 2 * half n + 2 := by
  unfold half
  omega

private theorem den_pos (k n : Nat) (hn : 2 * k + 1 ≤ n) : 0 < nikulinDen k n := by
  have hp : 0 < natChoose ((n + 1) / 2) (k + 1) := choose_pos (by omega)
  unfold nikulinDen
  omega

private theorem closed_odd (k m : Nat) (hm : k ≤ m) :
    nikulinNum k (2 * m + 1) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 1) := by
  have d₁ : (2 * m + 1) / 2 = m := by omega
  have d₂ : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  simp only [nikulinNum, nikulinDen, d₁, d₂]
  have h₁ := choose_right m k
  have h₂ := choose_right (m + 1) k
  have hl := choose_left m k
  have h₃ : k ≤ m + 1 := by omega
  have h₄ : k ≤ 2 * m + 1 := by omega
  have h₅ : k ≤ 2 * m + 2 := by omega
  zify [hm, h₃, h₄, h₅] at h₁ h₂ hl ⊢
  linear_combination hl - (2 * (m : Int) + 2 - k) * (h₁ + h₂)

private theorem closed_even (k m : Nat) :
    nikulinNum k (2 * m + 2) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2) := by
  have d₁ : (2 * m + 2) / 2 = m + 1 := by omega
  have d₂ : (2 * m + 2 + 1) / 2 = m + 1 := by omega
  simp only [nikulinNum, nikulinDen, d₁, d₂]
  linear_combination (2 * (2 * m + 2 - k)) * (choose_right (m + 1) k).symm

private theorem closed (k n : Nat) (hn : 2 * k + 1 ≤ n) :
    nikulinNum k n * (half n + 1 - k) =
      (k + 1) * (2 * half n + 2 - k) * nikulinDen k n := by
  let m := half n
  have hm : k ≤ m := by dsimp [m, half]; omega
  change nikulinNum k n * (m + 1 - k) =
    (k + 1) * (2 * m + 2 - k) * nikulinDen k n
  rcases half_cases (n := n) (by omega) with h | h
  · change n = 2 * m + 1 at h
    rw [h]
    exact closed_odd k m hm
  · change n = 2 * m + 2 at h
    rw [h]
    exact closed_even k m

private theorem compare_dimensions (k n N : Nat) (hn : 2 * k + 1 ≤ n) (h : n ≤ N) :
    nikulinNum k N * nikulinDen k n ≤ nikulinNum k n * nikulinDen k N := by
  let d := half n + 1 - k
  let D := half N + 1 - k
  have hd : 0 < d := by dsimp [d, half]; omega
  have hD : 0 < D := by dsimp [D, half]; omega
  have hdD : d ≤ D := by dsimp [d, D, half]; omega
  have hn' : 2 * half n + 2 - k = 2 * d + k := by dsimp [d, half]; omega
  have hN' : 2 * half N + 2 - k = 2 * D + k := by dsimp [D, half]; omega
  have h₁ : nikulinNum k n * d = (k + 1) * (2 * d + k) * nikulinDen k n := by
    simpa only [d, hn'] using closed k n hn
  have h₂ : nikulinNum k N * D = (k + 1) * (2 * D + k) * nikulinDen k N := by
    simpa only [D, hN'] using closed k N (hn.trans h)
  have hc : (k + 1) * (2 * D + k) * d ≤ (k + 1) * (2 * d + k) * D := by
    nlinarith only [Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left k hdD)]
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hd hD)
  calc
    nikulinNum k N * nikulinDen k n * (d * D) =
        (nikulinNum k N * D) * (nikulinDen k n * d) := by ring
    _ = ((k + 1) * (2 * D + k) * d) * (nikulinDen k n * nikulinDen k N) := by
      rw [h₂]
      ring
    _ ≤ ((k + 1) * (2 * d + k) * D) * (nikulinDen k n * nikulinDen k N) :=
      Nat.mul_le_mul_right _ hc
    _ = (nikulinNum k n * d) * (nikulinDen k N * D) := by
      rw [h₁]
      ring
    _ = nikulinNum k n * nikulinDen k N * (d * D) := by ring

private def pairChoose (n k i : Nat) : Nat := natChoose i k + natChoose (n - i) k

private theorem pair_reflect {n k i : Nat} (hi : i ≤ n) :
    pairChoose n k (n - i) = pairChoose n k i := by
  have h : n - (n - i) = i := by omega
  simp only [pairChoose, h, Nat.add_comm]

private theorem pair_le_even (k m i : Nat) (hm : k ≤ m) (hi : i ≤ m + 1) :
    (2 * m + 2 - k) * pairChoose (2 * m + 2) k i * (m + 1 - k) ≤
      (k + 1) * pairChoose (2 * m + 2) (k + 1) i * (2 * m + 2 - k) := by
  unfold pairChoose
  have h₁ := choose_right_int i k
  have h₂ := choose_right_int (2 * m + 2 - i) k
  have hle : natChoose i k ≤ natChoose (2 * m + 2 - i) k := choose_mono (by omega)
  have hc : k ≤ 2 * m + 2 := by omega
  have hd : k ≤ m + 1 := by omega
  have hj : i ≤ 2 * m + 2 := by omega
  zify [hc, hd, hj] at h₂ hle ⊢
  apply sub_nonneg.mp
  calc
    _ = (2 * (m : Int) + 2 - k) * ((m : Int) + 1 - i) *
        ((natChoose (2 * m + 2 - i) k : Int) - natChoose i k) := by
      linear_combination (2 * (m : Int) + 2 - k) * (h₁ + h₂)
    _ ≥ 0 := mul_nonneg (mul_nonneg (by omega) (by omega)) (sub_nonneg.mpr hle)

private theorem pair_le_odd (k m i : Nat) (hm : k ≤ m) (hi : i ≤ m) :
    (2 * m + 1 - k) * pairChoose (2 * m + 1) k i * (m + 1 - k) ≤
      (k + 1) * pairChoose (2 * m + 1) (k + 1) i * (2 * m + 2 - k) := by
  unfold pairChoose
  have h₁ := choose_right_int i k
  have h₂ := choose_right_int (2 * m + 1 - i) k
  have hle : natChoose i k ≤ natChoose (2 * m + 1 - i) k := choose_mono (by omega)
  have hcross : natChoose i k * (m + 1) ≤ natChoose (2 * m + 1 - i) k * (m + 1 - k) := by
    calc
      _ ≤ natChoose m k * (m + 1) := Nat.mul_le_mul_right _ (choose_mono hi)
      _ = natChoose (m + 1) k * (m + 1 - k) := choose_left m k
      _ ≤ _ := Nat.mul_le_mul_right _ (choose_mono (by omega))
  have hc : k ≤ 2 * m + 1 := by omega
  have hc' : k ≤ 2 * m + 2 := by omega
  have hd : k ≤ m + 1 := by omega
  have hj : i ≤ 2 * m + 1 := by omega
  zify [hc, hc', hd, hj] at h₂ hle hcross ⊢
  apply sub_nonneg.mp
  calc
    _ = (2 * (m : Int) + 2 - k) * ((m : Int) - i) *
          ((natChoose (2 * m + 1 - i) k : Int) - natChoose i k) +
        ((natChoose (2 * m + 1 - i) k : Int) * ((m : Int) + 1 - k) -
          (natChoose i k : Int) * ((m : Int) + 1)) := by
      linear_combination (2 * (m : Int) + 2 - k) * (h₁ + h₂)
    _ ≥ 0 :=
      add_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (sub_nonneg.mpr hle))
        (sub_nonneg.mpr hcross)

private theorem pair_le_lower (k n i : Nat) (hn : 2 * k + 1 ≤ n) (hi : i ≤ n - i) :
    (n - k) * pairChoose n k i * (half n + 1 - k) ≤
      (k + 1) * pairChoose n (k + 1) i * (2 * half n + 2 - k) := by
  let m := half n
  have hm : k ≤ m := by dsimp [m, half]; omega
  change (n - k) * pairChoose n k i * (m + 1 - k) ≤
    (k + 1) * pairChoose n (k + 1) i * (2 * m + 2 - k)
  rcases half_cases (n := n) (by omega) with h | h
  · change n = 2 * m + 1 at h
    rw [h]
    exact pair_le_odd k m i hm (by omega)
  · change n = 2 * m + 2 at h
    rw [h]
    exact pair_le_even k m i hm (by omega)

private theorem pair_le (k n i : Nat) (hn : 2 * k + 1 ≤ n) (hi : i ≤ n) :
    (n - k) * pairChoose n k i * (half n + 1 - k) ≤
      (k + 1) * pairChoose n (k + 1) i * (2 * half n + 2 - k) := by
  by_cases h : i ≤ n - i
  · exact pair_le_lower k n i hn h
  · have hh := pair_le_lower k n (n - i) hn (by omega)
    simpa only [pair_reflect hi] using hh

private theorem pair_lt_zero (k n : Nat) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (n - k) * pairChoose n k 0 * (half n + 1 - k) <
      (k + 1) * pairChoose n (k + 1) 0 * (2 * half n + 2 - k) := by
  simp only [pairChoose, Nat.sub_zero, choose_zero (show 0 < k by omega),
    choose_zero (show 0 < k + 1 by omega), Nat.zero_add]
  have hr : (k + 1) * natChoose n (k + 1) = (n - k) * natChoose n k := by
    simpa only [mul_comm] using choose_right n k
  rw [hr]
  have hd : half n + 1 - k < 2 * half n + 2 - k := by unfold half; omega
  exact Nat.mul_lt_mul_of_pos_left hd (Nat.mul_pos (by omega) (choose_pos (by omega)))

private theorem sumTo_eq (n : Nat) (f : Nat → Nat) :
    sumTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Finset.sum_range_succ, ih]

private theorem fVector_twice (n k : Nat) (P : SimplePolytopeH n) :
    2 * fVector n P k = ∑ i ∈ Finset.range (n + 1), pairChoose n k i * P.h i := by
  have href : fVector n P k =
      ∑ i ∈ Finset.range (n + 1), natChoose (n - i) k * P.h i := by
    calc
      fVector n P k = ∑ i ∈ Finset.range (n + 1), natChoose i k * P.h i := sumTo_eq n _
      _ = ∑ i ∈ Finset.range (n + 1), natChoose (n - i) k * P.h (n - i) := by
        symm
        simpa using Finset.sum_range_reflect (fun i => natChoose i k * P.h i) (n + 1)
      _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [P.h_symm i (by have := Finset.mem_range.mp hi; omega)]
  rw [two_mul]
  conv_lhs => rhs; rw [href]
  rw [fVector, sumTo_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pairChoose, Nat.add_mul]

private theorem weighted_sum (n k a : Nat) (P : SimplePolytopeH n) :
    a * (2 * fVector n P k) =
      ∑ i ∈ Finset.range (n + 1), (a * pairChoose n k i) * P.h i := by
  rw [fVector_twice, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (Nat.mul_assoc _ _ _).symm

private theorem nikulin_ineq (k n : Nat) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (P : SimplePolytopeH n) :
    (n - k) * fVector n P k * nikulinDen k n < fVector n P (k + 1) * nikulinNum k n := by
  let d := half n + 1 - k
  let c := 2 * half n + 2 - k
  have hsum : ((n - k) * d) * (2 * fVector n P k) <
      ((k + 1) * c) * (2 * fVector n P (k + 1)) := by
    rw [weighted_sum, weighted_sum]
    apply Finset.sum_lt_sum
    · intro i hi
      have h := pair_le k n i hn (by have := Finset.mem_range.mp hi; omega)
      simpa only [d, c, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_right (P.h i) h
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [P.h_zero, Nat.mul_one, Nat.one_mul, d, c, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        using pair_lt_zero k n hk hn
  have hs : (n - k) * d * fVector n P k < (k + 1) * c * fVector n P (k + 1) := by
    nlinarith only [hsum]
  have hclosed : nikulinNum k n * d = (k + 1) * c * nikulinDen k n := closed k n hn
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
  calc
    (n - k) * fVector n P k * nikulinDen k n * d =
        ((n - k) * d * fVector n P k) * nikulinDen k n := by ring
    _ < ((k + 1) * c * fVector n P (k + 1)) * nikulinDen k n :=
      Nat.mul_lt_mul_of_pos_right hs (den_pos k n hn)
    _ = fVector n P (k + 1) * (nikulinNum k n * d) := by rw [hclosed]; ring
    _ = _ := by ring

private theorem barrier (k n₀ C : Nat) (hk : 1 ≤ k) (hn₀ : 2 * k + 1 ≤ n₀)
    (hbase : nikulinNum k n₀ ≤ C * nikulinDen k n₀)
    (n : Nat) (hn : n₀ ≤ n) (P : SimplePolytopeH n) :
    (n - k) * fVector n P k < C * fVector n P (k + 1) := by
  have hbound : nikulinNum k n ≤ C * nikulinDen k n := by
    apply le_of_mul_le_mul_right _ (den_pos k n₀ hn₀)
    calc
      nikulinNum k n * nikulinDen k n₀ ≤ nikulinNum k n₀ * nikulinDen k n :=
        compare_dimensions k n₀ n hn₀ hn
      _ ≤ (C * nikulinDen k n₀) * nikulinDen k n := Nat.mul_le_mul_right _ hbase
      _ = C * nikulinDen k n * nikulinDen k n₀ := by ring
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (nikulinDen k n))
  calc
    (n - k) * fVector n P k * nikulinDen k n < fVector n P (k + 1) * nikulinNum k n :=
      nikulin_ineq k n hk (hn₀.trans hn) P
    _ ≤ fVector n P (k + 1) * (C * nikulinDen k n) := Nat.mul_le_mul_left _ hbound
    _ = C * fVector n P (k + 1) * nikulinDen k n := by ring

end OMA.S_mo_141165_aux

open OMA.S_mo_141165 OMA.S_mo_141165_aux in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_141165.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k n hk hn
    exact ⟨den_pos k n hn, nikulin_ineq k n hk hn⟩
  · intro k m _ hm
    exact ⟨closed_odd k m hm, closed_even k m⟩
  · intro k n _ hn
    exact compare_dimensions k n (n + 1) hn (by omega)
  · exact barrier 1 5 5 (by decide) (by decide) (by decide)
  · exact barrier 3 7 24 (by decide) (by decide) (by decide)
  · exact barrier 5 13 27 (by decide) (by decide) (by decide)
  · refine ⟨⟨fun i => match i with | 0 => 1 | 1 => 9 | 2 => 9 | 3 => 1 | _ => 0, rfl, ?_⟩,
      rfl, rfl, rfl, rfl⟩
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  · refine ⟨⟨fun i => match i with | 0 => 1 | 1 => 116 | 2 => 366 | 3 => 116 | 4 => 1 | _ => 0,
      rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
    intro i hi
    rcases i with _ | _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
