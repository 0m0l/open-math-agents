import OMAStatements.S_mo_431076
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.S_mo_431076

private lemma parity_add_right {n : ℕ} (d u v : Word n) :
    parity d (u+v) = parity d u + parity d v := by
  simp only [parity, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma parity_comm {n : ℕ} (d v : Word n) : parity d v = parity v d := by
  simp only [parity, mul_comm]

private lemma character_add_right {n : ℕ} (d u v : Word n) :
    character d (u+v) = character d u * character d v := by
  rw [character, parity_add_right]
  unfold character
  generalize parity d u = a
  generalize parity d v = b
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have cases01 (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases cases01 a with rfl | rfl <;> rcases cases01 b with rfl | rfl <;> simp [h11]

private lemma character_add_left {n : ℕ} (d e v : Word n) :
    character (d+e) v = character d v * character e v := by
  simpa only [character, parity_comm v] using character_add_right v d e

private lemma character_zero_right {n : ℕ} (d : Word n) : character d 0 = 1 := by
  simp [character, parity]

private lemma character_sum {n : ℕ} (v : Word n) :
    (∑ d, character d v) = if v = 0 then (Fintype.card (Word n) : ℝ) else 0 := by
  classical
  by_cases hv : v = 0
  · simp [hv, character_zero_right]
  · rw [if_neg hv]
    have hpoint : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hpoint
    let e : Word n := Pi.single i 1
    have hvone : v i = 1 := by
      generalize he : v i = a at hi ⊢
      fin_cases a
      · exact (hi rfl).elim
      · rfl
    have he : parity e v = 1 := by
      unfold parity
      rw [Finset.sum_eq_single i]
      · simpa [e] using hvone
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · simp
    have hminus : character e v = -1 := by simp [character, he]
    have hshift : (∑ d, character (d+e) v) = ∑ d, character d v :=
      Equiv.sum_comp (Equiv.addRight e) fun d => character d v
    simp only [character_add_left, hminus, mul_neg, mul_one, Finset.sum_neg_distrib] at hshift
    linarith

private lemma self_add_eq_zero {n : ℕ} (x : Word n) : x+x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> decide

private lemma add_add_eq_zero_iff {n : ℕ} (x y v : Word n) :
    x+y+v = 0 ↔ y = x+v := by
  constructor
  · intro h
    calc
      y = (x+y+v)+(x+v) := by
        calc
          y = y + (x+x) + (v+v) := by simp [self_add_eq_zero]
          _ = _ := by ac_rfl
      _ = x+v := by rw [h, zero_add]
  · rintro rfl
    calc
      x+(x+v)+v = (x+x)+(v+v) := by ac_rfl
      _ = 0 := by simp [self_add_eq_zero]

private lemma correlation_count {n : ℕ} (S : Finset (Word n)) (x v : Word n) :
    (∑ y ∈ S, if x+y+v=0 then (1:ℝ) else 0) =
      if x+v ∈ S then 1 else 0 := by
  simp only [add_add_eq_zero_iff]
  by_cases h : x+v ∈ S
  · rw [if_pos h, Finset.sum_eq_single (x+v)]
    · simp
    · intro y _ hy
      exact if_neg hy
    · exact (· h |>.elim)
  · rw [if_neg h, Finset.sum_eq_zero]
    intro y hy
    apply if_neg
    rintro rfl
    contradiction

private lemma character_moment {n : ℕ} (S : Finset (Word n)) (v : Word n) :
    (∑ d, outcome S d * character d v) =
      ((S.filter fun x => x+v ∈ S).card : ℝ) / S.card := by
  let N : ℝ := Fintype.card (Word n)
  have hN : N ≠ 0 := by
    change (Fintype.card (Word n) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : Word n)⟩).ne'
  have hsum :
      (∑ d, (∑ x ∈ S, character d x)^2 * character d v) =
        N * ((S.filter fun x => x+v ∈ S).card : ℝ) := by
    calc
      _ = ∑ d, ∑ x ∈ S, ∑ y ∈ S, character d (x+y+v) := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum, character_add_right]
        simp only [mul_comm]
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ d, character d (x+y+v) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = N * ∑ x ∈ S, ∑ y ∈ S, if x+y+v=0 then (1:ℝ) else 0 := by
        simp only [character_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        split <;> simp [N]
      _ = N * ((S.filter fun x => x+v ∈ S).card : ℝ) := by
        rw [show ((S.filter fun x => x+v ∈ S).card : ℝ) =
            ∑ x ∈ S, if x+v ∈ S then (1:ℝ) else 0 by
          rw [← Finset.sum_filter]
          simp]
        simp only [correlation_count]
  simp only [outcome, div_mul_eq_mul_div, ← Finset.sum_div]
  change (∑ d, (∑ x ∈ S, character d x)^2 * character d v) / (N * S.card) = _
  rw [hsum, mul_div_mul_left _ _ hN]

private lemma pair_outcome {n : ℕ} {x y d : Word n} (hxy : x ≠ y) :
    outcome {x,y} d = if parity d (x+y) = 0 then 2 / (Fintype.card (Word n) : ℝ) else 0 := by
  have hmem : x ∉ ({y} : Finset (Word n)) := by simpa using hxy
  rw [outcome, Finset.sum_insert hmem, Finset.sum_singleton,
    Finset.card_insert_of_notMem hmem, Finset.card_singleton]
  have hchar := character_add_right d x y
  unfold character at *
  split_ifs at *
  all_goals norm_num at hchar
  all_goals ring

private lemma outcome_nonneg {n : ℕ} (S : Finset (Word n)) (d : Word n) :
    0 ≤ outcome S d := by
  unfold outcome
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by exact_mod_cast Nat.zero_le _)
    (by exact_mod_cast Nat.zero_le _))

private lemma normalized {n : ℕ} (S : Finset (Word n)) (hS : S.Nonempty) :
    (∑ d, outcome S d) = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simpa [character_zero_right, hcard] using character_moment S 0

private lemma pair_period {n : ℕ} {x y v : Word n} (hxy : x ≠ y) :
    (∀ d, outcome {x,y} d ≠ 0 → parity d v = 0) ↔ v = 0 ∨ v = x+y := by
  constructor
  · intro horth
    by_contra! hv
    have hcancel (a b : Word n) (h : a+v = b) : v = a+b := by
      calc
        v = a+(a+v) := by rw [← add_assoc, self_add_eq_zero, zero_add]
        _ = a+b := by rw [h]
    have hfilter : ({x,y} : Finset (Word n)).filter (fun a => a+v ∈ ({x,y} : Finset (Word n))) =
        ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ⟨hx | hy, h | h⟩ <;> subst a
      · exact hv.1 ((hcancel x x h).trans (self_add_eq_zero x))
      · exact hv.2 (hcancel x y h)
      · exact hv.2 ((hcancel y x h).trans (add_comm y x))
      · exact hv.1 ((hcancel y y h).trans (self_add_eq_zero y))
    have htot : (∑ d, outcome {x,y} d * character d v) = 1 := by
      rw [← normalized {x,y} (by simp)]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hout : outcome {x,y} d = 0
      · simp [hout]
      · simp [character, horth d hout]
    have hm := character_moment ({x,y} : Finset (Word n)) v
    rw [hfilter, Finset.card_empty, Nat.cast_zero, zero_div] at hm
    exact zero_ne_one (hm.symm.trans htot)
  · rintro (rfl | rfl) d hout
    · simp [parity]
    · by_contra hp
      exact hout (by rw [pair_outcome hxy, if_neg hp])

private lemma full_fiber : squareFiber 21 21 1 = {1,8,13,20} := by decide

private lemma high_bit_four :
    outcome ((squareFiber 21 21 1).image (bits 5)) (bits 5 16) = 1/32 := by
  have hcard : ((squareFiber 21 21 1).image (bits 5)).card = 4 := by decide
  have hd1 : parity (bits 5 16) (bits 5 1) = 0 := by decide
  have hd8 : parity (bits 5 16) (bits 5 8) = 0 := by decide
  have hd13 : parity (bits 5 16) (bits 5 13) = 0 := by decide
  have hd20 : parity (bits 5 16) (bits 5 20) = 1 := by decide
  have h1 : bits 5 1 ∉ ({bits 5 8, bits 5 13, bits 5 20} : Finset (Word 5)) := by decide
  have h8 : bits 5 8 ∉ ({bits 5 13,bits 5 20} : Finset (Word 5)) := by decide
  have h13 : bits 5 13 ∉ ({bits 5 20} : Finset (Word 5)) := by decide
  rw [outcome, hcard, full_fiber]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.sum_insert h1,
    Finset.sum_insert h8, Finset.sum_insert h13, Finset.sum_singleton]
  norm_num [character, hd1, hd8, hd13, hd20, Fintype.card_fun, ZMod.card]

private lemma half_fiber_one : squareFiber 21 11 1 = {1,8} := by decide

private lemma half_fiber_four : squareFiber 21 11 4 = {2,5} := by decide

private lemma distinct_masks : bits 5 1 + bits 5 8 ≠ bits 5 2 + bits 5 5 := by decide

private lemma no_shared_period (v : Word 5)
    (hone : ∀ d, outcome ((squareFiber 21 11 1).image (bits 5)) d ≠ 0 → parity d v = 0)
    (hfour : ∀ d, outcome ((squareFiber 21 11 4).image (bits 5)) d ≠ 0 → parity d v = 0) :
    v = 0 := by
  rw [half_fiber_one, Finset.image_insert, Finset.image_singleton] at hone
  rw [half_fiber_four, Finset.image_insert, Finset.image_singleton] at hfour
  rcases (pair_period (by decide : bits 5 1 ≠ bits 5 8)).mp hone with hv | hv
  · exact hv
  · rcases (pair_period (by decide : bits 5 2 ≠ bits 5 5)).mp hfour with hw | hw
    · exact hw
    · exact (distinct_masks (hv.symm.trans hw)).elim

end OMA.S_mo_431076

open OMA.S_mo_431076 in
theorem OMA.solution : type_of% @OMA.S_mo_431076.main := by
  exact ⟨fun _ S hS => ⟨outcome_nonneg S, normalized S hS, character_moment S⟩,
    fun _ _ _ _ hxy => pair_outcome hxy, fun _ _ _ _ hxy => pair_period hxy,
    ⟨full_fiber, by decide, high_bit_four⟩,
    ⟨half_fiber_one, half_fiber_four, distinct_masks, no_shared_period⟩⟩
