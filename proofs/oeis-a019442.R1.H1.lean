import OMAReductions.R_oeis_a019442_R1
import Mathlib

/-! Paley's first construction: for a prime `p ≡ 3 (mod 4)` the matrix indexed by
`Option (ZMod p)` with first row `1`, first column `-1` below it, and core
`[x = y] + (quadraticChar (ZMod p)) (x - y)` (with `(quadraticChar (ZMod p))` the quadratic character) is a Hadamard matrix. -/

namespace PaleyA019442

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma hF (hp : 3 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

lemma chi_neg_one (hp4 : p % 4 = 3) : (quadraticChar (ZMod p)) (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
  omega

lemma chi_pm {a : ZMod p} (ha : a ≠ 0) : (quadraticChar (ZMod p)) a = 1 ∨ (quadraticChar (ZMod p)) a = -1 := quadraticChar_dichotomy ha

lemma chi_sq {a : ZMod p} (ha : a ≠ 0) : (quadraticChar (ZMod p)) a * (quadraticChar (ZMod p)) a = 1 := by
  rcases chi_pm ha with h | h <;> rw [h] <;> norm_num

lemma sum_shift (hp : 3 < p) (hp4 : p % 4 = 3) {c : ZMod p} (hc : c ≠ 0) :
    ∑ y : ZMod p, (quadraticChar (ZMod p)) y * (quadraticChar (ZMod p)) (y + c) = -1 := by
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-c) hnc) (fun y => (quadraticChar (ZMod p)) y * (quadraticChar (ZMod p)) (y + c))]
  have hJ : jacobiSum (quadraticChar (ZMod p)) (quadraticChar (ZMod p)) = 1 := by
    have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one (hF hp))
    rw [(quadraticChar_isQuadratic (ZMod p)).inv, chi_neg_one hp4] at h
    simpa using h
  have e : ∀ x : ZMod p, (quadraticChar (ZMod p)) ((Equiv.mulLeft₀ (-c) hnc) x) * (quadraticChar (ZMod p)) ((Equiv.mulLeft₀ (-c) hnc) x + c) =
      (quadraticChar (ZMod p)) (-1) * ((quadraticChar (ZMod p)) x * (quadraticChar (ZMod p)) (1 - x)) := by
    intro x
    show (quadraticChar (ZMod p)) (-c * x) * (quadraticChar (ZMod p)) (-c * x + c) = _
    have h1 : -c * x + c = c * (1 - x) := by ring
    have h2 : -c * x = (-1) * (c * x) := by ring
    rw [h1, h2, map_mul, map_mul, map_mul]
    have := chi_sq hc
    linear_combination ((quadraticChar (ZMod p)) (-1) * (quadraticChar (ZMod p)) x * (quadraticChar (ZMod p)) (1 - x)) * this
  simp only [e]
  rw [← Finset.mul_sum]
  have : ∑ x : ZMod p, (quadraticChar (ZMod p)) x * (quadraticChar (ZMod p)) (1 - x) = jacobiSum (quadraticChar (ZMod p)) (quadraticChar (ZMod p)) := rfl
  rw [this, hJ, chi_neg_one hp4]; norm_num

def H : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => (if x = y then 1 else 0) + (quadraticChar (ZMod p)) (x - y)

lemma H_pm (i j : Option (ZMod p)) : H i j = 1 ∨ H i j = -1 := by
  rcases i with _ | x
  · left; rfl
  rcases j with _ | y
  · right; rfl
  show (if x = y then 1 else 0) + (quadraticChar (ZMod p)) (x - y) = 1 ∨ (if x = y then 1 else 0) + (quadraticChar (ZMod p)) (x - y) = -1
  by_cases h : x = y
  · subst h; simp
  · simp only [h, if_false, zero_add]
    exact chi_pm (sub_ne_zero.mpr h)

lemma sum_chi_sub (hp : 3 < p) (x : ZMod p) : ∑ y : ZMod p, (quadraticChar (ZMod p)) (x - y) = 0 := by
  have h := Equiv.sum_comp (Equiv.subLeft x) (fun y => (quadraticChar (ZMod p)) y)
  simp only [Equiv.subLeft_apply] at h
  rw [h]
  exact quadraticChar_sum_zero (hF hp)

lemma row_sum (hp : 3 < p) (x : ZMod p) :
    ∑ y : ZMod p, ((if x = y then (1 : ℤ) else 0) + (quadraticChar (ZMod p)) (x - y)) = 1 := by
  rw [Finset.sum_add_distrib, sum_chi_sub hp]; simp

lemma rows (hp : 3 < p) (hp4 : p % 4 = 3) (a b : Option (ZMod p)) :
    ∑ k, H a k * H b k = if a = b then ((p : ℤ) + 1) else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have : ∀ k, H a k * H a k = 1 := fun k => by rcases H_pm a k with h | h <;> rw [h] <;> norm_num
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card]
    simp
    try ring
  rw [if_neg hab]
  rw [Fintype.sum_option]
  rcases a with _ | x <;> rcases b with _ | x'
  · exact absurd rfl hab
  · show 1 * (-1) + ∑ y : ZMod p, 1 * ((if x' = y then 1 else 0) + (quadraticChar (ZMod p)) (x' - y)) = 0
    simp only [one_mul]; rw [row_sum hp]; norm_num
  · show (-1) * 1 + ∑ y : ZMod p, ((if x = y then 1 else 0) + (quadraticChar (ZMod p)) (x - y)) * 1 = 0
    simp only [mul_one]; rw [row_sum hp]; norm_num
  · have hxx : x ≠ x' := fun h => hab (by rw [h])
    show (-1) * (-1) + ∑ y : ZMod p, ((if x = y then (1 : ℤ) else 0) + (quadraticChar (ZMod p)) (x - y)) *
      ((if x' = y then 1 else 0) + (quadraticChar (ZMod p)) (x' - y)) = 0
    have expand : ∀ y : ZMod p, ((if x = y then (1 : ℤ) else 0) + (quadraticChar (ZMod p)) (x - y)) *
        ((if x' = y then 1 else 0) + (quadraticChar (ZMod p)) (x' - y)) =
        (if x = y then (if x' = y then 1 else 0) else 0) + (if x = y then (quadraticChar (ZMod p)) (x' - y) else 0) +
          (if x' = y then (quadraticChar (ZMod p)) (x - y) else 0) + (quadraticChar (ZMod p)) (x - y) * (quadraticChar (ZMod p)) (x' - y) := by
      intro y; split_ifs <;> ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hS : ∑ y : ZMod p, (quadraticChar (ZMod p)) (x - y) * (quadraticChar (ZMod p)) (x' - y) = -1 := by
      rw [← Equiv.sum_comp (Equiv.subLeft x) (fun y => (quadraticChar (ZMod p)) (x - y) * (quadraticChar (ZMod p)) (x' - y))]
      have : ∀ z : ZMod p, (quadraticChar (ZMod p)) (x - (Equiv.subLeft x) z) * (quadraticChar (ZMod p)) (x' - (Equiv.subLeft x) z) =
          (quadraticChar (ZMod p)) z * (quadraticChar (ZMod p)) (z + (x' - x)) := by
        intro z; simp only [Equiv.subLeft_apply]; congr 2 <;> ring
      simp only [this]
      exact sum_shift hp hp4 (sub_ne_zero.mpr (Ne.symm hxx))
    rw [hS, if_neg (Ne.symm hxx)]
    have hneg : (quadraticChar (ZMod p)) (x - x') = - (quadraticChar (ZMod p)) (x' - x) := by
      rw [show x - x' = (-1) * (x' - x) by ring, map_mul, chi_neg_one hp4]; ring
    rw [hneg]; ring

end PaleyA019442

open OMA.S_oeis_a019442 PaleyA019442 in
theorem OMA.solution : OMA.R_oeis_a019442_R1.H1 := by
  intro p hp3 hp hp8
  have := Fact.mk hp
  have hp4 : p % 4 = 3 := by omega
  have hcard : Fintype.card (Option (ZMod p)) = p + 1 := by simp [ZMod.card]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨Matrix.of fun i j => H (e.symm i) (e.symm j), fun i j => H_pm _ _, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [e.symm.sum_comp (fun k => H (e.symm i) k * H (e.symm j) k), rows hp3 hp4]
  by_cases hij : i = j
  · subst hij; simp
  · have : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [hij, this]
