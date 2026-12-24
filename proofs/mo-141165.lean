import OMAStatements.S_mo_141165
import Mathlib

open OMA.S_mo_141165
open Finset

namespace OMA.P_mo_141165

@[simp] theorem choose_eq (n k : ℕ) : natChoose n k = n.choose k := by
  induction n generalizing k <;> cases k <;> simp_all [natChoose, Nat.choose_succ_succ]

theorem face (n : ℕ) (P : SimplePolytopeH n) (k : ℕ) :
    fVector n P k = ∑ i ∈ range (n+1), i.choose k * P.h i := by
  suffices ∀ m (f : ℕ → ℕ), sumTo m f = ∑ i ∈ range (m+1), f i by
    simp [fVector, this]
  intro m f
  induction m with
  | zero => simp [sumTo]
  | succ m ih => rw [sumTo, sum_range_succ, ih]

def c (i k : ℕ) : ℤ := i.choose k

theorem cstep (i k : ℕ) :
    (↑k + 1 : ℤ) * c i (k+1) = (↑i - ↑k) * c i k := by
  by_cases h : k ≤ i
  · have e := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_succ_right_eq i k)
    simpa [c, Nat.cast_sub h, mul_comm] using e
  · have h₁ : i < k := by omega
    have h₂ : i < k+1 := by omega
    simp [c, Nat.choose_eq_zero_of_lt h₁, Nat.choose_eq_zero_of_lt h₂]

def gap (i j a b k : ℕ) : ℤ :=
  (c i (k+1) + c j (k+1)) * (c a k + c b k) -
    (c i k + c j k) * (c a (k+1) + c b (k+1))

theorem pair (i j a b k : ℕ) (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j)
    (hs : i+j = a+b) (hkb : k ≤ b) :
    0 ≤ gap i j a b k ∧ (i < a → i.choose k < j.choose k → 0 < gap i j a b k) := by
  have ha : c i k ≤ c a k := by unfold c; exact_mod_cast Nat.choose_le_choose k hia
  have hb : c b k ≤ c j k := by unfold c; exact_mod_cast Nat.choose_le_choose k hbj
  have hc : c i k ≤ c j k := by unfold c; exact_mod_cast Nat.choose_le_choose k (hia.trans (hab.trans hbj))
  have hd : (j : ℤ) = ↑a + ↑b - ↑i := by omega
  have he : (↑k + 1 : ℤ) * gap i j a b k =
      (↑a - ↑i) * (c j k - c i k) * (c a k + c b k) +
      (↑b - ↑a) * (c a k * (c j k - c b k) + c b k * (c a k - c i k)) := by
    rw [gap, mul_sub, ← mul_assoc, mul_left_comm ((↑k : ℤ) + 1) (c i k + c j k)]
    simp only [mul_add, cstep]
    rw [hd]
    ring
  have hx : 0 ≤ (↑a : ℤ) - ↑i := by omega
  have hy : 0 ≤ (↑b : ℤ) - ↑a := by omega
  have hf : 0 ≤ c a k * (c j k - c b k) + c b k * (c a k - c i k) := by
    exact add_nonneg (mul_nonneg (by unfold c; positivity) (sub_nonneg.mpr hb))
      (mul_nonneg (by unfold c; positivity) (sub_nonneg.mpr ha))
  have hk : (0 : ℤ) < ↑k + 1 := by positivity
  refine ⟨nonneg_of_mul_nonneg_left (?_) hk, fun hi hj => (mul_pos_iff_of_pos_left hk).mp ?_⟩
  · rw [mul_comm, he]
    exact add_nonneg (mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hc)) (by unfold c; positivity))
      (mul_nonneg hy hf)
  · rw [he]
    have hj' : c i k < c j k := by unfold c; exact_mod_cast hj
    have hbpos : 0 < c b k := by unfold c; exact_mod_cast Nat.choose_pos hkb
    have hp : 0 < c a k + c b k :=
      add_pos_of_nonneg_of_pos (by unfold c; positivity) hbpos
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by omega) (sub_pos.mpr hj')) hp) (mul_nonneg hy hf)

def mid (n k : ℕ) : ℕ := (n/2).choose k + ((n+1)/2).choose k

theorem pairedFace (n : ℕ) (P : SimplePolytopeH n) (k : ℕ) :
    ∑ i ∈ range (n+1), (i.choose k + (n-i).choose k) * P.h i = 2 * fVector n P k := by
  rw [face, two_mul]
  simp only [add_mul, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => i.choose k * P.h i) (n+1)]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  rw [P.h_symm i (by have := mem_range.mp hi; omega)]

theorem strictMid (k n : ℕ) (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) (P : SimplePolytopeH n) :
    fVector n P k * mid n (k+1) < fVector n P (k+1) * mid n k := by
  let a := n/2
  let b := (n+1)/2
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hs : a+b = n := by dsimp [a,b]; omega
  have hkb : k ≤ b := by dsimp [b]; omega
  let F (r i : ℕ) := (i.choose r + (n-i).choose r) * P.h i
  have hsum : (∑ i ∈ range (n+1), F k i * mid n (k+1)) <
      ∑ i ∈ range (n+1), F (k+1) i * mid n k := by
    apply sum_lt_sum
    · intro i hi
      have hi := mem_range.mp hi
      have hg : 0 ≤ gap i (n-i) a b k := by
        by_cases h : i ≤ a
        · exact (pair i (n-i) a b k h hab (by omega) (by omega) hkb).1
        · have h' := (pair (n-i) i a b k (by omega) hab (by
            dsimp [a,b] at *; omega) (by omega) hkb).1
          simpa only [gap, add_comm (c (n-i) _)] using h'
      have hh := sub_nonneg.mp hg
      unfold c at hh
      have hc : (i.choose k + (n-i).choose k) * mid n (k+1) ≤
          (i.choose (k+1) + (n-i).choose (k+1)) * mid n k := by
        unfold mid
        exact_mod_cast hh
      simpa only [F, mul_right_comm] using Nat.mul_le_mul_right (P.h i) hc
    · refine ⟨0, by simp, ?_⟩
      have hzero : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
      have hg := (pair 0 n a b k (by omega) hab (by omega) (by omega) hkb).2
        (by dsimp [a]; omega) (by rwa [hzero])
      have hh := sub_pos.mp hg
      unfold c at hh
      have hc : ((0 : ℕ).choose k + n.choose k) * mid n (k+1) <
          ((0 : ℕ).choose (k+1) + n.choose (k+1)) * mid n k := by
        unfold mid
        exact_mod_cast hh
      simpa [F, P.h_zero] using hc
  simp only [← sum_mul] at hsum
  change (∑ i ∈ range (n+1), (i.choose k + (n-i).choose k) * P.h i) * mid n (k+1) <
    (∑ i ∈ range (n+1), (i.choose (k+1) + (n-i).choose (k+1)) * P.h i) * mid n k at hsum
  rw [pairedFace, pairedFace, mul_assoc, mul_assoc] at hsum
  exact lt_of_mul_lt_mul_left' hsum

theorem positiveDen (k n : ℕ) (hn : 2*k+1 ≤ n) : 0 < nikulinDen k n := by
  simp only [nikulinDen, choose_eq]
  have := Nat.choose_pos (n := (n+1)/2) (k := k+1) (by omega)
  omega

theorem strictBound (k n : ℕ) (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) (P : SimplePolytopeH n) :
    (n-k) * fVector n P k * nikulinDen k n < fVector n P (k+1) * nikulinNum k n := by
  have h := mul_lt_mul_of_pos_left (strictMid k n hk hn P) (show 0 < n-k by omega)
  simpa only [nikulinNum, nikulinDen, choose_eq, mid, mul_left_comm, mul_assoc] using h

def q (k n : ℕ) : ℕ := (n+1)/2-k

theorem closed (k n : ℕ) (hn : 2*k+1 ≤ n) :
    nikulinNum k n * q k n = (k+1) * (2*((n+1)/2)-k) * nikulinDen k n := by
  let a := n/2
  let b := (n+1)/2
  have hnk : k ≤ n := by omega
  have hbk : k ≤ b := by dsimp [b]; omega
  have hbbk : k ≤ 2*b := by omega
  have he : (↑k + 1 : ℤ) * (c a (k+1) + c b (k+1)) =
      (↑a - ↑k) * c a k + (↑b - ↑k) * c b k := by rw [mul_add, cstep, cstep]
  simp only [nikulinNum, nikulinDen, q, choose_eq]
  change (n-k)*(a.choose k+b.choose k)*(b-k) =
    (k+1)*(2*b-k)*(a.choose (k+1)+b.choose (k+1))
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hnk, Nat.cast_sub hbk, Nat.cast_sub hbbk]
  change ((n:ℤ)-k)*(c a k+c b k)*((b:ℤ)-k) =
    (↑k+1)*(2*↑b-↑k)*(c a (k+1)+c b (k+1))
  rw [mul_right_comm ((↑k : ℤ) + 1), he]
  by_cases hab : a = b
  · have hn' : (n : ℤ) = 2*↑b := by dsimp [a,b] at *; omega
    rw [hn', hab]
    ring
  · have ha : a+1 = b := by dsimp [a,b] at *; omega
    have ha' : (a : ℤ) = ↑b-1 := by omega
    have hn' : (n : ℤ) = 2*↑b-1 := by dsimp [a,b] at *; omega
    have h := Nat.choose_mul_succ_eq a k
    rw [ha] at h
    have h' : c a k * (b:ℤ) = c b k * ((b:ℤ)-k) := by
      unfold c
      exact_mod_cast (show (↑(a.choose k * b) : ℤ) = ↑(b.choose k * (b-k)) from congrArg Int.ofNat h)
    rw [hn', ha']
    linear_combination h'

def factor (k t : ℕ) : ℕ := 2*(k+1)*t + (k+1)*k

theorem scaled (k n : ℕ) (hn : 2*k+1 ≤ n) :
    nikulinNum k n * q k n = factor k (q k n) * nikulinDen k n := by
  rw [closed k n hn]
  have he : 2*((n+1)/2)-k = 2*q k n + k := by unfold q; omega
  rw [he]
  unfold factor
  ring

theorem monotoneStep (k n : ℕ) (hn : 2*k+1 ≤ n) :
    nikulinNum k (n+1) * nikulinDen k n ≤ nikulinNum k n * nikulinDen k (n+1) := by
  let t := q k n
  let u := q k (n+1)
  have ht : 0 < t := by dsimp [t,q]; omega
  have htu : t ≤ u := by dsimp [t,u,q]; omega
  have hu : 0 < u := ht.trans_le htu
  have hm : factor k u * t ≤ factor k t * u := by
    unfold factor
    calc
      _ = 2*(k+1)*(t*u) + (k+1)*k*t := by ring
      _ ≤ 2*(k+1)*(t*u) + (k+1)*k*u := Nat.add_le_add_left (Nat.mul_le_mul_left _ htu) _
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos ht hu)
  calc
    _ = nikulinNum k (n+1) * u * (nikulinDen k n * t) := by ring
    _ = factor k u * t * (nikulinDen k n * nikulinDen k (n+1)) := by
      rw [show nikulinNum k (n+1) * u = _ from scaled k (n+1) (by omega)]
      ring
    _ ≤ factor k t * u * (nikulinDen k n * nikulinDen k (n+1)) := Nat.mul_le_mul_right _ hm
    _ = nikulinNum k n * t * (nikulinDen k (n+1) * u) := by
      rw [show nikulinNum k n * t = _ from scaled k n hn]
      ring
    _ = _ := by ring

theorem cap (k n L : ℕ) (hk : 1 ≤ k) (hn : 2*k+1 ≤ n)
    (h : factor k (q k n) ≤ L * q k n) (P : SimplePolytopeH n) :
    (n-k)*fVector n P k < L*fVector n P (k+1) := by
  have hden := positiveDen k n hn
  have hq : 0 < q k n := by unfold q; omega
  have hnum : nikulinNum k n ≤ L*nikulinDen k n := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [scaled k n hn, mul_right_comm]
    exact Nat.mul_le_mul_right _ h
  apply lt_of_mul_lt_mul_right'
  calc
    _ < fVector n P (k+1)*nikulinNum k n := strictBound k n hk hn P
    _ ≤ fVector n P (k+1)*(L*nikulinDen k n) := Nat.mul_le_mul_left _ hnum
    _ = _ := by ring

end OMA.P_mo_141165

open OMA.P_mo_141165

theorem OMA.solution : type_of% @OMA.S_mo_141165.main := by
  refine ⟨fun k n hk hn => ⟨positiveDen k n hn, strictBound k n hk hn⟩,
    ?_, fun k n _ hn => monotoneStep k n hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m _ hkm
    have h₁ : (2*m+1+1)/2 = m+1 := by omega
    have h₂ : (2*m+2+1)/2 = m+1 := by omega
    constructor
    · simpa [q, h₁, mul_add] using closed k (2*m+1) (by omega)
    · simpa [q, h₂, mul_add] using closed k (2*m+2) (by omega)
  · intro n hn P
    apply cap 1 n 5 (by decide) (by omega) _ P
    simp [factor, q]
    omega
  · intro n hn P
    apply cap 3 n 24 (by decide) (by omega) _ P
    simp [factor, q]
    omega
  · intro n hn P
    apply cap 5 n 27 (by decide) (by omega) _ P
    simp [factor, q]
    omega
  · refine ⟨⟨fun i => if i = 0 ∨ i = 3 then 1 else 9, by decide, ?_⟩, ?_⟩
    · intro i hi
      interval_cases i <;> decide
    · decide
  · refine ⟨⟨fun i => if i = 0 ∨ i = 4 then 1 else if i = 2 then 366 else 116,
      by decide, ?_⟩, ?_⟩
    · intro i hi
      interval_cases i <;> decide
    · decide
