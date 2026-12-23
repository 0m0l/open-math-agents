import OMAStatements.S_arxiv_2101_01674
import Mathlib

namespace OMA.P2101
open Finset

lemma pairsum (w : ℂ) (s : ℕ) (hs : s ≤ 1) : ∀ p : ℕ,
    ∑ n ∈ range (2 * p), (if n % 2 = s then w ^ n else 0) =
      ∑ k ∈ range p, w ^ s * (w ^ 2) ^ k := by
  intro p
  induction p with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have h1 : (2 * q) % 2 = 0 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    interval_cases s
    · rw [if_pos h1, if_neg (by omega)]
      ring
    · rw [if_neg (by omega), if_pos h2]
      ring

lemma split (f : ℕ → ℂ) (q : ℕ) :
    ∑ n ∈ range (2 * (q + 1)), f n =
      f 0 + f (q + 1) + ∑ i ∈ range q, (f (i + 1) + f (2 * (q + 1) - (i + 1))) := by
  rw [show 2 * (q + 1) = (q + 1) + (q + 1) by ring, sum_range_add, sum_range_succ' f q,
    sum_range_succ', sum_add_distrib]
  have : ∑ i ∈ range q, f (q + 1 + (i + 1)) =
      ∑ i ∈ range q, f ((q + 1) + (q + 1) - (i + 1)) := by
    rw [← sum_range_reflect (fun i => f (q + 1 + (i + 1))) q]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1
    omega
  rw [this, add_zero]
  ring

lemma D (p s : ℕ) (hp : 1 ≤ p) (hs : s ≤ 1) (w : ℂ) (hw : w ^ (2 * p) = 1) :
    ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), (w ^ m + w⁻¹ ^ m) =
      w ^ s * ∑ k ∈ range p, (w ^ 2) ^ k - (if 0 % 2 = s then w ^ 0 else 0)
        - (if p % 2 = s then w ^ p else 0) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have key := split (fun n => if n % 2 = s then w ^ n else 0) q
  rw [pairsum w s hs, ← mul_sum] at key
  rw [key]
  have hI : Icc 1 (q + 1 - 1) = Ico 1 (q + 1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [sum_filter, hI, sum_Ico_eq_sum_range, show q + 1 - 1 = q by omega]
  have hterm : ∀ i ∈ range q,
      (if (1 + i) % 2 = s then w ^ (1 + i) + w⁻¹ ^ (1 + i) else 0) =
        ((if (i + 1) % 2 = s then w ^ (i + 1) else 0) +
          (if (2 * (q + 1) - (i + 1)) % 2 = s then w ^ (2 * (q + 1) - (i + 1)) else 0)) := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases h : (i + 1) % 2 = s
    · rw [if_pos (by omega), if_pos h, if_pos (by omega), pow_sub₀ _ hw0 (by omega), hw,
        inv_pow, add_comm 1 i, one_mul]
    · rw [if_neg (by omega), if_neg h, if_neg (by omega), add_zero]
  rw [sum_congr rfl hterm]
  ring

lemma gen2p (p r : ℕ) (hp0 : (p : ℂ) ≠ 0) (a : ℤ) :
    Complex.exp ((a : ℂ) * r * Real.pi / p * Complex.I) ^ (2 * p) = 1 := by
  have hpinv : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
  rw [← Complex.exp_nat_mul]
  have : ((2 * p : ℕ) : ℂ) * ((a : ℂ) * r * Real.pi / p * Complex.I) =
      ((a * r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [div_eq_mul_inv]
    linear_combination (2 * (a : ℂ) * r * Real.pi * Complex.I) * hpinv
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma genp (p r : ℕ) (hp0 : (p : ℂ) ≠ 0) (a : ℂ) :
    Complex.exp (a * r * Real.pi / p * Complex.I) ^ p =
      Complex.exp (a * r * Real.pi * Complex.I) := by
  have hpinv : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [div_eq_mul_inv]
  linear_combination (a * r * Real.pi * Complex.I) * hpinv

lemma sq_ne_one (p r : ℕ) (hp0 : (p : ℂ) ≠ 0) (hrp : Nat.Coprime r p) (a : ℤ)
    (hz : ¬ (p : ℤ) ∣ a) : Complex.exp ((a : ℂ) * r * Real.pi / p * Complex.I) ^ 2 ≠ 1 := by
  intro h
  have hpinv : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  push_cast at hn
  rw [div_eq_mul_inv] at hn
  have e : ((a * r : ℤ) : ℂ) = ((n * p : ℤ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    linear_combination (p : ℂ) * hn - (2 * (a : ℂ) * r * Real.pi * Complex.I) * hpinv
  have e' : a * r = n * p := by exact_mod_cast e
  apply hz
  have : (p : ℤ) ∣ a * r := ⟨n, by rw [e']; ring⟩
  exact (Nat.isCoprime_iff_coprime.mpr hrp.symm).dvd_of_dvd_mul_right this

lemma geom0 (p : ℕ) (w : ℂ) (hw1 : w ≠ 1) (hwp : w ^ p = 1) :
    ∑ k ∈ range p, w ^ k = 0 := by
  rw [geom_sum_eq hw1 p, hwp, sub_self, zero_div]

lemma master (p r j l s : ℕ) (hp : 2 ≤ p) (hr : Odd r) (hrp : Nat.Coprime r p)
    (hj1 : 1 ≤ j) (hj : j ≤ p - 1) (hl1 : 1 ≤ l) (hl : l ≤ p - 1) (hs : s ≤ 1) :
    OMA.S_arxiv_2101_01674.Tsum p r j l s =
      (if j + l = p then (-1 : ℂ) ^ s * p else 0) - (if j = l then (p : ℂ) else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hpinv : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
  set zX := Complex.exp (((j : ℂ) + l) * r * Real.pi / p * Complex.I) with hzX
  set zY := Complex.exp (((j : ℂ) - l) * r * Real.pi / p * Complex.I) with hzY
  have E : ∀ (a : ℂ) (m : ℕ), Complex.exp (a * m * r * Real.pi / p * Complex.I) =
      Complex.exp (a * r * Real.pi / p * Complex.I) ^ m := by
    intro a m
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have iX : Complex.exp ((-(j : ℂ) - l) * r * Real.pi / p * Complex.I) = zX⁻¹ := by
    rw [hzX, ← Complex.exp_neg]
    congr 1
    ring
  have iY : Complex.exp ((-(j : ℂ) + l) * r * Real.pi / p * Complex.I) = zY⁻¹ := by
    rw [hzY, ← Complex.exp_neg]
    congr 1
    ring
  have hsum : OMA.S_arxiv_2101_01674.Tsum p r j l s =
      ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), (zX ^ m + zX⁻¹ ^ m) -
      ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), (zY ^ m + zY⁻¹ ^ m) := by
    unfold OMA.S_arxiv_2101_01674.Tsum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [E, E, E, E, iX, iY]
    ring
  have hX2p : zX ^ (2 * p) = 1 := by
    have := gen2p p r hp0 ((j : ℤ) + l)
    push_cast at this
    exact this
  have hY2p : zY ^ (2 * p) = 1 := by
    have := gen2p p r hp0 ((j : ℤ) - l)
    push_cast at this
    exact this
  have hXY : zX ^ p = zY ^ p := by
    rw [hzX, hzY, genp p r hp0, genp p r hp0]
    have : Complex.exp (((j : ℂ) + l) * r * Real.pi * Complex.I) =
        Complex.exp (((j : ℂ) - l) * r * Real.pi * Complex.I) *
          Complex.exp (((l * r : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hsum, D p s (by omega) hs zX hX2p, D p s (by omega) hs zY hY2p, hXY]
  have SX : zX ^ s * ∑ k ∈ range p, (zX ^ 2) ^ k =
      if j + l = p then (-1 : ℂ) ^ s * p else 0 := by
    by_cases hX : j + l = p
    · rw [if_pos hX]
      have hz : zX = -1 := by
        have : ((j : ℂ) + l) * r * Real.pi / p * Complex.I = (r : ℕ) * (Real.pi * Complex.I) := by
          rw [show (j : ℂ) + l = p by exact_mod_cast hX, div_eq_mul_inv]
          linear_combination ((r : ℂ) * Real.pi * Complex.I) * hpinv
        rw [hzX, this, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hr.neg_one_pow]
      rw [hz]
      simp
    · rw [if_neg hX]
      have hne : zX ^ 2 ≠ 1 := by
        have := sq_ne_one p r hp0 hrp ((j : ℤ) + l) (by
          intro hd
          have hd' : (p : ℤ) ∣ ((j : ℤ) + l) - p := dvd_sub hd dvd_rfl
          have := Int.eq_zero_of_abs_lt_dvd hd' (abs_lt.mpr ⟨by omega, by omega⟩)
          omega)
        push_cast at this
        exact this
      rw [geom0 p _ hne (by rw [← pow_mul]; exact hX2p), mul_zero]
  have SY : zY ^ s * ∑ k ∈ range p, (zY ^ 2) ^ k = if j = l then (p : ℂ) else 0 := by
    by_cases hY : j = l
    · rw [if_pos hY]
      have hz : zY = 1 := by
        rw [hzY, hY, sub_self]
        simp
      rw [hz]
      simp
    · rw [if_neg hY]
      have hne : zY ^ 2 ≠ 1 := by
        have := sq_ne_one p r hp0 hrp ((j : ℤ) - l) (by
          intro hd
          have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
          omega)
        push_cast at this
        exact this
      rw [geom0 p _ hne (by rw [← pow_mul]; exact hY2p), mul_zero]
  rw [← SX, ← SY]
  ring

end OMA.P2101

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hrp hj1 hj hl1 hl hs
  have M := OMA.P2101.master p r j l s hp hr hrp hj1 hj hl1 hl hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hne _
    rw [M, if_neg hne, sub_zero]
  · intro hpo hne hev
    have h1 := Nat.odd_iff.mp hpo
    have h2 := Nat.even_iff.mp hev
    have : j + l ≠ p := by omega
    rw [M, if_neg hne, if_neg this]
    ring
  · intro hpo heq
    have h1 := Nat.odd_iff.mp hpo
    have : j + l ≠ p := by omega
    rw [M, if_pos heq, if_neg this]
    ring
  · intro hpe hne hodd
    have h1 := Nat.even_iff.mp hpe
    have h2 := Nat.odd_iff.mp hodd
    have : j + l ≠ p := by omega
    rw [M, if_neg hne, if_neg this]
    ring
  · intro _ hne _
    rw [M, if_neg hne, sub_zero]
  · intro _ heq hs0
    subst hs0
    rw [M, if_pos heq]
    split_ifs <;> ring
  · intro _ heq hs1
    subst hs1
    rw [M, if_pos heq]
    split_ifs <;> ring
