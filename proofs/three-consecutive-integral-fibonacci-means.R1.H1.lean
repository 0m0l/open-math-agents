import OMAReductions.R_three_consecutive_integral_fibonacci_means_R1
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

-- Step three-consecutive-integral-fibonacci-means.R1.H1: hypothesis H1 of reduction three-consecutive-integral-fibonacci-means.R1
-- Credit: @sdphadke
-- Prime Frobenius for Fibonacci: F_p = (5/p) mod p, via (1+sqrt5)^p in Z[sqrt5].

open Nat Zsqrtd Finset

namespace FibPrime

/-- `(1 + √5)^n = 2^(n-1) * (L_n + F_n √5)` for `n ≥ 1`, where
`L_n = F_{n-1} + F_{n+1}` is the Lucas number. -/
lemma pow_one_add_sqrtd : ∀ n : ℕ, 1 ≤ n →
    (1 + sqrtd (d := 5)) ^ n
      = ⟨2 ^ (n - 1) * ((fib (n - 1) : ℤ) + fib (n + 1)), 2 ^ (n - 1) * fib n⟩ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      ext <;> simp [Nat.fib]
  | succ n hn ih =>
      have h1 : (fib (n + 1) : ℤ) = fib (n - 1) + fib n := by
        exact_mod_cast Nat.fib_add_one (by omega : n ≠ 0)
      have h2 : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
        exact_mod_cast Nat.fib_add_two
      have hpow : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_add]; norm_num; ring
      rw [pow_succ, ih]
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
        Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
      · -- real part
        have e : n + 1 - 1 = n := rfl
        rw [e, hpow]
        have h3 : (fib (n + 1 + 1) : ℤ) = fib (n - 1) + 2 * fib n := by
          rw [show n + 1 + 1 = n + 2 from rfl, h2, h1]; ring
        rw [h3]
        ring_nf
        rw [show 1 + n = n + 1 from Nat.add_comm 1 n, h1]
        ring
      · -- imaginary part
        have e : n + 1 - 1 = n := rfl
        rw [e, hpow, h1]
        ring

lemma re_sum (s : Finset ℕ) (f : ℕ → ℤ√5) :
    (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Zsqrtd.re_add, ih]

lemma im_sum (s : Finset ℕ) (f : ℕ → ℤ√5) :
    (∑ k ∈ s, f k).im = ∑ k ∈ s, (f k).im := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Zsqrtd.im_add, ih]

/-- Binomial expansion in `ZMod p`: the components of `(1 + √5)^p`
are `1` and `5^(p/2)` modulo `p`, for odd prime `p`. -/
lemma pow_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((1 + sqrtd (d := 5)) ^ p).re : ZMod p) = 1
      ∧ (((1 + sqrtd (d := 5)) ^ p).im : ZMod p) = 5 ^ (p / 2) := by
  have hodd : Odd p := Nat.Prime.odd_of_ne_two hp hp2
  have hs : (sqrtd (d := 5)) ^ p = ⟨0, 5 ^ (p / 2)⟩ := by
    obtain ⟨m, hm⟩ := hodd
    have hpm : p / 2 = m := by omega
    have hsq : (sqrtd (d := 5)) ^ 2 = 5 := by
      rw [pow_two, Zsqrtd.dmuld]; norm_num
    have h5pow : ∀ m : ℕ, ((5 : ℤ√5) ^ m).re = 5 ^ m ∧ ((5 : ℤ√5) ^ m).im = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ]
          constructor <;>
            simp [Zsqrtd.re_mul, Zsqrtd.im_mul, ih.1, ih.2, pow_succ]
    rw [hm, show (2 * m + 1) / 2 = m from by omega, pow_succ, pow_mul, hsq]
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, (h5pow m).1, (h5pow m).2]
  have hexp : (1 + sqrtd (d := 5)) ^ p
      = ∑ k ∈ range (p + 1), (sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5) := by
    rw [add_comm (1 : ℤ√5), add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp
  have hterm : ∀ k : ℕ, ((sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5)).re
        = (p.choose k : ℤ) * ((sqrtd (d := 5)) ^ k).re
      ∧ ((sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5)).im
        = (p.choose k : ℤ) * ((sqrtd (d := 5)) ^ k).im := by
    intro k
    constructor <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  -- generic component argument, in ZMod p
  have key : ∀ g : ℤ√5 → ℤ, (∀ z w, g (z + w) = g z + g w) → g 0 = 0 →
      (∀ k, g ((sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5))
        = (p.choose k : ℤ) * g ((sqrtd (d := 5)) ^ k)) →
      ((g ((1 + sqrtd (d := 5)) ^ p) : ℤ) : ZMod p)
        = ((g 1 : ℤ) : ZMod p) + ((g ((sqrtd (d := 5)) ^ p) : ℤ) : ZMod p) := by
    intro g hgadd hg0 hgterm
    have hsum : g (∑ k ∈ range (p + 1), (sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5))
        = ∑ k ∈ range (p + 1), g ((sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5)) := by
      induction (range (p + 1)) using Finset.induction with
      | empty => simp [hg0]
      | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, hgadd, ih]
    rw [hexp, hsum]
    push_cast
    have hsub : ({0, p} : Finset ℕ) ⊆ range (p + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    have hzero : ∀ k ∈ range (p + 1), k ∉ ({0, p} : Finset ℕ) →
        ((g ((sqrtd (d := 5)) ^ k * (p.choose k : ℤ√5)) : ℤ) : ZMod p) = 0 := by
      intro k hk hknot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
      have hklt : k < p := by
        have h := Finset.mem_range.mp hk; omega
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self hknot.1 hklt
      rw [hgterm k]
      push_cast
      have h0 : ((p.choose k : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [h0, zero_mul]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hp.pos.ne'.symm]
    have e0 : g ((sqrtd (d := 5)) ^ 0 * (p.choose 0 : ℤ√5)) = g 1 := by simp
    have ep : g ((sqrtd (d := 5)) ^ p * (p.choose p : ℤ√5))
        = g ((sqrtd (d := 5)) ^ p) := by simp
    rw [e0, ep]
  constructor
  · have h := key Zsqrtd.re (fun z w => Zsqrtd.re_add z w) Zsqrtd.re_zero
      (fun k => (hterm k).1)
    rw [h, hs]
    simp
  · have h := key Zsqrtd.im (fun z w => Zsqrtd.im_add z w) Zsqrtd.im_zero
      (fun k => (hterm k).2)
    rw [h, hs]
    simp

lemma not_isSquare_two_zmod5 : ¬ IsSquare ((((2 : ℕ) : ℤ)) : ZMod 5) := by decide

lemma not_isSquare_three_zmod5 : ¬ IsSquare ((((3 : ℕ) : ℤ)) : ZMod 5) := by decide

theorem fib_prime (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) :
    if p % 5 = 1 ∨ p % 5 = 4 then
      (p : ℤ) ∣ (fib (p - 1) : ℤ) ∧ (p : ℤ) ∣ (fib (p - 1 + 1) : ℤ) - 1
    else
      (p : ℤ) ∣ (fib (p + 1) : ℤ) ∧ (p : ℤ) ∣ (fib (p + 1 + 1) : ℤ) - (-1) := by
  by_cases hp2 : p = 2
  · subst hp2; norm_num [Nat.fib]
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hppos : 1 ≤ p := hp.pos
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  -- components of (1+√5)^p in ZMod p, two ways
  obtain ⟨hre, him⟩ := pow_zmod hp hp2
  rw [pow_one_add_sqrtd p hppos] at hre him
  simp only [] at hre him
  push_cast at hre him
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  rw [hfermat, one_mul] at hre him
  -- hre : ↑(fib (p-1)) + ↑(fib (p+1)) = 1 ; him : ↑(fib p) = 5^(p/2)
  have hre' : ((fib (p - 1) : ℤ) : ZMod p) + ((fib (p + 1) : ℤ) : ZMod p) = 1 := by
    push_cast
    exact hre
  have hleg : ((fib p : ℤ) : ZMod p) = ((legendreSym p 5 : ℤ) : ZMod p) := by
    have e1 : ((fib p : ℤ) : ZMod p) = ((fib p : ℕ) : ZMod p) := by push_cast; ring
    rw [e1, him, legendreSym.eq_pow]
    push_cast
    ring
  have hrecip : legendreSym p 5 = legendreSym 5 p :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) rfl hp2
  have hmod5 : p % 5 ≠ 0 := by
    intro h
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · norm_num at h1
    · exact hp5 h1.symm
  have hleg5 : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod]
    congr 1
  have hfibsucc : ((fib (p + 1) : ℤ) : ZMod p)
      = ((fib (p - 1) : ℤ) : ZMod p) + ((fib p : ℤ) : ZMod p) := by
    have h : (fib (p + 1) : ℤ) = fib (p - 1) + fib p := by
      exact_mod_cast Nat.fib_add_one (n := p) (by omega : p ≠ 0)
    rw [h]; push_cast; ring
  have hfibsucc2 : ((fib (p + 1 + 1) : ℤ) : ZMod p)
      = ((fib p : ℤ) : ZMod p) + ((fib (p + 1) : ℤ) : ZMod p) := by
    have h : (fib (p + 1 + 1) : ℤ) = fib p + fib (p + 1) := by
      have h2 : fib (p + 2) = fib p + fib (p + 1) := Nat.fib_add_two
      rw [show p + 1 + 1 = p + 2 from rfl]
      exact_mod_cast h2
    rw [h]; push_cast; ring
  have dvd_of_zmod : ∀ x : ℤ, (x : ZMod p) = 0 → (p : ℤ) ∣ x := by
    intro x hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  by_cases hcase : p % 5 = 1 ∨ p % 5 = 4
  · rw [if_pos hcase]
    have hlegval : legendreSym p 5 = 1 := by
      rw [hrecip, hleg5]
      rcases hcase with h | h <;> rw [h]
      · norm_num [legendreSym.at_one]
      · have h4 : legendreSym 5 ((4 : ℕ) : ℤ) = legendreSym 5 ((2 : ℤ) ^ 2) := by norm_num
        rw [h4]
        exact legendreSym.sq_one' 5 (a := 2) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).not.mpr (by norm_num))
    have hfp : ((fib p : ℤ) : ZMod p) = 1 := by rw [hleg, hlegval]; norm_num
    have hfm1 : ((fib (p - 1) : ℤ) : ZMod p) = 0 := by
      have h2x : (2 : ZMod p) * ((fib (p - 1) : ℤ) : ZMod p) = 0 := by
        linear_combination hre' - hfibsucc - hfp
      rcases mul_eq_zero.mp h2x with h | h
      · exact absurd h h2ne
      · exact h
    constructor
    · exact dvd_of_zmod _ hfm1
    · apply dvd_of_zmod
      rw [show p - 1 + 1 = p from by omega]
      simp only [Int.cast_sub, Int.cast_one]
      rw [hfp]; norm_num
  · rw [if_neg hcase]
    have h25 : p % 5 = 2 ∨ p % 5 = 3 := by
      have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
      omega
    have hlegval : legendreSym p 5 = -1 := by
      rw [hrecip, hleg5]
      rcases h25 with h | h <;> rw [h]
      · exact (legendreSym.eq_neg_one_iff 5 (a := ((2 : ℕ) : ℤ))).mpr not_isSquare_two_zmod5
      · exact (legendreSym.eq_neg_one_iff 5 (a := ((3 : ℕ) : ℤ))).mpr not_isSquare_three_zmod5
    have hfp : ((fib p : ℤ) : ZMod p) = -1 := by rw [hleg, hlegval]; norm_num
    have hfp1 : ((fib (p + 1) : ℤ) : ZMod p) = 0 := by
      have h2x : (2 : ZMod p) * ((fib (p + 1) : ℤ) : ZMod p) = 0 := by
        linear_combination hre' + hfibsucc + hfp
      rcases mul_eq_zero.mp h2x with h | h
      · exact absurd h h2ne
      · exact h
    constructor
    · exact dvd_of_zmod _ hfp1
    · apply dvd_of_zmod
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
      rw [hfibsucc2, hfp, hfp1]
      norm_num

end FibPrime

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R1.H1 :=
  fun p hp hp5 => FibPrime.fib_prime p hp hp5
