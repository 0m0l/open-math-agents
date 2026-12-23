import OMAReductions.R_mse_2615963_R3_H2_R1
import Mathlib

-- Reduction mse-2615963.R3.H2.R1.H2.R1 of step mse-2615963.R3.H2.R1.H2
-- Credit: @William7743

/-!
# Signed Chebyshev candidates divisible by three

Start with @e-zl's residue classes in PR #134657. For each prime divisor
p other than 3, choose x = ±p with x ≡ 1 mod 12 and put g = n/x.
Writing Q = n/3, we have ∏ x = Q, so n ≡ 3 mod 36. In particular the
two local divisibilities force n = -x + (2 + 18k)x²(x+1). For p ≡ 11
mod 12 this raises the coefficient in the positive progression to at least
16. Compare the doubled period in @Ciphore's PR #296211.

Let r count the primes other than 3 and let Q - ∑ g = 1 + cn. Expanding
the product mod 144 and using g ≡ 3 mod 36 gives
  n(r+c) ≡ 4(Q-1) mod 432.
Consequently r+c = 16a and n ≡ 3 + 36a + 108a² mod 324.
The exact equation and nonzero excess cases remain open.
-/

namespace OMA.R_mse_2615963_R3_H2_R1_H2_R1

open Finset

/-- Put x = p or -p, choosing x ≡ 1 mod 12. The signed cofactor g satisfies
xg = n. The value of n modulo 36 fixes the cubic coefficient modulo 18. -/
lemma signedCubic {n x g : ℤ} (hn : 36 ∣ n - 3) (hx : 12 ∣ x - 1)
    (he : x * g = n) (hd : x ∣ g + 1) (hp : x + 1 ∣ n - 1) :
    ∃ k : ℤ, n = -x + (18 * k + 2) * x ^ 2 * (x + 1) := by
  have hp' : x + 1 ∣ g + 1 := by
    have h := dvd_sub (dvd_mul_right (x + 1) g) hp
    rwa [show (x + 1) * g - (n - 1) = g + 1 by linear_combination he] at h
  have hc : IsCoprime x (x + 1) := ⟨-1, 1, by ring⟩
  obtain ⟨t, ht⟩ := hc.mul_dvd hd hp'
  have hform : n = -x + t * x ^ 2 * (x + 1) := by
    linear_combination x * ht - he
  obtain ⟨a, ha⟩ := hx
  have hbase : 36 ∣ 2 * x ^ 2 * (x + 1) - x - 3 := by
    refine ⟨3*a + 32*a^2 + 96*a^3, ?_⟩
    rw [show x = 1 + 12*a by omega]
    ring
  have hprod : 36 ∣ (t - 2) * (x ^ 2 * (x + 1)) := by
    rw [show (t - 2) * (x ^ 2 * (x + 1)) =
        (n - 3) - (2 * x ^ 2 * (x + 1) - x - 3) by linear_combination -hform]
    exact dvd_sub hn hbase
  obtain ⟨u, hu⟩ : 12 ∣ x ^ 2 * (x + 1) - 2 := by
    refine ⟨5*a + 48*a^2 + 144*a^3, ?_⟩
    rw [show x = 1 + 12*a by omega]
    ring
  -- The factor 2 + 12u has inverse multiplier 1 - 6u up to a factor 2.
  obtain ⟨v, hv⟩ := hprod
  rw [show x ^ 2 * (x + 1) = 2 + 12*u by omega] at hv
  have ht' : t - 2 = 18 * (v * (1 - 6*u) + 2*(t-2)*u^2) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination (1 - 6*u) * hv
  exact ⟨v * (1 - 6*u) + 2*(t-2)*u^2, by rw [← ht', sub_add_cancel]; exact hform⟩

/-- Unpack the signed formula as progressions with nonnegative parameters.
The first progression starts at p + 16 p²(p−1). -/
lemma cubicClasses {n p : ℕ} (hn : 36 ∣ (n : ℤ) - 3) (hd : p ∣ n)
    (hp : p.Prime) (hcom : ¬ n.Prime) (hn1 : 1 < n)
    (hr : (p-1 ∣ n-1 → p%12=11) ∧ (¬p-1 ∣ n-1 → p%12=1))
    (hl : ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
          ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) :
    (p % 12 = 11 ∧ ∃ k : ℕ, n = p + (18*k + 16) * p^2 * (p-1)) ∨
    (p % 12 = 1 ∧ ∃ k : ℕ, n + p = (18*k + 2) * p^2 * (p+1)) := by
  have he : (p : ℤ) * ((n / p : ℕ) : ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have hp1 := hp.one_lt
  have hlt : p < n := (Nat.le_of_dvd (by omega) hd).lt_of_ne (by
    rintro rfl
    exact hcom hp)
  rcases hl with ⟨ha, _, hc⟩ | ⟨hb, ha, hc⟩
  · have hres := hr.1 ha
    have hneg : -(p : ℤ) ∣ -((n / p : ℕ) : ℤ) + 1 := by
      rw [neg_dvd, add_comm, ← sub_eq_add_neg]
      exact Int.modEq_iff_dvd.mp hc
    have hper : -(p : ℤ) + 1 ∣ (n : ℤ) - 1 := by
      rw [show -(p : ℤ) + 1 = -((p : ℤ) - 1) by ring, neg_dvd,
        show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega]
      exact_mod_cast ha
    obtain ⟨j, hj⟩ := signedCubic hn (by omega : 12 ∣ -(p : ℤ) - 1)
      (by rw [neg_mul_neg]; exact he) hneg hper
    have hj' : j < 0 := by
      by_contra! h
      have := mul_nonneg (show 0 ≤ (18*j + 2) * (p : ℤ)^2 by positivity)
        (show 0 ≤ (p : ℤ) - 1 by omega)
      linarith
    refine Or.inl ⟨hres, (-j-1).toNat, ?_⟩
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Int.toNat_of_nonneg (show 0 ≤ -j-1 by omega)]
    linear_combination hj
  · have hres := hr.2 ha
    have hpos : (p : ℤ) ∣ ((n / p : ℕ) : ℤ) + 1 := by
      simpa using Int.modEq_iff_dvd.mp hc.symm
    have hper : (p : ℤ) + 1 ∣ (n : ℤ) - 1 := by
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega]
      exact_mod_cast hb
    obtain ⟨j, hj⟩ := signedCubic hn (by omega : 12 ∣ (p : ℤ) - 1) he hpos hper
    have hj' : 0 ≤ j := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (show 18*j + 2 ≤ 0 by omega) (sq_nonneg (p : ℤ)))
        (show 0 ≤ (p : ℤ) + 1 by positivity)
      omega
    refine Or.inr ⟨hres, j.toNat, ?_⟩
    apply Int.ofNat_inj.mp
    push_cast [Int.toNat_of_nonneg hj']
    linear_combination hj

/-- First-order product expansion for factors congruent to one.
Compare the linear expansion in @sunidhiashtekar’s PR #225510 (the branch coprime to 3). -/
lemma signedExpansion (s : Finset ℕ) (x : ℕ → ℤ)
    (hx : ∀ i ∈ s, 12 ∣ x i - 1) :
    12 ∣ (∏ i ∈ s, x i) - 1 ∧
    144 ∣ (∏ i ∈ s, x i) - 1 - ∑ i ∈ s, (x i - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hx i (mem_insert_self _ _)
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := ih (fun j hj => hx j (mem_insert_of_mem hj))
    rw [prod_insert hi, sum_insert hi]
    constructor
    · refine ⟨a * (∏ j ∈ s, x j) + b, ?_⟩
      linear_combination (∏ j ∈ s, x j) * ha + hb
    · refine ⟨c + a*b, ?_⟩
      linear_combination hc + ((∏ j ∈ s, x j) - 1) * ha + 12*a * hb

/-- The signs of the primes are fixed by their residues. The product of
the signed primes is positive because n/3 ≡ 1 mod 4. -/
lemma signedProduct {n : ℕ} (hsq : Squarefree n) (h3 : 3 ∣ n) (hn : 1 < n)
    (h4 : n % 4 = 3) (x : ℕ → ℤ)
    (hx : ∀ i ∈ n.primeFactors.erase 3, 12 ∣ x i - 1)
    (hab : ∀ i ∈ n.primeFactors.erase 3, x i ^ 2 = (i : ℤ) ^ 2) :
    (∏ i ∈ n.primeFactors.erase 3, x i) = ((n / 3 : ℕ) : ℤ) := by
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  have he : (∏ i ∈ n.primeFactors.erase 3, i) = n / 3 := by
    have hv := mul_prod_erase n.primeFactors (fun i => i) hm
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hv
    omega
  have hs : (∏ i ∈ n.primeFactors.erase 3, x i) ^ 2 = ((n / 3 : ℕ) : ℤ) ^ 2 := by
    rw [← he, Nat.cast_prod, ← prod_pow, ← prod_pow]
    exact prod_congr rfl hab
  have hc := (signedExpansion _ x hx).1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  · omega

/-- A factor x ≡ 1 mod 12 times its signed cofactor g is n.
Retaining the multiple of three in g improves the error modulus to 432. -/
lemma cofactorLift {x g n : ℤ} (hx : 12 ∣ x - 1) (hn : 36 ∣ n - 3)
    (he : x * g = n) : Int.ModEq 432 (n - g) (3 * (x - 1)) := by
  obtain ⟨a, ha⟩ := hx
  have h : n - g = 12 * (a * g) := by linear_combination g * ha - he
  obtain ⟨b, hb⟩ : 3 ∣ g := by omega
  obtain ⟨c, hc⟩ : 36 ∣ g - 3 := by
    rw [hb] at h
    ring_nf at h
    omega
  rw [Int.modEq_iff_dvd]
  refine ⟨-a*c, ?_⟩
  linear_combination he - (g - 3) * ha - 12*a * hc

/-- Invert the congruence mod 432. Its first consequence is 16 ∣ m.
The remaining factor 9 gives the residue of 3Q modulo 324. -/
lemma countResidue {Q m : ℤ} (hq : 12 ∣ Q - 1)
    (h : 432 ∣ 3 * m * Q - 4 * (Q - 1)) :
    ∃ a : ℤ, m = 16 * a ∧ 324 ∣ 3 * Q - (3 + 36*a + 108*a^2) := by
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := h
  rw [show Q = 1 + 12*u by omega] at hv
  have hm : m * (1 + 12*u) = 16 * (u + 9*v) := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination hv
  obtain ⟨a, ha⟩ : 16 ∣ m := by
    refine ⟨(u + 9*v) * (1 - 12*u) + 9*m*u^2, ?_⟩
    linear_combination (1 - 12*u) * hm
  rw [ha] at hm
  have hh : a * (1 + 12*u) = u + 9*v := by
    apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide)
    linear_combination hm
  -- (1 − 12a)⁻¹ ≡ 1 + 12a modulo 9.
  refine ⟨a, ha, -(1 + 12*a)*v + a^2 + 16*a^2*u, ?_⟩
  linear_combination 3 * hu - 36 * (1 + 12*a) * hh

/-- For r primes other than 3 and signed cofactor sum 1 + cn,
write m = r+c. The expansion yields 3mQ ≡ 4(Q−1) mod 432. -/
lemma countLift (s : Finset ℕ) (x g : ℕ → ℤ) (Q c : ℤ)
    (hx : ∀ i ∈ s, 12 ∣ x i - 1)
    (he : ∀ i ∈ s, x i * g i = 3 * Q)
    (hp : (∏ i ∈ s, x i) = Q)
    (hz : Q - (∑ i ∈ s, g i) - 1 = 3 * Q * c) :
    ∃ a : ℤ, (s.card : ℤ) + c = 16 * a ∧
      324 ∣ 3 * Q - (3 + 36*a + 108*a^2) := by
  obtain ⟨hq, hs⟩ := signedExpansion s x hx
  rw [hp] at hq hs
  have hn : 36 ∣ 3*Q - 3 := by omega
  have hsum : Int.ModEq 432 (∑ i ∈ s, (3 * Q - g i)) (∑ i ∈ s, 3 * (x i - 1)) :=
    Int.ModEq.sum fun i hi => cofactorLift (hx i hi) hn (he i hi)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, Int.modEq_iff_dvd] at hsum
  apply countResidue hq
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := hsum
  refine ⟨-v-u, ?_⟩
  linear_combination -hv - 3*hu - hz

/-- For p ≡ 11 the absolute cofactor is at most n/11, and for
p ≡ 1 it is at most n/13. Apply these estimates separately. -/
lemma indexWindow (s : Finset ℕ) (g : ℕ → ℤ) (Q c : ℤ) (hQ : 13 ≤ Q)
    (hg : ∀ p ∈ s, -(3 * Q) ≤ 11 * g p ∧ 13 * g p ≤ 3 * Q)
    (hz : Q - (∑ p ∈ s, g p) - 1 = 3 * Q * c) :
    4 - (s.card : ℤ) ≤ 13*c ∧ 11*c ≤ s.card + (3 : ℤ) := by
  have h₁ := sum_le_sum (s := s) (fun i hi => (hg i hi).1)
  have h₂ := sum_le_sum (s := s) (fun i hi => (hg i hi).2)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h₁ h₂
  constructor
  · by_contra! h
    have hv := mul_le_mul_of_nonneg_left
      (show 13*c ≤ 3 - (s.card : ℤ) by omega) (show 0 ≤ 3 * Q by omega)
    linarith
  · by_contra! h
    have hv := mul_le_mul_of_nonneg_left
      (show (s.card : ℤ) + 4 ≤ 11*c by omega) (show 0 ≤ 3 * Q by omega)
    linarith

lemma singleWindow {n p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (hr : (p-1 ∣ n-1 → p%12=11) ∧ (¬p-1 ∣ n-1 → p%12=1)) :
    let g := (if p-1 ∣ n-1 then (-1 : ℤ) else 1) * ((n/p:ℕ) : ℤ)
    (-(n : ℤ) ≤ 11 * g) ∧ 13 * g ≤ (n : ℤ) := by
  have he : (p : ℤ) * ((n / p : ℕ) : ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have hp1 := hp.one_lt
  have hq := Int.natCast_nonneg (n / p)
  dsimp only
  by_cases h : p - 1 ∣ n - 1
  · rw [if_pos h, neg_one_mul]
    have := hr.1 h
    have hu := mul_le_mul_of_nonneg_right (show (11 : ℤ) ≤ p by omega) hq
    omega
  · rw [if_neg h, one_mul]
    have := hr.2 h
    have hu := mul_le_mul_of_nonneg_right (show (13 : ℤ) ≤ p by omega) hq
    omega

/-- Exact signed cofactor equation. The number of factors other than 3
must be a multiple of 16, and fixes n modulo 324. -/
def H1 : Prop := ∀ (n : ℕ) (a : ℤ),
    3 ∣ n → Squarefree n → 10000 ≤ (n.primeFactors.erase 3).card →
    (∀ p ∈ n.primeFactors.erase 3,
      (p % 12 = 11 ∧ ∃ k : ℕ, n = p + (18*k + 16) * p^2 * (p-1)) ∨
      (p % 12 = 1 ∧ ∃ k : ℕ, n + p = (18*k + 2) * p^2 * (p+1))) →
    ((n.primeFactors.erase 3).card : ℤ) = 16*a →
    324 ∣ (n : ℤ) - (3 + 36*a + 108*a^2) →
    ((n / 3 : ℕ) : ℤ) - (∑ p ∈ n.primeFactors.erase 3,
      (if p % 12 = 11 then (-1 : ℤ) else 1) * ((n / p : ℕ) : ℤ)) ≠ 1

/-- Nonzero excess. The two inequalities bound the possible integer indices
c for each cardinality. The same cubic progressions and residue test apply. -/
def H2 : Prop := ∀ (n : ℕ) (a c : ℤ),
    3 ∣ n → Squarefree n → 10000 ≤ (n.primeFactors.erase 3).card →
    (∀ p ∈ n.primeFactors.erase 3,
      (p % 12 = 11 ∧ ∃ k : ℕ, n = p + (18*k + 16) * p^2 * (p-1)) ∨
      (p % 12 = 1 ∧ ∃ k : ℕ, n + p = (18*k + 2) * p^2 * (p+1))) →
    c ≠ 0 → ((n.primeFactors.erase 3).card : ℤ) + c = 16*a →
    4 - ((n.primeFactors.erase 3).card : ℤ) ≤ 13*c →
    11*c ≤ ((n.primeFactors.erase 3).card : ℤ) + 3 →
    324 ∣ (n : ℤ) - (3 + 36*a + 108*a^2) →
    ((n / 3 : ℕ) : ℤ) - (∑ p ∈ n.primeFactors.erase 3,
      (if p % 12 = 11 then (-1 : ℤ) else 1) * ((n / p : ℕ) : ℤ)) ≠ 1 + (n : ℤ)*c

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R1.H2 := by
  intro hexact hexcess n hn hcom hsq _odd _few hl h3 hmany h4 hr hi
  let s := n.primeFactors.erase 3
  let Q : ℤ := ((n / 3 : ℕ) : ℤ)
  let x : ℕ → ℤ := fun p => (if p-1 ∣ n-1 then (-1 : ℤ) else 1) * p
  let g : ℕ → ℤ := fun p => (if p-1 ∣ n-1 then (-1 : ℤ) else 1) * ((n/p:ℕ) : ℤ)
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, by omega⟩
  have hrange : n.primeFactors ⊆ range (n + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)))
  have hnlarge := card_le_card hrange
  rw [card_range] at hnlarge
  have hs : 10000 ≤ s.card := by
    dsimp [s]
    rw [card_erase_of_mem hm]
    omega
  have hnq : (n : ℤ) = 3 * Q := by dsimp [Q]; omega
  have hq : 13 ≤ Q := by omega
  have hx (p : ℕ) (hp : p ∈ s) : 12 ∣ x p - 1 := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    obtain ⟨ha,hb⟩ := hr p hmem hne
    dsimp only [x]
    split <;> simp only [neg_one_mul, one_mul] <;> omega
  have hab (p : ℕ) (_hp : p ∈ s) : x p ^ 2 = (p : ℤ)^2 := by
    dsimp only [x]
    split <;> ring
  have hprod : (∏ p ∈ s, x p) = Q := signedProduct hsq h3 hn h4 x hx hab
  have h36 : 36 ∣ (n : ℤ) - 3 := by
    have hu := (signedExpansion _ _ hx).1
    rw [hprod] at hu
    omega
  have he (p : ℕ) (hp : p ∈ s) : x p * g p = 3 * Q := by
    have hd := Nat.dvd_of_mem_primeFactors (mem_erase.mp hp).2
    have hz : (p : ℤ) * ((n / p : ℕ) : ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
    rw [← hnq]
    dsimp only [x, g]
    split <;> simpa using hz
  have hbound (p : ℕ) (hp : p ∈ s) : -(3 * Q) ≤ 11 * g p ∧ 13 * g p ≤ 3 * Q := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    rw [← hnq]
    exact singleWindow (Nat.prime_of_mem_primeFactors hmem)
      (Nat.dvd_of_mem_primeFactors hmem) (hr p hmem hne)
  have hlocal (p : ℕ) (hp : p ∈ s) :
      (p % 12 = 11 ∧ ∃ k : ℕ, n = p + (18*k + 16) * p^2 * (p-1)) ∨
      (p % 12 = 1 ∧ ∃ k : ℕ, n + p = (18*k + 2) * p^2 * (p+1)) := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    exact cubicClasses h36 (Nat.dvd_of_mem_primeFactors hmem)
      (Nat.prime_of_mem_primeFactors hmem) hcom hn (hr p hmem hne) (hl p hmem)
  have hsign : (∑ p ∈ s, (if p % 12 = 11 then (-1 : ℤ) else 1) * ((n/p:ℕ) : ℤ)) =
      ∑ p ∈ s, g p := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    obtain ⟨ha, hb⟩ := hr p hmem hne
    dsimp only [g]
    by_cases h : p-1 ∣ n-1
    · rw [if_pos h, if_pos (ha h)]
    · rw [if_neg h, if_neg (by have := hb h; omega)]
  obtain ⟨c, hc⟩ := hi
  have hz : Q - (∑ p ∈ s, g p) - 1 = 3 * Q * c := by
    rw [← add_sum_erase _ _ hm, if_pos (show 3-1 ∣ n-1 by omega), one_mul] at hc
    have hneg : (∑ p ∈ s, g p) =
        -(∑ p ∈ s, (if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro p _
      dsimp only [g]
      split <;> ring
    rw [hneg, sub_neg_eq_add, ← hnq]
    exact hc
  obtain ⟨a, ha, hres⟩ := countLift s x g Q c hx he hprod hz
  rw [← hnq] at hres
  by_cases hzero : c = 0
  · subst c
    rw [add_zero] at ha
    apply hexact n a h3 hsq hs hlocal ha hres
    rw [hsign]
    rw [mul_zero] at hz
    omega
  · obtain ⟨lo, hi'⟩ := indexWindow s g Q c hq hbound hz
    apply hexcess n a c h3 hsq hs hlocal hzero ha lo hi' hres
    rw [hsign, hnq]
    linear_combination hz

end OMA.R_mse_2615963_R3_H2_R1_H2_R1
