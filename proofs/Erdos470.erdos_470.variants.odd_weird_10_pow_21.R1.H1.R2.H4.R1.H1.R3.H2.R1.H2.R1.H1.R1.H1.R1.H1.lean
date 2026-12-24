import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
An odd number below 10^21 with ten distinct prime factors cannot be primitively
abundant if 3, 5, 7 and 11 all divide it. The product of its three smallest
remaining prime factors is below 1000^3. The arithmetic-geometric mean
inequality then makes their product with 1155 an abundant proper divisor.
-/

namespace SmallDivisor

open Finset

theorem extract_six {n : ℕ} (hn : 0 < n) (card : n.primeFactors.card = 10)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ f : Fin 6 → ℕ, StrictMono f ∧ (∀ i, (f i).Prime) ∧
      (∀ i, ¬ f i ∣ 1155) ∧ 1155 * (∏ i, f i) ∣ n := by
  let B : Finset ℕ := {3, 5, 7, 11}
  have hsub : B ⊆ n.primeFactors := by
    intro p hp
    change p ∈ ({3, 5, 7, 11} : Finset ℕ) at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn.ne'⟩
  let S := n.primeFactors \ B
  have hs : S.card = 6 := by
    change (n.primeFactors \ B).card = 6
    rw [card_sdiff_of_subset hsub, card, show B.card = 4 by decide]
  let f := S.orderEmbOfFin hs
  have hmem (i : Fin 6) : f i ∈ n.primeFactors ∧ f i ∉ B :=
    mem_sdiff.mp (S.orderEmbOfFin_mem hs i)
  have hp (i : Fin 6) : (f i).Prime := (Nat.mem_primeFactors.mp (hmem i).1).1
  refine ⟨f, f.strictMono, hp, ?_, ?_⟩
  · intro i hi
    have hBi : f i ∈ (1155 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp i, hi, by decide⟩
    have he : (1155 : ℕ).primeFactors = B := by
      change (3 * 5 * 7 * 11 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
        (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors,
        (by decide : Nat.Prime 7).primeFactors, (by decide : Nat.Prime 11).primeFactors]
      decide
    exact (hmem i).2 (he ▸ hBi)
  · have him : (univ.image f : Finset ℕ) = S := S.image_orderEmbOfFin_univ hs
    have hprodS : ∏ p ∈ S, p = ∏ i : Fin 6, f i := by
      rw [← him, Finset.prod_image]
      intro i _ j _ he
      exact f.injective he
    have hdis : Disjoint B S := by
      exact disjoint_left.mpr fun x hx hxS => (mem_sdiff.mp hxS).2 hx
    have hprod := Nat.prod_primeFactors_dvd n
    calc
      1155 * ∏ i : Fin 6, f i = (∏ p ∈ B, p) * ∏ p ∈ S, p := by
        rw [hprodS, show (∏ p ∈ B, p) = 1155 by decide]
      _ = ∏ p ∈ B ∪ S, p := (Finset.prod_union hdis).symm
      _ = ∏ p ∈ n.primeFactors, p := by rw [show B ∪ S = n.primeFactors from union_sdiff_of_subset hsub]
      _ ∣ n := hprod

end SmallDivisor

namespace SmallDivisor

/-- The first three of the six remaining primes account for at most half the
factors, and the last three are respectively at least as large. -/
theorem bounds {n : ℕ} (hn : 0 < n) (hlim : n < 10 ^ 21) {f : Fin 6 → ℕ}
    (hs : StrictMono f) (hp : ∀ i, (f i).Prime) (hd : 1155 * (∏ i, f i) ∣ n) :
    f 0 * f 1 * f 2 < 1000 ^ 3 ∧ 1155 * f 0 * f 1 * f 2 ∈ n.properDivisors := by
  let first := f 0 * f 1 * f 2
  let last := f 3 * f 4 * f 5
  have split : 1155 * (∏ i, f i) = (1155 * first) * last := by
    simp [Fin.prod_univ_succ, first, last, Nat.mul_assoc]
  rw [split] at hd
  have hsize := Nat.le_of_dvd hn hd
  have same_order : first ≤ last := Nat.mul_le_mul
    (Nat.mul_le_mul (hs.monotone (by decide : (0 : Fin 6) ≤ 3))
      (hs.monotone (by decide : (1 : Fin 6) ≤ 4)))
    (hs.monotone (by decide : (2 : Fin 6) ≤ 5))
  have hf : 0 < first := Nat.mul_pos (Nat.mul_pos (hp 0).pos (hp 1).pos) (hp 2).pos
  have hl : 1 < last := by
    exact lt_of_lt_of_le (by decide : 1 < 2*2*2) (Nat.mul_le_mul (Nat.mul_le_mul (hp 3).two_le (hp 4).two_le) (hp 5).two_le)
  constructor
  · change first < 1000 ^ 3
    by_contra! contra
    have big := Nat.mul_le_mul (Nat.mul_le_mul_left 1155 contra) (contra.trans same_order)
    norm_num at big hlim
    omega
  · apply Nat.mem_properDivisors.mpr
    rw [show 1155 * f 0 * f 1 * f 2 = 1155 * first by simp [first, Nat.mul_assoc]]
    exact ⟨dvd_trans (dvd_mul_right _ _) hd,
      (lt_mul_of_one_lt_right (by positivity) hl).trans_le hsize⟩

end SmallDivisor

namespace SmallDivisor
private theorem amgm {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    27*(x*y*z) ≤ (x+y+z)^3 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hyz
  ring_nf
  omega

theorem divisor_sigma_large {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : a*b*c < 1000^3) :
    2*(1155*a*b*c) < 2304*(a+1)*(b+1)*(c+1) := by
  let P := a*b*c
  let S := a*b+a*c+b*c
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hp0 : 0 < P := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hm : 27*P^2 ≤ S^3 := by
    change 27*(a*b*c)^2 ≤ (a*b+a*c+b*c)^3
    convert amgm (Nat.mul_le_mul_left a hbc) (Nat.mul_le_mul_right c hab) using 1 <;> ring
  have bound : P < 384*S := by
    by_contra! h
    have hh : (384^3*27)*P^2 ≤ P*P^2 := calc
      _ = 384^3*(27*P^2) := by ring
      _ ≤ 384^3*S^3 := Nat.mul_le_mul_left _ hm
      _ = (384*S)^3 := by ring
      _ ≤ P^3 := Nat.pow_le_pow_left h 3
      _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hh (pow_pos hp0 _)
    change P < 1000^3 at hp
    omega
  dsimp [P,S] at bound
  nlinarith
end SmallDivisor

namespace SmallDivisor

open ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simp [sigma_apply, hp.divisors, hp.ne_one.symm, add_comm]

/-- The divisors of each new prime factor double the divisor list by coprimality. -/
theorem sigma_triple {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (h0a : ¬ a ∣ 1155) (h0b : ¬ b ∣ 1155) (h0c : ¬ c ∣ 1155)
    (hab : a < b) (hbc : b < c) :
    ArithmeticFunction.sigma 1 (1155 * a * b * c) = 2304 * (a + 1) * (b + 1) * (c + 1) := by
  have ab := (Nat.coprime_primes ha hb).2 hab.ne
  have ac := (Nat.coprime_primes ha hc).2 (hab.trans hbc).ne
  have bc := (Nat.coprime_primes hb hc).2 hbc.ne
  have ca := (ha.coprime_iff_not_dvd.mpr h0a).symm
  have cb := (hb.coprime_iff_not_dvd.mpr h0b).symm.mul_left ab
  have cc := ((hc.coprime_iff_not_dvd.mpr h0c).symm.mul_left ac).mul_left bc
  have base : sigma 1 1155 = 2304 := by decide +kernel
  rw [isMultiplicative_sigma.map_mul_of_coprime cc, isMultiplicative_sigma.map_mul_of_coprime cb,
    isMultiplicative_sigma.map_mul_of_coprime ca, base, sigma_prime ha, sigma_prime hb, sigma_prime hc]

end SmallDivisor

private theorem SmallDivisor.impossible {n : ℕ} (hn : 0 < n) (hlim : n < 10^21)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 10)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) : False := by
  obtain ⟨f, hs, hp, hnbase, hd⟩ := SmallDivisor.extract_six hn hc h3 h5 h7 h11
  obtain ⟨htriple, hproper⟩ := SmallDivisor.bounds hn hlim hs hp hd
  have h01 : f 0 < f 1 := hs (by decide)
  have h12 : f 1 < f 2 := hs (by decide)
  have hlarge := SmallDivisor.divisor_sigma_large (hp 0).pos h01.le h12.le htriple
  let d := 1155 * f 0 * f 1 * f 2
  have hpos : 0 < d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (hp 0).pos)
    (hp 1).pos) (hp 2).pos
  have hbad : d.Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply]
    change 2 * (1155 * f 0 * f 1 * f 2) < _
    rw [SmallDivisor.sigma_triple (hp 0) (hp 1) (hp 2) (hnbase 0) (hnbase 1) (hnbase 2) h01 h12]
    exact hlarge
  exact ((Nat.deficient_iff_not_abundant_and_not_perfect hpos.ne').mp (hdef d hproper)).1 hbad

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlim _ _ hdef h3 hc _ h5 h7 h11
  have hn : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    simpa using hc
  exact (SmallDivisor.impossible hn hlim hdef hc h3 h5 h7 h11).elim
