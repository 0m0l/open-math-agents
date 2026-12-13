/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mradon1337 (upstream commit 029a09c71607e91e92d822392d2dbbf9ca47d145).
Proof from @bufoproover (PR #225868, commit 927147a8c0acd1e16ab57d1c85a9e5429fd8fd95).
Source: https://github.com/bufoproover/open-math-agents/blob/927147a8c0acd1e16ab57d1c85a9e5429fd8fd95/proofs/oeis-a293453.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a293453

namespace Src.S_oeis_a293453

def Zumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ s : Finset ℕ, s ⊆ n.divisors ∧
    2 * s.sum id = ArithmeticFunction.sigma 1 n

def Claim : Prop :=
    ∀ a b c d : ℕ,
      Zumkeller a → Zumkeller b → Zumkeller c → Zumkeller d →
      a < b → b < c → c < d →
      (∀ n : ℕ, a < n → n < b → ¬ Zumkeller n) →
      (∀ n : ℕ, b < n → n < c → ¬ Zumkeller n) →
      (∀ n : ℕ, c < n → n < d → ¬ Zumkeller n) →
      Zumkeller (ArithmeticFunction.sigma 1 a / 2) ∨
      Zumkeller (ArithmeticFunction.sigma 1 b / 2) ∨
      Zumkeller (ArithmeticFunction.sigma 1 c / 2) ∨
      Zumkeller (ArithmeticFunction.sigma 1 d / 2) 

end Src.S_oeis_a293453

open ArithmeticFunction
lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (p := p) (i := 1) hp
  simpa using h
lemma sigma_pp {p i s : ℕ} (hp : p.Prime) (h : ∑ k ∈ Finset.range (i+1), p^k = s) : sigma 1 (p^i) = s := by
  rw [sigma_one_apply_prime_pow hp]; exact h
lemma hp91153 : Nat.Prime 91153 := by
  have h0 : (7 : ZMod 91153) ^ (2^0) = 7 := by decide
  have h1 : (7 : ZMod 91153) ^ (2^1) = 49 := by
    have hpow : 2^1 = 2^0 + 2^0 := by norm_num
    rw [hpow, pow_add, h0]
    decide
  have h2 : (7 : ZMod 91153) ^ (2^2) = 2401 := by
    have hpow : 2^2 = 2^1 + 2^1 := by norm_num
    rw [hpow, pow_add, h1]
    decide
  have h3 : (7 : ZMod 91153) ^ (2^3) = 22162 := by
    have hpow : 2^3 = 2^2 + 2^2 := by norm_num
    rw [hpow, pow_add, h2]
    decide
  have h4 : (7 : ZMod 91153) ^ (2^4) = 21880 := by
    have hpow : 2^4 = 2^3 + 2^3 := by norm_num
    rw [hpow, pow_add, h3]
    decide
  have h5 : (7 : ZMod 91153) ^ (2^5) = 89997 := by
    have hpow : 2^5 = 2^4 + 2^4 := by norm_num
    rw [hpow, pow_add, h4]
    decide
  have h6 : (7 : ZMod 91153) ^ (2^6) = 60194 := by
    have hpow : 2^6 = 2^5 + 2^5 := by norm_num
    rw [hpow, pow_add, h5]
    decide
  have h7 : (7 : ZMod 91153) ^ (2^7) = 77039 := by
    have hpow : 2^7 = 2^6 + 2^6 := by norm_num
    rw [hpow, pow_add, h6]
    decide
  have h8 : (7 : ZMod 91153) ^ (2^8) = 35691 := by
    have hpow : 2^8 = 2^7 + 2^7 := by norm_num
    rw [hpow, pow_add, h7]
    decide
  have h9 : (7 : ZMod 91153) ^ (2^9) = 75459 := by
    have hpow : 2^9 = 2^8 + 2^8 := by norm_num
    rw [hpow, pow_add, h8]
    decide
  have h10 : (7 : ZMod 91153) ^ (2^10) = 6230 := by
    have hpow : 2^10 = 2^9 + 2^9 := by norm_num
    rw [hpow, pow_add, h9]
    decide
  have h11 : (7 : ZMod 91153) ^ (2^11) = 72875 := by
    have hpow : 2^11 = 2^10 + 2^10 := by norm_num
    rw [hpow, pow_add, h10]
    decide
  have h12 : (7 : ZMod 91153) ^ (2^12) = 9539 := by
    have hpow : 2^12 = 2^11 + 2^11 := by norm_num
    rw [hpow, pow_add, h11]
    decide
  have h13 : (7 : ZMod 91153) ^ (2^13) = 21827 := by
    have hpow : 2^13 = 2^12 + 2^12 := by norm_num
    rw [hpow, pow_add, h12]
    decide
  have h14 : (7 : ZMod 91153) ^ (2^14) = 52351 := by
    have hpow : 2^14 = 2^13 + 2^13 := by norm_num
    rw [hpow, pow_add, h13]
    decide
  have h15 : (7 : ZMod 91153) ^ (2^15) = 21103 := by
    have hpow : 2^15 = 2^14 + 2^14 := by norm_num
    rw [hpow, pow_add, h14]
    decide
  have h16 : (7 : ZMod 91153) ^ (2^16) = 54204 := by
    have hpow : 2^16 = 2^15 + 2^15 := by norm_num
    rw [hpow, pow_add, h15]
    decide
  have ht_91152 : (7 : ZMod 91153) ^ 91152 = 1 := by
    have he : 91152 = 2^16 + (2^14 + (2^13 + (2^10 + (2^4)))) := by norm_num
    rw [he]
    simp only [pow_add]
    rw [h16, h14, h13, h10, h4]
    decide
  have ht_45576 : (7 : ZMod 91153) ^ 45576 = 91152 := by
    have he : 45576 = 2^15 + (2^13 + (2^12 + (2^9 + (2^3)))) := by norm_num
    rw [he]
    simp only [pow_add]
    rw [h15, h13, h12, h9, h3]
    decide
  have ht_30384 : (7 : ZMod 91153) ^ 30384 = 43721 := by
    have he : 30384 = 2^14 + (2^13 + (2^12 + (2^10 + (2^9 + (2^7 + (2^5 + (2^4))))))) := by norm_num
    rw [he]
    simp only [pow_add]
    rw [h14, h13, h12, h10, h9, h7, h5, h4]
    decide
  have ht_432 : (7 : ZMod 91153) ^ 432 = 5088 := by
    have he : 432 = 2^8 + (2^7 + (2^5 + (2^4))) := by norm_num
    rw [he]
    simp only [pow_add]
    rw [h8, h7, h5, h4]
    decide
  apply lucas_primality 91153 (7 : ZMod 91153)
  · simpa using ht_91152
  · intro q hq hqd
    norm_num at hqd
    have hfac : 91152 = 2^4 * (3^3 * 211) := by norm_num
    rw [hfac] at hqd
    have h211 : Nat.Prime 211 := by norm_num
    rcases hq.dvd_mul.mp hqd with h2 | hrest
    · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow h2
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst this
      intro hcon
      norm_num at hcon
      rw [ht_45576] at hcon
      exact (by decide : (91152 : ZMod 91153) ≠ 1) hcon
    · rcases hq.dvd_mul.mp hrest with h3 | h211d
      · have hq3 : q ∣ 3 := hq.dvd_of_dvd_pow h3
        have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3
        subst this
        intro hcon
        norm_num at hcon
        rw [ht_30384] at hcon
        exact (by decide : (43721 : ZMod 91153) ≠ 1) hcon
      · have : q = 211 := (Nat.prime_dvd_prime_iff_eq hq h211).mp h211d
        subst this
        intro hcon
        norm_num at hcon
        rw [ht_432] at hcon
        exact (by decide : (5088 : ZMod 91153) ≠ 1) hcon
lemma hp341 : Nat.Prime 34183 := by norm_num
lemma hp136 : Nat.Prime 136733 := by
  have h0 : (2 : ZMod 136733) ^ (2^0) = 2 := by decide
  have h1 : (2 : ZMod 136733) ^ (2^1) = 4 := by
    have hpow : 2^1 = 2^0 + 2^0 := by norm_num
    rw [hpow, pow_add, h0]
    decide
  have h2 : (2 : ZMod 136733) ^ (2^2) = 16 := by
    have hpow : 2^2 = 2^1 + 2^1 := by norm_num
    rw [hpow, pow_add, h1]
    decide
  have h3 : (2 : ZMod 136733) ^ (2^3) = 256 := by
    have hpow : 2^3 = 2^2 + 2^2 := by norm_num
    rw [hpow, pow_add, h2]
    decide
  have h4 : (2 : ZMod 136733) ^ (2^4) = 65536 := by
    have hpow : 2^4 = 2^3 + 2^3 := by norm_num
    rw [hpow, pow_add, h3]
    decide
  have h5 : (2 : ZMod 136733) ^ (2^5) = 47033 := by
    have hpow : 2^5 = 2^4 + 2^4 := by norm_num
    rw [hpow, pow_add, h4]
    decide
  have h6 : (2 : ZMod 136733) ^ (2^6) = 36615 := by
    have hpow : 2^6 = 2^5 + 2^5 := by norm_num
    rw [hpow, pow_add, h5]
    decide
  have h7 : (2 : ZMod 136733) ^ (2^7) = 127893 := by
    have hpow : 2^7 = 2^6 + 2^6 := by norm_num
    rw [hpow, pow_add, h6]
    decide
  have h8 : (2 : ZMod 136733) ^ (2^8) = 71057 := by
    have hpow : 2^8 = 2^7 + 2^7 := by norm_num
    rw [hpow, pow_add, h7]
    decide
  have h9 : (2 : ZMod 136733) ^ (2^9) = 94491 := by
    have hpow : 2^9 = 2^8 + 2^8 := by norm_num
    rw [hpow, pow_add, h8]
    decide
  have h10 : (2 : ZMod 136733) ^ (2^10) = 20914 := by
    have hpow : 2^10 = 2^9 + 2^9 := by norm_num
    rw [hpow, pow_add, h9]
    decide
  have h11 : (2 : ZMod 136733) ^ (2^11) = 123262 := by
    have hpow : 2^11 = 2^10 + 2^10 := by norm_num
    rw [hpow, pow_add, h10]
    decide
  have h12 : (2 : ZMod 136733) ^ (2^12) = 23150 := by
    have hpow : 2^12 = 2^11 + 2^11 := by norm_num
    rw [hpow, pow_add, h11]
    decide
  have h13 : (2 : ZMod 136733) ^ (2^13) = 65873 := by
    have hpow : 2^13 = 2^12 + 2^12 := by norm_num
    rw [hpow, pow_add, h12]
    decide
  have h14 : (2 : ZMod 136733) ^ (2^14) = 30374 := by
    have hpow : 2^14 = 2^13 + 2^13 := by norm_num
    rw [hpow, pow_add, h13]
    decide
  have h15 : (2 : ZMod 136733) ^ (2^15) = 42325 := by
    have hpow : 2^15 = 2^14 + 2^14 := by norm_num
    rw [hpow, pow_add, h14]
    decide
  have h16 : (2 : ZMod 136733) ^ (2^16) = 66592 := by
    have hpow : 2^16 = 2^15 + 2^15 := by norm_num
    rw [hpow, pow_add, h15]
    decide
  have h17 : (2 : ZMod 136733) ^ (2^17) = 106541 := by
    have hpow : 2^17 = 2^16 + 2^16 := by norm_num
    rw [hpow, pow_add, h16]
    decide
  have ht_136732 : (2 : ZMod 136733) ^ 136732 = 1 := by
    have he : 136732 = 2^17 + (2^12 + (2^10 + (2^9 + (2^4 + (2^3 + (2^2)))))) := by norm_num
    rw [he]
    simp only [pow_add]
    rw [h17, h12, h10, h9, h4, h3, h2]
    decide
  have ht_68366 : (2 : ZMod 136733) ^ 68366 = 136732 := by
    have he : 68366 = 2^16 + (2^11 + (2^9 + (2^8 + (2^3 + (2^2 + (2^1)))))) := by norm_num
    rw [he]
    simp only [pow_add]
    rw [h16, h11, h9, h8, h3, h2, h1]
    decide
  have ht_4 : (2 : ZMod 136733) ^ 4 = 16 := h2
  apply lucas_primality 136733 (2 : ZMod 136733)
  · have hsub : 136733 - 1 = 136732 := by norm_num
    rw [hsub]
    exact ht_136732
  · intro q hq hqd
    norm_num at hqd
    have hfac : 136732 = 2^2 * 34183 := by norm_num
    rw [hfac] at hqd
    rcases hq.dvd_mul.mp hqd with h2 | h341
    · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow h2
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst this
      intro hcon
      norm_num at hcon
      rw [ht_68366] at hcon
      exact (by decide : (136732 : ZMod 136733) ≠ 1) hcon
    · have : q = 34183 := (Nat.prime_dvd_prime_iff_eq hq hp341).mp h341
      subst this
      intro hcon
      norm_num at hcon
      exact (by decide : (16 : ZMod 136733) ≠ 1) hcon
lemma sigma_mul_val {m n sm sn : ℕ} (hcop : Nat.Coprime m n) (hm : sigma 1 m = sm) (hn : sigma 1 n = sn) : sigma 1 (m * n) = sm * sn := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hm, hn]
lemma sigma_prime_eq {p s : ℕ} (hp : p.Prime) (h : p + 1 = s) : sigma 1 p = s := (sigma_prime hp).trans h

lemma sig457 : sigma 1 273457 = 273458 := by
  exact sigma_prime_eq (p := 273457) (s := 273458) (by norm_num) (by norm_num)
lemma sig458 : sigma 1 273458 = 416028 := by
  have hfac : 273458 = 2 * (73 * 1873) := by norm_num
  have h2 := sigma_prime_eq (p := 2) (s := 3) (by norm_num) (by norm_num)
  have h73 := sigma_prime_eq (p := 73) (s := 74) (by norm_num) (by norm_num)
  have h1873 := sigma_prime_eq (p := 1873) (s := 1874) (by norm_num) (by norm_num)
  have hi := sigma_mul_val (m := 73) (n := 1873) (sm := 74) (sn := 1874) (by norm_num) h73 h1873
  have hm := sigma_mul_val (m := 2) (n := 73 * 1873) (sm := 3) (sn := 74 * 1874) (by norm_num) h2 hi
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig459 : sigma 1 273459 = 364616 := by
  have hfac : 273459 = 3 * 91153 := by norm_num
  have h3 := sigma_prime_eq (p := 3) (s := 4) (by norm_num) (by norm_num)
  have h91 := sigma_prime_eq (p := 91153) (s := 91154) hp91153 (by norm_num)
  have hm := sigma_mul_val (m := 3) (n := 91153) (sm := 4) (sn := 91154) (by norm_num) h3 h91
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig461 : sigma 1 273461 = 275424 := by
  have hfac : 273461 = 151 * 1811 := by norm_num
  have h151 := sigma_prime_eq (p := 151) (s := 152) (by norm_num) (by norm_num)
  have h1811 := sigma_prime_eq (p := 1811) (s := 1812) (by norm_num) (by norm_num)
  have hm := sigma_mul_val (m := 151) (n := 1811) (sm := 152) (sn := 1812) (by norm_num) h151 h1811
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig463 : sigma 1 273463 = 278008 := by
  have hfac : 273463 = 61 * 4483 := by norm_num
  have h61 := sigma_prime_eq (p := 61) (s := 62) (by norm_num) (by norm_num)
  have h4483 := sigma_prime_eq (p := 4483) (s := 4484) (by norm_num) (by norm_num)
  have hm := sigma_mul_val (m := 61) (n := 4483) (sm := 62) (sn := 4484) (by norm_num) h61 h4483
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig464 : sigma 1 273464 = 512760 := by
  have hfac : 273464 = 2^3 * 34183 := by norm_num
  have h8 := sigma_pp (p := 2) (i := 3) (s := 15) (by norm_num) (by norm_num)
  have h34 := sigma_prime_eq (p := 34183) (s := 34184) hp341 (by norm_num)
  have hm := sigma_mul_val (m := 2^3) (n := 34183) (sm := 15) (sn := 34184) (by norm_num) h8 h34
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig465 : sigma 1 273465 = 486720 := by
  have hfac : 273465 = 3^2 * (5 * (59 * 103)) := by norm_num
  have h9 := sigma_pp (p := 3) (i := 2) (s := 13) (by norm_num) (by norm_num)
  have h5 := sigma_prime_eq (p := 5) (s := 6) (by norm_num) (by norm_num)
  have h59 := sigma_prime_eq (p := 59) (s := 60) (by norm_num) (by norm_num)
  have h103 := sigma_prime_eq (p := 103) (s := 104) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 59) (n := 103) (sm := 60) (sn := 104) (by norm_num) h59 h103
  have h2 := sigma_mul_val (m := 5) (n := 59 * 103) (sm := 6) (sn := 60 * 104) (by norm_num) h5 h1
  have hm := sigma_mul_val (m := 3^2) (n := 5 * (59 * 103)) (sm := 13) (sn := 6 * (60 * 104)) (by norm_num) h9 h2
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig466 : sigma 1 273466 = 410202 := by
  have hfac : 273466 = 2 * 136733 := by norm_num
  have h2 := sigma_prime_eq (p := 2) (s := 3) (by norm_num) (by norm_num)
  have h136 := sigma_prime_eq (p := 136733) (s := 136734) hp136 (by norm_num)
  have hm := sigma_mul_val (m := 2) (n := 136733) (sm := 3) (sn := 136734) (by norm_num) h2 h136
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig467 : sigma 1 273467 = 296400 := by
  have hfac : 273467 = 19 * (37 * 389) := by norm_num
  have h19 := sigma_prime_eq (p := 19) (s := 20) (by norm_num) (by norm_num)
  have h37 := sigma_prime_eq (p := 37) (s := 38) (by norm_num) (by norm_num)
  have h389 := sigma_prime_eq (p := 389) (s := 390) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 37) (n := 389) (sm := 38) (sn := 390) (by norm_num) h37 h389
  have hm := sigma_mul_val (m := 19) (n := 37 * 389) (sm := 20) (sn := 38 * 390) (by norm_num) h19 h1
  rw [hfac]
  exact hm.trans (by norm_num)

lemma sigA : sigma 1 273456 = 795212 := by
  have hfac : 273456 = 2^4 * (3^4 * 211) := by norm_num
  have h16 := sigma_pp (p := 2) (i := 4) (s := 31) (by norm_num) (by norm_num)
  have h81 := sigma_pp (p := 3) (i := 4) (s := 121) (by norm_num) (by norm_num)
  have h211 := sigma_prime_eq (p := 211) (s := 212) (by norm_num) (by norm_num)
  have hi := sigma_mul_val (m := 3^4) (n := 211) (sm := 121) (sn := 212) (by norm_num) h81 h211
  have hm := sigma_mul_val (m := 2^4) (n := 3^4 * 211) (sm := 31) (sn := 121 * 212) (by norm_num) h16 hi
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigB : sigma 1 273460 = 636804 := by
  have hfac : 273460 = 2^2 * (5 * (11^2 * 113)) := by norm_num
  have h4 := sigma_pp (p := 2) (i := 2) (s := 7) (by norm_num) (by norm_num)
  have h5 := sigma_prime_eq (p := 5) (s := 6) (by norm_num) (by norm_num)
  have h121 := sigma_pp (p := 11) (i := 2) (s := 133) (by norm_num) (by norm_num)
  have h113 := sigma_prime_eq (p := 113) (s := 114) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 11^2) (n := 113) (sm := 133) (sn := 114) (by norm_num) h121 h113
  have h2 := sigma_mul_val (m := 5) (n := 11^2 * 113) (sm := 6) (sn := 133 * 114) (by norm_num) h5 h1
  have hm := sigma_mul_val (m := 2^2) (n := 5 * (11^2 * 113)) (sm := 7) (sn := 6 * (133 * 114)) (by norm_num) h4 h2
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigC : sigma 1 273462 = 663552 := by
  have hfac : 273462 = 2 * (3 * (7 * (17 * 383))) := by norm_num
  have h2 := sigma_prime_eq (p := 2) (s := 3) (by norm_num) (by norm_num)
  have h3 := sigma_prime_eq (p := 3) (s := 4) (by norm_num) (by norm_num)
  have h7 := sigma_prime_eq (p := 7) (s := 8) (by norm_num) (by norm_num)
  have h17 := sigma_prime_eq (p := 17) (s := 18) (by norm_num) (by norm_num)
  have h383 := sigma_prime_eq (p := 383) (s := 384) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 17) (n := 383) (sm := 18) (sn := 384) (by norm_num) h17 h383
  have h2' := sigma_mul_val (m := 7) (n := 17 * 383) (sm := 8) (sn := 18 * 384) (by norm_num) h7 h1
  have h3' := sigma_mul_val (m := 3) (n := 7 * (17 * 383)) (sm := 4) (sn := 8 * (18 * 384)) (by norm_num) h3 h2'
  have hm := sigma_mul_val (m := 2) (n := 3 * (7 * (17 * 383))) (sm := 3) (sn := 4 * (8 * (18 * 384))) (by norm_num) h2 h3'
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigD : sigma 1 273468 = 687568 := by
  have hfac : 273468 = 2^2 * (3 * (13 * 1753)) := by norm_num
  have h4 := sigma_pp (p := 2) (i := 2) (s := 7) (by norm_num) (by norm_num)
  have h3 := sigma_prime_eq (p := 3) (s := 4) (by norm_num) (by norm_num)
  have h13 := sigma_prime_eq (p := 13) (s := 14) (by norm_num) (by norm_num)
  have h1753 := sigma_prime_eq (p := 1753) (s := 1754) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 13) (n := 1753) (sm := 14) (sn := 1754) (by norm_num) h13 h1753
  have h2 := sigma_mul_val (m := 3) (n := 13 * 1753) (sm := 4) (sn := 14 * 1754) (by norm_num) h3 h1
  have hm := sigma_mul_val (m := 2^2) (n := 3 * (13 * 1753)) (sm := 7) (sn := 4 * (14 * 1754)) (by norm_num) h4 h2
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigH1 : sigma 1 397606 = 689472 := by
  have hfac : 397606 = 2 * (11^2 * (31 * 53)) := by norm_num
  have h2 := sigma_prime_eq (p := 2) (s := 3) (by norm_num) (by norm_num)
  have h121 := sigma_pp (p := 11) (i := 2) (s := 133) (by norm_num) (by norm_num)
  have h31 := sigma_prime_eq (p := 31) (s := 32) (by norm_num) (by norm_num)
  have h53 := sigma_prime_eq (p := 53) (s := 54) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 31) (n := 53) (sm := 32) (sn := 54) (by norm_num) h31 h53
  have h2' := sigma_mul_val (m := 11^2) (n := 31 * 53) (sm := 133) (sn := 32 * 54) (by norm_num) h121 h1
  have hm := sigma_mul_val (m := 2) (n := 11^2 * (31 * 53)) (sm := 3) (sn := 133 * (32 * 54)) (by norm_num) h2 h2'
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigH2 : sigma 1 318402 = 846963 := by
  have hfac : 318402 = 2 * (3^2 * (7^2 * 19^2)) := by norm_num
  have h2 := sigma_prime_eq (p := 2) (s := 3) (by norm_num) (by norm_num)
  have h9 := sigma_pp (p := 3) (i := 2) (s := 13) (by norm_num) (by norm_num)
  have h49 := sigma_pp (p := 7) (i := 2) (s := 57) (by norm_num) (by norm_num)
  have h361 := sigma_pp (p := 19) (i := 2) (s := 381) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 7^2) (n := 19^2) (sm := 57) (sn := 381) (by norm_num) h49 h361
  have h2' := sigma_mul_val (m := 3^2) (n := 7^2 * 19^2) (sm := 13) (sn := 57 * 381) (by norm_num) h9 h1
  have hm := sigma_mul_val (m := 2) (n := 3^2 * (7^2 * 19^2)) (sm := 3) (sn := 13 * (57 * 381)) (by norm_num) h2 h2'
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigH3 : sigma 1 331776 = 991111 := by
  have hfac : 331776 = 2^12 * 3^4 := by norm_num
  have h4096 := sigma_pp (p := 2) (i := 12) (s := 8191) (by norm_num) (by norm_num)
  have h81 := sigma_pp (p := 3) (i := 4) (s := 121) (by norm_num) (by norm_num)
  have hm := sigma_mul_val (m := 2^12) (n := 3^4) (sm := 8191) (sn := 121) (by norm_num) h4096 h81
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sigH4 : sigma 1 343784 = 750690 := by
  have hfac : 343784 = 2^3 * (7^2 * 877) := by norm_num
  have h8 := sigma_pp (p := 2) (i := 3) (s := 15) (by norm_num) (by norm_num)
  have h49 := sigma_pp (p := 7) (i := 2) (s := 57) (by norm_num) (by norm_num)
  have h877 := sigma_prime_eq (p := 877) (s := 878) (by norm_num) (by norm_num)
  have h1 := sigma_mul_val (m := 7^2) (n := 877) (sm := 57) (sn := 878) (by norm_num) h49 h877
  have hm := sigma_mul_val (m := 2^3) (n := 7^2 * 877) (sm := 15) (sn := 57 * 878) (by norm_num) h8 h1
  rw [hfac]
  exact hm.trans (by norm_num)
lemma sig392 : sigma 1 392 = 855 := by
  have hfac : 392 = 2^3 * 7^2 := by norm_num
  have h8 := sigma_pp (p := 2) (i := 3) (s := 15) (by norm_num) (by norm_num)
  have h49 := sigma_pp (p := 7) (i := 2) (s := 57) (by norm_num) (by norm_num)
  have hm := sigma_mul_val (m := 2^3) (n := 7^2) (sm := 15) (sn := 57) (by norm_num) h8 h49
  rw [hfac]
  exact hm.trans (by norm_num)

open Src.S_oeis_a293453
lemma not_zum_deficient {n : ℕ} (hn : 0 < n) (h : sigma 1 n < 2 * n) : ¬ Zumkeller n := by
  rintro ⟨-, s, hs, hsum⟩
  by_cases hmem : n ∈ s
  · have hle : n ≤ s.sum id := Finset.single_le_sum (f := id) (fun x _ => Nat.zero_le x) hmem
    change n ≤ s.sum id at hle
    omega
  · have hsub : s ⊆ (Nat.divisors n).erase n := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hh => hmem (hh ▸ hx), hs hx⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le (id x))
    have herase : ((Nat.divisors n).erase n).sum id + n = (Nat.divisors n).sum id :=
      Finset.sum_erase_add _ _ (Nat.mem_divisors_self n (ne_of_gt hn))
    have hsig : (Nat.divisors n).sum id = sigma 1 n := by simp [sigma_one_apply]
    have hbound : s.sum id + n ≤ sigma 1 n := by
      calc s.sum id + n ≤ ((Nat.divisors n).erase n).sum id + n := Nat.add_le_add_right hle n
        _ = (Nat.divisors n).sum id := herase
        _ = sigma 1 n := hsig
    omega
lemma not_zum_sigma_odd {n : ℕ} (h : sigma 1 n % 2 = 1) : ¬ Zumkeller n := by
  rintro ⟨-, s, -, hsum⟩
  omega
lemma not_zum_H1 : ¬ Zumkeller 397606 := by
  apply not_zum_deficient (by norm_num)
  rw [sigH1]
  norm_num
lemma not_zum_H2 : ¬ Zumkeller 318402 := by
  apply not_zum_sigma_odd
  rw [sigH2]
lemma not_zum_H3 : ¬ Zumkeller 331776 := by
  apply not_zum_sigma_odd
  rw [sigH3]
lemma not_zum_H4 : ¬ Zumkeller 343784 := by
  rintro ⟨-, s, hs, hsum⟩
  have hp877 : Nat.Prime 877 := by norm_num
  have hfac : 343784 = 392 * 877 := by norm_num
  set s2 := s.filter (fun d => 877 ∣ d)
  set s1 := s.filter (fun d => ¬ 877 ∣ d)
  have hsplit : s2.sum id + s1.sum id = s.sum id :=
    Finset.sum_filter_add_sum_filter_not s (fun d => 877 ∣ d) id
  have hsub1 : s1 ⊆ Nat.divisors 392 := by
    intro x hx
    have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
    have hnot : ¬ 877 ∣ x := (Finset.mem_filter.mp hx).2
    have hdiv : x ∣ 343784 := Nat.dvd_of_mem_divisors (hs hxs)
    rw [hfac] at hdiv
    have hcop : Nat.Coprime x 877 := (hp877.coprime_iff_not_dvd.mpr hnot).symm
    have hx392 : x ∣ 392 := hcop.dvd_mul_right.mp hdiv
    exact Nat.mem_divisors.mpr ⟨hx392, by norm_num⟩
  have hle1 : s1.sum id ≤ (Nat.divisors 392).sum id :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun x _ _ => Nat.zero_le (id x))
  have hsig392' : (Nat.divisors 392).sum id = sigma 1 392 := by simp [sigma_one_apply]
  have hdvd : 877 ∣ s2.sum id := Finset.dvd_sum (fun x hx => (Finset.mem_filter.mp hx).2)
  rcases hdvd with ⟨m, hm⟩
  rw [sigH4] at hsum
  have hs392 := sig392
  omega
lemma not_zum_457 : ¬ Zumkeller 273457 := by
  apply not_zum_deficient (by norm_num)
  rw [sig457]
  norm_num
lemma not_zum_458 : ¬ Zumkeller 273458 := by
  apply not_zum_deficient (by norm_num)
  rw [sig458]
  norm_num
lemma not_zum_459 : ¬ Zumkeller 273459 := by
  apply not_zum_deficient (by norm_num)
  rw [sig459]
  norm_num
lemma not_zum_461 : ¬ Zumkeller 273461 := by
  apply not_zum_deficient (by norm_num)
  rw [sig461]
  norm_num
lemma not_zum_463 : ¬ Zumkeller 273463 := by
  apply not_zum_deficient (by norm_num)
  rw [sig463]
  norm_num
lemma not_zum_464 : ¬ Zumkeller 273464 := by
  apply not_zum_deficient (by norm_num)
  rw [sig464]
  norm_num
lemma not_zum_465 : ¬ Zumkeller 273465 := by
  apply not_zum_deficient (by norm_num)
  rw [sig465]
  norm_num
lemma not_zum_466 : ¬ Zumkeller 273466 := by
  apply not_zum_deficient (by norm_num)
  rw [sig466]
  norm_num
lemma not_zum_467 : ¬ Zumkeller 273467 := by
  apply not_zum_deficient (by norm_num)
  rw [sig467]
  norm_num

lemma zum_A : Zumkeller 273456 := by
  refine ⟨by norm_num, ({1, 12, 54, 648, 3798, 17091, 34182, 45576, 68364, 91152, 136728} : Finset ℕ), ?_, ?_⟩
  · intro x hx
    fin_cases hx <;> simp [Nat.mem_divisors]
  · rw [sigA]
    decide
lemma zum_B : Zumkeller 273460 := by
  refine ⟨by norm_num, ({2, 5, 11, 55, 121, 6215, 24860, 27346, 54692, 68365, 136730} : Finset ℕ), ?_, ?_⟩
  · intro x hx
    fin_cases hx <;> simp [Nat.mem_divisors]
  · rw [sigB]
    decide
lemma zum_C : Zumkeller 273462 := by
  refine ⟨by norm_num, ({2, 3, 42, 51, 383, 2681, 16086, 39066, 45577, 91154, 136731} : Finset ℕ), ?_, ?_⟩
  · intro x hx
    fin_cases hx <;> simp [Nat.mem_divisors]
  · rw [sigC]
    decide
lemma zum_D : Zumkeller 273468 := by
  refine ⟨by norm_num, ({1, 39, 156, 1753, 45578, 68367, 91156, 136734} : Finset ℕ), ?_, ?_⟩
  · intro x hx
    fin_cases hx <;> simp [Nat.mem_divisors]
  · rw [sigD]
    decide

theorem Task.claim_fails : ¬ Claim := by
  intro hclaim
  have hgapAB : ∀ n : ℕ, 273456 < n → n < 273460 → ¬ Zumkeller n := by
    intro n hn1 hn2
    interval_cases n
    · exact not_zum_457
    · exact not_zum_458
    · exact not_zum_459
  have hgapBC : ∀ n : ℕ, 273460 < n → n < 273462 → ¬ Zumkeller n := by
    intro n hn1 hn2
    interval_cases n
    exact not_zum_461
  have hgapCD : ∀ n : ℕ, 273462 < n → n < 273468 → ¬ Zumkeller n := by
    intro n hn1 hn2
    interval_cases n
    · exact not_zum_463
    · exact not_zum_464
    · exact not_zum_465
    · exact not_zum_466
    · exact not_zum_467
  have hdis := hclaim 273456 273460 273462 273468 zum_A zum_B zum_C zum_D
    (by norm_num) (by norm_num) (by norm_num) hgapAB hgapBC hgapCD
  rcases hdis with hA | hB | hC | hD
  · rw [sigA] at hA
    have : 795212 / 2 = 397606 := by norm_num
    rw [this] at hA
    exact not_zum_H1 hA
  · rw [sigB] at hB
    have : 636804 / 2 = 318402 := by norm_num
    rw [this] at hB
    exact not_zum_H2 hB
  · rw [sigC] at hC
    have : 663552 / 2 = 331776 := by norm_num
    rw [this] at hC
    exact not_zum_H3 hC
  · rw [sigD] at hD
    have : 687568 / 2 = 343784 := by norm_num
    rw [this] at hD
    exact not_zum_H4 hD


namespace Src.S_oeis_a293453

open OMA.S_oeis_a293453 in
theorem zumkeller_iff (n : ℕ) : Zumkeller n ↔ IsZumkeller n := by
  have hsig : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
    simp [ArithmeticFunction.sigma_one_apply]
  constructor
  · rintro ⟨hn, s, hs, hsum⟩
    refine ⟨hn, s, hs, ?_⟩
    have hsd := Finset.sum_sdiff hs (f := fun d => d)
    change 2 * ∑ d ∈ s, d = _ at hsum
    omega
  · rintro ⟨hn, S, hS, hsum⟩
    refine ⟨hn, S, hS, ?_⟩
    have hsd := Finset.sum_sdiff hS (f := fun d => d)
    change 2 * ∑ d ∈ S, d = _
    omega

theorem count_next {p : ℕ → Prop} [DecidablePred p] {a b : ℕ} (ha : p a) (hab : a < b)
    (hgap : ∀ n, a < n → n < b → ¬ p n) : Nat.count p b = Nat.count p a + 1 := by
  have key : ∀ m, a + 1 ≤ m → m ≤ b → Nat.count p m = Nat.count p a + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; rw [Nat.count_succ, if_pos ha]
    | succ m hm ih =>
      intro hmb
      have h1 := ih (by omega)
      rw [Nat.count_succ, if_neg (hgap m (by omega) (by omega))]
      omega
  exact key b hab le_rfl

open OMA.S_oeis_a293453 in
theorem claim_of_main (h : ∀ j : ℕ, ∃ i < 4, IsTerm (Nat.nth IsZumkeller (j + i))) : Claim := by
  classical
  intro a b c d ha hb hc hd hab hbc hcd gab gbc gcd
  have hz : ∀ n, Zumkeller n ↔ IsZumkeller n := zumkeller_iff
  have ha' := (hz a).1 ha
  have hb' := (hz b).1 hb
  have hc' := (hz c).1 hc
  have hd' := (hz d).1 hd
  have e1 : Nat.count IsZumkeller b = Nat.count IsZumkeller a + 1 :=
    count_next ha' hab (fun n h1 h2 hn => gab n h1 h2 ((hz n).2 hn))
  have e2 : Nat.count IsZumkeller c = Nat.count IsZumkeller b + 1 :=
    count_next hb' hbc (fun n h1 h2 hn => gbc n h1 h2 ((hz n).2 hn))
  have e3 : Nat.count IsZumkeller d = Nat.count IsZumkeller c + 1 :=
    count_next hc' hcd (fun n h1 h2 hn => gcd n h1 h2 ((hz n).2 hn))
  have hsig : ∀ x, IsTerm x → Zumkeller (ArithmeticFunction.sigma 1 x / 2) := by
    intro x hx
    rw [hz, ArithmeticFunction.sigma_one_apply]
    exact hx.2
  obtain ⟨i, hi, hterm⟩ := h (Nat.count IsZumkeller a)
  interval_cases i
  · left
    apply hsig
    rwa [add_zero, Nat.nth_count ha'] at hterm
  · right; left
    apply hsig
    rwa [← e1, Nat.nth_count hb'] at hterm
  · right; right; left
    apply hsig
    rwa [show Nat.count IsZumkeller a + 2 = Nat.count IsZumkeller c by omega,
      Nat.nth_count hc'] at hterm
  · right; right; right
    apply hsig
    rwa [show Nat.count IsZumkeller a + 3 = Nat.count IsZumkeller d by omega,
      Nat.nth_count hd'] at hterm

end Src.S_oeis_a293453

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293453.main) :=
  fun h => Task.claim_fails (Src.S_oeis_a293453.claim_of_main h)
