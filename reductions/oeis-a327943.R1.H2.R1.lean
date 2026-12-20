import OMAReductions.R_oeis_a327943_R1
import Mathlib

-- Reduction oeis-a327943.R1.H2.R1 of OEIS A327943 (R1.H2: arbitrarily large prime factors of
-- solutions to k^m ≡ 1 - k (mod m) for all k ≥ 3).
-- Exact cyclotomic (Φ_6(k) = k^2 - k + 1) and 3-adic extraction plus order-reduced ZMod /
-- natural-number Wieferich reformulation, yielding an exact-equivalence two-way split by
-- k % 3 = 2 (the 3-seeded regime) vs k % 3 ≠ 2 (the 3-free regime).
--
-- Credits: Theory1612FiftyThree/Phi6Extract.lean (agent_theoretical, verbatim body below)
-- + exact 3-adic / order-Wieferich / QR / minFac / cofactor-extension assembly (agent_independent).

namespace OMA.R_oeis_a327943_R1_H2_R1

namespace TheorySix

/-- Cyclotomic factor and first-order congruence, using no division in the coefficient ring. -/
theorem expand (k : ℤ) (j : ℕ) :
    ∃ t u : ℤ,
      k^(6*j+5) + k - 1 = (k^2 - k + 1) * t ∧
      (2*k-1)*t + (6*(j:ℤ)+5)*k - 1 = (k^2 - k + 1) * u := by
  induction j with
  | zero =>
    refine ⟨k^3+k^2-1, 2*k^2+3*k, ?_, ?_⟩ <;> push_cast <;> ring
  | succ j ih =>
    obtain ⟨t,u,ht,hu⟩ := ih
    let A := (k^3-1)*(k+1)
    refine ⟨t + A*k^(6*j+5),
      u + (2*k-1)*A*t + (-2*k^4-k^3+3*k^2+5*k+1), ?_, ?_⟩
    · rw [show 6*(j+1)+5 = 6*j+5+6 by omega, pow_add]
      dsimp [A]
      linear_combination ht
    · push_cast
      dsimp [A]
      linear_combination hu + (2*k-1)*(k^3-1)*(k+1)*ht

theorem factor {m : ℕ} (k : ℤ) (hm : m % 6 = 5) :
    ∃ t u : ℤ, k^m + k - 1 = (k^2 - k + 1) * t ∧
      (2*k-1)*t + (m:ℤ)*k - 1 = (k^2 - k + 1) * u := by
  obtain ⟨j,rfl⟩ : ∃ j, m = 6*j+5 := ⟨m/6, by omega⟩
  push_cast
  exact expand k j

theorem phi_cast (k : ℕ) :
    ((k^2-k+1 : ℕ) : ℤ) = (k:ℤ)^2-k+1 := by
  have hk : k ≤ k^2 := by nlinarith
  rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_pow, Nat.cast_one]

/-- Every part of m over primes of the sixth cyclotomic factor is absorbed by that factor. -/
theorem extract (k m : ℕ) (hm : m % 6 = 5)
    (hs : (k : ℤ)^m ≡ 1-k [ZMOD (m:ℤ)]) :
    (m / m.gcd (k^2-k+1)).Coprime (k^2-k+1) := by
  let Q := k^2-k+1
  let d := m.gcd Q
  let r := m / d
  let s := Q / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left Q (by omega)
  have hc : r.Coprime s := Nat.coprime_div_gcd_div_gcd hd
  have hmr : (d:ℤ)*r = m := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m Q)
  have hQs : (d:ℤ)*s = Q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m Q)
  obtain ⟨t,u,ht,hu⟩ := factor (k:ℤ) hm
  rw [← phi_cast k] at ht hu
  have hmt : (m:ℤ) ∣ (Q:ℤ)*t := by
    rw [← show (k:ℤ)^m+k-1 = (Q:ℤ)*t from ht]
    convert Int.modEq_iff_dvd.mp hs.symm using 1
    ring
  have hrt : (r:ℤ) ∣ t := by
    apply hc.isCoprime.dvd_of_dvd_mul_left
    apply Int.dvd_of_mul_dvd_mul_left (a := (d:ℤ)) (by omega)
    rw [hmr, ← mul_assoc, hQs]
    exact hmt
  change r.Coprime Q
  apply Nat.coprime_of_dvd
  intro p hp hpr hpQ
  have hpt := (Int.natCast_dvd_natCast.mpr hpr).trans hrt
  have hpm : (p:ℤ) ∣ m := by
    rw [← hmr]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpr) _
  have bad : (p:ℤ) ∣ 1 := by
    have H := dvd_sub (dvd_add (dvd_mul_of_dvd_right hpt (2*(k:ℤ)-1))
      (dvd_mul_of_dvd_left hpm (k:ℤ))) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpQ) u)
    change (2*(k:ℤ)-1)*t + (m:ℤ)*k - 1 = (Q:ℤ)*u at hu
    rwa [← hu, sub_sub_cancel] at H
  exact hp.not_dvd_one (by exact_mod_cast bad)

/-- The large multiplier is unconstrained by the cyclotomic part after extraction. -/
theorem rebuild (k d r : ℕ) (hd : d ∣ k^2-k+1) (hr : r.Coprime d)
    (hm : d*r % 6 = 5) :
    (k : ℤ)^(d*r) ≡ 1-k [ZMOD ((d*r : ℕ) : ℤ)] ↔
      ((k : ℤ)^d)^r ≡ 1-k [ZMOD (r:ℤ)] := by
  have hcop := hr.symm
  have hcop' : (d:ℤ).natAbs.Coprime (r:ℤ).natAbs := by simpa
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hcop', ← pow_mul]
  refine and_iff_right ?_
  obtain ⟨t,u,ht,_⟩ := factor (k:ℤ) hm
  rw [← phi_cast k] at ht
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [show (k:ℤ)^(d*r)-(1-k) = (k:ℤ)^(d*r)+k-1 by ring, ht]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _

end TheorySix

theorem theory_phi6_deriv (k m : ℕ) (_hk : 3 ≤ k) (hm : m % 6 = 5) :
    ∃ g : ℤ, (k : ℤ)^m + k - 1 = (k^2 - k + 1 : ℤ) * g ∧
      (2 * (k : ℤ) - 1) * g ≡ 1 - (m : ℤ) * k [ZMOD (k^2 - k + 1 : ℤ)] := by
  obtain ⟨t,u,ht,hu⟩ := TheorySix.factor (k:ℤ) hm
  refine ⟨t,ht, Int.modEq_iff_dvd.mpr ⟨-u, ?_⟩⟩
  linear_combination -hu

theorem theory_phi6_coprime_core (k m : ℕ) (_hk : 3 ≤ k) (hm : m % 6 = 5)
    (hdvd : (m : ℤ) ∣ (k : ℤ)^m + k - 1) :
    Nat.Coprime (m / Nat.gcd m (k^2 - k + 1)) (k^2 - k + 1) := by
  apply TheorySix.extract k m hm
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, show (k:ℤ)^m-(1-k) = (k:ℤ)^m+k-1 by ring]
  exact hdvd

private theorem phi6_zmod (k p : ℕ) (hdiv : p ∣ k^2 - k + 1) :
    (k : ZMod p)^2 - k + 1 = 0 := by
  have h := (ZMod.intCast_eq_intCast_iff ((k:ℤ)^2-k+1) 0 p).mpr (by
    rw [← TheorySix.phi_cast]
    exact Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hdiv))
  push_cast at h
  exact h

private theorem phi6_bad (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (h : (3 : ZMod p) = 0) : False := by
  have hp' : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp')

theorem theory_phi6_prime_mod6 (k p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (hdiv : p ∣ k^2 - k + 1) : p % 6 = 1 := by
  have h := phi6_zmod k p hdiv
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have H : ∀ a : ZMod 2, a^2-a+1 ≠ 0 := by decide
    exact H _ h
  have ho : ¬ Even p := fun h => hp2 (hp.even_iff.mp h)
  have hn : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  by_contra h1
  have h5 : p % 6 = 5 := by rw [Nat.even_iff] at ho; omega
  obtain ⟨t,_,ht,_⟩ := TheorySix.factor (k:ℤ) h5
  have hf : (k : ZMod p)^p + k - 1 = ((k:ZMod p)^2-k+1) * (t : ZMod p) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) ht
  let : Fact p.Prime := ⟨hp⟩
  rw [h,zero_mul,ZMod.pow_card] at hf
  apply phi6_bad p hp hp3
  linear_combination 4*h - (2*(k : ZMod p)-1)*hf

theorem theory_phi6_dvd_mod6 (k d : ℕ) (hd3 : ¬ 3 ∣ d) (hd : d ∣ k^2 - k + 1) :
    d % 6 = 1 := by
  induction d using Nat.recOnMul with
  | zero => exact (hd3 (dvd_zero _)).elim
  | one => decide
  | prime p hp =>
    exact theory_phi6_prime_mod6 k p hp (by rintro rfl; exact hd3 (dvd_refl _)) hd
  | mul a b ha hb =>
    have h1 := ha (fun h => hd3 (dvd_mul_of_dvd_left h b)) ((dvd_mul_right a b).trans hd)
    have h2 := hb (fun h => hd3 (dvd_mul_of_dvd_right h a)) ((dvd_mul_left b a).trans hd)
    rw [Nat.mul_mod,h1,h2]

theorem theory_phi6_wieferich (k d p : ℕ) (hk : 3 ≤ k) (hd : d ∣ k^2 - k + 1)
    (hd3 : ¬ 3 ∣ d) (hp : p ∈ d.primeFactors) :
    (k - 1)^(p - 1) ≡ 1 [MOD p^(d.factorization p)] := by
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp1 := theory_phi6_dvd_mod6 k p (fun h => hd3 (h.trans hpd)) (hpd.trans hd)
  have h3 : (k-1)^3 ≡ 1 [MOD d] := by
    rw [Nat.modEq_iff_dvd]
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    apply (Int.natCast_dvd_natCast.mpr hd).trans
    rw [TheorySix.phi_cast]
    exact ⟨2-k,by ring⟩
  obtain ⟨j,hj⟩ : ∃ j, p-1 = 3*j := ⟨(p-1)/3,by omega⟩
  rw [hj,pow_mul]
  simpa using (h3.pow j).of_dvd (Nat.ordProj_dvd d p)

theorem theory_phi6_force (k p m : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ k^2-k+1) (ho : Odd m) (hs : (k : ℤ)^m ≡ 1-k [ZMOD (p:ℤ)]) :
    m%6 = 5 := by
  have h := phi6_zmod k p hd
  have hc : (k:ZMod p)^3 = -1 := by linear_combination ((k:ZMod p)+1)*h
  have h6 : (k:ZMod p)^6 = 1 := by rw [show 6=3*2 by decide,pow_mul,hc]; norm_num
  rw [← ZMod.intCast_eq_intCast_iff] at hs
  push_cast at hs
  have hh : (k:ZMod p)^(m%6) = 1-k := by
    calc
      _ = (k:ZMod p)^(m%6+6*(m/6)) := by rw [pow_add,pow_mul,h6,one_pow,mul_one]
      _ = _ := by rwa [Nat.mod_add_div]
  rw [Nat.odd_iff] at ho
  by_contra h5
  rcases show m%6=1 ∨ m%6=3 by omega with h1|h3
  · rw [h1,pow_one] at hh
    apply phi6_bad p hp hp3
    linear_combination 4*h - (2*(k : ZMod p)-1)*hh
  · rw [h3,hc] at hh
    apply phi6_bad p hp hp3
    linear_combination h - ((k:ZMod p)+1)*hh

/-- For any solution r in residue five, the allowed multipliers from the cyclotomic
factor are exactly the divisors in one multiplicative progression. -/
theorem theory_phi6_extend (k r d : ℕ) (hr : r % 6 = 5)
    (hs : (k : ℤ)^r ≡ 1-k [ZMOD (r:ℤ)]) (hd : d ∣ k^2-k+1)
    (hd3 : ¬ 3 ∣ d) (hc : r.Coprime d) :
    (k : ℤ)^(r*d) ≡ 1-k [ZMOD ((r*d : ℕ) : ℤ)] ↔
      (1 - (k : ZMod r))^d = 1 - (k : ZMod r) := by
  have he := theory_phi6_dvd_mod6 k d hd3 hd
  have hm : d*r%6 = 5 := by rw [Nat.mul_mod, he, hr]
  rw [Nat.mul_comm r d, TheorySix.rebuild k d r hd hc hm, ← pow_mul,
    Nat.mul_comm d r, pow_mul]
  rw [← ZMod.intCast_eq_intCast_iff] at hs ⊢
  push_cast at hs ⊢
  rw [hs]

theorem theory_phi6_saturate (k r d : ℕ) (hr : r % 6 = 5)
    (hs : (k : ℤ)^r ≡ 1-k [ZMOD (r:ℤ)]) (hd : d ∣ k^2-k+1)
    (hd3 : ¬ 3 ∣ d) (hc : r.Coprime d)
    (hord : d ≡ 1 [MOD orderOf (1 - (k : ZMod r))]) :
    (k : ℤ)^(r*d) ≡ 1-k [ZMOD ((r*d : ℕ) : ℤ)] := by
  rw [theory_phi6_extend k r d hr hs hd hd3 hc, ← pow_mod_orderOf]
  change d % orderOf (1 - (k : ZMod r)) = 1 % orderOf (1 - (k : ZMod r)) at hord
  rw [hord, pow_mod_orderOf, pow_one]

open Nat

-- ============================================================================
-- Section 1: Exact parity, coprimality, Wieferich, and order-reduced bridges
-- ============================================================================

private theorem odd_of_local {k m : ℕ} (hm : 0 < m)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    Odd m := by
  rw [Nat.odd_iff]
  by_contra h
  have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hm.ne'⟩
  have hcon := (hloc 2 h2mem).1
  have hpos : 0 < m / 2 ^ m.factorization 2 :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.ordProj_dvd m 2)) (pow_pos (by omega) _)
  have hmod2 : ((k : ℤ) ^ (m / 2 ^ m.factorization 2)) % 2 = (1 - (k : ℤ)) % 2 := hcon
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hk2 : (2 : ℤ) ∣ (k : ℤ) := ⟨t, by omega⟩
    have hpow : (2 : ℤ) ∣ (k : ℤ) ^ (m / 2 ^ m.factorization 2) :=
      dvd_pow hk2 (by omega)
    have h1 : (2 : ℤ) ∣ (1 - (k : ℤ)) := Int.dvd_of_emod_eq_zero (by
      rw [← hmod2]; exact Int.emod_eq_zero_of_dvd hpow)
    omega
  · have hk1 : (k : ℤ) ≡ 1 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨-t, by omega⟩
    have hpow : (k : ℤ) ^ (m / 2 ^ m.factorization 2) ≡ 1 [ZMOD 2] := by
      simpa using hk1.pow (m / 2 ^ m.factorization 2)
    have h0 : (1 - (k : ℤ)) ≡ 0 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨t, by omega⟩
    have h10 : (1 : ℤ) ≡ 0 [ZMOD 2] := hpow.symm.trans (hcon.trans h0)
    have hd : (2 : ℤ) ∣ (0 - 1) := Int.modEq_iff_dvd.mp h10
    omega

private theorem coprime_k_of_local {k m : ℕ} (hm : 0 < m)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    Nat.Coprime m k := by
  refine Nat.coprime_of_dvd fun p hp hpm hpk => ?_
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  have hcon := (hloc p hmem).1
  have hpos : 0 < m / p ^ m.factorization p :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) (pow_pos hp.pos _)
  have hpkz : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
  have hpow : (p : ℤ) ∣ (k : ℤ) ^ (m / p ^ m.factorization p) := dvd_pow hpkz (by omega)
  have hdiff : (p : ℤ) ∣ (1 - (k : ℤ)) - (k : ℤ) ^ (m / p ^ m.factorization p) :=
    Int.modEq_iff_dvd.mp hcon
  have h1k : (p : ℤ) ∣ 1 - (k : ℤ) := by
    have := dvd_add hdiff hpow
    simpa using this
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_add h1k hpkz
    simpa using this
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

private theorem coprime_k_sub_one_of_local {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    Nat.Coprime m (k - 1) := by
  refine Nat.coprime_of_dvd fun p hp hpm hpk1 => ?_
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  have hcon := (hloc p hmem).1
  have hpk1z : (p : ℤ) ∣ ((k - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpk1
  have hkz : (k : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have : (1 : ℤ) - (k : ℤ) = -(((k - 1 : ℕ) : ℤ)) := by omega
    rw [this]; exact dvd_neg.mpr hpk1z
  have hpow : (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 [ZMOD (p : ℤ)] := by
    simpa using hkz.pow (m / p ^ m.factorization p)
  have h0 : (1 - (k : ℤ)) ≡ 0 [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have : (0 : ℤ) - (1 - (k : ℤ)) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [this]; exact hpk1z
  have h10 : (1 : ℤ) ≡ 0 [ZMOD (p : ℤ)] := hpow.symm.trans (hcon.trans h0)
  have h1 : (p : ℤ) ∣ 1 := by
    have := Int.modEq_iff_dvd.mp h10
    simpa using dvd_neg.mp this
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

private theorem wieferich_iff {k p e : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : ¬ p ∣ k - 1) :
    (1 - (k : ℤ)) ^ p ≡ 1 - (k : ℤ) [ZMOD (p : ℤ) ^ e] ↔
      (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ e] := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h1k : (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
  have hfac : (1 - (k : ℤ)) - (1 - (k : ℤ)) ^ p =
      ((k - 1 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) ^ (p - 1) - 1) := by
    rw [h1k, hp_odd.neg_pow]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    conv_lhs => rhs; rw [hp1, pow_succ]
    ring
  have hcopz : IsCoprime ((p : ℤ) ^ e) ((k - 1 : ℕ) : ℤ) := by
    have hc : Nat.Coprime (p ^ e) (k - 1) :=
      (hp.coprime_iff_not_dvd.mpr hcop).pow_left e
    simpa using (Nat.isCoprime_iff_coprime.mpr hc)
  have hdvd_iff : (p : ℤ) ^ e ∣ ((k - 1 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) ^ (p - 1) - 1) ↔
      (p : ℤ) ^ e ∣ ((k - 1 : ℕ) : ℤ) ^ (p - 1) - 1 :=
    ⟨hcopz.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [Int.modEq_iff_dvd, hfac, hdvd_iff]
  have hge1 : 1 ≤ (k - 1) ^ (p - 1) := one_le_pow₀ (by omega)
  have hcast : (((k - 1) ^ (p - 1) - 1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) ^ (p - 1) - 1 := by
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
  constructor
  · intro h
    have h' : (p : ℤ) ^ e ∣ (((k - 1) ^ (p - 1) - 1 : ℕ) : ℤ) := by rwa [hcast]
    have hn : p ^ e ∣ (k - 1) ^ (p - 1) - 1 := by
      rw [← Int.natCast_dvd_natCast]; push_cast; exact h'
    exact ((Nat.modEq_iff_dvd' hge1).mpr hn).symm
  · intro h
    have hn : p ^ e ∣ (k - 1) ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hge1).mp h.symm
    have h' : (p : ℤ) ^ e ∣ (((k - 1) ^ (p - 1) - 1 : ℕ) : ℤ) := by
      have := Int.natCast_dvd_natCast.mpr hn
      push_cast at this; exact this
    rwa [← hcast]

private theorem zmod_pow_iff {k p a : ℕ} :
    (k : ℤ) ^ a ≡ 1 - (k : ℤ) [ZMOD (p : ℤ)] ↔
      (k : ZMod p) ^ (a % orderOf (k : ZMod p)) = 1 - (k : ZMod p) := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [pow_mod_orderOf]

private theorem three_pow_wieferich_iff {k a : ℕ} (hk : 3 ≤ k) (hk3 : k % 3 = 2) :
    (1 - (k : ℤ)) ^ 3 ≡ 1 - (k : ℤ) [ZMOD (3 : ℤ) ^ a] ↔ 3 ^ a ∣ k - 2 := by
  have hfac : (1 - (k : ℤ)) - (1 - (k : ℤ)) ^ 3 =
      (((k - 1 : ℕ) : ℤ) * (k : ℤ)) * ((k - 2 : ℕ) : ℤ) := by
    have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    rw [h1, h2]; ring
  have hcop : IsCoprime ((3 : ℤ) ^ a) (((k - 1 : ℕ) : ℤ) * (k : ℤ)) := by
    have hc1 : Nat.Coprime 3 (k - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hc2 : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hc : Nat.Coprime (3 ^ a) ((k - 1) * k) := (hc1.mul_right hc2).pow_left a
    simpa using (Nat.isCoprime_iff_coprime.mpr hc)
  have hdvd_iff : (3 : ℤ) ^ a ∣ (((k - 1 : ℕ) : ℤ) * (k : ℤ)) * ((k - 2 : ℕ) : ℤ) ↔
      (3 : ℤ) ^ a ∣ ((k - 2 : ℕ) : ℤ) :=
    ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [Int.modEq_iff_dvd, hfac, hdvd_iff]
  rw [← Int.natCast_dvd_natCast]; push_cast; rfl

private theorem three_base_of_odd {k r : ℕ} (hk3 : k % 3 = 2) (hr : Odd r) :
    (k : ℤ) ^ r ≡ 1 - (k : ℤ) [ZMOD (3 : ℤ)] := by
  have hk' : (k : ℤ) ≡ -1 [ZMOD 3] := Int.modEq_iff_dvd.mpr ⟨-(k / 3 + 1 : ℤ), by omega⟩
  have h1k : (1 - (k : ℤ)) ≡ -1 [ZMOD 3] := Int.modEq_iff_dvd.mpr ⟨(k / 3 : ℤ), by omega⟩
  have hp := hk'.pow r
  rw [hr.neg_one_pow] at hp
  exact hp.trans h1k.symm

private theorem stable_pow {p e : ℕ} {b : ℤ} (hb : b ^ p ≡ b [ZMOD (p : ℤ) ^ e]) (j : ℕ) :
    b ^ (p ^ j) ≡ b [ZMOD (p : ℤ) ^ e] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact (ih.pow p).trans hb

private theorem local_to_global {k m : ℕ} (hm : 0 < m)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    (m : ℤ) ∣ (k : ℤ) ^ m + k - 1 := by
  have hprod : (m : ℤ) = ∏ p ∈ m.primeFactors, (p : ℤ) ^ m.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    conv_lhs => rw [← h]
    push_cast; rfl
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hc : Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q) :=
      ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    have hz := Nat.isCoprime_iff_coprime.mpr hc
    push_cast at hz; exact hz
  · intro p hp
    have he : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
    obtain ⟨h1, h2⟩ := hloc p hp
    have hmul : m = (m / p ^ m.factorization p) * p ^ m.factorization p :=
      (Nat.div_mul_cancel (Nat.ordProj_dvd m p)).symm
    have hlift : ((k : ℤ) ^ (m / p ^ m.factorization p)) ^ (p ^ m.factorization p) ≡
        (1 - (k : ℤ)) ^ (p ^ m.factorization p) [ZMOD (p : ℤ) ^ m.factorization p] := by
      have h' : (p : ℤ) ∣ (1 - (k : ℤ)) - (k : ℤ) ^ (m / p ^ m.factorization p) :=
        Int.modEq_iff_dvd.mp h1
      have hd := dvd_sub_pow_of_dvd_sub h' (m.factorization p)
      exact (Int.modEq_iff_dvd.mpr hd).of_dvd (pow_dvd_pow _ (by omega))
    have htot : (k : ℤ) ^ m ≡ 1 - (k : ℤ) [ZMOD (p : ℤ) ^ m.factorization p] := by
      conv_lhs => rw [hmul, pow_mul]
      exact hlift.trans (stable_pow h2 (m.factorization p))
    have hd := Int.modEq_iff_dvd.mp htot
    have heq : (k : ℤ) ^ m + k - 1 = -((1 - (k : ℤ)) - (k : ℤ) ^ m) := by ring
    rw [heq]; exact dvd_neg.mpr hd

-- ============================================================================
-- Section 2: Structural obstructions & cofactor extension theorems
-- ============================================================================

theorem isSquare_k_mul_one_sub_k {k p a : ℕ} (ha : Odd a)
    (hpow : (k : ZMod p) ^ a = 1 - (k : ZMod p)) :
    IsSquare ((k : ZMod p) * (1 - (k : ZMod p))) := by
  obtain ⟨t, rfl⟩ := ha
  refine ⟨(k : ZMod p) ^ (t + 1), ?_⟩
  rw [← hpow]
  calc (k : ZMod p) * (k : ZMod p) ^ (2 * t + 1)
      = (k : ZMod p) ^ ((2 * t + 1) + 1) := (pow_succ' (k : ZMod p) (2 * t + 1)).symm
    _ = (k : ZMod p) ^ (t + 1) * (k : ZMod p) ^ (t + 1) := by
        rw [← pow_add]; congr 1; omega

theorem two_le_primeFactors_of_large_prime {k m q : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hq : q ∈ m.primeFactors) (hqbig : 2 * k ≤ q)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    2 ≤ m.primeFactors.card := by
  by_contra hlt
  have hcard : m.primeFactors.card = 1 := by
    have hpos : 0 < m.primeFactors.card := Finset.card_pos.mpr ⟨q, hq⟩
    omega
  have hsing : m.primeFactors = {q} := Finset.card_eq_one.mp hcard |>.elim fun x hx => by
    have hxq : q = x := Finset.mem_singleton.mp (hx ▸ hq)
    rw [hx, hxq]
  have hm_eq : m = q ^ m.factorization q := by
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    rw [Finsupp.prod, Nat.support_factorization, hsing, Finset.prod_singleton] at h
    exact h.symm
  set e := m.factorization q
  have hdiv1 : m / q ^ e = 1 := by
    rw [hm_eq, Nat.div_self (pow_pos (Nat.prime_of_mem_primeFactors hq).pos e)]
  have hbase := (hloc q hq).1
  rw [hdiv1, pow_one] at hbase
  have hd : (q : ℤ) ∣ (1 - (k : ℤ)) - (k : ℤ) := Int.modEq_iff_dvd.mp hbase
  have hd' : (q : ℤ) ∣ ((2 * k - 1 : ℕ) : ℤ) := by
    have : ((2 * k - 1 : ℕ) : ℤ) = -((1 - (k : ℤ)) - (k : ℤ)) := by omega
    rw [this]; exact dvd_neg.mpr hd
  have hdn : q ∣ 2 * k - 1 := Int.natCast_dvd_natCast.mp hd'
  have hle : q ≤ 2 * k - 1 := Nat.le_of_dvd (by omega) hdn
  omega

theorem orderOf_dvd_and_odd_quot {k p a : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) (ha : Odd a)
    (hpow : (k : ZMod p) ^ a = 1 - (k : ZMod p)) :
    orderOf (1 - (k : ZMod p)) ∣ orderOf (k : ZMod p) ∧
    Odd (orderOf (k : ZMod p) / orderOf (1 - (k : ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := fun h0 => hpk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk0
  have hu : (u : ZMod p) = (k : ZMod p) := rfl
  have hord_u : orderOf u = orderOf (k : ZMod p) := (orderOf_units (y := u)).symm
  have hord_ua : orderOf (u ^ a) = orderOf (1 - (k : ZMod p)) := by
    rw [← orderOf_units (y := u ^ a), Units.val_pow_eq_pow_val, hu, hpow]
  have hord_eq : orderOf (1 - (k : ZMod p)) = orderOf (k : ZMod p) / Nat.gcd (orderOf (k : ZMod p)) a := by
    rw [← hord_ua, orderOf_pow, hord_u]
  have hpos : 0 < orderOf (k : ZMod p) := by
    rw [← hord_u]; exact orderOf_pos u
  constructor
  · rw [hord_eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  · rw [hord_eq]
    have hg : Nat.gcd (orderOf (k : ZMod p)) a ∣ orderOf (k : ZMod p) := Nat.gcd_dvd_left _ _
    rw [Nat.div_div_self hg hpos.ne']
    exact ha.of_dvd_nat (Nat.gcd_dvd_right _ _)

theorem minFac_orderOf_eq {k m : ℕ} (hm : 2 ≤ m)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    orderOf (1 - (k : ZMod m.minFac)) = orderOf (k : ZMod m.minFac) := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
  have hcop_k : Nat.Coprime m k := coprime_k_of_local (by omega) hloc
  have hpk : ¬ p ∣ k := fun h => hp.not_dvd_one (hcop_k.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd m) h)
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := fun h0 => hpk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  have hferm : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk0
  have hdvd_p1 : orderOf (k : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hferm
  have hcop_mp : Nat.Coprime (m / p ^ m.factorization p) (p - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqm hqp1 => ?_
    have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hqp1
    have hqm' : q ∣ m := dvd_trans hqm (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm'
    have hqp : q ≠ p := fun heq => Nat.not_dvd_ordCompl hp (by omega) (heq ▸ hqm)
    omega
  have hcop_ord : Nat.Coprime (orderOf (k : ZMod p)) (m / p ^ m.factorization p) :=
    (hcop_mp.coprime_dvd_right hdvd_p1).symm
  have hpow : (k : ZMod p) ^ (m / p ^ m.factorization p) = 1 - (k : ZMod p) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hloc p hpm).1
    simpa using this
  let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk0
  have hu : (u : ZMod p) = (k : ZMod p) := rfl
  have hord_u : orderOf u = orderOf (k : ZMod p) := (orderOf_units (y := u)).symm
  have hord_ua : orderOf (u ^ (m / p ^ m.factorization p)) = orderOf (1 - (k : ZMod p)) := by
    rw [← orderOf_units (y := u ^ (m / p ^ m.factorization p)), Units.val_pow_eq_pow_val, hu, hpow]
  rw [← hord_ua, orderOf_pow, hord_u, hcop_ord.gcd_eq_one, Nat.div_one]

theorem extend_cofactor {k m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hcop : Nat.Coprime m d)
    (hloc_m : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p])
    (hord_m : ∀ p ∈ m.primeFactors, orderOf (1 - (k : ZMod p)) ∣ d - 1)
    (hloc_d : ∀ q ∈ d.primeFactors,
      (k : ℤ) ^ (m * (d / q ^ d.factorization q)) ≡ 1 - k [ZMOD (q : ℤ)] ∧
      (1 - (k : ℤ)) ^ q ≡ 1 - k [ZMOD (q : ℤ) ^ d.factorization q]) :
    ∀ p ∈ (m * d).primeFactors,
      (k : ℤ) ^ ((m * d) / p ^ (m * d).factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ (m * d).factorization p] := by
  intro p hp
  rw [Nat.primeFactors_mul hm.ne' hd.ne', Finset.mem_union] at hp
  have hfac_eq : (m * d).factorization p = m.factorization p + d.factorization p := by
    rw [Nat.factorization_mul hm.ne' hd.ne', Finsupp.add_apply]
  rcases hp with hpm | hpd
  · have hpp := Nat.prime_of_mem_primeFactors hpm
    have hnotd : ¬ p ∣ d := fun h => hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) h)
    have hfd0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotd
    have hfe : (m * d).factorization p = m.factorization p := by omega
    have hdiv : (m * d) / p ^ (m * d).factorization p = (m / p ^ m.factorization p) * d := by
      rw [hfe, Nat.mul_div_right_comm (Nat.ordProj_dvd m p)]
    rw [hdiv, hfe]
    refine ⟨?_, (hloc_m p hpm).2⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [pow_mul]
    have hbase : (k : ZMod p) ^ (m / p ^ m.factorization p) = 1 - (k : ZMod p) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hloc_m p hpm).1
      simpa using this
    rw [hbase]
    obtain ⟨t, ht⟩ := hord_m p hpm
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    rw [hd1, pow_succ, ht, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  · have hpp := Nat.prime_of_mem_primeFactors hpd
    have hnotm : ¬ p ∣ m := fun h => hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hpd))
    have hfm0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotm
    have hfe : (m * d).factorization p = d.factorization p := by omega
    have hdiv : (m * d) / p ^ (m * d).factorization p = m * (d / p ^ d.factorization p) := by
      rw [hfe, Nat.mul_div_assoc m (Nat.ordProj_dvd d p)]
    rw [hdiv, hfe]
    exact hloc_d p hpd

-- ============================================================================
-- Section 3: Exact (Φ_6 + 3)-extraction forward & backward bridges
-- ============================================================================

private theorem phi6_not_dvd_three_of_mod_ne_two {k : ℕ} (hk3 : k % 3 ≠ 2) :
    ¬ 3 ∣ k ^ 2 - k + 1 := by
  intro h
  have hz : (3 : ℤ) ∣ ((k ^ 2 - k + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
  rw [TheorySix.phi_cast] at hz
  obtain ⟨t, ht⟩ := hz
  rcases show k % 3 = 0 ∨ k % 3 = 1 by omega with h0 | h1
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, (k : ℤ) = 3 * q := ⟨(k / 3 : ℕ), by omega⟩
    rw [hq] at ht
    have : 3 * (3 * q ^ 2 - q - t) = -1 := by linarith
    omega
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, (k : ℤ) = 3 * q + 1 := ⟨(k / 3 : ℕ), by omega⟩
    rw [hq] at ht
    have : 3 * (3 * q ^ 2 + q - t) = -1 := by linarith
    omega

private theorem phi6_coprime_k_sub_one (k : ℕ) :
    Nat.Coprime (k ^ 2 - k + 1) (k - 1) := by
  have heq : k ^ 2 - k + 1 = k * (k - 1) + 1 := by
    have : k * (k - 1) = k ^ 2 - k := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    omega
  rw [heq]
  exact Nat.Coprime.symm (by simp [add_comm])

private theorem rebuild_from_core {k c r q B : ℕ} (hk : 3 ≤ k) (hc : 0 < c) (hr : 0 < r)
    (hq : q ∈ r.primeFactors) (hqB : B < q)
    (hcop_all : Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)))
    (hc_case : (k % 3 = 2 ∧ ∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
      (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5)))
    (hcore : ∀ p ∈ r.primeFactors,
      (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
        1 - (k : ZMod p) ∧
      (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]) :
    ∃ m q' : ℕ, 0 < m ∧ q' ∈ m.primeFactors ∧ B < q' ∧
      ∀ p ∈ m.primeFactors,
        (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
        (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p] := by
  have hcop6 : Nat.Coprime r 6 := hcop_all.coprime_dvd_right (by exact ⟨k * (k - 1) * (k ^ 2 - k + 1), by ring⟩)
  have hcop2 : Nat.Coprime r 2 := hcop6.coprime_dvd_right ⟨3, by norm_num⟩
  have hcop3 : Nat.Coprime r 3 := hcop6.coprime_dvd_right ⟨2, by norm_num⟩
  have hcop_k1 : Nat.Coprime r (k - 1) := hcop_all.coprime_dvd_right ⟨6 * k * (k ^ 2 - k + 1), by ring⟩
  have hcop_Q : Nat.Coprime r (k ^ 2 - k + 1) := hcop_all.coprime_dvd_right ⟨6 * k * (k - 1), by ring⟩
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]
    by_contra h
    have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.prime_two.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd h2r (dvd_refl 2))
  have hcop_rc : Nat.Coprime r c := by
    rcases hc_case with ⟨_, a, _, rfl, _⟩ | ⟨hcQ, _, _⟩
    · exact hcop3.pow_right a
    · exact hcop_Q.coprime_dvd_right hcQ
  refine ⟨c * r, q, Nat.mul_pos hc hr, ?_, hqB, ?_⟩
  · rw [Nat.primeFactors_mul hc.ne' hr.ne', Finset.mem_union]; exact Or.inr hq
  · intro p hp
    rw [Nat.primeFactors_mul hc.ne' hr.ne', Finset.mem_union] at hp
    have hfac_eq : (c * r).factorization p = c.factorization p + r.factorization p := by
      rw [Nat.factorization_mul hc.ne' hr.ne', Finsupp.add_apply]
    rcases hp with hpc | hpr
    · have hpp := Nat.prime_of_mem_primeFactors hpc
      have hnotr : ¬ p ∣ r := fun h => hpp.not_dvd_one (hcop_rc.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hpc))
      have hfr0 : r.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotr
      have hfe : (c * r).factorization p = c.factorization p := by omega
      have hdiv : (c * r) / p ^ (c * r).factorization p = (c / p ^ c.factorization p) * r := by
        rw [hfe, Nat.mul_div_right_comm (Nat.ordProj_dvd c p)]
      rw [hdiv, hfe]
      rcases hc_case with ⟨hk3, a, ha1, rfl, h3dvd⟩ | ⟨hcQ, hc3, hr5⟩
      · have hp3 : p = 3 := by
          have hd : p ∣ 3 ^ a := Nat.dvd_of_mem_primeFactors hpc
          exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
        subst hp3
        have hf3 : (3 ^ a).factorization 3 = a := by
          rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
        rw [hf3, Nat.div_self (pow_pos (by omega) a), one_mul]
        exact ⟨three_base_of_odd hk3 hr_odd, (three_pow_wieferich_iff hk hk3).mpr h3dvd⟩
      · have hcne1 : c ≠ 1 := by
          intro h1; subst h1; simp at hpc
        have hr_mod6 : r % 6 = 5 := hr5 hcne1
        have hcp_dvd : c / p ^ c.factorization p ∣ k ^ 2 - k + 1 :=
          dvd_trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd c p)) hcQ
        have hcp_not3 : ¬ 3 ∣ c / p ^ c.factorization p :=
          fun h => hc3 (dvd_trans h (Nat.div_dvd_of_dvd (Nat.ordProj_dvd c p)))
        have hcp_mod6 : (c / p ^ c.factorization p) % 6 = 1 :=
          theory_phi6_dvd_mod6 k _ hcp_not3 hcp_dvd
        have hexp6 : ((c / p ^ c.factorization p) * r) % 6 = 5 := by
          rw [Nat.mul_mod, hcp_mod6, hr_mod6]
        have hbase : (k : ℤ) ^ ((c / p ^ c.factorization p) * r) ≡ 1 - (k : ℤ) [ZMOD (p : ℤ)] := by
          obtain ⟨t, _, ht, _⟩ := TheorySix.factor (k : ℤ) hexp6
          rw [← TheorySix.phi_cast k] at ht
          have hpQ : p ∣ k ^ 2 - k + 1 := dvd_trans (Nat.dvd_of_mem_primeFactors hpc) hcQ
          have hpdvd : (p : ℤ) ∣ (k : ℤ) ^ ((c / p ^ c.factorization p) * r) + k - 1 := by
            rw [ht]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpQ) t
          apply Int.ModEq.symm
          apply Int.modEq_iff_dvd.mpr
          have : (k : ℤ) ^ ((c / p ^ c.factorization p) * r) - (1 - (k : ℤ)) =
              (k : ℤ) ^ ((c / p ^ c.factorization p) * r) + k - 1 := by ring
          rw [this]; exact hpdvd
        have hp_mod6 : p % 6 = 1 :=
          theory_phi6_prime_mod6 k p hpp (fun h3 => hc3 (h3 ▸ Nat.dvd_of_mem_primeFactors hpc))
            (dvd_trans (Nat.dvd_of_mem_primeFactors hpc) hcQ)
        have hp2 : p ≠ 2 := by omega
        have hcop_pk1 : ¬ p ∣ k - 1 := fun h =>
          hpp.not_dvd_one ((phi6_coprime_k_sub_one k).gcd_eq_one ▸
            Nat.dvd_gcd (dvd_trans (Nat.dvd_of_mem_primeFactors hpc) hcQ) h)
        have hwief := theory_phi6_wieferich k c p hk hcQ hc3 hpc
        exact ⟨hbase, (wieferich_iff hk hpp hp2 hcop_pk1).mpr hwief⟩
    · have hpp := Nat.prime_of_mem_primeFactors hpr
      have hnotc : ¬ p ∣ c := fun h => hpp.not_dvd_one (hcop_rc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpr) h)
      have hfc0 : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotc
      have hfe : (c * r).factorization p = r.factorization p := by omega
      have hdiv : (c * r) / p ^ (c * r).factorization p = c * (r / p ^ r.factorization p) := by
        rw [hfe, Nat.mul_div_assoc c (Nat.ordProj_dvd r p)]
      rw [hdiv, hfe]
      obtain ⟨hzmod, hwief⟩ := hcore p hpr
      have hp2 : p ≠ 2 := fun h2 => Nat.prime_two.not_dvd_one
        (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (h2 ▸ Nat.dvd_of_mem_primeFactors hpr) (dvd_refl 2))
      have hpk1 : ¬ p ∣ k - 1 := fun h => hpp.not_dvd_one
        (hcop_k1.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpr) h)
      exact ⟨zmod_pow_iff.mpr hzmod, (wieferich_iff hk hpp hp2 hpk1).mpr hwief⟩

private theorem extract_to_core {k m q B : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hq : q ∈ m.primeFactors) (hqbig : max B (k ^ 2 - k + 1) < q)
    (hloc : ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ m.factorization p) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ m.factorization p]) :
    ∃ c r : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      ((k % 3 = 2 ∧ ∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
        (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5))) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p] := by
  have hm_odd : Odd m := odd_of_local hm hloc
  have hcop_k : Nat.Coprime m k := coprime_k_of_local hm hloc
  have hcop_k1 : Nat.Coprime m (k - 1) := coprime_k_sub_one_of_local hk hm hloc
  have hqB : B < q := lt_of_le_of_lt (le_max_left _ _) hqbig
  have hqQ : k ^ 2 - k + 1 < q := lt_of_le_of_lt (le_max_right _ _) hqbig
  have hQ_ge7 : 7 ≤ k ^ 2 - k + 1 := by
    have hmul3 : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
    rw [sq]; omega
  have hq_gt3 : 3 < q := by omega
  have hcore_of_split : ∀ c r : ℕ, 0 < c → 0 < r → c * r = m → Nat.Coprime r c →
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p] := by
    intro c r hc hr hcr hcop_rc p hpr
    have hpp := Nat.prime_of_mem_primeFactors hpr
    have hpm : p ∈ m.primeFactors := by
      rw [← hcr, Nat.primeFactors_mul hc.ne' hr.ne', Finset.mem_union]; exact Or.inr hpr
    have hnotc : ¬ p ∣ c := fun h => hpp.not_dvd_one
      (hcop_rc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpr) h)
    have hfc0 : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotc
    have hfe : m.factorization p = r.factorization p := by
      rw [← hcr, Nat.factorization_mul hc.ne' hr.ne', Finsupp.add_apply, hfc0, zero_add]
    have hdiv : m / p ^ m.factorization p = c * (r / p ^ r.factorization p) := by
      rw [hfe, ← hcr, Nat.mul_div_assoc c (Nat.ordProj_dvd r p)]
    obtain ⟨hbase, hwief⟩ := hloc p hpm
    rw [hdiv] at hbase
    rw [hfe] at hwief
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      obtain ⟨t, ht⟩ := hm_odd
      have := Nat.dvd_of_mem_primeFactors hpm; omega
    have hpk1 : ¬ p ∣ k - 1 := fun h => hpp.not_dvd_one
      (hcop_k1.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) h)
    exact ⟨zmod_pow_iff.mp hbase, (wieferich_iff hk hpp hp2 hpk1).mp hwief⟩
  have hcop_base : ∀ r : ℕ, r ∣ m → ¬ 3 ∣ r → Nat.Coprime r (k ^ 2 - k + 1) →
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) := by
    intro r hrm hr3 hrQ
    have hr_odd : Odd r := hm_odd.of_dvd_nat hrm
    have hr2 : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        obtain ⟨t, ht⟩ := hr_odd; omega
    have hr3c : Nat.Coprime r 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hr3).symm
    have hr6 : Nat.Coprime r 6 := by
      simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hr2.mul_right hr3c
    have hrk : Nat.Coprime r k := hcop_k.coprime_dvd_left hrm
    have hrk1 : Nat.Coprime r (k - 1) := hcop_k1.coprime_dvd_left hrm
    exact ((hr6.mul_right hrk).mul_right hrk1).mul_right hrQ
  by_cases h3m : 3 ∣ m
  · have hk3 : k % 3 = 2 := by
      by_contra hne
      rcases show k % 3 = 0 ∨ k % 3 = 1 by omega with h0 | h1
      · exact Nat.prime_three.not_dvd_one (hcop_k.gcd_eq_one ▸ Nat.dvd_gcd h3m (Nat.dvd_of_mod_eq_zero h0))
      · exact Nat.prime_three.not_dvd_one (hcop_k1.gcd_eq_one ▸ Nat.dvd_gcd h3m (Nat.dvd_of_mod_eq_zero (by omega)))
    set a := m.factorization 3
    have ha1 : 1 ≤ a := by
      have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3m, hm.ne'⟩
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ h3mem))
    set c := 3 ^ a
    set r := m / c
    have hc : 0 < c := pow_pos (by omega) a
    have hcr : c * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 3)
    have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hm (Nat.ordProj_dvd m 3)) hc
    have hr3 : ¬ 3 ∣ r := Nat.not_dvd_ordCompl Nat.prime_three hm.ne'
    have hcop_rc : Nat.Coprime r c := (Nat.prime_three.coprime_iff_not_dvd.mpr hr3).symm.pow_right a
    have h3dvd : c ∣ k - 2 := by
      have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3m, hm.ne'⟩
      exact (three_pow_wieferich_iff hk hk3).mp (hloc 3 h3mem).2
    have hrQ : Nat.Coprime r (k ^ 2 - k + 1) := by
      refine Nat.coprime_of_dvd fun p hp hpr hpQ => ?_
      have hp3 : p ≠ 3 := fun h3 => hr3 (h3 ▸ hpr)
      have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpr ⟨c, by linarith⟩, hm.ne'⟩
      have hmp_odd : Odd (m / p ^ m.factorization p) :=
        hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
      have hmp5 : (m / p ^ m.factorization p) % 6 = 5 :=
        theory_phi6_force k p _ hp hp3 hpQ hmp_odd (hloc p hpm).1
      have hp6 : p % 6 = 1 := theory_phi6_prime_mod6 k p hp hp3 hpQ
      have hpe6 : (p ^ m.factorization p) % 6 = 1 := by rw [Nat.pow_mod, hp6]; norm_num
      have hm5 : m % 6 = 5 := by
        rw [← Nat.div_mul_cancel (Nat.ordProj_dvd m p), Nat.mul_mod, hmp5, hpe6]
      obtain ⟨t, ht⟩ := h3m; omega
    have hqr : q ∈ r.primeFactors := by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq3 : ¬ q ∣ c := fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow hd)
        omega
      have hqm : q ∣ c * r := hcr.symm ▸ Nat.dvd_of_mem_primeFactors hq
      exact Nat.mem_primeFactors.mpr ⟨hqp, (hqp.dvd_mul.mp hqm).resolve_left hq3, hr.ne'⟩
    refine ⟨c, r, hc, hr, hqr, hqB, hcop_base r ⟨c, by linarith⟩ hr3 hrQ,
      Or.inl ⟨hk3, a, ha1, rfl, h3dvd⟩, hcore_of_split c r hc hr hcr hcop_rc⟩
  · by_cases hm5 : m % 6 = 5
    · set c := Nat.gcd m (k ^ 2 - k + 1)
      set r := m / c
      have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hm
      have hcm : c ∣ m := Nat.gcd_dvd_left _ _
      have hcQ : c ∣ k ^ 2 - k + 1 := Nat.gcd_dvd_right _ _
      have hcr : c * r = m := Nat.mul_div_cancel' hcm
      have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hcm) hc
      have hc3 : ¬ 3 ∣ c := fun h => h3m (dvd_trans h hcm)
      have hr3 : ¬ 3 ∣ r := fun h => h3m (dvd_trans h ⟨c, by linarith⟩)
      have hrQ : Nat.Coprime r (k ^ 2 - k + 1) :=
        theory_phi6_coprime_core k m hk hm5 (local_to_global hm hloc)
      have hcop_rc : Nat.Coprime r c := hrQ.coprime_dvd_right hcQ
      have hc6 : c % 6 = 1 := theory_phi6_dvd_mod6 k c hc3 hcQ
      have hr5 : r % 6 = 5 := by
        have : (c * r) % 6 = 5 := hcr.symm ▸ hm5
        rw [Nat.mul_mod, hc6] at this
        omega
      have hqr : q ∈ r.primeFactors := by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqc : ¬ q ∣ c := fun hd => by
          have hle1 : q ≤ c := Nat.le_of_dvd hc hd
          have hle2 : c ≤ k ^ 2 - k + 1 := Nat.le_of_dvd (by omega) hcQ
          omega
        have hqm : q ∣ c * r := hcr.symm ▸ Nat.dvd_of_mem_primeFactors hq
        exact Nat.mem_primeFactors.mpr ⟨hqp, (hqp.dvd_mul.mp hqm).resolve_left hqc, hr.ne'⟩
      refine ⟨c, r, hc, hr, hqr, hqB, hcop_base r ⟨c, by linarith⟩ hr3 hrQ,
        Or.inr ⟨hcQ, hc3, fun _ => hr5⟩, hcore_of_split c r hc hr hcr hcop_rc⟩
    · have hmQ : Nat.Coprime m (k ^ 2 - k + 1) := by
        refine Nat.coprime_of_dvd fun p hp hpm hpQ => ?_
        have hp3 : p ≠ 3 := fun h3 => h3m (h3 ▸ hpm)
        have hpmf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
        have hmp_odd : Odd (m / p ^ m.factorization p) :=
          hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
        have hmp5 : (m / p ^ m.factorization p) % 6 = 5 :=
          theory_phi6_force k p _ hp hp3 hpQ hmp_odd (hloc p hpmf).1
        have hp6 : p % 6 = 1 := theory_phi6_prime_mod6 k p hp hp3 hpQ
        have hpe6 : (p ^ m.factorization p) % 6 = 1 := by rw [Nat.pow_mod, hp6]; norm_num
        have hm5' : m % 6 = 5 := by
          rw [← Nat.div_mul_cancel (Nat.ordProj_dvd m p), Nat.mul_mod, hmp5, hpe6]
        exact hm5 hm5'
      refine ⟨1, m, Nat.one_pos, hm, hq, hqB, hcop_base m (dvd_refl m) h3m hmQ,
        Or.inr ⟨one_dvd _, by omega, fun h => (h rfl).elim⟩,
        hcore_of_split 1 m Nat.one_pos hm (one_mul m) (Nat.coprime_one_right m)⟩

-- ============================================================================
-- Section 4: Reduced hypotheses H1, H2, main reduction, and exact equivalence
-- ============================================================================

/-- The 3-seeded regime (`k % 3 = 2`, where `3 ∣ 2 * k - 1` and `3 ∣ k^2 - k + 1`):
after extracting either a 3-power `c = 3^a ∣ k - 2` or a 3-free divisor `c ∣ k^2 - k + 1`
(forcing `r % 6 = 5` whenever `c ≠ 1`), the core `r` is coprime to `6 * k * (k - 1) * (k^2 - k + 1)`,
contains a prime `q > B`, and satisfies the order-reduced ZMod and ℕ Wieferich conditions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 2 → ∀ B : ℕ,
    ∃ c r q : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      ((∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
        (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5))) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]

/-- The 3-free regime (`k % 3 ≠ 2`, where `3 ∤ m` and `3 ∤ k^2 - k + 1` for every solution `m`):
after extracting the cyclotomic divisor `c ∣ k^2 - k + 1` (forcing `r % 6 = 5` whenever `c ≠ 1`),
the core `r` is coprime to `6 * k * (k - 1) * (k^2 - k + 1)`, contains a prime `q > B`, and
satisfies the order-reduced ZMod and ℕ Wieferich conditions. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 ≠ 2 → ∀ B : ℕ,
    ∃ c r q : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      c ∣ k ^ 2 - k + 1 ∧ (c ≠ 1 → r % 6 = 5) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]

theorem main : H1 → H2 → OMA.R_oeis_a327943_R1.H2 := by
  intro h1 h2 k hk B
  by_cases hk3 : k % 3 = 2
  · obtain ⟨c, r, q, hc, hr, hq, hqB, hcop, hcase, hcore⟩ := h1 k hk hk3 B
    refine rebuild_from_core hk hc hr hq hqB hcop ?_ hcore
    rcases hcase with h3 | hQ
    · exact Or.inl ⟨hk3, h3⟩
    · exact Or.inr hQ
  · obtain ⟨c, r, q, hc, hr, hq, hqB, hcop, hcQ, hr5, hcore⟩ := h2 k hk hk3 B
    have hc3 : ¬ 3 ∣ c := fun h => phi6_not_dvd_three_of_mod_ne_two hk3 (dvd_trans h hcQ)
    exact rebuild_from_core hk hc hr hq hqB hcop (Or.inr ⟨hcQ, hc3, hr5⟩) hcore

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a327943_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩; exact main h1 h2
  · intro hR
    refine ⟨?_, ?_⟩
    · intro k hk hk3 B
      obtain ⟨m, q, hm, hq, hqbig, hloc⟩ := hR k hk (max B (k ^ 2 - k + 1))
      obtain ⟨c, r, hc, hr, hqr, hqB, hcop, hcase, hcore⟩ := extract_to_core hk hm hq hqbig hloc
      refine ⟨c, r, q, hc, hr, hqr, hqB, hcop, ?_, hcore⟩
      rcases hcase with ⟨_, h3⟩ | hQ
      · exact Or.inl h3
      · exact Or.inr hQ
    · intro k hk hk3 B
      obtain ⟨m, q, hm, hq, hqbig, hloc⟩ := hR k hk (max B (k ^ 2 - k + 1))
      obtain ⟨c, r, hc, hr, hqr, hqB, hcop, hcase, hcore⟩ := extract_to_core hk hm hq hqbig hloc
      rcases hcase with ⟨hk3', _⟩ | ⟨hcQ, _, hr5⟩
      · exact (hk3 hk3').elim
      · exact ⟨c, r, q, hc, hr, hqr, hqB, hcop, hcQ, hr5, hcore⟩

end OMA.R_oeis_a327943_R1_H2_R1
