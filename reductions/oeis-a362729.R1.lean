import OMAStatements.S_oeis_a362729
import Mathlib

/-!
# OEIS A362729, reduction R1

a(n) = [x^n] (E(x)/E(-x))^n with E(x) = exp(Sum_{k>=1} A108628(k-1) x^k/k). Conjecture (Bala):
a(n p^r) = a(n p^(r-1)) mod p^(3r) for primes p >= 7.

What is proved here (in Lean, from H1 and H2): the conjecture for every n and every
r <= 2 v_p(n) + 1; in particular the first level r = 1 for every n.

Hypotheses:
* H1: the seed congruence c(m p^s - 1) = c(m p^(s-1) - 1) mod p^(3s) for p >= 7, and mod p^s
  for every odd prime (Gauss congruence; it gives integrality of the series). This is the
  Apery-like supercongruence expected from the literature (Straub-type results); here it is
  assumed, not formalised, and checked numerically (primes up to 50, s = 1, 2, indices up to 2600).
  Note the shifted index: the unshifted form c(m p) vs c(m) is false.
* H2: S_p = Sum_{s=1}^{p-1} c(s-1) c(p-s-1) / s^2 = 0 in Z/p for p >= 7 (checked numerically
  for 7 <= p < 1200; S_5 is not 0, matching the failure of the claim at p = 5; this residue was found by DomTheDeveloper).
* H3: the remaining deep levels r >= 2 v_p(n) + 2 (open).

Proof route: E(x)/E(-x) = exp(Lodd); Dwork split H^(pM) = H(x^p)^M exp(pM D); termwise p-adic
bounds of exp(N D) - 1 (linear term from H1, quadratic term from a Lucas congruence
c(pa+s) = F_a c(s) mod p, the reflection s -> p-s and H2, cubic and higher terms automatic for
p >= 7); the coefficients of H^M are controlled by the log derivative.
Credits: the Dwork-split and integrality machinery is adapted from the merged proofs of
oeis-a362730 (Daniel Whorlow) and oeis-a362722; the S_p residue and the reflection argument
follow DomTheDeveloper's notes on this problem.
-/

/-!
Part A for OEIS A362729: the ratio E(x)/E(-x) is the exponential of the odd part of the
logarithm (bridge), and, given the Gauss congruences for the input sequence at odd primes,
every power of that exponential has integer coefficients (integral).
Adapted from the merged proofs for A362722 and A362730.
-/

namespace A729A
open PowerSeries Finset
open scoped PowerSeries Nat

-- Formal exponential

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    PowerSeries.expand q hq ((exp ℚ).subst f) = (exp ℚ).subst (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem formalExp_zero : (exp ℚ).subst (0 : ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)

theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c : ℚ) * f) = ((exp ℚ).subst f) ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact formalExp_zero
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

theorem formalExp_neg {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    (exp ℚ).subst (-f) = ((exp ℚ).subst f)⁻¹ := by
  have hn : constantCoeff (-f) = 0 := by simp [hf]
  have hd : (exp ℚ).subst f * (exp ℚ).subst (-f) = 1 := by
    rw [← formalExp_add hf hn, add_neg_cancel, formalExp_zero]
  have hc : constantCoeff ((exp ℚ).subst f) ≠ 0 := by simp [formalExp_constant hf]
  apply mul_left_cancel₀ (show (exp ℚ).subst f ≠ 0 by
    intro h
    exact hc (by rw [h, map_zero]))
  exact hd.trans (((exp ℚ).subst f).mul_inv_cancel hc).symm

theorem evalNeg_exp_subst {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    evalNegHom ((exp ℚ).subst f) = (exp ℚ).subst (rescale (-1 : ℚ) f) := by
  change rescale (-1 : ℚ) _ = _
  rw [rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf) (HasSubst.smul_X' (-1 : ℚ))]

-- The bridge: E(x)/E(-x) is the exponential of the odd logarithm

theorem bridge :
    OMA.S_oeis_a362729.E * (PowerSeries.evalNegHom OMA.S_oeis_a362729.E)⁻¹ =
      (PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0)) := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ⟦X⟧, L = PowerSeries.mk fun k => (OMA.S_oeis_a362729.c (k - 1) : ℚ) / k :=
    ⟨_, rfl⟩
  have hL : constantCoeff L = 0 := by simp [hLdef]
  have hE : OMA.S_oeis_a362729.E = (exp ℚ).subst L := by rw [hLdef]; rfl
  have hR : constantCoeff (rescale (-1 : ℚ) L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_zero_eq_constantCoeff, hL, mul_zero]
  have hnR : constantCoeff (-rescale (-1 : ℚ) L) = 0 := by simp [hR]
  have hodd : PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) = L + -rescale (-1 : ℚ) L := by
    ext j
    simp only [coeff_mk, map_add, map_neg, coeff_rescale, hLdef]
    split_ifs with h
    · rw [(Nat.odd_iff.mpr h).neg_one_pow]
      ring
    · rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]
      ring
  rw [hE, evalNeg_exp_subst hL, hodd, formalExp_add hL hnR, formalExp_neg hR]

-- Valuation bounds, written out as: x = 0 or k ≤ v_p(x)

section Val
variable {ι : Type*}
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : (x = 0 ∨ l ≤ padicValRat p (x))) : (x = 0 ∨ k ≤ padicValRat p (x)) :=
  hx.imp_right (hkl.trans ·)

theorem valGE_add {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x + y = 0 ∨ k ≤ padicValRat p (x + y)) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
theorem valGE_neg {x : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) : (-x = 0 ∨ k ≤ padicValRat p (-x)) := by
  rcases hx with rfl | hx
  · simp
  · exact Or.inr (by rwa [padicValRat.neg])

theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x - y = 0 ∨ k ≤ padicValRat p (x - y)) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ l ≤ padicValRat p (y))) :
    (x * y = 0 ∨ k + l ≤ padicValRat p (x * y)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i = 0 ∨ k ≤ padicValRat p (f i))) :
    (∑ i ∈ s, f i = 0 ∨ k ≤ padicValRat p (∑ i ∈ s, f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

omit [Fact p.Prime] in
theorem valGE_nat (j : ℕ) : ((j : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ))) := by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

omit [Fact p.Prime] in
theorem valGE_int (z : ℤ) : ((z : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((z : ℚ))) := by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem valGE_p_pow (k : ℕ) : ((p : ℚ) ^ k = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k)) := by
  have hp := Fact.out (p := p.Prime)
  right
  rw [← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]

theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (hg : ∀ i ≤ n, (coeff i g = 0 ∨ v ≤ padicValRat p (coeff i g))) :
    (coeff n (f * g) = 0 ∨ u + v ≤ padicValRat p (coeff n (f * g))) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f))) (k : ℕ) :
    (coeff n (f ^ k) = 0 ∨ (k : ℤ) * u ≤ padicValRat p (coeff n (f ^ k))) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (n : ℕ) : (coeff n ((exp ℚ).subst f - 1) = 0 ∨ u ≤ padicValRat p (coeff n ((exp ℚ).subst f - 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn]
  have hfact : (1 / (k ! : ℚ) = 0 ∨ -(padicValNat p (k !) : ℤ) ≤ padicValRat p (1 / (k ! : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

theorem local_den {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

theorem norm_le_one_of_val {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) :
    ‖(x : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one (local_den hx)

theorem val_one_of_norm_lt {x : ℚ} (hx : ‖(x : ℚ_[p])‖ < 1) : (x = 0 ∨ (1 : ℤ) ≤ padicValRat p (x)) := by
  rcases eq_or_ne x 0 with h | h
  · exact Or.inl h
  right
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero h] at hx
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hx' : (p : ℚ) ^ (-padicValRat p x) < 1 := by exact_mod_cast hx
  have := (zpow_lt_one_iff_right₀ hp1).mp hx'
  omega

-- Integrality at one prime (Frobenius congruence and the Dieudonne-Dwork step)

private theorem pow_congr_expand {f : ℚ⟦X⟧}
    (hf : ∀ i, (coeff i f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i f))) (n : ℕ) :
    (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  let g : ℤ_[p]⟦X⟧ := PowerSeries.mk (fun i => ⟨((coeff i f : ℚ) : ℚ_[p]), norm_le_one_of_val (hf i)⟩)
  have hg : g.map PadicInt.Coe.ringHom = f.map (Rat.castHom ℚ_[p]) := by
    ext i
    rw [coeff_map, coeff_map]
    simp only [g]
    erw [coeff_mk]
    rfl
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.toZMod = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero).map
        (frobenius (ZMod p) p) = (g.map PadicInt.toZMod)^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact ZMod.pow_card x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] at hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.Coe.ringHom =
      (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero).map (Rat.castHom ℚ_[p]) := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg, map_sub, map_pow, PowerSeries.map_expand]
  have hc := congrArg (coeff n) hMap
  rw [coeff_map, coeff_map] at hc
  apply val_one_of_norm_lt
  rw [PadicInt.norm_def] at hn
  change ‖((coeff n (g^p - g.expand p _) : ℤ_[p]) : ℚ_[p])‖ < 1 at hn
  have : ((coeff n (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero) : ℤ_[p]) : ℚ_[p]) =
    ((coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero) : ℚ) : ℚ_[p]) := hc
  rwa [this] at hn

private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp

private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, coeff_mul_first (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]

theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, (coeff j (G - 1) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (G - 1))))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : (coeff n F = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n F)) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, (coeff j f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff j f)) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := pow_congr_expand hf n
    have h3eq : (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero)
        (g := G-1) (n := n) (u := 0) (v := 1)
        (fun i hi => (show (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero))) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact Or.inl rfl)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) =
        coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, pow_first_difference (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · exact Or.inl hc
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega

-- Exponential of a logarithm with Gauss-congruent input

theorem log_gauss_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (j : ℕ) :
    (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  have hp := Fact.out (p := p.Prime)
  rw [map_sub, coeff_C_mul, coeff_expand]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  by_cases hd : p ∣ j
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
    simp only [coeff_mk, Nat.cast_mul]
    have he : (p : ℚ)*(b (p*m)/((p : ℚ)*(m : ℚ))) - b m/(m : ℚ) =
        (b (p*m) - b m) * (m : ℚ)⁻¹ := by
      have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    rw [he]
    have hs := hg m hm
    have hv : ((m : ℚ)⁻¹ = 0 ∨ (-(padicValNat p m : ℤ)) ≤ padicValRat p ((m : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul hs hv)
  · rw [if_neg hd, sub_zero]
    simp only [coeff_mk, div_eq_mul_inv]
    have hv : ((j : ℚ)⁻¹ = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
      simp
    have hprime : ((p : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat p ((p : ℚ))) := Or.inr (padicValRat.self hp.one_lt).ge
    simpa only [add_zero] using valGE_mul hprime (valGE_mul (hb j) hv)

theorem exp_integral_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (n : ℕ) : (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))))) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ⟦X⟧, L = PowerSeries.mk fun i => b i / (i : ℚ) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL0 : constantCoeff L = 0 := by simp [hLdef]
  obtain ⟨d, hddef⟩ : ∃ d : ℚ⟦X⟧, d = C (p : ℚ) * L - L.expand p hp.ne_zero := ⟨_, rfl⟩
  have hd : constantCoeff d = 0 := by
    rw [hddef, ← coeff_zero_eq_constantCoeff, map_sub, coeff_C_mul, coeff_expand]
    simp [coeff_zero_eq_constantCoeff, hL0]
  refine integral_of_prime_factor (F := (exp ℚ).subst L) (G := (exp ℚ).subst d)
    (formalExp_constant hL0)
    (fun j => formalExp_sub_one_valGE le_rfl hd (by
      intro i
      rw [hddef, hLdef]
      exact log_gauss_gen b hb hg i) j) ?_ n
  rw [← formalExp_C_nat_mul hL0 p, formalExp_expand hL0, ← formalExp_add (by simp [hL0]) hd]
  congr 1
  rw [hddef]
  ring

end Val

theorem integral_of_valuations {x : ℚ}
    (h : ∀ p : ℕ, p.Prime → (x = 0 ∨ (0 : ℤ) ≤ padicValRat p x)) : ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact local_den (h p hp) hpdiv

-- The odd input sequence b(j) = 2 c(j-1) for odd j, 0 for even j

theorem odd_input_gauss
    (hG : ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (OMA.S_oeis_a362729.c (m * q ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * q ^ (s - 1) - 1) : ℤ))
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    (((if (p * m) % 2 = 1 then 2 * OMA.S_oeis_a362729.c ((p * m) - 1) else 0 : ℕ) : ℚ) - ((if m % 2 = 1 then 2 * OMA.S_oeis_a362729.c (m - 1) else 0 : ℕ) : ℚ) = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (((if (p * m) % 2 = 1 then 2 * OMA.S_oeis_a362729.c ((p * m) - 1) else 0 : ℕ) : ℚ) - ((if m % 2 = 1 then 2 * OMA.S_oeis_a362729.c (m - 1) else 0 : ℕ) : ℚ))) := by
  have hp := Fact.out (p := p.Prime)
  by_cases h2 : p = 2
  · subst h2
    have he : (2*m) % 2 ≠ 1 := by omega
    rw [if_neg he]
    by_cases hodd : m % 2 = 1
    · rw [if_pos hodd]
      have hd : ¬2 ∣ m := by omega
      rw [padicValNat.eq_zero_of_not_dvd hd]
      push_cast
      have hv : ((2 : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat 2 ((2 : ℚ))) := Or.inr (padicValRat.self (p := 2) (by decide)).ge
      have ht := valGE_neg (valGE_mul hv (valGE_nat (p := 2) (OMA.S_oeis_a362729.c (m - 1))))
      simpa only [Nat.cast_zero, zero_add, add_zero, zero_sub, neg_mul] using ht
    · rw [if_neg hodd]
      simp
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have hpar : (p*m) % 2 = m % 2 := by rw [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod]
    rw [hpar]
    by_cases hodd : m % 2 = 1
    · rw [if_pos hodd, if_pos hodd]
      obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
      have hm0pos : 0 < m0 := by
        rcases Nat.eq_zero_or_pos m0 with h | h
        · rw [h, mul_zero] at hm0
          exact absurd hm0 hm
        · exact h
      have h := hG p hp hp3 m0 (padicValNat p m + 1) hm0pos (by omega)
      have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by
        conv_rhs => rw [hm0]
        ring
      have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
        rw [Nat.add_sub_cancel]
        conv_rhs => rw [hm0]
        ring
      rw [e1, e2] at h
      obtain ⟨w, hw⟩ := h
      have hwq := congrArg (Int.cast : ℤ → ℚ) hw
      push_cast at hwq
      have heq : ((2 * OMA.S_oeis_a362729.c (p * m - 1) : ℕ) : ℚ) -
          ((2 * OMA.S_oeis_a362729.c (m - 1) : ℕ) : ℚ) =
          2 * ((p : ℚ) ^ (padicValNat p m + 1) * (w : ℚ)) := by
        push_cast
        linear_combination 2 * hwq
      rw [heq]
      have ht := valGE_mul (valGE_nat (p := p) 2)
        (valGE_mul (valGE_p_pow (p := p) (padicValNat p m + 1)) (valGE_int (p := p) w))
      exact valGE_mono (by omega) ht
    · rw [if_neg hodd, if_neg hodd]
      simp

-- Integrality of every power of the odd exponential

theorem integral
    (hG : ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (OMA.S_oeis_a362729.c (m * q ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * q ^ (s - 1) - 1) : ℤ))
    (n k : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) = (z : ℚ) := by
  have hL : PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) = PowerSeries.mk (fun i => ((if i % 2 = 1 then 2 * OMA.S_oeis_a362729.c (i - 1) else 0 : ℕ) : ℚ) / (i : ℚ)) := by
    ext i
    simp only [coeff_mk]
    split_ifs <;> push_cast <;> ring
  rw [hL]
  apply integral_of_valuations
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  simpa only [mul_zero] using coeff_pow_valGE (p := q) (n := k) (u := 0)
    (fun j _ => exp_integral_gen (p := q) (fun i => ((if i % 2 = 1 then 2 * OMA.S_oeis_a362729.c (i - 1) else 0 : ℕ) : ℚ))
      (fun j => valGE_nat _) (fun m hm => odd_input_gauss hG m hm) j) n

end A729A

/-!
Part B of the A362729 formalization: the quadratic-term congruence modulo p.
-/

namespace A729B

open Finset

/-! Shared helpers -/

theorem block_sum {M : Type*} [AddCommMonoid M] (p m : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (p * m), f k = ∑ q ∈ range m, ∑ r ∈ range p, f (p * q + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem divmod {p : ℕ} (hp : 0 < p) (x y : ℕ) (hy : y < p) :
    (p * x + y) % p = y ∧ (p * x + y) / p = x := by
  constructor
  · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hy
  · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hy, add_zero]

/-! B1: Lucas-type congruence for c -/

theorem lucas {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    (n.choose k : ZMod p) = ((n % p).choose (k % p) : ZMod p) * ((n / p).choose (k / p) : ZMod p) := by
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat

theorem lucas_split {p : ℕ} [Fact p.Prime] (x y q r : ℕ) (hy : y < p) (hr : r < p) :
    ((p * x + y).choose (p * q + r) : ZMod p) = (y.choose r : ZMod p) * (x.choose q : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [lucas, (divmod hp x y hy).1, (divmod hp x y hy).2, (divmod hp q r hr).1, (divmod hp q r hr).2]

theorem term_lucas {p : ℕ} [Fact p.Prime] (a s q r : ℕ) (hs : s + 2 ≤ p) (hr : r < p) :
    (((p*a+s).choose (p*q+r) * (p*a+s+1).choose (p*q+r) * (p*a+s+(p*q+r)+1).choose (p*q+r) : ℕ)
        : ZMod p)
      = ((a.choose q ^ 2 * (a+q).choose q : ℕ) : ZMod p) *
        ((s.choose r * (s+1).choose r * (s+r+1).choose r : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  push_cast
  have e1 : p*a+s+1 = p*a+(s+1) := by ring
  rw [e1, lucas_split a s q r (by omega) hr, lucas_split a (s+1) q r (by omega) hr]
  by_cases hrs : s < r
  · rw [Nat.choose_eq_zero_of_lt hrs]; ring
  rw [not_lt] at hrs
  by_cases hlt : s + r + 1 < p
  · have e2 : p*a+s+(p*q+r)+1 = p*(a+q) + (s+r+1) := by ring
    rw [e2, lucas_split (a+q) (s+r+1) q r hlt hr]; ring
  · rw [not_lt] at hlt
    have e2 : p*a+s+(p*q+r)+1 = p*(a+q+1) + (s+r+1-p) := by
      have : p*(a+q+1) = p*a+p*q+p := by ring
      omega
    rw [e2, lucas_split (a+q+1) (s+r+1-p) q r (by omega) hr,
      Nat.choose_eq_zero_of_lt (by omega : s+r+1-p < r)]
    have h3 : ((s+r+1).choose r : ZMod p) = 0 := by
      rw [lucas (s+r+1) r, Nat.mod_eq_sub_mod hlt, Nat.mod_eq_of_lt (by omega : s+r+1-p < p),
        Nat.mod_eq_of_lt hr, Nat.choose_eq_zero_of_lt (by omega : s+r+1-p < r)]
      simp
    rw [h3]; simp

theorem lucas_c {p : ℕ} [Fact p.Prime] (a s : ℕ) (hs : s + 2 ≤ p) :
    ((OMA.S_oeis_a362729.c (p*a+s) : ℕ) : ZMod p) =
      ((∑ q ∈ range (a+1), a.choose q ^ 2 * (a+q).choose q : ℕ) : ZMod p) *
        ((OMA.S_oeis_a362729.c s : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp only [OMA.S_oeis_a362729.c]
  have ext1 : ∑ k ∈ range (p*a+s+1), (p*a+s).choose k * (p*a+s+1).choose k * (p*a+s+k+1).choose k
      = ∑ k ∈ range (p*(a+1)), (p*a+s).choose k * (p*a+s+1).choose k * (p*a+s+k+1).choose k := by
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      have : p*(a+1) = p*a+p := by ring
      omega
    · intro k _ hk'
      simp only [mem_range] at hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have ext2 : ∑ r ∈ range (s+1), s.choose r * (s+1).choose r * (s+r+1).choose r
      = ∑ r ∈ range p, s.choose r * (s+1).choose r * (s+r+1).choose r := by
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      omega
    · intro k _ hk'
      simp only [mem_range] at hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [ext1, ext2, block_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  exact term_lucas a s q r hs (mem_range.1 hr)

/-! B3: transfer from rationals to ZMod p -/

theorem den_of_dvd {p : ℕ} [Fact p.Prime] {a b c : ℕ} (h : a ∣ b * c) (hb : (b : ZMod p) ≠ 0)
    (hc : (c : ZMod p) ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro ha
  rw [ZMod.natCast_eq_zero_iff] at ha
  rcases ((Fact.out : p.Prime).dvd_mul).1 (dvd_trans ha h) with h1 | h1
  · exact hb ((ZMod.natCast_eq_zero_iff _ _).2 h1)
  · exact hc ((ZMod.natCast_eq_zero_iff _ _).2 h1)

theorem cast_sum {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ((f i).den : ZMod p) ≠ 0) :
    ((∑ i ∈ s, f i).den : ZMod p) ≠ 0 ∧
      ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, ((f i : ℚ) : ZMod p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨den_of_dvd (Rat.add_den_dvd _ _) h1 h2, by rw [Rat.cast_add_of_ne_zero h1 h2, h3]⟩

theorem div_term {p : ℕ} [Fact p.Prime] (m n : ℕ) (hn : (n : ZMod p) ≠ 0) :
    (((m : ℚ) / (n : ℚ)).den : ZMod p) ≠ 0 ∧
      (((m : ℚ) / (n : ℚ) : ℚ) : ZMod p) = (m : ZMod p) / (n : ZMod p) := by
  constructor
  · have hd : (((m:ℚ)/(n:ℚ)).den : ℤ) ∣ (n : ℤ) := by
      have := Rat.den_dvd (m : ℤ) (n : ℤ)
      rwa [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at this
    have hd' : ((m:ℚ)/(n:ℚ)).den ∣ n := Int.natCast_dvd_natCast.1 hd
    intro h0
    apply hn
    rw [ZMod.natCast_eq_zero_iff] at h0 ⊢
    exact dvd_trans h0 hd'
  · rw [Rat.cast_div_of_ne_zero, Rat.cast_natCast, Rat.cast_natCast]
    · simp
    · simpa using hn

theorem of_cast_zero {p : ℕ} [Fact p.Prime] (x : ℚ) (hd : (x.den : ZMod p) ≠ 0)
    (h0 : (x : ZMod p) = 0) : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) * u / v := by
  rw [Rat.cast_def] at h0
  have hn : (x.num : ZMod p) = 0 := (div_eq_zero_iff.mp h0).resolve_right hd
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn
  refine ⟨u, x.den, ?_, ?_⟩
  · intro hdv
    apply hd
    rw [ZMod.natCast_eq_zero_iff]
    exact_mod_cast hdv
  · conv_lhs => rw [← Rat.num_div_den x]
    rw [hu]
    push_cast
    ring

theorem term_form (P Q : Prop) [Decidable P] [Decidable Q] (C1 C2 i j : ℕ) :
    (if P then 2 * (C1 : ℚ) / (i : ℚ) else 0) * (if Q then 2 * (C2 : ℚ) / (j : ℚ) else 0)
      = (((if P then 2 * C1 else 0) * (if Q then 2 * C2 else 0) : ℕ) : ℚ) / ((i * j : ℕ) : ℚ) := by
  split_ifs <;> push_cast <;> ring

/-! B2: the sum in ZMod p vanishes -/

theorem two_ne {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem p_odd {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) : p % 2 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
  · omega
  · exact h

theorem par {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hS : (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ)
        : ZMod p) / ((s : ZMod p) ^ 2)) = 0)
    (e : ℕ) (he : e < 2) :
    (∑ s ∈ Finset.Ico 1 p, if s % 2 = e then ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) / ((s : ZMod p) ^ 2) else 0) = 0 := by
  have hodd := p_odd hp7
  have hrefl : (∑ s ∈ Finset.Ico 1 p, if s % 2 = 0 then ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) / ((s : ZMod p) ^ 2) else 0) =
      (∑ s ∈ Finset.Ico 1 p, if s % 2 = 1 then ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) / ((s : ZMod p) ^ 2) else 0) := by
    apply Finset.sum_nbij' (fun s => p - s) (fun s => p - s)
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs
      have hc : s % 2 = 0 ↔ (p - s) % 2 = 1 := by omega
      rw [if_congr hc rfl rfl]
      congr 1
      rw [Nat.sub_sub_self hs.2.le, Nat.cast_sub hs.2.le, ZMod.natCast_self, zero_sub, neg_sq,
        Nat.mul_comm]
  have hsum : (∑ s ∈ Finset.Ico 1 p, if s % 2 = 0 then ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) / ((s : ZMod p) ^ 2) else 0) +
      (∑ s ∈ Finset.Ico 1 p, if s % 2 = 1 then ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) / ((s : ZMod p) ^ 2) else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans hS
    intro s _
    by_cases h0 : s % 2 = 0
    · have h1 : ¬ s % 2 = 1 := by omega
      rw [if_pos h0, if_neg h1, add_zero]
    · have h1 : s % 2 = 1 := by omega
      rw [if_neg h0, if_pos h1, zero_add]
  rw [hrefl, ← two_mul] at hsum
  have h1 := (mul_eq_zero.1 hsum).resolve_left (two_ne hp7)
  interval_cases e
  · rw [hrefl]; exact h1
  · exact h1

theorem G_eq {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (F : ℕ → ZMod p)
    (hF : ∀ a s, s + 2 ≤ p → ((OMA.S_oeis_a362729.c (p*a+s) : ℕ) : ZMod p) =
      F a * ((OMA.S_oeis_a362729.c s : ℕ) : ZMod p))
    (h a s : ℕ) (ha : a < h) (hs1 : 1 ≤ s) (hs : s < p) :
    ((((if (p*a+s) % 2 = 1 then 2 * OMA.S_oeis_a362729.c (p*a+s-1) else 0) *
        (if (p*h-(p*a+s)) % 2 = 1 then 2 * OMA.S_oeis_a362729.c (p*h-(p*a+s)-1) else 0) : ℕ)
        : ZMod p) / (((p*a+s) * (p*h-(p*a+s)) : ℕ) : ZMod p))
      = if (a + s) % 2 = 1 then
          (if h % 2 = 0 then -4 * F a * F (h-1-a) else 0) *
            (((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) /
              ((s : ZMod p) ^ 2))
        else 0 := by
  have hodd := p_odd hp7
  obtain ⟨b, rfl⟩ : ∃ b, h = a + 1 + b := ⟨h - a - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
  have hpa : p * a = 2 * (t * a) + a := by rw [ht]; ring
  have hpb : p * b = 2 * (t * b) + b := by rw [ht]; ring
  have e1 : p*a+s-1 = p*a+(s-1) := by omega
  have e2 : p*(a+1+b) - (p*a+s) = p*b + (p-s) := by
    have : p*(a+1+b) = p*a+p+p*b := by ring
    omega
  have e3 : p*b+(p-s)-1 = p*b+(p-s-1) := by omega
  have e4 : a+1+b-1-a = b := by omega
  rw [e2, e3, e1, e4]
  have hsz : (s : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s p).1 h0)
    omega
  by_cases hA : (a + s) % 2 = 1
  · have h1 : (p*a+s) % 2 = 1 := by omega
    rw [if_pos h1, if_pos hA]
    by_cases hB : (a+1+b) % 2 = 0
    · have h2 : (p*b+(p-s)) % 2 = 1 := by omega
      rw [if_pos h2, if_pos hB]
      push_cast [Nat.cast_sub hs.le]
      rw [hF a (s-1) (by omega), hF b (p-s-1) (by omega)]
      simp only [ZMod.natCast_self, zero_mul, zero_add, zero_sub]
      field_simp
      ring
    · have h2 : ¬ (p*b+(p-s)) % 2 = 1 := by omega
      rw [if_neg h2, if_neg hB]
      simp
  · have h1 : ¬ (p*a+s) % 2 = 1 := by omega
    rw [if_neg h1, if_neg hA]
    simp

theorem regroup {R : Type*} [CommRing R] (p a : ℕ) (K : R) (g : ℕ → R) :
    (∑ s ∈ Finset.Ico 1 p, if (a + s) % 2 = 1 then K * g s else 0) =
      K * ∑ s ∈ Finset.Ico 1 p, if s % 2 = (a + 1) % 2 then g s else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hA : (a + s) % 2 = 1
  · rw [if_pos hA, if_pos (by omega)]
  · rw [if_neg hA, if_neg (by omega), mul_zero]

theorem inner_zero {R : Type*} [CommRing R] (p a : ℕ) (K : R) (g G : ℕ → R)
    (hG : ∀ s ∈ Finset.Ico 1 p, G s = if (a + s) % 2 = 1 then K * g s else 0)
    (hpar : (∑ s ∈ Finset.Ico 1 p, if s % 2 = (a + 1) % 2 then g s else 0) = 0) :
    ∑ s ∈ Finset.Ico 1 p, G s = 0 := by
  rw [Finset.sum_congr rfl hG, regroup, hpar, mul_zero]

theorem zsum {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hS : (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ)
        : ZMod p) / ((s : ZMod p) ^ 2)) = 0)
    (h : ℕ) :
    (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
      ((((if i % 2 = 1 then 2 * OMA.S_oeis_a362729.c (i - 1) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * OMA.S_oeis_a362729.c (p * h - i - 1) else 0) : ℕ) : ZMod p) /
        ((i * (p * h - i) : ℕ) : ZMod p))) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ZMod p, ∀ a s, s + 2 ≤ p →
      ((OMA.S_oeis_a362729.c (p*a+s) : ℕ) : ZMod p) = F a * ((OMA.S_oeis_a362729.c s : ℕ) : ZMod p) :=
    ⟨_, fun a s hs => lucas_c a s hs⟩
  rw [Finset.sum_filter, Finset.sum_range_succ, if_neg (not_not.2 (dvd_mul_right p h)), add_zero,
    block_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp,
    if_neg (not_not.2 (by simp : p ∣ p * a + 0)), zero_add, zero_add]
  refine inner_zero p a (if h % 2 = 0 then -4 * F a * F (h - 1 - a) else 0) _ _ (fun s hs => ?_) (par hp7 hS ((a + 1) % 2) (Nat.mod_lt _ (by norm_num)))
  rw [mem_Ico] at hs
  have hnd : ¬ p ∣ p * a + s := by
    intro hd
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p a)).1 hd)
    omega
  rw [if_pos hnd]
  exact G_eq hp7 F hF h a s ha hs.1 hs.2

/-! The deliverable -/

theorem quad (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hS : haveI : Fact p.Prime := ⟨hp⟩; (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) /
      ((s : ZMod p) ^ 2)) = 0)
    (h : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (p * h - i - 1) : ℚ) / ((p * h - i : ℕ) : ℚ) else 0))
      = (p : ℚ) * u / v := by
  have : Fact p.Prime := ⟨hp⟩
  have hden : ∀ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
      ((i * (p * h - i) : ℕ) : ZMod p) ≠ 0 := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    have h1 : (i : ZMod p) ≠ 0 := fun h0 => hi.2 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    have h2 : ((p * h - i : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      apply hi.2
      have hd := (ZMod.natCast_eq_zero_iff _ _).1 h0
      have e : i = p * h - (p * h - i) := by omega
      rw [e]
      exact Nat.dvd_sub (dvd_mul_right p h) hd
    rw [Nat.cast_mul]
    exact mul_ne_zero h1 h2
  rw [Finset.sum_congr rfl (fun i _ => term_form (i % 2 = 1) ((p * h - i) % 2 = 1)
    (OMA.S_oeis_a362729.c (i - 1)) (OMA.S_oeis_a362729.c (p * h - i - 1)) i (p * h - i))]
  obtain ⟨hd, hc⟩ := cast_sum (p := p) _ _ (fun i hi => (div_term _ _ (hden i hi)).1)
  apply of_cast_zero _ hd
  rw [hc, Finset.sum_congr rfl (fun i hi => (div_term _ _ (hden i hi)).2)]
  exact zsum hp7 hS h

/-- Variant of quad taking the primality of p as an instance argument, so the hypothesis on the
sum is read in the ambient field ZMod p. -/
theorem quad_fact (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (hS : (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) /
      ((s : ZMod p) ^ 2)) = 0)
    (h : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (p * h - i - 1) : ℚ) / ((p * h - i : ℕ) : ℚ) else 0))
      = (p : ℚ) * u / v :=
  quad p Fact.out hp7 hS h

end A729B

namespace A729C1
open PowerSeries Finset
open scoped PowerSeries

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    ((exp ℚ).subst f).expand q hq = (exp ℚ).subst (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c : ℚ) * f) = ((exp ℚ).subst f) ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

theorem multiples_sum (f : ℕ → ℚ) {p n : ℕ} (hp : 0 < p) :
    (∑ k ∈ range (p*n+1), if p ∣ k then f (k/p) else 0) = ∑ k ∈ range (n+1), f k := by
  rw [← sum_filter]
  apply sum_nbij (· / p)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    have hmul := Nat.mul_div_cancel' h₂
    have hle : k ≤ p*n := by simpa [Nat.lt_succ_iff] using mem_range.mp h₁
    apply mem_range.mpr
    rw [Nat.lt_succ_iff]
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) hp
  · intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a/p = b/p at he
    rw [← ha', ← hb', he]
  · intro k hk
    have hk' := mem_range.mp (Finset.mem_coe.mp hk)
    refine ⟨p*k, ?_, Nat.mul_div_cancel_left k hp⟩
    apply Finset.mem_coe.mpr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ hk'))), dvd_mul_right p k⟩
  · intro k _
    rfl

theorem coeff_expand_mul_conv (A G : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    coeff (p * M) (A.expand p hp.ne' * G) =
      ∑ j ∈ range (M+1), coeff (M - j) A * coeff (p * j) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ k ∈ range (p * M + 1),
      coeff k (A.expand p hp.ne') * coeff (p * M - k) G =
        if p ∣ k then (fun t => coeff t A * coeff (p * (M - t)) G) (k / p) else 0 := by
    intro k _
    rw [coeff_expand]
    split_ifs with hk
    · obtain ⟨t, rfl⟩ := hk
      simp only [Nat.mul_div_cancel_left t hp, Nat.mul_sub]
    · simp
  rw [sum_congr rfl h1]
  refine (multiples_sum (fun t => coeff t A * coeff (p * (M - t)) G) hp).trans ?_
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self (by omega : j ≤ M)]

theorem log_split (L : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    C ((p * M : ℕ) : ℚ) * L =
      C (M : ℚ) * L.expand p hp.ne' +
        C ((p * M : ℕ) : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
          PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  ext i
  simp only [map_add, coeff_C_mul, coeff_expand, coeff_mk]
  by_cases h : p ∣ i
  · simp only [if_pos h]
    push_cast
    field_simp
    ring
  · simp only [if_neg h]
    ring

theorem split (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) (p M : ℕ) (hp : 0 < p) :
    PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L) ^ (p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L) ^ M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L)) - 1) := by
  set D : ℚ⟦X⟧ := PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L -
    PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) with hDdef
  have hD : constantCoeff D = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hDdef, coeff_mk, if_pos (dvd_zero p), Nat.zero_div,
      coeff_zero_eq_constantCoeff, hL]
    simp
  have hCD : constantCoeff (C ((p * M : ℕ) : ℚ) * D) = 0 := by simp [hD]
  have hLe : constantCoeff (L.expand p hp.ne') = 0 := by simp [hL]
  have hCL : constantCoeff (C (M : ℚ) * L.expand p hp.ne') = 0 := by simp [hLe]
  set G : ℚ⟦X⟧ := (exp ℚ).subst (C ((p * M : ℕ) : ℚ) * D) with hG
  have hser : ((exp ℚ).subst L) ^ (p * M) = PowerSeries.expand p hp.ne' (((exp ℚ).subst L) ^ M) * G := by
    rw [← formalExp_C_nat_mul hL (p * M), log_split L hp M, ← hDdef,
      formalExp_add hCL hCD, formalExp_C_nat_mul hLe, ← formalExp_expand hL, map_pow]
    rfl
  rw [hser, coeff_expand_mul_conv _ _ hp M]
  have hG0 : coeff 0 (G - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff, hG, formalExp_constant hCD]
    simp
  have hsub : ∑ j ∈ Finset.Icc 1 M, coeff (M - j) (((exp ℚ).subst L) ^ M) * coeff (p * j) (G - 1) =
      ∑ j ∈ range (M+1), coeff (M - j) (((exp ℚ).subst L) ^ M) * coeff (p * j) (G - 1) := by
    apply sum_subset
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro j hj hn
      have h0 : j = 0 := by
        by_contra hne
        exact hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by have := mem_range.mp hj; omega⟩)
      subst h0
      simp [hG0]
  rw [hsub]
  simp only [map_sub, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    have : p * j ≠ 0 := Nat.mul_ne_zero hp.ne' hj
    simp [coeff_one, this]
  · intro h
    exact absurd (mem_range.mpr (Nat.succ_pos M)) h

end A729C1

namespace A729C2

open PowerSeries Finset

private lemma v_ne {p : ℕ} {v : ℤ} (h : ¬ (p : ℤ) ∣ v) : (v : ℚ) ≠ 0 := by
  intro h0
  have : v = 0 := by exact_mod_cast h0
  exact h (this ▸ dvd_zero _)

private lemma ndvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := by
  intro h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h1
  · exact ha h1
  · exact hb h1

private lemma ndvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  (Nat.prime_iff_prime_int.mp hp).not_dvd_one

private lemma P_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (0 : ℚ) = (p : ℚ) ^ k * u / v :=
  ⟨0, 1, ndvd_one hp, by simp⟩

private lemma P_int {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (a : ℚ) = (p : ℚ) ^ 0 * u / v :=
  ⟨a, 1, ndvd_one hp, by simp⟩

private lemma P_mono {p k₁ k₂ : ℕ} {x : ℚ}
    (h : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k₂ * u / v) (hle : k₁ ≤ k₂) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k₁ * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := h
  refine ⟨u * (p : ℤ) ^ (k₂ - k₁), v, hv, ?_⟩
  push_cast
  rw [show (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) by
    rw [← pow_add, Nat.add_sub_cancel' hle]]
  ring

private lemma P_add {p k : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x + y = (p : ℚ) ^ k * u / v := by
  obtain ⟨u₁, v₁, hv₁, rfl⟩ := hx
  obtain ⟨u₂, v₂, hv₂, rfl⟩ := hy
  refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, ndvd_mul hp hv₁ hv₂, ?_⟩
  have h1 := v_ne hv₁
  have h2 := v_ne hv₂
  push_cast
  field_simp

private lemma P_mul {p k₁ k₂ : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k₁ * u / v)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ k₂ * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x * y = (p : ℚ) ^ (k₁ + k₂) * u / v := by
  obtain ⟨u₁, v₁, hv₁, rfl⟩ := hx
  obtain ⟨u₂, v₂, hv₂, rfl⟩ := hy
  refine ⟨u₁ * u₂, v₁ * v₂, ndvd_mul hp hv₁ hv₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma P_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ f i = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ ∑ i ∈ s, f i = (p : ℚ) ^ k * u / v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P_zero hp k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact P_add hp (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma P_div_nat {p k n : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) (hn : ¬ p ∣ n) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x / (n : ℚ) = (p : ℚ) ^ k * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  have hn' : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  refine ⟨u, v * n, ndvd_mul hp hv hn', ?_⟩
  push_cast
  ring

private lemma P_pow_dvd {p k n : ℕ} (hp : p.Prime) (hd : p ^ k ∣ n) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (n : ℚ) = (p : ℚ) ^ k * u / v := by
  obtain ⟨m, rfl⟩ := hd
  exact ⟨m, 1, ndvd_one hp, by push_cast; ring⟩

private lemma P_pow {p k : ℕ} (hp : p.Prime) {x : ℚ}
    (h : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∀ n : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x ^ n = (p : ℚ) ^ (n * k) * u / v
  | 0 => by simpa using P_int hp 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact P_mul hp (P_pow hp h n) h

private lemma P_div_val {p a n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : ℚ}
    (hva : padicValNat p n ≤ a)
    (h : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ a * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x / (n : ℚ) = (p : ℚ) ^ (a - padicValNat p n) * u / v := by
  have : Fact p.Prime := ⟨hp⟩
  set w := padicValNat p n
  set n' := n / p ^ w
  have hn_eq : n = p ^ w * n' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hn'_nd : ¬ p ∣ n' := by
    intro hd
    have hd1 : p ^ (w + 1) ∣ n := by rw [pow_succ, hn_eq]; exact Nat.mul_dvd_mul_left (p ^ w) hd
    have := (padicValNat_dvd_iff_le hn).mp hd1
    omega
  obtain ⟨u, v, hv, rfl⟩ := h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn'z : ¬ (p : ℤ) ∣ (n' : ℤ) := by exact_mod_cast hn'_nd
  refine ⟨u, v * n', ndvd_mul hp hv hn'z, ?_⟩
  rw [hn_eq, Nat.cast_mul, Nat.cast_pow]
  have hpow : (p : ℚ) ^ a = (p : ℚ) ^ w * (p : ℚ) ^ (a - w) := by
    rw [← pow_add, Nat.add_sub_of_le hva]
  rw [hpow]
  have hpv0 : (p : ℚ) ^ w ≠ 0 := pow_ne_zero w hp0
  have hn'0 : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.mul_zero] at hn_eq; exact hn hn_eq)
  have hv0 := v_ne hv
  push_cast
  field_simp

private lemma exp_coeff_sum {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

private lemma pow_coeff_int {p : ℕ} (hp : p.Prime) (d : ℕ → ℚ)
    (hint : ∀ i, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ d i = (p : ℚ) ^ 0 * u / v) :
    ∀ h n : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff n (PowerSeries.mk d ^ h) = (p : ℚ) ^ 0 * u / v := by
  intro h
  induction h with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using P_int hp 1
    · exact P_zero hp 0
  | succ h ih =>
    intro n
    rw [pow_succ, coeff_mul]
    apply P_sum hp
    intro x _
    rw [coeff_mk]
    exact P_mono (P_mul hp (ih x.1) (hint x.2)) (by norm_num)

private lemma core {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (d : ℕ → ℚ) (hd0 : d 0 = 0)
    (hint : ∀ i, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ d i = (p : ℚ) ^ 0 * u / v)
    (hdiv : ∀ E t, p ^ E ∣ t → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ d (p * t) = (p : ℚ) ^ (2 * (E + 1)) * u / v)
    (hquad : ∀ j, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      ∑ i ∈ (range (p * j + 1)).filter (fun i => ¬ p ∣ i), d i * d (p * j - i)
        = (p : ℚ) ^ 1 * u / v)
    (N t e : ℕ) (ht : 1 ≤ t) (hN : p ^ t ∣ N) (j : ℕ) (hj : p ^ e ∣ j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p * j) ((exp ℚ).subst (C (N : ℚ) * PowerSeries.mk d) - 1) =
        (p : ℚ) ^ (min (t + 2 + 2 * e) (2 * t + 1)) * u / v := by
  have : Fact p.Prime := ⟨hp⟩
  have hd2 : ∀ i, p ∣ i → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ d i = (p : ℚ) ^ 2 * u / v := by
    rintro i ⟨s, rfl⟩
    exact P_mono (hdiv 0 s (by simp)) (by norm_num)
  have hc : constantCoeff (C (N : ℚ) * PowerSeries.mk d) = 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (PowerSeries.mk d), coeff_mk, hd0, mul_zero]
  rw [map_sub, exp_coeff_sum hc, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_sub_cancel_right]
  apply P_sum hp
  intro h _
  rw [mul_pow, ← map_pow, coeff_C_mul]
  have hN1 : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (N : ℚ) = (p : ℚ) ^ t * u / v :=
    P_pow_dvd hp hN
  rcases h with _ | _ | h
  · have e1 : 1 / (((0 + 1).factorial : ℕ) : ℚ) *
        ((N : ℚ) ^ (0 + 1) * coeff (p * j) (PowerSeries.mk d ^ (0 + 1))) = (N : ℚ) * d (p * j) := by
      simp
    rw [e1]
    exact P_mono (P_mul hp hN1 (hdiv e j hj)) (by omega)
  · have hS : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
        coeff (p * j) (PowerSeries.mk d ^ 2) = (p : ℚ) ^ 1 * u / v := by
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_mk]
      rw [← Finset.sum_filter_add_sum_filter_not (range (p * j + 1)) (fun i => p ∣ i)]
      refine P_add hp ?_ (hquad j)
      apply P_sum hp
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have h2 : p ∣ p * j - i := Nat.dvd_sub (dvd_mul_right p j) hi.2
      exact P_mono (P_mul hp (hd2 i hi.2) (hd2 _ h2)) (by norm_num)
    have e2 : 1 / (((1 + 1).factorial : ℕ) : ℚ) *
        ((N : ℚ) ^ (1 + 1) * coeff (p * j) (PowerSeries.mk d ^ (1 + 1))) =
        ((N : ℚ) ^ 2 * coeff (p * j) (PowerSeries.mk d ^ 2)) / ((2 : ℕ) : ℚ) := by
      norm_num [Nat.factorial]
      ring
    rw [e2]
    have h2p : ¬ p ∣ 2 := by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact P_mono (P_div_nat hp (P_mul hp (P_pow hp hN1 2) hS) h2p) (by omega)
  · have e3 : 1 / (((h + 1 + 1 + 1).factorial : ℕ) : ℚ) *
        ((N : ℚ) ^ (h + 1 + 1 + 1) * coeff (p * j) (PowerSeries.mk d ^ (h + 1 + 1 + 1))) =
        ((N : ℚ) ^ (h + 3) / (((h + 3).factorial : ℕ) : ℚ)) *
          coeff (p * j) (PowerSeries.mk d ^ (h + 3)) := by
      ring
    rw [e3]
    have hleg := sub_one_mul_padicValNat_factorial (p := p) (h + 3)
    have hv : (p - 1) * padicValNat p (h + 3).factorial ≤ h + 3 := by omega
    have h6 : 6 * padicValNat p (h + 3).factorial ≤ h + 3 :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hv
    have hNp := P_pow hp hN1 (h + 3)
    have hsplit : (h + 3) * t = (h + 1) * t + 2 * t := by ring
    have hH1 : h + 1 ≤ (h + 1) * t := Nat.le_mul_of_pos_right _ ht
    have hq := P_div_val hp (Nat.factorial_ne_zero (h + 3)) (by omega) hNp
    exact P_mono (P_mul hp hq (pow_coeff_int hp d hint (h + 3) (p * j))) (by omega)

private lemma d_div (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hSeed : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) -
        (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ))
    (E t : ℕ) (hE : p ^ E ∣ t) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (if (p * t) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (p * t - 1) : ℚ) / ((p * t : ℕ) : ℚ) else 0) -
        (if ((p * t) / p) % 2 = 1 then
          2 * (OMA.S_oeis_a362729.c ((p * t) / p - 1) : ℚ) / (((p * t) / p : ℕ) : ℚ) else 0) / (p : ℚ)
      = (p : ℚ) ^ (2 * (E + 1)) * u / v := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [Nat.mul_div_cancel_left t hp.pos]
  have hpt : (p * t) % 2 = t % 2 := by rw [Nat.mul_mod, hp2, one_mul, Nat.mod_mod]
  rw [hpt]
  by_cases hodd : t % 2 = 1
  swap
  · rw [if_neg hodd, if_neg hodd, zero_div, sub_zero]
    exact P_zero hp _
  rw [if_pos hodd, if_pos hodd]
  have ht0 : t ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨e, n, hn, hte⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 p hp.ne_one
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hte; exact ht0 hte)
  subst hte
  have hEe : E ≤ e := by
    have hcop : Nat.Coprime (p ^ E) n :=
      Nat.Coprime.pow_left E ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.dvd_of_dvd_mul_right hE)
  apply P_mono (k₂ := 2 * (e + 1)) _ (by omega)
  obtain ⟨z, hz⟩ := hSeed n (e + 1) hn0 (by omega)
  have i1 : n * p ^ (e + 1) = p * (p ^ e * n) := by ring
  have i2 : n * p ^ (e + 1 - 1) = p ^ e * n := by rw [Nat.add_sub_cancel, mul_comm]
  rw [i1, i2] at hz
  have hzq : (OMA.S_oeis_a362729.c (p * (p ^ e * n) - 1) : ℚ) =
      (OMA.S_oeis_a362729.c (p ^ e * n - 1) : ℚ) + (p : ℚ) ^ (3 * (e + 1)) * z := by
    have h := congrArg (fun x : ℤ => (x : ℚ)) hz
    push_cast at h
    linarith
  have hnz : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  refine ⟨2 * z, n, hnz, ?_⟩
  rw [hzq]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn0' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

theorem bound' (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hSeed : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ))
    (hQuad : ∀ h : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (p * h - i - 1) : ℚ) / ((p * h - i : ℕ) : ℚ) else 0))
      = (p : ℚ) * u / v)
    (N : ℕ) (t e : ℕ) (ht : 1 ≤ t) (hN : p ^ t ∣ N) (j : ℕ) (hj : p ^ e ∣ j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C (N : ℚ) *
        PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p - 1) : ℚ) / ((i / p : ℕ) : ℚ) else 0) / (p : ℚ)
          else (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) - 1)
      = (p : ℚ) ^ (min (t + 2 + 2 * e) (2 * t + 1)) * u / v := by
  refine core hp hp7 _ ?_ ?_ ?_ ?_ N t e ht hN j hj
  · simp
  · intro i
    by_cases hi : p ∣ i
    · obtain ⟨t, rfl⟩ := hi
      rw [if_pos (dvd_mul_right p t)]
      exact P_mono (d_div p hp hp7 hSeed 0 t (by simp)) (by norm_num)
    · rw [if_neg hi]
      split_ifs
      · have h1 : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
            2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) = (p : ℚ) ^ 0 * u / v :=
          ⟨2 * OMA.S_oeis_a362729.c (i - 1), 1, ndvd_one hp, by push_cast; ring⟩
        exact P_div_nat hp h1 hi
      · exact P_zero hp 0
  · intro E s hE
    rw [if_pos (dvd_mul_right p s)]
    exact d_div p hp hp7 hSeed E s hE
  · intro j'
    obtain ⟨u, v, hv, h⟩ := hQuad j'
    refine ⟨u, v, hv, ?_⟩
    rw [pow_one, ← h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have h2 : ¬ p ∣ p * j' - i := by
      intro hd
      have h3 := Nat.dvd_sub (dvd_mul_right p j') hd
      rw [Nat.sub_sub_self (by omega)] at h3
      exact hi.2 h3
    rw [if_neg hi.2, if_neg h2]

theorem bound (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hSeed : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ))
    (hQuad : ∀ h : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (p * h - i - 1) : ℚ) / ((p * h - i : ℕ) : ℚ) else 0))
      = (p : ℚ) * u / v)
    (N : ℕ) (hN : p ∣ N) (j : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C (N : ℚ) *
        PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p - 1) : ℚ) / ((i / p : ℕ) : ℚ) else 0) / (p : ℚ)
          else (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) - 1)
      = (p : ℚ) ^ 3 * u / v := by
  have h := bound' p hp hp7 hSeed hQuad N 1 0 le_rfl (by simpa using hN) j (by simp)
  rw [show min (1 + 2 + 2 * 0) (2 * 1 + 1) = 3 by norm_num] at h
  exact h

end A729C2

namespace A729C3

open PowerSeries

theorem pdiv_add {p : ℕ} (hp : p.Prime) {k : ℕ} {x y : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x + y = (p : ℚ) ^ k * u / v := by
  obtain ⟨u1, v1, h1, rfl⟩ := hx
  obtain ⟨u2, v2, h2, rfl⟩ := hy
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨u1 * v2 + u2 * v1, v1 * v2, ?_, ?_⟩
  · intro hd
    rcases hpz.dvd_or_dvd hd with h | h
    · exact h1 h
    · exact h2 h
  · have hv1 : (v1 : ℚ) ≠ 0 := by
      intro h0; apply h1; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
    have hv2 : (v2 : ℚ) ≠ 0 := by
      intro h0; apply h2; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
    push_cast
    field_simp

theorem pdiv_zero {p : ℕ} (hp : p.Prime) (k : ℕ) : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (0 : ℚ) = (p : ℚ) ^ k * u / v := by
  refine ⟨0, 1, ?_, by simp⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one

theorem int_of_pdiv {p : ℕ} (hp : p.Prime) {k : ℕ} {x : ℚ} (z : ℤ) (hz : x = z)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ w : ℤ, x = (p : ℚ) ^ k * w := by
  obtain ⟨u, v, hv, hx⟩ := hx
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have key : z * v = (p : ℤ) ^ k * u := by
    have : (z : ℚ) * v = (p : ℚ) ^ k * u := by
      rw [← hz, hx]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime ((p : ℤ) ^ k) v := by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hv
  have hd : (p : ℤ) ^ k ∣ z := by
    have : (p : ℤ) ^ k ∣ z * v := ⟨u, key⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [hz, hw]; push_cast; ring⟩

theorem pdiv_int_mul {p k : ℕ} {x : ℚ} (z : ℤ)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (z : ℚ) * x = (p : ℚ) ^ k * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  exact ⟨z * u, v, hv, by push_cast; ring⟩

theorem pdiv_sum {p : ℕ} (hp : p.Prime) {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ f i = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ ∑ i ∈ s, f i = (p : ℚ) ^ k * u / v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pdiv_zero hp k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pdiv_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem pdiv_lower {p a b : ℕ} {x : ℚ} (hab : b ≤ a)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ a * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ b * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  refine ⟨(p : ℤ) ^ (a - b) * u, v, hv, ?_⟩
  have h : (p : ℚ) ^ a = (p : ℚ) ^ b * (p : ℚ) ^ (a - b) := by
    rw [← pow_add]; congr 1; omega
  rw [h]; push_cast; ring

theorem pdiv_prod {p : ℕ} (hp : p.Prime) {e c m K : ℕ} {x y : ℚ} {w s : ℤ}
    (hw : ¬ (p : ℤ) ∣ w) (hx : ((p : ℚ) ^ e * w) * x = (p : ℚ) ^ (e + c) * s)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ m * u / v) (hK : K ≤ c + m) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x * y = (p : ℚ) ^ K * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := hy
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw0 : (w : ℚ) ≠ 0 := by
    intro h0; apply hw; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  rw [pow_add] at hx
  have h2 : (w : ℚ) * x = (p : ℚ) ^ c * s :=
    mul_left_cancel₀ (pow_ne_zero e hp0) (by linear_combination hx)
  have hx' : x = (p : ℚ) ^ c * s / w := by
    rw [eq_div_iff hw0]; linear_combination h2
  apply pdiv_lower hK
  refine ⟨s * u, w * v, ?_, ?_⟩
  · intro hd
    rcases hpz.dvd_or_dvd hd with h | h
    · exact hw h
    · exact hv h
  · rw [hx', pow_add]; push_cast; field_simp

theorem pow_logDeriv {F G : PowerSeries ℚ}
    (hD : PowerSeries.X * PowerSeries.derivative ℚ F = F * G) (n : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (F ^ n) = F ^ n * (PowerSeries.C (n : ℚ) * G) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [PowerSeries.derivative_pow]
    have hpow : F ^ (n - 1) * F = F ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc PowerSeries.X * ((n : PowerSeries ℚ) * F ^ (n - 1) * PowerSeries.derivative ℚ F)
        = PowerSeries.C (n : ℚ) * (F ^ (n - 1) * (PowerSeries.X * PowerSeries.derivative ℚ F)) := by
          rw [← map_natCast PowerSeries.C n]; ring
      _ = PowerSeries.C (n : ℚ) * (F ^ (n - 1) * (F * G)) := by rw [hD]
      _ = (F ^ (n - 1) * F) * (PowerSeries.C (n : ℚ) * G) := by ring
      _ = F ^ n * (PowerSeries.C (n : ℚ) * G) := by rw [hpow]

theorem coeff_X_deriv (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ f) = (k : ℚ) * PowerSeries.coeff k f := by
  rcases k with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

theorem formalExp_derivative {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem k_coeff (hint : ∀ n k : ℕ, ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) = (z : ℚ))
    (M k : ℕ) : ∃ z : ℤ, (k : ℚ) * PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ M) = (M : ℚ) * z := by
  set L := PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) with hLdef
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [hLdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hD : PowerSeries.X * PowerSeries.derivative ℚ ((PowerSeries.exp ℚ).subst L) =
      (PowerSeries.exp ℚ).subst L * (PowerSeries.X * PowerSeries.derivative ℚ L) := by
    rw [formalExp_derivative hL0]; ring
  have hP := pow_logDeriv hD M
  have hG : ∀ i, ∃ g : ℤ, PowerSeries.coeff i (PowerSeries.X * PowerSeries.derivative ℚ L) = (g : ℚ) := by
    intro i
    rw [coeff_X_deriv, hLdef, PowerSeries.coeff_mk]
    split_ifs with h
    · refine ⟨2 * (OMA.S_oeis_a362729.c (i - 1) : ℤ), ?_⟩
      have hi : (i : ℚ) ≠ 0 := by
        have : i ≠ 0 := by omega
        exact_mod_cast this
      push_cast; field_simp
    · exact ⟨0, by simp⟩
  choose gf hgf using hG
  choose zf hzf using hint M
  refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, zf x.1 * gf x.2, ?_⟩
  rw [← coeff_X_deriv, hP, mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [hzf, hgf]

theorem level (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hbridge : OMA.S_oeis_a362729.E * (PowerSeries.evalNegHom OMA.S_oeis_a362729.E)⁻¹ = ((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))))
    (hint : ∀ n k : ℕ, ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) = (z : ℚ))
    (hsplit : ∀ (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) (p M : ℕ) (hp : 0 < p),
      PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L) ^ (p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L) ^ M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L)) - 1))
    (hbound' : ∀ N : ℕ, ∀ t e : ℕ, 1 ≤ t → p ^ t ∣ N → ∀ j : ℕ, p ^ e ∣ j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C (N : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p - 1) : ℚ) / ((i / p : ℕ) : ℚ) else 0) / (p : ℚ)
          else (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) - 1)
      = (p : ℚ) ^ (min (t + 2 + 2 * e) (2 * t + 1)) * u / v)
    (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (hrv : r ≤ 2 * padicValNat p n + 1) :
    ∃ z : ℤ, OMA.S_oeis_a362729.a (n * p ^ r) - OMA.S_oeis_a362729.a (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z := by
  have ha : ∀ m, OMA.S_oeis_a362729.a m = PowerSeries.coeff m (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ m) := by
    intro m; unfold OMA.S_oeis_a362729.a; rw [hbridge]
  have hL0 : PowerSeries.constantCoeff (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  obtain ⟨z0, hz0⟩ : ∃ z : ℤ, OMA.S_oeis_a362729.a (n * p ^ (r' + 1)) - OMA.S_oeis_a362729.a (n * p ^ r') = (z : ℚ) := by
    obtain ⟨z1, h1⟩ := hint (n * p ^ (r' + 1)) (n * p ^ (r' + 1))
    obtain ⟨z2, h2⟩ := hint (n * p ^ r') (n * p ^ r')
    exact ⟨z1 - z2, by rw [ha, ha, h1, h2]; push_cast; ring⟩
  obtain ⟨n', hn'⟩ : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  set v := padicValNat p n with hvdef
  set M := n * p ^ r' with hMdef
  have hNM : n * p ^ (r' + 1) = p * M := by rw [hMdef, pow_succ]; ring
  have hMt : M = p ^ (v + r') * n' := by rw [hMdef, hn', pow_add]; ring
  have hpN : p ^ (v + r' + 1) ∣ p * M := ⟨n', by rw [hMt, pow_succ]; ring⟩
  have hs := hsplit _ hL0 p M hp.pos
  simp only [PowerSeries.coeff_mk] at hs
  have hp3 : ∃ u w : ℤ, ¬ (p : ℤ) ∣ w ∧ OMA.S_oeis_a362729.a (n * p ^ (r' + 1)) - OMA.S_oeis_a362729.a M =
      (p : ℚ) ^ (3 * (r' + 1)) * u / w := by
    rw [ha, ha, hNM, hs]
    apply pdiv_sum hp
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨e, j', hj', hjeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : j ≠ 0) p hp.one_lt.ne'
    have hg := hbound' (p * M) (v + r' + 1) e (by omega) hpN j ⟨j', hjeq⟩
    by_cases he : v + r' ≤ e
    · obtain ⟨w, hw⟩ := hint M (M - j)
      rw [hw]
      apply pdiv_int_mul
      exact pdiv_lower (by omega) hg
    · obtain ⟨z, hz⟩ := k_coeff hint M (M - j)
      have hpow : (p : ℚ) ^ (v + r') = (p : ℚ) ^ e * (p : ℚ) ^ (v + r' - e) := by
        rw [← pow_add]; congr 1; omega
      have hwnd : ¬ (p : ℤ) ∣ (p : ℤ) ^ (v + r' - e) * (n' : ℤ) - (j' : ℤ) := by
        intro hd
        have h1 : (p : ℤ) ∣ (p : ℤ) ^ (v + r' - e) * (n' : ℤ) :=
          Dvd.dvd.mul_right (dvd_pow_self (p : ℤ) (by omega)) _
        have h2 : (p : ℤ) ∣ (j' : ℤ) := by
          have := dvd_sub h1 hd
          simpa using this
        exact hj' (Int.natCast_dvd_natCast.mp h2)
      apply pdiv_prod hp (e := e) (c := v + r' - e) (s := (n' : ℤ) * z) hwnd _ hg (by omega)
      have hcast : ((M - j : ℕ) : ℚ) = (p : ℚ) ^ e * (((p : ℤ) ^ (v + r' - e) * (n' : ℤ) - (j' : ℤ) : ℤ) : ℚ) := by
        rw [Nat.cast_sub hj.2, hMt, hjeq]; push_cast; rw [hpow]; ring
      rw [← hcast, hz, show e + (v + r' - e) = v + r' by omega, hMt]; push_cast; ring
  obtain ⟨w, hw⟩ := int_of_pdiv hp z0 hz0 hp3
  exact ⟨w, by rw [hw]⟩

end A729C3

namespace A729D

open PowerSeries

theorem pdiv_add {p : ℕ} (hp : p.Prime) {k : ℕ} {x y : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x + y = (p : ℚ) ^ k * u / v := by
  obtain ⟨u1, v1, h1, rfl⟩ := hx
  obtain ⟨u2, v2, h2, rfl⟩ := hy
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨u1 * v2 + u2 * v1, v1 * v2, ?_, ?_⟩
  · intro hd
    rcases hpz.dvd_or_dvd hd with h | h
    · exact h1 h
    · exact h2 h
  · have hv1 : (v1 : ℚ) ≠ 0 := by
      intro h0; apply h1; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
    have hv2 : (v2 : ℚ) ≠ 0 := by
      intro h0; apply h2; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
    push_cast
    field_simp

theorem pdiv_zero {p : ℕ} (hp : p.Prime) (k : ℕ) : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (0 : ℚ) = (p : ℚ) ^ k * u / v := by
  refine ⟨0, 1, ?_, by simp⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one

theorem int_of_pdiv {p : ℕ} (hp : p.Prime) {k : ℕ} {x : ℚ} (z : ℤ) (hz : x = z)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ w : ℤ, x = (p : ℚ) ^ k * w := by
  obtain ⟨u, v, hv, hx⟩ := hx
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have key : z * v = (p : ℤ) ^ k * u := by
    have : (z : ℚ) * v = (p : ℚ) ^ k * u := by
      rw [← hz, hx]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime ((p : ℤ) ^ k) v := by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hv
  have hd : (p : ℤ) ^ k ∣ z := by
    have : (p : ℤ) ^ k ∣ z * v := ⟨u, key⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [hz, hw]; push_cast; ring⟩


theorem pdiv_int_mul {p k : ℕ} {x : ℚ} (z : ℤ)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (z : ℚ) * x = (p : ℚ) ^ k * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  exact ⟨z * u, v, hv, by push_cast; ring⟩

theorem pdiv_sum {p : ℕ} (hp : p.Prime) {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ f i = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ ∑ i ∈ s, f i = (p : ℚ) ^ k * u / v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pdiv_zero hp k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pdiv_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem assemble (p : ℕ) (hp : p.Prime) (n : ℕ)
    (hbridge : OMA.S_oeis_a362729.E * (PowerSeries.evalNegHom OMA.S_oeis_a362729.E)⁻¹ = ((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))))
    (hint : ∀ n k : ℕ, ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) = (z : ℚ))
    (hsplit : ∀ (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) (p M : ℕ) (hp : 0 < p),
      PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L) ^ (p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L) ^ M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L)) - 1))
    (hbound : ∀ N : ℕ, p ∣ N → ∀ j : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C (N : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p - 1) : ℚ) / ((i / p : ℕ) : ℚ) else 0) / (p : ℚ)
          else (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) - 1)
      = (p : ℚ) ^ 3 * u / v) :
    ∃ z : ℤ, OMA.S_oeis_a362729.a (n * p ^ 1) - OMA.S_oeis_a362729.a (n * p ^ (1 - 1)) = (p : ℚ) ^ (3 * 1) * z := by
  have ha : ∀ m, OMA.S_oeis_a362729.a m = PowerSeries.coeff m (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ m) := by
    intro m; unfold OMA.S_oeis_a362729.a; rw [hbridge]
  have hL0 : PowerSeries.constantCoeff (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hs := hsplit _ hL0 p n hp.pos
  simp only [PowerSeries.coeff_mk] at hs
  have hdiff : OMA.S_oeis_a362729.a (n * p ^ 1) - OMA.S_oeis_a362729.a (n * p ^ (1 - 1)) =
      ∑ j ∈ Finset.Icc 1 n, PowerSeries.coeff (n - j) (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * n : ℕ) : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p - 1) : ℚ) / ((i / p : ℕ) : ℚ) else 0) / (p : ℚ)
          else (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) - 1) := by
    rw [ha, ha, pow_one, Nat.sub_self, pow_zero, mul_one, mul_comm n p, hs]
  obtain ⟨z0, hz0⟩ : ∃ z : ℤ, OMA.S_oeis_a362729.a (n * p ^ 1) - OMA.S_oeis_a362729.a (n * p ^ (1 - 1)) = (z : ℚ) := by
    obtain ⟨z1, h1⟩ := hint (n * p ^ 1) (n * p ^ 1)
    obtain ⟨z2, h2⟩ := hint (n * p ^ (1 - 1)) (n * p ^ (1 - 1))
    exact ⟨z1 - z2, by rw [ha, ha, h1, h2]; push_cast; ring⟩
  have hp3 : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ OMA.S_oeis_a362729.a (n * p ^ 1) - OMA.S_oeis_a362729.a (n * p ^ (1 - 1)) = (p : ℚ) ^ 3 * u / v := by
    rw [hdiff]
    apply pdiv_sum hp
    intro j _
    obtain ⟨w, hw⟩ := hint n (n - j)
    rw [hw]
    exact pdiv_int_mul w (hbound (p * n) (dvd_mul_right p n) j)
  obtain ⟨w, hw⟩ := int_of_pdiv hp z0 hz0 hp3
  exact ⟨w, by rw [hw]⟩

theorem gauss_of_H1
    (h1 : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
        (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ)) :
    ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (OMA.S_oeis_a362729.c (m * q ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * q ^ (s - 1) - 1) : ℤ) := by
  intro q hq hq3 m s hm hs
  refine dvd_trans (pow_dvd_pow (q : ℤ) ?_) (h1 q hq hq3 m s hm hs)
  split_ifs <;> omega

theorem seed_of_H1
    (h1 : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
        (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ))
    (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ) := by
  intro m s hm hs
  have := h1 p hp (by omega) m s hm hs
  rwa [if_pos hp7] at this

end A729D

namespace OMA.R_oeis_a362729_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) *
      ((s : ZMod p) ^ 2)⁻¹) = 0

def H3 : Prop :=
  ∀ p n r : ℕ, p.Prime → 7 ≤ p → 0 < n → 2 * padicValNat p n + 2 ≤ r →
    ∃ z : ℤ, OMA.S_oeis_a362729.a (n * p ^ r) - OMA.S_oeis_a362729.a (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a362729.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  intro p n r hp hp7 hn hr
  by_cases hrv : r ≤ 2 * padicValNat p n + 1
  · exact A729C3.level p hp hp7 A729A.bridge (A729A.integral (A729D.gauss_of_H1 h1))
      (fun L hL q M hq => A729C1.split L hL q M hq)
      (fun N t e ht hN j hj => A729C2.bound' p hp hp7 (A729D.seed_of_H1 h1 p hp hp7)
        (fun h => A729B.quad p hp hp7 (by
          have : Fact p.Prime := ⟨hp⟩
          simpa only [div_eq_mul_inv] using h2 p hp hp7) h) N t e ht hN j hj)
      n r hn hr hrv
  · exact h3 p n r hp hp7 hn (by omega)

end OMA.R_oeis_a362729_R1
