import OMAReductions.R_oeis_a347228_R1_H2_R1
import Mathlib

namespace OMA.A347228Parity

open Finset
open OMA.S_oeis_a347228

private def sigmaParity : ArithmeticFunction (ZMod 2) :=
  (ArithmeticFunction.sigma 1 : ArithmeticFunction (ZMod 2))

private lemma sigmaParity_multiplicative : sigmaParity.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_sigma.natCast

private lemma sigmaParity_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigmaParity (p ^ k) = if p = 2 then 1 else ((k + 1 : ℕ) : ZMod 2) := by
  rw [sigmaParity, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum]
  push_cast
  by_cases h : p = 2
  · subst p
    rw [if_pos rfl, Finset.sum_range_succ']
    simp [pow_succ, CharTwo.two_eq_zero]
  · have hp' : (p : ZMod 2) = 1 := (hp.odd_of_ne_two h).natCast_zmod_two
    simp [h, hp']

/-- An odd prime divisor supplies an even factor of `psi n`. Powers of two have odd
divisor sum. -/
private lemma a344695_mod_two {n : ℕ} (hn : n ≠ 0) :
    (a344695 n : ZMod 2) = sigmaParity n := by
  have hσ : sigmaParity n = (sigma n : ZMod 2) := by
    simp [sigmaParity, ArithmeticFunction.sigma_one_apply, sigma]
  rw [hσ, a344695]
  have heven : 2 ∣ sigma n → 2 ∣ psi n := by
    intro hs
    by_contra ht
    have hp2 (p : ℕ) (hp : p ∈ n.primeFactors) : p = 2 := by
      by_contra hpne
      have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hpne
      have hd : 2 ∣ p + 1 := by
        rw [← even_iff_two_dvd]
        exact hodd.add_one
      apply ht
      exact (hd.trans (dvd_mul_left _ _)).trans (Finset.dvd_prod_of_mem _ hp)
    have hone : sigmaParity n = 1 := by
      rw [sigmaParity_multiplicative.multiplicative_factorization _ hn,
        Nat.prod_factorization_eq_prod_primeFactors]
      apply Finset.prod_eq_one
      intro p hp
      rw [hp2 p hp, sigmaParity_prime_pow Nat.prime_two]
      simp
    have hzero : sigmaParity n = 0 := hσ.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hs)
    exact one_ne_zero (hone.symm.trans hzero)
  have hdvd : 2 ∣ (sigma n).gcd (psi n) ↔ 2 ∣ sigma n :=
    ⟨fun h => h.trans (Nat.gcd_dvd_left _ _), fun h => Nat.dvd_gcd h (heven h)⟩
  apply ZMod.val_injective 2
  simp only [ZMod.val_natCast]
  simp only [Nat.dvd_iff_mod_eq_zero] at hdvd
  have hg := Nat.mod_lt ((sigma n).gcd (psi n)) (by decide : 0 < 2)
  have hs := Nat.mod_lt (sigma n) (by decide : 0 < 2)
  omega

private def step (p : ℕ) : ℕ :=
  if p = 2 then 1 else 2

private def localCertificate (p k : ℕ) : ZMod 2 :=
  if k = 0 ∨ k = step p then 1 else 0

private def certificate : ArithmeticFunction (ZMod 2) :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod localCertificate, by simp⟩

private lemma certificate_apply_prod {n : ℕ} (hn : n ≠ 0) :
    certificate n = n.factorization.prod localCertificate :=
  if_neg hn

private lemma certificate_multiplicative : certificate.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, ?_⟩
  · rw [certificate_apply_prod Nat.one_ne_zero]
    simp
  · intro a b ha hb hab
    rw [certificate_apply_prod (mul_ne_zero ha hb), certificate_apply_prod ha,
      certificate_apply_prod hb, Nat.factorization_mul_of_coprime hab]
    exact Finsupp.prod_add_index_of_disjoint hab.disjoint_primeFactors _

private lemma certificate_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    certificate (p ^ k) = localCertificate p k := by
  rw [certificate_apply_prod (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index]
  simp [localCertificate]

private lemma squarefree_iff_primeFactors {s : ℕ} (hs : s ≠ 0) :
    (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ↔ Squarefree s := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [pow_two]
  refine ⟨?_, fun h p hp => h p (Nat.prime_of_mem_primeFactors hp)⟩
  intro h p hp hd
  exact h p (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, hs⟩) hd

/-- Halving the prime exponents recovers the odd squarefree root. -/
private lemma support_iff_factorization {n : ℕ} (hn : n ≠ 0) :
    (∀ p, n.factorization p = 0 ∨ n.factorization p = step p) ↔
      ∃ s ∈ Finset.range (n+1), s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p^2 ∣ s) ∧
        (n = s^2 ∨ n = 2*s^2) := by
  constructor
  · intro hnfac
    let s := Nat.floorRoot 2 n
    have hs0 : s ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩
    have hsfac (p : ℕ) : s.factorization p = n.factorization p / 2 := by simp [s]
    have h2 : n.factorization 2 = 0 ∨ n.factorization 2 = 1 := by simpa [step] using hnfac 2
    have hsodd : s % 2 = 1 := by
      have hndvd : ¬ 2 ∣ s := by
        rw [Nat.prime_two.dvd_iff_one_le_factorization hs0, hsfac]
        omega
      rw [Nat.dvd_iff_mod_eq_zero] at hndvd
      omega
    have hsfree : Squarefree s := (Nat.squarefree_iff_factorization_le_one hs0).mpr fun p => by
      rw [hsfac]
      have h := hnfac p
      by_cases hp : p = 2
      · rw [step, if_pos hp] at h
        omega
      · rw [step, if_neg hp] at h
        omega
    have heq : n = 2 ^ n.factorization 2 * s ^ 2 := by
      have hpow : 2 ^ n.factorization 2 ≠ 0 := pow_ne_zero _ (by decide)
      apply Nat.eq_of_factorization_eq hn (mul_ne_zero hpow (pow_ne_zero _ hs0))
      intro p
      rw [Nat.factorization_mul hpow (pow_ne_zero _ hs0), Nat.prime_two.factorization_pow,
        Nat.factorization_pow]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hsfac]
      by_cases hp : p = 2
      · subst p
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hp]
        have h := hnfac p
        rw [step, if_neg hp] at h
        omega
    have hsle : s ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) Nat.floorRoot_pow_dvd)
    refine ⟨s, Finset.mem_range_succ_iff.mpr hsle, hsodd,
      (squarefree_iff_primeFactors hs0).mpr hsfree, ?_⟩
    rcases h2 with h | h
    · left
      simpa only [h, pow_zero, one_mul] using heq
    · right
      simpa only [h, pow_one] using heq
  · rintro ⟨s, _, hsodd, hsfree, hnEq⟩
    have hrepr : ∃ e : ℕ, (e = 0 ∨ e = 1) ∧ n = 2 ^ e * s ^ 2 := by
      rcases hnEq with h | h
      · exact ⟨0, Or.inl rfl, by simpa only [pow_zero, one_mul] using h⟩
      · exact ⟨1, Or.inr rfl, by simpa only [pow_one] using h⟩
    obtain ⟨e, he, rfl⟩ := hrepr
    have hs0 : s ≠ 0 := by omega
    have hs2 : s.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      rw [Nat.dvd_iff_mod_eq_zero, hsodd]
      decide)
    have hfree := (squarefree_iff_primeFactors hs0).mp hsfree
    intro p
    have hsp := hfree.natFactorization_le_one p
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hs0),
      Nat.prime_two.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p = 2
    · subst p
      simpa [Finsupp.single_eq_same, hs2, step] using he
    · rw [Finsupp.single_eq_of_ne hp, zero_add, step, if_neg hp]
      omega

private lemma certificate_support (n : ℕ) :
    certificate n = if ∃ s ∈ Finset.range (n+1),
      s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p^2 ∣ s) ∧ (n = s^2 ∨ n = 2*s^2)
      then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [Finset.range_one]
  rw [certificate_apply_prod hn, Nat.prod_factorization_eq_prod_primeFactors]
  simp only [localCertificate, Finset.prod_boole]
  have h : (∀ p ∈ n.primeFactors, n.factorization p = 0 ∨ n.factorization p = step p) ↔
      ∀ p, n.factorization p = 0 ∨ n.factorization p = step p := by
    refine ⟨?_, fun h p _ => h p⟩
    intro h p
    by_cases hp : p ∈ n.primeFactors
    · exact h p hp
    · exact Or.inl (Finsupp.notMem_support_iff.mp hp)
  exact if_congr (h.trans (support_iff_factorization hn)) rfl rfl

private lemma sigmaParity_period {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigmaParity (p ^ (k + step p)) = sigmaParity (p ^ k) := by
  rw [sigmaParity_prime_pow hp, sigmaParity_prime_pow hp]
  by_cases h : p = 2 <;> simp [step, h, CharTwo.two_eq_zero]

/-- In the prime-power convolution, only exponents zero and `step p` contribute. -/
private lemma convolution_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (sigmaParity * certificate) (p ^ k) = (1 : ArithmeticFunction (ZMod 2)) (p ^ k) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => sigmaParity a * certificate b),
    Nat.sum_divisors_prime_pow hp]
  have hstep : step p ≠ 0 := by by_cases h : p = 2 <;> simp [step, h]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      sigmaParity (p ^ k / p ^ j) * certificate (p ^ j) =
        (if j = 0 then sigmaParity (p ^ k) else 0) +
        (if j = step p then sigmaParity (p ^ (k - step p)) else 0) := by
    rw [Nat.pow_div (Finset.mem_range_succ_iff.mp hj) hp.pos, certificate_prime_pow hp,
      localCertificate]
    by_cases h₀ : j = 0
    · subst j
      simp [Ne.symm hstep]
    · by_cases ht : j = step p
      · subst j
        simp [hstep]
      · simp [h₀, ht]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (by simp : 0 ∈ Finset.range (k+1)),
    ArithmeticFunction.one_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hstep, sigmaParity_multiplicative.map_one]
  rw [if_neg (one_lt_pow₀ hp.one_lt hk).ne']
  by_cases ht : step p ≤ k
  · rw [if_pos (Finset.mem_range_succ_iff.mpr ht)]
    have hperiod : sigmaParity (p ^ k) = sigmaParity (p ^ (k - step p)) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht]
      exact sigmaParity_period hp _
    rw [hperiod, CharTwo.add_self_eq_zero]
  · rw [if_neg (fun h => ht (Finset.mem_range_succ_iff.mp h)), add_zero]
    have hp2 : p ≠ 2 := by
      intro h
      rw [step, if_pos h] at ht
      omega
    rw [step, if_neg hp2] at ht
    have hk1 : k = 1 := by omega
    rw [hk1, sigmaParity_prime_pow hp, if_neg hp2]
    exact CharTwo.two_eq_zero

private lemma certificate_convolution : sigmaParity * certificate = 1 := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (sigmaParity_multiplicative.mul certificate_multiplicative) _
    ArithmeticFunction.isMultiplicative_one).mpr
  exact fun _ k hp => convolution_prime_pow hp k

end OMA.A347228Parity

open OMA.A347228Parity OMA.S_oeis_a347228 in
theorem OMA.solution : OMA.R_oeis_a347228_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a347228_R1_H2_R1.H1
  dsimp only
  intro d hd
  simp_rw [← certificate_support]
  have hd0 : d ≠ 0 := by omega
  have hconv := congrArg (fun f : ArithmeticFunction (ZMod 2) => f d) certificate_convolution
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => sigmaParity a * certificate b),
    ← Nat.cons_self_properDivisors hd0, Finset.sum_cons,
    ArithmeticFunction.one_apply_ne hd.ne', Nat.div_self (Nat.pos_of_ne_zero hd0),
    sigmaParity_multiplicative.map_one, one_mul] at hconv
  have heq : (∑ b ∈ d.properDivisors, (a344695 (d / b) : ZMod 2) * certificate b) =
      ∑ b ∈ d.properDivisors, sigmaParity (d / b) * certificate b := by
    apply Finset.sum_congr rfl
    intro b hb
    have hdiv := Nat.div_dvd_of_dvd (Nat.mem_properDivisors.mp hb).1
    rw [a344695_mod_two (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hd0)).ne']
  rw [heq]
  rw [add_comm] at hconv
  exact neg_eq_of_add_eq_zero_right hconv
