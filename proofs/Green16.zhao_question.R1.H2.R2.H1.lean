import OMAReductions.R_Green16_zhao_question_R1_H2_R2
import Mathlib

/-!
# The near-quarter lower bound for Green 16

An ideal count gives arbitrarily large primes at which 10 is a noncube. Over their finite
extensions of degree 1 mod 3, four moments of a Behrend sphere give Zhao-solution-free sets.
-/

section

open scoped BigOperators

namespace OMA.ZhaoQuarterBound

open Filter Topology ArithmeticFunction vonMangoldt

private noncomputable def primeRecipProgression (q p : ℕ) : ℝ :=
  if p.Prime ∧ p ≡ 1 [MOD q] then (p : ℝ)⁻¹ else 0

private lemma primeRecipProgression_nonneg (q p : ℕ) : 0 ≤ primeRecipProgression q p := by
  unfold primeRecipProgression
  split_ifs <;> positivity

private theorem not_summable_primeRecipProgression {q : ℕ} (hq : 0 < q) :
    ¬ Summable (primeRecipProgression q) := by
  intro hprime
  let _ : NeZero q := ⟨hq.ne'⟩
  let Λ₁ := residueClass (1 : ZMod q)
  let f (x : ℝ) (n : ℕ) : ℝ := (x - 1) * (Λ₁ n / (n : ℝ) ^ x)
  let b (n : ℕ) : ℝ := primeRecipProgression q n + (if n.Prime then 0 else Λ₁ n) / n
  have hb : Summable b := hprime.add (summable_residueClass_non_primes_div _)
  have hpoint (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f, Λ₁]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : ContinuousAt (fun x : ℝ => (n : ℝ) ^ x) 1 :=
      Real.continuousAt_const_rpow hnR.ne'
    have hcont : ContinuousAt (fun x => f x n) 1 :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div hpow (Real.rpow_pos_of_pos hnR _).ne')
    simpa [f] using hcont.continuousWithinAt.tendsto
  -- The normalized prime terms are bounded by 1/p, and the other terms by Λ₁(n)/n.
  have hbound : ∀ᶠ x in 𝓝[>] (1 : ℝ), ∀ n, ‖f x n‖ ≤ b n := by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx n
    have hx₀ : 0 < x - 1 := sub_pos.mpr hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity [residueClass_nonneg (1 : ZMod q) n])]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f, b, Λ₁, primeRecipProgression, Nat.not_prime_zero]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hp : n.Prime
    · have hres : ((n : ZMod q) = 1) ↔ n ≡ 1 [MOD q] := by
        simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff n 1 q
      by_cases hmod : n ≡ 1 [MOD q]
      · have hΛ : Λ₁ n = Real.log n := by
          exact (Set.indicator_of_mem (s := {k : ℕ | (k : ZMod q) = 1})
            (hres.mpr hmod) _).trans (vonMangoldt_apply_prime hp)
        simp only [f, b, hΛ, primeRecipProgression, hp, hmod, and_self, if_true, zero_div, add_zero]
        rw [← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hnR x)]
        have hlog := (le_div_iff₀ hx₀).mp (Real.log_le_rpow_div hnR.le hx₀)
        have heq : (n : ℝ)⁻¹ * (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) := by
          rw [mul_comm, ← div_eq_mul_inv, Real.rpow_sub_one hnR.ne']
        rw [heq, mul_comm]
        exact hlog
      · have hΛ : Λ₁ n = 0 :=
          Set.indicator_of_notMem (s := {k : ℕ | (k : ZMod q) = 1})
            (fun h => hmod (hres.mp h)) _
        simp [f, b, hΛ, primeRecipProgression, hp, hmod]
    · have hden : (n : ℝ) ≤ (n : ℝ) ^ x := by
        have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hn
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hx.1.le
      simp only [f, b, primeRecipProgression, hp, false_and, if_false, zero_add]
      calc
        (x - 1) * (Λ₁ n / (n : ℝ) ^ x) ≤ 1 * (Λ₁ n / (n : ℝ) ^ x) :=
          mul_le_mul_of_nonneg_right (by linarith [hx.2])
            (div_nonneg (residueClass_nonneg _ n) (Real.rpow_nonneg hnR.le _))
        _ ≤ Λ₁ n / n := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (residueClass_nonneg _ n) hnR hden
  have hlimit : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hb hpoint hbound
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (a := (1 : ZMod q)) isUnit_one
  have hlower : ∀ᶠ x in 𝓝[>] (1 : ℝ), (q.totient : ℝ)⁻¹ ≤
      (∑' n, f x n) + (x - 1) * C := by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hx₀ : 0 < x - 1 := sub_pos.mpr hx.1
    have h := mul_le_mul_of_nonneg_left (hC hx) hx₀.le
    rw [mul_sub, mul_div_cancel₀ _ hx₀.ne'] at h
    simp only [f, tsum_mul_left, Λ₁]
    exact sub_le_iff_le_add.mp h
  have hconst : Tendsto (fun x : ℝ => (x - 1) * C) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x - 1) * C) :=
      (continuous_id.sub continuous_const).mul continuous_const
    simpa using (hc.continuousWithinAt (s := Set.Ioi (1 : ℝ)) (x := 1)).tendsto
  have hzero : (q.totient : ℝ)⁻¹ ≤ 0 :=
    ge_of_tendsto (by simpa only [add_zero] using hlimit.add hconst) hlower
  have htotient : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (not_le_of_gt (inv_pos.mpr htotient)) hzero

/-- For each positive modulus, the reciprocal sum over primes congruent to `1`
is unbounded after excluding any specified finite set. -/
theorem exists_finset_prime_progression_reciprocal_sum_gt {q : ℕ} (hq : 0 < q)
    (excluded : Finset ℕ) (R : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≡ 1 [MOD q] ∧ p ∉ excluded) ∧
      R < ∑ p ∈ S, (p : ℝ)⁻¹ := by
  by_contra! h
  have hexcluded : Summable (fun p => if p ∈ excluded then primeRecipProgression q p else 0) := by
    apply summable_of_hasFiniteSupport
    exact excluded.finite_toSet.subset (by
      intro p hp
      by_contra hn
      exact hp (if_neg hn))
  have hremaining : Summable (fun p => if p ∈ excluded then 0 else primeRecipProgression q p) := by
    apply summable_of_sum_le (c := R)
    · intro p
      change 0 ≤ if p ∈ excluded then 0 else primeRecipProgression q p
      split_ifs <;> simp [primeRecipProgression_nonneg]
    · intro S
      let T := S.filter (fun p => p.Prime ∧ p ≡ 1 [MOD q] ∧ p ∉ excluded)
      have hT := h T (fun p hp => (Finset.mem_filter.mp hp).2)
      refine le_trans (le_of_eq ?_) hT
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases he : p ∈ excluded <;> by_cases hp : p.Prime ∧ p ≡ 1 [MOD q] <;>
        simp [primeRecipProgression, he, hp]
  apply not_summable_primeRecipProgression hq
  exact (hexcluded.add hremaining).congr fun p => by by_cases hp : p ∈ excluded <;> simp [hp]

end OMA.ZhaoQuarterBound

end

section

noncomputable section

open NumberField Polynomial

namespace OMA.ZhaoQuarterBound.CubicIdeals

private def cubic : ℤ[X] := X ^ 3 - C 10

private theorem cubic_monic : cubic.Monic :=
  monic_X_pow_sub_C 10 (by decide)

private theorem cubic_irreducible : Irreducible cubic := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP := (Int.ideal_span_isMaximal_of_prime 2).isPrime
  have hdeg : cubic.natDegree = 3 := natDegree_X_pow_sub_C
  refine (cubic_monic.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_).irreducible
    hP cubic_monic.isPrimitive (by rw [hdeg]; decide)
  · intro n hn
    have hn' : n < 3 := hdeg ▸ hn
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num [cubic, coeff_sub, coeff_X_pow, Ideal.mem_span_singleton]
    · simp only [cubic, coeff_sub, coeff_X_pow, coeff_C, if_neg (Nat.ne_of_lt hn'),
        if_neg hn0, sub_zero, Ideal.zero_mem]
  · norm_num [cubic, coeff_sub, coeff_X_pow, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]

private def cubicQ : ℚ[X] := cubic.map (algebraMap ℤ ℚ)

private instance : Fact (Irreducible cubicQ) :=
  ⟨cubic_monic.irreducible_iff_irreducible_map_fraction_map.mp cubic_irreducible⟩

/-- The cubic field obtained by adjoining a root of `X^3 - 10` to `ℚ`. -/
def K := AdjoinRoot cubicQ

instance : Field K := inferInstanceAs (Field (AdjoinRoot cubicQ))

instance : NumberField K := inferInstanceAs (NumberField (AdjoinRoot cubicQ))

private theorem cubic_aeval_root : aeval (AdjoinRoot.root cubicQ) cubic = 0 := by
  rw [← aeval_map_algebraMap ℚ, ← cubicQ]
  exact (AdjoinRoot.aeval_eq cubicQ).trans AdjoinRoot.mk_self

private def θ : 𝓞 K :=
  ⟨AdjoinRoot.root cubicQ, ⟨cubic, cubic_monic, cubic_aeval_root⟩⟩

private theorem minpoly_θ : minpoly ℤ θ = cubic := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (cubic_monic.map (algebraMap ℤ ℚ))

private theorem θ_cube : θ ^ 3 = 10 := by
  have hx := minpoly.aeval ℤ θ
  rw [minpoly_θ] at hx
  simpa only [cubic, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] using hx

private theorem exponent_dvd : RingOfIntegers.exponent θ ∣ 30 := by
  have htop : Algebra.adjoin ℚ {algebraMap (𝓞 K) K θ} = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top
  have hder : aeval θ (derivative (minpoly ℤ θ)) = 3 * θ ^ 2 := by
    simp only [minpoly_θ, cubic, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      map_mul, map_pow, aeval_X, map_natCast]
    rfl
  have hmem : 3 * θ ^ 2 ∈ conductor ℤ θ := by
    apply (Ideal.mul_le_left : conductor ℤ θ * differentIdeal ℤ (𝓞 K) ≤ conductor ℤ θ)
    rw [conductor_mul_differentIdeal ℤ ℚ K θ htop, hder]
    exact Ideal.mem_span_singleton_self _
  have h30 : (30 : 𝓞 K) ∈ conductor ℤ θ := by
    have h : (30 : 𝓞 K) = θ * (3 * θ ^ 2) := by
      calc
        (30 : 𝓞 K) = 3 * 10 := by norm_num
        _ = θ * (3 * θ ^ 2) := by rw [← θ_cube]; ring
    rw [h]
    exact (conductor ℤ θ).mul_mem_left θ hmem
  have h := Int.cast_mem_ideal_iff.mp (show ((30 : ℤ) : 𝓞 K) ∈ conductor ℤ θ by simpa using h30)
  exact Int.natCast_dvd_natCast.mp h

private theorem lin_mem {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ^ 3 = 10) :
    X - C x ∈ RingOfIntegers.monicFactorsMod θ p := by
  classical
  simp only [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset]
  apply (Polynomial.mem_normalizedFactors_iff (map_monic_ne_zero (minpoly.monic θ.isIntegral))).mpr
  refine ⟨irreducible_X_sub_C x, monic_X_sub_C x, dvd_iff_isRoot.mpr ?_⟩
  simp [minpoly_θ, cubic, IsRoot, hx]

private def idealOfRoot {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ)
    {x : ZMod p} (hx : x ^ 3 = 10) : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm ⟨X - C x, lin_mem hx⟩

private theorem norm_idealOfRoot {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) {x : ZMod p} (hx : x ^ 3 = 10) :
    (idealOfRoot hp hx : Ideal (𝓞 K)).absNorm = p := by
  let P := idealOfRoot hp hx
  have : (P : Ideal (𝓞 K)).IsPrime := P.property.1
  have : (P : Ideal (𝓞 K)).LiesOver (Ideal.span {(p : ℤ)}) := P.property.2
  have hdeg : (P : Ideal (𝓞 K)).inertiaDeg ℤ = 1 := by
    simpa [P, idealOfRoot] using
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp (lin_mem hx)
  simpa [hdeg] using (Ideal.pow_inertiaDeg p P.val).symm

private theorem idealOfRoot_ne {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ)
    {x y : ZMod p} (hx : x ^ 3 = 10) (hy : y ^ 3 = 10) (hxy : x ≠ y) :
    (idealOfRoot hp hx : Ideal (𝓞 K)) ≠ (idealOfRoot hp hy : Ideal (𝓞 K)) := by
  intro h
  have h' : idealOfRoot hp hx = idealOfRoot hp hy := Subtype.ext h
  have heq := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm.injective h'
  have hcoeff := congrArg (fun f : RingOfIntegers.monicFactorsMod θ p => f.val.coeff 0) heq
  exact hxy (by simpa using hcoeff)

private theorem second_root {p : ℕ} [Fact p.Prime] (hp : 30 < p) (hmod : p % 3 = 1)
    {x : ZMod p} (hx : x ^ 3 = 10) : ∃ y : ZMod p, y ^ 3 = 10 ∧ y ≠ x := by
  have hx0 : x ≠ 0 := by
    intro h
    have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa [h] using hx.symm)
    have := Nat.le_of_dvd (by decide : 0 < 10) hd
    omega
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by rw [ZMod.card_units]; omega)
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hu] at h
    simpa using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) h
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro h
    have hu' : u = 1 := Units.ext h
    simp [hu'] at hu
  refine ⟨x * (u : ZMod p), by rw [mul_pow, hx, hu3, mul_one], ?_⟩
  intro h
  apply hu1
  exact mul_left_cancel₀ hx0 (h.trans (mul_one x).symm)

/-- For primes above the cutoff, cube roots of `10` give maximal ideals of norm `p`.
There are at least two distinct such ideals when `p ≡ 1 (mod 3)`. -/
theorem exists_badCutoff : ∃ B : ℕ, ∀ {p : ℕ}, p.Prime → B < p →
    (∃ x : ZMod p, x ^ 3 = 10) →
    ∃ I : Ideal (𝓞 K), I.IsMaximal ∧ I.absNorm = p ∧
      (p % 3 = 1 → ∃ J : Ideal (𝓞 K), J.IsMaximal ∧ J.absNorm = p ∧ J ≠ I) := by
  refine ⟨30, ?_⟩
  intro p hp hlarge ⟨x, hx⟩
  let : Fact p.Prime := ⟨hp⟩
  have hgood : ¬ p ∣ RingOfIntegers.exponent θ := fun h =>
    (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) (h.trans exponent_dvd))
  refine ⟨(idealOfRoot hgood hx).val, Ideal.primesOver.isMaximal _, norm_idealOfRoot hgood hx, ?_⟩
  intro hmod
  obtain ⟨y, hy, hyx⟩ := second_root hlarge hmod hx
  exact ⟨(idealOfRoot hgood hy).val, Ideal.primesOver.isMaximal _, norm_idealOfRoot hgood hy,
    idealOfRoot_ne hgood hy hx hyx⟩

end OMA.ZhaoQuarterBound.CubicIdeals

end

section

namespace OMA.ZhaoQuarterBound
open Filter NumberField
open scoped nonZeroDivisors Topology BigOperators

private theorem ideal_count_linear (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X} : ℝ) ≤ C * X := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, Tendsto (fun s : ℝ =>
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s} : ℝ) / s)
      atTop (𝓝 C) := ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop₀ K⟩
  refine ⟨C+1, ?_⟩
  have h := (hC.comp tendsto_natCast_atTop_atTop).eventually_lt_const (show C < C+1 by linarith)
  filter_upwards [h,eventually_gt_atTop 0] with X hX hpos
  rw [Function.comp_apply] at hX
  have hcard : Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X} := by
    simp only [Nat.cast_le]
  rw [hcard] at hX
  exact ((div_lt_iff₀ (by exact_mod_cast hpos : 0 < (X:ℝ))).mp hX).le

/-- Counting a second splitting prime above each prime `1 mod 3` contradicts linear ideal growth. -/
theorem impossible_extra_prime_count (K : Type*) [Field K] [NumberField K] (T : ℕ)
    (hcount : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 3 = 1 ∧ T < p) → ∀ X : ℕ,
      (∑ p ∈ S, X / (p * T.factorial)) ≤
        Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X}) : False := by
  classical
  obtain ⟨C,hC⟩ := ideal_count_linear K
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨S,hS,hsum⟩ := exists_finset_prime_progression_reciprocal_sum_gt
    (q := 3) (by decide) (Finset.range (T+1)) (C*T.factorial)
  have hprop (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p%3=1 ∧ T < p := by
    obtain ⟨hp',hr,hn⟩ := hS p hp
    exact ⟨hp',hr,by simpa only [Finset.mem_range,not_lt,Nat.add_one_le_iff] using hn⟩
  let X := (N+1) * (∏ p ∈ S, p) * T.factorial
  have hprod : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hprop p hp).1.pos)
  have hfac := T.factorial_pos
  have hx : N < X := Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
    ((Nat.le_mul_of_pos_right _ hprod).trans (Nat.le_mul_of_pos_right _ hfac))
  have hdiv (p : ℕ) (hp : p ∈ S) : p*T.factorial ∣ X := by
    apply Nat.mul_dvd_mul_right
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) _
  have hterm (p : ℕ) (hp : p ∈ S) :
      (X/(p*T.factorial) : ℕ) * (T.factorial:ℝ) = (X:ℝ) * (p:ℝ)⁻¹ := by
    have he := Nat.div_mul_cancel (hdiv p hp)
    have he' : ((X/(p*T.factorial) : ℕ) : ℝ) * ((p:ℝ)*(T.factorial:ℝ)) = X := by exact_mod_cast he
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (hprop p hp).1.ne_zero
    field_simp
    linear_combination he'
  have hbound := (show ((∑ p ∈ S, X/(p*T.factorial) : ℕ) : ℝ) ≤ _ by exact_mod_cast hcount S hprop X).trans (hN X hx.le)
  have he : (X:ℝ) * (∑ p ∈ S, (p:ℝ)⁻¹) = (∑ p ∈ S, (X/(p*T.factorial):ℕ) : ℕ) * (T.factorial:ℝ) := by
    rw [Finset.mul_sum,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => (hterm p hp).symm
  have hs := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg T.factorial)
  rw [← he] at hs
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  nlinarith [mul_lt_mul_of_pos_left hsum hx']

end OMA.ZhaoQuarterBound

end

section

open scoped BigOperators NumberField nonZeroDivisors

namespace OMA.ZhaoQuarterBound

/-- The chosen ideals above the prime factors of `k`, counted with multiplicity. -/
private def factorIdeal {K : Type*} [Field K] (I : ℕ → Ideal (𝓞 K)) (k : ℕ) : Ideal (𝓞 K) :=
  ∏ q ∈ k.primeFactors, I q ^ k.factorization q

private theorem lt_primeFactor_one_add_factorial_mul {T u q : ℕ}
    (hq : q ∈ (1 + T.factorial * u).primeFactors) : T < q := by
  obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  by_contra! hqLe
  have hd : q ∣ T.factorial * u := dvd_mul_of_dvd_left (hqPrime.dvd_factorial.mpr hqLe) u
  exact hqPrime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_left hd).mpr hqDvd))

private theorem absNorm_factorIdeal {K : Type*} [Field K] [NumberField K] {T : ℕ}
    (I : ℕ → Ideal (𝓞 K)) (hI : ∀ p, T < p → p.Prime → Ideal.absNorm (I p) = p) (u : ℕ) :
    Ideal.absNorm (factorIdeal I (1 + T.factorial * u)) = 1 + T.factorial * u := by
  rw [factorIdeal, map_prod]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  apply Finset.prod_congr rfl
  intro q hq
  rw [map_pow, hI q (lt_primeFactor_one_add_factorial_mul hq) (Nat.mem_primeFactors.mp hq).1]

private theorem factorIdeal_not_le {K : Type*} [Field K] [NumberField K] {T p : ℕ}
    (I : ℕ → Ideal (𝓞 K)) (J : Ideal (𝓞 K))
    (hI : ∀ q, T < q → q.Prime → Ideal.absNorm (I q) = q)
    (hp : p.Prime) (hJ : Ideal.absNorm J = p) (hJI : J ≠ I p) (u : ℕ) :
    ¬ factorIdeal I (1 + T.factorial * u) ≤ J := by
  have hJprime : J.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hJ, Nat.irreducible_iff_nat_prime]
    exact hp)
  intro h
  obtain ⟨q, hq, hqPow⟩ := hJprime.prod_le.mp h
  have hqPrime := (Nat.mem_primeFactors.mp hq).1
  have hqNorm := hI q (lt_primeFactor_one_add_factorial_mul hq) hqPrime
  have hqLe : I q ≤ J := hJprime.le_of_pow_le hqPow
  have hDvd := Ideal.absNorm_dvd_absNorm_of_le hqLe
  rw [hJ, hqNorm] at hDvd
  have hpq : p = q := (hqPrime.eq_one_or_self_of_dvd p hDvd).resolve_left hp.ne_one
  have hqNonzero : I q ≠ ⊥ := fun hzero =>
    hqPrime.ne_zero (hqNorm.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hzero))
  have hqPrimeIdeal : (I q).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hqNorm, Nat.irreducible_iff_nat_prime]
    exact hqPrime)
  apply hJI
  rw [hpq]
  exact ((hqPrimeIdeal.isMaximal hqNonzero).eq_of_le hJprime.ne_top hqLe).symm

/-- Distinct extra prime ideals above the primes in `S` give disjoint families of ideals.
The family for `p` is indexed by the first `X / (p * T!)` integers congruent to `1` modulo `T!`.
-/
theorem sum_div_factorial_le_card_ideals {K : Type*} [Field K] [NumberField K] {T : ℕ}
    (S : Finset ℕ) (I J : ℕ → Ideal (𝓞 K)) (hS : ∀ p ∈ S, p.Prime)
    (hI : ∀ p, T < p → p.Prime → Ideal.absNorm (I p) = p)
    (hJ : ∀ p ∈ S, Ideal.absNorm (J p) = p) (hJI : ∀ p ∈ S, J p ≠ I p) (X : ℕ) :
    (∑ p ∈ S, X / (p * T.factorial)) ≤
      Nat.card {A : (Ideal (𝓞 K))⁰ // Ideal.absNorm (A : Ideal (𝓞 K)) ≤ X} := by
  classical
  let D := S.sigma fun p => Finset.range (X / (p * T.factorial))
  let f (a : ↥D) : Ideal (𝓞 K) := J a.val.1 * factorIdeal I (1 + T.factorial * a.val.2)
  have hmem (a : ↥D) : a.val.1 ∈ S ∧ a.val.2 < X / (a.val.1 * T.factorial) := by
    simpa only [D, Finset.mem_sigma, Finset.mem_range] using a.property
  have hnorm (a : ↥D) : Ideal.absNorm (f a) = a.val.1 * (1 + T.factorial * a.val.2) := by
    change Ideal.absNorm (J a.val.1 * factorIdeal I (1 + T.factorial * a.val.2)) = _
    rw [map_mul, hJ _ (hmem a).1, absNorm_factorIdeal I hI]
  have hbounded (a : ↥D) : Ideal.absNorm (f a) ≤ X := by
    have hd : 0 < a.val.1 * T.factorial := Nat.mul_pos (hS _ (hmem a).1).pos (Nat.factorial_pos T)
    have hu := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt (hmem a).2)
    rw [hnorm]
    calc
      _ ≤ a.val.1 * (T.factorial * (a.val.2 + 1)) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.factorial_pos T
        omega
      _ = (a.val.2 + 1) * (a.val.1 * T.factorial) := by ac_rfl
      _ ≤ X := hu
  have hnonzero (a : ↥D) : f a ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
    intro hzero
    have h := Ideal.absNorm_eq_zero_iff.mpr hzero
    rw [hnorm] at h
    exact Nat.mul_ne_zero (hS _ (hmem a).1).ne_zero (by omega) h
  have hInjective : Function.Injective f := by
    intro a b hab
    have ha := (hmem a).1
    have hb := (hmem b).1
    have hpa : (J a.val.1).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [hJ _ ha, Nat.irreducible_iff_nat_prime]
      exact hS _ ha)
    have hle : f b ≤ J a.val.1 := hab ▸ (Ideal.mul_le_left : f a ≤ J a.val.1)
    have hJle : J b.val.1 ≤ J a.val.1 := (hpa.mul_le.mp hle).resolve_right
      (factorIdeal_not_le I (J a.val.1) hI (hS _ ha) (hJ _ ha) (hJI _ ha) b.val.2)
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hJle
    rw [hJ _ ha, hJ _ hb] at hdvd
    have hp : a.val.1 = b.val.1 := ((hS _ hb).eq_one_or_self_of_dvd _ hdvd).resolve_left
      (hS _ ha).ne_one
    have hn := congrArg Ideal.absNorm hab
    rw [hnorm, hnorm, ← hp] at hn
    have hu := Nat.eq_of_mul_eq_mul_left (hS _ ha).pos hn
    have hu' : a.val.2 = b.val.2 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos T) (by omega)
    apply Subtype.ext
    exact Sigma.ext hp (heq_of_eq hu')
  let g (a : ↥D) : {A : (Ideal (𝓞 K))⁰ // Ideal.absNorm (A : Ideal (𝓞 K)) ≤ X} :=
    ⟨⟨f a, hnonzero a⟩, hbounded a⟩
  let _ : Fintype {A : (Ideal (𝓞 K))⁰ // Ideal.absNorm (A : Ideal (𝓞 K)) ≤ X} :=
    (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) X).fintype
  have hcard := Nat.card_le_card_of_injective g (fun _ _ h =>
    hInjective (congrArg (fun A => (A.val : Ideal (𝓞 K))) h))
  rw [Nat.card_eq_fintype_card (α := ↥D), Fintype.card_coe] at hcard
  simpa only [D, Finset.card_sigma, Finset.card_range] using hcard

end OMA.ZhaoQuarterBound

end

section

namespace OMA.ZhaoQuarterBound
open NumberField
open scoped nonZeroDivisors

/-- The rational primes at which 10 has no cube root are unbounded. -/
theorem unbounded_noncube_primes (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : ZMod p, x^3 ≠ 10 := by
  classical
  by_contra! h
  obtain ⟨T,hT⟩ := CubicIdeals.exists_badCutoff
  let K := CubicIdeals.K
  let R := max B T
  have hsplit (p : ℕ) (hp : R < p ∧ p.Prime) :=
    hT hp.2 (lt_of_le_of_lt (le_max_right B T) hp.1)
      (h p (lt_of_le_of_lt (le_max_left B T) hp.1) hp.2)
  let I (p : ℕ) : Ideal (𝓞 K) := if hp : R < p ∧ p.Prime then (hsplit p hp).choose else ⊤
  have hI (p : ℕ) (hp : R < p ∧ p.Prime) : (I p).absNorm = p := by
    simpa only [I,dif_pos hp] using (hsplit p hp).choose_spec.2.1
  have hextra (p : ℕ) (hp : R < p ∧ p.Prime ∧ p%3=1) :
      ∃ J : Ideal (𝓞 K), J.IsMaximal ∧ J.absNorm = p ∧ J ≠ I p := by
    let hpp := And.intro hp.1 hp.2.1
    simpa only [I,dif_pos hpp] using (hsplit p hpp).choose_spec.2.2 hp.2.2
  let J (p : ℕ) : Ideal (𝓞 K) := if hp : R < p ∧ p.Prime ∧ p%3=1 then (hextra p hp).choose else ⊤
  apply impossible_extra_prime_count K R
  intro S hS X
  apply sum_div_factorial_le_card_ideals S I J (fun p hp => (hS p hp).1)
    (fun p hR hprime => hI p ⟨hR,hprime⟩)
  · intro p hp
    have he := hS p hp
    let hh := And.intro he.2.2 (And.intro he.1 he.2.1)
    simpa only [J,dif_pos hh] using (hextra p hh).choose_spec.2.1
  · intro p hp
    have he := hS p hp
    let hh := And.intro he.2.2 (And.intro he.1 he.2.1)
    simpa only [J,dif_pos hh] using (hextra p hh).choose_spec.2.2

end OMA.ZhaoQuarterBound

end

section

/- Fixed-length radix encodings and carry-free Zhao equations. -/

open scoped BigOperators

namespace OMA.ZhaoQuarterBound

/-- Encode a finite word with its least significant digit at index zero. -/
def radixEncode {r : ℕ} (q : ℕ) (x : Fin r → ℕ) : ℕ :=
  ∑ i, x i * q ^ i.val

private theorem radixEncode_succ {r : ℕ} (q : ℕ) (x : Fin (r + 1) → ℕ) :
    radixEncode q x = x 0 + q * radixEncode q (fun i : Fin r => x i.succ) := by
  simp only [radixEncode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- For a positive base, the radix encoding is injective on words whose digits lie below it. -/
theorem radixEncode_injOn {q r : ℕ} (hq : 0 < q) :
    Set.InjOn (radixEncode q) {x : Fin r → ℕ | ∀ i, x i < q} := by
  induction r with
  | zero =>
    intro x _ y _ _
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    intro x hx y hy hxy
    rw [radixEncode_succ, radixEncode_succ] at hxy
    have hhead : x 0 = y 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)]
        using congrArg (fun n : ℕ => n % q) hxy
    rw [hhead] at hxy
    have htail :
        radixEncode q (fun i : Fin r => x i.succ) = radixEncode q (fun i : Fin r => y i.succ) :=
      Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hxy)
    have ht := ih (fun i => hx i.succ) (fun i => hy i.succ) htail
    funext i
    exact Fin.cases hhead (fun j => congrFun ht j) i

/-- Radix encoding commutes with the weighted sum in a Zhao equation. -/
theorem radixEncode_weighted {r : ℕ} (q : ℕ) (x y z : Fin r → ℕ) :
    radixEncode q (fun i => x i + 2 * y i + 3 * z i) =
      radixEncode q x + 2 * radixEncode q y + 3 * radixEncode q z := by
  simp only [radixEncode, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If all weighted column sums lie below the base, a Zhao equation on the encoded
values holds exactly when it holds in every column. -/
theorem radixEncode_weighted_eq_iff {q r : ℕ} (hq : 0 < q) (x y z x' y' z' : Fin r → ℕ)
    (hleft : ∀ i, x i + 2 * y i + 3 * z i < q)
    (hright : ∀ i, x' i + 2 * y' i + 3 * z' i < q) :
    radixEncode q x + 2 * radixEncode q y + 3 * radixEncode q z =
      radixEncode q x' + 2 * radixEncode q y' + 3 * radixEncode q z' ↔
    ∀ i, x i + 2 * y i + 3 * z i = x' i + 2 * y' i + 3 * z' i := by
  rw [← radixEncode_weighted, ← radixEncode_weighted]
  constructor
  · intro h i
    exact congrFun (radixEncode_injOn hq hleft hright h) i
  · intro h
    exact congrArg (radixEncode q) (funext h)

end OMA.ZhaoQuarterBound

end

section

namespace OMA.ZhaoQuarterBound

def TripleMatch {α : Type*} (x y z X Y Z : α) : Prop :=
  (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)

end OMA.ZhaoQuarterBound

end

section

namespace OMA.ZhaoQuarterBound

open scoped BigOperators

/-- Every solution to `5x + y = 6z` in the alphabet is constant. -/
def FiveOneSixFree {R : Type*} [Semiring R] (A : Finset R) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 5 * x + y = 6 * z → x = y ∧ y = z

/-- Three points on one integer sphere satisfying `5a + b = 6c` coordinatewise coincide. -/
theorem sphere_weighted_constant {n L k : ℕ} {a b c : Fin n → ℕ}
    (ha : a ∈ Behrend.sphere n L k) (hb : b ∈ Behrend.sphere n L k)
    (hc : c ∈ Behrend.sphere n L k) (h : ∀ i, 5 * a i + b i = 6 * c i) :
    a = b ∧ b = c := by
  have hs {u : Fin n → ℕ} (hu : u ∈ Behrend.sphere n L k) : ∑ i, (u i : ℤ) ^ 2 = k := by
    exact_mod_cast (Finset.mem_filter.mp hu).2
  have hidentity (i : Fin n) :
      36 * (c i : ℤ) ^ 2 + 5 * ((a i : ℤ) - b i) ^ 2 =
        30 * (a i : ℤ) ^ 2 + 6 * (b i : ℤ) ^ 2 := by
    have hi : 5 * (a i : ℤ) + b i = 6 * (c i : ℤ) := by exact_mod_cast h i
    nlinarith only [congrArg (fun t : ℤ => t ^ 2) hi]
  have hsum : (∑ i, ((a i : ℤ) - b i) ^ 2) = 0 := by
    have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hidentity i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs ha, hs hb, hs hc] at heq
    omega
  have hab : a = b := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg ((a j : ℤ) - b j))).mp hsum i (Finset.mem_univ i)
    have hsub : (a i : ℤ) - b i = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hi)
    exact_mod_cast (sub_eq_zero.mp hsub)
  refine ⟨hab, funext fun i => ?_⟩
  have hi := h i
  rw [hab] at hi
  omega

end OMA.ZhaoQuarterBound

end

section

/- Carry-free integer encodings of four weighted moments over a finite-rank extension. -/

open scoped BigOperators

namespace OMA.ZhaoQuarterBound

variable {p r : ℕ} {K : Type*} [Semiring K] [Algebra (ZMod p) K]

private noncomputable def extensionDigits (b : Module.Basis (Fin r) (ZMod p) K) (t : K)
    (i : Fin (4 * r)) : ℕ :=
  let (j, k) := finProdFinEquiv.symm i
  (b.repr (t ^ (j.val + 1)) k).val

/-- Encode the basis coordinates of powers one through four in base `6 * p`, then add one. -/
noncomputable def extensionMomentEncode (b : Module.Basis (Fin r) (ZMod p) K) (t : K) : ℕ :=
  (radixEncode (6 * p) (extensionDigits b t)).succ

private theorem extensionDigits_lt [NeZero p] (b : Module.Basis (Fin r) (ZMod p) K) (t : K)
    (i : Fin (4 * r)) : extensionDigits b t i < p := by
  unfold extensionDigits
  split
  exact ZMod.val_lt _

/-- The first block of digits recovers all basis coordinates of the encoded input. -/
theorem extensionMomentEncode_injective [NeZero p] (b : Module.Basis (Fin r) (ZMod p) K) :
    Function.Injective (extensionMomentEncode b) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq : 0 < 6 * p := by omega
  have hd (t : K) (i : Fin (4 * r)) : extensionDigits b t i < 6 * p := by
    have := extensionDigits_lt b t i
    omega
  intro x y h
  have hxy : extensionDigits b x = extensionDigits b y :=
    radixEncode_injOn hq (hd x) (hd y) (Nat.succ.inj h)
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  apply ZMod.val_injective p
  simpa [extensionDigits] using congrFun hxy (finProdFinEquiv ((0 : Fin 4), k))

private theorem extensionMomentEncode_mem_Icc [NeZero p] (b : Module.Basis (Fin r) (ZMod p) K)
    (t : K) : extensionMomentEncode b t ∈ Finset.Icc 1 ((6 * p) ^ (4 * r)) := by
  let q := 6 * p
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq : 0 < q := by dsimp [q]; omega
  refine Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt ?_⟩
  change radixEncode q (extensionDigits b t) < q ^ (4 * r)
  have hsum : radixEncode q (extensionDigits b t) ≤ ∑ i : Fin (4 * r), q ^ i.val * (q - 1) := by
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.mul_comm (extensionDigits b t i)]
    apply Nat.mul_le_mul_left
    have := extensionDigits_lt b t i
    dsimp [q]
    omega
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => q ^ j),
    geom_sum_mul_of_one_le hq] at hsum
  exact hsum.trans_lt (Nat.sub_lt (pow_pos hq _) (by decide))

private theorem three_mul_expand {R : Type*} [Semiring R] (a : R) : 3 * a = a + (a + a) := by
  calc
    _ = (3 : ℕ) • a := by simpa only [Nat.cast_ofNat] using (nsmul_eq_mul 3 a).symm
    _ = _ := three_nsmul a

/-- Equality of encoded integer Zhao sums forces equality of the weighted field moments. -/
theorem moments_eq_of_extensionMomentEncode_eq [NeZero p] (b : Module.Basis (Fin r) (ZMod p) K)
    (x y z X Y Z : K)
    (heq : extensionMomentEncode b x + 2 * extensionMomentEncode b y + 3 * extensionMomentEncode b z =
      extensionMomentEncode b X + 2 * extensionMomentEncode b Y + 3 * extensionMomentEncode b Z)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) :
    x ^ j + 2 * y ^ j + 3 * z ^ j = X ^ j + 2 * Y ^ j + 3 * Z ^ j := by
  let q := 6 * p
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq : 0 < q := by dsimp [q]; omega
  let d := extensionDigits b
  have hcol (a c e : K) (i : Fin (4 * r)) : d a i + 2 * d c i + 3 * d e i < q := by
    have ha : d a i < p := extensionDigits_lt b a i
    have hc : d c i < p := extensionDigits_lt b c i
    have he : d e i < p := extensionDigits_lt b e i
    dsimp [q]
    omega
  have hraw : radixEncode q (d x) + 2 * radixEncode q (d y) + 3 * radixEncode q (d z) =
      radixEncode q (d X) + 2 * radixEncode q (d Y) + 3 * radixEncode q (d Z) := by
    change (radixEncode q (d x)).succ + 2 * (radixEncode q (d y)).succ +
        3 * (radixEncode q (d z)).succ =
      (radixEncode q (d X)).succ + 2 * (radixEncode q (d Y)).succ +
        3 * (radixEncode q (d Z)).succ at heq
    simp only [Nat.succ_eq_add_one] at heq
    omega
  have hcoordinates := (radixEncode_weighted_eq_iff hq (d x) (d y) (d z) (d X) (d Y) (d Z)
    (hcol x y z) (hcol X Y Z)).mp hraw
  let i : Fin 4 := ⟨j - 1, by omega⟩
  have hi : i.val + 1 = j := by
    change j - 1 + 1 = j
    omega
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  have hcoord := hcoordinates (finProdFinEquiv (i, k))
  have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hcoord
  simp only [d, extensionDigits, Equiv.symm_apply_apply, hi, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, ZMod.natCast_zmod_val] at hcast
  simpa only [two_mul, three_mul_expand, map_add, Finsupp.add_apply] using hcast

/-- Four-moment rigidity gives a Zhao-solution-free set in `[1, (6 * p)^(4 * r)]`
with the same cardinality as the extension-field alphabet. -/
theorem card_le_g_of_extension_moments [NeZero p] (b : Module.Basis (Fin r) (ZMod p) K)
    (B : Finset K)
    (hclass : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ X ∈ B, ∀ Y ∈ B, ∀ Z ∈ B,
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        x ^ j + 2 * y ^ j + 3 * z ^ j = X ^ j + 2 * Y ^ j + 3 * Z ^ j) →
      TripleMatch x y z X Y Z) :
    B.card ≤ Green16.g ((6 * p) ^ (4 * r)) := by
  let A := B.image (extensionMomentEncode b)
  have hsub : A ⊆ Finset.Icc 1 ((6 * p) ^ (4 * r)) := by
    intro a ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    exact extensionMomentEncode_mem_Icc b t
  have hfree : Green16.ZhaoSolutionFree A := by
    intro a ha c hc e he f hf g hg s hs heq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hs
    have hmatch := hclass x hx y hy z hz X hX Y hY Z hZ
      (moments_eq_of_extensionMomentEncode_eq b x y z X Y Z heq)
    rcases hmatch with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · intro a
      rfl
    · intro a
      by_cases hx : extensionMomentEncode b x = a <;>
        by_cases hz : extensionMomentEncode b z = a <;>
        simp [hx, hz]
  have hcard : A.card = B.card := Finset.card_image_of_injective B (extensionMomentEncode_injective b)
  rw [← hcard]
  exact le_csSup (s := {k : ℕ | ∃ S : Finset ℕ,
    S ⊆ Finset.Icc 1 ((6 * p) ^ (4 * r)) ∧ Green16.ZhaoSolutionFree S ∧ S.card = k})
    ⟨(Finset.Icc 1 ((6 * p) ^ (4 * r))).card, by
      rintro _ ⟨S, hS, _, rfl⟩
      exact Finset.card_le_card hS⟩
    ⟨A, hsub, hfree, rfl⟩

end OMA.ZhaoQuarterBound

end

section

/-
# Behrend alphabets in finite extensions

The coordinates in a basis over `ZMod p` hold the digits of a sphere point.
The weighted equation lifts to an integer equation in each coordinate.
-/

namespace OMA.ZhaoQuarterBound

/-- Read the digits of a word as coordinates in a basis over `ZMod p`. -/
noncomputable def extensionSphereWord {p r : ℕ} {K : Type*} [Semiring K] [Module (ZMod p) K]
    (basis : Module.Basis (Fin r) (ZMod p) K) (a : Fin r → ℕ) : K :=
  basis.equivFun.symm (fun i => (a i : ZMod p))

/-- Map a single Behrend sphere to the ambient semiring using the given basis. -/
noncomputable def extensionSphereAlphabet {p r : ℕ} {K : Type*}
    [Semiring K] [Module (ZMod p) K] (basis : Module.Basis (Fin r) (ZMod p) K)
    (L k : ℕ) : Finset K := by
  classical
  exact (Behrend.sphere r L k).image (extensionSphereWord basis)

/-- Each point on the sphere gives a distinct alphabet element if the digits fit in `ZMod p`. -/
theorem card_extensionSphereAlphabet {p r L k : ℕ} {K : Type*}
    [Semiring K] [Module (ZMod p) K] (basis : Module.Basis (Fin r) (ZMod p) K)
    (hfit : L ≤ p) : (extensionSphereAlphabet basis L k).card = (Behrend.sphere r L k).card := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hcast := basis.equivFun.symm.injective hab
  funext i
  have hai := Behrend.mem_box.mp (Behrend.sphere_subset_box ha) i
  have hbi := Behrend.mem_box.mp (Behrend.sphere_subset_box hb) i
  exact ((ZMod.natCast_eq_natCast_iff (a i) (b i) p).mp (congrFun hcast i)).eq_of_lt_of_lt
    (hai.trans_le hfit) (hbi.trans_le hfit)

/-- When weighted digit sums fit in `ZMod p`, every solution in the alphabet is constant. -/
theorem fiveOneSixFree_extensionSphereAlphabet {p r L k : ℕ} {K : Type*}
    [Semiring K] [Module (ZMod p) K] (basis : Module.Basis (Fin r) (ZMod p) K)
    (hfit : 6 * L ≤ p) : FiveOneSixFree (extensionSphereAlphabet basis L k) := by
  classical
  intro x hx y hy z hz h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  have hsmul : 5 • extensionSphereWord basis a + extensionSphereWord basis b =
      6 • extensionSphereWord basis c := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h
  have hcoords := congrArg basis.equivFun hsmul
  simp only [extensionSphereWord, map_add, map_nsmul, LinearEquiv.apply_symm_apply] at hcoords
  have hint (i : Fin r) : 5 * a i + b i = 6 * c i := by
    have hi := congrFun hcoords i
    change 5 • (a i : ZMod p) + (b i : ZMod p) = 6 • (c i : ZMod p) at hi
    have hcast : ((5 * a i + b i : ℕ) : ZMod p) = ((6 * c i : ℕ) : ZMod p) := by
      push_cast
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hi
    have hai := Behrend.mem_box.mp (Behrend.sphere_subset_box ha) i
    have hbi := Behrend.mem_box.mp (Behrend.sphere_subset_box hb) i
    have hci := Behrend.mem_box.mp (Behrend.sphere_subset_box hc) i
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp hcast).eq_of_lt_of_lt (by omega) (by omega)
  obtain ⟨hab, hbc⟩ := sphere_weighted_constant ha hb hc hint
  exact ⟨congrArg (extensionSphereWord basis) hab, congrArg (extensionSphereWord basis) hbc⟩

/-- A rank-`r` basis over `ZMod p` gives a weighted-equation-free alphabet of size at
least `L ^ r / (r * (L - 1) ^ 2 + 1)` whenever `6 * L ≤ p`. -/
theorem exists_fiveOneSixFree_extensionSphere {p r L : ℕ} {K : Type*}
    [Semiring K] [Module (ZMod p) K] (basis : Module.Basis (Fin r) (ZMod p) K)
    (hfit : 6 * L ≤ p) :
    ∃ A : Finset K, FiveOneSixFree A ∧ L ^ r ≤ (r * (L - 1) ^ 2 + 1) * A.card := by
  obtain ⟨k, _, hk⟩ := Behrend.exists_large_sphere_aux r L
  refine ⟨extensionSphereAlphabet basis L k, fiveOneSixFree_extensionSphereAlphabet basis hfit, ?_⟩
  rw [card_extensionSphereAlphabet basis (by omega)]
  have hdenom : 0 < ((r * (L - 1) ^ 2 : ℕ) : ℝ) + 1 := by positivity
  have hcard := (div_le_iff₀ hdenom).mp hk
  rw [mul_comm] at hcard
  exact_mod_cast hcard

end OMA.ZhaoQuarterBound

end

section

namespace OMA.ZhaoQuarterBound

private def moment {K : Type*} [Field K] (j : ℕ) (m d : K) : K :=
  (m+2*d)^j + 2*(m-d)^j + 3*(-m)^j

private theorem centered {K : Type*} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (hn : ∀ t : K, t^3 ≠ 10) {m d M D : K}
    (hs : ∀ j ∈ Finset.Icc 2 4, moment j m d = moment j M D) :
    (m=M ∧ d=D) ∨ (d=0 ∧ D=0 ∧ m= -M) ∨ (M= -m ∧ D= -d ∧ 3*m= -d) := by
  have h6 : (6:K) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  have h12 : (12:K) ≠ 0 := by convert mul_ne_zero h2 h6 using 1; norm_num
  have h48 : (48:K) ≠ 0 := by convert mul_ne_zero (mul_ne_zero h2 h2) h12 using 1; norm_num
  have hq := hs 2 (by decide); have hc := hs 3 (by decide); have hf := hs 4 (by decide)
  unfold moment at hq hc hf
  have hsum : m^2+d^2=M^2+D^2 := by apply mul_left_cancel₀ h6; linear_combination hq
  by_cases same : d=D
  · subst D
    have mm : (m-M)*(m+M)=0 := by linear_combination hsum
    rcases mul_eq_zero.mp mm with mm|mm
    · exact Or.inl ⟨sub_eq_zero.mp mm,rfl⟩
    · have hd : (6:K)*(3:K)*(m-M)*d^2=0 := by linear_combination hc
      rcases mul_eq_zero.mp hd with h|h
      · have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h6 h3)
        exact Or.inl ⟨sub_eq_zero.mp this,rfl⟩
      · have hd0 : d=0 := by by_contra hnz; exact pow_ne_zero 2 hnz h
        exact Or.inr (Or.inl ⟨hd0,hd0,eq_neg_of_add_eq_zero_left mm⟩)
  let s := (d-D)/2
  have hs0 : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr same) h2
  let k := (m+M)/(2*s)
  let e := (m-M)/(2*s)
  let h := (d+D)/(2*s)
  have hm : m = s*(k+e) := by dsimp [k,e]; field_simp; ring
  have hM : M = s*(k-e) := by dsimp [k,e]; field_simp; ring
  have hd : d = s*(h+1) := by dsimp [h,s]; field_simp; ring
  have hD : D = s*(h-1) := by dsimp [h,s]; field_simp; ring
  rw [hm,hM,hd,hD] at hsum hc hf
  have hh : h= -k*e := by
    apply eq_of_sub_eq_zero
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hs0))
    linear_combination hsum
  rw [hh] at hc hf
  have ha : 3*e*(e-1)*(e+2)*k^2+3*e+1=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h12 (pow_ne_zero 3 hs0)); linear_combination hc
  by_cases hk : k=0
  · right; right
    rw [hk] at ha hh hm hM
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at ha
    constructor
    · linear_combination hM + hm
    constructor
    · linear_combination hD + hd + 2*s*hh
    · linear_combination 3*hm + hd + s*ha + s*hh
  · exfalso
    have hb : e*(e-1)^2*(e+2)*k^2+(e+1)^2*(2*e-1)=0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h48 hk) (pow_ne_zero 4 hs0))
      linear_combination -hf
    apply hn (3*e+1)
    apply mul_left_cancel₀ h2
    linear_combination 27*hb - 9*(e-1)*ha

/-- Four moments suffice on a weighted-progression-free alphabet if ten is a noncube. -/
theorem four_moment_rigidity {K : Type*} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (hn : ∀ t : K, t^3 ≠ 10) (S : Set K)
    (avoid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 5*a+b=6*c → a=b)
    {x y z X Y Z : K} (hx : x∈S) (hY : Y∈S) (hZ : Z∈S)
    (he : ∀ j ∈ Finset.Icc 1 4, x^j+2*y^j+3*z^j=X^j+2*Y^j+3*Z^j) :
    TripleMatch x y z X Y Z := by
  have h6 : (6:K) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  have h1 := he 1 (by decide); simp only [pow_one] at h1
  let t := (x+2*y+3*z)/6
  let m := t-z
  let M := t-Z
  let d := (x-y)/3
  let D := (X-Y)/3
  have ht : 6*t=x+2*y+3*z := by dsimp [t]; field_simp
  have hd : 3*d=x-y := by dsimp [d]; field_simp
  have hD : 3*D=X-Y := by dsimp [D]; field_simp
  have hmx : m+2*d=x-t := by dsimp [m]; apply mul_left_cancel₀ h3; linear_combination ht+2*hd
  have hmy : m-d=y-t := by dsimp [m]; apply mul_left_cancel₀ h3; linear_combination ht-hd
  have hmX : M+2*D=X-t := by dsimp [M]; apply mul_left_cancel₀ h3; linear_combination ht+2*hD+h1
  have hmY : M-D=Y-t := by dsimp [M]; apply mul_left_cancel₀ h3; linear_combination ht-hD+h1
  have hmz : -m=z-t := by dsimp [m]; ring
  have hmZ : -M=Z-t := by dsimp [M]; ring
  have hc : ∀ j ∈ Finset.Icc 2 4, moment j m d=moment j M D := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [moment,hmx,hmy,hmX,hmY,hmz,hmZ]
    have hs := he 2 (by decide); have hu := he 3 (by decide); have hv := he 4 (by decide)
    obtain ⟨_,_⟩ := hj
    interval_cases j
    · linear_combination hs-2*t*h1
    · linear_combination hu-3*t*hs+3*t^2*h1
    · linear_combination hv-4*t*hu+6*t^2*hs-4*t^3*h1
  rcases centered h2 h3 hn hc with ⟨h,k⟩ | ⟨k,l,h⟩ | ⟨h,k,l⟩
  · exact Or.inl ⟨by linear_combination hmX-hmx+h+2*k,by linear_combination hmY-hmy+h-k,
      by linear_combination hmZ-hmz-h⟩
  · exact Or.inr ⟨by linear_combination hmy-hmx+3*k,by linear_combination hmY-hmX+3*l,
      by linear_combination hmZ-hmx+h+2*k,by linear_combination hmX-hmz-h-2*l⟩
  · have ha := avoid x hx Z hZ Y hY (by linear_combination -5*hmx-hmZ+6*hmY-7*h+6*k+4*l)
    have hz : m=0 := by apply mul_left_cancel₀ h6; linear_combination -ha-hmx+hmZ+h+2*l
    exact Or.inl ⟨by linear_combination hmX-hmx-h-2*k+4*l-10*hz,
      by linear_combination hmY-hmy-h+k-2*l+8*hz,by linear_combination hmZ-hmz+h-2*hz⟩


end OMA.ZhaoQuarterBound

end

section

/- A field norm preserves the obstruction to extracting a cube root in degree `3n+1`. -/
namespace OMA.ZhaoQuarterBound

theorem noncube_extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {n : ℕ} (hr : Module.finrank F K = 3*n+1)
    {a : F} (hn : ∀ x : F, x^3 ≠ a) : ∀ y : K, y^3 ≠ algebraMap F K a := by
  intro y he
  have ha : a ≠ 0 := fun h => hn 0 (by simp [h])
  have hN := congrArg (Algebra.norm F) he
  rw [map_pow,Algebra.norm_algebraMap,hr,pow_succ a (3*n),pow_mul a 3 n] at hN
  apply hn (Algebra.norm F y / a^n)
  rw [div_pow,hN,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ha))]
  ring

end OMA.ZhaoQuarterBound

end

section

/- The degree `3n+1` tower gives an unconditional construction at geometric scales. -/
namespace OMA.ZhaoQuarterBound

theorem tower_growth_of_noncube {p L : ℕ} (hp : p.Prime) (hp10 : 10 < p)
    (hnc : ∀ t : ZMod p, t^3 ≠ 10) (hfit : 6*L ≤ p) (n : ℕ) :
    L^(3*n+1) ≤ ((3*n+1)*L^2+1)*Green16.g ((6*p)^(4*(3*n+1))) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let r := 3*n+1
  let K := GaloisField p r
  have hdim : Module.finrank (ZMod p) K = r := GaloisField.finrank p (by dsimp [r]; omega)
  let b := Module.finBasisOfFinrankEq (ZMod p) K hdim
  have hcast (i : ℕ) (hi : 0 < i) (hip : i < p) : (i:ZMod p) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hi hip ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hKcast (i : ℕ) (hi : 0 < i) (hip : i < p) : (i:K) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap (ZMod p) K)).mpr (hcast i hi hip)
  have hn : ∀ t : K, t^3 ≠ 10 := by
    simpa only [map_ofNat] using noncube_extension (K := K) hdim hnc
  obtain ⟨A,hA,hcard⟩ := exists_fiveOneSixFree_extensionSphere b hfit
  have henc : A.card ≤ Green16.g ((6*p)^(4*r)) := by
    apply card_le_g_of_extension_moments b
    intro x hx y _ z _ X _ Y hY Z hZ he
    exact four_moment_rigidity (hKcast 2 (by decide) (by omega)) (hKcast 3 (by decide) (by omega))
      hn (A:Set K) (fun a ha v hv c hc h => (hA a ha v hv c hc h).1) hx hY hZ
      (fun j hj => he j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  exact hcard.trans (Nat.mul_le_mul (by gcongr; exact Nat.sub_le _ _) henc)

end OMA.ZhaoQuarterBound

end

section

/- Growth at the scales of a fixed-prime tower gives a near-quarter bound at all large scales. -/

open Filter Topology

namespace OMA.ZhaoQuarterBound

private theorem g_mono_quarter_tower : Monotone Green16.g := by
  intro n m hnm
  let sizes (k : ℕ) := {a : ℕ | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 k ∧ Green16.ZhaoSolutionFree A ∧ A.card = a}
  change sSup (sizes n) ≤ sSup (sizes m)
  apply csSup_le_csSup
  · refine ⟨(Finset.Icc 1 m).card, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    exact Finset.card_le_card hA
  · exact ⟨0, ∅, Finset.empty_subset _, by simp [Green16.ZhaoSolutionFree], rfl⟩
  · rintro _ ⟨A, hA, hfree, rfl⟩
    exact ⟨A, hA.trans (Finset.Icc_subset_Icc_right hnm), hfree, rfl⟩

private theorem eventually_absorb_tower_loss {b L : ℝ} (hb : 0 ≤ b) (hgap : b < L) :
    ∀ᶠ r : ℕ in atTop, b ^ (r + 3) * ((r : ℝ) * L ^ 2 + 1) ≤ L ^ r := by
  have hL : 0 < L := hb.trans_lt hgap
  let C := b ^ 3 * (L ^ 2 + 1)
  have hlim : Tendsto (fun r : ℕ => C * ((r : ℝ) * (b / L) ^ r)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hb hL.le) ((div_lt_one hL).2 hgap))
  have hsmall := hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with r hr hr1
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hpoly : (r : ℝ) * L ^ 2 + 1 ≤ (r : ℝ) * (L ^ 2 + 1) := by
    rw [mul_add, mul_one]
    exact add_le_add_right hr1' _
  apply (div_le_one (pow_pos hL r)).1
  calc
    b ^ (r + 3) * ((r : ℝ) * L ^ 2 + 1) / L ^ r
      ≤ b ^ (r + 3) * ((r : ℝ) * (L ^ 2 + 1)) / L ^ r := by gcongr
    _ = C * ((r : ℝ) * (b / L) ^ r) := by simp only [C, pow_add, div_pow]; ring
    _ ≤ 1 := hr.le

/-- A fixed tower whose exponential growth exceeds the target power yields the bound eventually. -/
theorem rpow_bound_of_fixed_scale_growth {f : ℕ → ℕ} (hf : Monotone f) {q L : ℕ} {a : ℝ}
    (hq : 2 ≤ q) (ha : 0 ≤ a) (hgap : (q : ℝ) ^ (4 * a) < (L : ℝ))
    (hgrowth : ∀ n : ℕ, L ^ (3 * n + 1) ≤
      ((3 * n + 1) * L ^ 2 + 1) * f (q ^ (4 * (3 * n + 1)))) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ a ≤ (f N : ℝ) := by
  let b := (q : ℝ) ^ (4 * a)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_absorb_tower_loss (Real.rpow_nonneg (Nat.cast_nonneg q) _) hgap)
  let scale (n : ℕ) := q ^ (4 * (3 * n + 1))
  have hscale : Monotone scale := by
    intro i j hij
    exact pow_le_pow_right' (show 1 ≤ q by omega) (by omega)
  refine eventually_atTop.mpr ⟨scale R, fun N hN => ?_⟩
  have hex : ∃ m, N < scale m := by
    refine ⟨N, N.lt_two_pow_self.trans_le ?_⟩
    exact (Nat.pow_le_pow_left hq N).trans (pow_le_pow_right' (show 1 ≤ q by omega) (by omega))
  let m := Nat.find hex
  have hm : N < scale m := Nat.find_spec hex
  have hRm : R < m := by
    by_contra! h
    exact hm.not_ge ((hscale h).trans hN)
  let n := m - 1
  have hn : n + 1 = m := by dsimp [n]; omega
  let r := 3 * n + 1
  have hRn : R ≤ r := by dsimp [r]; omega
  have hlow : scale n ≤ N := le_of_not_gt (Nat.find_min hex (by omega : n < m))
  have hhigh : (N : ℝ) ≤ (q : ℝ) ^ (4 * (r + 3)) := by
    have h : N ≤ scale (n + 1) := by rw [hn]; exact hm.le
    have hdegrees : 3 * (n + 1) + 1 = r + 3 := by dsimp [r]; omega
    exact_mod_cast (show N ≤ q ^ (4 * (r + 3)) by simpa only [scale, hdegrees] using h)
  have hpower : ((q : ℝ) ^ (4 * (r + 3) : ℕ)) ^ a = b ^ (r + 3) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), ← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    congr 1
    push_cast
    ring
  let loss := (r : ℝ) * (L : ℝ) ^ 2 + 1
  have hloss : 0 < loss := by dsimp [loss]; positivity
  have hg : (L : ℝ) ^ r ≤ loss * (f N : ℝ) := by
    dsimp only [loss]
    exact_mod_cast (show L ^ r ≤ (r * L ^ 2 + 1) * f N from
      (hgrowth n).trans (Nat.mul_le_mul_left _ (hf hlow)))
  refine le_of_mul_le_mul_right ?_ hloss
  calc
    (N : ℝ) ^ a * loss ≤ b ^ (r + 3) * loss :=
      mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (Nat.cast_nonneg N) hhigh ha).trans_eq hpower)
        hloss.le
    _ ≤ (L : ℝ) ^ r := hR r hRn
    _ ≤ (f N : ℝ) * loss := by simpa only [mul_comm (f N : ℝ)] using hg

/-- Arbitrarily large primes where `10` is a noncube give near-quarter growth for `Green16.g`. -/
theorem quarter_bound_of_noncube_primes
    (hprime : ∀ T : ℕ, ∃ p : ℕ, T < p ∧ p.Prime ∧ ∀ t : ZMod p, t ^ 3 ≠ 10) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 4 - ε) ≤ (Green16.g N : ℝ) := by
  intro ε hε
  let δ : ℝ := min ε (1 / 8)
  let a : ℝ := 1 / 4 - δ
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have ha : 0 ≤ a := by
    have hδle : δ ≤ 1 / 8 := min_le_right _ _
    dsimp [a]
    linarith
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (show 0 < 4 * δ by positivity)) 73
  obtain ⟨T, hT⟩ := exists_nat_ge M
  obtain ⟨p, hpT, hp, hnc⟩ := hprime (max 12 T)
  have hp12 : 12 ≤ p := (le_max_left 12 T).trans hpT.le
  let q := 6 * p
  let L := p / 6
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hfit : 6 * L ≤ p := by dsimp [L]; omega
  have hpL : p ≤ 12 * L := by dsimp [L]; omega
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqT : T ≤ q := by
    have hTp := (le_max_right 12 T).trans hpT.le
    dsimp [q]
    omega
  have hqpow : (73 : ℝ) ≤ (q : ℝ) ^ (4 * δ) := hM _ (hT.trans (by exact_mod_cast hqT))
  have hgap : (q : ℝ) ^ (4 * a) < (L : ℝ) := by
    rw [show 4 * a = 1 - 4 * δ by dsimp [a]; ring, Real.rpow_sub hqpos, Real.rpow_one]
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos hqpos _)).2
    calc
      (q : ℝ) ≤ 72 * (L : ℝ) := by exact_mod_cast (show q ≤ 72 * L by dsimp [q]; omega)
      _ < 73 * (L : ℝ) := by linarith
      _ ≤ (L : ℝ) * (q : ℝ) ^ (4 * δ) := by
        simpa only [mul_comm (L : ℝ) 73] using mul_le_mul_of_nonneg_left hqpow hLpos.le
  have hgrowth := tower_growth_of_noncube hp (show 10 < p by omega) hnc hfit
  filter_upwards [rpow_bound_of_fixed_scale_growth g_mono_quarter_tower hq ha hgap hgrowth,
    eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hδε : δ ≤ ε := min_le_left _ _
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (show 1 / 4 - ε ≤ a by
    dsimp [a]; linarith)).trans hN

end OMA.ZhaoQuarterBound

end

section

/- Combine infinitude of noncube primes with the four-moment construction. -/

namespace OMA.ZhaoQuarterBound
open Filter

/-- Four-moment alphabets over finite-field towers yield the near-quarter bound at every scale. -/
theorem quarter_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1/4 - ε) ≤ (Green16.g N : ℝ) :=
  quarter_bound_of_noncube_primes unbounded_noncube_primes ε hε

end OMA.ZhaoQuarterBound

end

theorem OMA.solution : OMA.R_Green16_zhao_question_R1_H2_R2.H1 :=
  OMA.ZhaoQuarterBound.quarter_lower_bound
