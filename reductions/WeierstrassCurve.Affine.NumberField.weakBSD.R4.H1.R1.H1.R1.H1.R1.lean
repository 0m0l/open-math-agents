import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of CM Hasse-Weil meromorphic continuation (j in {0, 1728}) over degree-1 number fields

Reduces meromorphic continuation of the Hasse-Weil L-series for CM elliptic curves (`j = 0` or
`j = 1728`) over any degree-1 number field `K` to modularity in q-expansion coefficient form for
the two CM short Weierstrass families over `ℤ`:
- `H1`: Eisenstein CM family `y² = x³ + B` (`j = 0`, `B ≠ 0`),
- `H2`: Gaussian CM family `y² = x³ + A x` (`j = 1728`, `A ≠ 0`).

The reduction proves field descent `K ≃+* ℚ`, short integral model transport, local good-reduction
Euler factor matching, L-series summability on `Re s > 3/2`, and meromorphic continuation from any
associated weight-2 cusp form on `Γ₀(N)`.
-/

noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.lean (via LTS Wiki)

namespace LaplaceCMBridge
open Filter Topology

private def BridgeGoodRed : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ),
    C • (E : WeierstrassCurve ℚ) = W.map (Int.castRingHom ℚ) →
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ →
      E.LFunction p = (p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
        ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
          E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k)

private def BridgeSummable : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- A sequence with a recurrence of order two is the coefficient sequence of the inverse of a quadratic polynomial. -/
theorem local_series_mul (x : ℕ → ℂ) (t c z : ℂ) (h0 : x 0 = 1) (h1 : x 1 = t)
    (hrec : ∀ k, x (k + 2) = t * x (k + 1) - c * x k)
    (hs : Summable fun k ↦ x k * z ^ k) :
    (∑' k, x k * z ^ k) * (1 - t * z + c * z ^ 2) = 1 := by
  have hS : HasSum (fun k ↦ x k * z ^ k) (∑' k, x k * z ^ k) := hs.hasSum
  generalize (∑' k, x k * z ^ k) = S at hS ⊢
  -- the series without its first term
  have hA : HasSum (fun k ↦ x (k + 1) * z ^ (k + 1)) (S - x 0 * z ^ 0) := by
    have h := (hasSum_nat_add_iff' (f := fun k ↦ x k * z ^ k) 1).mpr hS
    rw [Finset.sum_range_one] at h
    exact h
  -- the series without its first two terms
  have hB : HasSum (fun k ↦ x (k + 2) * z ^ (k + 2)) (S - (x 0 * z ^ 0 + x 1 * z ^ 1)) := by
    have h := (hasSum_nat_add_iff' (f := fun k ↦ x k * z ^ k) 2).mpr hS
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h
  -- the same series, computed with the recurrence
  have hC : HasSum (fun k ↦ x (k + 2) * z ^ (k + 2))
      (t * z * (S - x 0 * z ^ 0) - c * z ^ 2 * S) := by
    have h := (hA.mul_left (t * z)).sub (hS.mul_left (c * z ^ 2))
    refine h.congr_fun fun k ↦ ?_
    rw [hrec k]
    ring
  have hEq : S - (x 0 * z ^ 0 + x 1 * z ^ 1) = t * z * (S - x 0 * z ^ 0) - c * z ^ 2 * S :=
    hB.unique hC
  rw [h0, h1] at hEq
  linear_combination hEq

/-- The term of a Dirichlet series at a power of a prime, as a power of p ^ (-s). -/
theorem LSeries_term_prime_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) (k : ℕ) :
    LSeries.term a s (p ^ k) = a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero k hp.ne_zero), div_eq_mul_inv, Nat.cast_pow,
    Complex.cpow_neg, inv_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- The local factor at a prime as a power series in z = p ^ (-s). -/
theorem tsum_term_prime_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (∑' k : ℕ, LSeries.term a s (p ^ k)) = ∑' k : ℕ, a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k :=
  tsum_congr fun k ↦ LSeries_term_prime_pow a hp s k

/-- Summability of the local factor from summability of the Dirichlet series. -/
theorem summable_term_prime_pow {a : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable a s) {p : ℕ} (hp : p.Prime) :
    Summable fun k : ℕ ↦ a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  have h : Summable fun k : ℕ ↦ LSeries.term a s (p ^ k) :=
    Summable.comp_injective hs (Nat.pow_right_injective hp.two_le)
  exact h.congr fun k ↦ LSeries_term_prime_pow a hp s k

/-- The terms of a Dirichlet series with multiplicative coefficients are multiplicative. -/
theorem LSeries_term_mul_of_coprime {a : ℕ → ℂ}
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) (s : ℂ) {m n : ℕ}
    (h : m.Coprime n) :
    LSeries.term a s (m * n) = LSeries.term a s m * LSeries.term a s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, LSeries.term_zero, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, LSeries.term_zero, mul_zero]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, ha m n h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    mul_div_mul_comm]

/-- The Euler product of a Dirichlet series with multiplicative coefficients, as a product over all natural numbers: the factor is the local factor at a prime and 1 elsewhere. -/
theorem LSeries_hasProd_mulIndicator_of_coprime {a : ℕ → ℂ} (ha1 : a 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    {s : ℂ} (hsa : LSeriesSummable a s) :
    HasProd (Set.mulIndicator {p : ℕ | Nat.Prime p} fun p ↦ ∑' e : ℕ, LSeries.term a s (p ^ e))
      (LSeries a s) := by
  have h1 : LSeries.term a s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, ha1, Nat.cast_one, Complex.one_cpow, div_one]
  exact EulerProduct.eulerProduct_hasProd_mulIndicator h1
    (fun {m n} h ↦ LSeries_term_mul_of_coprime ha s h) (Summable.norm hsa) (LSeries.term_zero a s)

/-- Two multiplicative sequences that agree on the powers of every prime outside a finite set have Dirichlet series that differ by the local factors at that set. -/
theorem LSeries_mul_prod_local {a b : ℕ → ℂ} (S : Finset ℕ)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hab : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ, a (p ^ k) = b (p ^ k))
    {s : ℂ} (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    LSeries a s * ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term b s (p ^ k) =
      LSeries b s * ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term a s (p ^ k) := by
  -- the two Euler products, as products over all natural numbers of indicator families
  have hPa := LSeries_hasProd_mulIndicator_of_coprime ha1 ha hsa
  have hPb := LSeries_hasProd_mulIndicator_of_coprime hb1 hb hsb
  generalize hFa : (Set.mulIndicator {p : ℕ | Nat.Prime p}
    fun p ↦ ∑' e : ℕ, LSeries.term a s (p ^ e)) = Fa at hPa
  generalize hFb : (Set.mulIndicator {p : ℕ | Nat.Prime p}
    fun p ↦ ∑' e : ℕ, LSeries.term b s (p ^ e)) = Fb at hPb
  -- the indicator families give back the local factors at the primes of S
  have hTa : ∏ p ∈ S.filter Nat.Prime, Fa p =
      ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term a s (p ^ k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← hFa]
    exact Set.mulIndicator_of_mem (Finset.mem_filter.mp hp).2 _
  have hTb : ∏ p ∈ S.filter Nat.Prime, Fb p =
      ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term b s (p ^ k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← hFb]
    exact Set.mulIndicator_of_mem (Finset.mem_filter.mp hp).2 _
  -- away from the primes of S the two indicator families agree
  have hoff : ∀ p : ℕ, p ∉ S.filter Nat.Prime → Fa p = Fb p := by
    intro p hp
    rw [← hFa, ← hFb]
    by_cases hpp : Nat.Prime p
    · have hpS : p ∉ S := fun h ↦ hp (Finset.mem_filter.mpr ⟨h, hpp⟩)
      rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | Nat.Prime p} from hpp),
        Set.mulIndicator_of_mem (show p ∈ {p : ℕ | Nat.Prime p} from hpp)]
      refine tsum_congr fun k ↦ ?_
      rw [LSeries.term_def, LSeries.term_def, hab p hpp hpS k]
    · rw [Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | Nat.Prime p} from hpp),
        Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | Nat.Prime p} from hpp)]
  rw [← hTa, ← hTb]
  -- the identity holds for every finite product that contains the primes of S
  have key : ∀ U : Finset ℕ, S.filter Nat.Prime ⊆ U →
      (∏ p ∈ U, Fa p) * ∏ p ∈ S.filter Nat.Prime, Fb p =
        (∏ p ∈ U, Fb p) * ∏ p ∈ S.filter Nat.Prime, Fa p := by
    intro U hU
    have hsd : ∏ p ∈ U \ S.filter Nat.Prime, Fa p = ∏ p ∈ U \ S.filter Nat.Prime, Fb p :=
      Finset.prod_congr rfl fun p hp ↦ hoff p (Finset.mem_sdiff.mp hp).2
    rw [← Finset.prod_sdiff (f := Fa) hU, ← Finset.prod_sdiff (f := Fb) hU, hsd]
    exact mul_right_comm _ _ _
  -- pass to the limit along the finite sets of natural numbers; no division is needed
  have h1 : Filter.Tendsto
      (fun U : Finset ℕ ↦ (∏ p ∈ U, Fa p) * ∏ p ∈ S.filter Nat.Prime, Fb p)
      Filter.atTop (nhds (LSeries a s * ∏ p ∈ S.filter Nat.Prime, Fb p)) :=
    Filter.Tendsto.mul_const _ hPa
  have h2 : Filter.Tendsto
      (fun U : Finset ℕ ↦ (∏ p ∈ U, Fb p) * ∏ p ∈ S.filter Nat.Prime, Fa p)
      Filter.atTop (nhds (LSeries b s * ∏ p ∈ S.filter Nat.Prime, Fa p)) :=
    Filter.Tendsto.mul_const _ hPb
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Filter.eventually_ge_atTop (S.filter Nat.Prime)] with U hU
  exact key U hU

section PrimePowers

/- ### Prime power coefficients of the L-function

The lemmas of this section are copied without change from `hecke.lean` (namespace `OMAHecke`). -/

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end PrimePowers

section LocalFactor

/- ### The local factor at a prime -/

/-- A Weierstrass curve over a finite ring has finitely many points: a point is determined by its
coordinates, the point at infinity being sent to `none`. -/
theorem finite_affinePoint {k : Type*} [CommRing k] [Finite k] (W : WeierstrassCurve.Affine k) :
    Finite W.Point := by
  refine Finite.of_injective (fun P : W.Point ↦ (match P with
    | .zero => none
    | .some x y _ => some (x, y) : Option (k × k))) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simp at hPQ
  · simp at hPQ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

/-- The number of points of a Weierstrass curve over a finite ring is positive: there is the
point at infinity. -/
theorem card_affinePoint_pos {k : Type*} [CommRing k] [Finite k]
    (W : WeierstrassCurve.Affine k) : 0 < Nat.card W.Point := by
  have hfin : Finite W.Point := finite_affinePoint W
  have hne : Nonempty W.Point := ⟨WeierstrassCurve.Affine.Point.zero⟩
  exact Nat.card_pos

/-- The value of `T ^ 2 - a T + q` at `T = q`, when `a = q + 1 - N` with `N` positive: it is
`N * q`. -/
theorem quadratic_good_ne_zero {q N : ℤ} (hq : 1 < q) (hN : 0 < N) :
    q ^ 2 - (q + 1 - N) * q + q ≠ 0 := by
  have h : q ^ 2 - (q + 1 - N) * q + q = N * q := by ring
  rw [h]
  exact mul_ne_zero hN.ne' (by omega)

/-- The value of `T ^ 2 - a T` at `T = q`, when `a < q`: it is `(q - a) * q`. -/
theorem quadratic_bad_ne_zero {q a : ℤ} (hq : 1 < q) (ha : a < q) :
    q ^ 2 - a * q + 0 ≠ 0 := by
  have h : q ^ 2 - a * q + 0 = (q - a) * q := by ring
  rw [h]
  exact mul_ne_zero (by omega) (by omega)

/-- The local polynomial is `1 - a T + c T ^ 2`, with `c` the size `q` of the residue field or
`c = 0`, and it does not vanish at `T = 1 / q`, that is, `q ^ 2 - a q + c` is not zero. -/
theorem exists_localPolynomial_eq_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ a c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      W.localPolynomial R =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        a * (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  have hq' : (1 : ℤ) < (Nat.card (IsLocalRing.ResidueField R) : ℤ) := by exact_mod_cast hq
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · -- good reduction: `a = q + 1 - N` and `c = q`, with `N` the number of points
    have hN : (0 : ℤ) < (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) := by
      exact_mod_cast card_affinePoint_pos ((W.minimal R).reduction R).toAffine
    exact ⟨_, _, Or.inl rfl, rfl, quadratic_good_ne_zero hq' hN⟩
  · -- split multiplicative reduction: `a = 1` and `c = 0`
    exact ⟨1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' hq'⟩
  · -- nonsplit multiplicative reduction: `a = -1` and `c = 0`
    exact ⟨-1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩
  · -- additive reduction: `a = 0` and `c = 0`
    exact ⟨0, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩

/-- The coefficients of the local power series satisfy a recurrence of order two, whose
characteristic polynomial `T ^ 2 - a T + c` does not vanish at the size `q` of the residue field;
here `a` is the coefficient of index one and `c = q` or `c = 0`. -/
theorem exists_localPowerSeries_recurrence_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      (∀ k, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          PowerSeries.coeff (k + 1) (W.localPowerSeries R)
            - c * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  obtain ⟨a, c, hc, hP, hne⟩ := exists_localPolynomial_eq_of_card R W hq
  have hmul : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
    rw [← hP]
    unfold WeierstrassCurve.localPowerSeries
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    rw [hP]
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a c _ hmul
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [h1]
    exact hrec k
  · rw [h1]
    exact hne

/-- The local factor of the L-function of a Weierstrass curve over the rationals at a prime p is 1 - a T + c T ^ 2 with c = p or c = 0, and it does not vanish at T = 1 / p. -/
theorem LFunction_local (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      (∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k)) ∧
      (p : ℤ) ^ 2 - E.LFunction p * p + c ≠ 0 := by
  set P : Nat.Primes := ⟨p, hp⟩
  set v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm P with hv₀
  have hcard : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [card_residueField, hv₀, Equiv.apply_symm_apply]
  obtain ⟨c, hc, hrec, hne⟩ := exists_localPowerSeries_recurrence_of_card
    (v₀.adicCompletionIntegers ℚ) (E.baseChange (v₀.adicCompletion ℚ))
    (by rw [hcard]; exact hp.one_lt)
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E P k
  have h1 : E.LFunction p = PowerSeries.coeff 1
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
    have h := hpow 1
    rwa [pow_one] at h
  rw [hcard] at hc hne
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [hpow, hpow, hpow, h1]
    exact hrec k
  · rw [h1]
    exact hne

end LocalFactor




/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _


/-- A Dirichlet series with a nonzero first coefficient that converges absolutely on
`Re s > 3/2` takes a nonzero value there. -/
theorem exists_LSeries_ne_zero_of_summable {a : ℕ → ℂ} (ha1 : a 1 ≠ 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) :
    ∃ s : ℂ, 3 / 2 < s.re ∧ LSeries a s ≠ 0 := by
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hne : ¬ ((fun x : ℝ ↦ LSeries a x) =ᶠ[atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · exact ha1 (h0 1 one_ne_zero)
    · rw [htop] at habs
      exact absurd habs (by simp)
  have hfreq : ∃ᶠ x : ℝ in atTop, LSeries a x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ := (hfreq.and_eventually (eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨(x : ℂ), by simpa using hx, hx0⟩

/-- **Continuation through finitely many modified Euler factors.** Let the Dirichlet series of
`a` converge absolutely on `Re s > 3/2`, and suppose that on `Re s > 2` it satisfies
`LSeries a s * QE s = Λ s * Qf s` with `Λ`, `QE`, `Qf` entire and `QE 1 ≠ 0`. Then the series has
a meromorphic continuation to the whole plane, namely `Λ * Qf / QE`, and the order of this
continuation at `1` is a natural number. -/
theorem exists_meromorphic_of_local_factors
    (a : ℕ → ℂ) (Λ QE Qf : ℂ → ℂ) (hΛ : Differentiable ℂ Λ)
    (hQE : Differentiable ℂ QE) (hQf : Differentiable ℂ Qf) (hQE1 : QE 1 ≠ 0)
    (ha1 : a 1 ≠ 0) (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s)
    (heq : ∀ s : ℂ, 2 < s.re → LSeries a s * QE s = Λ s * Qf s) :
    ∃ (L : ℂ → ℂ) (n : ℕ), (∀ z, MeromorphicAt L z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s) ∧ meromorphicOrderAt L 1 = n := by
  classical
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hsub : {z : ℂ | (3 / 2 : ℝ) < z.re} ⊆ {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} :=
    fun z hz ↦ lt_of_le_of_lt habs (by exact_mod_cast hz)
  have hLan : AnalyticOnNhd ℂ (LSeries a) {z : ℂ | (3 / 2 : ℝ) < z.re} :=
    (LSeries_analyticOnNhd a).mono hsub
  have hUopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | (3 / 2 : ℝ) < z.re} := convex_halfSpace_re_gt _
  have hG : Differentiable ℂ (fun s ↦ Λ s * Qf s) := hΛ.mul hQf
  -- the identity extends from `Re s > 2` to `Re s > 3/2`
  have h1 : ∀ s : ℂ, 3 / 2 < s.re → LSeries a s * QE s = Λ s * Qf s := by
    intro s hs
    have h3 : (3 : ℂ) ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} := by
      show (3 / 2 : ℝ) < (3 : ℂ).re
      norm_num
    have hev : (fun s ↦ LSeries a s * QE s) =ᶠ[𝓝 (3 : ℂ)] fun s ↦ Λ s * Qf s := by
      have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
      exact heq z hz
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz ↦ (hLan z hz).mul (hQE.analyticAt z)) (fun z _ ↦ hG.analyticAt z)
      hconv.isPreconnected h3 hev (show (3 / 2 : ℝ) < s.re by exact_mod_cast hs)
  -- `QE` is not locally zero anywhere
  have hQEnz : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, QE w ≠ 0 := by
    intro z
    rcases (hQE.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      exact hQE1 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ ↦ hQE.analyticAt w) isPreconnected_univ (Set.mem_univ z) h0 (Set.mem_univ 1))
    · exact hne
  refine ⟨fun s ↦ if 3 / 2 < s.re then LSeries a s else Λ s * Qf s / QE s, ?_⟩
  have hLeq : ∀ z : ℂ, (fun s ↦ if 3 / 2 < s.re then LSeries a s else Λ s * Qf s / QE s)
      =ᶠ[𝓝[≠] z] fun s ↦ Λ s * Qf s / QE s := by
    intro z
    filter_upwards [hQEnz z] with w hw
    by_cases hre : 3 / 2 < w.re
    · rw [if_pos hre, eq_div_iff hw]
      exact h1 w hre
    · rw [if_neg hre]
  have hmer : ∀ z : ℂ, MeromorphicAt (fun s ↦ Λ s * Qf s / QE s) z := fun z ↦
    (hG.analyticAt z).meromorphicAt.div (hQE.analyticAt z).meromorphicAt
  have han1 : AnalyticAt ℂ (fun s ↦ Λ s * Qf s / QE s) 1 :=
    (hG.analyticAt 1).div (hQE.analyticAt 1) hQE1
  have hfin : analyticOrderAt (fun s ↦ Λ s * Qf s / QE s) 1 ≠ ⊤ := by
    intro htop
    have hev : (fun s ↦ Λ s * Qf s / QE s) =ᶠ[𝓝 1] 0 := analyticOrderAt_eq_top.mp htop
    have hQEc : ∀ᶠ w in 𝓝 (1 : ℂ), QE w ≠ 0 := hQE.continuous.continuousAt.eventually_ne hQE1
    have hGev : (fun s ↦ Λ s * Qf s) =ᶠ[𝓝 1] 0 := by
      filter_upwards [hev, hQEc] with w hw hq
      have h0 : Λ w * Qf w / QE w = 0 := hw
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h hq
    have hGzero : Set.EqOn (fun s ↦ Λ s * Qf s) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ ↦ hG.analyticAt w)
        isPreconnected_univ (Set.mem_univ 1) hGev
    obtain ⟨s₀, hs₀, hne⟩ := exists_LSeries_ne_zero_of_summable ha1 hsum
    have hcont : ContinuousAt (LSeries a) s₀ := (hLan s₀ hs₀).continuousAt
    have hev2 : ∀ᶠ w in 𝓝 s₀, QE w = 0 := by
      filter_upwards [hcont.eventually_ne hne, hUopen.mem_nhds hs₀] with w hw hwU
      have h := h1 w hwU
      rw [show Λ w * Qf w = 0 from hGzero (Set.mem_univ w)] at h
      exact (mul_eq_zero.mp h).resolve_left hw
    have hev3 : ∀ᶠ w in 𝓝[≠] s₀, QE w = 0 := hev2.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw0, hwne⟩ := (hev3.and (hQEnz s₀)).exists
    exact hwne hw0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨n, fun z ↦ (hmer z).congr (hLeq z).symm, fun s hs ↦ if_pos hs, ?_⟩
  rw [meromorphicOrderAt_congr (hLeq 1), han1.meromorphicOrderAt_eq, ← hn]
  rfl

/-- For a group of width one at the cusp at infinity, a sequence that agrees with the
`q`-expansion coefficients of a weight-two cusp form for `n ≥ 1` has an absolutely convergent
Dirichlet series on `Re s > 2`, equal to the Hecke L-function of the form. -/
theorem hecke_series_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable c s ∧ ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  refine ⟨?_, ?_⟩
  · show Summable (LSeries.term c s)
    rw [he]
    exact h.summable
  · show ModularForm.L (two_pos : (0 : ℤ) < 2) f s = ∑' n, LSeries.term c s n
    rw [he]
    exact h.tsum_eq.symm

/-- The local polynomials turn the Euler factor comparison into an identity without
denominators. -/
theorem LSeries_mul_local_polys {a b : ℕ → ℂ} (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hab : ∀ p : ℕ, p.Prime → p ∉ T → ∀ k : ℕ, a (p ^ k) = b (p ^ k))
    (cE cf : ℕ → ℂ)
    (haE : ∀ p ∈ T, ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - cE p * a (p ^ k))
    (hbf : ∀ p ∈ T, ∀ k : ℕ, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - cf p * b (p ^ k))
    {s : ℂ} (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    LSeries a s * ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) =
      LSeries b s * ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) := by
  have hfilter : T.filter Nat.Prime = T := Finset.filter_true_of_mem hT
  have key := LSeries_mul_prod_local T ha1 hb1 ha hb hab hsa hsb
  rw [hfilter] at key
  have hA : ∀ p ∈ T, (∑' k : ℕ, LSeries.term a s (p ^ k)) *
      (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    intro p hp
    rw [tsum_term_prime_pow a (hT p hp) s]
    exact local_series_mul (fun k ↦ a (p ^ k)) (a p) (cE p) ((p : ℂ) ^ (-s))
      (by simpa using ha1) (by simp) (haE p hp) (summable_term_prime_pow hsa (hT p hp))
  have hB : ∀ p ∈ T, (∑' k : ℕ, LSeries.term b s (p ^ k)) *
      (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    intro p hp
    rw [tsum_term_prime_pow b (hT p hp) s]
    exact local_series_mul (fun k ↦ b (p ^ k)) (b p) (cf p) ((p : ℂ) ^ (-s))
      (by simpa using hb1) (by simp) (hbf p hp) (summable_term_prime_pow hsb (hT p hp))
  have hA' : (∏ p ∈ T, ∑' k : ℕ, LSeries.term a s (p ^ k)) *
      ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hA
  have hB' : (∏ p ∈ T, ∑' k : ℕ, LSeries.term b s (p ^ k)) *
      ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hB
  linear_combination
    (∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2)) *
        (∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2)) * key -
      (LSeries a s * ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2)) * hB' +
      (LSeries b s * ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2)) * hA'

/-- A finite product of local polynomials in `p ^ (-s)` is an entire function of `s`. -/
theorem differentiable_local_polys (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (u c : ℕ → ℂ) :
    Differentiable ℂ fun s : ℂ ↦
      ∏ p ∈ T, (1 - u p * (p : ℂ) ^ (-s) + c p * ((p : ℂ) ^ (-s)) ^ 2) := by
  refine Differentiable.fun_finsetProd fun p hp ↦ ?_
  have hz : Differentiable ℂ fun s : ℂ ↦ (p : ℂ) ^ (-s) :=
    (differentiable_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (hT p hp).ne_zero))
  exact ((differentiable_const _).sub ((differentiable_const _).mul hz)).add
    ((differentiable_const _).mul (hz.pow 2))

/-- An integral model of an elliptic curve has nonzero discriminant. -/
theorem Δ_ne_zero_of_integral_model (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (hV : D • (E : WeierstrassCurve ℚ) = V.map (Int.castRingHom ℚ)) : V.Δ ≠ 0 := by
  intro h0
  have h := congrArg WeierstrassCurve.Δ hV
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, h0, map_zero] at h
  rcases mul_eq_zero.mp h with hu | hE
  · exact absurd hu (pow_ne_zero _ (Units.ne_zero _))
  · exact E.isUnit_Δ.ne_zero hE

/-- **Modularity outside finitely many primes gives the meromorphic continuation.** If an integral
model `W'` of `E` and a normalised weight two eigenform `f` on `Γ₀(N)` have the same `p`-th
coefficient at every prime not dividing `N Δ(W')`, then `L(E, s)` has a meromorphic continuation
whose order at `1` is a natural number. -/
theorem meromorphic_of_modular_model (h3 : BridgeGoodRed) (h4 : BridgeSummable)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W' : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ)
    (hEW' : D • (E : WeierstrassCurve ℚ) = W'.map (Int.castRingHom ℚ))
    (N : ℕ) (hN : 0 < N) (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hf1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1)
    (hfmul : ∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
      (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n)
    (hfgood : ∀ p r : ℕ, p.Prime → ¬ p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
      (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)) -
        p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ r))
    (hfbad : ∀ p r : ℕ, p.Prime → p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
      (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)))
    (hfa : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
      (UpperHalfPlane.qExpansion 1 f).coeff p = (((Nat.card (ZMod p) : ℤ) + 1 -
        (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)) :
    ∃ (L : ℂ → ℂ) (n : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = n := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have hW'Δ : W'.Δ ≠ 0 := Δ_ne_zero_of_integral_model E W' D hEW'
  -- the exceptional primes
  have hNΔ : N * W'.Δ.natAbs ≠ 0 := Nat.mul_ne_zero hN.ne' (Int.natAbs_ne_zero.mpr hW'Δ)
  have hTprime : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hnotT : ∀ p : ℕ, p.Prime → p ∉ (N * W'.Δ.natAbs).primeFactors →
      ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ W'.Δ := by
    intro p hp hpT
    have hnd : ¬ p ∣ N * W'.Δ.natAbs := fun hd ↦ hpT (Nat.mem_primeFactors.mpr ⟨hp, hd, hNΔ⟩)
    exact ⟨fun hd ↦ hnd (Dvd.dvd.mul_right hd _),
      fun hd ↦ hnd (Dvd.dvd.mul_left (Int.natCast_dvd.mp hd) _)⟩
  -- the coefficients of `E`
  have hmultE := isMultiplicative_LFunction (E : WeierstrassCurve ℚ)
  have ha1 : ((E.LFunction 1 : ℤ) : ℂ) = 1 := by rw [hmultE.map_one, Int.cast_one]
  have hamul : ∀ m n : ℕ, m.Coprime n →
      ((E.LFunction (m * n) : ℤ) : ℂ) = (E.LFunction m : ℂ) * (E.LFunction n : ℂ) := by
    intro m n hmn
    rw [hmultE.map_mul_of_coprime hmn, Int.cast_mul]
  choose! cE hcE using fun (p : ℕ) (hp : p.Prime) ↦ LFunction_local (E : WeierstrassCurve ℚ) hp
  -- agreement outside the exceptional primes
  have hab : ∀ p : ℕ, p.Prime → p ∉ (N * W'.Δ.natAbs).primeFactors → ∀ k : ℕ,
      ((E.LFunction (p ^ k) : ℤ) : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
    intro p hp hpT
    obtain ⟨hpN, hpΔ⟩ := hnotT p hp hpT
    obtain ⟨hap, harec⟩ := h3 E W' D hEW' p hp hpΔ
    have hbp : (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) := by
      rw [hfa p hp hpΔ hpN, hap, Nat.card_zmod]
    intro k
    induction k using Nat.twoStepInduction with
    | zero => rw [pow_zero, ha1, hf1]
    | one => rw [pow_one, hbp]
    | more k ih0 ih1 =>
      rw [harec k, hfgood p k hp hpN, hbp, ← ih0, ← ih1]
      push_cast
      ring
  -- local recurrences at the exceptional primes
  have haE : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, ∀ k : ℕ,
      ((E.LFunction (p ^ (k + 2)) : ℤ) : ℂ) = (E.LFunction p : ℂ) * (E.LFunction (p ^ (k + 1)) : ℂ) -
        ((cE p : ℤ) : ℂ) * (E.LFunction (p ^ k) : ℂ) := by
    intro p hp k
    rw [(hcE p (hTprime p hp)).2.1 k]
    push_cast
    ring
  have hbf : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, ∀ k : ℕ,
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
        (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
          (if p ∣ N then (0 : ℂ) else (p : ℂ)) * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
    intro p hp k
    by_cases hd : p ∣ N
    · rw [if_pos hd, zero_mul, sub_zero]
      exact hfbad p k (hTprime p hp) hd
    · rw [if_neg hd]
      exact hfgood p k (hTprime p hp) hd
  -- summability
  have hsa : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := h4 E
  have hw := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hf2 : ∀ s : ℂ, 2 < s.re →
      LSeriesSummable (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s ∧
        ModularForm.L (two_pos : (0 : ℤ) < 2) f s =
          LSeries (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s :=
    fun s hs ↦ hecke_series_of_two_lt hw f _ (fun n _ ↦ rfl) hs
  -- the identity on `Re s > 2`
  have heq : ∀ s : ℂ, 2 < s.re →
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s *
          (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
            (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-s) + ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2)) =
        ModularForm.L (two_pos : (0 : ℤ) < 2) f s *
          (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
            (1 - (UpperHalfPlane.qExpansion 1 f).coeff p * (p : ℂ) ^ (-s) +
              (if p ∣ N then (0 : ℂ) else (p : ℂ)) * ((p : ℂ) ^ (-s)) ^ 2)) := by
    intro s hs
    rw [(hf2 s hs).2]
    exact LSeries_mul_local_polys (a := fun n : ℕ ↦ (E.LFunction n : ℂ))
      (b := fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) _ hTprime ha1 hf1 hamul hfmul hab
      (fun p ↦ ((cE p : ℤ) : ℂ)) (fun p ↦ if p ∣ N then (0 : ℂ) else (p : ℂ)) haE hbf
      (hsa s (by linarith)) (hf2 s hs).1
  -- the local polynomials of `E` do not vanish at `s = 1`
  have hQE1 : (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-(1 : ℂ)) +
        ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-(1 : ℂ))) ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hTprime p hp).ne_zero
    have hne := (hcE p (hTprime p hp)).2.2
    have hne' : ((p : ℂ) ^ 2 - (E.LFunction p : ℂ) * p + ((cE p : ℤ) : ℂ)) ≠ 0 := by
      have := (Int.cast_ne_zero (α := ℂ)).mpr hne
      push_cast at this
      exact this
    rw [Complex.cpow_neg_one]
    intro h0
    apply hne'
    field_simp at h0
    linear_combination h0
  obtain ⟨L, n, hmer, hLeq, hord⟩ := exists_meromorphic_of_local_factors
    (fun n : ℕ ↦ (E.LFunction n : ℂ)) (ModularForm.L (two_pos : (0 : ℤ) < 2) f)
    (fun s ↦ ∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-s) + ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2))
    (fun s ↦ ∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (UpperHalfPlane.qExpansion 1 f).coeff p * (p : ℂ) ^ (-s) +
        (if p ∣ N then (0 : ℂ) else (p : ℂ)) * ((p : ℂ) ^ (-s)) ^ 2))
    (CuspForm.differentiable_L _ f)
    (differentiable_local_polys _ hTprime _ _) (differentiable_local_polys _ hTprime _ _)
    hQE1 (by rw [ha1]; exact one_ne_zero) hsa heq
  exact ⟨L, n, ⟨hmer, fun s hs ↦ hLeq s hs⟩, hord⟩


end LaplaceCMBridge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.BridgeGoodRed.lean (via LTS Wiki)

/- Good reduction local L-factor and prime-power recurrence for rational elliptic curves. -/

namespace OMA.WeakBSDS2

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
open LaplaceCMBridge

lemma card_point_map_equiv {k₁ k₂ : Type*} [CommRing k₁] [CommRing k₂]
    (e : k₁ ≃+* k₂) (W : WeierstrassCurve k₁) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            simpa using (W.toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp (by simpa using h)
      left_inv := by rintro (_ | _) <;> simp
      right_inv := by rintro (_ | _) <;> simp }

lemma card_point_variableChange {k : Type*} [CommRing k] [Nontrivial k]
    (C : VariableChange k) (W : WeierstrassCurve k) [W.IsElliptic] :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let fx (D : VariableChange k) (x : k) := x * D.u ^ 2 + D.r
  let fy (D : VariableChange k) (x y : k) := y * D.u ^ 3 + x * D.s * D.u ^ 2 + D.t
  have hix : ∀ (D : VariableChange k) x, fx D⁻¹ (fx D x) = x := fun D x => by
    simp only [fx, VariableChange.inv_def]; linear_combination x * pow_mul_pow_eq_one 2 D.u.mul_inv
  have hiy : ∀ (D : VariableChange k) x y, fy D⁻¹ (fx D x) (fy D x y) = y := fun D x y => by
    simp only [fx, fy, VariableChange.inv_def]; linear_combination y * pow_mul_pow_eq_one 3 D.u.mul_inv
  have hns : ∀ (D : VariableChange k) (V : WeierstrassCurve k) [V.IsElliptic] x y,
      (D • V).toAffine.Nonsingular x y → V.toAffine.Nonsingular (fx D x) (fy D x y) := by
    intro D V _ x y h
    have : (D • V).toAffine.IsElliptic := inferInstanceAs (D • V).IsElliptic
    have : V.toAffine.IsElliptic := inferInstanceAs V.IsElliptic
    have heq := Affine.equation_iff_nonsingular.mpr h
    let T (a b : k) : VariableChange k := ⟨1, a, 0, b⟩
    let S : VariableChange k := ⟨D.u, 0, D.s, 0⟩
    have hm : T x y * D = S * T (fx D x) (fy D x y) := by ext <;> simp [T, S, fx, fy, VariableChange.mul_def]
    rw [Affine.equation_iff_variableChange, Affine.equation_zero] at heq
    change (T x y • (D • V)).a₆ = 0 at heq
    rw [← mul_smul, hm, mul_smul] at heq
    have ha6 : (S • (T (fx D x) (fy D x y) • V)).a₆ = (D.u⁻¹ ^ 6 : kˣ) * (T (fx D x) (fy D x y) • V).a₆ := by
      simp [S, variableChange_a₆]
    rw [ha6, Units.mul_right_eq_zero] at heq
    exact Affine.equation_iff_nonsingular.mp <|
      (Affine.equation_iff_variableChange (W := V.toAffine) _ _).mpr (Affine.equation_zero.mpr heq)
  exact Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (fx C x) (fy C x y) (hns C W x y h)
      invFun := fun | .zero => .zero | .some x y h => .some (fx C⁻¹ x) (fy C⁻¹ x y) (hns C⁻¹ (C • W) x y (by rwa [inv_smul_smul]))
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> simp [hix, hiy]
      right_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · have hx := hix C⁻¹ x; have hy := hiy C⁻¹ x y; rw [inv_inv] at hx hy; simp [hx, hy] }

lemma exists_variableChange_of_unit_Δ {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve R) (D : VariableChange K) (hD : D • (W₁⁄K) = W₂⁄K)
    (hΔ₁ : (maximalIdeal R).valuation K (algebraMap R K W₁.Δ) = 1)
    (hΔ₂ : (maximalIdeal R).valuation K (algebraMap R K W₂.Δ) = 1) :
    ∃ DR : VariableChange R, DR • W₁ = W₂ := by
  set v := (maximalIdeal R).valuation K
  have hle : ∀ r : R, v (algebraMap R K r) ≤ 1 := (maximalIdeal R).valuation_le_one
  have hm : ∀ {a b : K} {M}, v a ≤ 1 → v b ≤ M → v (a * b) ≤ M := fun ha hb => by
    rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [one_mul])
  have ha : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a + b) ≤ M := fun x y => (v.map_add _ _).trans (max_le x y)
  have hs' : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a - b) ≤ M := fun x y => (v.map_sub _ _).trans (max_le x y)
  have hpow : ∀ {x : K} {n : ℕ}, 1 ≤ n → v (x ^ (n + 1)) ≤ max 1 (v x ^ n) → v x ≤ 1 := by
    intro x n hn h; by_contra hgt; push Not at hgt
    have hlt : max 1 (v x ^ n) < v x ^ (n + 1) := max_lt (one_lt_pow₀ hgt (by omega))
      (by rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hgt) n) hgt)
    exact not_le_of_gt hlt (by rwa [map_pow] at h)
  have hu : v (D.u : K) = 1 := by
    have h12 : v (D.u : K)⁻¹ ^ 12 = 1 := by
      have h := congrArg (fun W : WeierstrassCurve K => v W.Δ) hD
      simpa [variableChange_Δ, baseChange, map_Δ, Units.val_inv_eq_inv_val, hΔ₁, hΔ₂] using h
    have h1 : v (D.u : K)⁻¹ = 1 := by
      rcases lt_trichotomy (v (D.u : K)⁻¹) 1 with hlt | heq | hgt
      · exact absurd h12 (pow_lt_one₀ zero_le hlt (by decide) : v (D.u : K)⁻¹ ^ 12 < 1).ne
      · exact heq
      · exact absurd h12 (one_lt_pow₀ hgt (by decide)).ne'
    have hmul : v (D.u : K) * v (D.u : K)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ D.u.ne_zero, map_one]
    rwa [h1, mul_one] at hmul
  have hup : ∀ n : ℕ, v ((D.u : K) ^ n) ≤ 1 := fun n => by rw [map_pow, hu, one_pow]
  have hr : v D.r ≤ 1 := by
    apply hpow (n := 3) (by decide)
    have h6 := congrArg WeierstrassCurve.b₆ hD; rw [variableChange_b₆] at h6
    have h8 := congrArg WeierstrassCurve.b₈ hD; rw [variableChange_b₈] at h8
    have hr4 : D.r ^ 4 = (D.u : K) ^ 6 * (W₂⁄K).b₆ * D.r - (D.u : K) ^ 8 * (W₂⁄K).b₈ +
        (W₁⁄K).b₄ * D.r ^ 2 + 2 * ((W₁⁄K).b₆ * D.r) + (W₁⁄K).b₈ := by
      linear_combination D.r * ((D.u : K) ^ 6) * h6 - ((D.u : K) ^ 8) * h8 +
        ((W₁⁄K).b₈ + 3 * D.r * (W₁⁄K).b₆ + 3 * D.r ^ 2 * (W₁⁄K).b₄ + D.r ^ 3 * (W₁⁄K).b₂ + 3 * D.r ^ 4) *
          pow_mul_pow_eq_one 8 D.u.mul_inv -
        D.r * ((W₁⁄K).b₆ + 2 * D.r * (W₁⁄K).b₄ + D.r ^ 2 * (W₁⁄K).b₂ + 4 * D.r ^ 3) *
          pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [hr4]
    have hM1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.r ^ 3) := le_max_left _ _
    have hMr : v D.r ≤ max 1 (v D.r ^ 3) := by
      rcases le_or_gt (v D.r) 1 with h | h
      · exact h.trans hM1
      · exact (le_self_pow₀ h.le (by decide)).trans (le_max_right _ _)
    have hMr2 : v (D.r ^ 2) ≤ max 1 (v D.r ^ 3) := by
      rw [map_pow]; rcases le_or_gt (v D.r) 1 with h | h
      · exact (pow_le_one₀ zero_le h).trans hM1
      · exact (pow_le_pow_right₀ h.le (by decide)).trans (le_max_right _ _)
    exact ha (ha (ha (hs' (hm (hm (hup 6) (by simpa [baseChange] using hle W₂.b₆)) hMr)
      (le_trans (hm (hup 8) (by simpa [baseChange] using hle W₂.b₈)) hM1))
      (hm (by simpa [baseChange] using hle W₁.b₄) hMr2))
      (hm (by simpa [map_ofNat] using hle 2) (hm (by simpa [baseChange] using hle W₁.b₆) hMr)))
      (le_trans (by simpa [baseChange] using hle W₁.b₈) hM1)
  have hrp : ∀ n : ℕ, v (D.r ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hr
  have hs : v D.s ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₂ hD; rw [variableChange_a₂] at h
    have ha2 : D.s ^ 2 = (W₁⁄K).a₂ - (W₁⁄K).a₁ * D.s + 3 * D.r - (D.u : K) ^ 2 * (W₂⁄K).a₂ := by
      linear_combination -((D.u : K) ^ 2) * h +
        ((W₁⁄K).a₂ - D.s * (W₁⁄K).a₁ + 3 * D.r - D.s ^ 2) * pow_mul_pow_eq_one 2 D.u.mul_inv
    rw [ha2, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.s) := le_max_left _ _
    exact hs' (ha (hs' (le_trans (hle W₁.a₂) h1) (hm (hle W₁.a₁) (le_max_right _ _)))
      (le_trans (hm (by simpa [map_ofNat] using hle 3) hr) h1)) (le_trans (hm (hup 2) (hle W₂.a₂)) h1)
  have ht : v D.t ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₆ hD; rw [variableChange_a₆] at h
    have ha6 : D.t ^ 2 = (W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 -
        (W₁⁄K).a₃ * D.t - D.r * ((W₁⁄K).a₁ * D.t) - (D.u : K) ^ 6 * (W₂⁄K).a₆ := by
      linear_combination -((D.u : K) ^ 6) * h +
        ((W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 - D.t * (W₁⁄K).a₃ - D.t ^ 2 -
          D.r * D.t * (W₁⁄K).a₁) * pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [ha6, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.t) := le_max_left _ _
    exact hs' (hs' (hs' (ha (ha (ha (le_trans (hle W₁.a₆) h1) (le_trans (hm hr (hle W₁.a₄)) h1))
      (le_trans (hm (hrp 2) (hle W₁.a₂)) h1)) (le_trans (hrp 3) h1))
      (hm (hle W₁.a₃) (le_max_right _ _))) (hm hr (hm (hle W₁.a₁) (le_max_right _ _))))
      (le_trans (hm (hup 6) (hle W₂.a₆)) h1)
  obtain ⟨uR, huR⟩ := exists_lift_of_le_one hu.le
  obtain ⟨uR', huR'⟩ := exists_lift_of_le_one (show v (D.u : K)⁻¹ ≤ 1 by rw [map_inv₀, hu, inv_one])
  obtain ⟨rR, hrR⟩ := exists_lift_of_le_one hr
  obtain ⟨sR, hsR⟩ := exists_lift_of_le_one hs
  obtain ⟨tR, htR⟩ := exists_lift_of_le_one ht
  have hinj := IsFractionRing.injective R K
  let uU : Rˣ := ⟨uR, uR',
    hinj (by rw [map_mul, huR, huR', mul_inv_cancel₀ D.u.ne_zero, map_one]),
    hinj (by rw [map_mul, huR', huR, inv_mul_cancel₀ D.u.ne_zero, map_one])⟩
  refine ⟨⟨uU, rR, sR, tR⟩, ?_⟩
  have hK : ((VariableChange.mk uU rR sR tR • W₁)⁄K) = W₂⁄K := by
    rw [baseChange, ← map_variableChange,
      show (VariableChange.mk uU rR sR tR).map (algebraMap R K) = D by
        ext <;> simp [VariableChange.map, uU, huR, hrR, hsR, htR]]
    exact hD
  ext
  · exact hinj (congrArg WeierstrassCurve.a₁ hK)
  · exact hinj (congrArg WeierstrassCurve.a₂ hK)
  · exact hinj (congrArg WeierstrassCurve.a₃ hK)
  · exact hinj (congrArg WeierstrassCurve.a₄ hK)
  · exact hinj (congrArg WeierstrassCurve.a₆ hK)

end OMA.WeakBSDS2

theorem LaplaceCMBridge.goodReduction : LaplaceCMBridge.BridgeGoodRed := by
  intro E _ W C hC p hp hpΔ
  open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
    LaplaceCMBridge OMA.WeakBSDS2 in
  have : Fact p.Prime := ⟨hp⟩
  let P : Nat.Primes := ⟨p, hp⟩
  let v₀ : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v₀.adicCompletionIntegers ℚ
  let K := v₀.adicCompletion ℚ
  let EK : WeierstrassCurve K := (E : WeierstrassCurve ℚ)⁄K
  let W' : WeierstrassCurve K := EK.minimal R
  let WR : WeierstrassCurve R := W.map (Int.castRingHom R)
  let WK : WeierstrassCurve K := WR⁄K
  have hpeq : ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ P)
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v₀).2⟩
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v₀).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).trans (ZMod.ringEquivCongr hpeq)
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by rw [card_residueField, hpeq]
  have hCK : C.map (algebraMap ℚ K) • EK = WK := by
    change C.map (algebraMap ℚ K) • ((E : WeierstrassCurve ℚ).map (algebraMap ℚ K)) =
      (W.map (Int.castRingHom R)).map (algebraMap R K)
    rw [map_variableChange, hC, map_map, map_map]; congr 1; exact RingHom.ext_int _ _
  have hΔ_WK : (maximalIdeal R).valuation K WK.Δ = 1 := by
    rw [show WK.Δ = algebraMap R K WR.Δ by simp [WK, baseChange]]
    refine le_antisymm ((maximalIdeal R).valuation_le_one _) (le_of_not_gt fun hlt => hpΔ ?_)
    have hz := congrArg e ((IsLocalRing.residue_eq_zero_iff WR.Δ).mpr
      ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mp hlt))
    rw [map_zero] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp (by simpa [WR] using hz)
  let D : VariableChange K := C.map (algebraMap ℚ K) * (EK.exists_isMinimal R).choose⁻¹
  have hD : D • W' = WK := by
    change (C.map (algebraMap ℚ K) * (EK.exists_isMinimal R).choose⁻¹) • ((EK.exists_isMinimal R).choose • EK) = WK
    rw [mul_smul, inv_smul_smul, hCK]
  have hWK_int : IsIntegral R WK := ⟨⟨WR, rfl⟩⟩
  have hgood : W'.HasGoodReduction R := ⟨by
    have h2 : (valuation_Δ_aux R (D • W') : WithZero (Multiplicative ℤ)) = 1 := by
      rw [hD, valuation_Δ_aux_eq_of_isIntegral, hΔ_WK]
    have h3 : (valuation_Δ_aux R W' : WithZero (Multiplicative ℤ)) = 1 :=
      le_antisymm (valuation_Δ_aux R W').2 <| le_of_not_gt fun hlt => not_le_of_gt hlt <| by
        have hge := (inferInstance : IsMinimal R W').val_Δ_maximal.2 (by dsimp only; rwa [hD])
          (show (valuation_Δ_aux R ((1 : VariableChange K) • W') : WithZero (Multiplicative ℤ)) ≤ _ by
            rw [one_smul, h2]; exact hlt.le)
        change (valuation_Δ_aux R (D • W') : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R ((1 : VariableChange K) • W') : WithZero (Multiplicative ℤ)) at hge
        rwa [h2, one_smul] at hge
    rwa [valuation_Δ_aux_eq_of_isIntegral] at h3⟩
  obtain ⟨DR, hDR⟩ := exists_variableChange_of_unit_Δ (W'.integralModel R) WR D
    (by rwa [baseChange_integralModel_eq]) (by rw [integralModel_Δ_eq]; exact hgood.goodReduction)
    (by simpa [WK, baseChange] using hΔ_WK)
  have hred_eq : (DR.map (e.toRingHom.comp (IsLocalRing.residue R))) • ((W'.reduction R).map e.toRingHom) =
      W.map (Int.castRingHom (ZMod p)) := by
    change (DR.map (e.toRingHom.comp (IsLocalRing.residue R))) •
      (((W'.integralModel R).map (IsLocalRing.residue R)).map e.toRingHom) = _
    rw [map_map, map_variableChange, hDR, map_map]; congr 1; exact RingHom.ext_int _ _
  have : (W'.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  have : ((W'.reduction R).map e.toRingHom).IsElliptic := by
    rw [isElliptic_iff, map_Δ]; exact ((W'.reduction R).isElliptic_iff.mp inferInstance).map e.toRingHom
  have hcard_pt : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    rw [card_point_map_equiv e (W'.reduction R), ← hred_eq, card_point_variableChange]
  set a : ℤ := (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  have hpoly : EK.localPolynomial R = 1 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
    unfold localPolynomial; rw [if_pos hgood, hcard, hcard_pt]
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a (p : ℤ) (EK.localPowerSeries R) <| by
    rw [← hpoly]; exact PowerSeries.mul_invOfUnit _ 1 (by rw [hpoly]; simp)
  have hpow : ∀ k, (E : WeierstrassCurve ℚ).LFunction (p ^ k) = PowerSeries.coeff k (EK.localPowerSeries R) :=
    LFunction_prime_pow (E : WeierstrassCurve ℚ) P
  have hEp : E.LFunction p = a := by have h := hpow 1; rw [pow_one] at h; exact h.trans h1
  refine ⟨hEp, fun k => ?_⟩
  rw [hEp, hpow, hpow, hpow]
  exact hrec k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.BridgeSummable.lean (via LTS Wiki)

/- Absolute convergence of elliptic curve L-series over `ℚ` on `Re s > 3/2`. -/

namespace OMA_WEAKBSD_LS

open Polynomial Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain Real

noncomputable section

private abbrev ℍ := HeightOneSpectrum
private abbrev 𝕄 := IsLocalRing.maximalIdeal
private abbrev 𝕆 := @Nat.card_congr
private abbrev 𝕎 := @Nat.card_eq_fintype_card
private abbrev 𝔻 := @derivative
private abbrev 𝔾 := @algebraMap
private abbrev 𝕍 := @Valued.v
private abbrev 𝕊 := @sum_le_sum_of_subset_of_nonneg
private abbrev 𝔼 := @rpow_le_rpow_of_exponent_le
private abbrev 𝕌 := @sum_add_distrib
private abbrev 𝕁 := @ofPowerSeries
private abbrev Δ := @IsLocalRing.ResidueField
private abbrev Γ := @WeierstrassCurve.Affine
private abbrev α₀ (v : ℍ (𝓞 ℚ)) := v.adicCompletion ℚ
private abbrev ι₀ (v : ℍ (𝓞 ℚ)) := v.adicCompletionIntegers ℚ

section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev 𝔸 (v : ℍ R) := v.adicCompletion K
private abbrev 𝕀 (v : ℍ R) := v.adicCompletionIntegers K

lemma γ₁ (v : ℍ R) : (𝕄 (𝕀 (K := K) v)).comap (𝔾 R (𝕀 (K := K) v)) = v.asIdeal := by
  ext x; rw [Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (𝕍 : Valuation (𝔸 (K := K) v) (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((𝔾 R (𝕀 (K := K) v) x : 𝕀 (K := K) v) : 𝔸 (K := K) v) = ((𝔾 R K x : K) : 𝔸 (K := K) v) from rfl,
    v.valuedAdicCompletion_eq_valuation']

lemma γ₂ (v : ℍ R) (x : 𝕀 (K := K) v) :
    ∃ a : R, 𝕍 ((x : 𝔸 (K := K) v) - 𝔾 R (𝔸 (K := K) v) a) < 1 := by
  obtain ⟨_, w, z, rfl⟩ := mem_closure_iff_nhds.mp (v.denseRange_algebraMap (K := K) _) _
    (Valued.mem_nhds.mpr ⟨1, fun _ h ↦ by simpa using h⟩ : {z | 𝕍 (z - (x : 𝔸 (K := K) v)) < 1} ∈ nhds _)
  rw [Set.mem_ofPred_eq] at w
  have hz : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = 𝕍 (𝔾 K (𝔸 (K := K) v) z) from (v.valuedAdicCompletion_eq_valuation' z).symm,
      show 𝔾 K (𝔸 (K := K) v) z = (𝔾 K (𝔸 (K := K) v) z - x) + x by ring]
    exact (Valuation.map_add _ _ _).trans (max_le w.le x.2)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz 1
  refine ⟨a, ?_⟩
  have h1 : 𝕍 (𝔾 K (𝔸 (K := K) v) z - 𝔾 R (𝔸 (K := K) v) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (𝔸 (K := K) v), ← map_sub,
      show 𝕍 (𝔾 K (𝔸 (K := K) v) (z - 𝔾 R K a)) = v.valuation K (z - 𝔾 R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]; simpa using ha
  rw [show (x : 𝔸 (K := K) v) - 𝔾 R (𝔸 (K := K) v) a =
    ((x : 𝔸 (K := K) v) - 𝔾 K (𝔸 (K := K) v) z) + (𝔾 K (𝔸 (K := K) v) z - 𝔾 R (𝔸 (K := K) v) a) by ring]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rwa [Valuation.map_sub_swap] at w) h1)

private def γ₃ (v : ℍ R) : (R ⧸ v.asIdeal) ≃+* (𝕀 (K := K) v ⧸ 𝕄 (𝕀 (K := K) v)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (𝕄 _) (𝔾 R (𝕀 (K := K) v)) (le_of_eq (γ₁ (K := K) v).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (γ₁ (K := K) v))
  · intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨a, ha⟩ := γ₂ (K := K) v x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩; rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    refine (Valuation.mem_maximalIdeal_iff (v := (𝕍 : Valuation (𝔸 (K := K) v) (WithZero (Multiplicative ℤ))))).mpr ?_
    rw [show ((𝔾 R (𝕀 (K := K) v) a - x : 𝕀 (K := K) v) : 𝔸 (K := K) v) = 𝔾 R (𝔸 (K := K) v) a - (x : 𝔸 (K := K) v) from rfl,
      Valuation.map_sub_swap]; exact ha

lemma γ₄ (v : ℍ (𝓞 ℚ)) : Nat.card (Δ (ι₀ v)) = v.asIdeal.absNorm := 𝕆 (γ₃ (K := ℚ) v).symm.toEquiv

lemma γ₅ (v : ℍ (𝓞 ℚ)) :
    Nat.Prime v.asIdeal.absNorm ∧ Ideal.map Rat.ringOfIntegersEquiv.toRingHom v.asIdeal = Ideal.span {(v.asIdeal.absNorm : ℤ)} := by
  let e := Rat.ringOfIntegersEquiv; let I : Ideal ℤ := Ideal.map e.toRingHom v.asIdeal
  have hI : I.IsPrime := Ideal.map_isPrime_of_equiv e
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I; set p := g.natAbs
  have hIp : I = Ideal.span {(p : ℤ)} := by rw [hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
  have h0 : p ≠ 0 := fun h ↦ v.ne_bot ((Ideal.map_eq_bot_iff_of_injective e.injective).mp (show I = ⊥ by rw [hIp, h]; simp))
  have hp : Nat.Prime p := by
    have : Prime (p : ℤ) := by rw [← Ideal.span_singleton_prime (by exact_mod_cast h0)]; exact hIp ▸ hI
    simpa using Int.prime_iff_natAbs_prime.mp this
  have : NeZero p := ⟨h0⟩
  have hn : v.asIdeal.absNorm = p := by
    change Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p
    rw [𝕆 (((Ideal.quotientEquiv v.asIdeal I e rfl).trans (Ideal.quotEquivOfEq hIp)).trans (Int.quotientSpanNatEquivZMod p)).toEquiv, 𝕎, ZMod.card]
  exact ⟨hn ▸ hp, hn ▸ hIp⟩

lemma γ₆ : Function.Injective (fun v : ℍ (𝓞 ℚ) ↦ v.asIdeal.absNorm) := fun u w h ↦ by
  dsimp only at h; apply HeightOneSpectrum.ext
  simpa [Ideal.map_map] using congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom) (((γ₅ u).2.trans (by rw [h])).trans (γ₅ w).2.symm)
end

open scoped Classical

section
variable {F : Type*} [Field F]

lemma σ₁ [Fintype F] (hp : (Fintype.card F).Prime) : CharP F (Fintype.card F) := by
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (1 : F)))
  simp only [nsmul_eq_mul, mul_one] at h
  exact ringChar.of_eq ((hp.eq_one_or_self_of_dvd _ (ringChar.dvd h)).resolve_left CharP.ringChar_ne_one)

lemma σ₂ (x : F) : ∀ m (Q : F[X]), ((𝔻 (R := F))^[m] ((X - C x) ^ m * Q)).eval x = (m.factorial : F) * Q.eval x
  | 0, _ => by simp
  | m + 1, Q => by
    rw [Function.iterate_succ_apply, show 𝔻 ((X - C x) ^ (m + 1) * Q) =
      (X - C x) ^ m * (C ((m + 1 : ℕ) : F) * Q + (X - C x) * 𝔻 Q) by
      rw [𝔻, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]; ring,
      σ₂ x m]; simp [Nat.factorial_succ]; ring

lemma σ₃ {p : ℕ} [CharP F p] (hp : p.Prime) {Φ : F[X]} (hΦ : Φ ≠ 0) {x : F} {K : ℕ}
    (hK : K ≤ p) (hd : ∀ k < K, ((𝔻 (R := F))^[k] Φ).eval x = 0) : K ≤ Φ.rootMultiplicity x := by
  by_contra h; push Not at h; set m := Φ.rootMultiplicity x
  obtain ⟨Q, hQ, hn⟩ := Φ.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hΦ x
  have hz := hd m h; rw [hQ, σ₂] at hz
  exact mul_ne_zero (by rw [ne_eq, CharP.cast_eq_zero_iff F p, hp.dvd_factorial]; omega) (fun h0 ↦ hn (dvd_iff_isRoot.mpr h0)) hz

private def σ₄ (g : F[X]) (c : F) : F[X] →ₗ[F] F[X] where
  toFun q := g * 𝔻 q - C c * 𝔻 g * q
  map_add' _ _ := by simp only [map_add]; ring
  map_smul' _ _ := by simp only [Polynomial.smul_eq_C_mul, 𝔻, derivative_mul, derivative_C, zero_mul, RingHom.id_apply]; ring

lemma σ₅ {g : F[X]} (hg : g.natDegree = 3) (c : F) {q : F[X]} {N : ℕ} (hN : 1 ≤ N) (hq : q.natDegree < N) :
    (σ₄ g c q).natDegree < N + 2 := by
  have h1 : (g * 𝔻 q).natDegree < N + 2 := by
    by_cases h0 : q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0, 𝔻, derivative_C, mul_zero, natDegree_zero]; omega
    · have := natDegree_derivative_lt h0; dsimp only [𝔻]; exact natDegree_mul_le.trans_lt (by omega)
  have h2 : (C c * 𝔻 g * q).natDegree < N + 2 := by
    have := (natDegree_C_mul_le c _).trans (natDegree_derivative_le g); dsimp only [𝔻]; exact natDegree_mul_le.trans_lt (by omega)
  exact (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)

private def σ₆ (g : F[X]) (δ : F) : ℕ → (F[X] →ₗ[F] F[X])
  | 0 => LinearMap.id
  | k + 1 => (σ₄ g ((k : F) + δ)).comp (σ₆ g δ k)

lemma σ₇ {g : F[X]} (hg : g.natDegree = 3) (δ : F) {q : F[X]} {M : ℕ} (hM : 1 ≤ M) (hq : q.natDegree < M) :
    ∀ k, (σ₆ g δ k q).natDegree < M + 2 * k
  | 0 => hq
  | k + 1 => by
    change (σ₄ g ((k : F) + δ) (σ₆ g δ k q)).natDegree < M + 2 * (k + 1)
    exact (σ₅ hg _ (by omega) (σ₇ hg δ hM hq k)).trans_eq (by omega)

private def σ₈ (M : ℕ) : (Fin M → F) →ₗ[F] F[X] where
  toFun c := ∑ i : Fin M, C (c i) * X ^ i.1
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, 𝕌]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_sum, Polynomial.smul_eq_C_mul]
    exact sum_congr rfl fun _ _ ↦ by ring

lemma σ₉ {M : ℕ} (c : Fin M → F) (j : ℕ) : (σ₈ M c).coeff j = if h : j < M then c ⟨j, h⟩ else 0 := by
  simp only [σ₈, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨j, h⟩]
    · simp
    · exact fun b _ hb ↦ by simp [show j ≠ b.1 from fun e ↦ hb (Fin.ext e.symm)]
    · exact fun h' ↦ absurd (mem_univ _) h'
  · exact sum_eq_zero fun b _ ↦ by simp [show j ≠ b.1 by omega]

lemma σ₀ {M : ℕ} (hM : 1 ≤ M) (c : Fin M → F) : (σ₈ M c).natDegree < M := by
  by_cases h0 : σ₈ M c = 0
  · rw [h0, natDegree_zero]; exact hM
  · by_contra h; push Not at h
    have l := leadingCoeff_ne_zero.mpr h0; rw [leadingCoeff, σ₉, dif_neg (by omega)] at l; exact l rfl

lemma τ₁ [Fintype F] (hp : (Fintype.card F).Prime) (h1 : 100 ≤ Fintype.card F) {g : F[X]} (hg : g.natDegree = 3) :
    ((univ.filter fun x : F ↦ (g.eval x) ^ (Fintype.card F / 2) = 1).card : ℝ) ≤ (Fintype.card F : ℝ) / 2 + 16 * sqrt (Fintype.card F) := by
  set p := Fintype.card F; have : CharP F p := σ₁ hp
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (2 : F) ≠ 0 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)); omega
  set M := (p - 3) / 2; set L := Nat.sqrt p; set K := 2 * L - 15
  have hLg : 10 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hLs : L ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
  have hLl : p < (L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt p
  have h2M : 2 * M + 3 = p := by omega
  have hKe : K + 15 = 2 * L := by omega
  have hKp : K ≤ p := by nlinarith
  let U := σ₆ g 0; let Z := σ₆ g (2 : F)⁻¹
  let V := (Fin L → Fin M → F) × (Fin L → Fin M → F)
  let W := (k : Fin K) → Fin (M + L + 2 * k.1) → F
  let P (k : Fin K) : V →ₗ[F] F[X] := ∑ l : Fin L, (LinearMap.mulRight F (X ^ l.1 : F[X])).comp
    ((U k.1).comp ((σ₈ M).comp ((LinearMap.proj l).comp (LinearMap.fst F _ _))) +
     (Z k.1).comp ((σ₈ M).comp ((LinearMap.proj l).comp (LinearMap.snd F _ _))))
  let Ψ : V →ₗ[F] W := LinearMap.pi fun k ↦ LinearMap.pi fun j ↦ (lcoeff F j.1).comp (P k)
  have hlt : Module.finrank F W < Module.finrank F V := by
    have hV : Module.finrank F V = 2 * L * M := by simp [V, Module.finrank_prod, Module.finrank_pi_fintype]; ring
    have hW : Module.finrank F W = ∑ k : Fin K, (M + L + 2 * k.1) := by simp [W, Module.finrank_pi_fintype]
    have hs : ∑ k : Fin K, (M + L + 2 * k.1) = K * (M + L) + K * (K - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ M + L + 2 * k)]; simp only [𝕌, sum_const, card_range, smul_eq_mul]
      rw [← mul_sum, mul_comm 2, sum_range_id_mul_two]; ring
    have : K - 1 ≤ K := Nat.sub_le _ _; rw [hV, hW, hs]; nlinarith
  obtain ⟨⟨v, hΨ⟩, hvn⟩ : ∃ x : LinearMap.ker Ψ, x ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank F (LinearMap.ker Ψ) by
      have := LinearMap.finrank_range_add_finrank_ker Ψ
      have : Module.finrank F (LinearMap.range Ψ) ≤ Module.finrank F W := Submodule.finrank_le _; omega)
  let a l := σ₈ M (v.1 l); let b l := σ₈ M (v.2 l); let y : F[X] := g ^ (p / 2)
  have ha l : (a l).natDegree < M := σ₀ (by omega) _
  have hb l : (b l).natDegree < M := σ₀ (by omega) _
  let Φ : F[X] := ∑ l : Fin L, (a l + b l * y) * X ^ (p * l.1)
  have hyn : y ≠ 0 := pow_ne_zero _ (fun h ↦ by simp [h] at hg)
  have hyd : y.natDegree = p + M := by rw [natDegree_pow, hg]; omega
  have hΦn : Φ ≠ 0 := by
    let tm : Fin L ⊕ Fin L → F[X] | Sum.inl l => a l * X ^ (p * l.1) | Sum.inr l => b l * y * X ^ (p * l.1)
    let idf : Fin L ⊕ Fin L → ℕ × Bool | Sum.inl l => (l.1, false) | Sum.inr l => (l.1 + 1, true)
    have hfi : Function.Injective idf := fun s t e ↦ by cases s <;> cases t <;> simp [idf, Fin.ext_iff] at e ⊢; exact e; omega
    have hdg : ∀ t, tm t ≠ 0 → ((tm t).natDegree / p, decide (M ≤ (tm t).natDegree % p)) = idf t := fun t ht ↦ by
      cases t with
      | inl l =>
        have hp0 := left_ne_zero_of_mul ht; have := ha l
        rw [show (tm (Sum.inl l)).natDegree = (a l).natDegree + p * l.1 by simp only [tm, natDegree_mul hp0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow],
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [idf, show ¬ M ≤ (a l).natDegree by omega]
      | inr l =>
        have hp0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht); have := hb l
        rw [show (tm (Sum.inr l)).natDegree = (b l).natDegree + M + p * (l.1 + 1) by
          simp only [tm, natDegree_mul (mul_ne_zero hp0 hyn) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 hyn, hyd, natDegree_X_pow]; ring,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [idf]
    let T := univ.filter fun t : Fin L ⊕ Fin L ↦ tm t ≠ 0
    have hTn : T.Nonempty := by
      by_contra hT; rw [not_nonempty_iff_eq_empty] at hT
      have h0 : ∀ t, tm t = 0 := fun t ↦ by_contra fun h ↦ eq_empty_iff_forall_notMem.mp hT t (mem_filter.mpr ⟨mem_univ _, h⟩)
      apply hvn (Subtype.ext ?_); ext l i
      · simpa [a, σ₉, i.2] using congrArg (fun q : F[X] ↦ q.coeff i.1) ((mul_eq_zero.mp (h0 (Sum.inl l))).resolve_right (pow_ne_zero _ X_ne_zero))
      · simpa [b, σ₉, i.2] using congrArg (fun q : F[X] ↦ q.coeff i.1) ((mul_eq_zero.mp ((mul_eq_zero.mp (h0 (Sum.inr l))).resolve_right (pow_ne_zero _ X_ne_zero))).resolve_right hyn)
    obtain ⟨t₀, ht₀, hmx⟩ := exists_max_image T (fun t ↦ (tm t).natDegree) hTn
    intro h0; have hc := congrArg (fun q : F[X] ↦ q.coeff (tm t₀).natDegree) h0
    rw [coeff_zero, show Φ = ∑ t, tm t by rw [Fintype.sum_sum_type]; simp only [Φ, tm, add_mul, 𝕌],
      ← sum_filter_ne_zero, finsetSum_coeff, sum_eq_single t₀] at hc
    · exact leadingCoeff_ne_zero.mpr (mem_filter.mp ht₀).2 hc
    · exact fun t ht hne ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hmx t ht) fun e ↦ hne (hfi (by rw [← hdg t (mem_filter.mp ht).2, ← hdg t₀ (mem_filter.mp ht₀).2, e])))
    · exact fun h ↦ absurd ht₀ h
  have hΦd : Φ.natDegree ≤ p * (L + 1) := natDegree_sum_le_of_forall_le _ _ fun l _ ↦ by
    have := ha l; have := hb l
    have h3 : (b l * y).natDegree ≤ M + (p + M) := natDegree_mul_le.trans (by omega)
    have : p * l.1 + p ≤ p * L := by rw [← mul_add_one]; exact Nat.mul_le_mul_left p l.2
    have := (natDegree_mul_le (p := a l + b l * y) (q := X ^ (p * l.1))).trans (add_le_add (natDegree_add_le _ _) (natDegree_X_pow_le _))
    have : p * (L + 1) = p * L + p := by ring
    have := max_le (by omega : (a l).natDegree ≤ M + (p + M)) h3; omega
  have hdy : g * 𝔻 y = -(C (2 : F)⁻¹ * 𝔻 g * y) := by
    have hh : ((p / 2 : ℕ) : F) = -(2 : F)⁻¹ := eq_neg_of_add_eq_zero_left <| by
      have h1' : (2 : F) * ((p / 2 : ℕ) : F) + 1 = 0 := by
        rw [show (2 : F) * ((p / 2 : ℕ) : F) + 1 = ((2 * (p / 2) + 1 : ℕ) : F) by push_cast; ring,
          show 2 * (p / 2) + 1 = p by omega]; exact CharP.cast_eq_zero F p
      calc ((p / 2 : ℕ) : F) + (2 : F)⁻¹ = (2 : F)⁻¹ * ((2 : F) * ((p / 2 : ℕ) : F) + 1) := by field_simp
        _ = 0 := by rw [h1', mul_zero]
    calc g * 𝔻 y = C ((p / 2 : ℕ) : F) * 𝔻 g * (g ^ (p / 2 - 1) * g) := by simp only [y, 𝔻, derivative_pow]; ring
      _ = C ((p / 2 : ℕ) : F) * 𝔻 g * y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = -(C (2 : F)⁻¹ * 𝔻 g * y) := by rw [hh, map_neg]; ring
  have hdX : ∀ l : Fin L, 𝔻 (X ^ (p * l.1) : F[X]) = 0 := fun l ↦ by
    rw [𝔻, derivative_X_pow, show ((p * l.1 : ℕ) : F) = 0 by rw [Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul], _root_.map_zero, zero_mul]
  have hdi : ∀ k, g ^ k * (𝔻 (R := F))^[k] Φ = ∑ l : Fin L, (U k (a l) + Z k (b l) * y) * X ^ (p * l.1) := fun k ↦ by
    induction k with
    | zero => simp [U, Z, σ₆, Φ]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hl : g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) = C (k : F) * 𝔻 g * (g ^ k * (𝔻 (R := F))^[k] Φ) + g ^ (k + 1) * 𝔻 ((𝔻 (R := F))^[k] Φ) := by
        rw [𝔻, derivative_mul, derivative_pow]; cases k with | zero => simp | succ k' => simp only [Nat.add_sub_cancel]; rw [pow_succ g (k' + 1), pow_succ g k']; ring
      have hr : g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) =
          ∑ l : Fin L, (g * 𝔻 (U k (a l)) + (g * 𝔻 (Z k (b l)) - C (2 : F)⁻¹ * 𝔻 g * Z k (b l)) * y) * X ^ (p * l.1) := by
        rw [ih, map_sum, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
        rw [𝔻, derivative_mul, hdX l, mul_zero, add_zero, derivative_add, derivative_mul]
        linear_combination Z k (b l) * X ^ (p * l.1) * hdy
      rw [show g ^ (k + 1) * 𝔻 ((𝔻 (R := F))^[k] Φ) = g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) - C (k : F) * 𝔻 g * (g ^ k * (𝔻 (R := F))^[k] Φ) by linear_combination -hl,
        hr, ih, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [U, Z, σ₆, LinearMap.comp_apply, σ₄, LinearMap.coe_mk, AddHom.coe_mk, add_zero, map_add]; ring
  have hPk : ∀ k : Fin K, ∑ l : Fin L, (U k.1 (a l) + Z k.1 (b l)) * X ^ l.1 = 0 := fun k ↦ by
    ext j; rw [coeff_zero]
    by_cases hj : j < M + L + 2 * k.1
    · have h0 : (P k v).coeff j = 0 := congrFun (congrFun hΨ k) ⟨j, hj⟩
      simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.proj_apply] at h0; exact h0
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_).trans_lt (by omega : M + L + 2 * k.1 - 1 < j))
      have : (U k.1 (a l) + Z k.1 (b l)).natDegree < M + 2 * k.1 :=
        (natDegree_add_le _ _).trans_lt (max_lt (σ₇ hg 0 (by omega) (ha l) k.1) (σ₇ hg (2 : F)⁻¹ (by omega) (hb l) k.1))
      exact natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := F) l.1; omega)
  let S := univ.filter fun x : F ↦ (g.eval x) ^ (p / 2) = 1
  have hKS : K * S.card ≤ p * (L + 1) := calc
    K * S.card = ∑ _x ∈ S, K := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, Φ.rootMultiplicity x := sum_le_sum fun x hx ↦ by
        have xg : (g.eval x) ^ (p / 2) = 1 := (mem_filter.mp hx).2
        refine σ₃ hp hΦn hKp fun k hk ↦ ?_
        have ev := congrArg (eval x) (hdi k); simp only [eval_mul, eval_pow, eval_finsetSum, eval_add, eval_X, y] at ev
        have hP := congrArg (eval x) (hPk ⟨k, hk⟩); simp only [eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_zero] at hP
        have h0 : ∑ l : Fin L, ((U k (a l)).eval x + (Z k (b l)).eval x * (g.eval x) ^ (p / 2)) * x ^ (p * l.1) = 0 :=
          (sum_congr rfl fun l _ ↦ by rw [xg, mul_one, pow_mul, FiniteField.pow_card]).trans hP
        rw [h0] at ev
        exact (mul_eq_zero.mp ev).resolve_left (pow_ne_zero k fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow (by omega : p / 2 ≠ 0)] at xg))
    _ = ∑ x ∈ S, Φ.roots.count x := by simp only [Polynomial.count_roots]
    _ ≤ Φ.roots.card := by
        rw [← Multiset.toFinset_sum_count_eq Φ.roots]
        exact ((sum_subset inter_subset_left fun x hx hn ↦ Multiset.count_eq_zero.mpr fun h ↦ hn (mem_inter.mpr ⟨hx, Multiset.mem_toFinset.mpr h⟩)).symm).trans_le
          (sum_le_sum_of_subset inter_subset_right)
    _ ≤ Φ.natDegree := card_roots' Φ
    _ ≤ p * (L + 1) := hΦd
  have hS : S.card ≤ p := (card_le_univ S).trans (by simp [p])
  have h2L : (2 : ℝ) * L * S.card ≤ p * L + 16 * p := by
    have : 2 * L * S.card = K * S.card + 15 * S.card := by rw [← add_mul, hKe]
    have : 2 * L * S.card ≤ p * L + 16 * p := by nlinarith
    exact_mod_cast this
  have hsq : sqrt (p : ℝ) ≤ (L : ℝ) + 1 := sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hLl.le⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hsp : (sqrt p) ^ 2 = p := sq_sqrt (by positivity)
  have hsn : 0 ≤ sqrt p := sqrt_nonneg _
  change (S.card : ℝ) ≤ _; nlinarith

lemma τ₂ [Fintype F] (hp : (Fintype.card F).Prime) (h1 : 100 ≤ Fintype.card F) (W : Γ F) [W.IsElliptic] :
    |((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) : ℝ)| ≤ 33 * sqrt (Fintype.card F) := by
  set p := Fintype.card F; have : CharP F p := σ₁ hp
  have rc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  have h2 : (2 : F) ≠ 0 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)); omega
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let g : F[X] := X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)
  have gd : g.natDegree = 3 := by unfold g; compute_degree!
  have gn : g ≠ 0 := fun h ↦ by simp [h] at gd
  let u x := g.eval x
  have hc : ∀ x y : F, (y + (W.a₁ * x + W.a₃) / 2) ^ 2 - u x = y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := fun x y ↦ by
    simp only [u, g, eval_add, eval_mul, eval_pow, eval_X, eval_C]; field_simp; ring
  have hpt : Nat.card W.Point = Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} + 1 := by
    have e1 : W.Point ≃ Option {xy : F × F // W.Equation xy.1 xy.2} := W.pointEquiv
    let e2 : {xy : F × F // W.Equation xy.1 xy.2} ≃ {xy : F × F // xy.2 ^ 2 = u xy.1} := {
      toFun := fun ⟨(x, y), h⟩ ↦ ⟨(x, y + (W.a₁ * x + W.a₃) / 2), by rw [W.equation_iff] at h; linear_combination hc x y + h⟩
      invFun := fun ⟨(x, y), h⟩ ↦ ⟨(x, y - (W.a₁ * x + W.a₃) / 2), by
        rw [W.equation_iff]; have h1' := hc x (y - (W.a₁ * x + W.a₃) / 2)
        rw [show y - (W.a₁ * x + W.a₃) / 2 + (W.a₁ * x + W.a₃) / 2 = y by ring] at h1'; linear_combination h - h1'⟩
      left_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring))
      right_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring)) }
    rw [𝕆 e1, Finite.card_option, 𝕆 e2]
  let Sp := univ.filter fun x : F ↦ (u x) ^ (p / 2) = 1
  let Sn := univ.filter fun x : F ↦ (u x) ^ (p / 2) = -1
  let Sz := univ.filter fun x : F ↦ u x = 0
  have hf : ∀ x : F, Nat.card {y : F // y ^ 2 = u x} = if u x = 0 then 1 else if (u x) ^ (p / 2) = 1 then 2 else 0 := fun x ↦ by
    split_ifs with x0 x1
    · rw [x0]; exact (𝕆 { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, by simp⟩, left_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hy).symm, right_inv := fun _ ↦ rfl : _ ≃ Unit }).trans (by simp)
    · obtain ⟨r, hr⟩ := (FiniteField.isSquare_iff rc x0).mpr x1
      have rn : r ≠ -r := fun h ↦ by rcases mul_eq_zero.mp (by linear_combination h : (2 : F) * r = 0) with h' | rfl; exact h2 h'; simp at hr; exact x0 hr
      let e : {y : F // y ^ 2 = u x} ≃ Bool := {
        toFun := fun ⟨y, _⟩ ↦ decide (y = r)
        invFun := fun b ↦ if b then ⟨r, by rw [hr, sq]⟩ else ⟨-r, by rw [neg_sq, hr, sq]⟩
        left_inv := fun ⟨y, hy⟩ ↦ by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hy, hr, sq] : y ^ 2 = r ^ 2) with rfl | rfl <;> simp [rn.symm]
        right_inv := fun b ↦ by cases b <;> simp [rn.symm] }
      rw [𝕆 e]; simp
    · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨y, hy⟩ ↦ x1 ((FiniteField.isSquare_iff rc x0).mp ⟨y, by rw [← hy, sq]⟩)⟩)
  have sg : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} = ∑ x : F, Nat.card {y : F // y ^ 2 = u x} := by
    let e : {xy : F × F // xy.2 ^ 2 = u xy.1} ≃ Σ x : F, {y : F // y ^ 2 = u x} :=
      { toFun := fun ⟨(x, y), h⟩ ↦ ⟨x, y, h⟩, invFun := fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [𝕆 e, Nat.card_sigma]
  have c1 : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} = 2 * Sp.card + Sz.card := by
    rw [sg]; simp_rw [hf]
    have hs : ∀ x : F, (if u x = 0 then 1 else if (u x) ^ (p / 2) = 1 then 2 else 0) = (if (u x) ^ (p / 2) = 1 then 2 else 0) + (if u x = 0 then 1 else 0) := fun x ↦ by
      by_cases x0 : u x = 0
      · rw [x0, if_pos rfl, zero_pow (by omega), if_neg zero_ne_one, if_pos rfl, zero_add]
      · rw [if_neg x0, if_neg x0, add_zero]
    simp_rw [hs]; rw [𝕌]; simp only [sum_ite, sum_const, smul_eq_mul, mul_one]
    change Sp.card * 2 + 0 + (Sz.card + 0) = _; omega
  have c2 : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} + 2 * Sn.card + Sz.card = 2 * p := by
    have hs : (∑ x : F, Nat.card {y : F // y ^ 2 = u x}) + (∑ x : F, if (u x) ^ (p / 2) = -1 then 2 else 0) +
        (∑ x : F, if u x = 0 then 1 else 0) = ∑ _x : F, 2 := by
      rw [← 𝕌, ← 𝕌]; refine sum_congr rfl fun x _ ↦ ?_; rw [hf]
      by_cases x0 : u x = 0
      · rw [x0, zero_pow (by omega), if_pos rfl, if_neg (by simp : (0 : F) ≠ -1), if_pos rfl]
      · rcases FiniteField.pow_dichotomy rc x0 with h | h
        · change (if u x = 0 then 1 else if (u x) ^ (Fintype.card F / 2) = 1 then 2 else 0) + (if (u x) ^ (Fintype.card F / 2) = -1 then 2 else 0) + (if u x = 0 then 1 else 0) = 2
          rw [if_neg x0, h, if_pos rfl, if_neg (fun h' ↦ h2 (by linear_combination h')), if_neg x0]
        · change (if u x = 0 then 1 else if (u x) ^ (Fintype.card F / 2) = 1 then 2 else 0) + (if (u x) ^ (Fintype.card F / 2) = -1 then 2 else 0) + (if u x = 0 then 1 else 0) = 2
          rw [if_neg x0, h, if_neg (fun h' ↦ h2 (by linear_combination -h')), if_pos rfl, if_neg x0]
    rw [← sg] at hs; simp only [sum_ite, sum_const, card_univ, smul_eq_mul, mul_one] at hs
    change _ + (Sn.card * 2 + 0) + (Sz.card + 0) = p * 2 at hs; omega
  have hSz : Sz.card ≤ 3 := (card_le_card fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots gn).mpr (mem_filter.mp hx).2)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans gd.le))
  have hSp : (Sp.card : ℝ) ≤ (p : ℝ) / 2 + 16 * sqrt p := τ₁ hp h1 gd
  have hSn : (Sn.card : ℝ) ≤ (p : ℝ) / 2 + 16 * sqrt p := by
    obtain ⟨c, cn⟩ := FiniteField.exists_nonsquare rc
    have c0 : c ≠ 0 := by rintro rfl; exact cn ⟨0, by simp⟩
    have cp : c ^ (p / 2) = -1 := (FiniteField.pow_dichotomy rc c0).resolve_left fun h ↦ cn ((FiniteField.isSquare_iff rc c0).mpr h)
    rw [show Sn = univ.filter fun x : F ↦ ((C c * g).eval x) ^ (p / 2) = 1 by
      ext x; simp only [Sn, u, mem_filter, mem_univ, true_and, eval_mul, eval_C, mul_pow, cp]
      exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linear_combination -h⟩]
    exact τ₁ hp h1 (by rw [natDegree_C_mul c0, gd])
  have : (10 : ℝ) ≤ sqrt p := le_sqrt (by norm_num) (by positivity) |>.mpr (by exact_mod_cast h1)
  have : (Nat.card W.Point : ℝ) = 2 * Sp.card + Sz.card + 1 := by exact_mod_cast (by omega : Nat.card W.Point = 2 * Sp.card + Sz.card + 1)
  have : (Nat.card W.Point : ℝ) + 2 * Sn.card + Sz.card = 2 * p + 1 := by exact_mod_cast (by omega : Nat.card W.Point + 2 * Sn.card + Sz.card = 2 * p + 1)
  have : (Sz.card : ℝ) ≤ 3 := by exact_mod_cast hSz
  rw [abs_le]; push_cast; constructor <;> linarith

lemma τ₃ [Finite F] (W : Γ F) : 1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  let _ := Fintype.ofFinite F
  let enc : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2} | .zero => none | .some x y h => some ⟨(x, y), h.1⟩
  have hi : Function.Injective enc := fun P Q h ↦ by cases P <;> cases Q <;> simp_all [enc]
  have : Finite W.Point := Finite.of_injective enc hi
  refine ⟨Nat.card_pos, ?_⟩
  calc Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) := Nat.card_le_card_of_injective enc hi
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
        rw [Finite.card_option, 𝕆 { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩, invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl : _ ≃ Σ x : F, {y : F // W.Equation x y} }, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
        gcongr with x
        let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
        have qd : q.natDegree = 2 := by unfold q; compute_degree!
        have qn : q ≠ 0 := fun h ↦ by simp [h] at qd
        have hs : Nat.card {y : F // W.Equation x y} ≤ q.roots.toFinset.card := by
          rw [𝕎, ← card_univ, ← card_image_of_injective _ Subtype.val_injective]
          exact card_le_card fun y hy ↦ by
            obtain ⟨⟨y, h'⟩, _, rfl⟩ := mem_image.mp hy
            rw [Multiset.mem_toFinset, mem_roots qn, IsRoot.def]; rw [W.equation_iff] at h'
            simp only [q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]; linear_combination h'
        exact hs.trans ((Multiset.toFinset_card_le _).trans ((card_roots' q).trans qd.le))
    _ = 2 * Nat.card F + 1 := by simp [mul_comm]

end

private def ω₁ (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ := |(f n : ℝ)| / (n : ℝ) ^ t
private def ω₂ (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) : Prop := ∀ S : Finset ℕ, ∑ n ∈ S, ω₁ t f n ≤ B

lemma ω₃ (t : ℝ) : ω₂ t 1 1 := fun S ↦ by
  have he (n : ℕ) : ω₁ t 1 n = if n = 1 then 1 else 0 := by by_cases h : n = 1 <;> simp [ω₁, h]
  simp_rw [he]; simp; split <;> norm_num

lemma ω₄ {t B D : ℝ} {f g : ArithmeticFunction ℤ} (hf : ω₂ t f B) (hg : ω₂ t g D) : ω₂ t (f * g) (B * D) := fun S ↦ by
  let H (p : ℕ × ℕ) := ω₁ t f p.1 * ω₁ t g p.2; let P := S.biUnion Nat.divisorsAntidiagonal
  calc _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ by
        unfold ω₁; rw [ArithmeticFunction.mul_apply, Int.cast_sum]
        refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
        rw [sum_div]; exact sum_congr rfl fun p hp ↦ by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]; unfold H ω₁; ring
    _ = ∑ p ∈ P, H p := (sum_biUnion fun _ _ _ _ h ↦ disjoint_left.mpr fun _ hi hj ↦ h ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)).symm
    _ ≤ ∑ p ∈ (P.image Prod.fst) ×ˢ (P.image Prod.snd), H p :=
        𝕊 (fun _ hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) fun _ _ _ ↦ mul_nonneg (by unfold ω₁; positivity) (by unfold ω₁; positivity)
    _ = (∑ i ∈ P.image Prod.fst, ω₁ t f i) * ∑ j ∈ P.image Prod.snd, ω₁ t g j := by rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by unfold ω₁; positivity) (by simpa using hf ∅)

lemma ω₅ (G : PowerSeries ℤ) (a b : ℤ) (q : ℕ) (hq : 1 < q) (t : ℝ)
    (hG : G * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1)
    (hu : |(a : ℝ)| * (q : ℝ) ^ (-t) + |(b : ℝ)| * ((q : ℝ) ^ (-t)) ^ 2 < 1) :
    ω₂ t (𝕁 q G) (1 - (|(a : ℝ)| * (q : ℝ) ^ (-t) + |(b : ℝ)| * ((q : ℝ) ^ (-t)) ^ 2))⁻¹ := by
  rw [show ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]] at hG
  have c0 : G.coeff 0 = 1 := by simpa using congrArg (PowerSeries.coeff 0) hG
  have c1 : G.coeff 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hG
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, pow_two, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, c0] at h
    simp only [one_ne_zero, ↓reduceIte, one_mul, add_zero] at h; linarith
  have c2 : ∀ m, G.coeff (m + 2) = a * G.coeff (m + 1) - b * G.coeff m := fun m ↦ by
    have h := congrArg (PowerSeries.coeff (m + 2)) hG
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, pow_two] at h
    rw [if_neg (by omega)] at h; linarith
  set r : ℝ := (q : ℝ) ^ (-t); set A : ℝ := |(a : ℝ)|; set B : ℝ := |(b : ℝ)|
  let f m : ℝ := |(G.coeff m : ℝ)| * r ^ m
  have f0 : f 0 = 1 := by simp [f, c0]
  have f1 : f 1 = A * r := by simp [f, c1, A]
  have f2 : ∀ m, f (m + 2) ≤ A * r * f (m + 1) + B * r ^ 2 * f m := fun m ↦ by
    have : |(G.coeff (m + 2) : ℝ)| ≤ A * |(G.coeff (m + 1) : ℝ)| + B * |(G.coeff m : ℝ)| := by
      rw [c2 m]; push_cast; exact (abs_sub _ _).trans (by simp only [abs_mul]; rfl)
    calc f (m + 2) ≤ (A * |(G.coeff (m + 1) : ℝ)| + B * |(G.coeff m : ℝ)|) * r ^ (m + 2) := by dsimp [f]; gcongr
      _ = A * r * f (m + 1) + B * r ^ 2 * f m := by dsimp [f]; ring
  have hN : ∀ N, ∑ m ∈ range (N + 1), f m ≤ (1 - (A * r + B * r ^ 2))⁻¹ := fun N ↦ by
    set S := ∑ m ∈ range (N + 1), f m
    have hl : S ≤ 1 + (A * r + B * r ^ 2) * S := by
      cases N with
      | zero =>
        rw [show S = 1 by simp [S, f0]]
        have : 0 ≤ A * r + B * r ^ 2 := by positivity
        linarith
      | succ N' =>
        have h1 : S = 1 + A * r * f 0 + ∑ m ∈ range N', f (m + 2) := by simp only [S, sum_range_succ', f0, f1]; ring
        have h2 : f 0 + ∑ m ∈ range N', f (m + 1) ≤ S := by
          rw [show f 0 + ∑ m ∈ range N', f (m + 1) = ∑ m ∈ range (N' + 1), f m by rw [sum_range_succ', add_comm]]
          exact 𝕊 (range_mono (by omega)) fun _ _ _ ↦ by positivity
        have h3 : ∑ m ∈ range N', f m ≤ S := 𝕊 (range_mono (by omega)) fun _ _ _ ↦ by positivity
        calc S ≤ 1 + A * r * f 0 + ∑ m ∈ range N', (A * r * f (m + 1) + B * r ^ 2 * f m) := by rw [h1]; gcongr with m; exact f2 m
          _ = 1 + A * r * (f 0 + ∑ m ∈ range N', f (m + 1)) + B * r ^ 2 * ∑ m ∈ range N', f m := by rw [𝕌, ← mul_sum, ← mul_sum]; ring
          _ ≤ 1 + (A * r + B * r ^ 2) * S := by nlinarith [show 0 ≤ A * r by positivity, show 0 ≤ B * r ^ 2 by positivity]
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hu)]; linarith
  intro S; let N := S.sup id; let T := S.filter fun n ↦ n ∈ Set.range (q ^ ·)
  calc ∑ n ∈ S, ω₁ t (𝕁 q G) n
      = ∑ n ∈ T, ω₁ t (𝕁 q G) n := (sum_subset (filter_subset _ _) fun n hn hnot ↦ by
          simp [ω₁, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ fun h ↦ hnot (mem_filter.mpr ⟨hn, h⟩)]).symm
    _ ≤ ∑ n ∈ (range (N + 1)).image (q ^ ·), ω₁ t (𝕁 q G) n :=
        𝕊 (fun n hn ↦ by
          obtain ⟨hnS, m, rfl⟩ := mem_filter.mp hn
          have := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq m)).le
          have : q ^ m ≤ N := le_sup (f := id) hnS
          exact mem_image.mpr ⟨m, mem_range.mpr (by omega), rfl⟩) fun _ _ _ ↦ by unfold ω₁; positivity
    _ = ∑ m ∈ range (N + 1), f m := by
        rw [sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective hq h]
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [ω₁, ofPowerSeries_apply_pow hq, Nat.cast_pow, f, r, div_eq_mul_inv]
        congr 1; rw [← rpow_neg (by positivity), ← rpow_natCast, ← rpow_mul (by positivity), mul_comm, rpow_mul (by positivity), rpow_natCast]
    _ ≤ _ := hN N

lemma ω₆ (E : WeierstrassCurve ℚ) (v : ℍ (𝓞 ℚ)) {t : ℝ} (ht : 3 / 2 < t) :
    ω₂ t ((E.baseChange (α₀ v)).localEulerFactor (ι₀ v))
      (1 + max 68 (24 * (100 : ℝ) ^ (t - 1 / 2)) * ((v.asIdeal.absNorm : ℝ) ^ (t - 1 / 2))⁻¹) := by
  set q := v.asIdeal.absNorm; set M := max 68 (24 * (100 : ℝ) ^ (t - 1 / 2))
  let R := ι₀ v; let W := E.baseChange (α₀ v); let k := Δ R
  have : Finite k := Finite.of_equiv _ (γ₃ (K := ℚ) v).toEquiv; let _ := Fintype.ofFinite k
  have hc : Nat.card k = q := γ₄ v; have hp : q.Prime := (γ₅ v).1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hqp : (0 : ℝ) < q := by linarith
  have hpf : ∃ a b : ℤ, W.localPolynomial R = 1 - C a * X + C b * X ^ 2 ∧
      |(a : ℝ)| ≤ (q : ℝ) ∧ |(b : ℝ)| ≤ (q : ℝ) ∧ (100 ≤ q → |(a : ℝ)| ≤ 33 * sqrt q) := by
    by_cases hg : (W.minimal R).HasGoodReduction R
    · let E' := (W.minimal R).reduction R
      have : E'.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
      refine ⟨(Nat.card k : ℤ) + 1 - Nat.card E'.toAffine.Point, Nat.card k, by simp only [localPolynomial, hg, ↓reduceIte]; rfl, ?_, by rw [hc]; simp [abs_of_nonneg hqp.le], ?_⟩
      · have ⟨lo, hi⟩ := τ₃ E'.toAffine; rw [hc, abs_le]; push_cast
        have : (1 : ℝ) ≤ Nat.card E'.toAffine.Point := by exact_mod_cast lo
        have : (Nat.card E'.toAffine.Point : ℝ) ≤ 2 * q + 1 := by rw [← hc]; exact_mod_cast hi
        constructor <;> linarith
      · intro h1; have fc : Fintype.card k = q := by rw [← 𝕎, hc]
        have hf := τ₂ (fc.symm ▸ hp) (fc.symm ▸ h1) E'.toAffine; rw [fc] at hf; rw [hc]; push_cast; exact hf
    · have hb : ∃ a : ℤ, |(a : ℝ)| ≤ 1 ∧ W.localPolynomial R = 1 - C a * X + C 0 * X ^ 2 := by
        simp only [localPolynomial, hg, ↓reduceIte]; split_ifs
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨-1, by simp, by simp⟩
        · exact ⟨0, by simp, by simp⟩
      obtain ⟨a, ha1, hP⟩ := hb
      have : (1 : ℝ) ≤ sqrt q := le_sqrt (by norm_num) hqp.le |>.mpr (by linarith)
      exact ⟨a, 0, hP, ha1.trans (by linarith), by simp [hqp.le], fun _ ↦ by linarith⟩
  obtain ⟨a, b, hP, hat, hba, ha1⟩ := hpf
  have hGm : W.localPowerSeries R * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 :=
    hP ▸ PowerSeries.invOfUnit_mul _ _ (by rw [hP]; simp)
  set r : ℝ := (q : ℝ) ^ (-t); set u : ℝ := |(a : ℝ)| * r + |(b : ℝ)| * r ^ 2; set w : ℝ := ((q : ℝ) ^ (t - 1 / 2))⁻¹
  have hr1 : (q : ℝ) * r = (q : ℝ) ^ (1 - t) := by dsimp [r]; rw [← rpow_one_add' hqp.le (by linarith)]; ring_nf
  have hr2 : (q : ℝ) * r ^ 2 = (q : ℝ) ^ (1 - 2 * t) := by dsimp [r]; rw [← rpow_natCast, ← rpow_mul hqp.le, ← rpow_one_add' hqp.le (by push_cast; linarith)]; ring_nf
  have hul : u < 24 / 25 := by
    have h1 := (𝔼 (by linarith : (1 : ℝ) ≤ q) (by linarith : 1 - t ≤ -(1 / 2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))
    have h2 : (q : ℝ) ^ (1 - 2 * t) ≤ 1 / 4 := ((𝔼 (by linarith : (1 : ℝ) ≤ q) (by linarith : 1 - 2 * t ≤ -(2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))).trans (by norm_num)
    have hs : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 71 / 100 := by
      rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_lt_comm₀ (by positivity) (by norm_num), lt_sqrt (by norm_num)]; norm_num
    have : u ≤ (q : ℝ) ^ (1 - t) + (q : ℝ) ^ (1 - 2 * t) := by rw [← hr1, ← hr2]; dsimp [u]; gcongr
    linarith
  have hl := ω₅ (W.localPowerSeries R) a b q hp.one_lt t hGm (by linarith)
  change ω₂ t (𝕁 (Nat.card k) (W.localPowerSeries R)) _; rw [hc]; intro S; refine (hl S).trans ?_; have : 0 ≤ w := by positivity
  by_cases h1 : 100 ≤ q
  · have we : sqrt q * r = w := by dsimp [r, w]; rw [sqrt_eq_rpow, ← rpow_add hqp, ← rpow_neg hqp.le]; congr 1; ring
    have : |(a : ℝ)| * r ≤ 33 * w := (mul_le_mul_of_nonneg_right (ha1 h1) (by positivity)).trans_eq (by rw [mul_assoc, we])
    have : |(b : ℝ)| * r ^ 2 ≤ w := (mul_le_mul_of_nonneg_right hba (by positivity)).trans
      (hr2.trans_le ((𝔼 (by linarith) (by linarith : 1 - 2 * t ≤ -(t - 1 / 2))).trans_eq (rpow_neg hqp.le _)))
    have : w ≤ 1 / 100 := by
      simpa [w, one_div] using inv_anti₀ (by norm_num) ((by exact_mod_cast h1 : (100 : ℝ) ≤ q).trans ((rpow_one _).symm.trans_le (𝔼 (by linarith) (by linarith))))
    have : (1 - u)⁻¹ ≤ 1 + 68 * w := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : (1 - 34 * w) * (1 + 68 * w) ≤ (1 - u) * (1 + 68 * w) := by gcongr; linarith
      nlinarith
    have : 68 ≤ M := le_max_left _ _; nlinarith
  · have : (1 - u)⁻¹ ≤ 25 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have wg : ((100 : ℝ) ^ (t - 1 / 2))⁻¹ ≤ w := inv_anti₀ (by positivity) (rpow_le_rpow hqp.le (by exact_mod_cast (by omega : q ≤ 100)) (by linarith))
    have : 24 ≤ M * w := (show (24 : ℝ) = (24 * (100 : ℝ) ^ (t - 1 / 2)) * ((100 : ℝ) ^ (t - 1 / 2))⁻¹ by field_simp).trans_le
      (mul_le_mul (le_max_right _ _) wg (by positivity) (by positivity))
    linarith

theorem sol :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ),
      3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := by
  intro E _ s hs
  let t := s.re; let q (v : ℍ (𝓞 ℚ)) := v.asIdeal.absNorm; let M := max 68 (24 * (100 : ℝ) ^ (t - 1 / 2))
  let F (v : ℍ (𝓞 ℚ)) := (E.baseChange (α₀ v)).localEulerFactor (ι₀ v)
  let b (v : ℍ (𝓞 ℚ)) := M * ((q v : ℝ) ^ (t - 1 / 2))⁻¹
  have hb (v) : 0 ≤ b v := by dsimp [b, M]; positivity
  have sb : Summable b := ((summable_nat_rpow_inv.mpr (by linarith : 1 < t - 1 / 2)).comp_injective γ₆).mul_left M
  have : Northcott q := ⟨fun n ↦ (Set.finite_le_nat n).preimage γ₆.injOn⟩
  have st : ∀ n, ∀ᶠ T : Finset (ℍ (𝓞 ℚ)) in atTop, (∏ v ∈ T, F v) n = E.LFunction n := by
    have e : F = fun v ↦ 𝕁 (q v) ((E.baseChange (α₀ v)).localPowerSeries (ι₀ v)) := by ext v n; simp only [F, localEulerFactor, γ₄, q]
    change ∀ n, ∀ᶠ T in atTop, (∏ v ∈ T, F v) n = eulerProduct F n
    rw [e]; exact tendsTo_eulerProduct_ofPowerSeries q _ fun _ ↦ by simp [localPowerSeries]
  have pr (T : Finset (ℍ (𝓞 ℚ))) : ω₂ t (∏ v ∈ T, F v) (∏ v ∈ T, (1 + b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using ω₃ t
    | insert v T hv ih => rw [prod_insert hv, prod_insert hv]; exact ω₄ (ω₆ E v hs) ih
  have gl : ω₂ t E.LFunction (exp (∑' v, b v)) := fun S ↦ by
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ st n).exists
    calc ∑ n ∈ S, ω₁ t E.LFunction n = ∑ n ∈ S, ω₁ t (∏ v ∈ T, F v) n := sum_congr rfl fun n hn ↦ by simp only [ω₁, hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := pr T S
      _ ≤ exp (∑ v ∈ T, b v) := prod_one_add_le_exp_sum T hb
      _ ≤ exp (∑' v, b v) := exp_le_exp.mpr (sb.sum_le_tsum T fun v _ ↦ hb v)
  refine summable_norm_iff.mp ((summable_of_sum_le (fun _ ↦ by unfold ω₁; positivity) gl).congr fun n ↦ ?_)
  rw [LSeries.norm_term_eq]; by_cases h : n = 0 <;> simp [ω₁, h, Complex.norm_intCast, t]

end

end OMA_WEAKBSD_LS

theorem LaplaceCMBridge.summability : LaplaceCMBridge.BridgeSummable :=
  OMA_WEAKBSD_LS.sol


/- Field descent, model transport, and continuation for the two CM families. -/

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

private theorem map_to_rat {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 1) : Nonempty (K ≃+* ℚ) :=
  ⟨(RingEquiv.ofBijective (algebraMap ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hK)).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e722803/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.lean (via LTS Wiki)
private theorem continuation_map_iff {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃+* K') (W : WeierstrassCurve K)
    [W.IsElliptic] (L : ℂ → ℂ) :
    HasseWeil.HasMeromorphicContinuation (W.map e.toRingHom) L ↔
      HasseWeil.HasMeromorphicContinuation W L := by
  unfold HasseWeil.HasMeromorphicContinuation WeierstrassCurve.LSeries
  rw [LFunction_eq_of_ringEquiv e W]

private theorem localPolynomial_smul {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  let A := (W.exists_isMinimal R).choose
  let B := ((C • W).exists_isMinimal R).choose
  let D := B * C * A⁻¹
  have hD : D • W.minimal R = (C • W).minimal R := by
    change (B * C * A⁻¹) • (A • W) = B • (C • W)
    simp only [mul_smul, inv_smul_smul]
  have : (W.minimal R).IsElliptic := inferInstanceAs (A • W).IsElliptic
  have : IsMinimal R (D • W.minimal R) := hD.symm ▸ inferInstance
  classical
  let poly (E : WeierstrassCurve K) [IsMinimal R E] : Polynomial ℤ :=
    let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := q + 1 - Nat.card (E.reduction R).toAffine.Point
    if E.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
    else if E.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
    else if E.HasMultiplicativeReduction R then 1 + Polynomial.X
    else 1
  have congr_poly (E F : WeierstrassCurve K) [IsMinimal R E] [IsMinimal R F]
      (h : E = F) : poly E = poly F := by subst F; rfl
  change poly ((C • W).minimal R) = poly (W.minimal R)
  exact (congr_poly _ _ hD.symm).trans
    (localPolynomial_eq_of_isMinimal_variableChange (W.minimal R) D).symm

private theorem lFunction_smul {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  have hmap : (C • W).baseChange (v.adicCompletion K) =
      C.map (algebraMap K (v.adicCompletion K)) • W.baseChange (v.adicCompletion K) :=
    (map_variableChange _ _ _).symm
  have : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  rw [hmap, localPolynomial_smul]

private theorem continuation_smul_iff {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (L : ℂ → ℂ) :
    HasseWeil.HasMeromorphicContinuation (C • W) L ↔
      HasseWeil.HasMeromorphicContinuation W L := by
  unfold HasseWeil.HasMeromorphicContinuation WeierstrassCurve.LSeries
  rw [lFunction_smul W C]

private theorem short_coeff_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF] :
    (W.j = 0 → W.a₄ = 0) ∧ (W.j = 1728 → W.a₆ = 0) := by
  have hΔ := W.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  have hden := right_ne_zero_of_mul hΔ
  constructor
  · intro h
    rw [j_of_isShortNF, div_eq_iff hden, zero_mul] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
  · intro h
    rw [j_of_isShortNF, div_eq_iff hden] at h
    have hs : (-46656 : ℚ) * W.a₆ ^ 2 = 0 := by linear_combination h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs).resolve_left (by norm_num))

-- The integral coefficients are obtained by scaling with a common denominator.
private theorem short_integral (W : WeierstrassCurve ℚ) [W.IsShortNF] :
    ∃ (D : VariableChange ℚ) (A B : ℤ), D • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let d := W.a₄.den * W.a₆.den
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero W.a₄.den_ne_zero W.a₆.den_ne_zero)
  let D : VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hd)⁻¹, 0, 0, 0⟩
  have hu : (↑D.u⁻¹ : ℚ) = d := by simp [D]
  let A : ℤ := (d : ℤ) ^ 3 * (W.a₄.num * (W.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W.a₆.num * (W.a₄.den : ℤ))
  refine ⟨D, A, B, ?_⟩
  ext
  · simp [variableChange_a₁, D]
  · simp [variableChange_a₂, D]
  · simp [variableChange_a₃, D]
  · have hd' : (W.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W.a₄.den_ne_zero
    have ha : (W.a₄.den : ℚ) * W.a₄ = W.a₄.num := by
      rw [mul_comm]
      exact ((div_eq_iff hd').mp W.a₄.num_div_den).symm
    simp only [variableChange_a₄, hu, D, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), A, d]
    push_cast
    linear_combination ((W.a₄.den : ℚ) ^ 3 * (W.a₆.den : ℚ) ^ 4) * ha
  · have hd' : (W.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W.a₆.den_ne_zero
    have hb : (W.a₆.den : ℚ) * W.a₆ = W.a₆.num := by
      rw [mul_comm]
      exact ((div_eq_iff hd').mp W.a₆.num_div_den).symm
    simp only [variableChange_a₆, hu, D, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), B, d]
    push_cast
    linear_combination ((W.a₄.den : ℚ) ^ 6 * (W.a₆.den : ℚ) ^ 5) * hb



namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ B : ℤ, B ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)


def H2 : Prop := ∀ A : ℤ, A ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)


section Helpers

private theorem cm_j_zero (h1 : H1) (B : ℤ) (hB : B ≠ 0) :
    ∃ L, HasseWeil.HasMeromorphicContinuation
      (⟨0, 0, 0, 0, (B : ℚ)⟩ : WeierstrassCurve ℚ) L := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
  have hshort : E.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF]
    simp [E, hBq]
  obtain ⟨W, ⟨D, hD⟩, N, hN, f, hf⟩ := h1 B hB
  obtain ⟨⟨hf1, hfmul, hfgood, hfbad⟩, hfa⟩ := hf
  beta_reduce at hf1 hfmul hfgood hfbad hfa
  have hDE : D • E = W.map (Int.castRingHom ℚ) := hD
  obtain ⟨L, _, hL, _⟩ := LaplaceCMBridge.meromorphic_of_modular_model
    LaplaceCMBridge.goodReduction LaplaceCMBridge.summability E W D hDE
    N hN f hf1 hfmul hfgood hfbad hfa
  exact ⟨L, hL⟩


private theorem cm_j_1728 (h2 : H2) (A : ℤ) (hA : A ≠ 0) :
    ∃ L, HasseWeil.HasMeromorphicContinuation
      (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ) L := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
  have hshort : E.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF]
    simp [E, hAq]
  obtain ⟨W, ⟨D, hD⟩, N, hN, f, hf⟩ := h2 A hA
  obtain ⟨⟨hf1, hfmul, hfgood, hfbad⟩, hfa⟩ := hf
  beta_reduce at hf1 hfmul hfgood hfbad hfa
  have hDE : D • E = W.map (Int.castRingHom ℚ) := hD
  obtain ⟨L, _, hL, _⟩ := LaplaceCMBridge.meromorphic_of_modular_model
    LaplaceCMBridge.goodReduction LaplaceCMBridge.summability E W D hDE
    N hN f hf1 hfmul hfgood hfbad hfa
  exact ⟨L, hL⟩


end Helpers

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1.H1 := by
  intro h1 h2
  intro K _ _ _ W _ hK hj
  obtain ⟨e⟩ := map_to_rat hK
  let V := W.map e.toRingHom
  have : V.IsElliptic := inferInstance
  have hjV : V.j = 0 ∨ V.j = 1728 := by
    change (W.map e.toRingHom).j = 0 ∨ (W.map e.toRingHom).j = 1728
    rw [map_j]
    rcases hj with h | h
    · left
      rw [h, map_zero]
    · right
      rw [h]
      exact map_natCast e.toRingHom 1728
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  let C := V.toShortNF
  let S := C • V
  have : S.IsElliptic := inferInstanceAs (C • V).IsElliptic
  have : S.IsShortNF := V.toShortNF_spec
  obtain ⟨D, A, B, hD⟩ := short_integral S
  let T : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hDT : D • S = T := hD
  have : (D • S).IsElliptic := inferInstance
  have : T.IsElliptic := hDT ▸ ‹(D • S).IsElliptic›
  have : T.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hjT : T.j = 0 ∨ T.j = 1728 := by
    have hjEq : T.j = V.j := by
      have hEq : (D • S).j = T.j := by congr
      rw [← hEq, variableChange_j]
      exact variableChange_j V C
    rwa [hjEq]
  have hnonzero : ¬ (A = 0 ∧ B = 0) := by
    rintro ⟨rfl, rfl⟩
    exact T.isUnit_Δ.ne_zero (by norm_num [Δ_of_isShortNF, T])
  suffices hT : ∃ L, HasseWeil.HasMeromorphicContinuation T L by
    obtain ⟨L, hL⟩ := hT
    have hLS := (continuation_smul_iff S D L).mp (hDT.symm ▸ hL)
    exact ⟨L, (continuation_map_iff e W L).mp ((continuation_smul_iff V C L).mp hLS)⟩
  rcases hjT with hj0 | hj1728
  · have hA : A = 0 := by
      have h : (A : ℚ) = 0 := (short_coeff_zero T).1 hj0
      exact_mod_cast h
    have hB : B ≠ 0 := fun hB => hnonzero ⟨hA, hB⟩
    simpa [T, hA] using cm_j_zero h1 B hB
  · have hB : B = 0 := by
      have h : (B : ℚ) = 0 := (short_coeff_zero T).2 hj1728
      exact_mod_cast h
    have hA : A ≠ 0 := fun hA => hnonzero ⟨hA, hB⟩
    simpa [T, hB] using cm_j_1728 h2 A hA



end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H1_R1

end
