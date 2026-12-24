import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R2
import Mathlib

namespace OMA.P_weakBSD_NumberField_R2_H1_R1_H2_R2_H1

open ArithmeticFunction IsDedekindDomain NumberField Polynomial MeasureTheory Set Filter Metric
open scoped Topology BigOperators ENNReal

section LFunctionBound

private lemma card_point_bounds {κ : Type*} [Field κ] [Finite κ]
    (W : WeierstrassCurve.Affine κ) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 1 + 2 * Nat.card κ := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have hfin_sub : Finite {xy : κ × κ // W.Nonsingular xy.1 xy.2} := inferInstance
  have hfin_opt : Finite (WithZero {xy : κ × κ // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : κ × κ // W.Nonsingular xy.1 xy.2}))
  have hfin : Finite W.Point := Finite.of_equiv _ W.nonsingularPointEquiv.symm
  let : Fintype W.Point := Fintype.ofFinite W.Point
  constructor
  · have : Nonempty W.Point := ⟨.zero⟩
    exact Nat.card_pos
  · have heq : Nat.card W.Point = Nat.card {xy : κ × κ // W.Nonsingular xy.1 xy.2} + 1 := by
      rw [Nat.card_congr W.nonsingularPointEquiv]
      change Nat.card (Option {xy : κ × κ // W.Nonsingular xy.1 xy.2}) = _
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
    rw [heq]
    suffices h : Nat.card {xy : κ × κ // W.Nonsingular xy.1 xy.2} ≤ 2 * Nat.card κ by omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard : Fintype.card {xy : κ × κ // W.Nonsingular xy.1 xy.2} =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.Nonsingular x y)).card := by
      rw [Fintype.card_subtype]
      have hprod : (Finset.univ.filter fun xy : κ × κ => W.Nonsingular xy.1 xy.2) =
          Finset.univ.biUnion (fun x : κ =>
            (Finset.univ.filter fun y : κ => W.Nonsingular x y).map
              ⟨fun y => (x, y), fun y₁ y₂ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨_, _, h, hxy⟩ => by cases hxy; exact h⟩
      rw [hprod, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hcard]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.Nonsingular x y)).card
        ≤ ∑ _x : κ, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hne : (Finset.univ.filter (fun y : κ => W.Nonsingular x y)).Nonempty
          · obtain ⟨y₀, hy₀⟩ := hne
            have hy₀_eq : W.Equation x y₀ := (Finset.mem_filter.mp hy₀).2.1
            have hsub : Finset.univ.filter (fun y : κ => W.Nonsingular x y) ⊆ {y₀, W.negY x y₀} := by
              intro y hy
              have hy_eq : W.Equation x y := (Finset.mem_filter.mp hy).2.1
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hneg : y = W.negY x y₀
              · exact Or.inr hneg
              · exact Or.inl (WeierstrassCurve.Affine.Y_eq_of_Y_ne hy_eq hy₀_eq rfl hneg)
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le 2
      _ = 2 * Fintype.card κ := by simp [mul_comm]

private lemma invOfUnit_quad_coeff_bound (a q : ℤ) (hq : 0 ≤ q) (ha : |a| ≤ q) :
    let P : ℤ[X] := 1 - C a * X + C q * X ^ 2
    ∀ k : ℕ, |(PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k| ≤ (q + 1) ^ k := by
  intro P
  set S : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simpa [S, Units.val_one] using PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) (1 : ℤˣ) hP0
  have hC : ∀ (z : ℤ) (k : ℕ), (z : ℤ[X]).coeff (k + 1) = 0 := fun z k => by
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C]; simp
  have hP_coeff : ∀ j : ℕ, (P : PowerSeries ℤ).coeff j =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then q else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | _ | j <;>
      simp [P, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, hC]
  have h0 : S.coeff 0 = 1 := by
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  have h1 : S.coeff 1 = a := by
    have := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0)] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P : PowerSeries ℤ).coeff i * S.coeff j),
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_zero, hP_coeff 0, hP_coeff 1, h0] at this
    simp at this
    linarith
  have hrec : ∀ k : ℕ, S.coeff (k + 2) = a * S.coeff (k + 1) - q * S.coeff k := by
    intro k
    have := congrArg (PowerSeries.coeff (k + 2)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k + 2 ≠ 0)] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P : PowerSeries ℤ).coeff i * S.coeff j)] at this
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at this
    have hrest : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 3) * S.coeff (k + 2 - (x + 3)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hP_coeff (x + 3)]
      simp
    simp only [Nat.sub_zero, hP_coeff 0, hP_coeff 1, hP_coeff 2, ↓reduceIte, one_ne_zero,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at this
    have hsum' : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 1 + 1 + 1) * S.coeff (k + 2 - (x + 1 + 1 + 1)) = 0 := hrest
    rw [hsum'] at this
    have hs1 : k + 2 - 1 = k + 1 := by omega
    have hs2 : k + 2 - 2 = k := by omega
    rw [hs1, hs2] at this
    linarith
  intro k
  induction k using Nat.twoStepInduction with
  | zero => rw [h0]; simp
  | one => rw [h1, pow_one]; linarith [ha]
  | more k ih0 ih1 =>
    rw [hrec k]
    calc |a * S.coeff (k + 1) - q * S.coeff k|
        ≤ |a * S.coeff (k + 1)| + |q * S.coeff k| := abs_sub _ _
      _ = |a| * |S.coeff (k + 1)| + q * |S.coeff k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq]
      _ ≤ q * (q + 1) ^ (k + 1) + q * (q + 1) ^ k := by
          have h1' := mul_le_mul ha ih1 (abs_nonneg _) hq
          have h2' := mul_le_mul_of_nonneg_left ih0 hq
          linarith
      _ ≤ (q + 1) ^ (k + 2) := by
          have hpow : (0 : ℤ) ≤ (q + 1) ^ k := pow_nonneg (by omega) k
          have hfac : q * (q + 1) ^ (k + 1) + q * (q + 1) ^ k = (q * (q + 1) + q) * (q + 1) ^ k := by ring
          have hrhs : (q + 1) ^ (k + 2) = (q + 1) ^ 2 * (q + 1) ^ k := by ring
          rw [hfac, hrhs]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hpow

private lemma invOfUnit_lin_coeff_bound (c : ℤ) (hc : |c| ≤ 1) :
    let P : ℤ[X] := 1 + C c * X
    ∀ k : ℕ, |(PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k| ≤ 1 := by
  intro P
  set S : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simpa [S, Units.val_one] using PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) (1 : ℤˣ) hP0
  have hC : ∀ (z : ℤ) (k : ℕ), (z : ℤ[X]).coeff (k + 1) = 0 := fun z k => by
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C]; simp
  have hP_coeff : ∀ j : ℕ, (P : PowerSeries ℤ).coeff j =
      if j = 0 then 1 else if j = 1 then c else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | j <;>
      simp [P, Polynomial.coeff_one, Polynomial.coeff_X, hC]
  intro k
  induction k with
  | zero =>
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff] at this
    rw [this]; norm_num
  | succ k ih =>
    have := congrArg (PowerSeries.coeff (k + 1)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k + 1 ≠ 0)] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P : PowerSeries ℤ).coeff i * S.coeff j)] at this
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at this
    have hrest : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 2) * S.coeff (k + 1 - (x + 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hP_coeff (x + 2)]; simp
    simp only [Nat.sub_zero, hP_coeff 0, hP_coeff 1, ↓reduceIte, one_ne_zero] at this
    have hrest' : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 1 + 1) * S.coeff (k + 1 - (x + 1 + 1)) = 0 := hrest
    rw [hrest'] at this
    have hsk : S.coeff (k + 1) = -c * S.coeff k := by
      have hs1 : k + 1 - 1 = k := by omega
      rw [hs1] at this
      linarith
    rw [hsk, abs_mul, abs_neg]
    calc |c| * |S.coeff k| ≤ 1 * 1 := mul_le_mul hc ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma localPowerSeries_coeff_bound
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve K) (k : ℕ) :
    |(W.localPowerSeries R).coeff k| ≤ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1) ^ k := by
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
  have hq1 : (1 : ℤ) ≤ ((q : ℤ) + 1) ^ k := one_le_pow₀ (by omega)
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with h1 h2 h3
  · have hpts := card_point_bounds ((W.minimal R).reduction R).toAffine
    have ha : |((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ))| ≤ (q : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    exact invOfUnit_quad_coeff_bound _ (q : ℤ) hq0 ha k
  · have hlin : (1 - X : ℤ[X]) = 1 + C (-1 : ℤ) * X := by simp [sub_eq_add_neg]
    rw [hlin]
    exact (invOfUnit_lin_coeff_bound (-1) (by norm_num) k).trans hq1
  · have hlin : (1 + X : ℤ[X]) = 1 + C (1 : ℤ) * X := by simp
    rw [hlin]
    exact (invOfUnit_lin_coeff_bound 1 (by norm_num) k).trans hq1
  · have hlin : (1 : ℤ[X]) = 1 + C (0 : ℤ) * X := by simp
    rw [hlin]
    exact (invOfUnit_lin_coeff_bound 0 (by norm_num) k).trans hq1

private lemma localEulerFactor_abs_le_sq
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (IsLocalRing.ResidueField R)]
    (hq2 : 2 ≤ Nat.card (IsLocalRing.ResidueField R))
    (W : WeierstrassCurve K) (n : ℕ) :
    |(W.localEulerFactor R) n| ≤ (n : ℤ) ^ 2 ∧
      ((W.localEulerFactor R) n ≠ 0 → ∃ k, (Nat.card (IsLocalRing.ResidueField R)) ^ k = n) := by
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq1 : 1 < q := by omega
  unfold WeierstrassCurve.localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply hq1]
  by_cases hn : ∃ k, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [(Nat.pow_right_injective hq1).extend_apply]
    have hcb := localPowerSeries_coeff_bound R W k
    have hq_sq : (q : ℤ) + 1 ≤ (q : ℤ) ^ 2 := by nlinarith
    refine ⟨?_, fun _ => ⟨k, rfl⟩⟩
    calc |(W.localPowerSeries R).coeff k|
        ≤ ((q : ℤ) + 1) ^ k := hcb
      _ ≤ ((q : ℤ) ^ 2) ^ k := pow_le_pow_left₀ (by omega) hq_sq k
      _ = ((q ^ k : ℕ) : ℤ) ^ 2 := by push_cast; rw [← pow_mul, mul_comm, pow_mul]
  · rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    exact ⟨by simp, fun h => absurd rfl h⟩

private lemma residueField_equiv_quotient {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  let ψ : 𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (IsLocalRing.residue (p.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (p.adicCompletionIntegers K))
  have hval_alg : ∀ k : K, Valued.v (algebraMap K (p.adicCompletion K) k) = p.valuation K k :=
    fun k => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p k
  have hker : RingHom.ker ψ = p.asIdeal := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue _ (algebraMap (𝓞 K) (p.adicCompletionIntegers K) r) = 0 ↔ r ∈ p.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
        HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    have hv_eq : Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r)) =
        p.intValuation r := by
      rw [hval_alg, HeightOneSpectrum.valuation_of_algebraMap]
    change ¬ Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r)) = 1 ↔ r ∈ p.asIdeal
    rw [hv_eq]
    constructor
    · intro hne
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mp
        (lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one p r) hne)
    · intro hr
      exact ne_of_lt ((HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mpr hr)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {z : p.adicCompletion K | Valued.v (z - x.1) < 1} := by
      simpa using (Valued.isOpen_ball (R := p.adicCompletion K) 1).preimage
        (continuous_sub_right x.1)
    have hmem : x.1 ∈ {z : p.adicCompletion K | Valued.v (z - x.1) < 1} := by simp
    have hdense : DenseRange (algebraMap K (p.adicCompletion K)) :=
      HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) (K := K) (v := p)
    obtain ⟨q, hq_ball⟩ := hdense.exists_mem_open hopen ⟨x.1, hmem⟩
    have hq_dist : Valued.v (algebraMap K (p.adicCompletion K) q - x.1) < 1 := hq_ball
    have hq_le : p.valuation K q ≤ 1 := by
      rw [← hval_alg q]
      have h1 : algebraMap K (p.adicCompletion K) q =
          (algebraMap K (p.adicCompletion K) q - x.1) + x.1 := by ring
      rw [h1]
      exact (Valuation.map_add_le_max' _ _ _).trans
        (max_le hq_dist.le (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K p |>.mp x.2))
    obtain ⟨r, hr⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer p hq_le 1
    have hval_rq : p.valuation K (algebraMap (𝓞 K) K r - q) < 1 := by
      simpa using hr
    refine ⟨r, ?_⟩
    change IsLocalRing.residue _ (algebraMap (𝓞 K) (p.adicCompletionIntegers K) r) =
      IsLocalRing.residue _ x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval_sub : Valued.v ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) r - x : p.adicCompletionIntegers K) : p.adicCompletion K) < 1 := by
      have hcoe : ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) r - x : p.adicCompletionIntegers K) : p.adicCompletion K) =
          algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r - q) +
            (algebraMap K (p.adicCompletion K) q - x.1) := by
        change ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) r : p.adicCompletionIntegers K) : p.adicCompletion K) - x.1 = _
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply, map_sub]
        change algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r) - x.1 = _
        ring
      rw [hcoe]
      refine (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt ?_ hq_dist)
      change Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r - q)) < 1
      rwa [hval_alg]
    exact ne_of_lt hval_sub
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) ∧
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = Ideal.absNorm p.asIdeal ∧
      2 ≤ Ideal.absNorm p.asIdeal := by
  obtain ⟨eRes⟩ := residueField_equiv_quotient p
  have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
  have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := by
    intro h1
    exact p.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hcard_q : Nat.card (𝓞 K ⧸ p.asIdeal) = Ideal.absNorm p.asIdeal :=
    (Ideal.absNorm_apply p.asIdeal).symm
  have hfin_q : Finite (𝓞 K ⧸ p.asIdeal) := Nat.finite_of_card_ne_zero (hcard_q.symm ▸ hne0)
  have hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
    Finite.of_equiv (𝓞 K ⧸ p.asIdeal) eRes.toEquiv
  have hcard : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = Ideal.absNorm p.asIdeal := by
    rw [← Nat.card_congr eRes.toEquiv, hcard_q]
  exact ⟨hfin, hcard, by omega⟩

private lemma ideal_mul_eq_inf_of_coprime {R : Type*} [CommRing R] {I J : Ideal R}
    (h : IsCoprime I J) : I * J = I ⊓ J := by
  apply le_antisymm Ideal.mul_le_inf
  have hsup : I ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp h
  intro x hx
  have h1 : (1 : R) ∈ I ⊔ J := hsup.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := h1
  have hxu : u * x ∈ I * J := Ideal.mul_mem_mul hu hx.2
  have hxv : x * v ∈ I * J := Ideal.mul_mem_mul hx.1 hv
  have hxeq : x = u * x + x * v := by
    calc x = (u + v) * x := by rw [huv, one_mul]
      _ = u * x + x * v := by ring
  rw [hxeq]
  exact Ideal.add_mem _ hxu hxv

private lemma q_card_fiber_le {K : Type*} [Field K] [NumberField K]
    (N : ℕ) (hN : 2 ≤ N) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ p ∈ S, Ideal.absNorm p.asIdeal = N) :
    S.card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  have hle_each : ∀ p ∈ S, Ideal.span ({(N : 𝓞 K)} : Set (𝓞 K)) ≤ p.asIdeal := by
    intro p hp
    rw [Ideal.span_singleton_le_iff_mem]
    have hcard : Nat.card (𝓞 K ⧸ p.asIdeal) = N := by
      change Submodule.cardQuot p.asIdeal = N
      rw [← Ideal.absNorm_apply, hS p hp]
    have hfin_q : Finite (𝓞 K ⧸ p.asIdeal) := Nat.finite_of_card_ne_zero (by omega)
    have hpow : (Multiplicative.ofAdd (1 : 𝓞 K ⧸ p.asIdeal)) ^
        Nat.card (Multiplicative (𝓞 K ⧸ p.asIdeal)) = 1 :=
      pow_card_eq_one'
    rw [← Nat.card_congr Multiplicative.ofAdd, ← ofAdd_nsmul, ← ofAdd_zero] at hpow
    have hnsmul : Nat.card (𝓞 K ⧸ p.asIdeal) • (1 : 𝓞 K ⧸ p.asIdeal) = 0 :=
      Multiplicative.ofAdd.injective hpow
    rw [hcard, nsmul_eq_mul, mul_one] at hnsmul
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [map_natCast] using hnsmul)
  have hle_prod : ∀ t : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ p ∈ t, Ideal.span ({(N : 𝓞 K)} : Set (𝓞 K)) ≤ p.asIdeal) →
      Ideal.span ({(N : 𝓞 K)} : Set (𝓞 K)) ≤ ∏ p ∈ t, p.asIdeal := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert p t hp ih =>
      intro ht
      rw [Finset.prod_insert hp]
      have hcop : IsCoprime p.asIdeal (∏ r ∈ t, r.asIdeal) := by
        refine IsCoprime.prod_right fun r hr => ?_
        rw [Ideal.isCoprime_iff_sup_eq]
        have hne : p.asIdeal ≠ r.asIdeal := fun h => hp ((HeightOneSpectrum.ext h) ▸ hr)
        by_contra hne_top
        have h1 : p.asIdeal = p.asIdeal ⊔ r.asIdeal := p.isMaximal.eq_of_le hne_top le_sup_left
        have hle : r.asIdeal ≤ p.asIdeal := h1 ▸ le_sup_right
        exact hne (r.isMaximal.eq_of_le p.isMaximal.ne_top hle).symm
      rw [ideal_mul_eq_inf_of_coprime hcop]
      exact le_inf (ht p (Finset.mem_insert_self p t))
        (ih fun r hr => ht r (Finset.mem_insert_of_mem hr))
  have hdvd : Ideal.absNorm (∏ p ∈ S, p.asIdeal) ∣ Ideal.absNorm (Ideal.span ({(N : 𝓞 K)} : Set (𝓞 K))) :=
    Ideal.absNorm_dvd_absNorm_of_le (hle_prod S hle_each)
  rw [map_prod, Finset.prod_congr rfl (fun p hp => hS p hp), Finset.prod_const,
    Ideal.absNorm_span_natCast] at hdvd
  have hle_pow : N ^ S.card ≤ N ^ Module.finrank ℤ (𝓞 K) :=
    Nat.le_of_dvd (pow_pos (by omega) _) hdvd
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < N)).mp hle_pow

private lemma LFunction_abs_le_mul_pow4 {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(E.LFunction n : ℝ)| ≤ C * (n : ℝ) ^ 4 := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun p => Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))
  let F : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun p => (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun p => (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  have hq_props : ∀ p, Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) ∧
      q p = Ideal.absNorm p.asIdeal ∧ 2 ≤ q p := fun p => by
    obtain ⟨hf, hc, h2⟩ := residueField_card_eq_absNorm p
    exact ⟨hf, hc, by dsimp only [q]; rw [hc]; exact h2⟩
  have hq_north : Northcott q := by
    refine ⟨fun B => ?_⟩
    have hsub : {p : HeightOneSpectrum (𝓞 K) | q p ≤ B} ⊆
        ⋃ n ∈ Finset.Icc 2 B, {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal = n} := by
      intro p hp
      simp only [Set.mem_setOf_eq] at hp
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_setOf_eq]
      exact ⟨q p, ⟨(hq_props p).2.2, hp⟩, (hq_props p).2.1.symm⟩
    refine (Set.Finite.biUnion (Finset.finite_toSet (Finset.Icc 2 B)) fun n hn => ?_).subset hsub
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℤ (𝓞 K) + 1)
    have hle := q_card_fiber_le n hn2 S (fun p hp => hSsub (Finset.mem_coe.mpr hp))
    omega
  have hF0 : ∀ p, (F p).constantCoeff = 1 := by
    intro p
    change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
    have hP0 : PowerSeries.constantCoeff
        (((E.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K) : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
      unfold WeierstrassCurve.localPolynomial
      split_ifs <;> simp
    have hmul := PowerSeries.mul_invOfUnit _ (1 : ℤˣ) hP0
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul] at this
    exact this
  let d₀ : ℕ := Module.finrank ℤ (𝓞 K)
  have hsum2 : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  let C : ℝ := Real.exp (2 * (d₀ : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹)
  refine ⟨C, Real.exp_pos _, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q F hF0 n
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev
  have hEn : E.LFunction n = (∏ p ∈ s, f p) n := (hs s le_rfl).symm
  rw [hEn]
  have hprod_bound : ∀ t : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ m ∈ Finset.Icc 1 n, (|(∏ p ∈ t, f p) m| : ℝ) / (m : ℝ) ^ 4 ≤
        ∏ p ∈ t, (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have h1 : ∑ m ∈ Finset.Icc 1 n, (|(1 : ArithmeticFunction ℤ) m| : ℝ) / (m : ℝ) ^ 4 = 1 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro m _ hm1
          simp [ArithmeticFunction.one_apply_ne hm1]
        · intro h1n
          exfalso; apply h1n; simp; omega
      linarith
    | @insert p t hp ih =>
      rw [Finset.prod_insert hp]
      haveI : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := (hq_props p).1
      have hqp2 : 2 ≤ q p := (hq_props p).2.2
      have hfactor : ∑ a ∈ Finset.Icc 1 n, (|f p a| : ℝ) / (a : ℝ) ^ 4 ≤
          (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹ := by
        let r : ℝ := ((q p : ℝ) ^ 2)⁻¹
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r < 1 := by
          dsimp only [r]
          have hq2' : (2 : ℝ) ≤ (q p : ℝ) := by exact_mod_cast hqp2
          have : (1 : ℝ) < (q p : ℝ) ^ 2 := by nlinarith
          exact inv_lt_one_of_one_lt₀ this
        have hstep1 : ∑ a ∈ Finset.Icc 1 n, (|f p a| : ℝ) / (a : ℝ) ^ 4 ≤
            ∑ k ∈ Finset.range (n + 1), r ^ k := by
          have hsub : (Finset.Icc 1 n).filter (fun a => f p a ≠ 0) ⊆
              (Finset.range (n + 1)).image (fun k => (q p) ^ k) := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨haIcc, hne⟩
            have han : a ≤ n := (Finset.mem_Icc.mp haIcc).2
            obtain ⟨k, hk⟩ := (localEulerFactor_abs_le_sq (p.adicCompletionIntegers K) hqp2
              (E.baseChange (p.adicCompletion K)) a).2 hne
            refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hk⟩
            have hk' : (q p) ^ k = a := hk
            have hk_le : k < (q p) ^ k := Nat.lt_pow_self (by omega : 1 < q p)
            omega
          calc ∑ a ∈ Finset.Icc 1 n, (|f p a| : ℝ) / (a : ℝ) ^ 4
              = ∑ a ∈ (Finset.Icc 1 n).filter (fun a => f p a ≠ 0), (|f p a| : ℝ) / (a : ℝ) ^ 4 := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha_in ha => ?_
                simp only [Finset.mem_filter, not_and, not_not] at ha
                have h0 : f p a = 0 := ha ha_in
                simp [h0]
            _ ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a => f p a ≠ 0), ((a : ℝ) ^ 2)⁻¹ := by
                refine Finset.sum_le_sum fun a ha => ?_
                have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
                have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
                have hab : (|f p a| : ℝ) ≤ (a : ℝ) ^ 2 := by
                  exact_mod_cast (localEulerFactor_abs_le_sq (p.adicCompletionIntegers K) hqp2
                    (E.baseChange (p.adicCompletion K)) a).1
                rw [div_le_iff₀ (pow_pos ha_pos 4)]
                calc (|f p a| : ℝ) ≤ (a : ℝ) ^ 2 := hab
                  _ = ((a : ℝ) ^ 2)⁻¹ * (a : ℝ) ^ 4 := by field_simp
            _ ≤ ∑ a ∈ (Finset.range (n + 1)).image (fun k => (q p) ^ k), ((a : ℝ) ^ 2)⁻¹ := by
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ∑ k ∈ Finset.range (n + 1), r ^ k := by
                rw [Finset.sum_image (fun k₁ _ k₂ _ heq => Nat.pow_right_injective (by omega : 1 < q p) heq)]
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp only [r]
                rw [Nat.cast_pow, ← pow_mul, mul_comm k 2, pow_mul, inv_pow]
        have hgeom : ∑ k ∈ Finset.range (n + 1), r ^ k ≤ (1 - r)⁻¹ := by
          have h1mr : 0 < 1 - r := sub_pos.mpr hr1
          rw [geom_sum_eq hr1.ne, inv_eq_one_div]
          have hrew : (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
            have hne1 : 1 - r ≠ 0 := h1mr.ne'
            have hne2 : r - 1 ≠ 0 := by linarith
            field_simp [hne1, hne2]
            ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (n + 1)]) h1mr.le
        exact hstep1.trans hgeom
      have hconv : ∑ m ∈ Finset.Icc 1 n, (|(f p * ∏ r ∈ t, f r) m| : ℝ) / (m : ℝ) ^ 4 ≤
          (∑ a ∈ Finset.Icc 1 n, (|f p a| : ℝ) / (a : ℝ) ^ 4) *
          (∑ b ∈ Finset.Icc 1 n, (|(∏ r ∈ t, f r) b| : ℝ) / (b : ℝ) ^ 4) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (fun m => m.divisorsAntidiagonal) := by
          intro m₁ _ m₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          exact hne ((Nat.mem_divisorsAntidiagonal.mp hx₁).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hx₂).1)
        have hsub : (Finset.Icc 1 n).biUnion (fun m => m.divisorsAntidiagonal) ⊆
            Finset.Icc 1 n ×ˢ Finset.Icc 1 n := by
          intro ⟨a, b⟩ hx
          rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hmem⟩
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
          rcases Nat.mem_divisorsAntidiagonal.mp hmem with ⟨hab, hm0⟩
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hab; omega)
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hab; omega)
          have han : a ≤ n := by nlinarith
          have hbn : b ≤ n := by nlinarith
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, han⟩, Finset.mem_Icc.mpr ⟨hb1, hbn⟩⟩
        calc ∑ m ∈ Finset.Icc 1 n, (|(f p * ∏ r ∈ t, f r) m| : ℝ) / (m : ℝ) ^ 4
            ≤ ∑ m ∈ Finset.Icc 1 n, ∑ x ∈ m.divisorsAntidiagonal,
                ((|f p x.1| : ℝ) / (x.1 : ℝ) ^ 4) * ((|(∏ r ∈ t, f r) x.2| : ℝ) / (x.2 : ℝ) ^ 4) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [ArithmeticFunction.mul_apply]
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have htri : (|∑ x ∈ m.divisorsAntidiagonal, f p x.1 * (∏ r ∈ t, f r) x.2| : ℝ) ≤
                  ∑ x ∈ m.divisorsAntidiagonal, (|f p x.1| : ℝ) * (|(∏ r ∈ t, f r) x.2| : ℝ) := by
                have hZ : |∑ x ∈ m.divisorsAntidiagonal, f p x.1 * (∏ r ∈ t, f r) x.2| ≤
                    ∑ x ∈ m.divisorsAntidiagonal, |f p x.1| * |(∏ r ∈ t, f r) x.2| := by
                  calc |∑ x ∈ m.divisorsAntidiagonal, f p x.1 * (∏ r ∈ t, f r) x.2|
                      ≤ ∑ x ∈ m.divisorsAntidiagonal, |f p x.1 * (∏ r ∈ t, f r) x.2| := Finset.abs_sum_le_sum_abs _ _
                    _ = ∑ x ∈ m.divisorsAntidiagonal, |f p x.1| * |(∏ r ∈ t, f r) x.2| :=
                        Finset.sum_congr rfl fun _ _ => abs_mul _ _
                exact_mod_cast hZ
              calc |((∑ x ∈ m.divisorsAntidiagonal, f p x.1 * (∏ r ∈ t, f r) x.2 : ℤ) : ℝ)| / (m : ℝ) ^ 4
                  = (|∑ x ∈ m.divisorsAntidiagonal, f p x.1 * (∏ r ∈ t, f r) x.2| : ℝ) / (m : ℝ) ^ 4 := by
                    push_cast; rfl
                _ ≤ (∑ x ∈ m.divisorsAntidiagonal, (|f p x.1| : ℝ) * (|(∏ r ∈ t, f r) x.2| : ℝ)) / (m : ℝ) ^ 4 :=
                    div_le_div_of_nonneg_right htri (by positivity)
                _ = ∑ x ∈ m.divisorsAntidiagonal, ((|f p x.1| : ℝ) * (|(∏ r ∈ t, f r) x.2| : ℝ)) / (m : ℝ) ^ 4 :=
                    Finset.sum_div _ _ _
                _ = ∑ x ∈ m.divisorsAntidiagonal,
                      ((|f p x.1| : ℝ) / (x.1 : ℝ) ^ 4) * ((|(∏ r ∈ t, f r) x.2| : ℝ) / (x.2 : ℝ) ^ 4) := by
                    refine Finset.sum_congr rfl fun x hx => ?_
                    have hxm : (m : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
                      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1.symm
                    rw [hxm, mul_pow]
                    ring
          _ = ∑ x ∈ (Finset.Icc 1 n).biUnion (fun m => m.divisorsAntidiagonal),
                ((|f p x.1| : ℝ) / (x.1 : ℝ) ^ 4) * ((|(∏ r ∈ t, f r) x.2| : ℝ) / (x.2 : ℝ) ^ 4) :=
              (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ x ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
                ((|f p x.1| : ℝ) / (x.1 : ℝ) ^ 4) * ((|(∏ r ∈ t, f r) x.2| : ℝ) / (x.2 : ℝ) ^ 4) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      calc ∑ m ∈ Finset.Icc 1 n, (|(f p * ∏ r ∈ t, f r) m| : ℝ) / (m : ℝ) ^ 4
          ≤ (∑ a ∈ Finset.Icc 1 n, (|f p a| : ℝ) / (a : ℝ) ^ 4) *
            (∑ b ∈ Finset.Icc 1 n, (|(∏ r ∈ t, f r) b| : ℝ) / (b : ℝ) ^ 4) := hconv
        _ ≤ (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹ * ∏ r ∈ t, (1 - ((q r : ℝ) ^ 2)⁻¹)⁻¹ :=
            mul_le_mul hfactor ih (Finset.sum_nonneg fun _ _ => by positivity)
              (inv_nonneg.mpr (sub_nonneg.mpr (by
                have hq2' : (2 : ℝ) ≤ (q p : ℝ) := by exact_mod_cast hqp2
                exact inv_le_one_of_one_le₀ (by nlinarith))))
        _ = ∏ r ∈ insert p t, (1 - ((q r : ℝ) ^ 2)⁻¹)⁻¹ := by rw [Finset.prod_insert hp]
  have hsingle : (|(∏ p ∈ s, f p) n| : ℝ) / (n : ℝ) ^ 4 ≤
      ∏ p ∈ s, (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹ := by
    have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_rfl⟩
    exact (Finset.single_le_sum (fun _ _ => by positivity) hmem).trans (hprod_bound s)
  have hexp_prod : ∏ p ∈ s, (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹ ≤ C := by
    have h1 : ∏ p ∈ s, (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹ ≤ ∏ p ∈ s, Real.exp (2 * ((q p : ℝ) ^ 2)⁻¹) := by
      refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
      · have hq2' : (2 : ℝ) ≤ (q p : ℝ) := by exact_mod_cast (hq_props p).2.2
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith)))
      · set x : ℝ := ((q p : ℝ) ^ 2)⁻¹
        have hq2' : (2 : ℝ) ≤ (q p : ℝ) := by exact_mod_cast (hq_props p).2.2
        have hx0 : 0 ≤ x := by positivity
        have hx4 : x ≤ 1 / 4 := by
          dsimp only [x]
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          norm_num
          nlinarith
        have h1mx : 0 < 1 - x := by linarith
        have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
          rw [inv_eq_one_div, div_le_iff₀ h1mx]
          nlinarith
        exact hinv.trans (by linarith [Real.add_one_le_exp (2 * x)])
    have h2 : ∑ p ∈ s, 2 * ((q p : ℝ) ^ 2)⁻¹ ≤ 2 * (d₀ : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹ := by
      have hgrp : ∑ p ∈ s, 2 * ((q p : ℝ) ^ 2)⁻¹ =
          ∑ k ∈ s.image q, ((s.filter (fun p => q p = k)).card : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := q) (fun p hp => Finset.mem_image_of_mem q hp)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hgrp]
      calc ∑ k ∈ s.image q, ((s.filter (fun p => q p = k)).card : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹)
          ≤ ∑ k ∈ s.image q, (d₀ : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hk
            have hle_fib := q_card_fiber_le (q p₀) (hq_props p₀).2.2
              (s.filter (fun p => q p = q p₀))
              (fun p hp => (hq_props p).2.1.symm.trans (Finset.mem_filter.mp hp).2)
            exact_mod_cast hle_fib
        _ = 2 * (d₀ : ℝ) * ∑ k ∈ s.image q, ((k : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * (d₀ : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (hsum2.sum_le_tsum (s.image q) (fun _ _ => by positivity)) (by positivity)
    calc ∏ p ∈ s, (1 - ((q p : ℝ) ^ 2)⁻¹)⁻¹
        ≤ ∏ p ∈ s, Real.exp (2 * ((q p : ℝ) ^ 2)⁻¹) := h1
      _ = Real.exp (∑ p ∈ s, 2 * ((q p : ℝ) ^ 2)⁻¹) := (Real.exp_sum s _).symm
      _ ≤ C := Real.exp_le_exp.mpr h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  rw [← div_le_iff₀ (pow_pos hn_pos 4)]
  exact hsingle.trans hexp_prod

end LFunctionBound

section KernelAndAnalysis

private lemma integrable_exp_neg_mul_abs (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private lemma integrable_prod_exp_neg_abs (m : ℕ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (-c * |u i|)) volume :=
  MeasureTheory.Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_abs c hc)

private lemma kernel_abs_bound (m : ℕ) (α : ℝ) (hα : 0 < α) (u : Fin m → ℝ) :
    Real.exp (-(α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) ≤
      Real.exp (max 0 (-Real.log α)) * ∏ i : Fin m, Real.exp (-(1 / (m + 1 : ℝ)) * |u i|) := by
  set K := max 0 (-Real.log α)
  have hK0 : 0 ≤ K := le_max_left _ _
  have hKlog : -Real.log α ≤ K := le_max_right _ _
  have hlog : -(∑ i, u i) ≤ α * Real.exp (-(∑ i, u i)) - Real.log α := by
    have h1 := Real.add_one_le_exp (-(∑ i, u i) + Real.log α)
    rw [Real.exp_add, Real.exp_log hα, mul_comm] at h1
    linarith
  have heach : ∀ j : Fin m, |u j| ≤ α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) + K := by
    intro j
    by_cases hj : 0 ≤ u j
    · rw [abs_of_nonneg hj]
      have h1 : u j ≤ Real.exp (u j) := by linarith [Real.add_one_le_exp (u j)]
      have h2 : Real.exp (u j) ≤ ∑ i : Fin m, Real.exp (u i) :=
        Finset.single_le_sum (fun i _ => (Real.exp_pos (u i)).le) (Finset.mem_univ j)
      have h3 : 0 ≤ α * Real.exp (-(∑ i, u i)) := by positivity
      linarith
    · rw [abs_of_neg (lt_of_not_ge hj)]
      have hsum_j : -u j = -(∑ i, u i) + ∑ i ∈ Finset.univ.erase j, u i := by
        have hadd := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)
        linarith
      have hrest : ∑ i ∈ Finset.univ.erase j, u i ≤ ∑ i : Fin m, Real.exp (u i) := by
        calc ∑ i ∈ Finset.univ.erase j, u i
            ≤ ∑ i ∈ Finset.univ.erase j, Real.exp (u i) :=
              Finset.sum_le_sum fun i _ => by linarith [Real.add_one_le_exp (u i)]
          _ ≤ ∑ i : Fin m, Real.exp (u i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
                fun i _ _ => (Real.exp_pos (u i)).le
      linarith
  have hsum_abs : ∑ j : Fin m, (1 / (m + 1 : ℝ)) * |u j| ≤
      α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) + K := by
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    calc ∑ j : Fin m, (1 / (m + 1 : ℝ)) * |u j|
        ≤ ∑ _j : Fin m, (1 / (m + 1 : ℝ)) * (α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) + K) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (heach j) (by positivity)
      _ = ((m : ℝ) / (m + 1 : ℝ)) * (α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) + K) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) + K) := by
          refine mul_le_mul_of_nonneg_right ?_ ?_
          · rw [div_le_one hm1]; linarith
          · have h1 : 0 ≤ α * Real.exp (-(∑ i, u i)) := by positivity
            have h2 : 0 ≤ ∑ i : Fin m, Real.exp (u i) := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
            linarith
      _ = α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) + K := one_mul _
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hneg : ∑ i : Fin m, -(1 / (m + 1 : ℝ)) * |u i| = -(∑ i : Fin m, (1 / (m + 1 : ℝ)) * |u i|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

private lemma kernel_n_decay (m : ℕ) (α : ℝ) (hα : 0 < α) (n : ℕ) (hn : 1 ≤ n) (u : Fin m → ℝ) :
    Real.exp (-(α * (n : ℝ) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) ≤
      Real.exp (-((α / 2 ^ (m + 1)) ^ (1 / (m + 1 : ℝ))) * (n : ℝ) ^ (1 / (m + 1 : ℝ))) *
      (Real.exp (max 0 (-Real.log α) / 2) *
        ∏ i : Fin m, Real.exp (-(1 / (2 * (m + 1 : ℝ))) * |u i|)) := by
  set E := α * (n : ℝ) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)
  set γ := (α / 2 ^ (m + 1)) ^ (1 / (m + 1 : ℝ))
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf1 : Real.exp (-(E / 2)) ≤
      Real.exp (max 0 (-Real.log α) / 2) *
        ∏ i : Fin m, Real.exp (-(1 / (2 * (m + 1 : ℝ))) * |u i|) := by
    have hE_ge : α * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) ≤ E := by
      dsimp only [E]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hterm : α * Real.exp (-(∑ i, u i)) ≤ α * (n : ℝ) * Real.exp (-(∑ i, u i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-(∑ i, u i))]) hα.le
      linarith
    have hkb := kernel_abs_bound m α hα u
    have hsq : Real.exp (-(E / 2)) ^ 2 ≤
        (Real.exp (max 0 (-Real.log α) / 2) *
          ∏ i : Fin m, Real.exp (-(1 / (2 * (m + 1 : ℝ))) * |u i|)) ^ 2 := by
      rw [← Real.exp_nat_mul, mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
      have hprod_eq : ∏ i : Fin m, Real.exp (-(1 / (2 * (m + 1 : ℝ))) * |u i|) ^ 2 =
          ∏ i : Fin m, Real.exp (-(1 / (m + 1 : ℝ)) * |u i|) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.exp_nat_mul]
        have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        congr 1; push_cast; field_simp
      rw [hprod_eq]
      have h1 : (2 : ℕ) * -(E / 2) = -E := by push_cast; ring
      have h2 : (2 : ℕ) * (max 0 (-Real.log α) / 2) = max 0 (-Real.log α) := by push_cast; ring
      rw [h1, h2]
      exact (Real.exp_le_exp.mpr (by linarith)).trans hkb
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hhalf2 : γ * (n : ℝ) ^ (1 / (m + 1 : ℝ)) ≤ E / 2 := by
    set M := γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))
    have hM_pos : 0 < M := by positivity
    have hM_pow : M ^ (m + 1) = (α / 2 ^ (m + 1)) * (n : ℝ) := by
      have hpow_inv : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / (m + 1 : ℝ))) ^ (m + 1) = x := fun x hx => by
        rw [← Real.rpow_natCast (x ^ (1 / (m + 1 : ℝ))) (m + 1), ← Real.rpow_mul hx]
        have hdiv : 1 / (m + 1 : ℝ) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
        rw [hdiv, Real.rpow_one]
      dsimp only [M, γ]
      rw [mul_pow, hpow_inv _ (by positivity), hpow_inv _ hn_pos.le]
    by_contra hlt
    push_neg at hlt
    have ha0 : (α / 2) * (n : ℝ) * Real.exp (-(∑ i, u i)) < M := by
      have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, Real.exp (u i) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
      have : E / 2 = (α / 2) * (n : ℝ) * Real.exp (-(∑ i, u i)) + (1 / 2) * ∑ i, Real.exp (u i) := by
        dsimp only [E]; ring
      linarith
    have hai : ∀ i : Fin m, (1 / 2 : ℝ) * Real.exp (u i) < M := fun i => by
      have h0_nn : 0 ≤ (α / 2) * (n : ℝ) * Real.exp (-(∑ j, u j)) := by positivity
      have hle_sum : Real.exp (u i) ≤ ∑ j : Fin m, Real.exp (u j) :=
        Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
      have : E / 2 = (α / 2) * (n : ℝ) * Real.exp (-(∑ j, u j)) + (1 / 2) * ∑ j, Real.exp (u j) := by
        dsimp only [E]; ring
      linarith
    have hprod_lt : ((α / 2) * (n : ℝ) * Real.exp (-(∑ i, u i))) *
        ∏ i : Fin m, ((1 / 2 : ℝ) * Real.exp (u i)) < M * ∏ _i : Fin m, M := by
      have hpi_le : ∏ i : Fin m, ((1 / 2 : ℝ) * Real.exp (u i)) ≤ ∏ _i : Fin m, M :=
        Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hai i).le)
      calc ((α / 2) * (n : ℝ) * Real.exp (-(∑ i, u i))) *
            ∏ i : Fin m, ((1 / 2 : ℝ) * Real.exp (u i))
          < M * ∏ i : Fin m, ((1 / 2 : ℝ) * Real.exp (u i)) :=
            mul_lt_mul_of_pos_right ha0 (Finset.prod_pos fun i _ => by positivity)
        _ ≤ M * ∏ _i : Fin m, M :=
            mul_le_mul_of_nonneg_left hpi_le hM_pos.le
    have hlhs_eq : ((α / 2) * (n : ℝ) * Real.exp (-(∑ i, u i))) *
        ∏ i : Fin m, ((1 / 2 : ℝ) * Real.exp (u i)) = (α / 2 ^ (m + 1)) * (n : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      have hexp : Real.exp (-(∑ i, u i)) * Real.exp (∑ i, u i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (α / 2) * (n : ℝ) * Real.exp (-(∑ i, u i)) * ((1 / 2 : ℝ) ^ m * Real.exp (∑ i, u i))
          = (α / 2) * (1 / 2 : ℝ) ^ m * (n : ℝ) * (Real.exp (-(∑ i, u i)) * Real.exp (∑ i, u i)) := by ring
        _ = (α / 2) * (1 / 2 : ℝ) ^ m * (n : ℝ) * 1 := by rw [hexp]
        _ = (α / 2 ^ (m + 1)) * (n : ℝ) := by rw [one_div_pow, pow_succ]; field_simp
    have hrhs_eq : M * ∏ _i : Fin m, M = M ^ (m + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
    rw [hlhs_eq, hrhs_eq, hM_pow] at hprod_lt
    exact lt_irrefl _ hprod_lt
  have hsplit : Real.exp (-E) = Real.exp (-(E / 2)) * Real.exp (-(E / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  change Real.exp (-E) ≤ _
  rw [hsplit]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hhalf1 (Real.exp_pos _).le (Real.exp_pos _).le

private lemma poly_mul_exp_bound (P : ℝ[X]) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ,
      ‖(P.map (algebraMap ℝ ℂ)).eval z‖ * Real.exp (-δ * ‖z‖) ≤ M := by
  let M : ℝ := 1 + ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ((k.factorial : ℝ) / δ ^ k)
  refine ⟨M, ?_, fun z => ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ((k.factorial : ℝ) / δ ^ k) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · have heval : ‖(P.map (algebraMap ℝ ℂ)).eval z‖ ≤
        ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ‖z‖ ^ k := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
      calc ‖∑ k ∈ Finset.range (P.natDegree + 1), (P.map (algebraMap ℝ ℂ)).coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖(P.map (algebraMap ℝ ℂ)).coeff k * z ^ k‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ‖z‖ ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_pow, Polynomial.coeff_map]
            change ‖((P.coeff k : ℝ) : ℂ)‖ * ‖z‖ ^ k = |P.coeff k| * ‖z‖ ^ k
            rw [Complex.norm_real, Real.norm_eq_abs]
    have hterm : ∀ k : ℕ, ‖z‖ ^ k * Real.exp (-δ * ‖z‖) ≤ (k.factorial : ℝ) / δ ^ k := fun k => by
      have hle := Real.pow_div_factorial_le_exp (δ * ‖z‖) (mul_nonneg hδ.le (norm_nonneg z)) k
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hle
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hδ k)]
      linarith
    calc ‖(P.map (algebraMap ℝ ℂ)).eval z‖ * Real.exp (-δ * ‖z‖)
        ≤ (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ‖z‖ ^ k) * Real.exp (-δ * ‖z‖) :=
          mul_le_mul_of_nonneg_right heval (Real.exp_pos _).le
      _ = ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (‖z‖ ^ k * Real.exp (-δ * ‖z‖)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ((k.factorial : ℝ) / δ ^ k) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (abs_nonneg _)
      _ ≤ M := by dsimp only [M]; linarith

private lemma summable_pow4_mul_exp_rpow (m : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ)))) := by
  let k : ℕ := 6 * (m + 1)
  have hbase : Summable (fun n : ℕ => ((k.factorial : ℝ) / γ ^ k) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hbase
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hle := Real.pow_div_factorial_le_exp (γ * (n : ℝ) ^ (1 / (m + 1 : ℝ)))
    (mul_nonneg hγ.le (Real.rpow_nonneg hn_pos.le _)) k
  have hpow : (γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) ^ k = γ ^ k * (n : ℝ) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (m + 1 : ℝ))) k, ← Real.rpow_mul hn_pos.le]
    have hexp : 1 / (m + 1 : ℝ) * (k : ℝ) = (6 : ℕ) := by
      dsimp only [k]; push_cast; field_simp
    rw [hexp, Real.rpow_natCast]
  rw [hpow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hle
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  have hpos1 : 0 < Real.exp (γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) := Real.exp_pos _
  have hpos2 : 0 < γ ^ k * (n : ℝ) ^ 2 := by positivity
  rw [show ((k.factorial : ℝ) / γ ^ k) * ((n : ℝ) ^ 2)⁻¹ = (k.factorial : ℝ) / (γ ^ k * (n : ℝ) ^ 2) by
    field_simp [hγ.ne', hn_pos.ne']]
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hmul : (n : ℝ) ^ 4 * (γ ^ k * (n : ℝ) ^ 2) = γ ^ k * (n : ℝ) ^ 6 := by ring
  rw [hmul]
  linarith

private lemma kernel_polynomial_derivative_complex (P : ℂ[X]) (a b s : ℂ) :
    let z := a * Complex.exp s
    HasDerivAt
      (fun w : ℂ => Complex.exp w * P.eval (a * Complex.exp w) * Complex.exp (-(a * Complex.exp w + b)))
      (Complex.exp s * (((1 - X) * P + X * P.derivative).eval z) * Complex.exp (-(z + b))) s := by
  let z := a * Complex.exp s
  have hz : HasDerivAt (fun w : ℂ => a * Complex.exp w) z s :=
    (Complex.hasDerivAt_exp s).const_mul a
  have h := ((Complex.hasDerivAt_exp s).mul ((P.hasDerivAt z).comp s hz)).mul
    ((Complex.hasDerivAt_exp (-(z + b))).comp s (hz.add_const b).neg)
  apply h.congr_deriv
  simp [z]
  ring

private lemma poly_map_eval_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_map]
  rfl

private lemma analyticAt_real_of_complex {G : ℂ → ℂ} {g : ℝ → ℝ} {t₀ : ℝ}
    (hG : AnalyticAt ℂ G (t₀ : ℂ)) (hEq : ∀ x : ℝ, (G (x : ℂ)).re = g x) :
    AnalyticAt ℝ g t₀ := by
  obtain ⟨p, r, hp⟩ := hG
  let q : FormalMultilinearSeries ℝ ℝ ℝ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) ((p n (fun _ => 1)).re)
  have hnorm_le : ∀ n, ‖q n‖ ≤ ‖p n‖ := fun n => by
    dsimp only [q]
    rw [ContinuousMultilinearMap.norm_mkPiRing, Real.norm_eq_abs]
    calc |(p n (fun _ => 1)).re| ≤ ‖p n (fun _ => 1)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ := (p n).le_opNorm _
      _ = ‖p n‖ := by simp
  have hrad : r ≤ q.radius := hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm_le)
  have hsum : ∀ {y : ℝ}, y ∈ Metric.eball (0 : ℝ) r →
      HasSum (fun n : ℕ => q n (fun _ : Fin n => y)) (g (t₀ + y)) := by
    intro y hy
    have hyC : (y : ℂ) ∈ Metric.eball (0 : ℂ) r := by
      rw [Metric.mem_eball] at hy ⊢
      rw [← Complex.ofReal_zero, Complex.isometry_ofReal.edist_eq]
      exact hy
    have hsC := hp.hasSum hyC
    have hsR := Complex.reCLM.hasSum hsC
    rw [← Complex.ofReal_add] at hsR
    change HasSum (fun n : ℕ => (p n (fun _ : Fin n => (y : ℂ))).re) ((G ((t₀ + y : ℝ) : ℂ)).re) at hsR
    rw [hEq (t₀ + y)] at hsR
    refine hsR.congr_fun fun n => ?_
    have hsmul : p n (fun _ : Fin n => (y : ℂ)) = (y : ℂ) ^ n * p n (fun _ : Fin n => 1) := by
      have h1 : (fun _ : Fin n => (y : ℂ)) = fun _ : Fin n => (y : ℂ) • (1 : ℂ) := by
        funext _; simp
      rw [h1, (p n).map_smul_univ]
      simp [Finset.prod_const]
    rw [hsmul]
    have hre : ((y : ℂ) ^ n * p n (fun _ : Fin n => 1)).re = y ^ n * (p n (fun _ : Fin n => 1)).re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [hre]
    dsimp only [q]
    simp [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, smul_eq_mul]
  exact ⟨q, r, ⟨hrad, hp.r_pos, hsum⟩⟩

private lemma hasDerivAt_real_of_complex {G : ℂ → ℂ} {g : ℝ → ℝ} {t₀ : ℝ} {v : ℂ}
    (hG : HasDerivAt G v (t₀ : ℂ)) (hEq : ∀ x : ℝ, (G (x : ℂ)).re = g x) :
    HasDerivAt g v.re t₀ := by
  have h1 : HasDerivAt (fun x : ℝ => (G (x : ℂ)).re) v.re t₀ := by
    have h2 := (Complex.reCLM.hasFDerivAt.comp t₀ hG.comp_ofReal.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using h2
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x => (hEq x).symm)

private noncomputable def polyStep (p : ℝ[X]) : ℝ[X] := (1 - X) * p + X * p.derivative

private lemma polyStep_map (P : ℝ[X]) :
    (polyStep P).map (algebraMap ℝ ℂ) =
      (1 - X) * (P.map (algebraMap ℝ ℂ)) + X * (P.map (algebraMap ℝ ℂ)).derivative := by
  unfold polyStep
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.derivative_map]

private lemma complex_theta_step {m : ℕ} {a : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (ha0 : a 0 = 0) (ha : ∀ n : ℕ, |a n| ≤ C * (n : ℝ) ^ 4)
    {c : ℝ} (hc : 0 < c) (P : ℝ[X]) (t₀ : ℝ) :
    let P_C := P.map (algebraMap ℝ ℂ)
    let Q_C := (polyStep P).map (algebraMap ℝ ℂ)
    let term : ℂ[X] → ℕ → ℂ → ℂ := fun R n s =>
      (a n : ℂ) * ∫ u : Fin m → ℝ,
        let z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
        Complex.exp s * R.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))
    let G : ℂ[X] → ℂ → ℂ := fun R s => ∑' n : ℕ, term R n s
    DifferentiableOn ℂ (G P_C) (Metric.ball (t₀ : ℂ) (1 / 2)) ∧
      HasDerivAt (G P_C) (G Q_C (t₀ : ℂ)) (t₀ : ℂ) ∧
      ∀ t : ℝ, (G P_C (t : ℂ)).re =
        ∑' n : ℕ, a n * ∫ u : Fin m → ℝ,
          let z := c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))
          Real.exp t * P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i))) := by
  intro P_C Q_C term G
  set V : Set ℂ := Metric.ball (t₀ : ℂ) (1 / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball
  have ht0_V : (t₀ : ℂ) ∈ V := Metric.mem_ball_self (by norm_num)
  have hball_bounds : ∀ s ∈ V,
      t₀ - 1 / 2 ≤ s.re ∧ s.re ≤ t₀ + 1 / 2 ∧ (1 / 2 : ℝ) ≤ Real.cos s.im := by
    intro s hs
    have hdist : ‖s - (t₀ : ℂ)‖ < 1 / 2 := by simpa [V, Metric.mem_ball, dist_eq_norm] using hs
    have hre : |s.re - t₀| < 1 / 2 := by
      calc |s.re - t₀| = |(s - (t₀ : ℂ)).re| := by simp
        _ ≤ ‖s - (t₀ : ℂ)‖ := Complex.abs_re_le_norm _
        _ < 1 / 2 := hdist
    have him : |s.im| < 1 / 2 := by
      calc |s.im| = |(s - (t₀ : ℂ)).im| := by simp
        _ ≤ ‖s - (t₀ : ℂ)‖ := Complex.abs_im_le_norm _
        _ < 1 / 2 := hdist
    have hpi3 : (1 / 2 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos s.im := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_gt_three]) (him.le.trans hpi3)
    have hre' := abs_le.mp hre.le
    exact ⟨by linarith, by linarith, hcos⟩
  set α : ℝ := c * Real.exp (t₀ - 1 / 2) / 4
  have hα : 0 < α := by positivity
  set γ : ℝ := (α / 2 ^ (m + 1)) ^ (1 / (m + 1 : ℝ))
  have hγ : 0 < γ := by positivity
  let H : (Fin m → ℝ) → ℝ := fun u =>
    Real.exp (max 0 (-Real.log α) / 2) *
      ∏ i : Fin m, Real.exp (-(1 / (2 * (m + 1 : ℝ))) * |u i|)
  have hH_int : Integrable H volume :=
    (integrable_prod_exp_neg_abs m (1 / (2 * (m + 1 : ℝ))) (by positivity)).const_mul _
  have hH_nn : ∀ u, 0 ≤ H u := fun u => by
    dsimp only [H]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hpoly_bound : ∀ (R : ℝ[X]), ∃ M : ℝ, 0 < M ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ s ∈ V, ∀ u : Fin m → ℝ,
        let z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
        ‖Complex.exp s * (R.map (algebraMap ℝ ℂ)).eval z *
            Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖ ≤
          M * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * H u := by
    intro R
    obtain ⟨MR, hMR_pos, hMR⟩ := poly_mul_exp_bound R (1 / 4) (by norm_num)
    refine ⟨Real.exp (t₀ + 1 / 2) * MR, by positivity, fun n hn s hs u => ?_⟩
    obtain ⟨hre_lo, hre_hi, hcos⟩ := hball_bounds s hs
    set z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
    set B : ℝ := ∑ i : Fin m, Real.exp (u i)
    have hznorm : ‖z‖ = c * (n : ℝ) * Real.exp s.re * Real.exp (-(∑ i, u i)) := by
      dsimp only [z]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
        Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hc, abs_of_pos (Real.exp_pos _)]
    have hzre : z.re = ‖z‖ * Real.cos s.im := by
      rw [hznorm]
      dsimp only [z]
      have hprod : (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ) =
          ((c * (n : ℝ) * Real.exp (-(∑ i, u i)) : ℝ) : ℂ) * Complex.exp s := by
        push_cast; ring
      rw [hprod, Complex.re_ofReal_mul, Complex.exp_re]
      ring
    have hre_ge : (1 / 4 : ℝ) * ‖z‖ + (α * (n : ℝ) * Real.exp (-(∑ i, u i)) + B) ≤
        (z + (B : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re, hzre]
      have h1 : (1 / 2 : ℝ) * ‖z‖ ≤ ‖z‖ * Real.cos s.im := by nlinarith [norm_nonneg z]
      have h2 : α * (n : ℝ) * Real.exp (-(∑ i, u i)) ≤ (1 / 4 : ℝ) * ‖z‖ := by
        rw [hznorm]
        dsimp only [α]
        have hexp_le : Real.exp (t₀ - 1 / 2) ≤ Real.exp s.re := Real.exp_le_exp.mpr hre_lo
        have hpos_rest : 0 ≤ c * (n : ℝ) * Real.exp (-(∑ i, u i)) := by positivity
        nlinarith
      linarith
    have hnorm_exp_s : ‖Complex.exp s‖ ≤ Real.exp (t₀ + 1 / 2) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre_hi
    have hnorm_exp_neg : ‖Complex.exp (-(z + (B : ℂ)))‖ ≤
        Real.exp (-(1 / 4 : ℝ) * ‖z‖) *
          Real.exp (-(α * (n : ℝ) * Real.exp (-(∑ i, u i)) + B)) := by
      rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdecay := kernel_n_decay m α hα n hn u
    dsimp only
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp s‖ * ‖(R.map (algebraMap ℝ ℂ)).eval z‖ * ‖Complex.exp (-(z + (B : ℂ)))‖
        ≤ Real.exp (t₀ + 1 / 2) * (‖(R.map (algebraMap ℝ ℂ)).eval z‖ *
            (Real.exp (-(1 / 4 : ℝ) * ‖z‖) * Real.exp (-(α * (n : ℝ) * Real.exp (-(∑ i, u i)) + B)))) := by
          have h1 := mul_le_mul_of_nonneg_left hnorm_exp_neg (norm_nonneg ((R.map (algebraMap ℝ ℂ)).eval z))
          have h2 := mul_le_mul hnorm_exp_s h1 (by positivity) (Real.exp_pos _).le
          linarith
      _ = Real.exp (t₀ + 1 / 2) *
            (‖(R.map (algebraMap ℝ ℂ)).eval z‖ * Real.exp (-(1 / 4 : ℝ) * ‖z‖)) *
            Real.exp (-(α * (n : ℝ) * Real.exp (-(∑ i, u i)) + B)) := by ring
      _ ≤ Real.exp (t₀ + 1 / 2) * MR *
            (Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * H u) := by
          have h1 : Real.exp (t₀ + 1 / 2) * (‖(R.map (algebraMap ℝ ℂ)).eval z‖ * Real.exp (-(1 / 4 : ℝ) * ‖z‖)) ≤
              Real.exp (t₀ + 1 / 2) * MR :=
            mul_le_mul_of_nonneg_left (hMR z) (Real.exp_pos _).le
          exact mul_le_mul h1 hdecay (Real.exp_pos _).le (by positivity)
      _ = Real.exp (t₀ + 1 / 2) * MR * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * H u := by ring
  obtain ⟨MP, hMP_pos, hMP⟩ := hpoly_bound P
  obtain ⟨MQ, hMQ_pos, hMQ⟩ := hpoly_bound (polyStep P)
  have hterm_deriv : ∀ n : ℕ, ∀ s ∈ V, HasDerivAt (term P_C n) (term Q_C n s) s := by
    intro n s hs
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : term P_C 0 = fun _ => 0 := by funext _; simp [term, ha0]
      have hzeroQ : term Q_C 0 s = 0 := by simp [term, ha0]
      rw [hzero, hzeroQ]
      exact hasDerivAt_const s 0
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let Fint : ℂ → (Fin m → ℝ) → ℂ := fun w u =>
      let z := (c : ℂ) * (n : ℂ) * Complex.exp w * (Real.exp (-(∑ i, u i)) : ℂ)
      Complex.exp w * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))
    let Fint' : ℂ → (Fin m → ℝ) → ℂ := fun w u =>
      let z := (c : ℂ) * (n : ℂ) * Complex.exp w * (Real.exp (-(∑ i, u i)) : ℂ)
      Complex.exp w * Q_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))
    have hcont : ∀ (R : ℂ[X]) (w : ℂ), Continuous (fun u : Fin m → ℝ =>
        let z := (c : ℂ) * (n : ℂ) * Complex.exp w * (Real.exp (-(∑ i, u i)) : ℂ)
        Complex.exp w * R.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))) := by
      intro R w
      have hz_cont : Continuous (fun u : Fin m → ℝ =>
          (c : ℂ) * (n : ℂ) * Complex.exp w * (Real.exp (-(∑ i, u i)) : ℂ)) := by
        refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
        exact Real.continuous_exp.comp (continuous_neg.comp (continuous_finset_sum _ fun i _ => continuous_apply i))
      have hB_cont : Continuous (fun u : Fin m → ℝ => ((∑ i : Fin m, Real.exp (u i) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_finset_sum _ fun i _ => Real.continuous_exp.comp (continuous_apply i))
      exact (continuous_const.mul (R.continuous.comp hz_cont)).mul
        (Complex.continuous_exp.comp (continuous_neg.comp (hz_cont.add hB_cont)))
    have hF_int : Integrable (Fint s) volume :=
      (hH_int.const_mul (MP * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))))).mono'
        (hcont P_C s).aestronglyMeasurable (ae_of_all _ fun u => hMP n hn1 s hs u)
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hV_open.mem_nhds hs)
      (Eventually.of_forall fun w => (hcont P_C w).aestronglyMeasurable)
      hF_int
      (hcont Q_C s).aestronglyMeasurable
      (ae_of_all _ fun u w hw => hMQ n hn1 w hw u)
      (hH_int.const_mul (MQ * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ)))))
      (ae_of_all _ fun u w _ => by
        have hk := kernel_polynomial_derivative_complex P_C
          ((c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ))
          ((∑ i : Fin m, Real.exp (u i) : ℝ) : ℂ) w
        have heq_fn : (fun w' : ℂ => Complex.exp w' *
              P_C.eval (((c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ)) * Complex.exp w') *
              Complex.exp (-(((c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ)) * Complex.exp w' +
                ((∑ i : Fin m, Real.exp (u i) : ℝ) : ℂ)))) =
            (fun w' => Fint w' u) := by
          funext w'
          dsimp only [Fint]
          have hz_eq : (c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ) * Complex.exp w' =
              (c : ℂ) * (n : ℂ) * Complex.exp w' * (Real.exp (-(∑ i, u i)) : ℂ) := by ring
          rw [hz_eq]
        have heq_val : Complex.exp w *
              (((1 - X) * P_C + X * P_C.derivative).eval
                (((c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ)) * Complex.exp w)) *
              Complex.exp (-(((c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ)) * Complex.exp w +
                ((∑ i : Fin m, Real.exp (u i) : ℝ) : ℂ))) = Fint' w u := by
          dsimp only [Fint', Q_C]
          rw [polyStep_map P]
          have hz_eq : (c : ℂ) * (n : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ) * Complex.exp w =
              (c : ℂ) * (n : ℂ) * Complex.exp w * (Real.exp (-(∑ i, u i)) : ℂ) := by ring
          rw [hz_eq]
        dsimp only at hk
        rw [heq_fn, heq_val] at hk
        exact hk)
    exact hderiv_int.2.const_mul (a n : ℂ)
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term P_C n) V := fun n s hs =>
    (hterm_deriv n s hs).differentiableAt.differentiableWithinAt
  let u_bound : ℕ → ℝ := fun n =>
    (C * MP * ∫ u : Fin m → ℝ, H u) * ((n : ℝ) ^ 4 * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))))
  have hu_summable : Summable u_bound :=
    (summable_pow4_mul_exp_rpow m γ hγ).mul_left _
  have hterm_le : ∀ (n : ℕ) (s : ℂ), s ∈ V → ‖term P_C n s‖ ≤ u_bound n := by
    intro n s hs
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : term P_C 0 s = 0 := by simp [term, ha0]
      rw [h0, norm_zero]
      dsimp only [u_bound]
      have hHint_nn : 0 ≤ ∫ u : Fin m → ℝ, H u := integral_nonneg hH_nn
      positivity
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    dsimp only [term]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hint_le : ‖∫ u : Fin m → ℝ,
        let z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
        Complex.exp s * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖ ≤
        MP * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * ∫ u : Fin m → ℝ, H u := by
      calc ‖∫ u : Fin m → ℝ,
              let z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
              Complex.exp s * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖
          ≤ ∫ u : Fin m → ℝ,
              ‖let z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
              Complex.exp s * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Fin m → ℝ, (MP * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ)))) * H u := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hH_int.const_mul _) (ae_of_all _ fun u => hMP n hn1 s hs u)
        _ = MP * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * ∫ u : Fin m → ℝ, H u :=
            integral_const_mul _ _
    have hHint_nn : 0 ≤ ∫ u : Fin m → ℝ, H u := integral_nonneg hH_nn
    calc |a n| * ‖∫ u : Fin m → ℝ,
            let z := (c : ℂ) * (n : ℂ) * Complex.exp s * (Real.exp (-(∑ i, u i)) : ℂ)
            Complex.exp s * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖
        ≤ (C * (n : ℝ) ^ 4) * (MP * Real.exp (-γ * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * ∫ u : Fin m → ℝ, H u) :=
          mul_le_mul (ha n) hint_le (norm_nonneg _) (by positivity)
      _ = u_bound n := by dsimp only [u_bound]; ring
  have hG_diff : DifferentiableOn ℂ (G P_C) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu_summable hterm_diff hV_open hterm_le
  have hG_deriv : HasDerivAt (G P_C) (G Q_C (t₀ : ℂ)) (t₀ : ℂ) := by
    have hsum_d := Complex.hasSum_deriv_of_summable_norm hu_summable hterm_diff hV_open hterm_le ht0_V
    have hcongr : (fun n : ℕ => deriv (term P_C n) (t₀ : ℂ)) = fun n => term Q_C n (t₀ : ℂ) := by
      funext n
      exact (hterm_deriv n (t₀ : ℂ) ht0_V).deriv
    rw [hcongr] at hsum_d
    have hda : DifferentiableAt ℂ (G P_C) (t₀ : ℂ) := hG_diff.differentiableAt (hV_open.mem_nhds ht0_V)
    change HasDerivAt (G P_C) (∑' n : ℕ, term Q_C n (t₀ : ℂ)) (t₀ : ℂ)
    rw [hsum_d.tsum_eq]
    exact hda.hasDerivAt
  refine ⟨hG_diff, hG_deriv, fun t => ?_⟩
  have hterm_real : ∀ n : ℕ, term P_C n (t : ℂ) =
      ((a n * ∫ u : Fin m → ℝ,
        let z := c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))
        Real.exp t * P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [term, ha0]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let αt : ℝ := c * Real.exp t / 4
    have hαt : 0 < αt := by positivity
    let γt : ℝ := (αt / 2 ^ (m + 1)) ^ (1 / (m + 1 : ℝ))
    let Ht : (Fin m → ℝ) → ℝ := fun u =>
      Real.exp (max 0 (-Real.log αt) / 2) *
        ∏ i : Fin m, Real.exp (-(1 / (2 * (m + 1 : ℝ))) * |u i|)
    have hHt_int : Integrable Ht volume :=
      (integrable_prod_exp_neg_abs m (1 / (2 * (m + 1 : ℝ))) (by positivity)).const_mul _
    obtain ⟨MR, _, hMR⟩ := poly_mul_exp_bound P (1 / 4) (by norm_num)
    let rfn : (Fin m → ℝ) → ℝ := fun u =>
      let z := c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))
      Real.exp t * P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i)))
    have hrfn_cont : Continuous rfn := by
      have hz_c : Continuous (fun u : Fin m → ℝ => c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp (continuous_finset_sum _ fun i _ => continuous_apply i)))
      have hB_c : Continuous (fun u : Fin m → ℝ => ∑ i : Fin m, Real.exp (u i)) :=
        continuous_finset_sum _ fun i _ => Real.continuous_exp.comp (continuous_apply i)
      exact (continuous_const.mul (P.continuous.comp hz_c)).mul
        (Real.continuous_exp.comp (continuous_neg.comp (hz_c.add hB_c)))
    have hrfn_int : Integrable rfn volume := by
      refine (hHt_int.const_mul (Real.exp t * MR * Real.exp (-γt * (n : ℝ) ^ (1 / (m + 1 : ℝ))))).mono'
        hrfn_cont.aestronglyMeasurable (ae_of_all _ fun u => ?_)
      dsimp only [rfn]
      set zR : ℝ := c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))
      set B : ℝ := ∑ i : Fin m, Real.exp (u i)
      have hzR_nn : 0 ≤ zR := by positivity
      have hP_le : |P.eval zR| * Real.exp (-(1 / 4 : ℝ) * zR) ≤ MR := by
        have h := hMR (zR : ℂ)
        rw [poly_map_eval_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hzR_nn] at h
        exact h
      have hdec := kernel_n_decay m αt hαt n hn1 u
      have hexp_split : Real.exp (-(zR + B)) ≤ Real.exp (-(1 / 4 : ℝ) * zR) *
          Real.exp (-(αt * (n : ℝ) * Real.exp (-(∑ i, u i)) + B)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [zR, αt]
        have : 0 ≤ c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i)) := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t),
        abs_of_pos (Real.exp_pos _)]
      calc Real.exp t * |P.eval zR| * Real.exp (-(zR + B))
          = Real.exp t * (|P.eval zR| * Real.exp (-(zR + B))) := by ring
        _ ≤ Real.exp t * (|P.eval zR| * (Real.exp (-(1 / 4 : ℝ) * zR) *
              Real.exp (-(αt * (n : ℝ) * Real.exp (-(∑ i, u i)) + B)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (abs_nonneg _)) (Real.exp_pos t).le
        _ = Real.exp t * (|P.eval zR| * Real.exp (-(1 / 4 : ℝ) * zR)) *
              Real.exp (-(αt * (n : ℝ) * Real.exp (-(∑ i, u i)) + B)) := by ring
        _ ≤ Real.exp t * MR * (Real.exp (-γt * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * Ht u) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP_le (Real.exp_pos t).le) hdec (Real.exp_pos _).le (by positivity)
        _ = Real.exp t * MR * Real.exp (-γt * (n : ℝ) ^ (1 / (m + 1 : ℝ))) * Ht u := by ring
    dsimp only [term]
    have hcoe_int : (∫ u : Fin m → ℝ,
        let z := (c : ℂ) * (n : ℂ) * Complex.exp (t : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ)
        Complex.exp (t : ℂ) * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))) =
        ((∫ u : Fin m → ℝ, rfn u : ℝ) : ℂ) := by
      have hpt : (fun u : Fin m → ℝ =>
          let z := (c : ℂ) * (n : ℂ) * Complex.exp (t : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ)
          Complex.exp (t : ℂ) * P_C.eval z * Complex.exp (-(z + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))) =
          fun u => Complex.ofRealCLM (rfn u) := by
        funext u
        dsimp only [rfn, P_C, Complex.ofRealCLM_apply]
        rw [← Complex.ofReal_exp]
        have hz_eq : (c : ℂ) * (n : ℂ) * (Real.exp t : ℂ) * (Real.exp (-(∑ i, u i)) : ℂ) =
            ((c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i)) : ℝ) : ℂ) := by push_cast; ring
        rw [hz_eq, poly_map_eval_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp]
        push_cast
        rfl
      rw [hpt, Complex.ofRealCLM.integral_comp_comm hrfn_int]
      rfl
    rw [hcoe_int, ← Complex.ofReal_mul]
  dsimp only [G]
  have htsum : (∑' n : ℕ, term P_C n (t : ℂ)) =
      ((∑' n : ℕ, a n * ∫ u : Fin m → ℝ,
        let z := c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))
        Real.exp t * P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1
    funext n
    exact hterm_real n
  rw [htsum, Complex.ofReal_re]

end KernelAndAnalysis

private lemma main_proof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R2.H1 := by
  intro K _ _ _ E _
  dsimp only
  intro c hc
  set d := Module.finrank ℚ K
  have hd : 1 ≤ d := Module.finrank_pos
  set m := d - 1
  obtain ⟨C, hC, hL⟩ := LFunction_abs_le_mul_pow4 E
  have ha0 : (E.LFunction 0 : ℝ) = 0 := by simp
  let fP : ℝ[X] → ℝ → ℝ := fun P t =>
    ∑' n : ℕ, (E.LFunction n : ℝ) * ∫ u : Fin m → ℝ,
      let z := c * (n : ℝ) * Real.exp t * Real.exp (-(∑ i, u i))
      Real.exp t * P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i)))
  let W : ℝ → ℝ := fun t =>
    ∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let g : ℝ → ℝ := fun t =>
    Real.exp t * ∑' n : ℕ, (E.LFunction n : ℝ) * W (c * (n : ℝ) * Real.exp t)
  have hf1_eq_g : fP 1 = g := by
    funext t
    dsimp only [fP, g, W]
    rw [← tsum_mul_left]
    congr 1
    funext n
    simp only [Polynomial.eval_one, mul_one]
    rw [MeasureTheory.integral_const_mul]
    ring
  have hfP_deriv : ∀ (P : ℝ[X]) (t₀ : ℝ), HasDerivAt (fP P) (fP (polyStep P) t₀) t₀ := by
    intro P t₀
    obtain ⟨_, hGd, hRe⟩ := complex_theta_step (m := m) hC ha0 hL hc P t₀
    obtain ⟨_, _, hReQ⟩ := complex_theta_step (m := m) hC ha0 hL hc (polyStep P) t₀
    have h1 := hasDerivAt_real_of_complex hGd hRe
    rwa [hReQ t₀] at h1
  constructor
  · intro t₀ _
    obtain ⟨hDiff, _, hRe⟩ := complex_theta_step (m := m) hC ha0 hL hc 1 t₀
    have hAna : AnalyticAt ℂ _ (t₀ : ℂ) :=
      hDiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have hAnaR : AnalyticAt ℝ (fP 1) t₀ := analyticAt_real_of_complex hAna hRe
    change AnalyticAt ℝ g t₀
    rw [← hf1_eq_g]
    exact hAnaR
  · intro j
    have hind : ∀ k : ℕ, iteratedDeriv k g = fP (polyStep^[k] 1) := by
      intro k
      induction k with
      | zero =>
        simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
        exact hf1_eq_g.symm
      | succ k ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        funext t
        exact (hfP_deriv (polyStep^[k] 1) t).deriv
    rw [hind j]
    dsimp only [fP]
    simp only [Real.exp_zero, mul_one, one_mul]
    rfl

end OMA.P_weakBSD_NumberField_R2_H1_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R2.H1 :=
  OMA.P_weakBSD_NumberField_R2_H1_R1_H2_R2_H1.main_proof
