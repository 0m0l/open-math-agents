import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3
import Mathlib


/-!
# Coefficients at the additive primes in the six exceptional twist families

The six models come from @csjune’s registered modularity reduction.
@minimumnz supplied the valuation and base-change argument. The global vanishing lemma, coefficient projection, and level-raising argument come from
@samuelkahessay’s reduction and the project’s accepted prime-depletion proof.
-/

namespace ExceptionalTwists
open WeierstrassCurve



private theorem disc_twist {K : Type*} [Field K] (a b d : K) : ((WeierstrassCurve.mk 0 0 0 (d ^ 2 * a) (d ^ 3 * b))).Δ = d ^ 6 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

private theorem c4_twist {K : Type*} [Field K] (a b d : K) : ((WeierstrassCurve.mk 0 0 0 (d ^ 2 * a) (d ^ 3 * b))).c₄ = d ^ 2 * (-48 * a) := by
  simp [WeierstrassCurve.c₄, b₂, b₄]
  ring

private theorem obstructed (p : ℕ) [Fact p.Prime] (a b : ℚ) (d : ℚ_[p]) (C : VariableChange ℚ_[p])
    (hd : d ≠ 0) (hΔ : (-16 * (4 * a ^ 3 + 27 * b ^ 2)) ≠ 0) (hc : -48 * a ≠ 0)
    (hres : padicValRat p ((-16 * (4 * a ^ 3 + 27 * b ^ 2))) % 6 ≠ 0)
    (hint : padicValRat p ((-16 * (4 * a ^ 3 + 27 * b ^ 2))) ≤ 3 * padicValRat p (-48 * a)) :
    (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).Δ.valuation ≠ 0 ∧
    (0 < (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).Δ.valuation →
      0 < (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).c₄.valuation) := by
  let u : ℚ_[p] := ↑C.u⁻¹
  have hu : u ≠ 0 := Units.ne_zero _
  have ed : (-16 * (4 * (a : ℚ_[p]) ^ 3 + 27 * (b : ℚ_[p]) ^ 2)) = (((-16 * (4 * a ^ 3 + 27 * b ^ 2)) : ℚ) : ℚ_[p]) := by
    simp
  have ec : -48 * (a : ℚ_[p]) = ((-48 * a : ℚ) : ℚ_[p]) := by norm_cast
  have hd0 : (((-16 * (4 * a ^ 3 + 27 * b ^ 2)) : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hΔ
  have hc0 : ((-48 * a : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hc
  have vΔ : (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).Δ.valuation =
      12 * u.valuation + 6 * d.valuation + padicValRat p ((-16 * (4 * a ^ 3 + 27 * b ^ 2))) := by
    rw [variableChange_Δ, disc_twist, ed,
      Padic.valuation_mul (pow_ne_zero 12 hu) (mul_ne_zero (pow_ne_zero 6 hd) hd0),
      Padic.valuation_mul (pow_ne_zero 6 hd) hd0, Padic.valuation_pow, Padic.valuation_pow,
      Padic.valuation_ratCast]
    ring
  have vc : (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).c₄.valuation =
      4 * u.valuation + 2 * d.valuation + padicValRat p (-48 * a) := by
    rw [variableChange_c₄, c4_twist, ec,
      Padic.valuation_mul (pow_ne_zero 4 hu) (mul_ne_zero (pow_ne_zero 2 hd) hc0),
      Padic.valuation_mul (pow_ne_zero 2 hd) hc0, Padic.valuation_pow, Padic.valuation_pow,
      Padic.valuation_ratCast]
    ring
  rw [vΔ, vc]
  omega

private theorem exact_ord (p : ℕ) [Fact p.Prime] (x : ℚ) (c : ℤ) (k : ℕ) (hc : ¬(p:ℤ) ∣ c)
    (hx : x = (p:ℚ)^k * (c:ℚ)) : padicValRat p x = (k:ℤ) := by
  have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hz : c ≠ 0 := by intro e; exact hc (e ▸ dvd_zero _)
  rw [hx, padicValRat.mul (pow_ne_zero _ hq) (Int.cast_ne_zero.mpr hz),
      padicValRat.pow, padicValRat.self (Fact.out : p.Prime).one_lt,
      padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hc]
  simp

theorem six_models {a b : ℚ} {p : ℕ} [Fact p.Prime] (h : ((a,b),p) ∈ [((-18075, -935350),5), ((-435,4210),5), ((-75,-2950),5), ((3165,-31070),5),
   ((-46371,3907618),13), ((429,-10478),13)])
    (d : ℚ_[p]) (hd : d ≠ 0) (C : VariableChange ℚ_[p]) :
    (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).Δ.valuation ≠ 0 ∧
    (0 < (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).Δ.valuation →
      0 < (C • (WeierstrassCurve.mk 0 0 0 (d ^ 2 * (a : ℚ_[p])) (d ^ 3 * (b : ℚ_[p])))).c₄.valuation) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> cases h
  · have vΔ : padicValRat 5 ((-16 * (4 * (-18075) ^ 3 + 27 * (-935350) ^ 2))) = 4 :=
      exact_ord 5 _ (-23887872) 4 (by decide) (by norm_num)
    have vc : padicValRat 5 (-48 * (-18075 : ℚ)) = 2 :=
      exact_ord 5 _ 34704 2 (by decide) (by norm_num)
    apply obstructed _ _ _ _ _ hd
    · norm_num
    · norm_num
    · rw [vΔ]; decide
    · rw [vΔ, vc]; decide
  · have vΔ : padicValRat 5 ((-16 * (4 * (-435) ^ 3 + 27 * 4210 ^ 2))) = 2 :=
      exact_ord 5 _ (-95551488) 2 (by decide) (by norm_num)
    have vc : padicValRat 5 (-48 * (-435 : ℚ)) = 1 :=
      exact_ord 5 _ 4176 1 (by decide) (by norm_num)
    apply obstructed _ _ _ _ _ hd
    · norm_num
    · norm_num
    · rw [vΔ]; decide
    · rw [vΔ, vc]; decide
  · have vΔ : padicValRat 5 ((-16 * (4 * (-75) ^ 3 + 27 * (-2950) ^ 2))) = 4 :=
      exact_ord 5 _ (-5971968) 4 (by decide) (by norm_num)
    have vc : padicValRat 5 (-48 * (-75 : ℚ)) = 2 :=
      exact_ord 5 _ 144 2 (by decide) (by norm_num)
    apply obstructed _ _ _ _ _ hd
    · norm_num
    · norm_num
    · rw [vΔ]; decide
    · rw [vΔ, vc]; decide
  · have vΔ : padicValRat 5 ((-16 * (4 * 3165 ^ 3 + 27 * (-31070) ^ 2))) = 2 :=
      exact_ord 5 _ (-97844723712) 2 (by decide) (by norm_num)
    have vc : padicValRat 5 (-48 * (3165 : ℚ)) = 1 :=
      exact_ord 5 _ (-30384) 1 (by decide) (by norm_num)
    apply obstructed _ _ _ _ _ hd
    · norm_num
    · norm_num
    · rw [vΔ]; decide
    · rw [vΔ, vc]; decide
  · have vΔ : padicValRat 13 ((-16 * (4 * (-46371) ^ 3 + 27 * 3907618 ^ 2))) = 3 :=
      exact_ord 13 _ (-97844723712) 3 (by decide) (by norm_num)
    have vc : padicValRat 13 (-48 * (-46371 : ℚ)) = 1 :=
      exact_ord 13 _ 171216 1 (by decide) (by norm_num)
    apply obstructed _ _ _ _ _ hd
    · norm_num
    · norm_num
    · rw [vΔ]; decide
    · rw [vΔ, vc]; decide
  · have vΔ : padicValRat 13 ((-16 * (4 * 429 ^ 3 + 27 * (-10478) ^ 2))) = 3 :=
      exact_ord 13 _ (-23887872) 3 (by decide) (by norm_num)
    have vc : padicValRat 13 (-48 * (429 : ℚ)) = 1 :=
      exact_ord 13 _ (-1584) 1 (by decide) (by norm_num)
    apply obstructed _ _ _ _ _ hd
    · norm_num
    · norm_num
    · rw [vΔ]; decide
    · rw [vΔ, vc]; decide

open IsDedekindDomain.HeightOneSpectrum

private theorem adic_lt_one {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p])
    (hx : 0 < (algebraMap ℤ_[p] ℚ_[p] x).valuation) :
    valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      (algebraMap ℤ_[p] ℚ_[p] x) < 1 := by
  rw [valuation_lt_one_iff_mem]
  change x ∈ IsLocalRing.maximalIdeal ℤ_[p]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hx0 : (x : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hu.ne_zero
  have norm : ‖(x : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hu
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at norm
  have hbase : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have v : -(x : ℚ_[p]).valuation = (0 : ℤ) :=
    (zpow_right_strictMono₀ hbase).injective (by simpa using norm)
  change 0 < (x : ℚ_[p]).valuation at hx
  omega

open NumberField IsDedekindDomain

/-- At the height-one prime used by the global Euler product, its local polynomial is 1. -/
theorem completion_polynomial {a b : ℚ} (v : HeightOneSpectrum (𝓞 ℚ))
    (h : ((a,b),(Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ∈ [((-18075, -935350),5), ((-435,4210),5), ((-75,-2950),5), ((3165,-31070),5),
   ((-46371,3907618),13), ((429,-10478),13)])
    (d : ℚ) (hd : d ≠ 0) :
    (((WeierstrassCurve.mk 0 0 0 (d ^ 2 * a) (d ^ 3 * b))).baseChange (v.adicCompletion ℚ)).localPolynomial
      (v.adicCompletionIntegers ℚ) = 1 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let i := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let W := ((WeierstrassCurve.mk 0 0 0 (d ^ 2 * a) (d ^ 3 * b))).baseChange K
  let C := (W.exists_isMinimal R).choose
  let A := C • W
  have : IsMinimal R A := (W.exists_isMinimal R).choose_spec
  have compat (x : R) : (i x : ℚ_[p]) = e (algebraMap R K x) :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v x
  have mapped : W.map e.toRingEquiv.toRingHom = (WeierstrassCurve.mk 0 0 0 ((d : ℚ_[p]) ^ 2 * (a : ℚ_[p])) ((d : ℚ_[p]) ^ 3 * (b : ℚ_[p]))) := by
    change (((WeierstrassCurve.mk 0 0 0 (d ^ 2 * a) (d ^ 3 * b))).map (algebraMap ℚ K)).map e.toRingEquiv.toRingHom = _
    rw [WeierstrassCurve.map_map]
    have comp : e.toRingEquiv.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℚ_[p] :=
      RingHom.ext (fun x ↦ e.commutes x)
    rw [comp]
    ext <;> simp
  have same : A.map e.toRingEquiv.toRingHom =
      C.map e.toRingEquiv.toRingHom • (WeierstrassCurve.mk 0 0 0 ((d : ℚ_[p]) ^ 2 * (a : ℚ_[p])) ((d : ℚ_[p]) ^ 3 * (b : ℚ_[p]))) := by
    rw [← mapped, map_variableChange]
  have hd' : (d : ℚ_[p]) ≠ 0 := by exact_mod_cast hd
  obtain ⟨hn, hc⟩ := six_models h (d : ℚ_[p]) hd' (C.map e.toRingEquiv.toRingHom)
  rw [← same, map_Δ] at hn
  rw [← same, map_Δ, map_c₄] at hc
  have integralD : (i (A.integralModel R).Δ : ℚ_[p]) = e A.Δ := by
    rw [compat, integralModel_Δ_eq]
  have integralC : (i (A.integralModel R).c₄ : ℚ_[p]) = e A.c₄ := by
    rw [compat, integralModel_c₄_eq]
  have posD : 0 < (e A.Δ).valuation := by
    have nn : 0 ≤ (e A.Δ).valuation := by
      rw [← integralD]
      exact (Padic.norm_le_one_iff_val_nonneg _).mp (i (A.integralModel R).Δ).property
    exact lt_of_le_of_ne nn (Ne.symm hn)
  have ltOne (x : R) (hx : 0 < (i x : ℚ_[p]).valuation) :
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x) < 1 := by
    have bad := adic_lt_one (i x) hx
    rw [valuation_lt_one_iff_mem] at bad ⊢
    change i x ∈ IsLocalRing.maximalIdeal ℤ_[p] at bad
    change x ∈ IsLocalRing.maximalIdeal R
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at bad ⊢
    exact fun u ↦ bad (u.map i.toRingEquiv.toRingHom)
  have hA : HasAdditiveReduction R (W.minimal R) := by
    change HasAdditiveReduction R A
    constructor
    · rw [← integralModel_Δ_eq R A]
      exact ltOne _ (integralD ▸ posD)
    · rw [← integralModel_c₄_eq R A]
      exact ltOne _ (integralC ▸ hc posD)
  have noMult := HasAdditiveReduction.not_hasMultiplicativeReduction R hA
  have noGood := HasAdditiveReduction.not_hasGoodReduction R hA
  have noSplit : ¬ HasSplitMultiplicativeReduction R (W.minimal R) :=
    fun hs ↦ noMult hs.toHasMultiplicativeReduction
  change W.localPolynomial R = 1
  simp [localPolynomial, noGood, noMult, noSplit]




end ExceptionalTwists

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3_H4_R1

open UpperHalfPlane Complex ArithmeticFunction IsDedekindDomain NumberField Filter
open scoped MatrixGroups

/- The q-expansion calculation comes from the weak BSD sibling reduction
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R1. The translation projector was proved by
@samuelkahessay, credited in PR #142489. The coefficient calculation is from their
reduction in PR #122308. The proof below uses their merged sources. -/
private lemma period_one (N : ℕ) : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
    (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

private lemma shifted_power (p : ℕ) [NeZero p] (j : ZMod p) (z : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 ((j.val / (p : ℝ)) +ᵥ z) ^ n =
      ZMod.stdAddChar (j * (n : ZMod p)) * Function.Periodic.qParam 1 z ^ n := by
  have hj : j * (n : ZMod p) = (((j.val : ℤ) * n : ℤ) : ZMod p) := by simp
  rw [hj, ZMod.stdAddChar_coe]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma projected_coeff {N M p : ℕ} [NeZero N] [NeZero M] [NeZero p]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (g : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (hg : ∀ z : ℍ, g z = f z - (p : ℂ)⁻¹ * ∑ j : ZMod p, f ((j.val / (p : ℝ)) +ᵥ z)) :
    ∀ n : ℕ, (qExpansion 1 g).coeff n = if p ∣ n then 0 else (qExpansion 1 f).coeff n := by
  intro n
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := g)
    (c := fun m => if p ∣ m then 0 else (qExpansion 1 f).coeff m) one_pos (period_one M) ?_ n
  intro z
  have ht (j : ZMod p) := ModularForm.hasSum_qExpansion f one_pos (period_one N)
    ((j.val / (p : ℝ)) +ᵥ z)
  have hav := (hasSum_sum (s := Finset.univ) fun j _ => ht j).mul_left (p : ℂ)⁻¹
  rw [hg]
  apply ((ModularForm.hasSum_qExpansion f one_pos (period_one N) z).sub hav).congr_fun
  intro m
  simp only [shifted_power, smul_eq_mul]
  have ho := AddChar.sum_mulShift (m : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.natCast_eq_zero_iff, ZMod.card] at ho
  symm
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, ho]
  by_cases hm : p ∣ m <;> simp [hm, NeZero.ne p, mul_left_comm, mul_comm]

/-- Multiplication of Dirichlet series preserves support on integers prime to p. -/
private lemma mul_away {p : ℕ} (hp : p.Prime) (a b : ArithmeticFunction ℤ)
    (ha : ∀ n, p ∣ n → a n = 0) (hb : ∀ n, p ∣ n → b n = 0) :
    ∀ n, p ∣ n → (a * b) n = 0 := by
  intro n hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1] at hn
  rcases hp.dvd_mul.mp hn with h | h
  · simp [ha _ h]
  · simp [hb _ h]

private lemma residue_card_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).val := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact p.val.Prime := ⟨p.property⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let f := (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).trans (PadicInt.residueField (p := p.val))
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- A trivial local Euler polynomial kills all coefficients with index divisible by
the corresponding rational prime, including indices divisible by other primes. -/
lemma vanishing_at_trivial_factor (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1)
    (n : ℕ) (hn : (Rat.HeightOneSpectrum.primesEquiv v).val ∣ n) : E.LFunction n = 0 := by
  classical
  let P := fun w : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv w).val
  let A := fun w : HeightOneSpectrum (𝓞 ℚ) => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries
    (w.adicCompletionIntegers ℚ)
  have hP : Function.Injective P := Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  let : Northcott P := ⟨fun m => (Set.finite_Iic m).preimage hP.injOn⟩
  have hprime (w) : (P w).Prime := (Rat.HeightOneSpectrum.primesEquiv w).property
  have hc (w) : (A w).constantCoeff = 1 := by simp [A, WeierstrassCurve.localPowerSeries]
  have he : E.LFunction = eulerProduct (fun w => ofPowerSeries (P w) (A w)) := by
    unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    simp only [residue_card_eq, P, A]
  have hav : A v = 1 := by
    simpa only [A, WeierstrassCurve.localPowerSeries, hv, Polynomial.coe_one, one_mul]
      using (PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp))
  have hone (m) (hm : P v ∣ m) : (1 : ArithmeticFunction ℤ) m = 0 :=
    one_apply_ne (fun h => (hprime v).not_dvd_one (h ▸ hm))
  have hloc (w) (m) (hm : P v ∣ m) : ofPowerSeries (P w) (A w) m = 0 := by
    rw [ofPowerSeries_apply (hprime w).one_lt]
    by_cases hh : m ∈ Set.range (fun j : ℕ => P w ^ j)
    · obtain ⟨j, rfl⟩ := hh
      rw [(Nat.pow_right_injective (hprime w).one_lt).extend_apply]
      have hw : w = v := hP (Nat.prime_eq_prime_of_dvd_pow (hprime v) (hprime w) hm).symm
      subst w
      have hj : j ≠ 0 := fun h => (hprime v).not_dvd_one (by simpa [h] using hm)
      simp [hav, hj]
    · rw [Function.extend_apply' _ _ _ hh, Pi.zero_apply]
  obtain ⟨s, hs⟩ := (tendsTo_eulerProduct_ofPowerSeries P A hc n).exists
  rw [he, ← hs]
  suffices h : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)), ∀ m, P v ∣ m →
      (∏ w ∈ t, ofPowerSeries (P w) (A w)) m = 0 from h s n hn
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert w t hw ih => rw [Finset.prod_insert hw]; exact mul_away (hprime v) _ _ (hloc w) ih

open Matrix SpecialLinearGroup GeneralLinearGroup CongruenceSubgroup UpperHalfPlane ModularForm Filter
open scoped MatrixGroups ModularForm

private theorem translated :
  ∀ (N p : ℕ) [NeZero p], 0 < N → p.Prime → ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∃ g : CuspForm (CongruenceSubgroup.Gamma0 (N * p ^ 2)) 2, ∀ z : ℍ,
      g z = f z - (p : ℂ)⁻¹ * ∑ j : ZMod p, f ((j.val / (p : ℝ)) +ᵥ z) := by
  classical
  intro N p _ hN hp f
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N * p ^ 2) := ⟨mul_ne_zero hN.ne' (pow_ne_zero _ hp.ne_zero)⟩
  let H : Subgroup (GL (Fin 2) ℝ) := Gamma0 (N * p ^ 2)
  have hle : H ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := Subgroup.map_mono fun γ hγ => by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_right N _)).trans hγ
  let U (j : ZMod p) := upperRightHom ((j.val : ℚ) / p)
  let u (j : ZMod p) := (U j).map (Rat.castHom ℝ)
  have hu (j : ZMod p) : u j = upperRightHom (j.val / (p : ℝ)) := by
    apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp [u, U, upperRightHom]
    simp only [ZMod.cast_eq_val]; push_cast; rfl
  let F (j : ZMod p) := ⇑f ∣[(2 : ℤ)] u j
  let avg : CuspForm H 2 :=
    { toFun := ∑ j, F j
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := (det_fin_two γ.val).symm.trans γ.property
        obtain ⟨w, hw⟩ : ((N : ℤ) * p ^ 2) ∣ γ 1 0 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
        have had : (γ 0 0 : ZMod p) * (γ 1 1 : ZMod p) = 1 := by
          simpa [hw] using congrArg (Int.cast : ℤ → ZMod p) hdet
        let e := Equiv.mulRight₀ ((γ 1 1 : ZMod p) ^ 2) (pow_ne_zero _ fun h => by simp [h] at had)
        rw [SlashAction.sum_slash]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp e F)
        let i : ℤ := j.val; let k : ℤ := (e j).val
        have hik : ((i * γ 1 1 - γ 0 0 * k : ℤ) : ZMod p) = 0 := by
          simp only [Int.cast_sub, Int.cast_mul, i, k, Int.cast_natCast, ZMod.natCast_zmod_val]
          change j * _ - _ * (j * (_ : ZMod p) ^ 2) = 0
          linear_combination -(j * (γ 1 1 : ZMod p)) * had
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hik
        let δ : SL(2, ℤ) :=
          ⟨!![γ 0 0 + i * N * p * w, γ 0 1 + t - i * k * N * w;
              γ 1 0, γ 1 1 - k * N * p * w], by
            simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
            rw [hw] at hdet ⊢; linear_combination hdet + (N : ℤ) * p * w * ht⟩
        have hδ : δ ∈ Gamma0 N := by
          rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hw ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hd : u j * mapGL ℝ γ = mapGL ℝ δ * u (e j) := by
          have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have ht' : (j.val : ℝ) * γ 1 1 - γ 0 0 * (e j).val = p * t := by exact_mod_cast ht
          have hc' : (γ 1 0 : ℝ) = N * p ^ 2 * w := by exact_mod_cast hw
          have ent (g : SL(2, ℤ)) l m : (mapGL ℝ g).val l m = (g.val l m : ℝ) := rfl
          rw [hu, hu]; apply Units.ext; ext l m
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ent]
          fin_cases l <;> fin_cases m <;> simp [upperRightHom, δ, i, k] <;>
            simp only [ZMod.cast_eq_val] <;> try field_simp
          all_goals try rw [hc']
          all_goals first | (solve | ring) | linear_combination ht'
        change (⇑f ∣[(2 : ℤ)] u j) ∣[(2 : ℤ)] mapGL ℝ γ = _
        rw [← SlashAction.slash_mul, hd, SlashAction.slash_mul,
          SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hδ)]
      holo' := .sum fun j _ => f.holo'.slash 2 (u j)
      zero_at_cusps' := by
        intro c hc γ hγ
        obtain ⟨q, rfl⟩ := isCusp_SL2Z_iff.mp <| (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z H).mp hc
        change IsZeroAtImInfty ((∑ j, F j) ∣[(2 : ℤ)] γ)
        rw [SlashAction.sum_slash]
        simp only [IsZeroAtImInfty, ZeroAtFilter, Finset.sum_fn]
        rw [show (0 : ℂ) = ∑ _ : ZMod p, 0 by simp]
        refine tendsto_finsetSum _ fun j _ => ?_
        change IsZeroAtImInfty ((⇑f ∣[(2 : ℤ)] u j) ∣[(2 : ℤ)] γ)
        rw [← SlashAction.slash_mul, ← OnePoint.isZeroAt_infty_iff, ← OnePoint.IsZeroAt.smul_iff]
        exact CuspFormClass.zero_at_cusps f <| (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr <|
          isCusp_SL2Z_iff.mpr ⟨U j • q, by rw [mul_smul, hγ, ← Rat.coe_castHom, OnePoint.map_smul]⟩ }
  refine ⟨⟨⟨f, fun g hg => f.slash_action_eq' g (hle hg)⟩, f.holo',
    fun hc => f.zero_at_cusps' (hc.mono hle)⟩ - (p : ℂ)⁻¹ • avg, fun z => ?_⟩
  change f z - (p : ℂ)⁻¹ * (∑ j, F j) z = _
  rw [Finset.sum_apply]; congr 2; refine Finset.sum_congr rfl fun j _ => ?_
  have h : upperRightHom (j.val / (p : ℝ)) • z = (j.val / (p : ℝ)) +ᵥ z := by
    ext; simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  dsimp [F]; rw [hu, slash_def]; dsimp only; rw [h]; simp [σ, denom, GeneralLinearGroup.val_det_apply]


private theorem complete {A B m : ℤ} {p : ℕ} (hp : p.Prime)
    (ht : (((A:ℚ),(B:ℚ)),p) ∈ [((-18075, -935350),5), ((-435,4210),5), ((-75,-2950),5), ((3165,-31070),5),
   ((-46371,3907618),13), ((429,-10478),13)]) (hm : m ≠ 0)
    (away : ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((WeierstrassCurve.mk 0 0 0 ((m : ℚ) ^ 2 * A) ((m : ℚ) ^ 3 * B)).LFunction n : ℂ)) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
      ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((WeierstrassCurve.mk 0 0 0 ((m : ℚ) ^ 2 * A) ((m : ℚ) ^ 3 * B)).LFunction n : ℂ) := by
  obtain ⟨N,hN,f,hf⟩ := away
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hlev : 0 < N * p ^ 2 := Nat.mul_pos hN (pow_pos hp.pos 2)
  have : NeZero (N * p ^ 2) := ⟨hlev.ne'⟩
  obtain ⟨g, hg⟩ := translated N p hN hp f
  refine ⟨_,hlev,g,fun n hn ↦ ?_⟩
  rw [projected_coeff f g hg n]
  by_cases h : p ∣ n
  · let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp⟩
    have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
    have poly := ExceptionalTwists.completion_polynomial v (a := (A:ℚ)) (b := (B:ℚ))
      (hv.symm ▸ ht) (m:ℚ) (by exact_mod_cast hm)
    have van := vanishing_at_trivial_factor _ v poly n (hv.symm ▸ h)
    simp [h,van]
  · simpa [h] using hf n hn h

/-- Match the first four listed short models and their squarefree twists at indices prime to 5. -/
def H1 : Prop :=
  ∀ A B m : ℤ, (A,B) ∈ [(-18075,-935350),(-435,4210),(-75,-2950),(3165,-31070)] →
    m ≠ 0 → Squarefree m → ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ n : ℕ, 1 ≤ n → ¬ 5 ∣ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((WeierstrassCurve.mk 0 0 0 ((m : ℚ) ^ 2 * A) ((m : ℚ) ^ 3 * B)).LFunction n : ℂ)

/-- Match the last two listed short models and their squarefree twists at indices prime to 13. -/
def H2 : Prop :=
  ∀ A B m : ℤ, (A,B) ∈ [(-46371,3907618),(429,-10478)] →
    m ≠ 0 → Squarefree m → ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ n : ℕ, 1 ≤ n → ¬ 13 ∣ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((WeierstrassCurve.mk 0 0 0 ((m : ℚ) ^ 2 * A) ((m : ℚ) ^ 3 * B)).LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H4 := by
  intro h₅ h₁₃ A B m h hm hsf
  dsimp only
  intro _
  let E := (WeierstrassCurve.mk 0 0 0 ((m:ℚ) ^ 2 * (A:ℚ)) ((m:ℚ) ^ 3 * (B:ℚ)))
  have model : (⟨0,0,0,((m ^ 2 * A : ℤ):ℚ),((m ^ 3 * B : ℤ):ℚ)⟩ : WeierstrassCurve ℚ) = E := by
    ext <;> simp [E]
  rw [model]
  change ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)
  change (A,B) ∈ ([(-18075,-935350),(-435,4210),(-75,-2950),(3165,-31070)] : List (ℤ × ℤ))
    ++ [(-46371,3907618),(429,-10478)] at h
  rcases List.mem_append.mp h with h | h
  · apply complete (p := 5) (by decide) _ hm (h₅ A B m h hm hsf)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> cases h <;> norm_num
  · apply complete (p := 13) (by decide) _ hm (h₁₃ A B m h hm hsf)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h <;> norm_num

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3_H4_R1
