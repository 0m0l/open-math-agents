import OMAStatements.S_mo_512667
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Galois.Infinite

open Polynomial IntermediateField
open OMA.S_mo_512667

namespace Counterexample

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma cycl_irred (k : ℕ) : Irreducible (cyclotomic (3 ^ (k+1)) ℚ_[3]) := by
  let f := (cyclotomic (3 ^ (k+1)) ℤ_[3]).comp (X + C 1)
  have hm : f.Monic := (cyclotomic.monic _ _).comp_X_add_C 1
  have hw : f.IsWeaklyEisensteinAt (Ideal.span {(3 : ℤ_[3])}) := by
    have he := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 3 k
    have hw' : ((cyclotomic (3 ^ (k+1)) ℤ).comp (X + 1)).IsWeaklyEisensteinAt
        (Ideal.span {(3 : ℤ)}) := ⟨he.mem⟩
    have h := hw'.map (Int.castRingHom ℤ_[3])
    simpa [f, Polynomial.map_comp, Ideal.map_span] using h
  have hc : f.coeff 0 = (3 : ℤ_[3]) := by
    rw [coeff_zero_eq_eval_zero, show eval 0 f = eval 1 (cyclotomic (3 ^ (k+1)) ℤ_[3]) by simp [f, eval_comp]]
    exact eval_one_cyclotomic_prime_pow (p := 3) k
  have hnot : f.coeff 0 ∉ Ideal.span {(3 : ℤ_[3])} ^ 2 := by
    rw [hc, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    obtain ⟨a, ha⟩ := h
    have hn := congrArg norm ha
    rw [norm_mul, norm_pow] at hn
    have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p (p := 3)
    rw [h3] at hn
    have ha' := PadicInt.norm_le_one a
    norm_num at hn
    linarith
  have hp : Prime (3 : ℤ_[3]) := PadicInt.prime_p (p := 3)
  have hp' : (Ideal.span {(3 : ℤ_[3])}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hep : f.IsEisensteinAt (Ideal.span {(3 : ℤ_[3])}) :=
    ⟨by rw [hm.leadingCoeff]; exact fun h => hp'.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
      hw.mem, hnot⟩
  have hf : 0 < f.natDegree := by
    rw [show f.natDegree = (3 ^ (k+1)).totient by
      simp only [f, natDegree_comp, natDegree_cyclotomic, natDegree_X_add_C, mul_one]]
    exact Nat.totient_pos.mpr (by positivity)
  have hi := hep.irreducible hp' hm.isPrimitive hf
  have hmap := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).mp hi
  have ht : Irreducible ((taylorEquiv (1 : ℚ_[3])) (cyclotomic (3 ^ (k+1)) ℚ_[3])) := by
    change Irreducible (taylor (1 : ℚ_[3]) (cyclotomic (3 ^ (k+1)) ℚ_[3]))
    simpa [f, Polynomial.map_comp, taylor_apply] using hmap
  exact (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ_[3]))).mp ht

private lemma no_ninth_root {K : Type*} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] (hd : Module.finrank ℚ_[3] K = 2)
    (a : K) (ha : a ^ 9 = 1) : a ^ 3 = 1 := by
  by_contra hb
  have hp : IsPrimitiveRoot a 9 := by
    refine ⟨ha, fun n hn => ?_⟩
    have H := orderOf_dvd_of_pow_eq_one ha
    have hN := orderOf_dvd_of_pow_eq_one hn
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (show orderOf a ∣ 3^2 from H)
    interval_cases j
    · exact False.elim (hb (orderOf_dvd_iff_pow_eq_one.mp (hj' ▸ (by decide : 1 ∣ 3))))
    · exact False.elim (hb (orderOf_dvd_iff_pow_eq_one.mp (hj' ▸ (by decide : 3 ∣ 3))))
    · simpa [hj'] using hN
  have hm := hp.minpoly_eq_cyclotomic_of_irreducible (K := ℚ_[3]) (cycl_irred 1)
  have h := minpoly.natDegree_le (A := ℚ_[3]) a
  rw [← hm, natDegree_cyclotomic, hd] at h
  exact (by decide : ¬ (9 : ℕ).totient ≤ 2) h

private lemma pcard {K : Type*} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] (hd : Module.finrank ℚ_[3] K = 2)
    {z : K} (hz : IsPrimitiveRoot z 3) : pPowerRootsCard 3 K = 3 := by
  have he (a : K) (n : ℕ) (ha : a ^ (3 ^ n) = 1) : a ^ 3 = 1 := by
    induction n generalizing a with
    | zero => simp [show a = 1 by simpa using ha]
    | succ n ih =>
      apply no_ninth_root hd
      have hb : (a ^ 3) ^ (3 ^ n) = 1 := by
        rwa [← pow_mul, Nat.mul_comm, ← pow_succ]
      simpa [← pow_mul] using ih (a ^ 3) hb
  unfold pPowerRootsCard
  have hs : {a : K | ∃ n : ℕ, a ^ (3 ^ n) = 1} = {a : K | a ^ 3 = 1} := by
    ext a
    exact ⟨fun ⟨n, hn⟩ => he a n hn, fun h => ⟨1, by simpa using h⟩⟩
  rw [hs]
  exact ((Nat.card_congr ((rootsOfUnityEquivNthRoots K 3).trans
    (Equiv.subtypeEquivRight fun a => by simp [mem_nthRoots]))).symm).trans
      hz.card_rootsOfUnity

private noncomputable def intNorm {K : Type*} [Field K] [Algebra ℚ_[3] K] :
    integralClosure (PadicInt.subring 3) K →* ℤ_[3] where
  toFun x := ⟨Algebra.norm ℚ_[3] (x : K), by
    let : IsFractionRing (PadicInt.subring 3) ℚ_[3] := PadicInt.isFractionRing
    let : IsIntegrallyClosed (PadicInt.subring 3) := by change IsIntegrallyClosed ℤ_[3]; infer_instance
    have hx : IsIntegral (PadicInt.subring 3) (x : K) := x.property
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (Algebra.isIntegral_norm ℚ_[3] hx)
    exact ha ▸ a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ (x : K) (y : K))

private lemma norm_reflects_unit {K : Type*} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] [IsGalois ℚ_[3] K]
    (x : integralClosure (PadicInt.subring 3) K) (h : IsUnit (intNorm x)) :
    IsUnit x := by
  classical
  let f (σ : K ≃ₐ[ℚ_[3]] K) : integralClosure (PadicInt.subring 3) K :=
    ⟨σ (x : K), IsIntegral.map (σ.restrictScalars (PadicInt.subring 3)) x.property⟩
  have he : x * ∏ σ ∈ (Finset.univ : Finset (K ≃ₐ[ℚ_[3]] K)).erase 1, f σ =
      algebraMap (PadicInt.subring 3) _ (intNorm x) := by
    apply Subtype.ext
    change (x : K) * (algebraMap (integralClosure (PadicInt.subring 3) K) K)
      (∏ σ ∈ (Finset.univ : Finset (K ≃ₐ[ℚ_[3]] K)).erase 1, f σ) =
      algebraMap ℚ_[3] K (Algebra.norm ℚ_[3] (x : K))
    rw [map_prod, Algebra.norm_eq_prod_automorphisms]
    exact Finset.mul_prod_erase (Finset.univ : Finset (K ≃ₐ[ℚ_[3]] K))
      (fun σ => σ (x : K)) (Finset.mem_univ (1 : K ≃ₐ[ℚ_[3]] K))
  exact isUnit_of_mul_isUnit_left (he ▸ h.map (algebraMap (PadicInt.subring 3) _))

private lemma unif {K : Type*} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] [IsCyclotomicExtension {3} ℚ_[3] K]
    {z : K} (hz : IsPrimitiveRoot z 3) :
    IsUniformizer 3 K (z - 1) := by
  let := IsCyclotomicExtension.isGalois {3} ℚ_[3] K
  let x : integralClosure (PadicInt.subring 3) K :=
    ⟨z - 1, ((hz.isIntegral (by decide)).tower_top (A := PadicInt.subring 3)).sub isIntegral_one⟩
  have hn : intNorm x = 3 := by
    apply Subtype.ext
    change Algebra.norm ℚ_[3] (z - 1) = ((3 : ℤ_[3]) : ℚ_[3])
    exact IsPrimitiveRoot.norm_sub_one_of_prime_ne_two (k := 0) hz (cycl_irred 0) (by decide)
  have hi : Irreducible (3 : ℤ_[3]) := PadicInt.irreducible_p (p := 3)
  refine ⟨x, rfl, ⟨fun h => hi.not_isUnit (hn ▸ h.map intNorm), ?_⟩⟩
  intro a b hab
  have h : (3 : ℤ_[3]) = intNorm a * intNorm b := by rw [← hn, hab, map_mul]
  exact (hi.isUnit_or_isUnit h).imp (norm_reflects_unit a) (norm_reflects_unit b)

private abbrev F₃ := ZMod 3

private def phase {E : Type*} [Field E] (z : E) (i : F₃) : E := z ^ i.val

private lemma phase_add {E : Type*} [Field E] {z : E} (hz : z^3 = 1) (i j : F₃) :
    phase z (i+j) = phase z i * phase z j := by
  rw [phase, ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]
  rfl

private lemma phase_inj {E : Type*} [Field E] {z : E} (hz : IsPrimitiveRoot z 3) :
    Function.Injective (phase z) := by
  intro i j h
  exact ZMod.val_injective 3 (hz.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)

private lemma same_pow {E : Type*} [Field E] {z a b : E} {n : ℕ} [NeZero n] (hz : IsPrimitiveRoot z n)
    (hb : b ≠ 0) (h : a^n = b^n) : ∃ j < n, a = z^j * b := by
  obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one (ξ := a / b)
    (by rw [div_pow, h, div_self (pow_ne_zero _ hb)])
  exact ⟨j, hj, (div_eq_iff hb).mp he.symm⟩

private lemma same_cube {E : Type*} [Field E] {z a b : E} (hz : IsPrimitiveRoot z 3)
    (hb : b ≠ 0) (h : a^3 = b^3) : ∃ i : F₃, a = phase z i * b := by
  obtain ⟨j, hj, he⟩ := same_pow hz hb h
  exact ⟨j, by simpa [phase, ZMod.val_natCast, Nat.mod_eq_of_lt hj] using he⟩

private lemma prim_nine {E : Type*} [Field E] {z w : E}
    (hz : IsPrimitiveRoot z 3) (hw : w^3 = z) : IsPrimitiveRoot w 9 := by
  have h9 : w^9 = 1 := by rw [show (9 : ℕ) = 3*3 by decide, pow_mul, hw, hz.pow_eq_one]
  refine ⟨h9, fun n hn => ?_⟩
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (show orderOf w ∣ 3^2 from orderOf_dvd_of_pow_eq_one h9)
  have hne : ¬ orderOf w ∣ 3 := fun h =>
    hz.ne_one (by decide) (hw.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hd := orderOf_dvd_of_pow_eq_one hn
  interval_cases j <;> norm_num at he <;> simp_all

private lemma scale_iterate {K E : Type*} [Field K] [Field E] [Algebra K E]
    (σ : E ≃ₐ[K] E) {a c : E} (h : σ a = c*a) (hc : σ c = c) (n : ℕ) :
    (σ ^ n) a = c^n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, h, pow_succ']
    ring

private lemma cube_fix {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) (σ : E ≃ₐ[K] E) {a : E}
    (ha : σ (a^3) = a^3) : (σ^3) a = a := by
  by_cases hn : a = 0
  · simp [hn]
  obtain ⟨j, _, hj⟩ := same_pow (hz.map_of_injective (algebraMap K E).injective) hn
    (by rwa [← map_pow] : (σ a)^3 = a^3)
  rw [scale_iterate σ hj (by simp) 3, pow_right_comm,
    ← map_pow, hz.pow_eq_one, map_one, one_pow, one_mul]

private lemma radical_nonzero {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {w : E} {u : F₃ → E}
    (hw : w^3 = algebraMap K E z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1) (i : F₃) :
    u i ≠ 0 := by
  intro he
  have hh := hu i
  rw [he, zero_pow (by decide : (3 : ℕ) ≠ 0), eq_comm, sub_eq_zero] at hh
  have hh' := congrArg (fun x : E => x ^ 3) hh
  have hp := hz.map_of_injective (algebraMap K E).injective
  rw [mul_pow, hw, phase, pow_right_comm, hp.pow_eq_one, one_pow, mul_one, one_pow] at hh'
  exact hp.ne_one (by decide) hh'

private lemma radical_image {K E B : Type*} [Field K] [Field E] [Field B]
    [Algebra K E] [Algebra K B] (f : E →ₐ[K] B)
    {z : K} (hz : IsPrimitiveRoot z 3) {w : E} {W : B}
    {u : F₃ → E} {U : F₃ → B} (hw : w^3 = algebraMap K E z)
    (hW : W^3 = algebraMap K B z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1)
    (hU : ∀ i, (U i)^3 = W * phase (algebraMap K B z) i - 1) :
    ∃ r : F₃, f w = phase (algebraMap K B z) r * W ∧
      ∀ i, ∃ t : F₃, f (u i) = phase (algebraMap K B z) t * U (i+r) := by
  have hp := hz.map_of_injective (algebraMap K B).injective
  obtain ⟨r, hr⟩ := same_cube hp (prim_nine hp hW |>.ne_zero (by decide))
    (by rw [← map_pow, hw, f.commutes, hW] : (f w)^3 = W^3)
  refine ⟨r, hr, fun i => ?_⟩
  apply same_cube hp (radical_nonzero hz hW hU (i+r))
  rw [← map_pow, hu, map_sub, map_one, map_mul, hr, hU, phase_add hp.pow_eq_one]
  simp only [phase, map_pow, f.commutes]
  ring

private lemma product_cube {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {w : E} {u : F₃ → E}
    (hw : w^3 = algebraMap K E z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1) :
    (u 0 * u 1 * u 2)^3 = algebraMap K E (z-1) := by
  let Z := algebraMap K E z
  have hZ := hz.map_of_injective (algebraMap K E).injective
  have hsum : Z^2 + Z + 1 = 0 := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr (hZ.ne_one (by decide)) : Z-1 ≠ 0))
    rw [mul_zero]
    linear_combination hZ.pow_eq_one
  simp only [mul_pow, hu, map_sub, map_one]
  change (w*Z^0-1)*(w*Z^1-1)*(w*Z^2-1) = Z-1
  linear_combination w^3 * hZ.pow_eq_one + hw + (w - w^2 * Z) * hsum

private lemma cycl_image {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {a w : E} (ha : a^3 = w)
    (hw : w^3 = algebraMap K E z) (σ : E ≃ₐ[K] E) :
    ∃ j : ℕ, σ a = a^(3*j+1) := by
  have hp := prim_nine (hz.map_of_injective (algebraMap K E).injective) hw
  have hn : a ≠ 0 := by
    intro h
    exact hp.ne_zero (by decide) (by simp [← ha, h])
  obtain ⟨j, _, hj⟩ := same_pow hp hn
    (by rw [← map_pow, show a^9 = algebraMap K E z by
      rw [show (9 : ℕ) = 3*3 by decide, pow_mul, ha, hw], σ.commutes] :
        (σ a)^9 = a^9)
  exact ⟨j, by rw [hj, ← ha, ← pow_mul, pow_succ]⟩

private lemma radical_mem {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 3)
    {a w : AlgebraicClosure K} {u : F₃ → AlgebraicClosure K}
    (ha : a^3 = w) (hw : w^3 = algebraMap K (AlgebraicClosure K) z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K (AlgebraicClosure K) z) i - 1) :
    a ∈ maxProPExt 3 K ∧ w ∈ maxProPExt 3 K ∧ ∀ i, u i ∈ maxProPExt 3 K := by
  classical
  let S := insert a (Set.range u)
  let L := adjoin K S
  have haL : a ∈ L := subset_adjoin _ _ (Set.mem_insert _ _)
  have hwL : w ∈ L := ha ▸ pow_mem haL 3
  have huL (i) : u i ∈ L := subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have : Normal K L := by
    apply normal_iff_forall_map_le'.mpr
    intro σ
    change (adjoin K S).map σ.toAlgHom ≤ L
    rw [adjoin_map]
    apply adjoin_le_iff.mpr
    rintro y ⟨x, hx, rfl⟩
    rcases (Set.mem_insert_iff.mp hx) with rfl | ⟨i, rfl⟩
    · obtain ⟨j, hj⟩ := cycl_image hz ha hw σ
      exact hj ▸ pow_mem haL _
    · obtain ⟨_, _, h⟩ := radical_image σ.toAlgHom hz hw hw hu hu
      obtain ⟨t, ht⟩ := h i
      exact ht ▸ L.mul_mem (pow_mem (L.algebraMap_mem z) _) (huL _)
  have : FiniteDimensional K L := by
    have hS : S.Finite := (Set.finite_range u).insert _
    let := hS.fintype
    exact finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hP : IsPGroup 3 (L ≃ₐ[K] L) := by
    intro σ
    refine ⟨2, ?_⟩
    let A : L := ⟨a, haL⟩
    let W : L := ⟨w, hwL⟩
    let U (i) : L := ⟨u i, huL i⟩
    have hA : A^3 = W := Subtype.ext ha
    have hW : W^3 = algebraMap K L z := Subtype.ext hw
    have hU (i) : (U i)^3 = W * phase (algebraMap K L z) i - 1 := Subtype.ext (hu i)
    have hfix : (σ^3) W = W := cube_fix hz σ (by rw [hW, σ.commutes])
    have hAA : ((σ^3)^3) A = A := cube_fix hz (σ^3) (by rw [hA, hfix])
    have hUU (i) : ((σ^3)^3) (U i) = U i := cube_fix hz (σ^3)
      (by simp only [hU, map_sub, map_mul, map_one, hfix, phase, map_pow, AlgEquiv.commutes])
    rw [show (3:ℕ)^2 = 3*3 by decide, pow_mul]
    apply AlgEquiv.coe_toAlgHom_injective
    apply adjoin_algHom_ext K
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · exact hAA
    · exact hUU i
  have hle : L ≤ maxProPExt 3 K := le_sSup ⟨inferInstance, inferInstance, hP⟩
  exact ⟨hle haL, hle hwL, fun i => hle (huL i)⟩

private instance max_normal {K : Type*} [Field K] : Normal K (maxProPExt 3 K) := by
  unfold maxProPExt
  rw [sSup_eq_iSup']
  exact normal_iSup (h := fun L => L.property.2.1)

private lemma no_uniformizer_cube {K : Type*} [Field K] [Algebra ℚ_[3] K]
    {π z : K} (hπ : IsUniformizer 3 K π) (hz : z^3 = 1) (b : K) (j : ℕ)
    (hb : b^3 * z^j = π) : False := by
  obtain ⟨x, hx, hi⟩ := hπ
  let R := PadicInt.subring 3
  have hzint : IsIntegral R z :=
    IsIntegral.of_pow (by decide : 0 < 3) (hz ▸ isIntegral_one)
  have hzinv : IsIntegral R z⁻¹ :=
    IsIntegral.of_pow (by decide : 0 < 3) (by rw [inv_pow, hz, inv_one]; exact isIntegral_one)
  have hzn : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hbi : IsIntegral R b := by
    apply IsIntegral.of_pow (by decide : 0 < 3)
    have he : b^3 = (x : K) * (z⁻¹)^j := by
      rw [hx, ← hb, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hzn), mul_one]
    rw [he]
    exact x.property.mul (hzinv.pow _)
  let B : integralClosure R K := ⟨b, hbi⟩
  let Z : integralClosure R K := ⟨z, hzint⟩
  have he : x = B * (B^2 * Z^j) := by
    apply Subtype.ext
    change (x : K) = b * (b^2 * z^j)
    rw [hx, ← hb]
    ring
  have hZ : IsUnit Z := (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp
    (by rw [show Z^3 = 1 from Subtype.ext hz]; exact isUnit_one)
  have hB : IsUnit B := (hi.isUnit_or_isUnit he).elim id (fun h => by
    rw [pow_two, mul_assoc] at h
    exact isUnit_of_mul_isUnit_left h)
  exact hi.not_isUnit (he ▸ hB.mul ((hB.pow 2).mul (hZ.pow j)))

private lemma dense_fixed {K E : Type*} [Field K] [Field E] [Algebra K E]
    [IsGalois K E] {ι : Type*} {x : ι → E ≃ₐ[K] E}
    (hd : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤)
    {a : E} (ha : ∀ i, x i a = a) : ∃ b : K, algebraMap K E b = a := by
  let T := MulAction.stabilizer (E ≃ₐ[K] E) a
  have hc : IsClosed (T : Set (E ≃ₐ[K] E)) :=
    (⟨T, stabilizer_isOpen_of_isIntegral a⟩ :
      OpenSubgroup (E ≃ₐ[K] E)).isClosed
  have ht : (⊤ : Subgroup (E ≃ₐ[K] E)) ≤ T := hd ▸
    Subgroup.topologicalClosure_minimal _
      (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact ha i) hc
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K E), IntermediateField.mem_fixedField_iff]
  intro σ _
  exact ht (Subgroup.mem_top σ)

private lemma comm_fix {K E : Type*} [Field K] [Field E] [Algebra K E]
    (σ τ : E ≃ₐ[K] E) (u : E) :
    groupComm σ τ u = u ↔ σ (τ u) = τ (σ u) := by
  change (τ*σ)⁻¹ ((σ*τ) u) = u ↔ _
  exact (AlgEquiv.symm_apply_eq _).trans Iff.rfl

private lemma scale_u {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {w : E} {u : F₃ → E}
    (hw : w^3 = algebraMap K E z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1)
    (σ : E ≃ₐ[K] E) (hs : σ w = w) (i : F₃) :
    ∃ t : F₃, σ (u i) = phase (algebraMap K E z) t * u i := by
  apply same_cube (hz.map_of_injective (algebraMap K E).injective) (radical_nonzero hz hw hu i)
  rw [← map_pow, hu, map_sub, map_mul, map_one, hs]
  simp [phase]

private lemma tail_comm {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {w : E} {u : F₃ → E}
    (hw : w^3 = algebraMap K E z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1)
    (σ τ : E ≃ₐ[K] E) (hs : σ w = w) (ht : τ w = w) (i : F₃) :
    groupComm σ τ (u i) = u i := by
  obtain ⟨s, hσ⟩ := scale_u hz hw hu σ hs i
  obtain ⟨t, hτ⟩ := scale_u hz hw hu τ ht i
  apply (comm_fix σ τ _).mpr
  rw [hσ, hτ, map_mul, map_mul, hσ, hτ]
  simp only [phase, map_pow, AlgEquiv.commutes]
  ring

private lemma commuting_fixes_product {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {w : E} {u : F₃ → E}
    (hw : w^3 = algebraMap K E z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1)
    (σ τ : E ≃ₐ[K] E) (hs : σ w = w) (ht : τ w ≠ w)
    (hc : ∀ i, groupComm σ τ (u i) = u i) :
    σ (u 0 * u 1 * u 2) = u 0 * u 1 * u 2 := by
  classical
  let Z := algebraMap K E z
  have hZ := hz.map_of_injective (algebraMap K E).injective
  obtain ⟨r, hr, h⟩ := radical_image τ.toAlgHom hz hw hw hu hu
  change τ w = phase Z r * w at hr
  have hne : r ≠ 0 := by
    intro he
    exact ht (by simpa [he, phase] using hr)
  choose t hσ using scale_u hz hw hu σ hs
  have hstep (i : F₃) : t (i+r) = t i := by
    obtain ⟨k, hk⟩ := h i
    change τ (u i) = phase Z k * u (i+r) at hk
    have e := (comm_fix σ τ _).mp (hc i)
    rw [hk, hσ i, map_mul, map_mul, hσ (i+r), hk] at e
    have hf (ρ : E ≃ₐ[K] E) (m : F₃) : ρ (phase Z m) = phase Z m := by simp [phase, Z]
    rw [hf, hf, ← mul_assoc, ← mul_assoc, mul_comm (phase Z (t i))] at e
    apply phase_inj hZ
    exact mul_left_cancel₀ (pow_ne_zero _ (hZ.ne_zero (by decide)))
      (mul_right_cancel₀ (radical_nonzero hz hw hu (i+r)) e)
  have he : r = 1 ∨ r = 2 := by
    fin_cases r
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h1 : t 1 = t 0 := by
    rcases he with rfl | rfl
    · exact hstep 0
    · exact (hstep 2).trans (hstep 0)
  have h2 : t 2 = t 0 := by
    rcases he with rfl | rfl
    · exact (hstep 1).trans h1
    · exact hstep 0
  rw [map_mul, map_mul, hσ, hσ, hσ, h1, h2]
  have hpow : (phase Z (t 0))^3 = 1 := by
    rw [phase, pow_right_comm, hZ.pow_eq_one, one_pow]
  linear_combination u 0 * u 1 * u 2 * hpow

private lemma cycl_comm {K E : Type*} [Field K] [Field E] [Algebra K E]
    {z : K} (hz : IsPrimitiveRoot z 3) {a w : E} (ha : a^3 = w)
    (hw : w^3 = algebraMap K E z) (σ τ : E ≃ₐ[K] E) :
    groupComm σ τ a = a := by
  obtain ⟨i, hi⟩ := cycl_image hz ha hw σ
  obtain ⟨j, hj⟩ := cycl_image hz ha hw τ
  apply (comm_fix σ τ _).mpr
  rw [hi, hj, map_pow, map_pow, hi, hj, ← pow_mul, ← pow_mul, Nat.mul_comm]

private lemma generators_contradiction {K : Type*} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] (hd : Module.finrank ℚ_[3] K = 2)
    {z : K} (hz : IsPrimitiveRoot z 3) (hπ : IsUniformizer 3 K (z-1))
    {E : Type*} [Field E] [Algebra K E] [IsGalois K E]
    {a w : E} {u : F₃ → E} (ha : a^3 = w) (hw : w^3 = algebraMap K E z)
    (hu : ∀ i, (u i)^3 = w * phase (algebraMap K E z) i - 1)
    (x : Fin 4 → E ≃ₐ[K] E)
    (hgen : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤)
    (hrel : x 0 ^ 3 * groupComm (x 0) (x 1) * groupComm (x 2) (x 3) = 1)
    (hfix : ∀ i : Fin 2, x i.succ.succ w = w ∧
      x i.succ.succ (u 0 * u 1 * u 2) = u 0 * u 1 * u 2) : False := by
  have hact (y : E) : (x 0 ^ 3) (groupComm (x 0) (x 1) (groupComm (x 2) (x 3) y)) = y := by
    exact DFunLike.congr_fun hrel y
  have hA := hact a
  rw [cycl_comm hz ha hw, cycl_comm hz ha hw] at hA
  have h0 : x 0 w = w := by
    have hZ := hz.map_of_injective (algebraMap K E).injective
    obtain ⟨j, hj⟩ := cycl_image hz ha hw (x 0)
    have h27 : a^27 = 1 := by
      rw [show (27 : ℕ) = 3*3*3 by decide, pow_mul, pow_mul, ha, hw, hZ.pow_eq_one]
    have he : a * a^(9*j) = a := by
      simp only [pow_succ', pow_zero, AlgEquiv.mul_apply, AlgEquiv.one_apply] at hA
      simp only [map_pow, hj] at hA
      rw [← pow_mul, ← pow_mul,
        show (3*j+1)*((3*j+1)*(3*j+1)) = 1 + 9*j + 27*(j^3+j^2) by ring,
        pow_add, pow_add, pow_mul a 27, h27, one_pow, mul_one, pow_one] at hA
      exact hA
    have han : a ≠ 0 := by
      intro h
      exact (prim_nine hZ hw).ne_zero (by decide) (by simp [← ha, h])
    have he' : a^(9*j) = 1 := mul_left_cancel₀ han (he.trans (mul_one a).symm)
    rw [← ha, map_pow, hj, ← pow_mul, show (3*j+1)*3 = 9*j+3 by ring,
      pow_add, he', one_mul]
  have h1 : x 1 w ≠ w := by
    intro h
    obtain ⟨b, hb⟩ := dense_fixed hgen (a := w) (by
      intro i
      fin_cases i
      · exact h0
      · exact h
      · exact (hfix 0).1
      · exact (hfix 1).1)
    have hb3 : b^3 = z := (algebraMap K E).injective (by rw [map_pow, hb, hw])
    have hb9 : b^9 = 1 := (prim_nine hz hb3).pow_eq_one
    exact hz.ne_one (by decide) (hb3.symm.trans (no_ninth_root hd b hb9))
  have hcu (i : F₃) : groupComm (x 0) (x 1) (u i) = u i := by
    have h := hact (u i)
    have htail := tail_comm hz hw hu (x 2) (x 3)
      (show x 2 w = w from (hfix 0).1) (show x 3 w = w from (hfix 1).1) i
    rw [htail] at h
    apply (x 0 ^ 3).injective
    rw [h]
    symm
    apply cube_fix hz
    rw [hu, map_sub, map_mul, map_one, h0]
    simp [phase]
  let v := u 0 * u 1 * u 2
  have hv : v^3 = algebraMap K E (z-1) := product_cube hz hw hu
  have h0v : x 0 v = v := commuting_fixes_product hz hw hu _ _ h0 h1 hcu
  have hZ := hz.map_of_injective (algebraMap K E).injective
  have hwn := (prim_nine hZ hw).ne_zero (by decide)
  have hvn : v ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (3 : ℕ) ≠ 0), map_sub, map_one, eq_comm, sub_eq_zero] at hv
    exact hZ.ne_one (by decide) hv
  obtain ⟨r, hr⟩ := same_cube hZ hwn (by rw [← map_pow, hw, AlgEquiv.commutes] :
    (x 1 w)^3 = w^3)
  obtain ⟨t, ht⟩ := same_cube hZ hvn (by rw [← map_pow, hv, AlgEquiv.commutes] :
    (x 1 v)^3 = v^3)
  have hrn : r ≠ 0 := fun h => h1 (by simpa [h, phase] using hr)
  let k := t / r
  let b := v / w^k.val
  have hk : r * k = t := by dsimp [k]; field_simp
  have hphase : (phase (algebraMap K E z) r)^k.val = phase (algebraMap K E z) t := by
    rw [← hk, phase, phase, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hZ.pow_eq_one]
  have hb : ∀ i, x i b = b := by
    intro i
    fin_cases i
    · change x 0 (v / w^k.val) = _
      rw [map_div₀ (x 0), map_pow, h0, h0v]
    · change x 1 (v / w^k.val) = _
      rw [map_div₀ (x 1), map_pow, hr, ht, mul_pow, hphase]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (hZ.ne_zero (by decide)))
    · change x (0 : Fin 2).succ.succ (v / w^k.val) = _
      rw [map_div₀ (x (0 : Fin 2).succ.succ), map_pow, (hfix 0).1, (hfix 0).2]
    · change x (1 : Fin 2).succ.succ (v / w^k.val) = _
      rw [map_div₀ (x (1 : Fin 2).succ.succ), map_pow, (hfix 1).1, (hfix 1).2]
  obtain ⟨B, hB⟩ := dense_fixed hgen hb
  apply no_uniformizer_cube hπ hz.pow_eq_one B k.val
  apply (algebraMap K E).injective
  rw [map_mul, map_pow, map_pow, hB]
  change (v / w^k.val)^3 * (algebraMap K E z)^k.val = _
  rw [div_pow, hv, pow_right_comm w k.val 3, hw, div_mul_cancel₀ _ (pow_ne_zero _ (hZ.ne_zero (by decide)))]

end Counterexample

open Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512667.main) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro H
  let K := CyclotomicField 3 ℚ_[3]
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ_[3] K
    (Set.mem_singleton (3 : ℕ)) (by decide)
  have := IsCyclotomicExtension.finiteDimensional {3} ℚ_[3] K
  have hd : Module.finrank ℚ_[3] K = 2 := by
    exact (IsCyclotomicExtension.finrank K (cycl_irred 0)).trans (by decide)
  have hq := pcard hd hz
  have hπ := unif hz
  have hq' : 1 < pPowerRootsCard 3 K := by rw [hq]; decide
  have H' := H 3 (by decide) K hq' (z-1) hπ
  dsimp only at H'
  rw [hd, hq] at H'
  obtain ⟨x, hgen, hrel, hnormal⟩ := H'
  let B := AlgebraicClosure K
  let Z := algebraMap K B z
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq Z (by decide : 0 < 3)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 3)
  classical
  choose u hu using fun i : F₃ =>
    IsAlgClosed.exists_pow_nat_eq (w * phase Z i - 1) (by decide : 0 < 3)
  obtain ⟨haE, hwE, huE⟩ := radical_mem hz ha hw hu
  let E := maxProPExt 3 K
  have : IsGalois K E := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let A : E := ⟨a, haE⟩
  let W : E := ⟨w, hwE⟩
  let U (i) : E := ⟨u i, huE i⟩
  have hA : A^3 = W := Subtype.ext ha
  have hW : W^3 = algebraMap K E z := Subtype.ext hw
  have hU (i) : (U i)^3 = W * phase (algebraMap K E z) i - 1 := Subtype.ext (hu i)
  have hv := product_cube hz hW hU
  have hWmem : w ∈ kummerExt 3 K (z-1) := by
    apply subset_adjoin
    refine ⟨2, Or.inl ?_⟩
    exact (prim_nine (hz.map_of_injective (algebraMap K B).injective) hw).pow_eq_one
  have hvMem : ((U 0 * U 1 * U 2 : E) : B) ∈ kummerExt 3 K (z-1) := by
    apply subset_adjoin
    exact ⟨1, Or.inr (congrArg (fun y : E => (y : B)) hv)⟩
  have ht (i : Fin 2) : ∀ α : E, (α : B) ∈ kummerExt 3 K (z-1) →
      x i.succ.succ α = α := by
    intro α hα
    have hm : x i.succ.succ ∈
        ((Subgroup.normalClosure (Set.range (fun j : Fin 2 => x j.succ.succ))).topologicalClosure :
          Set (E ≃ₐ[K] E)) :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_range_self i))
    rw [hnormal] at hm
    exact hm α hα
  have hrel' : x 0 ^ 3 * groupComm (x 0) (x 1) * groupComm (x 2) (x 3) = 1 := by
    simpa [demushkinRelator, commPairProd, mul_assoc] using hrel
  exact generators_contradiction hd hz hπ hA hW hU x hgen hrel'
    (fun i => ⟨ht i W hWmem, ht i _ hvMem⟩)
