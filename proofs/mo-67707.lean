import OMAStatements.S_mo_67707
import Mathlib

namespace OMA.W3028

open Polynomial

universe u

variable (k : Type u) [Field k]

abbrev RR := Polynomial (Polynomial k)

noncomputable instance instCRRR : CommRing (RR k) := inferInstance

noncomputable def sV : RR k := X
noncomputable def tV : RR k := C X
noncomputable def cV : RR k := C (X ^ 2 + X ^ 3)
noncomputable def qV : RR k := X ^ 2 - C (X ^ 2 + X ^ 3)

noncomputable def BB : Subalgebra k (RR k) := Algebra.adjoin k {tV k, qV k, sV k * qV k}

noncomputable instance instCRBB : CommRing (BB k) := inferInstance

variable {k}

lemma tV_mem : tV k ∈ BB k := Algebra.subset_adjoin (by simp)
lemma qV_mem : qV k ∈ BB k := Algebra.subset_adjoin (by simp)
lemma sqV_mem : sV k * qV k ∈ BB k := Algebra.subset_adjoin (by simp)

lemma C_mem (a : Polynomial k) : (C a : RR k) ∈ BB k := by
  induction a using Polynomial.induction_on with
  | C c =>
    have : (C (C c) : RR k) = algebraMap k (RR k) c := by
      simp [Polynomial.algebraMap_apply]
    rw [this]; exact (BB k).algebraMap_mem c
  | add p q hp hq => rw [C_add]; exact add_mem hp hq
  | monomial n c ih =>
    have : (C (C c * X ^ (n + 1)) : RR k) = C (C c * X ^ n) * tV k := by
      simp [tV, pow_succ, mul_assoc]
    rw [this]; exact mul_mem ih tV_mem

lemma cV_mem : cV k ∈ BB k := C_mem _

lemma s_sq : sV k ^ 2 = qV k + cV k := by
  simp [sV, qV, cV]

lemma decomp (f : RR k) : ∃ e0 ∈ BB k, ∃ e1 ∈ BB k, f = e0 + sV k * e1 := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨C a, C_mem a, 0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨a0, ha0, a1, ha1, rfl⟩ := hp
    obtain ⟨b0, hb0, b1, hb1, rfl⟩ := hq
    exact ⟨a0 + b0, add_mem ha0 hb0, a1 + b1, add_mem ha1 hb1, by ring⟩
  | monomial n a ih =>
    obtain ⟨e0, he0, e1, he1, he⟩ := ih
    refine ⟨(qV k + cV k) * e1, mul_mem (add_mem qV_mem cV_mem) he1, e0, he0, ?_⟩
    have h1 : (C a * X ^ (n + 1) : RR k) = sV k * (C a * X ^ n) := by
      simp [sV, pow_succ]; ring
    rw [h1, he, ← s_sq]; ring

lemma qmul_mem (f : RR k) : qV k * f ∈ BB k := by
  obtain ⟨e0, he0, e1, he1, rfl⟩ := decomp f
  have : qV k * (e0 + sV k * e1) = qV k * e0 + (sV k * qV k) * e1 := by ring
  rw [this]
  exact add_mem (mul_mem qV_mem he0) (mul_mem sqV_mem he1)

variable (k)

noncomputable def ev0 : RR k →+* k :=
  (Polynomial.evalRingHom (0 : k)).comp (Polynomial.evalRingHom (0 : Polynomial k))

noncomputable def P0 : Ideal (RR k) := RingHom.ker (ev0 k)

instance : (P0 k).IsPrime := RingHom.ker_isPrime _

noncomputable def mB : Ideal (BB k) := (P0 k).comap ((BB k).val : BB k →+* RR k)

instance : (mB k).IsPrime := Ideal.comap_isPrime _ _

def AA : Type u := Localization.AtPrime (mB k)
def AP : Type u := Localization.AtPrime (P0 k)

noncomputable instance : CommRing (AA k) := inferInstanceAs (CommRing (Localization.AtPrime (mB k)))
noncomputable instance : Algebra (BB k) (AA k) :=
  inferInstanceAs (Algebra (BB k) (Localization.AtPrime (mB k)))
instance : IsLocalization.AtPrime (AA k) (mB k) :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime (mB k)) (mB k))
noncomputable instance : CommRing (AP k) := inferInstanceAs (CommRing (Localization.AtPrime (P0 k)))
noncomputable instance : Algebra (RR k) (AP k) :=
  inferInstanceAs (Algebra (RR k) (Localization.AtPrime (P0 k)))
instance : IsLocalization.AtPrime (AP k) (P0 k) :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime (P0 k)) (P0 k))

instance : IsLocalRing (AA k) := IsLocalization.AtPrime.isLocalRing (AA k) (mB k)
instance : IsLocalRing (AP k) := IsLocalization.AtPrime.isLocalRing (AP k) (P0 k)
instance : IsDomain (AA k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R := BB k) (S := AA k) (M := (mB k).primeCompl)
    (Ideal.primeCompl_le_nonZeroDivisors (mB k))
instance : IsDomain (AP k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R := RR k) (S := AP k) (M := (P0 k).primeCompl)
    (Ideal.primeCompl_le_nonZeroDivisors (P0 k))

instance : Algebra.FiniteType k (BB k) := by
  refine (Subalgebra.fg_iff_finiteType _).1 ?_
  exact (Subalgebra.fg_def).2 ⟨_, ((Set.finite_singleton _).insert _).insert _, rfl⟩

instance : IsNoetherianRing (BB k) := Algebra.FiniteType.isNoetherianRing k (BB k)

instance : IsNoetherianRing (AA k) :=
  IsLocalization.isNoetherianRing (mB k).primeCompl (AA k) inferInstance

noncomputable def jA : AA k →+* AP k :=
  IsLocalization.map (AP k) ((BB k).val : BB k →+* RR k)
    (show (mB k).primeCompl ≤ (P0 k).primeCompl.comap ((BB k).val : BB k →+* RR k) from
      fun _ h => h)

noncomputable instance : Algebra (AA k) (AP k) := (jA k).toAlgebra

variable {k}

lemma ev0_sV : ev0 k (sV k) = 0 := by simp [ev0, sV]
lemma ev0_tV : ev0 k (tV k) = 0 := by simp [ev0, tV]
lemma ev0_qV : ev0 k (qV k) = 0 := by simp [ev0, qV]

lemma jA_alg (b : BB k) :
    algebraMap (AA k) (AP k) (algebraMap (BB k) (AA k) b) = algebraMap (RR k) (AP k) b := by
  change jA k _ = _
  exact IsLocalization.map_eq _ _

lemma jA_mk' (b : BB k) (g : (mB k).primeCompl) (hg : (g : RR k) ∈ (P0 k).primeCompl) :
    algebraMap (AA k) (AP k) (IsLocalization.mk' (AA k) b g) =
      IsLocalization.mk' (AP k) (b : RR k) ⟨(g : RR k), hg⟩ := by
  change jA k _ = _
  exact IsLocalization.map_mk' _ _ _

lemma mem_P0compl (g : RR k) : g ∈ (P0 k).primeCompl ↔ ev0 k g ≠ 0 := by
  simp [Ideal.primeCompl, P0, RingHom.mem_ker]

lemma mem_mBcompl (g : BB k) : g ∈ (mB k).primeCompl ↔ ev0 k (g : RR k) ≠ 0 := by
  simp [Ideal.primeCompl, mB, P0, RingHom.mem_ker]

variable (k) in
noncomputable def sA : AP k := algebraMap (RR k) (AP k) (sV k)

lemma decompAP (x : AP k) : ∃ α β : AA k,
    x = algebraMap (AA k) (AP k) α + sA k * algebraMap (AA k) (AP k) β := by
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (P0 k).primeCompl x
  obtain ⟨g0, hg0, g1, hg1, hg⟩ := decomp (g : RR k)
  set gb := g0 - sV k * g1 with hgb
  have hN : g0 * g0 - (qV k + cV k) * g1 * g1 ∈ BB k :=
    sub_mem (mul_mem hg0 hg0) (mul_mem (mul_mem (add_mem qV_mem cV_mem) hg1) hg1)
  have hgN : (g : RR k) * gb = g0 * g0 - (qV k + cV k) * g1 * g1 := by
    rw [hg, hgb, ← s_sq]; ring
  have hev : ev0 k (g0 * g0 - (qV k + cV k) * g1 * g1) ≠ 0 := by
    rw [← hgN, map_mul]
    have h1 : ev0 k gb = ev0 k (g : RR k) := by simp [gb, hg, ev0_sV]
    rw [h1]
    exact mul_ne_zero ((mem_P0compl _).1 g.2) ((mem_P0compl _).1 g.2)
  obtain ⟨h0, hh0, h1, hh1, hh⟩ := decomp (f * gb)
  let N : BB k := ⟨_, hN⟩
  have hNB : N ∈ (mB k).primeCompl := (mem_mBcompl N).2 hev
  have hNR : (N : RR k) ∈ (P0 k).primeCompl := (mem_P0compl _).2 hev
  refine ⟨IsLocalization.mk' (AA k) (⟨h0, hh0⟩ : BB k) (⟨N, hNB⟩ : (mB k).primeCompl),
    IsLocalization.mk' (AA k) (⟨h1, hh1⟩ : BB k) (⟨N, hNB⟩ : (mB k).primeCompl), ?_⟩
  rw [jA_mk' _ _ hNR, jA_mk' _ _ hNR]
  have e1 : sA k * IsLocalization.mk' (AP k) h1 (⟨(N : RR k), hNR⟩ : (P0 k).primeCompl) =
      IsLocalization.mk' (AP k) (sV k * h1) (⟨(N : RR k), hNR⟩ : (P0 k).primeCompl) :=
    IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _
  simp only at e1 ⊢
  rw [e1, ← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
  apply congrArg
  show (g0 * g0 - (qV k + cV k) * g1 * g1) * (g0 * g0 - (qV k + cV k) * g1 * g1) * f =
    (g : RR k) * (h0 * (g0 * g0 - (qV k + cV k) * g1 * g1) +
      sV k * h1 * (g0 * g0 - (qV k + cV k) * g1 * g1))
  rw [← hgN]
  linear_combination ((g : RR k) * (g : RR k) * gb) * hh

instance : Module.Finite (AA k) (AP k) := by
  classical
  refine ⟨⟨{1, sA k}, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨α, β, rfl⟩ := decompAP x
  have h1 : algebraMap (AA k) (AP k) α = α • (1 : AP k) := by rw [Algebra.smul_def, mul_one]
  have h2 : sA k * algebraMap (AA k) (AP k) β = β • sA k := by rw [Algebra.smul_def, mul_comm]
  rw [h1, h2]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma RAP_injective : Function.Injective (algebraMap (RR k) (AP k)) :=
  IsLocalization.injective (AP k) (M := (P0 k).primeCompl) (Ideal.primeCompl_le_nonZeroDivisors _)

lemma jA_injective : Function.Injective (algebraMap (AA k) (AP k)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨b, g⟩, rfl⟩ := IsLocalization.mk'_surjective (mB k).primeCompl x
  have hg : ((g : BB k) : RR k) ∈ (P0 k).primeCompl := (mem_P0compl _).2 ((mem_mBcompl _).1 g.2)
  rw [jA_mk' b g hg, IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  have hm0 : (m : RR k) ≠ 0 := by
    intro h0; apply m.2; rw [h0]; exact (P0 k).zero_mem
  have hb : (b : RR k) = 0 := (mul_eq_zero.1 hm).resolve_left hm0
  have hb' : b = 0 := Subtype.ext hb
  simp [hb']

variable (k) in
noncomputable def uA : AA k := algebraMap (BB k) (AA k) ⟨qV k, qV_mem⟩
variable (k) in
noncomputable def vA : AA k := algebraMap (BB k) (AA k) ⟨sV k * qV k, sqV_mem⟩
variable (k) in
noncomputable def tA : AA k := algebraMap (BB k) (AA k) ⟨tV k, tV_mem⟩

lemma jA_uA : algebraMap (AA k) (AP k) (uA k) = algebraMap (RR k) (AP k) (qV k) := jA_alg _
lemma jA_vA : algebraMap (AA k) (AP k) (vA k) = algebraMap (RR k) (AP k) (sV k * qV k) := jA_alg _
lemma jA_tA : algebraMap (AA k) (AP k) (tA k) = algebraMap (RR k) (AP k) (tV k) := jA_alg _

lemma qV_ne_zero : qV k ≠ 0 := by
  have : (qV k) = X ^ 2 - C (X ^ 2 + X ^ 3) := rfl
  rw [this]
  exact (Polynomial.monic_X_pow_sub_C _ two_ne_zero).ne_zero

lemma sA_uA : sA k * algebraMap (AA k) (AP k) (uA k) = algebraMap (AA k) (AP k) (vA k) := by
  rw [jA_uA, jA_vA, sA, map_mul]

lemma conductor (x : AP k) : ∃ y : AA k,
    algebraMap (AA k) (AP k) y = algebraMap (AA k) (AP k) (uA k) * x := by
  obtain ⟨α, β, rfl⟩ := decompAP x
  refine ⟨uA k * α + vA k * β, ?_⟩
  rw [map_add, map_mul, map_mul, ← sA_uA]; ring

variable (k) in
def KK : Type u := FractionRing (AP k)

noncomputable instance : Field (KK k) := inferInstanceAs (Field (FractionRing (AP k)))
noncomputable instance : Algebra (AP k) (KK k) := inferInstanceAs (Algebra (AP k) (FractionRing (AP k)))
instance : IsFractionRing (AP k) (KK k) := inferInstanceAs (IsFractionRing (AP k) (FractionRing (AP k)))

noncomputable instance : Algebra (AA k) (KK k) :=
  ((algebraMap (AP k) (KK k)).comp (algebraMap (AA k) (AP k))).toAlgebra

instance : IsScalarTower (AA k) (AP k) (KK k) :=
  IsScalarTower.of_algebraMap_eq (R := AA k) (S := AP k) (A := KK k) (fun _ => rfl)

lemma AK_injective : Function.Injective (algebraMap (AA k) (KK k)) :=
  (IsFractionRing.injective (AP k) (KK k)).comp jA_injective

instance : IsFractionRing (AA k) (KK k) := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine IsUnit.mk0 _ ?_
    rw [map_ne_zero_iff _ AK_injective]
    exact nonZeroDivisors.coe_ne_zero y
  · intro z
    obtain ⟨⟨a', b'⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (AP k)) z
    obtain ⟨α, β, ha⟩ := decompAP a'
    obtain ⟨γ, δ, hb⟩ := decompAP (b' : AP k)
    have hden : algebraMap (AA k) (AP k) (γ * uA k + δ * vA k) =
        (b' : AP k) * algebraMap (AA k) (AP k) (uA k) := by
      rw [hb, map_add, map_mul, map_mul, ← sA_uA]; ring
    have hnum : algebraMap (AA k) (AP k) (α * uA k + β * vA k) =
        a' * algebraMap (AA k) (AP k) (uA k) := by
      rw [ha, map_add, map_mul, map_mul, ← sA_uA]; ring
    have hu0 : algebraMap (AA k) (AP k) (uA k) ≠ 0 := by
      rw [jA_uA]; exact (map_ne_zero_iff _ RAP_injective).2 qV_ne_zero
    have hne : γ * uA k + δ * vA k ∈ nonZeroDivisors (AA k) := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have := congrArg (algebraMap (AA k) (AP k)) h0
      rw [hden, map_zero] at this
      exact mul_ne_zero (nonZeroDivisors.coe_ne_zero b') hu0 this
    refine ⟨⟨α * uA k + β * vA k, ⟨_, hne⟩⟩, ?_⟩
    simp only
    rw [IsScalarTower.algebraMap_apply (AA k) (AP k) (KK k),
      IsScalarTower.algebraMap_apply (AA k) (AP k) (KK k), hden, hnum, map_mul, map_mul,
      ← mul_assoc, hz]
  · intro x y hxy
    exact ⟨1, by rw [AK_injective hxy]⟩

instance : IsIntegrallyClosed (RR k) := inferInstance

instance : IsIntegrallyClosed (AP k) :=
  isIntegrallyClosed_of_isLocalization (AP k) (P0 k).primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

instance : IsIntegralClosure (AP k) (AA k) (KK k) :=
  IsIntegralClosure.of_isIntegrallyClosed (AP k) (AA k) (KK k)

variable (k) in
noncomputable def eFr : FractionRing (AA k) ≃ₐ[AA k] KK k :=
  IsLocalization.algEquiv (nonZeroDivisors (AA k)) _ _

variable (k) in
noncomputable def eIC : integralClosure (AA k) (FractionRing (AA k)) ≃ₐ[AA k] AP k :=
  (((integralClosure (AA k) (FractionRing (AA k))).equivMapOfInjective
    ((eFr k).toAlgHom) (eFr k).injective).trans
    (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv (eFr k)))).trans
    (IsIntegralClosure.equiv (AA k) (KK k) (AP k) (A := integralClosure (AA k) (KK k)))

variable (k) in
noncomputable def tAP : AP k := algebraMap (RR k) (AP k) (tV k)
variable (k) in
noncomputable def uAP : AP k := algebraMap (RR k) (AP k) (qV k)

lemma P0_decomp (f : RR k) (hf : ev0 k f = 0) : ∃ f1 f2 : RR k, f = sV k * f1 + tV k * f2 := by
  have h1 : X ∣ f - C (f.coeff 0) := by
    rw [Polynomial.X_dvd_iff]; simp
  obtain ⟨f1, hf1⟩ := h1
  have h2 : (X : Polynomial k) ∣ f.coeff 0 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
    simpa [ev0] using hf
  obtain ⟨a, ha⟩ := h2
  refine ⟨f1, C a, ?_⟩
  simp only [sV, tV]
  calc f = (f - C (f.coeff 0)) + C (f.coeff 0) := by ring
    _ = _ := by rw [hf1, ha, C_mul]

lemma sAP_sq : algebraMap (RR k) (AP k) (sV k) ^ 2 = uAP k + (tAP k ^ 2 + tAP k ^ 3) := by
  rw [← map_pow, s_sq, uAP, tAP, map_add]
  congr 1
  simp [cV, tV, C_add, C_pow]

lemma max_le_of (P : Ideal (AP k)) [hP : P.IsPrime] (hu : uAP k ∈ P) (ht : tAP k ∈ P) :
    IsLocalRing.maximalIdeal (AP k) ≤ P := by
  intro x hx
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (P0 k).primeCompl x
  dsimp only at hx ⊢
  have hf : f ∈ P0 k := (IsLocalization.AtPrime.mk'_mem_maximal_iff (AP k) (P0 k) f g).1 hx
  have hf' : ev0 k f = 0 := hf
  obtain ⟨f1, f2, rfl⟩ := P0_decomp f hf'
  have hs : algebraMap (RR k) (AP k) (sV k) ∈ P := by
    apply hP.mem_of_pow_mem 2
    rw [sAP_sq]
    exact add_mem hu (add_mem (Ideal.pow_mem_of_mem _ ht 2 two_pos)
      (Ideal.pow_mem_of_mem _ ht 3 three_pos))
  rw [IsLocalization.mk'_eq_mul_mk'_one, map_add, map_mul, map_mul]
  exact Ideal.mul_mem_right _ _ (add_mem (Ideal.mul_mem_right _ _ hs) (Ideal.mul_mem_right _ _ ht))

lemma natDegree_X2X3 : natDegree (X ^ 2 + X ^ 3 : Polynomial k) = 3 := by
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp

lemma L11 (r0 r1 : Polynomial k) (h : r0 ^ 2 = (X ^ 2 + X ^ 3) * r1 ^ 2) : r1 = 0 := by
  by_contra hr1
  have hX : (X ^ 2 + X ^ 3 : Polynomial k) ≠ 0 := by
    intro h0; have := natDegree_X2X3 (k := k); rw [h0] at this; simp at this
  have hd := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul hX (pow_ne_zero _ hr1), natDegree_pow, natDegree_X2X3] at hd
  omega

lemma eq_span_of (P : Ideal (AP k)) [hP : P.IsPrime] (hu : uAP k ∈ P) (ht : tAP k ∉ P) :
    P = Ideal.span {uAP k} := by
  refine le_antisymm ?_ (Ideal.span_le.2 (by simpa using hu))
  intro x hx
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (P0 k).primeCompl x
  dsimp only at hx ⊢
  have hfP : algebraMap (RR k) (AP k) f ∈ P := by
    have := IsLocalization.mk'_spec (AP k) f g
    rw [← this]; exact Ideal.mul_mem_right _ _ hx
  have hmonic : (qV k).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdiv : f = qV k * (f /ₘ qV k) + f %ₘ qV k := by
    rw [add_comm]; exact (modByMonic_add_div f (qV k)).symm
  have hdeg : (f %ₘ qV k).degree ≤ 1 := by
    have h1 := degree_modByMonic_lt f hmonic
    have h2 : (qV k).degree = 2 := by
      change (X ^ 2 - C (X ^ 2 + X ^ 3) : RR k).degree = 2
      rw [degree_X_pow_sub_C two_pos]; rfl
    rw [h2] at h1
    exact Order.le_of_lt_succ h1
  set r := f %ₘ qV k with hr
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) := eq_X_add_C_of_degree_le_one hdeg
  set r0 := r.coeff 0
  set r1 := r.coeff 1
  have hrP : algebraMap (RR k) (AP k) r ∈ P := by
    have : algebraMap (RR k) (AP k) r =
        algebraMap (RR k) (AP k) f - uAP k * algebraMap (RR k) (AP k) (f /ₘ qV k) := by
      rw [eq_sub_iff_add_eq, uAP, ← map_mul, ← map_add]
      congr 1; rw [add_comm]; exact hdiv.symm
    rw [this]; exact sub_mem hfP (Ideal.mul_mem_right _ _ hu)
  have hprod : C (r0 ^ 2 - (X ^ 2 + X ^ 3) * r1 ^ 2) =
      r * (C r0 - X * C r1) + qV k * C (r1 ^ 2) := by
    rw [hr_eq]; simp only [qV, C_sub, C_mul, C_pow, C_add]; ring
  have hCP : algebraMap (RR k) (AP k) (C (r0 ^ 2 - (X ^ 2 + X ^ 3) * r1 ^ 2)) ∈ P := by
    rw [hprod, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_right _ _ hrP) (Ideal.mul_mem_right _ _ hu)
  have hh0 : r0 ^ 2 - (X ^ 2 + X ^ 3) * r1 ^ 2 = 0 := by
    by_contra hne
    obtain ⟨h1, hh1, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hne 0
    set m := rootMultiplicity 0 (r0 ^ 2 - (X ^ 2 + X ^ 3) * r1 ^ 2)
    rw [C_0, sub_zero] at hh1 hndvd
    have hh10 : h1.eval 0 ≠ 0 := by
      intro h0; apply hndvd
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
    have hC1 : (C h1 : RR k) ∈ (P0 k).primeCompl := by
      rw [mem_P0compl]; simpa [ev0] using hh10
    have hunit : IsUnit (algebraMap (RR k) (AP k) (C h1)) :=
      IsLocalization.map_units (AP k) (⟨C h1, hC1⟩ : (P0 k).primeCompl)
    rw [hh1, C_mul, C_pow, map_mul, map_pow] at hCP
    have htm : tAP k ^ m ∈ P := by
      have := Ideal.mul_mem_right (hunit.unit⁻¹ : (AP k)ˣ).1 P hCP
      rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
    exact ht (hP.mem_of_pow_mem m htm)
  have hr1 : r1 = 0 := L11 r0 r1 (sub_eq_zero.1 hh0)
  have hr0 : r0 = 0 := by
    rw [hr1] at hh0; simpa using hh0
  have hr0' : r = 0 := by rw [hr_eq, hr0, hr1]; simp
  rw [Ideal.mem_span_singleton']
  refine ⟨IsLocalization.mk' (AP k) (f /ₘ qV k) g, ?_⟩
  rw [mul_comm, uAP, IsLocalization.mul_mk'_eq_mk'_of_mul]
  congr 1
  calc qV k * (f /ₘ qV k) = qV k * (f /ₘ qV k) + r := by rw [hr0', add_zero]
    _ = f := hdiv.symm

lemma le_of_comap_eq (P1 P2 : Ideal (AP k)) [P2.IsPrime]
    (hc : P1.comap (algebraMap (AA k) (AP k)) = P2.comap (algebraMap (AA k) (AP k)))
    (hu : algebraMap (AA k) (AP k) (uA k) ∉ P1) : P1 ≤ P2 := by
  intro x hx
  obtain ⟨y, hy⟩ := conductor x
  have h1 : y ∈ P1.comap (algebraMap (AA k) (AP k)) := by
    rw [Ideal.mem_comap, hy]; exact Ideal.mul_mem_left _ _ hx
  rw [hc, Ideal.mem_comap, hy] at h1
  rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h | h
  · exfalso; apply hu
    have : uA k ∈ P2.comap (algebraMap (AA k) (AP k)) := h
    rw [← hc] at this; exact this
  · exact h

lemma spec_bij : Function.Bijective (PrimeSpectrum.comap (algebraMap (AA k) (AP k))) := by
  refine ⟨fun P1 P2 h => ?_, fun p => ?_⟩
  · have hc : P1.asIdeal.comap (algebraMap (AA k) (AP k)) =
        P2.asIdeal.comap (algebraMap (AA k) (AP k)) := congrArg PrimeSpectrum.asIdeal h
    apply PrimeSpectrum.ext
    have hiff : ∀ a : AA k, algebraMap (AA k) (AP k) a ∈ P1.asIdeal ↔
        algebraMap (AA k) (AP k) a ∈ P2.asIdeal := by
      intro a
      change a ∈ P1.asIdeal.comap _ ↔ a ∈ P2.asIdeal.comap _
      rw [hc]
    by_cases hu : algebraMap (AA k) (AP k) (uA k) ∈ P1.asIdeal
    · have hu2 := (hiff _).1 hu
      rw [jA_uA] at hu hu2
      have ht := hiff (tA k)
      rw [jA_tA] at ht
      by_cases ht1 : tAP k ∈ P1.asIdeal
      · have ht2 := ht.1 ht1
        have e1 := le_antisymm (IsLocalRing.le_maximalIdeal P1.2.ne_top) (max_le_of P1.asIdeal hu ht1)
        have e2 := le_antisymm (IsLocalRing.le_maximalIdeal P2.2.ne_top) (max_le_of P2.asIdeal hu2 ht2)
        rw [e1, e2]
      · have ht2 : tAP k ∉ P2.asIdeal := fun h' => ht1 (ht.2 h')
        rw [eq_span_of P1.asIdeal hu ht1, eq_span_of P2.asIdeal hu2 ht2]
    · have hu2 : algebraMap (AA k) (AP k) (uA k) ∉ P2.asIdeal := fun h' => hu ((hiff _).2 h')
      exact le_antisymm (le_of_comap_eq _ _ hc hu) (le_of_comap_eq _ _ hc.symm hu2)
  · obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal
      (⊥ : Ideal (AP k)) (Ideal.comap_bot_le_of_injective _ jA_injective)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQc⟩

theorem AA_unibranch : OMA.S_mo_67707.IsUnibranch (AA k) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact Module.Finite.equiv (eIC k).symm.toLinearEquiv
  · have : algebraMap (AA k) (integralClosure (AA k) (FractionRing (AA k))) =
        ((eIC k).symm : AP k →+* _).comp (algebraMap (AA k) (AP k)) := by
      ext x; simp
    rw [this, PrimeSpectrum.comap_comp]
    refine spec_bij.comp ?_
    exact (PrimeSpectrum.comapEquiv ((eIC k).toRingEquiv)).bijective

section lift

variable {A S : Type*} [CommRing A] [CommRing S] (I : Ideal A)

lemma evalₐ_compat {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective I A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq]
  have h := AdicCompletion.AdicCauchySequence.mk_eq_mk hle f
  rw [Submodule.Quotient.eq] at h
  have h2 : (I ^ m • ⊤ : Submodule A A) = I ^ m := by
    rw [smul_eq_mul, Ideal.mul_top]
  rw [h2] at h
  exact h

variable (J : Ideal S) (φ : A →+* S) (hφ : I ≤ J.comap φ)
include hφ

lemma pow_le_comap' (n : ℕ) : I ^ n ≤ (J ^ n).comap φ :=
  (Ideal.pow_right_mono hφ n).trans (Ideal.le_comap_pow φ n)

noncomputable def fam (n : ℕ) : AdicCompletion I A →+* S ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) φ (pow_le_comap' I J φ hφ n)).comp
    (AdicCompletion.evalₐ I n : AdicCompletion I A →+* A ⧸ I ^ n)

lemma fam_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (fam I J φ hφ n) = fam I J φ hφ m := by
  ext x
  simp only [fam, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [← evalₐ_compat I hle x]
  generalize (AdicCompletion.evalₐ I n x : A ⧸ I ^ n) = y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp [Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

lemma fam_apply (n : ℕ) (x : AdicCompletion I A) :
    fam I J φ hφ n x = Ideal.quotientMap (J ^ n) φ (pow_le_comap' I J φ hφ n)
      (AdicCompletion.evalₐ I n x) := rfl

end lift

variable (k) in
noncomputable def σR : RR k →+* RR k := (Polynomial.aeval (-X : RR k)).toRingHom

lemma σR_C (a : Polynomial k) : σR k (C a) = C a := by
  simp [σR]

lemma σR_X : σR k X = -X := by simp [σR]

lemma σR_invol (f : RR k) : σR k (σR k f) = f := by
  have : (σR k).comp (σR k) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a; simp [σR_C]
    · simp [σR_X]
  exact congrArg (fun F : RR k →+* RR k => F f) this

lemma σR_qV : σR k (qV k) = qV k := by
  simp [qV, σR_X, σR_C, map_sub, map_pow]

lemma σR_tV : σR k (tV k) = tV k := σR_C _

lemma σR_mem (b : RR k) (hb : b ∈ BB k) : σR k b ∈ BB k := by
  refine Algebra.adjoin_induction (p := fun x _ => σR k x ∈ BB k) ?_ ?_ ?_ ?_ hb
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [σR_tV]; exact tV_mem
    · rw [σR_qV]; exact qV_mem
    · rw [map_mul, σR_qV, sV, σR_X, ← sV, neg_mul]; exact neg_mem sqV_mem
  · intro r
    have : algebraMap k (RR k) r = C (C r) := by simp [Polynomial.algebraMap_apply]
    rw [this, σR_C, ← this]; exact (BB k).algebraMap_mem r
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

lemma ev0_σR (f : RR k) : ev0 k (σR k f) = ev0 k f := by
  have : (ev0 k).comp (σR k) = ev0 k := by
    apply Polynomial.ringHom_ext
    · intro a; simp [σR_C]
    · simp [σR_X, ev0]
  exact congrArg (fun F : RR k →+* k => F f) this

variable (k) in
noncomputable def σB : BB k →+* BB k :=
  ((σR k).comp ((BB k).val : BB k →+* RR k)).codRestrict (BB k) (fun x => σR_mem _ x.2)

lemma σB_val (b : BB k) : ((σB k b : BB k) : RR k) = σR k b := rfl

variable (k) in
noncomputable def σA : AA k →+* AA k :=
  IsLocalization.map (AA k) (σB k)
    (show (mB k).primeCompl ≤ (mB k).primeCompl.comap (σB k) from fun x hx => by
      change σB k x ∈ (mB k).primeCompl
      rw [mem_mBcompl, σB_val, ev0_σR]; exact (mem_mBcompl x).1 hx)

lemma σA_alg (b : BB k) : σA k (algebraMap (BB k) (AA k) b) = algebraMap (BB k) (AA k) (σB k b) :=
  IsLocalization.map_eq _ _

lemma σA_invol (x : AA k) : σA k (σA k x) = x := by
  have : (σA k).comp (σA k) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (mB k).primeCompl
    ext b
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, σA_alg]
    congr 1; apply Subtype.ext; simp [σB_val, σR_invol]
  exact congrArg (fun F : AA k →+* AA k => F x) this

variable (k) in
abbrev AH : Type u := AdicCompletion (IsLocalRing.maximalIdeal (AA k)) (AA k)

lemma σA_max : IsLocalRing.maximalIdeal (AA k) ≤
    (IsLocalRing.maximalIdeal (AA k)).comap (σA k) := by
  intro x hx
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply (IsLocalRing.mem_maximalIdeal x).1 hx
  have := hu.map (σA k); rwa [σA_invol] at this

variable (k) in
noncomputable def σH : AH k →+* AH k :=
  AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal (AA k))
    (fam (IsLocalRing.maximalIdeal (AA k)) (IsLocalRing.maximalIdeal (AA k)) (σA k) σA_max)
    (fun hle => fam_compat _ _ _ σA_max hle)

lemma evalₐ_σH (n : ℕ) (x : AH k) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (AA k)) n (σH k x) =
      fam (IsLocalRing.maximalIdeal (AA k)) (IsLocalRing.maximalIdeal (AA k)) (σA k) σA_max n x := by
  simp only [σH]
  exact AdicCompletion.evalₐ_liftRingHom _ _ (fun hle => fam_compat _ _ _ σA_max hle) _ _

lemma σH_of (a : AA k) : σH k (algebraMap (AA k) (AH k) a) = algebraMap (AA k) (AH k) (σA k a) := by
  apply AdicCompletion.ext_evalₐ; intro n
  rw [evalₐ_σH, fam_apply, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
  simp

lemma σH_invol (x : AH k) : σH k (σH k x) = x := by
  apply AdicCompletion.ext_evalₐ; intro n
  rw [evalₐ_σH, fam_apply, evalₐ_σH, fam_apply]
  generalize AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (AA k)) n x = y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, σA_invol]

variable (k) in
noncomputable def tH : AH k := algebraMap (AA k) (AH k) (tA k)
variable (k) in
noncomputable def uH : AH k := algebraMap (AA k) (AH k) (uA k)
variable (k) in
noncomputable def vH : AH k := algebraMap (AA k) (AH k) (vA k)

lemma vA_sq : vA k ^ 2 = uA k ^ 2 * (uA k + tA k ^ 2 + tA k ^ 3) := by
  have h1 : cV k = tV k ^ 2 + tV k ^ 3 := by simp [cV, tV, C_add, C_pow]
  have hB : (⟨sV k * qV k, sqV_mem⟩ : BB k) ^ 2 = (⟨qV k, qV_mem⟩ : BB k) ^ 2 *
      ((⟨qV k, qV_mem⟩ : BB k) + (⟨tV k, tV_mem⟩ : BB k) ^ 2 + (⟨tV k, tV_mem⟩ : BB k) ^ 3) := by
    apply Subtype.ext
    change (sV k * qV k) ^ 2 = (qV k) ^ 2 * (qV k + tV k ^ 2 + tV k ^ 3)
    linear_combination (qV k) ^ 2 * s_sq (k := k) + (qV k) ^ 2 * h1
  have := congrArg (algebraMap (BB k) (AA k)) hB
  rw [map_pow, map_mul, map_pow, map_add, map_add, map_pow, map_pow] at this
  exact this

lemma vH_sq : vH k ^ 2 = uH k ^ 2 * (uH k + tH k ^ 2 + tH k ^ 3) := by
  simp only [vH, uH, tH, ← map_pow, ← map_mul, ← map_add, vA_sq]

lemma σH_tH : σH k (tH k) = tH k := by
  rw [tH, σH_of, tA, σA_alg]; congr 2; apply Subtype.ext; rw [σB_val]; exact σR_tV
lemma σH_uH : σH k (uH k) = uH k := by
  rw [uH, σH_of, uA, σA_alg]; congr 2; apply Subtype.ext; rw [σB_val]; exact σR_qV
lemma σH_vH : σH k (vH k) = - vH k := by
  rw [vH, σH_of, vA, σA_alg, ← map_neg, ← map_neg]; congr 2; apply Subtype.ext
  rw [σB_val]
  change σR k (sV k * qV k) = -(sV k * qV k)
  rw [map_mul, σR_qV, sV, σR_X, neg_mul]

lemma uA_ne_zero : uA k ≠ 0 := by
  intro h
  have := congrArg (algebraMap (AA k) (AP k)) h
  rw [jA_uA, map_zero] at this
  exact qV_ne_zero ((map_eq_zero_iff _ RAP_injective).1 this)

lemma alg_AH_injective : Function.Injective (algebraMap (AA k) (AH k)) := by
  intro x y hxy
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at hxy
  simpa using AdicCompletion.of_injective _ _ hxy

lemma uH_ne_zero : uH k ≠ 0 := by
  rw [uH]; exact (map_ne_zero_iff _ alg_AH_injective).2 uA_ne_zero

lemma tA_mem : tA k ∈ IsLocalRing.maximalIdeal (AA k) := by
  rw [tA, IsLocalization.AtPrime.to_map_mem_maximal_iff (AA k) (mB k)]
  change ev0 k (tV k) = 0
  exact ev0_tV

lemma σH_nonunit (y : AH k) (hy : y ∈ IsLocalRing.maximalIdeal (AH k)) :
    σH k y ∈ IsLocalRing.maximalIdeal (AH k) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
  intro hu; apply hy
  have := hu.map (σH k); rwa [σH_invol] at this

variable (k) in
noncomputable def iK : AH k →+* FractionRing (AH k) := algebraMap (AH k) (FractionRing (AH k))

lemma iK_inj : Function.Injective (iK k) := IsFractionRing.injective _ _

variable (k) in
noncomputable def σe : AH k ≃+* AH k :=
  { toFun := σH k, invFun := σH k, left_inv := σH_invol, right_inv := σH_invol,
    map_mul' := map_mul _, map_add' := map_add _ }

variable (k) in
noncomputable def σK : FractionRing (AH k) ≃+* FractionRing (AH k) :=
  IsFractionRing.ringEquivOfRingEquiv (σe k)

lemma σK_alg (x : AH k) : σK k (iK k x) = iK k (σH k x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing (AH k))
      (L := FractionRing (AH k)) (σe k) x

lemma IC_alg_val (y : AH k) :
    ((algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k))) y :
      integralClosure (AH k) (FractionRing (AH k))) : FractionRing (AH k)) = iK k y := rfl

variable [CharZero k]

lemma exists_sqrt_PS : ∃ w : PowerSeries k, w ^ 2 = 1 + PowerSeries.X := by
  set fP : Polynomial (PowerSeries k) := Polynomial.X ^ 2 - Polynomial.C (1 + PowerSeries.X)
    with hfP
  have h1 : fP.eval (1 : PowerSeries k) ∈ Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    simp only [hfP, eval_sub, eval_pow, eval_X, eval_C, one_pow]
    have : (1 : PowerSeries k) - (1 + PowerSeries.X) = -PowerSeries.X := by ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton_self _)
  have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)})
      ((derivative fP).eval (1 : PowerSeries k))) := by
    have h2 : IsUnit (2 : PowerSeries k) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
      exact isUnit_iff_ne_zero.2 two_ne_zero
    have : (derivative fP).eval (1 : PowerSeries k) = 2 := by
      simp [hfP, derivative_sub]; exact one_add_one_eq_two
    rw [this]
    exact h2.map _
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (R := PowerSeries k)
    (I := Ideal.span {PowerSeries.X}) fP (monic_X_pow_sub_C _ two_ne_zero) 1 h1 h2
  refine ⟨a, ?_⟩
  have h := ha.eq_zero
  simp only [hfP, eval_sub, eval_pow, eval_X, eval_C] at h
  linear_combination h

variable (k) in
noncomputable def w0 : PowerSeries k := Classical.choose (exists_sqrt_PS (k := k))

lemma w0_sq : w0 k ^ 2 = 1 + PowerSeries.X := Classical.choose_spec (exists_sqrt_PS (k := k))

variable (k) in
noncomputable def ψR : RR k →+* PowerSeries k :=
  Polynomial.eval₂RingHom (Polynomial.coeToPowerSeries.ringHom) (PowerSeries.X * w0 k)

lemma ψR_C (a : Polynomial k) : ψR k (C a) = (a : PowerSeries k) := by
  simp [ψR, Polynomial.coeToPowerSeries.ringHom_apply]

lemma ψR_X : ψR k X = PowerSeries.X * w0 k := by simp [ψR]

lemma ψR_qV : ψR k (qV k) = 0 := by
  simp only [qV, map_sub, map_pow, ψR_X, ψR_C]
  simp only [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]
  linear_combination (PowerSeries.X ^ 2 : PowerSeries k) * w0_sq (k := k)

lemma ψR_tV : ψR k (tV k) = PowerSeries.X := by
  rw [tV, ψR_C, Polynomial.coe_X]

lemma const_ψR (f : RR k) : PowerSeries.constantCoeff (ψR k f) = ev0 k f := by
  have : (PowerSeries.constantCoeff).comp (ψR k) = ev0 k := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψR_C, ev0, Polynomial.coeff_zero_eq_eval_zero]
    · simp [ψR_X, ev0]
  exact congrArg (fun F : RR k →+* k => F f) this

lemma ψR_σR (b : RR k) (hb : b ∈ BB k) : ψR k (σR k b) = ψR k b := by
  refine Algebra.adjoin_induction (p := fun x _ => ψR k (σR k x) = ψR k x) ?_ ?_ ?_ ?_ hb
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [σR_tV]
    · rw [σR_qV]
    · rw [map_mul, σR_qV, map_mul, map_mul, ψR_qV, mul_zero, mul_zero]
  · intro r
    have : algebraMap k (RR k) r = C (C r) := by simp [Polynomial.algebraMap_apply]
    rw [this, σR_C]
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, map_add]
  · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy, map_mul]

lemma ψB_unit (y : (mB k).primeCompl) :
    IsUnit (((ψR k).comp ((BB k).val : BB k →+* RR k)) (y : BB k)) := by
  rw [RingHom.comp_apply, PowerSeries.isUnit_iff_constantCoeff, const_ψR]
  exact isUnit_iff_ne_zero.2 ((mem_mBcompl _).1 y.2)

variable (k) in
noncomputable def ψA : AA k →+* PowerSeries k :=
  IsLocalization.lift (M := (mB k).primeCompl) (S := AA k) ψB_unit

lemma ψA_alg (b : BB k) : ψA k (algebraMap (BB k) (AA k) b) = ψR k b :=
  IsLocalization.lift_eq _ _

lemma ψA_σA (x : AA k) : ψA k (σA k x) = ψA k x := by
  have : (ψA k).comp (σA k) = ψA k := by
    apply IsLocalization.ringHom_ext (mB k).primeCompl
    apply RingHom.ext; intro b
    simp only [RingHom.coe_comp, Function.comp_apply, σA_alg, ψA_alg, σB_val]
    exact ψR_σR _ b.2
  exact congrArg (fun F : AA k →+* PowerSeries k => F x) this

lemma ψA_max : IsLocalRing.maximalIdeal (AA k) ≤
    (Ideal.span {(PowerSeries.X : PowerSeries k)}).comap (ψA k) := by
  intro x hx
  obtain ⟨⟨b, g⟩, rfl⟩ := IsLocalization.mk'_surjective (mB k).primeCompl x
  dsimp only at hx ⊢
  have hb : b ∈ mB k := (IsLocalization.AtPrime.mk'_mem_maximal_iff (AA k) (mB k) b g).1 hx
  have hb' : ev0 k (b : RR k) = 0 := hb
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have h := congrArg (fun z => PowerSeries.constantCoeff (ψA k z))
    (IsLocalization.mk'_spec (AA k) b g)
  simp only [map_mul, ψA_alg, const_ψR, hb'] at h
  exact (mul_eq_zero.1 h).resolve_right ((mem_mBcompl _).1 g.2)

instance instPSadic : IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k) :=
  inferInstance

variable (k) in
noncomputable def famψ (n : ℕ) : AH k →+* PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n :=
  fam (IsLocalRing.maximalIdeal (AA k)) (Ideal.span {(PowerSeries.X : PowerSeries k)}) (ψA k) ψA_max n

lemma famψ_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(PowerSeries.X : PowerSeries k)}) hle).comp (famψ k n) =
      famψ k m := by
  unfold famψ
  exact fam_compat (IsLocalRing.maximalIdeal (AA k)) (Ideal.span {(PowerSeries.X : PowerSeries k)})
    (ψA k) ψA_max hle

variable (k) in
noncomputable def ψH : AH k →+* PowerSeries k :=
  IsAdicComplete.liftRingHom (Ideal.span {(PowerSeries.X : PowerSeries k)}) (famψ k) famψ_compat

lemma famψ_apply (n : ℕ) (x : AH k) :
    famψ k n x = Ideal.quotientMap _ (ψA k)
      (pow_le_comap' (IsLocalRing.maximalIdeal (AA k)) _ (ψA k) ψA_max n)
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (AA k)) n x) := rfl

lemma mk_ψH (n : ℕ) (x : AH k) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n) (ψH k x) =
      famψ k n x := by
  exact IsAdicComplete.mk_liftRingHom (Ideal.span {(PowerSeries.X : PowerSeries k)}) (famψ k)
    famψ_compat n x

lemma ψH_of (a : AA k) : ψH k (algebraMap (AA k) (AH k) a) = ψA k a := by
  let g : (n : ℕ) → AA k →+* PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n :=
    fun n => (famψ k n).comp (algebraMap (AA k) (AH k))
  have hg : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (Ideal.span {(PowerSeries.X : PowerSeries k)}) hle).comp (g n) =
        g m := by
    intro m n hle
    simp only [g, ← RingHom.comp_assoc, famψ_compat]
  have e1 := IsAdicComplete.eq_liftRingHom (Ideal.span {(PowerSeries.X : PowerSeries k)}) g hg
    ((ψH k).comp (algebraMap (AA k) (AH k)))
    (fun n => by apply RingHom.ext; intro y; simp only [RingHom.comp_apply, g, mk_ψH])
  have e2 := IsAdicComplete.eq_liftRingHom (Ideal.span {(PowerSeries.X : PowerSeries k)}) g hg
    (ψA k)
    (fun n => by
      apply RingHom.ext; intro y
      simp only [RingHom.comp_apply, g, famψ_apply, AdicCompletion.algebraMap_apply,
        AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
      simp)
  have := e1.trans e2.symm
  exact congrArg (fun F : AA k →+* PowerSeries k => F a) this

lemma ψH_σH (x : AH k) : ψH k (σH k x) = ψH k x := by
  have e1 := IsAdicComplete.eq_liftRingHom (Ideal.span {(PowerSeries.X : PowerSeries k)})
    (famψ k) famψ_compat ((ψH k).comp (σH k))
    (fun n => by
      apply RingHom.ext; intro y
      simp only [RingHom.comp_apply, mk_ψH, famψ_apply, evalₐ_σH, fam_apply]
      generalize AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (AA k)) n y = z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, ψA_σA])
  exact congrArg (fun F : AH k →+* PowerSeries k => F x) e1

lemma ψH_tH : ψH k (tH k) = PowerSeries.X := by rw [tH, ψH_of, tA, ψA_alg]; exact ψR_tV
lemma ψH_uH : ψH k (uH k) = 0 := by rw [uH, ψH_of, uA, ψA_alg]; exact ψR_qV

lemma two_unit_AA : IsUnit (2 : AA k) := by
  have h : (2 : AA k) = algebraMap (BB k) (AA k) 2 := (map_ofNat _ 2).symm
  rw [h, IsLocalization.AtPrime.isUnit_to_map_iff (AA k) (mB k), mem_mBcompl]
  have h2 : ((2 : BB k) : RR k) = 2 := rfl
  rw [h2, map_ofNat]
  exact two_ne_zero

lemma two_unit_AH : IsUnit (2 : AH k) := by
  have h : (2 : AH k) = algebraMap (AA k) (AH k) 2 := (map_ofNat _ 2).symm
  rw [h]; exact two_unit_AA.map _

lemma exists_wH : ∃ w : AH k, w ^ 2 = 1 + tH k ∧ w - 1 ∈ IsLocalRing.maximalIdeal (AH k) := by
  set fP : Polynomial (AH k) := Polynomial.X ^ 2 - Polynomial.C (1 + tH k) with hfP
  have htH : tH k ∈ IsLocalRing.maximalIdeal (AH k) := by
    rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ tA_mem
  have h1 : fP.eval 1 ∈ IsLocalRing.maximalIdeal (AH k) := by
    simp only [hfP, eval_sub, eval_pow, eval_X, eval_C, one_pow]
    have : (1 : AH k) - (1 + tH k) = - tH k := by ring
    rw [this]; exact (Ideal.neg_mem_iff _).2 htH
  have h2 : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (AH k)) ((derivative fP).eval 1)) := by
    have : (derivative fP).eval (1 : AH k) = 2 := by
      simp [hfP, derivative_sub]; exact one_add_one_eq_two
    rw [this]; exact two_unit_AH.map _
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (R := AH k)
    (I := IsLocalRing.maximalIdeal (AH k)) fP (monic_X_pow_sub_C _ two_ne_zero) 1 h1 h2
  refine ⟨a, ?_, ha1⟩
  have h := ha.eq_zero
  simp only [hfP, eval_sub, eval_pow, eval_X, eval_C] at h
  linear_combination h


lemma F_ψw (w : AH k) (hw2 : w ^ 2 = 1 + tH k) : ψH k w ≠ 0 := by
  intro h0
  have := congrArg (ψH k) hw2
  rw [map_pow, h0, map_add, map_one, ψH_tH] at this
  have h6 := congrArg PowerSeries.constantCoeff this
  simp at h6

section final

variable [hdom : IsDomain (AH k)]

lemma F_σw (w : AH k) (hw2 : w ^ 2 = 1 + tH k) (hw1 : w - 1 ∈ IsLocalRing.maximalIdeal (AH k)) :
    σH k w = w := by
  have h1 : (σH k w) ^ 2 = w ^ 2 := by
    rw [← map_pow, hw2, map_add, map_one, σH_tH]
  have h2 : (σH k w - w) * (σH k w + w) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h3 : σH k (w - 1) ∈ IsLocalRing.maximalIdeal (AH k) := σH_nonunit _ hw1
    rw [map_sub, map_one] at h3
    have h4 : (σH k w - 1) + (w - 1) - (σH k w + w) = -2 := by ring
    have h5 : (-2 : AH k) ∈ IsLocalRing.maximalIdeal (AH k) := by
      rw [← h4, h]; exact sub_mem (add_mem h3 hw1) (zero_mem _)
    rw [Ideal.neg_mem_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h5
    exact h5 two_unit_AH

variable (k) in
noncomputable def sK : FractionRing (AH k) := iK k (vH k) / iK k (uH k)

omit [CharZero k] in
lemma sK_sq : sK k ^ 2 = iK k (uH k + tH k ^ 2 + tH k ^ 3) := by
  have hiu : iK k (uH k) ≠ 0 := (map_ne_zero_iff _ iK_inj).2 uH_ne_zero
  rw [sK, div_pow, div_eq_iff (pow_ne_zero 2 hiu), ← map_pow, ← map_pow, ← map_mul, vH_sq,
    mul_comm]

omit [CharZero k] in
lemma sK_int : sK k ∈ integralClosure (AH k) (FractionRing (AH k)) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (uH k + tH k ^ 2 + tH k ^ 3),
    monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]
  change sK k ^ 2 - iK k _ = 0
  rw [sK_sq, sub_self]

omit [CharZero k] in
lemma σK_s : σK k (sK k) = - sK k := by
  rw [sK, map_div₀, σK_alg, σK_alg, σH_vH, σH_uH, map_neg, neg_div]

omit [CharZero k] hdom in
lemma σK_comp : (algebraMap (AH k) (FractionRing (AH k))).comp (σH k) =
    ((σK k : FractionRing (AH k) ≃+* FractionRing (AH k)) : FractionRing (AH k) →+* FractionRing (AH k)).comp
      (algebraMap (AH k) (FractionRing (AH k))) := by
  apply RingHom.ext; intro x; exact (σK_alg x).symm

variable (k) in
noncomputable def σI : integralClosure (AH k) (FractionRing (AH k)) →+*
    integralClosure (AH k) (FractionRing (AH k)) :=
  RingHom.codRestrict
    (((σK k : FractionRing (AH k) ≃+* FractionRing (AH k)) : FractionRing (AH k) →+* FractionRing (AH k)).comp
      (integralClosure (AH k) (FractionRing (AH k))).val.toRingHom)
    (integralClosure (AH k) (FractionRing (AH k)))
    (fun x => IsIntegral.map_of_comp_eq (σH k) _ σK_comp x.2)

omit [CharZero k] hdom in
lemma σI_val (x : integralClosure (AH k) (FractionRing (AH k))) :
    ((σI k x : integralClosure (AH k) (FractionRing (AH k))) : FractionRing (AH k)) =
      σK k (x : FractionRing (AH k)) := rfl

omit [CharZero k] hdom in
lemma σI_alg (y : AH k) :
    σI k (algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k))) y) =
      algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k))) (σH k y) := by
  apply Subtype.ext
  rw [σI_val, IC_alg_val, IC_alg_val, σK_alg]

variable (k) in
noncomputable def aI (w : AH k) : integralClosure (AH k) (FractionRing (AH k)) :=
  ⟨sK k - iK k (tH k * w), Subalgebra.sub_mem _ sK_int (Subalgebra.algebraMap_mem _ _)⟩

variable (k) in
noncomputable def bI (w : AH k) : integralClosure (AH k) (FractionRing (AH k)) :=
  ⟨sK k + iK k (tH k * w), Subalgebra.add_mem _ sK_int (Subalgebra.algebraMap_mem _ _)⟩

omit [CharZero k] in
lemma ab_eq (w : AH k) (hw2 : w ^ 2 = 1 + tH k) :
    aI k w * bI k w = algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k))) (uH k) := by
  apply Subtype.ext
  rw [IC_alg_val, Subalgebra.coe_mul]
  change (sK k - iK k (tH k * w)) * (sK k + iK k (tH k * w)) = iK k (uH k)
  have e : (sK k - iK k (tH k * w)) * (sK k + iK k (tH k * w)) =
      sK k ^ 2 - iK k ((tH k * w) ^ 2) := by
    rw [map_pow]; ring
  rw [e, sK_sq, ← map_sub]
  congr 1
  linear_combination (-(tH k) ^ 2) * hw2

omit [CharZero k] in
lemma ba_eq (w : AH k) :
    bI k w - aI k w = algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k)))
      (2 * tH k * w) := by
  apply Subtype.ext
  rw [IC_alg_val, Subalgebra.coe_sub]
  change (sK k + iK k (tH k * w)) - (sK k - iK k (tH k * w)) = iK k (2 * tH k * w)
  rw [mul_assoc, map_mul (iK k) 2, map_ofNat]
  ring

omit [CharZero k] in
lemma σa_eq (w : AH k) (hσw : σH k w = w) : σI k (aI k w) = - bI k w := by
  apply Subtype.ext
  rw [σI_val, NegMemClass.coe_neg]
  change σK k (sK k - iK k (tH k * w)) = -(sK k + iK k (tH k * w))
  rw [map_sub, σK_s, σK_alg, map_mul, σH_tH, hσw]; ring

omit [CharZero k] in
lemma σb_eq (w : AH k) (hσw : σH k w = w) : σI k (bI k w) = - aI k w := by
  apply Subtype.ext
  rw [σI_val, NegMemClass.coe_neg]
  change σK k (sK k + iK k (tH k * w)) = -(sK k - iK k (tH k * w))
  rw [map_add, σK_s, σK_alg, map_mul, σH_tH, hσw]; ring

omit [CharZero k] hdom in
lemma IC_inj : Function.Injective (algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k)))) := by
  intro x y hxy
  apply iK_inj (k := k)
  rw [← IC_alg_val, ← IC_alg_val, hxy]

end final

theorem not_unibranch_AH : ¬ OMA.S_mo_67707.IsUnibranch (AH k) := by
  rintro ⟨hdom, -, hbij⟩
  obtain ⟨w, hw2, hw1⟩ := exists_wH (k := k)
  have hσw : σH k w = w := F_σw w hw2 hw1
  have hψw : ψH k w ≠ 0 := F_ψw w hw2
  let p : Ideal (AH k) := RingHom.ker (ψH k)
  have hpP : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p
    (⊥ : Ideal (integralClosure (AH k) (FractionRing (AH k))))
    (Ideal.comap_bot_le_of_injective _ IC_inj)
  let Q' := Q.comap (σI k)
  have hQ' : Q'.IsPrime := Ideal.comap_isPrime (σI k) Q
  have hQ'c : Q'.comap (algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k)))) = p := by
    ext y
    rw [Ideal.mem_comap, Ideal.mem_comap, σI_alg, ← Ideal.mem_comap, hQc]
    change ψH k (σH k y) = 0 ↔ ψH k y = 0
    rw [ψH_σH]
  have hQQ' : Q = Q' := by
    have := hbij.1 (a₁ := ⟨Q, hQ⟩) (a₂ := ⟨Q', hQ'⟩)
      (PrimeSpectrum.ext (by rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, hQc, hQ'c]))
    exact congrArg PrimeSpectrum.asIdeal this
  have huQ : algebraMap (AH k) (integralClosure (AH k) (FractionRing (AH k))) (uH k) ∈ Q := by
    rw [← Ideal.mem_comap, hQc]
    change ψH k (uH k) = 0
    exact ψH_uH
  have hboth : aI k w ∈ Q ∧ bI k w ∈ Q := by
    rw [← ab_eq w hw2] at huQ
    rcases hQ.mem_or_mem huQ with ha | hb
    · refine ⟨ha, ?_⟩
      rw [hQQ', Ideal.mem_comap, σb_eq w hσw]
      exact (Ideal.neg_mem_iff _).2 ha
    · refine ⟨?_, hb⟩
      rw [hQQ', Ideal.mem_comap, σa_eq w hσw]
      exact (Ideal.neg_mem_iff _).2 hb
  have h2tw : 2 * tH k * w ∈ p := by
    rw [← hQc, Ideal.mem_comap, ← ba_eq]
    exact sub_mem hboth.2 hboth.1
  change ψH k (2 * tH k * w) = 0 at h2tw
  rw [map_mul, map_mul, map_ofNat, ψH_tH] at h2tw
  have h2 : (2 : PowerSeries k) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  exact mul_ne_zero (mul_ne_zero h2 PowerSeries.X_ne_zero) hψw h2tw

end OMA.W3028

open OMA.W3028 in
theorem OMA.W3028.aux.{v} : ¬ (∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    OMA.S_mo_67707.IsUnibranch A →
      OMA.S_mo_67707.IsUnibranch (AdicCompletion (IsLocalRing.maximalIdeal A) A)) := by
  intro h
  have : CharZero (ULift.{v} ℚ) := by
    refine charZero_of_inj_zero ?_
    intro n hn
    have := congrArg ULift.down hn
    simpa using this
  exact not_unibranch_AH (k := ULift.{v} ℚ) (h (AA (ULift.{v} ℚ)) AA_unibranch)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67707.main) := OMA.W3028.aux
