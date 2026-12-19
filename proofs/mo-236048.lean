import OMAStatements.S_mo_236048

open scoped TensorProduct nonZeroDivisors
open Algebra IsLocalRing OMA.S_mo_236048

namespace MO236048

/-- The diagonal element of a finite free unramified algebra represents every functional by trace. -/
private theorem trace_rep_free {A B : Type*} [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B]
    [Module.Free A B] [Module.Finite A B] [Algebra.FormallyUnramified A B]
    (f : B →ₗ[A] A) : ∃ z : B, ∀ x : B, Algebra.trace A B (z * x) = f x := by
  classical
  let b := Module.finBasis A B
  let e := Algebra.FormallyUnramified.elem A B
  obtain ⟨n, a, c, hac⟩ := TensorProduct.exists_sum_tmul_eq e
  refine ⟨∑ i, f (c i) • a i, ?_⟩
  intro x
  have h (j : Fin (Module.finrank A B)) :
      ∑ i, b.coord j (x * b j * a i) * f (c i) =
        ∑ i, b.coord j (a i) * f (x * b j * c i) := by
    let L : B ⊗[A] B →ₗ[A] A :=
      TensorProduct.lift ((LinearMap.mul A A).compl₁₂ (b.coord j) f)
    have he := congrArg L (Algebra.FormallyUnramified.one_tmul_mul_elem (R := A) (x * b j)).symm
    change L (((x * b j) ⊗ₜ[A] (1 : B)) * e) = L ((1 ⊗ₜ (x * b j)) * e) at he
    rw [hac] at he
    simpa [L, Finset.mul_sum, TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul] using he
  have hb (i : Fin n) : (∑ j, b.coord j (a i) • b j) = a i := by
    simpa only [Module.Basis.coord_apply] using b.sum_repr (a i)
  have h1 : (∑ i, a i * c i) = 1 := by
    have he := Algebra.FormallyUnramified.lmul_elem (R := A) (S := B)
    change Algebra.TensorProduct.lmul' A e = 1 at he
    rw [hac] at he
    simpa only [map_sum, Algebra.TensorProduct.lmul'_apply_tmul] using he
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', ← Module.Basis.coord_apply]
  calc
    _ = ∑ j, ∑ i, b.coord j (x * b j * a i) * f (c i) := by
      simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [show a i * x * b j = x * b j * a i by ac_rfl, mul_comm]
    _ = ∑ j, ∑ i, b.coord j (a i) * f (x * b j * c i) :=
      Finset.sum_congr rfl fun j _ => h j
    _ = f (∑ i, x * a i * c i) := by
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← hb i]
      simp only [Finset.mul_sum, Finset.sum_mul, map_sum, smul_mul_assoc, mul_smul_comm,
        map_smul, smul_eq_mul]
    _ = f x := by simp_rw [mul_assoc, ← Finset.mul_sum, h1, mul_one]


/-- A principal maximal ideal upstairs would force the extension to be free over the base. -/
private theorem maximal_not_principal {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsIntegrallyClosed A] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B]
    (hnf : ¬ Module.Flat A B) : ¬ (maximalIdeal B).IsPrincipal := by
  intro hp
  have : IsDedekindDomain B :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out
      4 2).mp hp
  have : Ring.DimensionLEOne A := ⟨by
    intro p hp0 hp
    have := hp
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := B) p (by simp [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)])
    have hq0 : q ≠ ⊥ := by
      intro he
      apply hp0
      rw [← hqp, he, ← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)
    rw [← hqp]
    have : q.IsMaximal := hq.isMaximal hq0
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q⟩
  have : IsDedekindDomain A := {}
  have : IsPrincipalIdealRing A :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out
      2 0).mp (inferInstance : IsDedekindDomain A)
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  exact hnf (inferInstance : Module.Flat A B)

/-- Extend a fraction regular off the closed point of a normal local domain. -/
private theorem mem_of_punctured {B F : Type*} [CommRing B] [Field F] [IsDomain B]
    [IsNoetherianRing B] [IsLocalRing B] [IsIntegrallyClosed B] [Algebra B F]
    [IsFractionRing B F] (hprincipal : ¬ (maximalIdeal B).IsPrincipal) (z : F)
    (hreg : ∀ (q : Ideal B), q.IsPrime → q ≠ maximalIdeal B →
      ∃ t : B, t ∉ q ∧ z * algebraMap B F t ∈ (algebraMap B F).range) :
    z ∈ (algebraMap B F).range := by
  classical
  let m := maximalIdeal B
  let D : Ideal B :=
    { carrier := {t | z * algebraMap B F t ∈ (algebraMap B F).range}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change z * algebraMap B F (x + y) ∈ (algebraMap B F).range
        rw [map_add, mul_add]
        exact (algebraMap B F).range.add_mem hx hy
      smul_mem' := by
        intro a x hx
        change z * algebraMap B F (a * x) ∈ (algebraMap B F).range
        rw [map_mul, mul_left_comm]
        exact (algebraMap B F).range.mul_mem ⟨a, rfl⟩ hx }
  have hd : m ≤ D.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq, hq'⟩
    by_cases he : q = m
    · exact he.ge
    · obtain ⟨t, ht, ht'⟩ := hreg q hq' he
      exact (ht (hq ht')).elim
  have H : ∃ k : ℕ, m ^ k ≤ D := Ideal.exists_pow_le_of_le_radical_of_fg hd m.fg_of_isNoetherianRing
  by_contra hz
  have hpos : 0 < Nat.find H := by
    by_contra! hp
    have he := Nat.eq_zero_of_le_zero hp
    have h := Nat.find_spec H
    rw [he, pow_zero, Ideal.one_eq_top] at h
    have h1 : (1 : B) ∈ D := h (Submodule.mem_top : (1 : B) ∈ (⊤ : Ideal B))
    exact hz (by simpa [D] using h1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hsmall : ¬ m ^ k ≤ D := Nat.find_min H (by omega)
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.mp hsmall
  let y := z * algebraMap B F a
  have hy : y ∉ (algebraMap B F).range := ha'
  have hs (b : B) (hb : b ∈ m) : y * algebraMap B F b ∈ (algebraMap B F).range := by
    have hh := Nat.find_spec H
    rw [hk, pow_succ] at hh
    have hab : a * b ∈ D := hh (Ideal.mul_mem_mul ha hb)
    change z * algebraMap B F (a * b) ∈ (algebraMap B F).range at hab
    simpa only [map_mul, mul_assoc, y] using hab
  have hstab (b : B) (hb : b ∈ m) :
      ∃ w ∈ m, algebraMap B F w = y * algebraMap B F b := by
    obtain ⟨w, hw⟩ := hs b hb
    refine ⟨w, ?_, hw⟩
    by_contra hw'
    have hu : IsUnit w := (IsLocalRing.notMem_maximalIdeal).mp hw'
    obtain ⟨u, rfl⟩ := hu
    apply hprincipal
    refine ⟨b, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hb)⟩
    intro t ht
    obtain ⟨v, hv⟩ := hs t ht
    rw [Ideal.mem_span_singleton]
    refine ⟨(↑u⁻¹ : B) * v, ?_⟩
    apply IsFractionRing.injective B F
    simp only [map_mul, hv]
    calc
      algebraMap B F t = algebraMap B F (↑u⁻¹ : B) *
          (algebraMap B F (u : B) * algebraMap B F t) := by
        rw [← mul_assoc, ← map_mul]
        simp
      _ = _ := by rw [hw]; ring
  let N : Submodule B F := Submodule.map (Algebra.linearMap B F) m
  have hN : N ≠ ⊥ := by
    have hm : m ≠ ⊥ := fun e => hprincipal (show m.IsPrincipal by rw [e]; infer_instance)
    intro e
    apply hm
    apply le_antisymm ?_ bot_le
    intro b hb
    have h : algebraMap B F b ∈ N := ⟨b, hb, rfl⟩
    rw [e, Submodule.mem_bot] at h
    simpa using (map_eq_zero_iff _ (IsFractionRing.injective B F)).mp h
  have hi : IsIntegral B y := isIntegral_of_smul_mem_submodule N hN
    (Submodule.FG.map _ m.fg_of_isNoetherianRing) y (by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨w, hw, hw'⟩ := hstab b hb
      exact ⟨w, hw, hw'⟩)
  exact hy ((IsIntegrallyClosed.isIntegral_iff (R := B) (K := F)).mp hi)

/-- Étaleness at the generic point gives separability of the extension of fraction fields. -/
private theorem generic_separable {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsLocalRing A] [Algebra A B]
    [Algebra (FractionRing A) (FractionRing B)]
    [IsScalarTower A (FractionRing A) (FractionRing B)]
    [IsLocalization (algebraMapSubmonoid B A⁰) (FractionRing B)]
    [FiniteDimensional (FractionRing A) (FractionRing B)]
    (het : PuncturedEtale A B) (h0 : (⊥ : Ideal A) ≠ maximalIdeal A) :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let K := FractionRing A
  let L := FractionRing B
  let T := Localization (algebraMapSubmonoid B A⁰)
  have hE := het ⟨⊥, Ideal.isPrime_bot⟩ h0
  change Algebra.Etale (Localization ((⊥ : Ideal A).primeCompl))
    (Localization (algebraMapSubmonoid B ((⊥ : Ideal A).primeCompl))) at hE
  rw [Ideal.primeCompl_bot] at hE
  have : Algebra.Etale K T := hE
  have : Algebra.FormallyUnramified A K :=
    Algebra.FormallyUnramified.of_isLocalization A⁰
  have : Algebra.FormallyUnramified A T := Algebra.FormallyUnramified.comp A K T
  have : Algebra.FormallyUnramified A L := Algebra.FormallyUnramified.of_equiv
    ((IsLocalization.algEquiv (algebraMapSubmonoid B A⁰) T L).restrictScalars A)
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_restrictScalars A K L
  exact Algebra.FormallyUnramified.isSeparable K L

/-- Each conjugate of an element of the maximal ideal belongs to a prime over the base maximal ideal. -/
private theorem intTrace_mem_maximal {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsIntegrallyClosed A] [IsIntegrallyClosed B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [Algebra (FractionRing A) (FractionRing B)]
    [IsScalarTower A (FractionRing A) (FractionRing B)]
    [FiniteDimensional (FractionRing A) (FractionRing B)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {x : B} (hx : x ∈ maximalIdeal B) : intTrace A B x ∈ maximalIdeal A := by
  classical
  let K := FractionRing A
  let L := FractionRing B
  let E := AlgebraicClosure L
  let C := integralClosure A E
  let g (s : L →ₐ[K] E) : B →ₐ[A] C :=
    let v := (s.restrictScalars A).comp (IsScalarTower.toAlgHom A B L)
    v.codRestrict C fun b => (IsIntegral.of_finite A b).map v
  have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr
    (fun a b e => (IsFractionRing.injective A K) ((algebraMap K E).injective (by
      have h : algebraMap A E a = algebraMap A E b := congrArg Subtype.val e
      simpa only [IsScalarTower.algebraMap_apply A K E] using h)))
  obtain ⟨q, hq, hqA⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := C) (maximalIdeal A)
  have hqB (s : L →ₐ[K] E) : (q.comap (g s).toRingHom) = maximalIdeal B := by
    have hqp : (q.comap (g s).toRingHom).IsPrime := hq.isPrime.comap _
    have hc : (q.comap (g s).toRingHom).comap (algebraMap A B) = maximalIdeal A := by
      rw [Ideal.comap_comap]
      change q.comap ((g s).toRingHom.comp (algebraMap A B)) = _
      have he : (g s).toRingHom.comp (algebraMap A B) = algebraMap A C :=
        RingHom.ext fun a => (g s).commutes a
      rw [he]
      exact (Ideal.liesOver_iff _ _).mp hqA |>.symm
    exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
      (hc.symm ▸ maximalIdeal.isMaximal A))
  have hsum : (∑ s : L →ₐ[K] E, g s x) ∈ q :=
    q.sum_mem fun s _ => show x ∈ q.comap (g s).toRingHom from hqB s ▸ hx
  have he : algebraMap A C (intTrace A B x) = ∑ s : L →ₐ[K] E, g s x := by
    apply Subtype.val_injective
    change algebraMap A E (intTrace A B x) = C.val (∑ s : L →ₐ[K] E, g s x)
    have htr : algebraMap A K (intTrace A B x) = trace K L (algebraMap B L x) :=
      Algebra.algebraMap_intTrace (K := K) (L := L) x
    rw [IsScalarTower.algebraMap_apply A K E, htr, map_sum]
    exact trace_eq_sum_embeddings (K := K) (L := L) E (x := algebraMap B L x)
  have hh : algebraMap A C (intTrace A B x) ∈ q := he.symm ▸ hsum
  change intTrace A B x ∈ q.under A at hh
  rwa [← (Ideal.liesOver_iff _ _).mp hqA] at hh

/-- Represent a localized functional by trace and clear its denominator. -/
private theorem local_numerator {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsIntegrallyClosed B] [IsLocalRing A]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    (het : PuncturedEtale A B) (p : Ideal A) [p.IsPrime] (hp : p ≠ maximalIdeal A)
    (f : B →ₗ[A] A) :
    ∃ (d : A) (_ : d ∉ p) (b : B), ∀ x : B, intTrace A B (b * x) = d * f x := by
  let Ap := Localization.AtPrime p
  let Bp := Localization (algebraMapSubmonoid B p.primeCompl)
  have hM := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul B p.primeCompl_le_nonZeroDivisors
  have : IsDomain Bp := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  have : IsIntegrallyClosed Bp := isIntegrallyClosed_of_isLocalization _ _ hM
  have : IsIntegrallyClosed Ap :=
    isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors
  have : Module.IsTorsionFree Ap Bp :=
    Module.IsTorsionFree.of_isLocalization A B p.primeCompl_le_nonZeroDivisors
  have : Algebra.Etale Ap Bp := het ⟨p, inferInstance⟩ hp
  have : Module.Flat Ap Bp := inferInstance
  have : Module.Free Ap Bp := Module.free_of_flat_of_isLocalRing
  let f' : Bp →ₗ[Ap] Ap := IsLocalizedModule.mapExtendScalars p.primeCompl
    (IsScalarTower.toAlgHom A B Bp).toLinearMap (Algebra.linearMap A Ap) Ap f
  have hf' (x : B) : f' (algebraMap B Bp x) = algebraMap A Ap (f x) := by
    unfold f'
    rw [IsLocalizedModule.mapExtendScalars_apply_apply]
    exact IsLocalizedModule.map_apply p.primeCompl
      (IsScalarTower.toAlgHom A B Bp).toLinearMap (Algebra.linearMap A Ap) f x
  obtain ⟨y, hy⟩ := trace_rep_free f'
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (algebraMapSubmonoid B p.primeCompl) y
  obtain ⟨d, hd, hdt⟩ := t.prop
  refine ⟨d, hd, b, fun x => ?_⟩
  have ht' : algebraMap A Ap d • y = algebraMap B Bp b := by
    change y * algebraMap B Bp t.val = algebraMap B Bp b at ht
    rw [← hdt, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A Ap Bp,
      mul_comm y, ← Algebra.smul_def] at ht
    exact ht
  apply IsLocalization.injective Ap p.primeCompl_le_nonZeroDivisors
  rw [Algebra.intTrace_eq_of_isLocalization A B p.primeCompl (Aₘ := Ap) (Bₘ := Bp),
    Algebra.intTrace_eq_trace, map_mul (algebraMap B Bp), map_mul (algebraMap A Ap), ← ht', smul_mul_assoc, map_smul, hy, hf',
    smul_eq_mul]

/-- Use nondegeneracy to identify the local representatives with the generic representative. -/
private theorem all_maps_preserve_maximal {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsIntegrallyClosed A] [IsIntegrallyClosed B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    (het : PuncturedEtale A B) (hnf : ¬ Module.Flat A B)
    (f : B →ₗ[A] A) (x : B) (hx : x ∈ maximalIdeal B) : f x ∈ maximalIdeal A := by
  let K := FractionRing A
  let L := FractionRing B
  let : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : IsIntegralClosure B A L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing A B ..
  have : IsLocalization (algebraMapSubmonoid B A⁰) L :=
    IsIntegralClosure.isLocalization A K L B
  have : FiniteDimensional K L := .of_isLocalization A B A⁰
  have h0 : (⊥ : Ideal A) ≠ maximalIdeal A := by
    intro he
    have hp : (maximalIdeal A).IsPrincipal := by rw [← he]; infer_instance
    have : IsPrincipalIdealRing A :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 4 0).mp hp
    have : Module.Free A B := Module.free_of_finite_type_torsion_free'
    exact hnf (inferInstance : Module.Flat A B)
  have : Algebra.IsSeparable K L := generic_separable het h0
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  let f' : L →ₗ[K] K := IsLocalizedModule.mapExtendScalars A⁰
    (IsScalarTower.toAlgHom A B L).toLinearMap (Algebra.linearMap A K) K f
  obtain ⟨z, hz⟩ := trace_rep_free f'
  have hz' (x : B) : trace K L (z * algebraMap B L x) = algebraMap A K (f x) := by
    rw [hz]
    unfold f'
    rw [IsLocalizedModule.mapExtendScalars_apply_apply]
    exact IsLocalizedModule.map_apply A⁰
      (IsScalarTower.toAlgHom A B L).toLinearMap (Algebra.linearMap A K) f x
  have hreg : z ∈ (algebraMap B L).range := by
    apply mem_of_punctured (maximal_not_principal hnf) z
    intro q hq hqn
    let p := q.comap (algebraMap A B)
    have : p.IsPrime := hq.comap _
    have hp : p ≠ maximalIdeal A := by
      intro he
      have : p.IsMaximal := he ▸ maximalIdeal.isMaximal A
      exact hqn (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q this))
    obtain ⟨d, hd, b, hb⟩ := local_numerator het p hp f
    have hTr : ∀ w : B, traceForm K L (z * algebraMap B L (algebraMap A B d) - algebraMap B L b)
        (algebraMap B L w) = 0 := by
      intro w
      rw [traceForm_apply, sub_mul, map_sub, sub_eq_zero, ← map_mul (algebraMap B L) b w,
        ← Algebra.algebraMap_intTrace_fractionRing, hb, map_mul (algebraMap A K)]
      rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L,
        show z * algebraMap K L (algebraMap A K d) * algebraMap B L w =
          algebraMap A K d • (z * algebraMap B L w) by rw [Algebra.smul_def]; ac_rfl,
        map_smul, hz', smul_eq_mul]
    have hL :
        traceForm K L (z * algebraMap B L (algebraMap A B d) - algebraMap B L b) = 0 := by
      apply LinearMap.restrictScalars_injective A
      apply IsLocalizedModule.linearMap_ext A⁰ (IsScalarTower.toAlgHom A B L).toLinearMap
        (Algebra.linearMap A K)
      ext1 w
      exact hTr w
    have hZ := (traceForm_nondegenerate K L).1 _ (fun w => LinearMap.congr_fun hL w)
    exact ⟨algebraMap A B d, hd, b, (sub_eq_zero.mp hZ).symm⟩
  obtain ⟨b, hb⟩ := hreg
  have hbx : intTrace A B (b * x) = f x := by
    apply IsFractionRing.injective A K
    rw [Algebra.algebraMap_intTrace_fractionRing, map_mul, hb]
    exact hz' x
  rw [← hbx]
  exact intTrace_mem_maximal (Ideal.mul_mem_left _ _ hx)

/-- Two coordinate projections would give two independent functions of the common residue class. -/
private theorem no_two_summands {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hres : Function.Surjective (ResidueField.map (algebraMap A B)))
    (hvan : ∀ (f : B →ₗ[A] A) (x : B), x ∈ maximalIdeal B → f x ∈ maximalIdeal A)
    (proj : B →ₗ[A] A × A) (incl : (A × A) →ₗ[A] B) (hsplit : proj.comp incl = LinearMap.id) :
    False := by
  let m := maximalIdeal A
  have hscalar (x : B) : ∃ r : A, ∀ f : B →ₗ[A] A, f x - r * f 1 ∈ m := by
    obtain ⟨rx, hrx⟩ := hres (residue B x)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rx
    have hr : x - algebraMap A B r ∈ maximalIdeal B := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact hrx.symm
    refine ⟨r, fun f => ?_⟩
    have hf := hvan f _ hr
    rwa [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at hf
  let f : B →ₗ[A] A := (LinearMap.fst A A A).comp proj
  let g : B →ₗ[A] A := (LinearMap.snd A A A).comp proj
  let x := incl (1, 0)
  let y := incl (0, 1)
  have hx : proj x = (1, 0) := LinearMap.congr_fun hsplit (1, 0)
  have hy : proj y = (0, 1) := LinearMap.congr_fun hsplit (0, 1)
  obtain ⟨r, hr⟩ := hscalar x
  have hx1 : 1 - r * f 1 ∈ m := by simpa [f, hx] using hr f
  have hx0 : r * g 1 ∈ m := by simpa [g, hx] using hr g
  have hr' : r ∉ m := by
    intro hrm
    have hm := m.add_mem hx1 (m.mul_mem_right (f 1) hrm)
    rw [sub_add_cancel] at hm
    exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem m hm isUnit_one)
  have hg1 : g 1 ∈ m := ((maximalIdeal.isMaximal A).isPrime.mem_or_mem hx0).resolve_left hr'
  obtain ⟨s, hs⟩ := hscalar y
  have hy1 : 1 - s * g 1 ∈ m := by simpa [g, hy] using hs g
  have hm := m.add_mem hy1 (m.mul_mem_left s hg1)
  rw [sub_add_cancel] at hm
  exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem m hm isUnit_one)

end MO236048

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236048.main) := by
  intro h
  obtain ⟨R, S, _, _, _, _, _, _, _, _, _, _, _, _,
    hinj, hfin, het, hnf, hres, proj, incl, hsplit⟩ := h
  have : Module.Finite R S := hfin
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  exact MO236048.no_two_summands hres.surjective
    (MO236048.all_maps_preserve_maximal het hnf) proj incl hsplit

