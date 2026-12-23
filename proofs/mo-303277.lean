import OMAStatements.S_mo_303277
import Mathlib

-- Credit: @pankajarm

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors TensorProduct

namespace OMA.X303277

open OMA.S_mo_303277

theorem part1 : ∀ {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R) [IsProper f],
      (∀ y : Spec R, topologicalKrullDim (f.fiber y) ≤ 0) →
        ∃ (A : CommRingCat) (g : R ⟶ A) (e : X ≅ Spec A),
          g.hom.Finite ∧ f = e.hom ≫ Spec.map g := by
  intro X R f _ hdim
  have hlqf : LocallyQuasiFinite f := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro y
    have : LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
      unfold Scheme.Hom.fiberToSpecResidueField Scheme.Hom.fiber; infer_instance
    have : IsLocallyNoetherian (f.fiber y) :=
      LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
    have : IsLocallyArtinian (f.fiber y) := IsLocallyArtinian.of_topologicalKrullDim_le_zero (hdim y)
    rw [isDiscrete_iff_discreteTopology]
    exact (f.fiberHomeo y).discreteTopology
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have : IsAffine X := isAffine_of_isAffineHom f
  refine ⟨Γ(X, ⊤), (Scheme.ΓSpecIso R).inv ≫ f.appTop, X.isoSpec, ?_, ?_⟩
  · rw [CommRingCat.hom_comp]
    exact RingHom.Finite.comp f.finite_appTop (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.surjective)
  · have := Scheme.isoSpec_hom_naturality f
    rw [Scheme.isoSpec_Spec_hom] at this
    rw [Spec.map_comp, ← Category.assoc, this, Category.assoc, ← Spec.map_comp]
    simp

theorem part3 : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A],
      Nonempty (OMA.S_mo_303277.dualModule ℤ A (ModuleCat.of ℤ ℤ) ≅
        OMA.S_mo_303277.dualModule R A (OMA.S_mo_303277.dualModule ℤ R (ModuleCat.of ℤ ℤ))) := by
  intro R A _ _ _
  have hgf : algebraMap ℤ A = (algebraMap R A).comp (algebraMap ℤ R) := RingHom.ext_int _ _
  let adj1 := (ModuleCat.restrictCoextendScalarsAdj.{0} (algebraMap ℤ A)).ofNatIsoLeft
    (ModuleCat.restrictScalarsComp' (algebraMap ℤ R) (algebraMap R A) _ hgf)
  let adj2 := (ModuleCat.restrictCoextendScalarsAdj.{0} (algebraMap R A)).comp
    (ModuleCat.restrictCoextendScalarsAdj.{0} (algebraMap ℤ R))
  exact ⟨(adj1.rightAdjointUniq adj2).app (ModuleCat.of ℤ ℤ)⟩

theorem extendBase_mul (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] (N₁ N₂ : Submodule R K) :
    extendBase R A K L (N₁ * N₂) = extendBase R A K L N₁ * extendBase R A K L N₂ := by
  unfold extendBase
  rw [Submodule.span_mul_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro m hm n hn
      apply Submodule.subset_span
      rw [map_mul]
      exact Set.mul_mem_mul ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
    apply Submodule.subset_span
    exact ⟨m * n, Submodule.mul_mem_mul hm hn, map_mul _ _ _⟩

theorem extendBase_one (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R A L] :
    extendBase R A K L (1 : Submodule R K) = 1 := by
  unfold extendBase
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A L]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩
  · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    apply Submodule.subset_span
    exact ⟨1, Submodule.mem_one.mpr ⟨1, map_one _⟩, map_one _⟩

theorem equiv_eq_mul {A L : Type} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L]
    {I I' : Submodule A L} (φ : I ≃ₗ[A] I') :
    ∃ c : L, c ≠ 0 ∧ ∀ x : I, ((φ x : I') : L) = c * x := by
  by_cases h : ∀ x : I, (x : L) = 0
  · refine ⟨1, one_ne_zero, fun x => ?_⟩
    have : x = 0 := Subtype.ext (h x)
    simp [this]
  push Not at h
  obtain ⟨x0, hx0⟩ := h
  have hP0 : ((φ x0 : I') : L) ≠ 0 := by
    intro h0
    apply hx0
    have : φ x0 = 0 := Subtype.ext h0
    rw [φ.map_eq_zero_iff] at this
    rw [this]; rfl
  refine ⟨(φ x0 : L) / x0, div_ne_zero hP0 hx0, fun x => ?_⟩
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.mk'_surjective A⁰ (x : L)
  obtain ⟨⟨a0, b0⟩, hx0'⟩ := IsLocalization.mk'_surjective A⁰ (x0 : L)
  have e1 : (x : L) * algebraMap A L b = algebraMap A L a := by
    rw [← hx]; exact ( IsLocalization.mk'_spec L a b :)
  have e0 : (x0 : L) * algebraMap A L b0 = algebraMap A L a0 := by
    rw [← hx0']; exact ( IsLocalization.mk'_spec L a0 b0 :)
  have hB : algebraMap A L b ≠ 0 := (IsLocalization.map_units L b).ne_zero
  have hB0 : algebraMap A L b0 ≠ 0 := (IsLocalization.map_units L b0).ne_zero
  have keyI : ((b0 : A) * a) • x0 = ((b : A) * a0) • x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Algebra.smul_def, map_mul]
    rw [← e1, ← e0]; ring
  have key := congrArg (fun y => ((φ y : I') : L)) keyI
  simp only [map_smul, Submodule.coe_smul, Algebra.smul_def, map_mul] at key
  rw [← e1, ← e0] at key
  set P := ((φ x : I') : L)
  set P0 := ((φ x0 : I') : L)
  have h2 : (x0 : L) * P = x * P0 := by
    apply mul_left_cancel₀ (mul_ne_zero hB hB0)
    linear_combination (-1 : L) * key
  rw [div_mul_eq_mul_div, eq_div_iff hx0]
  linear_combination h2

theorem equiv_iff_mul {A L : Type} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L]
    {I I' : Submodule A L} :
    Nonempty (I ≃ₗ[A] I') ↔ ∃ c : L, c ≠ 0 ∧ I' = Submodule.span A {c} * I := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨c, hc, hφ⟩ := equiv_eq_mul φ
    refine ⟨c, hc, ?_⟩
    ext y
    rw [Submodule.mem_span_singleton_mul]
    constructor
    · intro hy
      refine ⟨φ.symm ⟨y, hy⟩, (φ.symm ⟨y, hy⟩).2, ?_⟩
      rw [← hφ]; simp
    · rintro ⟨z, hz, rfl⟩
      rw [← hφ ⟨z, hz⟩]; exact (φ ⟨z, hz⟩).2
  · rintro ⟨c, hc, rfl⟩
    have hinj : Function.Injective (LinearMap.mulLeft A c) := by
      intro u v h; simpa [hc] using h
    have hmap : I.map (LinearMap.mulLeft A c) = Submodule.span A {c} * I := by
      ext y
      rw [Submodule.mem_span_singleton_mul, Submodule.mem_map]
      simp
    exact ⟨(Submodule.equivMapOfInjective _ hinj I).trans (LinearEquiv.ofEq _ _ hmap)⟩

theorem tensor_equiv (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R A L]
    (hR : Function.Injective (algebraMap R K)) (hA : Function.Injective (algebraMap A L))
    (D J : Submodule R K) (hDJ : D * J = 1) :
    Nonempty ((A ⊗[R] J) ≃ₗ[A] extendBase R A K L J) := by
  let f : K →ₗ[R] L := (IsScalarTower.toAlgHom R K L).toLinearMap
  have hf : ∀ k, f k = algebraMap K L k := fun k => rfl
  let g : J →ₗ[R] L := f ∘ₗ J.subtype
  let Φ : A ⊗[R] J →ₗ[A] L := g.liftBaseChange A
  have hΦ : ∀ (a : A) (j : J), Φ (a ⊗ₜ j) = algebraMap A L a * algebraMap K L j := by
    intro a j; simp [Φ, g, hf, Algebra.smul_def]
  -- the maps psi_d
  let ι := LinearEquiv.ofInjective (Algebra.linearMap R K) hR
  have hι : ∀ y, algebraMap R K (ι.symm y) = (y : K) := by
    intro y
    have := congrArg Subtype.val (ι.apply_symm_apply y)
    exact this
  have key : ∀ d ∈ D, ∀ t : A ⊗[R] J, Φ t = 0 → ∀ j' ∈ J, ∀ r : R,
      algebraMap R K r = d * j' → r • t = 0 := by
    intro d hd t ht j' hj' r hr
    have hmem : ∀ j : J, d * (j : K) ∈ LinearMap.range (Algebra.linearMap R K) := by
      intro j
      rw [← Submodule.one_eq_range, ← hDJ]
      exact Submodule.mul_mem_mul hd j.2
    let c : J →ₗ[R] LinearMap.range (Algebra.linearMap R K) :=
      LinearMap.codRestrict _ ((LinearMap.mulLeft R d) ∘ₗ J.subtype) hmem
    let ν : J →ₗ[R] R := ι.symm.toLinearMap ∘ₗ c
    have hν : ∀ j : J, algebraMap R K (ν j) = d * j := by
      intro j
      simp only [ν, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hι]; rfl
    let ψ : A ⊗[R] J →ₗ[A] A := ((Algebra.linearMap R A) ∘ₗ ν).liftBaseChange A
    have P1 : ∀ s, algebraMap A L (ψ s) = algebraMap K L d * Φ s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a j =>
        rw [hΦ]
        simp only [ψ, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
          Algebra.linearMap_apply, smul_eq_mul, map_mul]
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L, hν, map_mul]
        ring
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
    have P2 : ∀ s : A ⊗[R] J, (ψ s) ⊗ₜ[R] (⟨j', hj'⟩ : J) = r • s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a j =>
        simp only [ψ, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
          Algebra.linearMap_apply, smul_eq_mul]
        rw [TensorProduct.smul_tmul', mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul,
          TensorProduct.smul_tmul]
        congr 1
        apply Subtype.ext
        simp only [SetLike.val_smul, Algebra.smul_def, hν, hr]
        ring
      | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy, smul_add]
    have h0 : ψ t = 0 := by
      apply hA
      rw [P1, ht, mul_zero, map_zero]
    rw [← P2, h0, TensorProduct.zero_tmul]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro t ht
    rw [LinearMap.mem_ker] at ht
    have hone : (1 : K) ∈ D * J := by rw [hDJ]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    have : ∃ r : R, algebraMap R K r = 1 ∧ r • t = 0 := by
      refine Submodule.mul_induction_on hone ?_ ?_
      · intro d hd j' hj'
        have : d * j' ∈ (1 : Submodule R K) := by rw [← hDJ]; exact Submodule.mul_mem_mul hd hj'
        obtain ⟨r, hr⟩ := Submodule.mem_one.mp this
        exact ⟨r, hr, key d hd t ht j' hj' r hr⟩
      · rintro x y ⟨r1, h1, e1⟩ ⟨r2, h2, e2⟩
        exact ⟨r1 + r2, by rw [map_add, h1, h2], by rw [add_smul, e1, e2, add_zero]⟩
    obtain ⟨r, hr, e⟩ := this
    have : r = 1 := hR (by rw [hr, map_one])
    rwa [this, one_smul] at e
  have hrange : LinearMap.range Φ = extendBase R A K L J := by
    simp only [Φ, LinearMap.range_liftBaseChange, extendBase]
    congr 1
    ext y
    simp [g, hf]
  exact ⟨(LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

theorem part4 : ∀ (R A K L : Type) [CommRing R] [CommRing A] [IsDedekindDomain R] [Algebra R A]
      [Field K] [Algebra R K] [Algebra ℚ K] [IsFractionRing R K]
      [Field L] [Algebra A L] [Algebra K L] [Algebra R L] [Algebra ℚ L]
      [IsScalarTower ℤ ℚ K] [IsScalarTower ℤ ℚ L] [IsScalarTower ℚ K L]
      [IsScalarTower R K L] [IsScalarTower R A L] [IsScalarTower ℤ R K] [IsScalarTower ℤ A L]
      [FiniteDimensional ℚ K] [FiniteDimensional K L] [IsIntegralClosure R ℤ K]
      [Module.IsTorsionFree ℤ R],
        let D := (↑(differentIdeal ℤ R) : FractionalIdeal R⁰ K)
        let J := (↑D⁻¹ : Submodule R K)
        let E := extendBase R A K L J
        codifferent ℤ A ℚ L = codifferent R A K L * E ∧
        (IsFractionRing A L →
          E * extendBase R A K L (D : Submodule R K) = 1 ∧
          Nonempty ((A ⊗[R] J) ≃ₗ[A] E) ∧
          (Nonempty (codifferent ℤ A ℚ L ≃ₗ[A] (A ⊗[R] J)) ↔
            Nonempty (codifferent R A K L ≃ₗ[A] A))) := by
  intro R A K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro D J E
  have hdiff := coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := R)
  have hdual : D⁻¹ = FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal R⁰ K) := by
    simp only [D, hdiff, inv_inv]
  have hdne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal R⁰ K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hDne : D ≠ 0 := by
    intro h; apply hdne; rw [← hdual, h, inv_zero]
  have hJ : J = Submodule.traceDual ℤ ℚ (1 : Submodule R K) := by
    simp only [J, hdual, FractionalIdeal.coe_dual_one]
  have hDJ : (D : Submodule R K) * J = 1 := by
    simp only [J]
    rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ hDne, FractionalIdeal.coe_one]
  have hJD : J * (D : Submodule R K) = 1 := by rw [mul_comm, hDJ]
  have trK : ∀ (y : L) (k : K), Algebra.trace K L (y * algebraMap K L k) =
      Algebra.trace K L y * k := by
    intro y k
    rw [mul_comm y, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
  -- the key characterization
  have star : ∀ x : L, x ∈ codifferent ℤ A ℚ L ↔
      ∀ a : A, Algebra.trace K L (x * algebraMap A L a) ∈ J := by
    intro x
    simp only [codifferent, Submodule.mem_traceDual, Submodule.mem_one, hJ]
    constructor
    · rintro h a _ ⟨r, rfl⟩
      have := h (algebraMap A L (a * algebraMap R A r)) ⟨_, rfl⟩
      rw [Algebra.traceForm_apply] at this ⊢
      have eq : Algebra.trace K L (x * algebraMap A L a) * algebraMap R K r =
          Algebra.trace K L (x * algebraMap A L (a * algebraMap R A r)) := by
        rw [(algebraMap A L).map_mul, ← IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R K L,
          ← mul_assoc, trK]
      rw [eq, Algebra.trace_trace]
      exact this
    · rintro h _ ⟨a, rfl⟩
      have := h a 1 ⟨1, map_one _⟩
      rw [Algebra.traceForm_apply, mul_one, Algebra.trace_trace] at this
      rwa [Algebra.traceForm_apply]
  have hmemT : ∀ x : L, x ∈ codifferent R A K L ↔
      ∀ a : A, ∃ r : R, algebraMap R K r = Algebra.trace K L (x * algebraMap A L a) := by
    intro x
    simp only [codifferent, Submodule.mem_traceDual, Submodule.mem_one, Algebra.traceForm_apply,
      RingHom.mem_range]
    constructor
    · intro h a; exact h _ ⟨a, rfl⟩
    · rintro h _ ⟨a, rfl⟩; exact h a
  have hEq : codifferent ℤ A ℚ L = codifferent R A K L * E := by
    apply le_antisymm
    · have h1 : codifferent ℤ A ℚ L * extendBase R A K L (D : Submodule R K) ≤
          codifferent R A K L := by
        rw [Submodule.mul_le]
        intro z hz w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨d, hd, rfl⟩ := hw
          rw [hmemT]
          intro a
          have e : z * algebraMap K L d * algebraMap A L a =
              (z * algebraMap A L a) * algebraMap K L d := by ring
          rw [e, trK]
          have h2 : Algebra.trace K L (z * algebraMap A L a) * d ∈ (1 : Submodule R K) := by
            rw [← hJD]; exact Submodule.mul_mem_mul ((star z).mp hz a) hd
          obtain ⟨r, hr⟩ := Submodule.mem_one.mp h2
          exact ⟨r, hr⟩
        | zero => rw [mul_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
        | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
      have h3 : E * extendBase R A K L (D : Submodule R K) = 1 := by
        simp only [E]; rw [← extendBase_mul, hJD, extendBase_one]
      calc codifferent ℤ A ℚ L = codifferent ℤ A ℚ L * (E * extendBase R A K L (D : Submodule R K)) := by
            rw [h3, mul_one]
        _ = (codifferent ℤ A ℚ L * extendBase R A K L (D : Submodule R K)) * E := by ring
        _ ≤ codifferent R A K L * E := mul_le_mul' h1 le_rfl
    · rw [Submodule.mul_le]
      intro t ht e he
      induction he using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        rw [star]
        intro a
        rw [mul_assoc, mul_comm (algebraMap K L j), ← mul_assoc, trK]
        obtain ⟨r, hr⟩ := (hmemT t).mp ht a
        rw [← hr, ← Algebra.smul_def]
        exact Submodule.smul_mem _ r hj
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  refine ⟨hEq, fun hfr => ?_⟩
  have h3 : E * extendBase R A K L (D : Submodule R K) = 1 := by
    simp only [E]; rw [← extendBase_mul, hJD, extendBase_one]
  have hRinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hAinj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  obtain ⟨τ⟩ := tensor_equiv R A K L hRinj hAinj _ _ hDJ
  refine ⟨h3, ⟨τ⟩, ?_⟩
  have hA1 : Nonempty (A ≃ₗ[A] (1 : Submodule A L)) :=
    ⟨(LinearEquiv.ofInjective (Algebra.linearMap A L) hAinj).trans
      (LinearEquiv.ofEq _ _ (Submodule.one_eq_range).symm)⟩
  obtain ⟨σ⟩ := hA1
  have i1 : Nonempty (codifferent ℤ A ℚ L ≃ₗ[A] (A ⊗[R] J)) ↔
      Nonempty (codifferent ℤ A ℚ L ≃ₗ[A] E) :=
    ⟨fun ⟨φ⟩ => ⟨φ.trans τ⟩, fun ⟨φ⟩ => ⟨φ.trans τ.symm⟩⟩
  have i2 : Nonempty (codifferent R A K L ≃ₗ[A] A) ↔
      Nonempty (codifferent R A K L ≃ₗ[A] (1 : Submodule A L)) :=
    ⟨fun ⟨φ⟩ => ⟨φ.trans σ⟩, fun ⟨φ⟩ => ⟨φ.trans σ.symm⟩⟩
  rw [i1, i2, equiv_iff_mul, equiv_iff_mul]
  constructor
  · rintro ⟨c, hc, hcE⟩
    refine ⟨c, hc, ?_⟩
    calc (1 : Submodule A L) = E * extendBase R A K L (D : Submodule R K) := h3.symm
      _ = Submodule.span A {c} * codifferent R A K L * (E * extendBase R A K L (D : Submodule R K)) := by
          conv_lhs => rw [hcE, hEq]
          ring
      _ = _ := by rw [h3, mul_one]
  · rintro ⟨c, hc, hc1⟩
    refine ⟨c, hc, ?_⟩
    calc E = 1 * E := (one_mul E).symm
      _ = _ := by rw [hc1, hEq]; ring

theorem span_range_eq_top (A K L : Type) [CommRing A] [Field K] [Field L] [Algebra A L]
    [Algebra K L] [IsFractionRing A L] [FiniteDimensional K L] :
    Submodule.span K (Set.range (algebraMap A L)) = ⊤ := by
  set V := Submodule.span K (Set.range (algebraMap A L)) with hV
  have hmul : ∀ a : A, ∀ v ∈ V, algebraMap A L a * v ∈ V := by
    intro a v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      rw [← map_mul]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have h1 : (1 : L) ∈ V := Submodule.subset_span ⟨1, map_one _⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ y
  have hs : algebraMap A L s ≠ 0 := (IsLocalization.map_units L s).ne_zero
  let m : V →ₗ[K] V := (LinearMap.mulLeft K (algebraMap A L s)).restrict
    (fun v hv => hmul s v hv)
  have hinj : Function.Injective m := by
    intro u v h
    apply Subtype.ext
    have := congrArg Subtype.val h
    simp only [m] at this
    exact mul_left_cancel₀ hs this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨1, h1⟩
  have hw' : algebraMap A L s * (w : L) = 1 := congrArg Subtype.val hw
  have : IsLocalization.mk' L a s = algebraMap A L a * w := by
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hw']
  show IsLocalization.mk' L a s ∈ V
  rw [this]
  exact hmul a w w.2

theorem exists_basis_in (A K L : Type) [CommRing A] [Field K] [Field L] [Algebra A L]
    [Algebra K L] [IsFractionRing A L] [FiniteDimensional K L] :
    ∃ (ι : Type) (_ : Fintype ι) (bas : Module.Basis ι K L) (pre : ι → A),
      ∀ i, bas i = algebraMap A L (pre i) := by
  classical
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent K (Set.range (algebraMap A L))
  have hsp : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → L)) := by
    rw [Subtype.range_coe, hbspan, span_range_eq_top A K L]
  let bas : Module.Basis b K L := Module.Basis.mk hli hsp
  have : Finite b := Module.Finite.finite_basis bas
  choose pre hpre using (fun i : b => hbs i.2)
  exact ⟨b, Fintype.ofFinite b, bas, pre, fun i => by rw [Module.Basis.mk_apply, hpre]⟩

theorem exists_trace_rep (R A K L : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (φ : A →+ R) (hsmul : ∀ r a, φ (algebraMap R A r * a) = r * φ a) :
    ∃ x : L, ∀ a : A, Algebra.trace K L (x * algebraMap A L a) = algebraMap R K (φ a) := by
  classical
  obtain ⟨ι, _, bas, pre, hpre⟩ := exists_basis_in A K L
  let ψ : L →ₗ[K] K := bas.constr K (fun i => algebraMap R K (φ (pre i)))
  have hnd := traceForm_nondegenerate K L
  let x := (LinearMap.BilinForm.toDual (Algebra.traceForm K L) hnd).symm ψ
  have hx : ∀ y, Algebra.trace K L (x * y) = ψ y := by
    intro y
    have := LinearMap.BilinForm.toDual_def (B := Algebra.traceForm K L) hnd (m := x) (n := y)
    simp only [x, LinearEquiv.apply_symm_apply] at this
    rw [this, Algebra.traceForm_apply]
  refine ⟨x, fun a => ?_⟩
  rw [hx]
  set c := bas.repr (algebraMap A L a)
  obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples R⁰ Finset.univ (fun i => c i)
  choose r hr using (fun i => hint i (Finset.mem_univ i))
  have hsK : algebraMap R K s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hrc : ∀ i, algebraMap R K (r i) = algebraMap R K s * c i := by
    intro i; rw [hr i, Algebra.smul_def]
  have hsum : algebraMap A L a = ∑ i, c i • bas i := (bas.sum_repr _).symm
  have keyL : algebraMap A L (algebraMap R A s * a) =
      algebraMap A L (∑ i, algebraMap R A (r i) * pre i) := by
    rw [map_mul, map_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hpre, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K L (r i), hrc,
      Algebra.smul_def, map_mul, mul_assoc]
  have keyA := IsFractionRing.injective A L keyL
  have keyR : s * φ a = ∑ i, r i * φ (pre i) := by
    rw [← hsmul, keyA, map_sum]
    exact Finset.sum_congr rfl fun i _ => hsmul _ _
  apply mul_left_cancel₀ hsK
  rw [Module.Basis.constr_apply_fintype, Finset.mul_sum, ← map_mul, keyR, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.equivFun_apply, smul_eq_mul, map_mul, hrc, mul_assoc]

theorem part2 : ∀ (R A K L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      [IsIntegrallyClosed R] [CommRing A] [IsDomain A] [Algebra R A]
      [FaithfulSMul R A] [Module.Finite R A] [Field K] [Algebra R K]
      [IsFractionRing R K] [Field L] [Algebra A L] [IsFractionRing A L]
      [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L],
        Nonempty (codifferent R A K L ≃ₗ[A] dualModule R A (ModuleCat.of R R)) ∧
          ∃ I : FractionalIdeal A⁰ L, (I : Submodule A L) = codifferent R A K L ∧ I ≠ 0 := by
  intro R A K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hR : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hnd := traceForm_nondegenerate K L
  have hmemT : ∀ x : L, x ∈ codifferent R A K L ↔
      ∀ a : A, ∃ r : R, algebraMap R K r = Algebra.trace K L (x * algebraMap A L a) := by
    intro x
    simp only [codifferent, Submodule.mem_traceDual, Submodule.mem_one, Algebra.traceForm_apply,
      RingHom.mem_range]
    constructor
    · intro h a; exact h _ ⟨a, rfl⟩
    · rintro h _ ⟨a, rfl⟩; exact h a
  constructor
  · have hex : ∀ x : codifferent R A K L, ∀ a : A, ∃ r : R,
        algebraMap R K r = Algebra.trace K L ((x : L) * algebraMap A L a) :=
      fun x a => (hmemT x).mp x.2 a
    choose val hval using hex
    let g : codifferent R A K L → ((ModuleCat.restrictScalars (algebraMap R A)).obj
        (ModuleCat.of A A) →ₗ[R] ModuleCat.of R R) := fun x =>
      { toFun := fun a => val x a
        map_add' := fun (a b : A) => hR (by
          change algebraMap R K (val x (a + b)) = algebraMap R K (val x a + val x b)
          rw [map_add, hval, hval, hval, map_add, mul_add, map_add])
        map_smul' := fun r (a : A) => hR (by
          change algebraMap R K (val x (algebraMap R A r * a)) = algebraMap R K (r * val x a)
          rw [(algebraMap R K).map_mul, hval, hval, (algebraMap A L).map_mul,
            ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L, mul_left_comm,
            ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]) }
    let Θ : codifferent R A K L →ₗ[A] dualModule R A (ModuleCat.of R R) :=
      { toFun := fun x => (ModuleCat.CoextendScalars.equiv _ _).symm (g x)
        map_add' := fun x y => by
          apply ModuleCat.CoextendScalars.ext
          rw [map_add]
          refine LinearMap.ext fun (a : A) => ?_
          apply hR
          change algebraMap R K (val (x + y) a) = algebraMap R K (val x a + val y a)
          rw [map_add, hval, hval, hval, Submodule.coe_add, add_mul, map_add]
        map_smul' := fun c x => by
          apply ModuleCat.CoextendScalars.ext
          rw [map_smul]
          refine LinearMap.ext fun (a : A) => ?_
          apply hR
          change algebraMap R K (val (c • x) a) = algebraMap R K (val x (a * c))
          rw [hval, hval, Submodule.coe_smul, Algebra.smul_def, (algebraMap A L).map_mul]
          congr 1; ring }
    let RA := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)
    have hΘ : ∀ x (a : A), ModuleCat.CoextendScalars.equiv _ _ (Θ x) a = val x a := fun _ _ => rfl
    refine ⟨LinearEquiv.ofBijective Θ ⟨?_, ?_⟩⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have h0 : ∀ a, Algebra.trace K L ((x : L) * algebraMap A L a) = 0 := by
        intro a
        rw [← hval, ← hΘ, hx, LinearEquiv.map_zero]
        exact map_zero _
      have h1 : ∀ y, Algebra.trace K L ((x : L) * y) = 0 := by
        intro y
        have hy : y ∈ Submodule.span K (Set.range (algebraMap A L)) := by
          rw [span_range_eq_top A K L]; trivial
        induction hy using Submodule.span_induction with
        | mem w hw => obtain ⟨a, rfl⟩ := hw; exact h0 a
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, add_zero]
        | smul k u _ hu => rw [mul_smul_comm, LinearMap.map_smul, hu, smul_zero]
      apply Subtype.ext
      exact hnd.1 _ (fun y => by rw [Algebra.traceForm_apply]; exact h1 y)
    · intro ξ
      let φ : A →+ R :=
        { toFun := fun (a : A) => ModuleCat.CoextendScalars.equiv _ _ ξ a
          map_zero' := map_zero _
          map_add' := fun a b => map_add _ _ _ }
      have hsm : ∀ r a, φ (algebraMap R A r * a) = r * φ a := by
        intro r a
        change ModuleCat.CoextendScalars.equiv _ _ ξ (r • (show RA from a)) =
          r * ModuleCat.CoextendScalars.equiv _ _ ξ a
        rw [LinearMap.map_smul]; rfl
      obtain ⟨x, hx⟩ := exists_trace_rep R A K L φ hsm
      have hxT : x ∈ codifferent R A K L := by
        rw [hmemT]; intro a; exact ⟨φ a, (hx a).symm⟩
      refine ⟨⟨x, hxT⟩, ?_⟩
      apply ModuleCat.CoextendScalars.ext
      refine LinearMap.ext fun (a : A) => ?_
      apply hR
      change algebraMap R K (val ⟨x, hxT⟩ a) = algebraMap R K (φ a)
      rw [hval, hx]
  · classical
    obtain ⟨ι, _, bas, pre, hpre⟩ := exists_basis_in A K L
    let dual := (Algebra.traceForm K L).dualBasis hnd bas
    have hle : codifferent R A K L ≤ Submodule.span A (Set.range dual) := by
      intro y hy
      rw [← dual.sum_repr y]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, hpre]
      obtain ⟨r, hr⟩ := (hmemT y).mp hy (pre i)
      rw [← hr, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R A L, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfg : IsFractional A⁰ (Submodule.span A (Set.range dual)) :=
      FractionalIdeal.isFractional_of_fg (Submodule.fg_span (Set.finite_range _))
    let J : FractionalIdeal A⁰ L := ⟨_, hfg⟩
    have hfr : IsFractional A⁰ (codifferent R A K L) := FractionalIdeal.isFractional_of_le (J := J) hle
    refine ⟨⟨_, hfr⟩, rfl, ?_⟩
    intro h0
    have h1 : (1 : L) ∈ codifferent R A K L := by
      rw [hmemT]
      intro a
      have hi : IsIntegral R (algebraMap A L a) := by
        have : IsIntegral R a := Algebra.IsIntegral.isIntegral a
        exact this.map (IsScalarTower.toAlgHom R A L)
      have := Algebra.isIntegral_trace (L := K) (F := L) hi
      rw [one_mul]
      exact IsIntegrallyClosed.isIntegral_iff.mp this
    have : (codifferent R A K L) = ⊥ := by
      have := congrArg (fun I : FractionalIdeal A⁰ L => (I : Submodule A L)) h0
      simpa using this
    rw [this, Submodule.mem_bot] at h1
    exact one_ne_zero h1

end OMA.X303277

theorem OMA.solution : type_of% @OMA.S_mo_303277.main :=
  ⟨OMA.X303277.part1, OMA.X303277.part2, OMA.X303277.part3, OMA.X303277.part4⟩
