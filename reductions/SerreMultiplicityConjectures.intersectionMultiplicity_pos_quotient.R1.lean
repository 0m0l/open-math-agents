import FormalConjectures.Wikipedia.SerreMultiplicityConjectures
import Mathlib

/-!
Replace both prime quotients by finite modules of positive generic rank.
A uniform bound in each odd degree suffices, with no estimates in positive
even degrees. The two changes of module are performed separately.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_quotient_R1

open CategoryTheory TensorProduct

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory IsLocalRing

/- The flat base change and countable descent arguments below are adapted
from the merged vanishing reduction (intersectionMultiplicity_eq_zero_of_lt.R1).
Here both support dimensions must be preserved for the equality case. -/
section

/- Section 1: Flat base change for `Tor`, `interMult`, `IsFiniteLength`, `annihilator`, and `supportDim` -/

private lemma flat_baseChange_tor_iso
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (i : ℕ) :
    Nonempty
      ((R ⊗[A] (((Tor (ModuleCat.{0} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀))) ≃ₗ[R]
        (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
          (ModuleCat.of R (R ⊗[A] N₀)))) := by
  let F : ModuleCat.{0} A ⥤ ModuleCat.{u} R := {
    obj := fun M => ModuleCat.of R (R ⊗[A] M)
    map := fun g => ModuleCat.ofHom (LinearMap.baseChange R g.hom)
    map_id := fun _ => by ext x; simp
    map_comp := fun _ _ => by ext x; simp
  }
  have hFAdd : F.Additive := {
    map_add := fun {X Y g₁ g₂} => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (LinearMap.baseChange_add (A := R) g₁.hom g₂.hom) x
  }
  have hFExact : ∀ (S : ShortComplex (ModuleCat.{0} A)), S.Exact → (S.map F).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact (R := A) (M := R) hS
  have hFLim : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
  have hFColim : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.lTensor_surjective R ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
  have hFHom : F.PreservesHomology := inferInstance
  have hFProj : F.PreservesProjectiveObjects := {
    projective_obj := fun {X} hX => by
      have : Module.Projective A X := (IsProjective.iff_projective (R := A) X).mpr hX
      have : Module.Projective R (R ⊗[A] X) := Module.Projective.tensorProduct
      exact (IsProjective.iff_projective (R := R) (F.obj X)).mp this
  }
  let L_A := (tensoringLeft (ModuleCat.{0} A)).obj (ModuleCat.of A M₀)
  let L_R := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⊗[A] M₀))
  let compEquiv : ∀ (Q : ModuleCat.{0} A),
      (L_A ⋙ F).obj Q ≃ₗ[R] (F ⋙ L_R).obj Q := fun Q =>
    ((AlgebraTensorModule.assoc A A R R M₀ Q).symm).trans
      ((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) Q).symm)
  let compIso : ∀ (Q : ModuleCat.{0} A), (L_A ⋙ F).obj Q ≅ (F ⋙ L_R).obj Q := fun Q =>
    { hom := ModuleCat.ofHom (X := (L_A ⋙ F).obj Q) (Y := (F ⋙ L_R).obj Q)
        (compEquiv Q).toLinearMap
      inv := ModuleCat.ofHom (X := (F ⋙ L_R).obj Q) (Y := (L_A ⋙ F).obj Q)
        (compEquiv Q).symm.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).symm_apply_apply x
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).apply_symm_apply x }
  have hnat : ∀ {Q₁ Q₂ : ModuleCat.{0} A} (g : Q₁ ⟶ Q₂),
      CategoryStruct.comp ((L_A ⋙ F).map g) (compIso Q₂).hom =
        CategoryStruct.comp (compIso Q₁).hom ((F ⋙ L_R).map g) := by
    intro Q₁ Q₂ g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | tmul r z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]
      | tmul m q =>
        change compEquiv Q₂ (r ⊗ₜ[A] (m ⊗ₜ[A] g q)) =
          (LinearMap.lTensor (R ⊗[A] M₀) (LinearMap.baseChange R g.hom))
            (compEquiv Q₁ (r ⊗ₜ[A] (m ⊗ₜ[A] q)))
        rfl
  let P : ProjectiveResolution (ModuleCat.of A N₀) := projectiveResolution (ModuleCat.of A N₀)
  let FP : ProjectiveResolution (F.obj (ModuleCat.of A N₀)) := F.mapProjectiveResolution P
  let iso1 : F.obj (((Tor (ModuleCat.{0} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀)) ≅
      F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{0} A) _ i).obj
        ((L_A.mapHomologicalComplex _).obj P.complex)) :=
    F.mapIso (P.isoLeftDerivedObj L_A i)
  let K := (L_A.mapHomologicalComplex _).obj P.complex
  let iso2 : F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{0} A) _ i).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) :=
    ((K.sc i).mapHomologyIso F).symm
  let cpxIso : (F.mapHomologicalComplex _).obj K ≅
      (L_R.mapHomologicalComplex _).obj FP.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => compIso (P.complex.X n))
      (fun i j _ => (hnat (P.complex.d i j)).symm)
  let iso3 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).mapIso cpxIso
  let iso4 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
        (ModuleCat.of R (R ⊗[A] N₀)) :=
    (FP.isoLeftDerivedObj L_R i).symm
  exact ⟨(iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4).toLinearEquiv⟩

private lemma interMult_congr
    {R : Type u} [CommRing R]
    {M₁ M₂ N₁ N₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (eM : M₁ ≃ₗ[R] M₂) (eN : N₁ ≃ₗ[R] N₂) :
    Module.intersectionMultiplicity R M₁ N₁ = Module.intersectionMultiplicity R M₂ N₂ := by
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  congr 2
  let iso : ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₁)).obj (ModuleCat.of R N₁) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₂)).obj (ModuleCat.of R N₂) :=
    (((Tor (ModuleCat.{u} R) i).mapIso eM.toModuleIso).app _) ≪≫
      (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₂)).mapIso eN.toModuleIso)
  exact congrArg ENat.toNat iso.toLinearEquiv.length_eq

private lemma flat_baseChange_interMult
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  rw [← interMult_congr eM eN]
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  congr 2
  obtain ⟨eTor⟩ := flat_baseChange_tor_iso A R M₀ N₀ i
  rw [← eTor.length_eq, IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]

private lemma flat_baseChange_isFiniteLength_tensor_iff
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    IsFiniteLength R (M ⊗[R] N) ↔ IsFiniteLength A (M₀ ⊗[A] N₀) := by
  let e : R ⊗[A] (M₀ ⊗[A] N₀) ≃ₗ[R] M ⊗[R] N :=
    ((AlgebraTensorModule.assoc A A R R M₀ N₀).symm).trans
      (((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) N₀).symm).trans
        (AlgebraTensorModule.congr eM eN))
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← e.length_eq,
    IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]

private lemma annihilator_baseChange
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ : Type) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀] :
    Module.annihilator R (R ⊗[A] M₀) = (Module.annihilator A M₀).map (algebraMap A R) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := ‹Module.Finite A M₀›
    let φ : A →ₗ[A] (s → M₀) := {
      toFun := fun a i => a • (i : M₀)
      map_add' := fun a b => by ext i; exact add_smul a b (i : M₀)
      map_smul' := fun a b => by ext i; exact mul_smul a b (i : M₀)
    }
    have hker : LinearMap.ker φ = Module.annihilator A M₀ := by
      ext a
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Module.mem_annihilator, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h m
        have hm : m ∈ Submodule.span A (s : Set M₀) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx; exact h ⟨x, hx⟩
        · exact smul_zero a
        · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
        · intro c x _ hx; rw [smul_comm, hx, smul_zero]
      · intro h i; exact h (i : M₀)
    have hexact : Function.Exact (Module.annihilator A M₀).subtype φ := by
      rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
    have hflat := Module.Flat.lTensor_exact (R := A) (M := R) hexact
    intro r hr
    rw [Module.mem_annihilator] at hr
    have hzero : (LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)) = 0 := by
      have hdecomp : ∀ w : R ⊗[A] (s → M₀),
          w = ∑ i : s, (LinearMap.lTensor R (LinearMap.single A (fun _ : s => M₀) i))
            ((LinearMap.lTensor R (LinearMap.proj (R := A) (φ := fun _ : s => M₀) i)) w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ =>
          conv_lhs => rw [hw₁, hw₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp
        | tmul r' v =>
          have hv : v = ∑ i : s, LinearMap.single A (fun _ : s => M₀) i (v i) := by
            ext j; simp [LinearMap.single_apply, Finset.sum_apply]
          calc r' ⊗ₜ[A] v = r' ⊗ₜ[A] (∑ i : s, LinearMap.single A (fun _ : s => M₀) i (v i)) := by
                rw [← hv]
            _ = ∑ i : s, r' ⊗ₜ[A] (LinearMap.single A (fun _ : s => M₀) i (v i)) := by
                rw [TensorProduct.tmul_sum]
            _ = _ := by rfl
      rw [hdecomp ((LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)))]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcomp : (LinearMap.lTensor R (LinearMap.proj (R := A) (φ := fun _ : s => M₀) i))
          ((LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A))) = r ⊗ₜ[A] (i : M₀) := by
        simp [φ]
      rw [hcomp]
      have h2 := hr (1 ⊗ₜ[A] (i : M₀))
      have h3 : r ⊗ₜ[A] (i : M₀) = 0 := by
        simpa [TensorProduct.smul_tmul', mul_one] using h2
      rw [h3, map_zero]
    obtain ⟨z, hz⟩ := (hflat (r ⊗ₜ[A] (1 : A))).mp hzero
    have hrid := congrArg (Algebra.TensorProduct.rid A R R) hz
    have hlhs : Algebra.TensorProduct.rid A R R (r ⊗ₜ[A] (1 : A)) = r := by simp
    rw [hlhs] at hrid
    rw [← hrid]
    clear hz hzero hrid hr
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ hz₁ hz₂
    | tmul r' a =>
      have hval : Algebra.TensorProduct.rid A R R
          ((LinearMap.lTensor R (Module.annihilator A M₀).subtype) (r' ⊗ₜ[A] a)) =
          r' * algebraMap A R a.1 := by
        simp [Algebra.smul_def, mul_comm]
      rw [hval]
      exact Ideal.mul_mem_left _ r' (Ideal.mem_map_of_mem _ a.2)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul r m =>
      change (algebraMap A R a * r) ⊗ₜ[A] m = 0
      rw [← Algebra.smul_def, TensorProduct.smul_tmul,
        Module.mem_annihilator.mp ha m, TensorProduct.tmul_zero]

private lemma supportDim_le_of_flat_local
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (M₀ : Type) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) :
    Module.supportDim A M₀ ≤ Module.supportDim R M := by
  by_cases hsub : Subsingleton M₀
  · rw [Module.supportDim_eq_bot_of_subsingleton]
    exact bot_le
  have hnt₀ : Nontrivial M₀ := not_subsingleton_iff_nontrivial.mp hsub
  have hff : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (TensorProduct.mk A R M₀ 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective M₀
  have hntM : Nontrivial M := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M₀
    exact ⟨⟨eM (1 ⊗ₜ[A] x), eM (1 ⊗ₜ[A] y), fun h => hxy (hinj (eM.injective h))⟩⟩
  have _ : Nonempty (Module.support A M₀) := (Module.nonempty_support_of_nontrivial (R := A) (M := M₀)).to_subtype
  have _ : Nonempty (Module.support R M) := (Module.nonempty_support_of_nontrivial (R := R) (M := M)).to_subtype
  simp only [Module.supportDim, Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  apply iSup_le
  intro l
  let l' : LTSeries (PrimeSpectrum A) := l.map Subtype.val (fun _ _ h => h)
  obtain ⟨Q, hQp, hQlo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := R) l'.last.asIdeal
  obtain ⟨L, hLlen, _, hLmap⟩ := Ideal.exists_ltSeries_of_hasGoingDown l' Q
  have hLmem : ∀ k : Fin (L.length + 1), L k ∈ Module.support R M := by
    intro k
    rw [Module.mem_support_iff_of_finite]
    have hannM : Module.annihilator R M = (Module.annihilator A M₀).map (algebraMap A R) := by
      rw [← annihilator_baseChange A R M₀]
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eM.injective; rw [map_smul, map_zero]; exact h (eM x)
      · intro h y; obtain ⟨x, rfl⟩ := eM.surjective y; rw [← map_smul, h x, map_zero]
    rw [hannM, Ideal.map_le_iff_le_comap]
    have hl'len : l'.length = l.length := rfl
    have hk_lt : k.1 < l'.length + 1 := by omega
    have hk_l : k.1 < l.length + 1 := by omega
    have hidx : k.1 < L.toList.length := by rw [RelSeries.length_toList]; exact k.2
    have hidx' : k.1 < l'.toList.length := by rw [RelSeries.length_toList]; exact hk_lt
    have hcomap : PrimeSpectrum.comap (algebraMap A R) (L k) = l' ⟨k.1, hk_lt⟩ := by
      have h1 : (List.map (PrimeSpectrum.comap (algebraMap A R)) L.toList)[k.1]'(by simpa using hidx) =
          l'.toList[k.1]'hidx' := by simp [hLmap]
      rw [List.getElem_map] at h1
      simpa [RelSeries.toList_getElem] using h1
    have hsupp := (l ⟨k.1, hk_l⟩).2
    rw [Module.mem_support_iff_of_finite] at hsupp
    have heq : (L k).asIdeal.comap (algebraMap A R) = (l ⟨k.1, hk_l⟩).1.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hcomap
    rw [heq]
    exact hsupp
  let L' : LTSeries (Module.support R M) := {
    length := L.length
    toFun := fun k => ⟨L k, hLmem k⟩
    step := fun i => L.step i
  }
  have hlen : L'.length = l.length := hLlen
  calc (l.length : ℕ∞) = (L'.length : ℕ∞) := by rw [hlen]
    _ ≤ ⨆ p : LTSeries (Module.support R M), (p.length : ℕ∞) :=
        le_iSup (fun p : LTSeries (Module.support R M) => (p.length : ℕ∞)) L'

/- Section 2: Countable faithfully flat regular local descent (`Type u` → `Type 0`) -/

private lemma exists_ltSeries_of_krullDim_eq_nat
    {α : Type*} [Preorder α] {n : ℕ} (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ l : LTSeries α, l.length = n := by
  have hne : Nonempty α := by
    by_contra hmt
    rw [not_nonempty_iff] at hmt
    rw [Order.krullDim_eq_bot] at h
    exact WithBot.bot_ne_coe h
  rw [Order.krullDim_eq_iSup_length] at h
  have h' : (⨆ l : LTSeries α, (l.length : ℕ∞)) = (n : ℕ∞) := WithBot.coe_injective h
  by_contra hno
  have hle : ∀ l : LTSeries α, l.length < n := by
    intro l
    have h1 : (l.length : ℕ∞) ≤ (n : ℕ∞) := h' ▸ le_iSup (fun p : LTSeries α => (p.length : ℕ∞)) l
    have h2 : l.length ≤ n := Nat.cast_le.mp h1
    exact lt_of_le_of_ne h2 (fun heq => hno ⟨l, heq⟩)
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact Nat.not_lt_zero _ (hle (RelSeries.singleton _ a))
  | succ m =>
    have hsup : (⨆ l : LTSeries α, (l.length : ℕ∞)) ≤ (m : ℕ∞) := by
      apply iSup_le
      intro l
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hle l))
    rw [h'] at hsup
    have : m + 1 ≤ m := Nat.cast_le.mp hsup
    omega

private lemma countable_subring_closure {R : Type u} [CommRing R] {s : Set R} (hs : s.Countable) :
    (Subring.closure s : Set R).Countable := by
  let step : Set R → Set R := fun t =>
    t ∪ ((fun p : R × R => p.1 + p.2) '' (t ×ˢ t)) ∪
      ((fun p : R × R => p.1 * p.2) '' (t ×ˢ t)) ∪
      ((fun x : R => -x) '' t)
  let L : ℕ → Set R := Nat.rec (s ∪ {0, 1}) (fun _ t => step t)
  have hL_count : ∀ n, (L n).Countable := by
    intro n
    induction n with
    | zero => exact hs.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih =>
      exact ((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union (ih.image _)
  have hL_step : ∀ n, L n ⊆ L (n + 1) := fun n x hx => Or.inl (Or.inl (Or.inl hx))
  have hL_mono : Monotone L := monotone_nat_of_le_succ hL_step
  let U : Set R := ⋃ n : ℕ, L n
  let B : Subring R := {
    carrier := U
    zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
    one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
    add_mem' := fun {a b} ha hb => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
      exact ⟨(a, b), ⟨hL_mono (le_max_left m n) hm, hL_mono (le_max_right m n) hn⟩, rfl⟩
    mul_mem' := fun {a b} ha hb => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ?_)⟩
      exact ⟨(a, b), ⟨hL_mono (le_max_left m n) hm, hL_mono (le_max_right m n) hn⟩, rfl⟩
    neg_mem' := fun {a} ha => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩
  }
  have hsub : (Subring.closure s : Set R) ⊆ U := by
    change Subring.closure s ≤ B
    rw [Subring.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (Set.countable_iUnion hL_count).mono hsub

private lemma baseChange_quotient_span_equiv
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
    (a b : ℕ) (rows₀ : Fin b → (Fin a → A)) :
    Nonempty
      ((R ⊗[A] ((Fin a → A) ⧸ Submodule.span A (Set.range rows₀))) ≃ₗ[R]
        ((Fin a → R) ⧸ Submodule.span R
          (Set.range (fun i : Fin b => fun j : Fin a => algebraMap A R (rows₀ i j))))) := by
  let K₀ : Submodule A (Fin a → A) := Submodule.span A (Set.range rows₀)
  let rowsR : Fin b → (Fin a → R) := fun i j => algebraMap A R (rows₀ i j)
  let KR : Submodule R (Fin a → R) := Submodule.span R (Set.range rowsR)
  let eFin : R ⊗[A] (Fin a → A) ≃ₗ[R] (Fin a → R) :=
    TensorProduct.piScalarRight A R R (Fin a)
  have heFin_tmul : ∀ (r : R) (v : Fin a → A) (j : Fin a),
      eFin (r ⊗ₜ[A] v) j = r * algebraMap A R (v j) := by
    intro r v j
    simp [eFin, Algebra.smul_def, mul_comm]
  let fwdBilin : R →ₗ[R] ((Fin a → A) ⧸ K₀) →ₗ[A] ((Fin a → R) ⧸ KR) := {
    toFun := fun r =>
      K₀.liftQ
        { toFun := fun v => Submodule.Quotient.mk (fun j => r * algebraMap A R (v j))
          map_add' := fun v w => by
            rw [← Submodule.Quotient.mk_add]
            congr 1; ext j; simp [mul_add]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            conv_rhs => rw [← algebraMap_smul R c, ← Submodule.Quotient.mk_smul]
            congr 1; ext j
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            ring }
        (by
          intro v hv
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (fun j => r * algebraMap A R (v j)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨i, rfl⟩
            have h1 : (fun j => r * algebraMap A R (rows₀ i j)) = r • rowsR i := by
              ext j; rfl
            rw [h1]
            exact Submodule.smul_mem KR r (Submodule.subset_span ⟨i, rfl⟩)
          · have h0 : (fun j : Fin a => r * algebraMap A R ((0 : Fin a → A) j)) = 0 := by
              ext j; simp
            rw [h0]; exact KR.zero_mem
          · intro x y _ _ hx hy
            have hadd : (fun j => r * algebraMap A R ((x + y) j)) =
                (fun j => r * algebraMap A R (x j)) + (fun j => r * algebraMap A R (y j)) := by
              ext j; simp [mul_add]
            rw [hadd]; exact KR.add_mem hx hy
          · intro c x _ hx
            have hsm : (fun j => r * algebraMap A R ((c • x) j)) =
                (algebraMap A R c) • (fun j => r * algebraMap A R (x j)) := by
              ext j; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
            rw [hsm]; exact KR.smul_mem _ hx)
    map_add' := fun r₁ r₂ => by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        change Submodule.Quotient.mk (p := KR) (fun j => (r₁ + r₂) * algebraMap A R (v j)) =
          Submodule.Quotient.mk (p := KR) (fun j => r₁ * algebraMap A R (v j)) +
            Submodule.Quotient.mk (p := KR) (fun j => r₂ * algebraMap A R (v j))
        rw [← Submodule.Quotient.mk_add]
        congr 1; ext j; simp only [Pi.add_apply]; ring
    map_smul' := fun r₁ r₂ => by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [RingHom.id_apply, smul_eq_mul]
        change Submodule.Quotient.mk (p := KR) (fun j => (r₁ * r₂) * algebraMap A R (v j)) =
          r₁ • Submodule.Quotient.mk (p := KR) (fun j => r₂ * algebraMap A R (v j))
        rw [← Submodule.Quotient.mk_smul]
        congr 1; ext j; simp [mul_assoc]
  }
  let fwd : R ⊗[A] ((Fin a → A) ⧸ K₀) →ₗ[R] ((Fin a → R) ⧸ KR) :=
    AlgebraTensorModule.lift fwdBilin
  let bwd0 : (Fin a → R) →ₗ[R] R ⊗[A] ((Fin a → A) ⧸ K₀) :=
    (LinearMap.baseChange R K₀.mkQ).comp eFin.symm.toLinearMap
  have hbwd_ker : KR ≤ LinearMap.ker bwd0 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hpre : eFin (1 ⊗ₜ[A] rows₀ i) = rowsR i := by
      ext j; rw [heFin_tmul, one_mul]
    rw [← hpre]
    change (LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (1 ⊗ₜ[A] rows₀ i))) = 0
    rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
    have hzero : K₀.mkQ (rows₀ i) = 0 :=
      (Submodule.Quotient.mk_eq_zero K₀).mpr (Submodule.subset_span ⟨i, rfl⟩)
    rw [hzero, TensorProduct.tmul_zero]
  let bwd : ((Fin a → R) ⧸ KR) →ₗ[R] R ⊗[A] ((Fin a → A) ⧸ K₀) := KR.liftQ bwd0 hbwd_ker
  have hleft : ∀ x, bwd (fwd x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    | tmul r u =>
      induction u using Submodule.Quotient.induction_on with
      | _ v =>
        change bwd0 (fun j => r * algebraMap A R (v j)) = r ⊗ₜ[A] Submodule.Quotient.mk v
        have hpre : eFin (r ⊗ₜ[A] v) = fun j => r * algebraMap A R (v j) := by
          ext j; exact heFin_tmul r v j
        rw [← hpre]
        change (LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (r ⊗ₜ[A] v))) = _
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
        rfl
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ w =>
      have hw : w = eFin (eFin.symm w) := (eFin.apply_symm_apply w).symm
      rw [hw]
      generalize eFin.symm w = z
      induction z using TensorProduct.induction_on with
      | zero => simp [bwd, bwd0]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, Submodule.Quotient.mk_add, map_add, map_add, hz₁, hz₂]
      | tmul r v =>
        change fwd (bwd0 (eFin (r ⊗ₜ[A] v))) = Submodule.Quotient.mk (eFin (r ⊗ₜ[A] v))
        change fwd ((LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (r ⊗ₜ[A] v)))) = _
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
        have h1 : fwd (r ⊗ₜ[A] K₀.mkQ v) =
            Submodule.Quotient.mk (fun j => r * algebraMap A R (v j)) := rfl
        rw [h1]
        congr 1; ext j; exact (heFin_tmul r v j).symm
  exact ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)⟩

private lemma exists_countable_flat_subring
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (S₀ : Set R) (hS₀_count : S₀.Countable) :
    ∃ (R₀ : Subring R), Countable R₀ ∧ S₀ ⊆ (R₀ : Set R) ∧
      IsLocalHom (algebraMap R₀ R) ∧ IsLocalRing R₀ ∧
      Module.Flat R₀ R ∧ IsNoetherianRing R₀ := by
  classical
  let syzGen : ∀ (n : ℕ) (f : Fin n → R), Finset (Fin n → R) := fun n f =>
    let φ : (Fin n → R) →ₗ[R] R := {
      toFun := fun v => ∑ i : Fin n, f i * v i
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    }
    (IsNoetherian.noetherian (LinearMap.ker φ)).choose
  have hsyzGen : ∀ (n : ℕ) (f : Fin n → R),
      Submodule.span R (syzGen n f : Set (Fin n → R)) =
      LinearMap.ker ({
        toFun := fun v : Fin n → R => ∑ i : Fin n, f i * v i
        map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      } : (Fin n → R) →ₗ[R] R) := fun n f =>
    (IsNoetherian.noetherian _).choose_spec
  let stepSet : Subring R → Set R := fun B =>
    (B : Set R) ∪
    Set.range (fun u : { b : B // IsUnit (b : R) } => ((u.2.unit⁻¹ : Rˣ) : R)) ∪
    ⋃ (q : Σ n : ℕ, Fin n → B), ⋃ (v : syzGen q.1 (fun i => (q.2 i : R))),
      Set.range (v.1 : Fin q.1 → R)
  have hstep_count : ∀ B : Subring R, (B : Set R).Countable → (stepSet B).Countable := by
    intro B hB
    have _ : Countable B := hB.to_subtype
    have h1 : (Set.range (fun u : { b : B // IsUnit (b : R) } => ((u.2.unit⁻¹ : Rˣ) : R))).Countable :=
      Set.countable_range _
    have h2 : (⋃ (q : Σ n : ℕ, Fin n → B), ⋃ (v : syzGen q.1 (fun i => (q.2 i : R))),
        Set.range (v.1 : Fin q.1 → R)).Countable := by
      refine Set.countable_iUnion fun q => ?_
      refine Set.countable_iUnion fun v => ?_
      exact Set.countable_range _
    exact (hB.union h1).union h2
  let T : ℕ → Subring R := Nat.rec (Subring.closure S₀) (fun _ B => Subring.closure (stepSet B))
  have hT_count : ∀ k, (SetLike.coe (T k)).Countable := by
    intro k
    induction k with
    | zero => exact countable_subring_closure hS₀_count
    | succ k ih => exact countable_subring_closure (hstep_count (T k) ih)
  have hT_step : ∀ k, T k ≤ T (k + 1) := by
    intro k x hx
    exact Subring.subset_closure (Or.inl (Or.inl (show x ∈ SetLike.coe (T k) from hx)))
  have hT_mono : Monotone T := monotone_nat_of_le_succ hT_step
  let R₀ : Subring R := ⨆ k : ℕ, T k
  have hR₀_mem : ∀ x : R, x ∈ R₀ ↔ ∃ k : ℕ, x ∈ T k := fun x =>
    Subring.mem_iSup_of_directed hT_mono.directed_le
  have hR₀_count : (R₀ : Set R).Countable := by
    have heq : (R₀ : Set R) = ⋃ k : ℕ, SetLike.coe (T k) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, hR₀_mem]
    rw [heq]
    exact Set.countable_iUnion hT_count
  have hcnt : Countable R₀ := hR₀_count.to_subtype
  have hS₀_sub : S₀ ⊆ (R₀ : Set R) := fun x hx =>
    (hR₀_mem x).mpr ⟨0, Subring.subset_closure hx⟩
  have hlocalHom₀ : IsLocalHom (algebraMap R₀ R) := by
    constructor
    intro b hb
    obtain ⟨k, hk⟩ := (hR₀_mem b.1).mp b.2
    have hinv_mem : ((hb.unit⁻¹ : Rˣ) : R) ∈ T (k + 1) :=
      Subring.subset_closure (Or.inl (Or.inr ⟨⟨⟨b.1, hk⟩, hb⟩, rfl⟩))
    have hinvR₀ : ((hb.unit⁻¹ : Rˣ) : R) ∈ R₀ := (hR₀_mem _).mpr ⟨k + 1, hinv_mem⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨((hb.unit⁻¹ : Rˣ) : R), hinvR₀⟩, ?_⟩
    ext
    exact hb.unit.mul_inv
  have hloc₀ : IsLocalRing R₀ := (algebraMap R₀ R).domain_isLocalRing
  have hflat₀ : Module.Flat R₀ R := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hrel
    have hex_k : ∃ k : ℕ, ∀ i : Fin l, (f i : R) ∈ T k := by
      have : ∀ i : Fin l, ∃ k : ℕ, (f i : R) ∈ T k := fun i => (hR₀_mem _).mp (f i).2
      choose fk hfk using this
      refine ⟨Finset.univ.sup fk, fun i => hT_mono (Finset.le_sup (Finset.mem_univ i)) (hfk i)⟩
    obtain ⟨k, hk⟩ := hex_k
    let f_k : Fin l → T k := fun i => ⟨(f i : R), hk i⟩
    let G := syzGen l (fun i => (f_k i : R))
    have hx_mem : x ∈ Submodule.span R (G : Set (Fin l → R)) := by
      rw [hsyzGen l (fun i => (f_k i : R)), LinearMap.mem_ker]
      exact hrel
    rw [Finsupp.mem_span_iff_linearCombination] at hx_mem
    obtain ⟨c, hc⟩ := hx_mem
    let m : ℕ := G.card
    let eG : Fin m ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    have hmem_coord : ∀ (j : Fin m) (i : Fin l), (eG j).1 i ∈ R₀ := fun j i => by
      have h1 : (eG j).1 i ∈ T (k + 1) := by
        apply Subring.subset_closure
        right
        refine Set.mem_iUnion.mpr ⟨⟨l, f_k⟩, ?_⟩
        refine Set.mem_iUnion.mpr ⟨eG j, ?_⟩
        exact ⟨i, rfl⟩
      exact (hR₀_mem _).mpr ⟨k + 1, h1⟩
    refine ⟨m, fun i j => ⟨(eG j).1 i, hmem_coord j i⟩, fun j => c (eG j), ?_, ?_⟩
    · intro i
      have hci := congrFun hc.symm i
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hci
      · rw [hci]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ g : G, c g * g.1 i
            = ∑ j : Fin m, c (eG j) * (eG j).1 i := (Equiv.sum_comp eG (fun g : G => c g * g.1 i)).symm
          _ = ∑ j : Fin m, (⟨(eG j).1 i, hmem_coord j i⟩ : R₀) • c (eG j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              change c (eG j) * (eG j).1 i = (eG j).1 i * c (eG j)
              ring
      · intro _; exact zero_smul R _
    · intro j
      apply Subtype.ext
      have hkerj : (eG j).1 ∈ Submodule.span R (G : Set (Fin l → R)) :=
        Submodule.subset_span (eG j).2
      rw [hsyzGen l (fun i => (f_k i : R)), LinearMap.mem_ker] at hkerj
      simpa [f_k] using hkerj
  have hff₀ : Module.FaithfullyFlat R₀ R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hnoeth₀ : IsNoetherianRing R₀ := by
    rw [IsNoetherianRing, ← monotone_stabilizes_iff_noetherian]
    intro f
    let g : ℕ →o Submodule R R := {
      toFun := fun n => Ideal.map (algebraMap R₀ R) (f n)
      monotone' := fun _ _ h => Ideal.map_mono (f.monotone h)
    }
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) g
    refine ⟨N, fun n hn => ?_⟩
    exact Ideal.map_injective_of_faithfullyFlat (A := R₀) (B := R) (hN n hn)
  exact ⟨R₀, hcnt, hS₀_sub, hlocalHom₀, hloc₀, hflat₀, hnoeth₀⟩

private lemma descent_via_auxiliary_ring
    (A : Type) [CommRing A] [IsRegularLocalRing A]
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hmax_mapA : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (hdimA_eq : ringKrullDim A = ringKrullDim R)
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hfin : IsFiniteLength R (M ⊗[R] N))
    (hdim : Module.supportDim R M + Module.supportDim R N = ringKrullDim R)
    (aM bM aN bN dM dN : ℕ)
    (rowsM₀ : Fin bM → (Fin aM → A)) (rowsN₀ : Fin bN → (Fin aN → A))
    (eM_pres : ((Fin aM → R) ⧸ Submodule.span R
      (Set.range (fun i : Fin bM => fun j : Fin aM => algebraMap A R (rowsM₀ i j)))) ≃ₗ[R] M)
    (eN_pres : ((Fin aN → R) ⧸ Submodule.span R
      (Set.range (fun i : Fin bN => fun j : Fin aN => algebraMap A R (rowsN₀ i j)))) ≃ₗ[R] N)
    (hdimM : Module.supportDim R M = (dM : WithBot ℕ∞))
    (hdimN : Module.supportDim R N = (dN : WithBot ℕ∞))
    (cM : LTSeries (Module.support R M)) (hcM_len : cM.length = dM)
    (cN : LTSeries (Module.support R N)) (hcN_len : cN.length = dN)
    (wM₀ : Fin dM → A)
    (hwM_mem : ∀ i : Fin dM, algebraMap A R (wM₀ i) ∈ (cM ⟨i.1 + 1, by omega⟩).1.asIdeal)
    (hwM_nmem : ∀ i : Fin dM, algebraMap A R (wM₀ i) ∉ (cM ⟨i.1, by omega⟩).1.asIdeal)
    (wN₀ : Fin dN → A)
    (hwN_mem : ∀ i : Fin dN, algebraMap A R (wN₀ i) ∈ (cN ⟨i.1 + 1, by omega⟩).1.asIdeal)
    (hwN_nmem : ∀ i : Fin dN, algebraMap A R (wN₀ i) ∉ (cN ⟨i.1, by omega⟩).1.asIdeal) :
    ∃ (M₀ N₀ : Type) (_ : AddCommGroup M₀) (_ : Module A M₀) (_ : Module.Finite A M₀)
      (_ : AddCommGroup N₀) (_ : Module A N₀) (_ : Module.Finite A N₀),
      IsFiniteLength A (M₀ ⊗[A] N₀) ∧
      Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A ∧
      Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  let M₀ : Type := (Fin aM → A) ⧸ Submodule.span A (Set.range rowsM₀)
  let N₀ : Type := (Fin aN → A) ⧸ Submodule.span A (Set.range rowsN₀)
  obtain ⟨eM₀⟩ := baseChange_quotient_span_equiv A R aM bM rowsM₀
  obtain ⟨eN₀⟩ := baseChange_quotient_span_equiv A R aN bN rowsN₀
  let eM : R ⊗[A] M₀ ≃ₗ[R] M := eM₀.trans eM_pres
  let eN : R ⊗[A] N₀ ≃ₗ[R] N := eN₀.trans eN_pres
  have hdimM₀_ge : (dM : WithBot ℕ∞) ≤ Module.supportDim A M₀ := by
    have hannM : Module.annihilator R M = (Module.annihilator A M₀).map (algebraMap A R) := by
      rw [← annihilator_baseChange A R M₀]
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eM.injective; rw [map_smul, map_zero]; exact h (eM x)
      · intro h y; obtain ⟨x, rfl⟩ := eM.surjective y; rw [← map_smul, h x, map_zero]
    have hmem : ∀ i : Fin (dM + 1),
        PrimeSpectrum.comap (algebraMap A R) (cM ⟨i.1, by omega⟩).1 ∈ Module.support A M₀ := by
      intro i
      rw [Module.mem_support_iff_of_finite]
      have hsup := (cM ⟨i.1, by omega⟩).2
      rw [Module.mem_support_iff_of_finite, hannM, Ideal.map_le_iff_le_comap] at hsup
      exact hsup
    let cM₀ : LTSeries (Module.support A M₀) := {
      length := dM
      toFun := fun i => ⟨PrimeSpectrum.comap (algebraMap A R) (cM ⟨i.1, by omega⟩).1, hmem i⟩
      step := fun i => by
        change (cM ⟨i.1, by omega⟩).1.asIdeal.comap (algebraMap A R) <
          (cM ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cM.monotone (by
          show (⟨i.1, _⟩ : Fin (cM.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have h1 : wM₀ i ∈ (cM ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R) :=
          hwM_mem i
        rw [← heq] at h1
        exact hwM_nmem i h1
    }
    have _ : Nonempty (Module.support A M₀) := ⟨cM₀ 0⟩
    rw [Module.supportDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (Module.support A M₀) => (l.length : ℕ∞)) cM₀)
  have hdimN₀_ge : (dN : WithBot ℕ∞) ≤ Module.supportDim A N₀ := by
    have hannN : Module.annihilator R N = (Module.annihilator A N₀).map (algebraMap A R) := by
      rw [← annihilator_baseChange A R N₀]
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eN.injective; rw [map_smul, map_zero]; exact h (eN x)
      · intro h y; obtain ⟨x, rfl⟩ := eN.surjective y; rw [← map_smul, h x, map_zero]
    have hmem : ∀ i : Fin (dN + 1),
        PrimeSpectrum.comap (algebraMap A R) (cN ⟨i.1, by omega⟩).1 ∈ Module.support A N₀ := by
      intro i
      rw [Module.mem_support_iff_of_finite]
      have hsup := (cN ⟨i.1, by omega⟩).2
      rw [Module.mem_support_iff_of_finite, hannN, Ideal.map_le_iff_le_comap] at hsup
      exact hsup
    let cN₀ : LTSeries (Module.support A N₀) := {
      length := dN
      toFun := fun i => ⟨PrimeSpectrum.comap (algebraMap A R) (cN ⟨i.1, by omega⟩).1, hmem i⟩
      step := fun i => by
        change (cN ⟨i.1, by omega⟩).1.asIdeal.comap (algebraMap A R) <
          (cN ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cN.monotone (by
          show (⟨i.1, _⟩ : Fin (cN.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have h1 : wN₀ i ∈ (cN ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R) :=
          hwN_mem i
        rw [← heq] at h1
        exact hwN_nmem i h1
    }
    have _ : Nonempty (Module.support A N₀) := ⟨cN₀ 0⟩
    rw [Module.supportDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (Module.support A N₀) => (l.length : ℕ∞)) cN₀)
  have hdimM₀_eq : Module.supportDim A M₀ = Module.supportDim R M :=
    le_antisymm (supportDim_le_of_flat_local A R M₀ M eM) (hdimM ▸ hdimM₀_ge)
  have hdimN₀_eq : Module.supportDim A N₀ = Module.supportDim R N :=
    le_antisymm (supportDim_le_of_flat_local A R N₀ N eN) (hdimN ▸ hdimN₀_ge)
  have hfinA : IsFiniteLength A (M₀ ⊗[A] N₀) :=
    (flat_baseChange_isFiniteLength_tensor_iff A R hmax_mapA M₀ N₀ M N eM eN).mp hfin
  have hdimA_sum : Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A := by
    rwa [hdimM₀_eq, hdimN₀_eq, hdimA_eq]
  have hinterA : Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ :=
    flat_baseChange_interMult A R hmax_mapA M₀ N₀ M N eM eN
  exact ⟨M₀, N₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfinA, hdimA_sum, hinterA⟩

private lemma exists_countable_flat_descent
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Nontrivial M] [Nontrivial N]
    (hfin : IsFiniteLength R (M ⊗[R] N))
    (hdim : Module.supportDim R M + Module.supportDim R N = ringKrullDim R) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A)
      (M₀ N₀ : Type) (_ : AddCommGroup M₀) (_ : Module A M₀) (_ : Module.Finite A M₀)
      (_ : AddCommGroup N₀) (_ : Module A N₀) (_ : Module.Finite A N₀),
      IsFiniteLength A (M₀ ⊗[A] N₀) ∧
      Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A ∧
      Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  classical
  -- Step 1: Collect finite seed S₀ in R
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hdimR : ringKrullDim R = (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  obtain ⟨gMax, hgMax_card, hgMax_span⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨cR, hcR_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimR
  have hwR_ex : ∀ i : Fin d, ∃ w : R,
      w ∈ (cR ⟨i.1 + 1, by omega⟩).asIdeal ∧ w ∉ (cR ⟨i.1, by omega⟩).asIdeal := fun i => by
    have hlt : (cR ⟨i.1, by omega⟩).asIdeal < (cR ⟨i.1 + 1, by omega⟩).asIdeal :=
      cR.strictMono (by show (⟨i.1, _⟩ : Fin (cR.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wR hwR_mem hwR_nmem using hwR_ex
  -- Finite presentations of M and N
  obtain ⟨aM, πM, hπM⟩ := Module.Finite.exists_fin' R M
  obtain ⟨sKM, hsKM⟩ := IsNoetherian.noetherian (LinearMap.ker πM)
  let bM : ℕ := sKM.card
  let eKM : Fin bM ≃ sKM := (Fintype.equivFinOfCardEq (Fintype.card_coe sKM)).symm
  let rowsM : Fin bM → (Fin aM → R) := fun i => (eKM i).1
  have hrowsM_span : Submodule.span R (Set.range rowsM) = LinearMap.ker πM := by
    rw [← hsKM]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, rowsM]
    constructor
    · rintro ⟨i, rfl⟩; exact (eKM i).2
    · intro hx; exact ⟨eKM.symm ⟨x, hx⟩, by simp⟩
  let eM_pres : ((Fin aM → R) ⧸ Submodule.span R (Set.range rowsM)) ≃ₗ[R] M :=
    (Submodule.quotEquivOfEq _ _ hrowsM_span).trans (LinearMap.quotKerEquivOfSurjective πM hπM)
  obtain ⟨aN, πN, hπN⟩ := Module.Finite.exists_fin' R N
  obtain ⟨sKN, hsKN⟩ := IsNoetherian.noetherian (LinearMap.ker πN)
  let bN : ℕ := sKN.card
  let eKN : Fin bN ≃ sKN := (Fintype.equivFinOfCardEq (Fintype.card_coe sKN)).symm
  let rowsN : Fin bN → (Fin aN → R) := fun i => (eKN i).1
  have hrowsN_span : Submodule.span R (Set.range rowsN) = LinearMap.ker πN := by
    rw [← hsKN]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, rowsN]
    constructor
    · rintro ⟨i, rfl⟩; exact (eKN i).2
    · intro hx; exact ⟨eKN.symm ⟨x, hx⟩, by simp⟩
  let eN_pres : ((Fin aN → R) ⧸ Submodule.span R (Set.range rowsN)) ≃ₗ[R] N :=
    (Submodule.quotEquivOfEq _ _ hrowsN_span).trans (LinearMap.quotKerEquivOfSurjective πN hπN)
  -- Support dimensions dM, dN and witnessing prime chains
  have hdM_ne_bot : Module.supportDim R M ≠ ⊥ :=
    Module.supportDim_ne_bot_of_nontrivial R M
  have hdN_ne_bot : Module.supportDim R N ≠ ⊥ :=
    Module.supportDim_ne_bot_of_nontrivial R N
  have hdM_le : Module.supportDim R M ≤ (d : WithBot ℕ∞) := by
    rw [← hdimR]; exact Module.supportDim_le_ringKrullDim R M
  have hdN_le : Module.supportDim R N ≤ (d : WithBot ℕ∞) := by
    rw [← hdimR]; exact Module.supportDim_le_ringKrullDim R N
  obtain ⟨eMdim, heMdim⟩ := WithBot.ne_bot_iff_exists.mp hdM_ne_bot
  obtain ⟨eNdim, heNdim⟩ := WithBot.ne_bot_iff_exists.mp hdN_ne_bot
  have heM_lt_top : eMdim ≠ ⊤ := by
    intro htop
    rw [← heMdim, htop] at hdM_le
    exact ENat.natCast_ne_top d (top_unique (WithBot.coe_le_coe.mp hdM_le))
  have heN_lt_top : eNdim ≠ ⊤ := by
    intro htop
    rw [← heNdim, htop] at hdN_le
    exact ENat.natCast_ne_top d (top_unique (WithBot.coe_le_coe.mp hdN_le))
  obtain ⟨dM, hdM_eq⟩ := Option.ne_none_iff_exists'.mp heM_lt_top
  obtain ⟨dN, hdN_eq⟩ := Option.ne_none_iff_exists'.mp heN_lt_top
  have hdimM : Module.supportDim R M = (dM : WithBot ℕ∞) := by
    rw [← heMdim]; exact congrArg WithBot.some hdM_eq
  have hdimN : Module.supportDim R N = (dN : WithBot ℕ∞) := by
    rw [← heNdim]; exact congrArg WithBot.some hdN_eq
  obtain ⟨cM, hcM_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimM
  obtain ⟨cN, hcN_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimN
  have hwM_ex : ∀ i : Fin dM, ∃ w : R,
      w ∈ (cM ⟨i.1 + 1, by omega⟩).1.asIdeal ∧ w ∉ (cM ⟨i.1, by omega⟩).1.asIdeal := fun i => by
    have hlt : (cM ⟨i.1, by omega⟩).1.asIdeal < (cM ⟨i.1 + 1, by omega⟩).1.asIdeal :=
      cM.strictMono (by show (⟨i.1, _⟩ : Fin (cM.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wM hwM_mem hwM_nmem using hwM_ex
  have hwN_ex : ∀ i : Fin dN, ∃ w : R,
      w ∈ (cN ⟨i.1 + 1, by omega⟩).1.asIdeal ∧ w ∉ (cN ⟨i.1, by omega⟩).1.asIdeal := fun i => by
    have hlt : (cN ⟨i.1, by omega⟩).1.asIdeal < (cN ⟨i.1 + 1, by omega⟩).1.asIdeal :=
      cN.strictMono (by show (⟨i.1, _⟩ : Fin (cN.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wN hwN_mem hwN_nmem using hwN_ex
  -- Finite seed S₀
  let S₀ : Set R :=
    (gMax : Set R) ∪ Set.range wR ∪ Set.range wM ∪ Set.range wN ∪
    Set.range (fun p : Fin bM × Fin aM => rowsM p.1 p.2) ∪
    Set.range (fun p : Fin bN × Fin aN => rowsN p.1 p.2)
  have hS₀_count : S₀.Countable :=
    (((((gMax.countable_toSet.union (Set.countable_range wR)).union
      (Set.countable_range wM)).union (Set.countable_range wN)).union
      (Set.countable_range _)).union (Set.countable_range _))
  -- Step 2: Obtain auxiliary countable flat local Noetherian subring R₀
  obtain ⟨R₀, _, hS₀_sub, hlocalHom₀, _, hflat₀, hnoeth₀⟩ :=
    exists_countable_flat_subring R S₀ hS₀_count
  have hff₀ : Module.FaithfullyFlat R₀ R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  -- Step 3: Maximal ideal and regular local ring properties of R₀
  have hgMax_in_R₀ : ∀ x ∈ gMax, x ∈ R₀ := fun x hx =>
    hS₀_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  let gMax₀ : Finset R₀ := gMax.attach.image (fun x => ⟨x.1, hgMax_in_R₀ x.1 x.2⟩)
  have hgMax₀_card : gMax₀.card ≤ d := by
    change gMax₀.card ≤ (maximalIdeal R).spanFinrank
    rw [← hgMax_card]
    exact Finset.card_image_le.trans (by simp)
  have hgMax₀_sub : (gMax₀ : Set R₀) ⊆ (maximalIdeal R₀ : Set R₀) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    have hym : y ∈ maximalIdeal R := by rw [← hgMax_span]; exact Ideal.subset_span hy
    show (⟨y, hgMax_in_R₀ y hy⟩ : R₀) ∈ maximalIdeal R₀
    rw [← IsLocalRing.maximalIdeal_comap (algebraMap R₀ R)]
    exact hym
  have hmax_map : (maximalIdeal R₀).map (algebraMap R₀ R) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (IsLocalRing.maximalIdeal_comap (algebraMap R₀ R)).symm
    · rw [← hgMax_span, Ideal.span_le]
      intro y hy
      have hy0 : (⟨y, hgMax_in_R₀ y hy⟩ : R₀) ∈ maximalIdeal R₀ :=
        hgMax₀_sub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
      exact Ideal.mem_map_of_mem (algebraMap R₀ R) hy0
  have hmax₀_span : Ideal.span (gMax₀ : Set R₀) = maximalIdeal R₀ := by
    apply Ideal.map_injective_of_faithfullyFlat (A := R₀) (B := R)
    rw [hmax_map, Ideal.map_span, ← hgMax_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨⟨z, hz⟩, _, rfl⟩ := hx
      exact hz
    · intro hy
      exact ⟨⟨y, hgMax_in_R₀ y hy⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  have hspan_le : (maximalIdeal R₀).spanFinrank ≤ d := by
    rw [← hmax₀_span]
    calc (Ideal.span (gMax₀ : Set R₀)).spanFinrank ≤ (gMax₀ : Set R₀).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite gMax₀.finite_toSet
      _ = gMax₀.card := Set.ncard_coe_finset gMax₀
      _ ≤ d := hgMax₀_card
  have hdim₀_ge : (d : WithBot ℕ∞) ≤ ringKrullDim R₀ := by
    let cR₀ : LTSeries (PrimeSpectrum R₀) := {
      length := d
      toFun := fun i => PrimeSpectrum.comap (algebraMap R₀ R) (cR ⟨i.1, by omega⟩)
      step := fun i => by
        change (cR ⟨i.1, by omega⟩).asIdeal.comap (algebraMap R₀ R) <
          (cR ⟨i.1 + 1, by omega⟩).asIdeal.comap (algebraMap R₀ R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cR.monotone (by
          show (⟨i.1, _⟩ : Fin (cR.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have hw_in : wR i ∈ R₀ :=
          hS₀_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
        have h1 : (⟨wR i, hw_in⟩ : R₀) ∈ (cR ⟨i.1 + 1, by omega⟩).asIdeal.comap (algebraMap R₀ R) :=
          hwR_mem i
        rw [← heq] at h1
        exact hwR_nmem i h1
    }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (PrimeSpectrum R₀) => (l.length : ℕ∞)) cR₀)
  have hdim₀_le : ringKrullDim R₀ ≤ ((maximalIdeal R₀).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal R₀
  have hreg₀ : IsRegularLocalRing R₀ :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R := R₀)
      ((WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspan_le)).trans hdim₀_ge)
  have hdim₀_eq : ringKrullDim R₀ = (d : WithBot ℕ∞) :=
    le_antisymm (hdim₀_le.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspan_le))) hdim₀_ge
  -- Step 4: Transfer R₀ to Type 0 via Shrink.{0} and delegate to auxiliary helper
  let A : Type := Shrink.{0} R₀
  let eA : A ≃+* R₀ := Shrink.ringEquiv.{0} R₀
  let _ : Algebra A R := (R₀.subtype.comp eA.toRingHom).toAlgebra
  have hregA : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv eA.symm
  have hlocalA : IsLocalHom (algebraMap A R) := by
    constructor
    intro a ha
    have h1 : IsUnit (eA a) := hlocalHom₀.map_nonunit (eA a) ha
    have h2 : IsUnit (eA.symm (eA a)) := h1.map eA.symm.toRingHom
    rwa [eA.symm_apply_apply] at h2
  have hflatA : Module.Flat A R := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hrel
    have hrel₀ : ∑ i : Fin l, (eA (f i)) • x i = 0 := hrel
    obtain ⟨k, a, y, hxy, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel₀
    refine ⟨k, fun i j => eA.symm (a i j), y, fun i => ?_, fun j => ?_⟩
    · have h1 : ∀ j, algebraMap A R (eA.symm (a i j)) = algebraMap R₀ R (a i j) := fun j => by
        change (eA (eA.symm (a i j)) : R) = (a i j : R); simp
      simpa [Algebra.smul_def, h1] using hxy i
    · apply eA.injective
      simpa [map_sum, map_mul] using hfa j
  have hmax_mapA : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R := by
    have heq : (maximalIdeal A).map eA.toRingHom = maximalIdeal R₀ :=
      IsLocalRing.map_ringEquiv_maximalIdeal eA
    change (maximalIdeal A).map (R₀.subtype.comp eA.toRingHom) = maximalIdeal R
    rw [← Ideal.map_map, heq]
    exact hmax_map
  have hdimA_eq : ringKrullDim A = ringKrullDim R := by
    rw [ringKrullDim_eq_of_ringEquiv eA, hdim₀_eq, hdimR]
  have hrowsM_in : ∀ (i : Fin bM) (j : Fin aM), rowsM i j ∈ R₀ := fun i j =>
    hS₀_sub (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have hrowsN_in : ∀ (i : Fin bN) (j : Fin aN), rowsN i j ∈ R₀ := fun i j =>
    hS₀_sub (Or.inr ⟨(i, j), rfl⟩)
  let rowsM₀ : Fin bM → (Fin aM → A) := fun i j => eA.symm ⟨rowsM i j, hrowsM_in i j⟩
  let rowsN₀ : Fin bN → (Fin aN → A) := fun i j => eA.symm ⟨rowsN i j, hrowsN_in i j⟩
  have hrowsM_eq : (fun i : Fin bM => fun j : Fin aM => algebraMap A R (rowsM₀ i j)) = rowsM := by
    ext i j; change (eA (eA.symm ⟨rowsM i j, hrowsM_in i j⟩) : R) = rowsM i j; simp
  have hrowsN_eq : (fun i : Fin bN => fun j : Fin aN => algebraMap A R (rowsN₀ i j)) = rowsN := by
    ext i j; change (eA (eA.symm ⟨rowsN i j, hrowsN_in i j⟩) : R) = rowsN i j; simp
  let wM₀ : Fin dM → A := fun i =>
    eA.symm ⟨wM i, hS₀_sub (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))⟩
  let wN₀ : Fin dN → A := fun i =>
    eA.symm ⟨wN i, hS₀_sub (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))⟩
  have hwM_eq : ∀ i, algebraMap A R (wM₀ i) = wM i := fun i => by
    change (eA (eA.symm ⟨wM i, _⟩) : R) = wM i; simp
  have hwN_eq : ∀ i, algebraMap A R (wN₀ i) = wN i := fun i => by
    change (eA (eA.symm ⟨wN i, _⟩) : R) = wN i; simp
  obtain ⟨M₀, N₀, _, _, _, _, _, _, hfinA, hdimA_sum, hinterA⟩ :=
    descent_via_auxiliary_ring A R hmax_mapA hdimA_eq M N hfin hdim aM bM aN bN dM dN
      rowsM₀ rowsN₀
      ((Submodule.quotEquivOfEq _ _ (by rw [hrowsM_eq])).trans eM_pres)
      ((Submodule.quotEquivOfEq _ _ (by rw [hrowsN_eq])).trans eN_pres)
      hdimM hdimN cM hcM_len cN hcN_len
      wM₀ (fun i => by rw [hwM_eq]; exact hwM_mem i) (fun i => by rw [hwM_eq]; exact hwM_nmem i)
      wN₀ (fun i => by rw [hwN_eq]; exact hwN_mem i) (fun i => by rw [hwN_eq]; exact hwN_nmem i)
  exact ⟨A, inferInstance, hregA, M₀, N₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfinA, hdimA_sum, hinterA⟩


end


variable {R : Type} [CommRing R]

/-- Additivity on exact sequences supported on one of the two cycles. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
    (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) →
    ∀ (b : Bool) (N A B C : Type)
      [AddCommGroup N] [Module R N] [Module.Finite R N]
      [AddCommGroup A] [Module R A] [Module.Finite R A]
      [AddCommGroup B] [Module R B] [Module.Finite R B]
      [AddCommGroup C] [Module R C] [Module.Finite R C],
    (∀ x ∈ Q, ∀ m : N, x • m = 0) → (∀ x ∈ P, ∀ m : B, x • m = 0) →
    ∀ (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Function.Injective f → Function.Exact f g → Function.Surjective g →
      (if b then Module.intersectionMultiplicity R N B
        else Module.intersectionMultiplicity R B N) = (if b then Module.intersectionMultiplicity R N A
        else Module.intersectionMultiplicity R A N) + (if b then Module.intersectionMultiplicity R N C
        else Module.intersectionMultiplicity R C N)

/-- A module supported on a proper closed subset contributes zero. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
    (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) →
    ∀ (b : Bool) (N C : Type)
      [AddCommGroup N] [Module R N] [Module.Finite R N]
      [AddCommGroup C] [Module R C] [Module.Finite R C],
    (∀ x ∈ Q, ∀ m : N, x • m = 0) → (∀ x ∈ P, ∀ m : C, x • m = 0) → (∃ x ∉ P, ∀ c : C, x • c = 0) →
    (if b then Module.intersectionMultiplicity R N C
        else Module.intersectionMultiplicity R C N) = 0

/-- Find simultaneous approximations with each odd length below a
fixed fraction of the degree-zero length. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
    (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) →
    ∃ (M N : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
      (_ : AddCommGroup N) (_ : Module R N) (_ : Module.Finite R N) (d : ℕ),
      let a : ℕ → ℤ := fun i =>
        (Module.length R (((Tor (ModuleCat R) i).obj (ModuleCat.of R M)).obj
          (ModuleCat.of R N))).toNat
      ((∀ x ∈ P, ∀ m : M, x • m = 0) ∧ ∃ (r : ℕ) (f : (Fin r → R ⧸ P) →ₗ[R] M),
        0 < r ∧ Function.Injective f ∧ ∃ x ∉ P, ∀ m : M, x • m ∈ LinearMap.range f) ∧
      ((∀ x ∈ Q, ∀ m : N, x • m = 0) ∧ ∃ (r : ℕ) (f : (Fin r → R ⧸ Q) →ₗ[R] N),
        0 < r ∧ Function.Injective f ∧ ∃ x ∉ Q, ∀ m : N, x • m ∈ LinearMap.range f) ∧
      0 < d ∧ 0 < a 0 ∧
      (∀ i, d < i → a i = 0) ∧
      ∀ i ≤ d, Odd i → (d : ℤ) * a i < a 0

/-- The top dimensional terms of two prime filtrations, with repetitions. -/
def H4 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (M N : Type)
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N],
    IsFiniteLength A (M ⊗[A] N) →
    Module.supportDim A M + Module.supportDim A N = ringKrullDim A →
    ∃ (k : ℕ) (P Q : Fin (k + 1) → Ideal A),
      (∀ i, (P i).IsPrime ∧ (Q i).IsPrime ∧
        IsFiniteLength A ((A ⧸ P i) ⊗[A] (A ⧸ Q i)) ∧
        ringKrullDim (A ⧸ P i) + ringKrullDim (A ⧸ Q i) = ringKrullDim A) ∧
      Module.intersectionMultiplicity A M N =
        ∑ i, Module.intersectionMultiplicity A (A ⧸ P i) (A ⧸ Q i)

lemma bound (a : ℕ → ℤ) (d : ℕ) (hd : 0 < d) (ha : ∀ i, 0 ≤ a i)
    (h0 : 0 < a 0) (ht : ∀ i, d < i → a i = 0)
    (ho : ∀ i ≤ d, Odd i → (d : ℤ) * a i < a 0) :
    0 < ∑ᶠ i, (-1 : ℤ) ^ i * a i := by
  have hs : Function.support (fun i => (-1 : ℤ) ^ i * a i) ⊆
      ↑(Finset.range (d + 1)) := by
    intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! h
    exact hi (by rw [ht i (by omega), mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_range_succ']
  have h : ∑ _i ∈ Finset.range d, -a 0 <
      ∑ i ∈ Finset.range d, (d : ℤ) * ((-1 : ℤ) ^ (i + 1) * a (i + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne') ?_
    intro i hi
    rcases Nat.even_or_odd (i + 1) with he | he
    · rw [he.neg_one_pow, one_mul]
      exact lt_of_lt_of_le (neg_lt_zero.mpr h0) (mul_nonneg (by positivity) (ha _))
    · rw [he.neg_one_pow, neg_one_mul, mul_neg]
      exact neg_lt_neg (ho _ (Finset.mem_range.mp hi) he)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [pow_zero, one_mul]
  exact neg_lt_iff_pos_add.mp (lt_of_mul_lt_mul_left h (by positivity))

private lemma quotientKilled (P : Ideal R) : (∀ x ∈ P, ∀ m : (R ⧸ P), x • m = 0) := by
  intro x hx m
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    zero_mul]

variable [IsRegularLocalRing R] {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]

private lemma transfer (add : H1) (van : H2) (meet :
    (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R))
    (b : Bool) (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hm : ((∀ x ∈ P, ∀ m : M, x • m = 0) ∧ ∃ (r : ℕ) (f : (Fin r → R ⧸ P) →ₗ[R] M),
        0 < r ∧ Function.Injective f ∧ ∃ x ∉ P, ∀ m : M, x • m ∈ LinearMap.range f))
    (hn : (∀ x ∈ Q, ∀ m : N, x • m = 0))
    (hp : 0 < (if b then Module.intersectionMultiplicity R N M
        else Module.intersectionMultiplicity R M N)) :
    0 < (if b then Module.intersectionMultiplicity R N (R ⧸ P)
        else Module.intersectionMultiplicity R (R ⧸ P) N) := by
  obtain ⟨kill, r, f, hr, hf, x, hx, hxf⟩ := hm
  let S := LinearMap.range f
  have hc : (∀ x ∈ P, ∀ m : (M ⧸ S), x • m = 0) := by
    intro y hy c
    obtain ⟨m, rfl⟩ := S.mkQ_surjective c
    rw [← map_smul, kill y hy, map_zero]
  have hz := van R P Q meet b N (M ⧸ S) hn hc ⟨x, hx, by
    intro c
    obtain ⟨m, rfl⟩ := S.mkQ_surjective c
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hxf m)⟩
  have eq := add R P Q meet b N _ _ _ hn kill f S.mkQ hf
    (by intro m; exact Submodule.Quotient.mk_eq_zero S) S.mkQ_surjective
  rw [eq, hz, add_zero] at hp
  by_contra! h
  suffices ∀ n : ℕ, 0 < n → (if b then Module.intersectionMultiplicity R N (Fin n → R ⧸ P)
        else Module.intersectionMultiplicity R (Fin n → R ⧸ P) N) ≤ 0 from
    (this r hr).not_gt hp
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    let e := Fin.consLinearEquiv R (n := n) (fun _ => R ⧸ P)
    let i := e.toLinearMap.comp (LinearMap.inl R (R ⧸ P) (Fin n → R ⧸ P))
    let p := (LinearMap.snd R (R ⧸ P) (Fin n → R ⧸ P)).comp e.symm.toLinearMap
    have ex : Function.Exact i p := by
      intro y
      obtain ⟨⟨z, w⟩, rfl⟩ := e.surjective y
      simp [p, i, Set.mem_range, eq_comm]
    have hk : (∀ x ∈ P, ∀ m : (Fin (n + 1) → R ⧸ P), x • m = 0) := by
      intro y hy z
      funext j
      exact quotientKilled P y hy (z j)
    rw [add R P Q meet b N _ _ _ hn hk i p (e.injective.comp LinearMap.inl_injective)
      ex ((@LinearMap.snd_surjective R (R ⧸ P) (Fin n → R ⧸ P) _ _ _ _ _).comp e.symm.surjective)]
    apply add_nonpos h
    by_cases hpos : 0 < n
    · exact ih hpos
    have hzero : n = 0 := by omega
    subst n
    exact le_of_eq (van R P Q meet b N _ hn
      (fun _ _ _ => Subsingleton.elim _ _)
      ⟨1, Ideal.IsPrime.one_notMem inferInstance, fun _ => Subsingleton.elim _ _⟩)

private lemma smallPrime (add : H1) (van : H2) (approx : H3)
    (hf : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)))
    (hd : ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) :
    0 < Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) := by
  have meet :
    (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) := ⟨hf, hd⟩
  obtain ⟨M, N, _, _, _, _, _, _, d, hm, hn, hpos, h0, ht, ho⟩ := approx R P Q meet
  have hp : 0 < Module.intersectionMultiplicity R M N :=
    bound (fun i => ((Module.length R (((Tor (ModuleCat R) i).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R N))).toNat : ℤ)) d hpos (fun _ => Int.natCast_nonneg _) h0 ht ho
  have rev :
    (IsFiniteLength R ((R ⧸ Q) ⊗[R] (R ⧸ P)) ∧
    ringKrullDim (R ⧸ Q) + ringKrullDim (R ⧸ P) = ringKrullDim R) := by
    refine ⟨?_, (add_comm _ _).trans hd⟩
    rw [← Module.length_ne_top_iff, (TensorProduct.comm R (R ⧸ Q) (R ⧸ P)).length_eq]
    exact Module.length_ne_top_iff.mpr hf
  exact transfer add van rev true N (R ⧸ P) hn (quotientKilled P)
    (transfer add van meet false M N hm hn.1 hp)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @SerreMultiplicityConjectures.intersectionMultiplicity_pos_quotient := by
  intro add van approx cycles R _ _ P Q _ _ hf hd
  rw [← Module.supportDim_quotient_eq_ringKrullDim P,
    ← Module.supportDim_quotient_eq_ringKrullDim Q] at hd
  obtain ⟨A, _, _, M, N, _, _, _, _, _, _, hfin, hdim, heq⟩ :=
    exists_countable_flat_descent R (R ⧸ P) (R ⧸ Q) hf hd
  obtain ⟨k, I, J, hIJ, hsum⟩ := cycles A M N hfin hdim
  rw [heq, hsum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  obtain ⟨hi, hj, hlen, hdim'⟩ := hIJ i
  exact smallPrime add van approx hlen hdim'

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_quotient_R1
