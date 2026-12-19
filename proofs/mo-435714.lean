import OMAStatements.S_mo_435714
import Mathlib

open CategoryTheory CategoryTheory.Abelian

namespace OMA.P_mo_435714

universe u

variable {R : Type u} [Ring R]

private theorem simple_quotient_bound (M : ModuleCat.{u} R)
    (hM : ∀ N : ModuleCat.{u} R, Module.Finite R N →
      ∃ k : ℕ, ∀ i : ℕ, k ≤ i → Subsingleton (Ext M N i))
    {X : Type u} [AddCommGroup X] [Module R X] (hX : IsFiniteLength R X) :
    ∃ k : ℕ, ∀ N : ModuleCat.{u} R, IsSimpleModule R N →
      (∃ f : X →ₗ[R] N, Function.Surjective f) →
      ∀ i : ℕ, k ≤ i → ∀ e : Ext M N i, e = 0 := by
  classical
  induction hX with
  | @of_subsingleton X _ _ hX =>
    refine ⟨0, ?_⟩
    rintro N hN ⟨f, hf⟩
    letI : IsSimpleModule R N := hN
    exact ((not_subsingleton_iff_nontrivial.mpr (IsSimpleModule.nontrivial R N))
      hf.subsingleton).elim
  | @of_simple_quotient X _ _ K hK hX ih =>
    obtain ⟨k₁, h₁⟩ := ih
    obtain ⟨k₂, h₂⟩ := hM (ModuleCat.of R (X ⧸ K)) inferInstance
    refine ⟨max k₁ k₂, ?_⟩
    rintro N hN ⟨f, hf⟩ i hi e
    letI : IsSimpleModule R N := hN
    by_cases hs : Function.Surjective (f.comp K.subtype)
    · exact h₁ N hN ⟨_, hs⟩ i ((le_max_left k₁ k₂).trans hi) e
    have hzero : f.comp K.subtype = 0 := by
      apply LinearMap.range_eq_bot.mp
      exact (eq_bot_or_eq_top _).resolve_right (fun h => hs (LinearMap.range_eq_top.mp h))
    have hker : K ≤ LinearMap.ker f := by
      intro x hx
      change f x = 0
      exact DFunLike.congr_fun hzero (⟨x, hx⟩ : K)
    let g : X ⧸ K →ₗ[R] N := K.liftQ f hker
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨K.mkQ x, by simp only [g, Submodule.mkQ_apply, Submodule.liftQ_apply]⟩
    have hg' : g ≠ 0 := by
      intro h
      letI : Nontrivial N := IsSimpleModule.nontrivial R N
      obtain ⟨y, hy⟩ := exists_ne (0 : N)
      obtain ⟨x, hx⟩ := hg y
      exact hy (hx.symm.trans (by simp [h]))
    let iso : ModuleCat.of R (X ⧸ K) ≅ N :=
      (LinearEquiv.ofBijective g (g.bijective_or_eq_zero.resolve_right hg')).toModuleIso
    have hvanish := h₂ i ((le_max_right k₁ k₂).trans hi)
    have he : e.comp (Ext.mk₀ iso.inv) (add_zero i) = 0 := hvanish.elim _ _
    calc
      e = (e.comp (Ext.mk₀ iso.inv) (add_zero i)).comp (Ext.mk₀ iso.hom) (add_zero i) := by
        rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, iso.inv_hom_id,
          Ext.comp_mk₀_id]
      _ = 0 := by rw [he, Ext.zero_comp]

private theorem finite_length_ext_zero (M : ModuleCat.{u} R) (i : ℕ)
    (hSimple : ∀ N : ModuleCat.{u} R, IsSimpleModule R N → ∀ e : Ext M N i, e = 0)
    {X : Type u} [AddCommGroup X] [Module R X] (hX : IsFiniteLength R X) :
    ∀ e : Ext M (ModuleCat.of R X) i, e = 0 := by
  classical
  induction hX with
  | @of_subsingleton X _ _ hX =>
    intro e
    have hId : 𝟙 (ModuleCat.of R X) = 0 :=
      (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
    calc
      e = e.comp (Ext.mk₀ (𝟙 (ModuleCat.of R X))) (add_zero i) := (Ext.comp_mk₀_id e).symm
      _ = 0 := by rw [hId, Ext.mk₀_zero, Ext.comp_zero]
  | @of_simple_quotient X _ _ K hK hX ih =>
    intro e
    let S := ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ (by ext x; simp)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S (fun x => by
      change K.mkQ x = 0 ↔ ∃ y : K, (y : X) = x
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩)
      K.injective_subtype K.mkQ_surjective
    have he : e.comp (Ext.mk₀ S.g) (add_zero i) = 0 := hSimple _ hK _
    obtain ⟨e', he'⟩ := Ext.covariant_sequence_exact₂ M hS e he
    rw [← he', ih e', Ext.zero_comp]

private theorem projective_dimension_of_ext_zero [IsNoetherianRing R] (n : ℕ)
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hM : ∀ N : ModuleCat.{u} R, Module.Finite R N →
      ∀ e : Ext M N (n + 1), e = 0) : HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    letI : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R (Fin k → R)))
    have hClass : (Ext.mk₀ (𝟙 M)).comp hS.extClass (rfl : 0 + 1 = 1) = 0 :=
      hM S.X₁ (inferInstanceAs (Module.Finite R (LinearMap.ker f))) _
    obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ M hS (Ext.mk₀ (𝟙 M)) rfl hClass
    have hSection : Ext.homEquiv₀ s ≫ S.g = 𝟙 M := by
      apply Ext.homEquiv₀.symm.injective
      change Ext.mk₀ (Ext.homEquiv₀ s ≫ S.g) = Ext.mk₀ (𝟙 M)
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
      exact hs
    haveI : Projective M :=
      (show Retract M S.X₂ from ⟨Ext.homEquiv₀ s, S.g, hSection⟩).projective
    infer_instance
  | succ n ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    letI : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R (Fin k → R)))
    letI : Module.Finite R S.X₁ := inferInstanceAs (Module.Finite R (LinearMap.ker f))
    apply (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr
    apply ih S.X₁
    intro N hN e
    have hz : hS.extClass.comp e (add_comm 1 (n + 1)) = 0 := hM N hN _
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS N e (add_comm 1 (n + 1)) hz
    rw [x.eq_zero_of_projective, Ext.comp_zero] at hx
    exact hx.symm

end OMA.P_mo_435714

open OMA.P_mo_435714

theorem OMA.solution : type_of% @OMA.S_mo_435714.main := by
  intro R _ _ M hFinite hM
  letI : Module.Finite R M := hFinite
  obtain ⟨k, hk⟩ := simple_quotient_bound M hM
    ((isArtinianRing_iff_isFiniteLength (R := R)).mp inferInstance)
  refine ⟨k, projective_dimension_of_ext_zero k M ?_⟩
  intro N hN
  have hLength : IsFiniteLength R N := ((IsArtinianRing.tfae R N).out 0 3).mp hN
  apply finite_length_ext_zero M (k + 1) _ hLength
  intro Y hY
  letI : IsSimpleModule R Y := hY
  letI : Nontrivial Y := IsSimpleModule.nontrivial R Y
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  exact hk Y hY ⟨_, IsSimpleModule.toSpanSingleton_surjective R hy⟩ (k + 1) (Nat.le_succ k)
