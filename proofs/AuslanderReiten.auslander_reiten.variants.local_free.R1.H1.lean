import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_local_free_R1
import Mathlib

/-!
# Finite-window freeness detection

Degree one against the residue field detects freeness via the dual of
the reduced first presentation. Shift one degree along a finite free
presentation for the induction, then split the last presentation using
ring-Ext in degree one. At n=0 the ring-Ext window is empty.
Adapted from Yuta-Sakagami's local_free residue-field development.
-/
namespace LocalFreeResidueField

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing

universe u

theorem projective_iff_extClass_eq_zero {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂] :
    Module.Projective R S.X₃ ↔ hS.extClass = 0 := by
  constructor
  · intro h
    let : Projective S.X₃ := S.X₃.projective_of_categoryTheory_projective
    exact Ext.eq_zero_of_projective hS.extClass
  · intro h
    obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃))
      (zero_add 1) (by simp [h])
    -- Exactness lifts the identity of M to a section of P → M.
    have section_id : CategoryStruct.comp (Ext.homEquiv₀ s) S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hs
    let retract : Retract S.X₃ S.X₂ := ⟨Ext.homEquiv₀ s, S.g, section_id⟩
    let : Projective S.X₃ := retract.projective
    exact S.X₃.projective_of_module_projective

theorem subsingleton_ext_fin_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Subsingleton (Ext T.X₃ N 1) ↔ ∀ f : T.X₁ ⟶ N, ∃ g : T.X₂ ⟶ N, CategoryStruct.comp T.f g = f := by
  constructor
  · intro h f
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ f) (add_zero 1)
      (Subsingleton.elim _ _)
    refine ⟨Ext.homEquiv₀ v, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_zero 1)
    obtain ⟨g, hg⟩ := h (Ext.homEquiv₀ v)
    have hv : v = (Ext.mk₀ T.f).comp (Ext.mk₀ g) (add_zero 0) := by
      rw [Ext.mk₀_comp_mk₀, hg, Ext.mk₀_homEquiv₀_apply]
    rw [hv]
    exact hT.extClass_comp_assoc _

theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 (n + 1))
      (Subsingleton.elim _ _)
    rw [Ext.eq_zero_of_projective v, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_comm 1 (n + 1))
    rw [Subsingleton.elim v 0, Ext.comp_zero]

theorem projective_of_projective_kernel {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    [Module.Finite R (LinearMap.ker f)] (hp : Module.Projective R (LinearMap.ker f))
    (hR : Subsingleton (Ext M (ModuleCat.of R R) 1)) : Module.Projective R M := by
  let K := ModuleCat.of R (LinearMap.ker f)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R K
  have hF := LinearMap.shortExact_shortComplexKer hf
  have hG := LinearMap.shortExact_shortComplexKer hg
  have hz := (projective_iff_extClass_eq_zero hG).1 hp
  let := subsingleton_ext_fin_power M hR m
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ M hG hF.extClass rfl (by rw [hz, Ext.comp_zero])
  apply (projective_iff_extClass_eq_zero hF).2
  rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem free_of_ext_one_residueField (M : ModuleCat.{u} R) [Module.Finite R M]
    (h : Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) 1)) : Module.Free R M := by
  let k := ResidueField R
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  let j := (LinearMap.ker f).subtype
  apply Module.free_of_lTensor_residueField_injective j f hf (LinearMap.exact_subtype_ker_map f)
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply (Module.forall_dual_apply_eq_zero_iff k x).mp
  intro φ
  let ψ := (LinearMap.liftBaseChangeEquiv k).symm φ
  obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R k)
    (LinearMap.shortExact_shortComplexKer hf)).1 h (ModuleCat.ofHom ψ)
  have hψ : g.hom.comp j = ψ := congrArg (fun a => a.hom) hg
  have hφ : (g.hom.liftBaseChange k).comp (j.baseChange k) = φ := by
    apply (LinearMap.liftBaseChangeEquiv k).symm.injective
    ext y
    simpa [LinearMap.liftBaseChangeEquiv_symm_apply, ψ] using DFunLike.congr_fun hψ y
  rw [← hφ, LinearMap.comp_apply, show j.baseChange k x = 0 from hx, map_zero]

theorem free_of_finite_ext_window (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (hMR : ∀ i, 0 < i → i ≤ n → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hk : Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) : Module.Free R M := by
  induction n generalizing M with
  | zero => exact free_of_ext_one_residueField M hk
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := ModuleCat.of R (LinearMap.ker f)
    have hS := LinearMap.shortExact_shortComplexKer hf
    have hKR (i : ℕ) (hi : 0 < i) (bound : i ≤ n) : Subsingleton (Ext K (ModuleCat.of R R) i) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (ext_succ_iff_kernel _ hS t).1 (hMR _ (by omega) (by omega))
    let : Module.Free R K := ih K hKR ((ext_succ_iff_kernel _ hS n).1 hk)
    let : Module.Projective R M :=
      projective_of_projective_kernel M f hf (inferInstanceAs (Module.Projective R K)) (hMR 1 (by decide) (by omega))
    exact Module.free_of_flat_of_isLocalRing

end LocalFreeResidueField

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1.H1 := by
  intro A _ _ _ M _ n er gap
  exact LocalFreeResidueField.free_of_finite_ext_window M n er gap
