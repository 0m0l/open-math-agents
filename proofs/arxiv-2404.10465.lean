import OMAStatements.S_arxiv_2404_10465
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2404_10465

variable {Obj : Type} {Hom : Obj → Obj → Type}
    {SmObj : Type} {SmHom : SmObj → SmObj → Type}
    {CH : Obj → Type} [∀ X, AddCommGroup (CH X)] [∀ X, Module ℚ (CH X)]
    {CHSm : SmObj → Type} [∀ V, CommRing (CHSm V)] [∀ V, Algebra ℚ (CHSm V)]
    (D : ChowAJData Obj Hom SmObj SmHom CH CHSm)

/-- The correspondence attached to a span `V ← Z → W` preserves `AJ`. -/
lemma span_mem {Z V W : SmObj} (f : SmHom Z V) (g : SmHom Z W) (v : CHSm V)
    (hv : v ∈ D.AJ V) :
    (D.toCH W).symm (D.push (D.incHom g) (D.toCH Z (D.pullSm f v))) ∈ D.AJ W := by
  have h := D.corr_mem_AJ ((D.toCH _).symm
    (D.push (D.incHom (D.prodMkSm f g)) (D.toCH Z 1))) v hv
  rw [← D.proj_formula, one_mul, LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply,
    ← D.push_comp, D.push_incHom_comp, D.snd_prodMk, ← RingHom.comp_apply,
    ← D.pullSm_comp, D.fst_prodMk] at h
  exact h

lemma le_aux {X : Obj} {V₁ V₂ : SmObj} {r₁ : Hom (D.inc V₁) X} {r₂ : Hom (D.inc V₂) X}
    (h₁ : D.IsRes V₁ r₁) (h₂ : D.IsRes V₂ r₂) : CHAJ D V₁ r₁ ≤ CHAJ D V₂ r₂ := by
  obtain ⟨Z, f₁, f₂, hf₁, -, hc⟩ := D.res_dom h₁ h₂
  rintro _ ⟨v, hv, rfl⟩
  have hd : (D.deg f₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (D.deg_pos f₁ hf₁).ne'
  have hp := D.proj_formula f₁ 1 v
  rw [one_mul, D.push_one_deg f₁ hf₁, smul_mul_assoc, one_mul,
    LinearEquiv.symm_apply_eq, map_smul] at hp
  have hr : D.push r₁ (D.push (D.incHom f₁) (D.toCH Z (D.pullSm f₁ v))) =
      D.push r₂ (D.push (D.incHom f₂) (D.toCH Z (D.pullSm f₁ v))) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← D.push_comp, ← D.push_comp, hc]
  rw [hp, map_smul] at hr
  refine ⟨(D.deg f₁ : ℚ)⁻¹ • _, (D.AJ V₂).smul_mem _ (span_mem D f₁ f₂ v hv), ?_⟩
  rw [map_smul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← hr, inv_smul_smul₀ hd]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_10465.main := by
  intro Obj Hom SmObj SmHom CH _ _ CHSm _ _ D X V₁ V₂ r₁ r₂ h₁ h₂
  exact le_antisymm (OMA_Helpers.le_aux D h₁ h₂) (OMA_Helpers.le_aux D h₂ h₁)
