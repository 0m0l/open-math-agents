import OMAStatements.S_mo_394246
import Mathlib

namespace OMA_H_S
open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup OMA.S_mo_394246
open scoped Manifold ModularForm MatrixGroups

variable {N : ℕ} [NeZero N] {k : ℤ}

noncomputable def tr (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) (γ : SL(2, ℤ)) :
    ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k where
  toFun := (f : ℍ → ℂ) ∣[k] γ
  slash_action_eq' := by
    rintro _ ⟨δ, hδ, rfl⟩
    change ((f : ℍ → ℂ) ∣[k] γ) ∣[k] δ = (f : ℍ → ℂ) ∣[k] γ
    have h1 : γ * δ * γ⁻¹ ∈ Gamma N := (Gamma_normal N).conj_mem δ hδ γ
    have h2 : (f : ℍ → ℂ) ∣[k] (γ * δ * γ⁻¹) = f :=
      SlashInvariantFormClass.slash_action_eq f _ ⟨_, h1, rfl⟩
    rw [← SlashAction.slash_mul]
    conv_rhs => rw [← h2]
    rw [← SlashAction.slash_mul]
    congr 1
    group
  holo' := (ModularForm.translate f (γ : GL (Fin 2) ℝ)).holo'
  bdd_at_cusps' := by
    intro c hc
    have hc' : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    have hγ : IsCusp ((γ : GL (Fin 2) ℝ) • c) 𝒮ℒ := by
      have := hc'.smul (γ : GL (Fin 2) ℝ)
      rwa [Subgroup.conjAct_pointwise_smul_eq_self] at this
      exact Subgroup.le_normalizer ⟨γ, rfl⟩
    have h3 : IsCusp ((γ : GL (Fin 2) ℝ) • c) (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hγ
    exact OnePoint.IsBoundedAt.smul_iff.mp (f.bdd_at_cusps' h3)

lemma inv_eq (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) (δ : SL(2, ℤ))
    (hδ : δ ∈ Gamma N) : (f : ℍ → ℂ) ∣[k] δ = f :=
  SlashInvariantFormClass.slash_action_eq f _ ⟨_, hδ, rfl⟩

lemma dep (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) (a b : SL(2, ℤ))
    (h : (QuotientGroup.mk a : SL(2, ℤ) ⧸ Gamma N) = QuotientGroup.mk b) :
    gammaSlashForm f a = gammaSlashForm f b := by
  have h1 := QuotientGroup.eq.mp h
  have h2 := (Gamma_normal N).conj_mem _ h1 a
  have h3 : b * a⁻¹ ∈ Gamma N := by
    have : a * (a⁻¹ * b) * a⁻¹ = b * a⁻¹ := by group
    rwa [this] at h2
  unfold gammaSlashForm
  have : b = (b * a⁻¹) * a := by group
  conv_rhs => rw [this, SlashAction.slash_mul, inv_eq f _ h3]

lemma sl_slash_smul (c : ℂ) (F : ℍ → ℂ) (γ : SL(2, ℤ)) : (c • F) ∣[k] γ = c • (F ∣[k] γ) :=
  ModularForm.SL_smul_slash k γ F c

lemma csum {ι : Type*} (s : Finset ι)
    (g : ι → ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) :
    ((∑ i ∈ s, g i : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) : ℍ → ℂ)
      = ∑ i ∈ s, (g i : ℍ → ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ModularForm.coe_add, ih]

end OMA_H_S

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup OMA.S_mo_394246 OMA_H_S
open scoped Manifold ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_394246.main := by
  intro N _ k
  letI : (Gamma N).Normal := Gamma_normal N
  letI : Fintype (SL(2, ℤ) ⧸ Gamma N) := Fintype.ofFinite _
  refine ⟨inferInstance, Gamma_normal N, fun f => ?_⟩
  have out : ∀ γ : SL(2, ℤ), gammaSlashForm f (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Gamma N).out
      = gammaSlashForm f γ := fun γ => dep f _ _ (QuotientGroup.out_eq' _)
  have act : ∀ (h : SL(2, ℤ) ⧸ Gamma N) (γ : SL(2, ℤ)),
      gammaSlashForm f h.out ∣[k] γ = gammaSlashForm f (h * QuotientGroup.mk γ).out := by
    intro h γ
    have : h * QuotientGroup.mk γ = QuotientGroup.mk (h.out * γ) := by
      rw [QuotientGroup.mk_mul]; congr 1; exact (QuotientGroup.out_eq' h).symm
    rw [this, out]
    unfold gammaSlashForm
    rw [SlashAction.slash_mul]
  have trans : ∀ (χ : (SL(2, ℤ) ⧸ Gamma N) →* ℂˣ) (γ : SL(2, ℤ)),
      charProj χ f ∣[k] γ = (χ (QuotientGroup.mk γ) : ℂ) • charProj χ f := by
    intro χ γ
    unfold charProj
    rw [sl_slash_smul, smul_comm]
    congr 1
    rw [SlashAction.sum_slash, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk γ)) _ _ (fun h => ?_)
    rw [sl_slash_smul, act, Equiv.coe_mulRight, smul_smul]
    congr 1
    rw [map_mul, mul_inv, Units.val_mul, mul_left_comm, Units.mul_inv, mul_one]
  have form : ∀ (χ : (SL(2, ℤ) ⧸ Gamma N) →* ℂˣ),
      ∃ g : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k, (g : ℍ → ℂ) = charProj χ f := by
    intro χ
    refine ⟨((Nat.card (SL(2, ℤ) ⧸ Gamma N) : ℂ)⁻¹) •
      ∑ h : SL(2, ℤ) ⧸ Gamma N, (((χ h)⁻¹ : ℂˣ) : ℂ) • tr f h.out, ?_⟩
    unfold charProj
    rw [ModularForm.IsGLPos.coe_smul, csum]
    rfl
  refine ⟨fun γ => ⟨tr f γ, rfl⟩, fun a b h => dep f a b h, fun γ τ => congrFun (out γ) τ,
    fun h => ⟨(tr f h.out).holo', ?_⟩, fun γ h τ => congrFun (act h γ) τ, ?_,
    fun χ => ⟨form χ, trans χ⟩, ?_⟩
  · have := (tr f h.out).bdd_at_cusps' (c := OnePoint.infty)
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
        (isCusp_SL2Z_iff.mpr ⟨OnePoint.infty, by simp⟩))
    exact OnePoint.isBoundedAt_infty_iff.mp this
  · obtain ⟨g, hg⟩ := form 1
    refine ⟨{ toFun := charProj 1 f, slash_action_eq' := ?_, holo' := hg ▸ g.holo', bdd_at_cusps' := ?_ }, rfl⟩
    · rintro _ ⟨γ, rfl⟩
      change charProj 1 f ∣[k] γ = charProj 1 f
      rw [trans]; simp
    · intro c hc
      have := g.bdd_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc)
      change c.IsBoundedAt (charProj 1 f) k
      rw [← hg]; exact this
  · intro χ₁ χ₂ g₁ g₂ h2 h1
    have key : charProj χ₁ g₂ = ((Nat.card (SL(2, ℤ) ⧸ Gamma N) : ℂ)⁻¹ *
        ∑ h : SL(2, ℤ) ⧸ Gamma N, (((χ₁ h)⁻¹ : ℂˣ) : ℂ) * (χ₂ h : ℂ)) • charProj χ₂ f := by
      conv_lhs => unfold charProj
      rw [mul_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [mul_smul]
      congr 1
      unfold gammaSlashForm
      rw [h2, trans, QuotientGroup.out_eq']
    constructor
    · rintro rfl
      rw [h1, key]
      have : ∀ h : SL(2, ℤ) ⧸ Gamma N, (((χ₁ h)⁻¹ : ℂˣ) : ℂ) * (χ₁ h : ℂ) = 1 := fun h =>
        Units.inv_mul _
      rw [Finset.sum_congr rfl (fun h _ => this h)]
      simp [Nat.card_eq_fintype_card]
    · intro hne
      rw [h1, key]
      have : ∑ h : SL(2, ℤ) ⧸ Gamma N, (((χ₁ h)⁻¹ : ℂˣ) : ℂ) * (χ₂ h : ℂ) = 0 := by
        let ψ : (SL(2, ℤ) ⧸ Gamma N) →* ℂ := (Units.coeHom ℂ).comp (χ₁⁻¹ * χ₂)
        have hψ : ψ ≠ 1 := by
          intro hc
          apply hne
          refine MonoidHom.ext fun h => ?_
          have := DFunLike.congr_fun hc h
          simp [ψ] at this
          exact Units.ext ((inv_mul_eq_one₀ (Units.ne_zero _)).mp this)
        have := sum_hom_units_eq_zero ψ hψ
        simpa [ψ] using this
      rw [this]; simp
