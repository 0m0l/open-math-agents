import OMAStatements.S_mo_177677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177677.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F G V _ _ _ _ _ ρ m hschur
    dsimp only
    let homG : Submodule F (V →ₗ[F] (Fin m → V)) :=
      { carrier := {f | ∀ g v i, f (ρ g v) i = ρ g (f v i)}
        add_mem' := fun ha hb g v i ↦ by simp [ha g v i, hb g v i]
        zero_mem' := fun _ _ _ ↦ by simp
        smul_mem' := fun c _ ha g v i ↦ by simp [ha g v i] }
    have hcoeff : ∀ (f : homG) (i : Fin m), ∃ c : F, (LinearMap.proj i).comp f.1 = c • LinearMap.id :=
      fun f i ↦ hschur ((LinearMap.proj i).comp f.1) (fun g v ↦ f.2 g v i)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let e : (Fin m → F) ≃ₗ[F] homG :=
      { toFun := fun c ↦ ⟨{
            toFun := fun v i ↦ c i • v
            map_add' := fun v w ↦ by funext i; simp [smul_add]
            map_smul' := fun r v ↦ by funext i; simp [smul_comm (c i) r v] },
          fun g v i ↦ by change c i • ρ g v = ρ g (c i • v); rw [map_smul]⟩
        invFun := fun f i ↦ (hcoeff f i).choose
        left_inv := fun c ↦ by
          funext i
          have hsp := (hcoeff ⟨{
              toFun := fun v j ↦ c j • v
              map_add' := fun v w ↦ by funext j; simp [smul_add]
              map_smul' := fun r v ↦ by funext j; simp [smul_comm (c j) r v] },
            fun g v j ↦ by change c j • ρ g v = ρ g (c j • v); rw [map_smul]⟩ i).choose_spec
          have hv := congrArg (fun f : V →ₗ[F] V ↦ f v₀) hsp
          change c i • v₀ = ((hcoeff _ i).choose : F) • v₀ at hv
          exact (smul_left_injective F hv₀ hv).symm
        right_inv := fun f ↦ by
          apply Subtype.ext; ext v i
          have hsp := (hcoeff f i).choose_spec
          have hv := congrArg (fun h : V →ₗ[F] V ↦ h v) hsp
          exact hv.symm
        map_add' := fun c₁ c₂ ↦ by
          apply Subtype.ext; ext v i
          change (c₁ i + c₂ i) • v = c₁ i • v + c₂ i • v; exact add_smul _ _ _
        map_smul' := fun r c ↦ by
          apply Subtype.ext; ext v i
          change (r * c i) • v = r • (c i • v); exact mul_smul _ _ _ }
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · intro F V W _ _ _ _ _ _ _ S
    calc Module.finrank F S
        ≤ Module.finrank F (V →ₗ[F] W) := Submodule.finrank_le S
      _ = Module.finrank F V * Module.finrank F W := Module.finrank_linearMap F F V W
  · intro G _ _ χ₁ χ₂
    by_cases heq : χ₁ = χ₂
    · subst heq
      rw [if_pos rfl]
      have h1 : ∀ g : G, (χ₁ g : ℂ) * (χ₁ g : ℂ)⁻¹ = 1 := fun g ↦
        mul_inv_cancel₀ (Units.ne_zero (χ₁ g))
      simp [h1]
    · rw [if_neg heq]
      obtain ⟨h, hh⟩ : ∃ h : G, χ₁ h ≠ χ₂ h := by
        by_contra hall; push Not at hall
        exact heq (MonoidHom.ext hall)
      let c : ℂ := (χ₁ h : ℂ) * (χ₂ h : ℂ)⁻¹
      have hcne : c ≠ 1 := by
        intro hc1
        have h' : (χ₁ h : ℂ) = (χ₂ h : ℂ) := by
          have := mul_inv_eq_one₀ (Units.ne_zero (χ₂ h)) |>.mp hc1
          exact this
        exact hh (Units.ext h')
      let S : ℂ := ∑ g : G, (χ₁ g : ℂ) * (χ₂ g : ℂ)⁻¹
      have hshift : c * S = S := by
        dsimp only [S, c]
        rw [Finset.mul_sum]
        have hbij : ∑ g : G, (χ₁ h : ℂ) * (χ₂ h : ℂ)⁻¹ * ((χ₁ g : ℂ) * (χ₂ g : ℂ)⁻¹) =
            ∑ g : G, (χ₁ (h * g) : ℂ) * (χ₂ (h * g) : ℂ)⁻¹ := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_inv]
          ring
        rw [hbij]
        exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G ↦ (χ₁ g : ℂ) * (χ₂ g : ℂ)⁻¹)
      have hzero : (c - 1) * S = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcne)
