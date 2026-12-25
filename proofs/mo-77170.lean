import OMAStatements.S_mo_77170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77170.main := by
  have hcomp_zero : ∀ {R D : Type} [CommRing R] [AddCommGroup D] [Module R D]
      (φ γ : D →ₗ[R] D), φ.comp γ = γ.comp φ →
      ((γ - LinearMap.id).comp (LinearMap.fst R D D) -
        (φ - LinearMap.id).comp (LinearMap.snd R D D)).comp
        ((φ - LinearMap.id).prod (γ - LinearMap.id)) = 0 := by
    intro R D _ _ _ φ γ hcomm
    ext x
    have hcx : φ (γ x) = γ (φ x) := congrArg (fun f : D →ₗ[R] D ↦ f x) hcomm
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_sub]
    change γ (φ x) - φ x - (γ x - x) - (φ (γ x) - γ x - (φ x - x)) = 0
    rw [hcx]; abel
  refine ⟨?_, ?_⟩
  · intro R D _ _ _ φ γ hcomm
    dsimp only
    have hc := hcomp_zero φ γ hcomm
    refine ⟨hc, fun y ⟨x, hx⟩ ↦ ?_, fun x ↦ ?_⟩
    · subst hx
      exact congrArg (fun f : D →ₗ[R] D ↦ f x) hc
    · simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.sub_apply, LinearMap.id_apply, Prod.mk_eq_zero, sub_eq_zero]
  · intro F D _ _ _ _ φ γ hcomm
    dsimp only
    let d₀ : D →ₗ[F] D × D := (φ - LinearMap.id).prod (γ - LinearMap.id)
    let d₁ : D × D →ₗ[F] D :=
      (γ - LinearMap.id).comp (LinearMap.fst F D D) -
        (φ - LinearMap.id).comp (LinearMap.snd F D D)
    have hle : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
      rintro y ⟨x, rfl⟩
      exact congrArg (fun f : D →ₗ[F] D ↦ f x) (hcomp_zero φ γ hcomm)
    have hr0 := LinearMap.finrank_range_add_finrank_ker d₀
    have hr1 := LinearMap.finrank_range_add_finrank_ker d₁
    have hq1 := Submodule.finrank_quotient_add_finrank ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype)
    have hcomap_eq : Module.finrank F ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) =
        Module.finrank F (LinearMap.range d₀) := by
      let e : ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) ≃ₗ[F] LinearMap.range d₀ :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.finrank_eq
    have hq2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d₁)
    have hprod : Module.finrank F (D × D) = Module.finrank F D + Module.finrank F D :=
      Module.finrank_prod
    rw [hcomap_eq] at hq1
    change (Module.finrank F (LinearMap.ker d₀) : ℤ) -
      (Module.finrank F (LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) : ℤ) +
      (Module.finrank F (D ⧸ LinearMap.range d₁) : ℤ) = 0
    omega
