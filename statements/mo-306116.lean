import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_306116

abbrev R4 := Fin 4 → ℝ

/-- The standard symplectic 2-form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
noncomputable def stdSympForm : R4 [⋀^Fin 2]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      { toFun := fun v => (v 0 0 * v 1 1 - v 0 1 * v 1 0) + (v 0 2 * v 1 3 - v 0 3 * v 1 2)
        map_update_add' := fun v i x y => by
          fin_cases i <;> simp [Function.update] <;> ring
        map_update_smul' := fun v i c x => by
          fin_cases i <;> simp [Function.update] <;> ring
        cont := by
          fun_prop }
    map_eq_zero_of_eq' := fun v i j hv hij => by
      fin_cases i <;> fin_cases j <;> simp_all <;> ring }

/-- In a real graded vector space with differential `d` and bilinear product `wedge`,
the subspace `Ω_ω^k = {α ∈ Ω^k | α ∧ ω is exact}`. -/
def omegaSubmodule {Ω : ℕ → Type*} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (ω : Ω 2) (k : ℕ) : Submodule ℝ (Ω k) where
  carrier := {α | ∃ β : Ω (k + 1), wedge α ω = d (k + 1) β}
  add_mem' := by
    rintro α₁ α₂ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
    exact ⟨β₁ + β₂, by simp [map_add, h₁, h₂]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c α ⟨β, h⟩
    exact ⟨c • β, by simp [map_smul, h]⟩

/-- Cocycles `Z_ω^k = Ω_ω^k ∩ ker(d_k)` of the subcomplex `Ω_ω^•`. -/
def omegaCocycles {Ω : ℕ → Type*} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (ω : Ω 2) (k : ℕ) : Submodule ℝ (Ω k) :=
  omegaSubmodule d wedge ω k ⊓ LinearMap.ker (d k)

/-- Coboundaries `B_ω^{k+1} = d_k(Ω_ω^k)` of the subcomplex `Ω_ω^•`. -/
def omegaCoboundaries {Ω : ℕ → Type*} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (ω : Ω 2) (k : ℕ) : Submodule ℝ (Ω (k + 1)) :=
  Submodule.map (d k) (omegaSubmodule d wedge ω k)

/-- The cohomology `H_ω^{k+1} = Z_ω^{k+1} / (B_ω^{k+1} ∩ Z_ω^{k+1})`. -/
abbrev omegaCohomology {Ω : ℕ → Type*} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (ω : Ω 2) (k : ℕ) : Type _ :=
  omegaCocycles d wedge ω (k + 1) ⧸
    (omegaCoboundaries d wedge ω k).comap (omegaCocycles d wedge ω (k + 1)).subtype

/-- Standard cohomology `H^{k+1} = ker(d_{k+1}) / (im(d_k) ∩ ker(d_{k+1}))`. -/
abbrev stdCohomology {Ω : ℕ → Type*} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1)) (k : ℕ) : Type _ :=
  LinearMap.ker (d (k + 1)) ⧸
    (LinearMap.range (d k)).comap (LinearMap.ker (d (k + 1))).subtype

/-- Smooth real-valued functions on `ℝ⁴` as an `ℝ`-submodule of `R4 → ℝ`. -/
def smoothFunR4 : Submodule ℝ (R4 → ℝ) where
  carrier := {f | ContDiff ℝ ⊤ f}
  add_mem' := fun {f g} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) => hf.add hg
  zero_mem' := show ContDiff ℝ ⊤ (fun _ : R4 => (0 : ℝ)) from contDiff_const
  smul_mem' := fun c {f} (hf : ContDiff ℝ ⊤ f) => hf.const_smul c

/-- Constant smooth functions on `ℝ⁴`. -/
def constSmoothFunR4 : Submodule ℝ smoothFunR4 where
  carrier := {f | ∀ x y : R4, f.1 x = f.1 y}
  add_mem' hf hg x y := by simp [hf x y, hg x y]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x y := by simp [hf x y]

/-- Degree-0 forms in `Ω_{ω_std}^0(ℝ⁴)`: smooth functions `g` on `ℝ⁴` such that
`g · ω_std` is the exterior derivative of a smooth 1-form on `ℝ⁴`. -/
def omega0R4 : Submodule ℝ smoothFunR4 where
  carrier := {g | ∃ β : R4 → R4 [⋀^Fin 1]→L[ℝ] ℝ,
    ContDiff ℝ ⊤ β ∧ extDeriv β = fun x => g.1 x • stdSympForm}
  add_mem' := by
    rintro g₁ g₂ ⟨β₁, hβ₁, heq₁⟩ ⟨β₂, hβ₂, heq₂⟩
    refine ⟨β₁ + β₂, hβ₁.add hβ₂, ?_⟩
    funext x
    rw [extDeriv_add (hβ₁.differentiable (by simp) x) (hβ₂.differentiable (by simp) x)]
    have h1 := congr_fun heq₁ x
    have h2 := congr_fun heq₂ x
    simp [h1, h2, add_smul]
  zero_mem' := ⟨0, contDiff_const, by
    funext x
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]⟩
  smul_mem' := by
    rintro c g ⟨β, hβ, heq⟩
    refine ⟨c • β, hβ.const_smul c, ?_⟩
    funext x
    rw [← extDerivWithin_univ, extDerivWithin_smul c β uniqueDiffWithinAt_univ, extDerivWithin_univ]
    have h := congr_fun heq x
    simp [h, mul_smul]

theorem main :
    (∀ {Ω : ℕ → Type} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
      (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
      (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
      (_hd2 : ∀ k (α : Ω k), d (k + 1) (d k α) = 0)
      (_hleib : ∀ p q (α : Ω p) (β : Ω q),
        d (p + q) (wedge α β) =
          (cast (congrArg Ω (by omega)) (wedge (d p α) β)) +
          ((-1 : ℝ) ^ p) • (wedge α (d q β)))
      (ω : Ω 2) (_hω : d 2 ω = 0) (k : ℕ),
      (∀ α ∈ omegaSubmodule d wedge ω k, d k α ∈ omegaSubmodule d wedge ω (k + 1)) ∧
      ∃ (ι : (Ω k ⧸ (LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k)) →ₗ[ℝ]
              omegaCohomology d wedge ω k)
        (π : omegaCohomology d wedge ω k →ₗ[ℝ] stdCohomology d k),
        Function.Injective ι ∧
        LinearMap.range ι = LinearMap.ker π ∧
        (∀ α : omegaCocycles d wedge ω (k + 1),
          π (Submodule.Quotient.mk α) = Submodule.Quotient.mk ⟨α.1, α.2.2⟩) ∧
        (∀ c : stdCohomology d k, c ∈ LinearMap.range π ↔
          ∀ α : LinearMap.ker (d (k + 1)), Submodule.Quotient.mk α = c →
            ∃ β : Ω (k + 2), wedge α.1 ω = d (k + 2) β)) ∧
    ((∀ g ∈ omega0R4, ∀ x y : R4, g.1 x = g.1 y) ∧
      ¬ Module.Finite ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4))) := by
  sorry

end OMA.S_mo_306116
