import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

namespace OMA.S_mo_491004

def upperHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.im}

noncomputable def moebius (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))

def SameOrbit (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (z w : upperHalfPlane) : Prop :=
  ∃ γ ∈ Γ, moebius γ z.1 = w.1

noncomputable def ramificationIndex (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (z : ℂ) : ℕ :=
  Nat.card {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // γ ∈ Γ ∧ moebius γ z = z} / 2

def IsModularFunctionFor (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f upperHalfPlane ∧
    (∀ z ∈ upperHalfPlane, meromorphicOrderAt f z ≠ ⊤) ∧
    (∀ γ ∈ Γ, ∀ z ∈ upperHalfPlane,
      Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => f (moebius γ w)) f) ∧
    ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
        ‖f (moebius σ z)‖ ≤ Real.exp (2 * Real.pi * (m : ℝ) * z.im)

def HasNoCuspZerosOrPoles (f : ℂ → ℂ) : Prop :=
  ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun z : ℂ => f (moebius σ z))
        (Filter.comap Complex.im Filter.atTop) (nhds c)

def HasTripleDegreeZeroDivisor (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f : ℂ → ℂ) : Prop :=
  ∃ D : Quot (SameOrbit Γ) →₀ ℤ,
    (D.sum fun _ m => m) = 0 ∧
      ∀ z : upperHalfPlane,
        meromorphicOrderAt f z.1 =
          (((3 : ℤ) * (ramificationIndex Γ z.1 : ℤ) * D (Quot.mk (SameOrbit Γ) z) : ℤ) :
            WithTop ℤ)

theorem main :
    ∀ p : ℕ, p.Prime → p ≠ 3 →
      ∀ f : ℂ → ℂ,
        IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f →
        HasNoCuspZerosOrPoles f →
        HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f →
          ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
            CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
              IsModularFunctionFor Γ h ∧
              ∀ z ∈ upperHalfPlane,
                Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => (h w) ^ 3) f := by
  sorry

end OMA.S_mo_491004
