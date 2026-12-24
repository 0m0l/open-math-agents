import Mathlib

/-!
Finite adelic realization with the archimedean argument fixed.
Conventions of Dimitrov, Ann. Sci. ENS 38 (2005), Def. 1.3 and §1.10:
inverse central character on functions, inverse translations for cosets K r.
We work on the whole space with prescribed central character. Holomorphy,
cuspidality and the attached Galois representation are unnecessary for S.
-/
namespace OMA.S_mo_173668
open NumberField IsDedekindDomain Matrix.GeneralLinearGroup

namespace HilbertS
variable (F : Type) [Field F] [NumberField F]
abbrev Place := HeightOneSpectrum (𝓞 F)
abbrev AF := FiniteAdeleRing (𝓞 F) F
abbrev G := Matrix.GeneralLinearGroup (Fin 2) (AF F)
variable {F}

/-- Finite idelic absolute value, with valuation exponent minus the order. -/
noncomputable def modulus (a : (AF F)ˣ) : ℂ :=
  ∏ᶠ v : Place F, (Ideal.absNorm v.asIdeal : ℂ) ^
    (WithZero.log (Valued.v ((a : AF F) v)) : ℤ)

/-- A uniformizer at q, with identity elsewhere. -/
noncomputable def AtPrime (q : Place F) (a : (AF F)ˣ) : Prop :=
  Valued.v ((a : AF F) q) = WithZero.exp (-1 : ℤ) ∧
  ∀ v : Place F, v ≠ q → (a : AF F) v = 1

/-- Representatives for the distinct cosets K r in K x K. -/
noncomputable def Represents (K : Subgroup (G F)) (x : G F) (D : Finset (G F)) : Prop :=
  (∀ y, (∃ u ∈ K, ∃ v ∈ K, y = u * x * v) ↔ ∃ r ∈ D, ∃ u ∈ K, y = u * r) ∧
  ∀ r ∈ D, ∀ s ∈ D, ∀ u ∈ K, r = u * s → r = s

noncomputable def hecke (D : Finset (G F)) (f : G F → ℂ) (g : G F) : ℂ :=
  ∑ r ∈ D, f (g * r⁻¹)

end HilbertS

open HilbertS

/-- Write k₀ = max k. The determinant weights (k₀ - k τ)/2 + d
give common central exponent w₀ = k₀ + 2*d - 2. The standard choice
d = 0 gives k - 2 in parallel weight k. The finite part ω is supplied
with a common positive exponent m. Compatibility ψ |·|^w₀ = ω on
all finite ideles ties the twist to the central action on f.
At a good prime ω(a) is the usual unramified value ω(q). -/
theorem main :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (k : (F →+* ℝ) → ℤ) (hk : ∀ τ, 0 < k τ)
    (k₀ : ℤ) (hmax : IsGreatest (Set.range k) k₀)
    (hpar : ∀ τ, Even (k₀ - k τ)) (d : ℤ)
    (K : Subgroup (G F)) (ψ : (AF F)ˣ →* ℂˣ)
    (ω : (AF F)ˣ →* ℂˣ) (m : ℕ) (hm : 0 < m)
    (finiteOrder : ∀ b, (ω b : ℂ) ^ m = 1)
    (compatible : ∀ b, (ψ b : ℂ) * modulus b ^ (k₀ + 2*d - 2) = (ω b : ℂ))
    (f : G F → ℂ) (hf : f ≠ 0)
    (level : ∀ g, ∀ u ∈ K, f (g * u) = f g)
    (central : ∀ (a : (AF F)ˣ) g,
      f (scalar (Fin 2) a * g) = (↑((ψ a)⁻¹) : ℂ) * f g)
    (q : Place F) (a : (AF F)ˣ) (ha : AtPrime q a),
    Represents K (scalar (Fin 2) a) {scalar (Fin 2) a} ∧
    ∀ D, Represents K (scalar (Fin 2) a) D →
    ∀ θ : ℂ, (∀ g, hecke D f g = θ * f g) ↔
      θ = (ω a : ℂ) * (Ideal.absNorm q.asIdeal : ℂ) ^ (k₀ + 2*d - 2) ∧
      (θ / (Ideal.absNorm q.asIdeal : ℂ) ^ (k₀ + 2*d - 2)) ^ m = 1 := by sorry

end OMA.S_mo_173668
