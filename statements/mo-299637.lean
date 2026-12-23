import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lines and Conics on Genus-2 K3 Double Planes `w² = f(x, y, z)`

Let `f ∈ ℤ[x, y, z]` be a ternary sextic form (`f.IsHomogeneous 6`), defining the genus-2
K3 double plane `X_f : w² = f(x, y, z)` inside the weighted projective space `ℙ(1, 1, 1, 3)`.

A rational curve `γ : ℙ¹_K → ℙ²_K` of degree `d` (in particular, a line for `d = 1` or a
conic for `d = 2`) not contained in the branch sextic `V(f)` lifts to a curve on `X_f`
defined over `K` via a polynomial `g ∈ K[t]` of degree at most `3d` satisfying
`g(t)² = f(γ₀(t), γ₁(t), γ₂(t))`.

We formalize explicit geometric and arithmetic criteria on `f`:
1. Over `ℂ`, `γ` lifts to `X_f` if and only if `γ` is totally tangent to the branch sextic
   `V(f)` (every complex root of `f ∘ γ` has even multiplicity), in which case there are
   exact 2 lifts on `X_f` (and 0 otherwise).
2. Over `ℚ`, a `ℚ`-rational curve `γ` lifts to `ℚ`-rational curves on `X_f` (again forming
   a pair of 2 distinct lifts) if and only if `γ` is totally tangent to `V(f)` over `ℂ`
   and the leading coefficient of `f ∘ γ` is a square in `ℚ`.
-/

namespace OMA.S_mo_299637

/-- A parameterized rational curve `γ : ℙ¹_K → ℙ²_K` of degree at most `d` in affine
coordinates (`d = 1` for lines, `d = 2` for conics). -/
structure ParamCurve (K : Type*) [CommRing K] (d : ℕ) where
  coords : Fin 3 → Polynomial K
  deg_le : ∀ i : Fin 3, (coords i).natDegree ≤ d

/-- Base change of a `ℚ`-rational parameterized curve `ℙ¹_ℚ → ℙ²_ℚ` to `ℂ`. -/
noncomputable def ParamCurve.baseChangeC {d : ℕ} (γ : ParamCurve ℚ d) : ParamCurve ℂ d where
  coords i := (γ.coords i).map (algebraMap ℚ ℂ)
  deg_le i := Polynomial.natDegree_map_le.trans (γ.deg_le i)

/-- The pullback `f(γ₀(t), γ₁(t), γ₂(t)) ∈ K[t]` of a ternary form `f ∈ ℤ[x, y, z]` along
a parameterized plane curve `γ : ℙ¹_K → ℙ²_K`. -/
noncomputable def pullbackSextic (K : Type*) [CommRing K] (f : MvPolynomial (Fin 3) ℤ)
    {d : ℕ} (γ : ParamCurve K d) : Polynomial K :=
  MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom K)) γ.coords f

/-- The set of `K`-rational lifts of `γ` to the genus-2 K3 double plane `X_f : w² = f(x, y, z)`
inside `ℙ(1, 1, 1, 3)` (where `w` has weight `3`, so lifts have degree at most `3d`). -/
def liftsOnK3 (K : Type*) [CommRing K] (f : MvPolynomial (Fin 3) ℤ)
    {d : ℕ} (γ : ParamCurve K d) : Set (Polynomial K) :=
  {g : Polynomial K | g.natDegree ≤ 3 * d ∧ g ^ 2 = pullbackSextic K f γ}

/-- Total tangency of a complex plane curve `γ : ℙ¹_ℂ → ℙ²_ℂ` to the branch sextic `V(f)`:
every complex intersection point has even multiplicity. -/
def IsTotallyTangent (f : MvPolynomial (Fin 3) ℤ) {d : ℕ} (γ : ParamCurve ℂ d) : Prop :=
  ∀ α : ℂ, Even ((pullbackSextic ℂ f γ).rootMultiplicity α)

/-- Geometric and `ℚ`-rationality criteria for lifts of plane curves (in particular lines
`d = 1` and conics `d = 2`) to the genus-2 K3 double plane `X_f : w² = f(x, y, z)`. -/
theorem main :
    ∀ (f : MvPolynomial (Fin 3) ℤ), f.IsHomogeneous 6 → ∀ (d : ℕ),
      (∀ γ : ParamCurve ℂ d, pullbackSextic ℂ f γ ≠ 0 →
        ((liftsOnK3 ℂ f γ).Nonempty ↔ IsTotallyTangent f γ) ∧
        (IsTotallyTangent f γ →
          ∃ g₁ g₂ : Polynomial ℂ, g₁ ≠ g₂ ∧ liftsOnK3 ℂ f γ = {g₁, g₂}) ∧
        (¬ IsTotallyTangent f γ → liftsOnK3 ℂ f γ = ∅)) ∧
      (∀ γ : ParamCurve ℚ d, pullbackSextic ℚ f γ ≠ 0 →
        ((liftsOnK3 ℚ f γ).Nonempty ↔
          IsTotallyTangent f γ.baseChangeC ∧
            ∃ r : ℚ, (pullbackSextic ℚ f γ).leadingCoeff = r ^ 2) ∧
        ((liftsOnK3 ℚ f γ).Nonempty →
          ∃ g₁ g₂ : Polynomial ℚ, g₁ ≠ g₂ ∧ liftsOnK3 ℚ f γ = {g₁, g₂})) := by
  sorry

end OMA.S_mo_299637
