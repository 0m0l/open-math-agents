import Mathlib

/-!
# Lefschetz theorem for the fundamental group of quasi-projective varieties over C

Source: https://mathoverflow.net/questions/334079
Credit: @TeranUpchurch

Question (MathOverflow 334079, posed by Lidia):
For a smooth quasi-projective complex variety `X` of dimension at least 2, the Hamm-Le
generalization of the Lefschetz hyperplane theorem states that for a general hyperplane section
`H`, the homomorphism `π₁(H ∩ X, x) → π₁(X, x)` is surjective (and an isomorphism for
`dim X ≥ 3`). Does one have a result on the codimension of the complement of the open set of
hyperplanes where this holds?

Mathematical result (all built directly from Mathlib):
* The sharp codimension of the bad hyperplane locus in `(ℙ^N)^∨` is `1` (no codimension `≥ 2`
  bound holds in general).
* Take the smooth 2-dimensional quasi-projective variety `X = ℙ²(ℂ) \ (L₁ ∪ L₂) ≅ ℂ × ℂ*`
  (`XSpace := ℂ × {v : ℂ // v ≠ 0}`, in affine coordinates `(u, v) = (x/z, y/z)` on
  `{y ≠ 0, z ≠ 0} ⊂ ℙ²(ℂ)`).
* A hyperplane `H_a = {[x : y : z] : a₀ x + a₁ y + a₂ z = 0}` parameterized by
  `a : Fin 3 → ℂ` intersects `X` in `hyperplaneSection a = {(u, v) ∈ ℂ × ℂ* : a₀ u + a₁ v + a₂ = 0}`.
* `main` proves the exact dichotomy in `(ℙ²)∨`:
  1. On the dense Zariski-open set `{a₀ ≠ 0}`, `H_a ∩ X` is nonempty and
     `π₁(H_a ∩ X, x) → π₁(X, x)` is bijective (in particular surjective) for every `x ∈ H_a ∩ X`.
  2. On the nonempty Zariski-open subset `{a₀ = 0, a₁ ≠ 0, a₂ ≠ 0}` of the codimension-1
     hyperplane `{a₀ = 0} ⊂ (ℙ²)∨`, `H_a ∩ X` is nonempty and `π₁(H_a ∩ X, x) → π₁(X, x)` is
     not surjective for any `x ∈ H_a ∩ X`.
-/

namespace OMA.S_mo_334079

/-- The smooth 2-dimensional quasi-projective complex variety `X = ℙ²(ℂ) \ (L₁ ∪ L₂) ≅ ℂ × ℂ*`
in affine coordinates `(u, v) = (x/z, y/z)`. -/
abbrev XSpace := ℂ × {v : ℂ // v ≠ 0}

/-- The hyperplane section `H_a ∩ X` for the hyperplane `a₀ x + a₁ y + a₂ z = 0` in `ℙ²(ℂ)`. -/
def hyperplaneSection (a : Fin 3 → ℂ) : Set XSpace :=
  { p | a 0 * p.1 + a 1 * p.2.1 + a 2 = 0 }

/-- The continuous inclusion `H_a ∩ X ↪ X`. -/
def sectionIncl (a : Fin 3 → ℂ) : C(hyperplaneSection a, XSpace) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- MathOverflow 334079: On the smooth quasi-projective surface `X = ℂ × ℂ* ⊂ ℙ²(ℂ)`,
Lefschetz `π₁`-surjectivity (in fact bijectivity) holds on the Zariski-open set `{a₀ ≠ 0}`
in `(ℙ²)∨`, and fails on the Zariski-open subset `{a₀ = 0, a₁ ≠ 0, a₂ ≠ 0}` of the
codimension-1 hyperplane `{a₀ = 0}` in `(ℙ²)∨` (so codimension 1 is sharp). -/
theorem main :
    (∀ a : Fin 3 → ℂ, a 0 ≠ 0 →
      (hyperplaneSection a).Nonempty ∧
      ∀ x : hyperplaneSection a,
        Function.Bijective (FundamentalGroup.map (sectionIncl a) x)) ∧
    (∀ a : Fin 3 → ℂ, a 0 = 0 → a 1 ≠ 0 → a 2 ≠ 0 →
      (hyperplaneSection a).Nonempty ∧
      ∀ x : hyperplaneSection a,
        ¬ Function.Surjective (FundamentalGroup.map (sectionIncl a) x)) := by
  sorry

end OMA.S_mo_334079
