import Mathlib

/-!
# Ramification Locus as `Supp Ω[S/R]` with Singular Examples

Source: https://mathoverflow.net/questions/370768

This file formalizes the definition and explicit computations of the ramification locus
`Δ(X/Y) = Supp Ω_{X/Y}` given in the comment on MathOverflow 370768 (for affine finite
morphisms `Spec S → Spec R`, including singular source and/or singular base):
1. **Cyclic / radical cover `R → S = R[X] / (X^n - f)` (`n ≥ 1`):**
   - The morphism is finite (`Module.Finite R S`), and
     `Ω[S⁄R] ≃ₗ[S] (S ⧸ Ideal.span {(n : S) * xBar ^ (n - 1)})`.
   - Hence the ramification locus `Module.support S (Ω[S⁄R])` equals the exact zero locus
     `PrimeSpectrum.zeroLocus {(n : S) * xBar ^ (n - 1)}` (`p ∈ Δ(X/Y) ↔ n * xBar^(n-1) ∈ p`).
2. **Normalization of the cuspidal cubic `R = k[t^2, t^3] ↪ S = k[t]` (singular `Y`, smooth `X`):**
   - `R` is generated as a `k`-subalgebra of `k[t]` by `t^2` and `t^3`; it is singular at the
     origin `m = (t^2, t^3)` (every element of `m` has coefficients of `1, t` equal to `0`,
     every element of `m^2` has coefficients of `1, t, t^2, t^3` equal to `0`, so `t^2, t^3`
     are `k`-linearly independent mod `m^2`, and `t^3 / t^2 = t ∉ R`).
   - `k[t]` is finite over `R` (`Module.Finite R (Polynomial k)`), and
     `Ω[k[t]⁄R] ≃ₗ[k[t]] (k[t] ⧸ Ideal.span {2 * t, 3 * t ^ 2})`.
   - Over EVERY field `k` (of any characteristic), the ramification locus is precisely the
     single point `PrimeSpectrum.zeroLocus {t}` (`p ∈ Δ(X/Y) ↔ t ∈ p`).
3. **Finite degree-2 cover between two singular curves (`X` and `Y` both singular):**
   Taking `R = k[t^2, t^3]` and `S = R[X] / (X^2 - t^2)` (two cusps meeting at the origin):
   - Both `R` and `S` are singular at the origin (explicitly, `m_R / m_R^2` contains two
     linearly independent elements `t^2, t^3`, and `m_S / m_S^2` contains two linearly
     independent elements `t^3, xBar` — note `t^2 = xBar^2 ∈ m_S^2` — while `t^3 / t^2 ∉ R`
     and `S` is a 1-dimensional curve).
   - `S` is finite over `R`, `Ω[S⁄R] ≃ₗ[S] (S ⧸ Ideal.span {2 * xBar})`, and
     - if `(2 : k) ≠ 0`, `Δ(X/Y) = PrimeSpectrum.zeroLocus {xBar}` (ramified along `xBar = 0`);
     - if `(2 : k) = 0`, `Δ(X/Y) = Set.univ` (everywhere ramified / inseparable).

Conventions:
- Uses `KaehlerDifferential`, `Module.support`, `PrimeSpectrum.zeroLocus`,
  `AdjoinRoot`, `Algebra.adjoin`, `Polynomial`, and `LinearEquiv` from Mathlib.
- The ramification locus of `Spec S → Spec R` is `Module.support S (KaehlerDifferential R S)`.

What is not stated:
- Abhyankar's lemma (that a finite normal cover of a smooth variety branched along a simple
  normal crossing divisor has quotient singularities) and the general global scheme-theoretic
  formulation of `Ω_{X/Y}` are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_370768

universe u

/-- Coordinate ring `R = k[t^2, t^3] ⊆ k[t]` of the affine cuspidal cubic curve. -/
noncomputable def cuspSubalg (k : Type u) [CommRing k] : Subalgebra k (Polynomial k) :=
  Algebra.adjoin k {Polynomial.X ^ 2, Polynomial.X ^ 3}

/-- Origin maximal ideal `(t^2, t^3)` of `cuspSubalg k`. -/
noncomputable def cuspOrigin (k : Type u) [CommRing k] : Ideal (cuspSubalg k) :=
  Ideal.span {⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩,
              ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩}

/-- Defining polynomial `X^n - C f` of a radical cover `R[X] / (X^n - f)`. -/
noncomputable def radPoly {R : Type u} [CommRing R] (n : ℕ) (f : R) : Polynomial R :=
  Polynomial.X ^ n - Polynomial.C f

/-- Ramification locus of `R → S` as the support of `Ω[S⁄R]` in `PrimeSpectrum S`. -/
def ramLocus (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Set (PrimeSpectrum S) :=
  Module.support S (KaehlerDifferential R S)

/-- Explicit Kähler differentials and ramification loci for radical covers
`R[X]/(X^n - f)`, the cusp normalization `k[t^2, t^3] ↪ k[t]`, and the singular-to-singular
cover `k[t^2, t^3] → k[t^2, t^3][X]/(X^2 - t^2)` in all characteristics. -/
theorem main : (∀ (R : Type u) [CommRing R] (n : ℕ) (f : R), 1 ≤ n → let S := AdjoinRoot (radPoly n f); let xBar : S := AdjoinRoot.root (radPoly n f); Module.Finite R S ∧ Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ Ideal.span {(n : S) * xBar ^ (n - 1)})) ∧ ramLocus R S = PrimeSpectrum.zeroLocus {(n : S) * xBar ^ (n - 1)} ∧ ∀ p : PrimeSpectrum S, p ∈ ramLocus R S ↔ (n : S) * xBar ^ (n - 1) ∈ p.asIdeal) ∧ (∀ (k : Type u) [Field k], let R := cuspSubalg k; let S := Polynomial k; let t2 : R := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩; let t3 : R := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩; Module.Finite R S ∧ Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ Ideal.span {(2 : S) * Polynomial.X, (3 : S) * Polynomial.X ^ 2})) ∧ ramLocus R S = PrimeSpectrum.zeroLocus {Polynomial.X} ∧ (∀ a b : k, (algebraMap k R a) * t2 + (algebraMap k R b) * t3 ∈ (cuspOrigin k) ^ 2 → a = 0 ∧ b = 0) ∧ ¬ ∃ r : R, (r.1 : Polynomial k) * (Polynomial.X : Polynomial k) ^ 2 = (Polynomial.X : Polynomial k) ^ 3) ∧ (∀ (k : Type u) [Field k], let R := cuspSubalg k; let t2 : R := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩; let t3 : R := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩; let S := AdjoinRoot (radPoly 2 t2); let xBar : S := AdjoinRoot.root (radPoly 2 t2); let mS : Ideal S := Ideal.span {algebraMap R S t2, algebraMap R S t3, xBar}; Module.Finite R S ∧ Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ Ideal.span {(2 : S) * xBar})) ∧ ((2 : k) ≠ 0 → ramLocus R S = PrimeSpectrum.zeroLocus {xBar}) ∧ ((2 : k) = 0 → ramLocus R S = Set.univ) ∧ ∀ b c : k, algebraMap k S b * algebraMap R S t3 + algebraMap k S c * xBar ∈ mS ^ 2 → b = 0 ∧ c = 0) := by sorry

end OMA.S_mo_370768
