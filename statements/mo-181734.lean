import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# MathOverflow 181734: Criterion for the existence of finite locally free resolution

Let `X` be a projective variety over an algebraically closed field `k`, `S` a `k`-scheme, and `E`
a coherent sheaf on `X ×_k S`, flat over `S`. If `X` is smooth then `E` admits a finite locally
free resolution; the question asks whether a weaker hypothesis (such as `X` being a reduced,
reducible, connected curve) still guarantees a finite locally free resolution.

The answer is negative: regularity (smoothness) is necessary. On a smooth affine curve (or any
principal ideal domain `R`), every finitely generated module admits a finite locally free
(finitely generated projective) resolution. By contrast, on the reduced, reducible, connected nodal
curve `R = k[x, y] / (x * y)` (taking `S = Spec k`, where every coherent sheaf is automatically
flat over `S`), the skyscraper sheaf at the singular node (the residue field `R ⧸ (x, y)`) admits
no finite projective resolution of any length, hence no finite locally free resolution.
-/

namespace OMA.S_mo_181734

/-- An `R`-module `M` has a finite projective resolution if there exists `n : ℕ` and an exact
sequence `0 → P_n → ... → P_1 → P_0 → M → 0` of projective `R`-modules (encoded as a sequence
`P : ℕ → Type` vanishing above degree `n`). -/
def HasFiniteProjectiveResolution (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (n : ℕ) (P : ℕ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i))
    (_ : ∀ i, Module.Projective R (P i)) (aug : P 0 →ₗ[R] M)
    (d : ∀ i, P (i + 1) →ₗ[R] P i),
    Function.Surjective aug ∧
    LinearMap.range (d 0) = LinearMap.ker aug ∧
    (∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) ∧
    (∀ i, n < i → Subsingleton (P i))

/-- An `R`-module `M` has a finite locally free resolution if it admits a finite resolution by
finitely generated projective `R`-modules (equivalently, finite-rank locally free sheaves on
`Spec R`). -/
def HasFiniteLocallyFreeResolution (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (n : ℕ) (P : ℕ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i))
    (_ : ∀ i, Module.Projective R (P i)) (_ : ∀ i, Module.Finite R (P i))
    (aug : P 0 →ₗ[R] M) (d : ∀ i, P (i + 1) →ₗ[R] P i),
    Function.Surjective aug ∧
    LinearMap.range (d 0) = LinearMap.ker aug ∧
    (∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) ∧
    (∀ i, n < i → Subsingleton (P i))

/-- Coordinate ring `k[x, y] / (x * y)` of the nodal union of two lines over a field `k`. -/
abbrev NodalCurveRing (k : Type) [Field k] : Type :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
      Set (MvPolynomial (Fin 2) k))

/-- Maximal ideal `(x, y)` of the singular node on `NodalCurveRing k`. -/
noncomputable def nodalMaximalIdeal (k : Type) [Field k] : Ideal (NodalCurveRing k) :=
  Ideal.span
    {Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)),
     Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))}

theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasFiniteLocallyFreeResolution R M) ∧
    (∀ (k : Type) [Field k],
      IsReduced (NodalCurveRing k) ∧
      (∃ p q : Ideal (NodalCurveRing k), p.IsPrime ∧ q.IsPrime ∧ p ≠ q ∧ p ⊓ q = ⊥) ∧
      (∀ e : NodalCurveRing k, e * e = e → e = 0 ∨ e = 1) ∧
      Module.Finite (NodalCurveRing k) (NodalCurveRing k ⧸ nodalMaximalIdeal k) ∧
      ¬ HasFiniteProjectiveResolution (NodalCurveRing k)
          (NodalCurveRing k ⧸ nodalMaximalIdeal k)) := by
  sorry

end OMA.S_mo_181734
