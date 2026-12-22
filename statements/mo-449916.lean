import Mathlib
open scoped ContDiff

/-!
# Can the partition-of-unity pole reduction be iterated?

Source: https://mathoverflow.net/questions/449916

The question asks whether, after two applications of steps (A)–(C) to a rational
(n)-form on complex projective space with pole locus a smooth hypersurface,
the resulting smooth form can still be written locally as
`dw ∧ ρ / w^j` for a holomorphic local equation `w` and smooth `ρ`.
Here (C) is the weighted sum of the local representatives in (B), as in
Christian Schnell, *On Computing Picard-Fuchs Equations*, pp. 5–6.

The assertion concerns germs at each point on the pole locus. Choose a standard
affine chart containing that point and renumber its nonzero homogeneous coordinate
as coordinate 0. In this chart the initial form is `(P / F^(k+3)) dz₁ ∧ ... ∧ dzₙ`,
where the homogeneous degrees satisfy `deg P + n + 1 = (k + 3) deg F`.
The smoothness hypothesis on the projective zero set of `F` is the
nonvanishing of some homogeneous partial derivative at each nonzero zero of `F`.

Each round keeps the germs of the finitely many partition terms at the point,
on a common open neighborhood of that point. Real smooth nonnegative weights
sum to one there. The top forms are evaluated on real tangent vectors with
complex coefficients. In (B) the exterior derivative is over ℝ, since the
numerator after the first round is smooth. The asserted factorization may
shrink the neighborhood and choose a holomorphic local equation there.
The bounds `k + 3`, `k + 2` and `k + 1` allow two reductions and keep the
remaining denominator exponent positive. Identities with denominators are
required only off the pole locus.
-/

namespace OMA.S_mo_449916

abbrev Chart (m : ℕ) := Fin (m + 1) → ℂ

abbrev Numerator (m : ℕ) := Chart m [⋀^Fin m]→L[ℝ] ℂ

abbrev TopForm (m : ℕ) := Chart m → (Fin (m + 1) → Chart m) → ℂ

noncomputable def affineValue {m : ℕ} (F : MvPolynomial (Fin (m + 2)) ℂ)
    (x : Chart m) : ℂ :=
  MvPolynomial.eval (Fin.cons 1 x) F

noncomputable def rationalTop {m : ℕ} (P F : MvPolynomial (Fin (m + 2)) ℂ)
    (j : ℕ) : TopForm m :=
  fun x v => affineValue P x / affineValue F x ^ j * Matrix.det (fun i l => v l i)

def IsLocalEquation {m : ℕ} (f : Chart m → ℂ) (U : Set (Chart m))
    (w : Chart m → ℂ) : Prop :=
  ContDiffOn ℂ ∞ w U ∧
    ∀ x ∈ U, (w x = 0 ↔ f x = 0) ∧ (w x = 0 → fderiv ℂ w x ≠ 0)

noncomputable def wedgeAt {m : ℕ} (w : Chart m → ℂ) (ρ : Chart m → Numerator m)
    (x : Chart m) (v : Fin (m + 1) → Chart m) : ℂ :=
  ∑ i : Fin (m + 1), (-1 : ℂ) ^ i.val * fderiv ℂ w x (v i) * ρ x (i.removeNth v)

def Factors {m : ℕ} (f : Chart m → ℂ) (U : Set (Chart m)) (j : ℕ)
    (inputForm : TopForm m) (w : Chart m → ℂ) (ρ : Chart m → Numerator m) : Prop :=
  IsLocalEquation f U w ∧ ContDiffOn ℝ ∞ ρ U ∧
    ∀ x ∈ U, f x ≠ 0 → ∀ v, inputForm x v = wedgeAt w ρ x v / w x ^ j

/-- In the first round the numerator is a holomorphic complex form viewed over ℝ. -/
def IsHolomorphicNumerator {m : ℕ} (U : Set (Chart m))
    (ρ : Chart m → Numerator m) : Prop :=
  ∃ q : Chart m → (Chart m [⋀^Fin m]→L[ℂ] ℂ),
    ContDiffOn ℂ ∞ q U ∧ ∀ x ∈ U, ∀ v, ρ x v = q x v

/-- One application of (A)–(C), from exponent `j + 1` to exponent `j`. -/
def Reduces {m : ℕ} (f : Chart m → ℂ) (U : Set (Chart m)) (j : ℕ)
    (inputForm outputForm : TopForm m) (holomorphic : Bool) : Prop :=
  ∃ (r : ℕ) (w : Fin r → Chart m → ℂ) (ρ : Fin r → Chart m → Numerator m)
    (χ : Fin r → Chart m → ℝ),
    (∀ i, Factors f U (j + 1) inputForm (w i) (ρ i)) ∧
    (holomorphic = true → ∀ i, IsHolomorphicNumerator U (ρ i)) ∧
    (∀ i, ContDiffOn ℝ ∞ (χ i) U) ∧
    (∀ x ∈ U, (∀ i, 0 ≤ χ i x) ∧ ∑ i, χ i x = 1) ∧
    ∀ x ∈ U, f x ≠ 0 → ∀ v, outputForm x v =
      ∑ i, (χ i x : ℂ) * (extDeriv (ρ i) x v / ((j : ℂ) * w i x ^ j))

theorem main :
    ∀ (m k d e : ℕ), 0 < d → e + (m + 1) + 1 = (k + 3) * d →
      ∀ (P F : MvPolynomial (Fin (m + 2)) ℂ),
        P.IsHomogeneous e → F.IsHomogeneous d →
        (∀ z : Fin (m + 2) → ℂ, z ≠ 0 → MvPolynomial.eval z F = 0 →
          ∃ i, MvPolynomial.eval z (MvPolynomial.pderiv i F) ≠ 0) →
        ∀ (U : Set (Chart m)) (p : Chart m), IsOpen U → p ∈ U → affineValue F p = 0 →
        ∀ firstForm secondForm : TopForm m,
          Reduces (affineValue F) U (k + 2) (rationalTop P F (k + 3)) firstForm true →
          Reduces (affineValue F) U (k + 1) firstForm secondForm false →
          ∃ (V : Set (Chart m)) (w : Chart m → ℂ) (ρ : Chart m → Numerator m),
            IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ Factors (affineValue F) V (k + 1) secondForm w ρ := by
  sorry

end OMA.S_mo_449916
