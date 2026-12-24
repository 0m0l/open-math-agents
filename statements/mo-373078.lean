import Mathlib

/-!
Source: https://mathoverflow.net/questions/373078
See Lemma 1 of https://math.uchicago.edu/~amathew/snaith.pdf.

For every prime `p`, the canonical map
`π_*(MU_(p)[v₁⁻¹]) → MU_*(K)_(p)`
is faithfully flat. Here `v₁` is the coefficient of `X^p` in the
universal formal group law's `p`-series. The question asks for a proof
without the moduli stack of formal groups.

We use the algebraic presentations of the two rings from the note.
The source is the `p`-local Lazard ring with the indicated coefficient
inverted. The target is `ℤ_(p)[t,t⁻¹,b₁,b₂,…]`.
The map before inverting `v₁` classifies the transport of `X+Y+tXY`
along the universal strict change of coordinate `g(X)=X+b₁ X²+⋯`.
We take `g` from the transported law to the multiplicative law.
The claim includes existence of the faithfully flat extension to the
localization. We can forget the grading to test whether this extension exists.
-/

namespace OMA.S_mo_373078

open MvPolynomial

noncomputable section

/-- The integers whose images are units modulo p. -/
def denominators (p : ℕ) : Submonoid ℤ :=
  (IsUnit.submonoid (ZMod p)).comap (Int.castRingHom (ZMod p)).toMonoidHom

abbrev LocalInt (p : ℕ) := Localization (denominators p)

/-- Evaluate a normalized law through total degree d at zero-constant inputs.
The entry (i,j) is the coefficient of X^(i+1) Y^(j+1). -/
def law {A : Type} [Semiring A] (d : ℕ) (a : ℕ × ℕ → A) (x y : A) : A :=
  x + y + ∑ i ∈ Finset.range (d - 1), ∑ j ∈ Finset.range (d - 1),
    a (i, j) * x ^ (i + 1) * y ^ (j + 1)

abbrev CoeffRing (p : ℕ) := MvPolynomial (ℕ × ℕ) (LocalInt p)

/-- The coefficients of the associativity identities at every total degree. -/
def assocRelations (p : ℕ) : Set (CoeffRing p) :=
  let a : ℕ × ℕ → MvPolynomial (Fin 3) (CoeffRing p) := fun ij => C (X ij)
  {r | ∃ (d : ℕ) (e : Fin 3 →₀ ℕ), e.degree ≤ d ∧
    r = coeff e (law d a (law d a (X 0) (X 1)) (X 2) -
                 law d a (X 0) (law d a (X 1) (X 2)))}

/-- The p-local Lazard ring by generators and normalized law relations. -/
def lawIdeal (p : ℕ) : Ideal (CoeffRing p) :=
  Ideal.span (assocRelations p ∪
    Set.range (fun ij : ℕ × ℕ => X ij - X (ij.2, ij.1)))

abbrev Lazard (p : ℕ) := CoeffRing p ⧸ lawIdeal p

def lawCoeff (p : ℕ) (ij : ℕ × ℕ) : Lazard p := Ideal.Quotient.mk _ (X ij)

/-- Compute the n-series through total degree d in the first variable. -/
def nSeries (p d : ℕ) : ℕ → MvPolynomial (Fin 2) (Lazard p)
  | 0 => 0
  | n + 1 => law d (fun ij => C (lawCoeff p ij)) (nSeries p d n) (X 0)

def v1 (p : ℕ) : Lazard p :=
  coeff (Finsupp.single (0 : Fin 2) p) (nSeries p p p)

abbrev LocalLazard (p : ℕ) := Localization.Away (v1 p)

def intoLocalLazard (p : ℕ) (a : Lazard p) : LocalLazard p :=
  Localization.mk a (1 : Submonoid.powers (v1 p))

abbrev TargetPoly (p : ℕ) := MvPolynomial (Option ℕ) (LocalInt p)

def bottVar (p : ℕ) : TargetPoly p := X none

abbrev Target (p : ℕ) := Localization.Away (bottVar p)

def bott (p : ℕ) : Target p := algebraMap (TargetPoly p) (Target p) (bottVar p)

/-- Index zero gives b₁, the coefficient of X². -/
def coordCoeff (p i : ℕ) : Target p :=
  algebraMap (TargetPoly p) (Target p) (X (some i))

def coord {A : Type} [Semiring A] (d : ℕ) (b : ℕ → A) (x : A) : A :=
  x + ∑ i ∈ Finset.range (d - 1), b i * x ^ (i + 2)

/-- The coefficient identity g(F(x,y)) = g(x)+g(y)+t g(x)g(y),
in every total degree. Testing on the two variables determines the law.
Zero-constant polynomial inputs allow further substitutions in the identity. -/
def ClassifiesTransport (p : ℕ) (f : Lazard p → Target p) : Prop :=
  ∀ (d : ℕ) (x y : MvPolynomial (Fin 2) (Target p))
    (e : Fin 2 →₀ ℕ), e.degree ≤ d →
    constantCoeff x = 0 → constantCoeff y = 0 →
    let g := coord d (fun i => C (coordCoeff p i))
    coeff e (g (law d (fun ij => C (f (lawCoeff p ij))) x y)) =
      coeff e (g x + g y + C (bott p) * g x * g y)

theorem main : ∀ p : ℕ, p.Prime →
    ∃ f : LocalLazard p →+* Target p,
      ClassifiesTransport p (fun r => f (intoLocalLazard p r)) ∧
      f.FaithfullyFlat := by
  sorry

end

end OMA.S_mo_373078
