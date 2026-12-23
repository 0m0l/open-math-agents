import Mathlib

/-!
# Gaussian multi-mode delta integral

Source: https://mathoverflow.net/questions/469101
Credit: @seionwon

The source asks for the distribution given by a Gaussian-weighted delta
integral of a squared complex ratio. Its unnormalized total mass is
(sqrt(2π))^(n+1). We specify its normalized CDF, which also handles any
atoms. There are n+1 modes with the original phases and independent
standard Gaussian coordinates. Conditional on the first n coordinates,
a real polynomial of degree at most four gives the answer from scalar
standard-normal CDF values at its real roots. The one-mode case is a
point mass at zero. No simplicity or separation of the roots is assumed.
-/
namespace OMA.S_mo_469101
open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ComplexConjugate

noncomputable section
abbrev normal : Measure ℝ := gaussianReal 0 1
def prefixLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => normal

def phase (k : ℝ) (j : ℕ) : ℂ := Complex.exp (Complex.I * (j+1:ℕ) * k)
def shift : ℂ := -Complex.I / 2
def mode (k : ℝ) (j : ℕ) (x : ℝ) : ℂ := phase k j / ((x:ℂ) + shift)

def score {n : ℕ} (k : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  let w := fun j : Fin (n+1) => mode k j.val (Fin.snoc (α := fun _ => ℝ) x t j)
  Complex.normSq ((∑ i, ∑ j, if i=j then 0 else w i*w j) / (∑ i, ∑ j, w i*w j))

def cdf (n : ℕ) (k s : ℝ) : ℝ :=
  ∫ z : (Fin n → ℝ) × ℝ, (if score k z.1 z.2 ≤ s then (1:ℝ) else 0)
    ∂((prefixLaw n).prod normal)

/-- Real squared modulus of a complex quadratic on the real axis. -/
def squaredQuadratic (a b c : ℂ) : ℝ[X] :=
    C (Complex.normSq c) + C (2*(b*conj c).re)*X
    + C (Complex.normSq b + 2*(a*conj c).re)*X^2
    + C (2*(a*conj b).re)*X^3 + C (Complex.normSq a)*X^4

def pencil (a b c : ℂ) (s : ℝ) : ℝ[X] :=
  let d := a^2-b
  let e := 2*a*c
  let h := a*shift+c
  squaredQuadratic d (2*d*shift+e) (d*shift^2+e*shift)
    - C s * squaredQuadratic (a^2) (2*a*h) (h^2)

def sectionPoly {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) : ℝ[X] :=
  pencil (∑ j : Fin n, mode k j.val (x j))
    (∑ j : Fin n, mode k j.val (x j)^2) (phase k n) s

def lower : Option ℝ → ℝ → Prop
  | none, _ => True
  | some a, t => a < t

def upper : Option ℝ → ℝ → Prop
  | none, _ => True
  | some b, t => t < b

def gap (l r : Option ℝ) : Set ℝ := {t | lower l t ∧ upper r t}

def representative : Option ℝ → Option ℝ → ℝ
  | none, none => 0
  | some a, none => a+1
  | none, some b => b-1
  | some a, some b => (a+b)/2

def lowerCDF : Option ℝ → ℝ
  | none => 0
  | some a => normal.real (Iic a)

def upperCDF : Option ℝ → ℝ
  | none => 1
  | some b => normal.real (Iic b)

/-- Split at each real root strictly inside the current interval. Root order
does not affect the result. Each surviving interval uses two normal CDF values. -/
def gapSum (p : ℝ[X]) : List ℝ → Option ℝ → Option ℝ → ℝ
  | [], l, r => if p.eval (representative l r) ≤ 0 then upperCDF r-lowerCDF l else 0
  | q::qs, l, r => by
    classical
    exact if q ∈ gap l r then gapSum p qs l (some q) + gapSum p qs (some q) r
      else gapSum p qs l r

def normalSection (p : ℝ[X]) : ℝ := by
  classical
  exact if p=0 then 1 else gapSum p p.roots.toList none none

theorem main :
    (∀ (n : ℕ) (k s : ℝ), cdf n k s =
      ∫ x : Fin n → ℝ, normalSection (sectionPoly k s x) ∂(prefixLaw n)) ∧
    (∀ (n : ℕ) (k s : ℝ) (x : Fin n → ℝ),
      (sectionPoly k s x).natDegree ≤ 4 ∧ (sectionPoly k s x).roots.card ≤ 4) ∧
    (∀ k s : ℝ, cdf 0 k s = (if (0 : ℝ) ≤ s then (1:ℝ) else 0)) := by
  sorry

end
end OMA.S_mo_469101
