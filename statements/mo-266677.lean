import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Degrees in the Harris–Mazur–Pandharipande projection construction

Source: https://mathoverflow.net/questions/266677
Credit: @Cameron-Lyons

There is no distinguished degree. The construction produces dominance
by a rational variety, which can have excess dimension. A degree requires
a generically finite map. We specify how to cut down this very incidence
construction and evaluate the resulting degree. The input d is the
positive hypersurface degree. All dimensions of the centers and all choices of
multidegrees for the formula are functions of d alone. One can also
increase the initial plane dimension.

Here and in the proof the classical geometric identification of the
degree is explained in prose. The formal target computes it in the
multihomogeneous Chow presentation. There are no axiomatized geometric
objects or unevaluated enumerative inputs. For the construction compare
Harris, Mazur and Pandharipande, Duke Math. J. 95 (1998), 125–160, §3,
and the exposition in A. Waldron, Fano varieties and unirationality,
§3 (https://legacy-www.math.harvard.edu/theses/senior/waldron/alex_waldron.pdf).
The particular slices and the degree calculation below are additional.

At a step going from degree e+1 to e the residual hypersurface meets
the projection center in an e-form. A k-plane in it imposes one
equation for every monomial b of degree e in k+1 variables.
Let c = binom(k+e,e). Choose the plane by spanning k+1 points from
independent general linear spaces of dimensions a_i with sum c.
The coefficient equation indexed by b has multidegree b. Its divisor
class on the product of projective spaces is ∑ b_i H_i. The intersection
degree is the coefficient of ∏ H_i^a_i in the product of these classes.
This is the standard Chow ring calculation, since H_i^(a_i+1) = 0
and the top monomial has degree one. The proof file supplies the
rank, dominance, rationality and degree-multiplication arguments,
in particular why we can indeed use this intersection number for
every smooth complex hypersurface in the indicated dimension range.

We evaluate the extremal slice which gives each equation to its first
variable of positive degree. Its dimensions add up to c. The formula
below uses no polynomial coefficient extraction. The factor at e is
    e^(k+1) times the product over 1 ≤ j < e of j^binom(k+e-j,e-j+1).
The total degree is the product of these factors. The additional
parameter t allows the t-th power map on each factor of each slice,
giving t^c times the local degree and exhibiting dependence on choices.
For t=1 this is a slice by linear spaces.
-/

namespace OMA.S_mo_266677
noncomputable section
open Finset MvPolynomial
open scoped Classical

abbrev Axis (k : ℕ) := Fin (k+1)
abbrev Exponent (k : ℕ) := Axis k →₀ ℕ
def rows (k e : ℕ) : Finset (Exponent k) := univ.finsuppAntidiag e
abbrev Row (k e : ℕ) := ↥(rows k e)
def conditions (k e : ℕ) : ℕ := (k+e).choose e

/-- Projective dimensions, with a point as the center for the quadric step. -/
def center : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | n+3 => 2 * conditions (center (n+2)) (n+2) - 1

/-- Sufficient ambient projective dimension N (the question uses N = n+1). -/
def ambient (d : ℕ) : ℕ := max 2 (center d + (center d + (d-1)).choose (d-1))

def first {k : ℕ} (b : Exponent k) : Axis k :=
  if h : b.support.Nonempty then b.support.min' h else 0

def profile {k e : ℕ} (f : Row k e → Axis k) : Exponent k :=
  ∑ b, Finsupp.single (f b) 1

def extremal (k e : ℕ) : Exponent k :=
  profile (k := k) (e := e) fun b => first b.val

/-- The multidegree of a coefficient equation on the product of projective spaces. -/
def divisor {k : ℕ} (b : Exponent k) (t : ℕ) : MvPolynomial (Axis k) ℕ :=
  ∑ i : Axis k, monomial (Finsupp.single i 1) (t * b i)

/-- Degree of the incidence on the product slice in the Chow presentation. -/
def intersection (k e t : ℕ) (a : Exponent k) : ℕ :=
  coeff a (∏ b : Row k e, divisor b.val t)

/-- Map degree from the intersection numbers of the successive base changes. -/
def mapDegree (d t : ℕ) : ℕ :=
  ∏ e ∈ Ico 2 d, intersection (center e) e t (extremal (center e) e)

def factor (k e : ℕ) : ℕ :=
  e^(k+1) * ∏ j ∈ Ico 1 e, j^((k + (e-j)).choose (e-j+1))

def formula (d : ℕ) : ℕ := ∏ e ∈ Ico 2 d, factor (center e) e

/-- General slice formula, evaluation, dimension check and dependence on the choices. -/
theorem main :
    (∀ k e t : ℕ, ∀ a : Exponent k,
      intersection k e t a =
        ∑ f : Row k e → Axis k,
          if profile f = a then ∏ b : Row k e, t * b.val (f b) else 0) ∧
    (∀ k e : ℕ, 2 ≤ e →
      (rows k e).card = conditions k e ∧
      (∑ i, extremal k e i) = conditions k e ∧
      k+1 ≤ conditions k e ∧
      (0 < k → conditions k e < (k+1) * (2 * conditions k e - 1 - k)) ∧
      ∀ t : ℕ, intersection k e t (extremal k e) = t^(conditions k e) * factor k e) ∧
    (∀ d : ℕ, mapDegree d 1 = formula d ∧ 0 < formula d) ∧
    (∀ d t : ℕ, 3 ≤ d → 1 < t → mapDegree d 1 < mapDegree d t) ∧
    (ambient 4 = 127 ∧ mapDegree 4 1 = 36 ∧
      ∃ a : Exponent 1, (∑ i, a i) = 4 ∧ intersection 1 3 1 a * mapDegree 3 1 = 90) := by
  sorry

end
end OMA.S_mo_266677
