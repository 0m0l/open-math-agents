import Mathlib

/-!
Problem: mo-169315 — The Moyal action of a planar vector field
Source: https://mathoverflow.net/questions/169315
LeftToSolve: https://lefttosolve.com/p/mo-169315

The question (MathOverflow 169315, posed by Ali Taghavi) considers a real polynomial vector field
`X = P ∂_x + Q ∂_y` on `ℝ²` and defines a noncommutative (Moyal) analogue of the directional
derivation `D_X(f) = f_x P + f_y Q` by
  `D̃_X(f) = f_x * P + f_y * Q`  or  `D̃_X(f) = P * f_x + Q * f_y`,
where `*` is the Groenewold–Moyal star product on `ℝ²`. After asking about a deformed Leibniz rule
and whether the number of limit cycles of `X` is bounded by the codimension of the range of `D̃_X`,
the author isolates the following concrete yes/no question (the Moyal analogue of the Rolle-type
lemma that `D_X(f)` always vanishes somewhere on any periodic orbit for every real-valued smooth
function `f`):

  In particular, is the following statement true?
  For a limit cycle `γ` of a polynomial vector field `X` on the plane and for a smooth function `f`
  on `ℝ²`, there is a point `p` on `γ` such that `D̃_X(f)(p) = 0`.

Conventions:
* Polynomial components `P, Q ∈ ℝ[x, y]` are represented as `MvPolynomial (Fin 2) ℝ`, evaluated at
  `p = (x, y) ∈ ℝ × ℝ` via `![p.1, p.2]`.
* A limit cycle `γ ⊆ ℝ²` of `P ∂_x + Q ∂_y` is an isolated nontrivial periodic orbit: `γ` is the
  trace of a `T`-periodic integral curve `c : ℝ → ℝ²` (`T > 0`) with nowhere-vanishing velocity,
  and admits an open neighborhood `U ⊇ γ` containing no other nontrivial periodic orbit.
* A smooth function `f` on `ℝ²` is a real-valued `C^∞` function (`ContDiff ℝ ∞ f`), matching the
  commutative baseline `D_X(f)(p) = 0` cited in the post (which fails trivially for complex-valued
  functions such as `x + i y` on the unit circle).
* `*` is the canonical Groenewold–Moyal star product on `ℝ²` with `ħ = 1` (coefficient
  `((i / 2)^k / k!)` times the `k`-th Poisson bidifferential power `Π^k`); any nonzero real value of
  `ħ` is equivalent via linear rescaling of `ℝ²` (and complex conjugation when `ħ < 0`). Because
  `P` and `Q` are polynomials, all terms above their total degree vanish identically for every
  smooth `f`. Both operator orderings proposed in the post (`f_x * P + f_y * Q` and
  `P * f_x + Q * f_y`) are included via disjunction so that the statement holds if either ordering
  has the conjectured zero property.
-/

namespace OMA.S_mo_169315

/-- Evaluation of a real bivariate polynomial `P ∈ ℝ[x, y]` at `p = (x, y) ∈ ℝ²`. -/
noncomputable def evalPoly (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] P

/-- The planar polynomial vector field `(P(x, y), Q(x, y))` on `ℝ²`. -/
noncomputable def polyVecField (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (evalPoly P p, evalPoly Q p)

/-- A subset `γ ⊆ ℝ²` is a nontrivial periodic orbit of `P ∂_x + Q ∂_y` if it is the range of a
`T`-periodic integral curve `c : ℝ → ℝ²` with `T > 0` and nowhere-vanishing velocity. -/
def IsPeriodicOrbit (P Q : MvPolynomial (Fin 2) ℝ) (γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (c : ℝ → ℝ × ℝ) (T : ℝ),
    0 < T ∧
    Function.Periodic c T ∧
    (∀ t : ℝ, HasDerivAt c (polyVecField P Q (c t)) t) ∧
    (∀ t : ℝ, polyVecField P Q (c t) ≠ (0, 0)) ∧
    γ = Set.range c

/-- A subset `γ ⊆ ℝ²` is a limit cycle of `P ∂_x + Q ∂_y` if it is an isolated nontrivial periodic
orbit in `ℝ²`. -/
def IsLimitCycle (P Q : MvPolynomial (Fin 2) ℝ) (γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit P Q γ ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ γ ⊆ U ∧
      ∀ γ' : Set (ℝ × ℝ), IsPeriodicOrbit P Q γ' → γ' ⊆ U → γ' = γ

/-- Lift of a real-valued function on `ℝ²` to `ℂ`. -/
noncomputable def ofRealFn (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℂ :=
  fun p => (g p : ℂ)

/-- Partial derivative `∂g/∂x` of `g : ℝ² → ℂ`. -/
noncomputable def partialX (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun x : ℝ => g (x, p.2)) p.1

/-- Partial derivative `∂g/∂y` of `g : ℝ² → ℂ`. -/
noncomputable def partialY (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun y : ℝ => g (p.1, y)) p.2

/-- Iterated mixed partial derivative `∂^(a+b) g / (∂x^a ∂y^b)` of `g : ℝ² → ℂ`. -/
noncomputable def mixedPartial (a b : ℕ) (g : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  partialX^[a] (partialY^[b] g)

/-- The `k`-th Poisson bidifferential power `Π^k(A, B)` on `ℝ²`. -/
noncomputable def moyalBidiff (k : ℕ) (A B : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : ℂ) ^ j) * (Nat.choose k j : ℂ) *
      mixedPartial (k - j) j A p * mixedPartial j (k - j) B p

/-- The canonical Groenewold–Moyal star product `(A * B)(p)` on `ℝ²` (`ħ = 1`). -/
noncomputable def moyalStar (A B : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑' k : ℕ, (((Complex.I / 2) ^ k) / (Nat.factorial k : ℂ)) * moyalBidiff k A B p

/-- Right Moyal action `(f_x * P + f_y * Q)(p)` of `X = P ∂_x + Q ∂_y` on `f : ℝ² → ℝ`. -/
noncomputable def moyalActionRight
    (P Q : MvPolynomial (Fin 2) ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  moyalStar (partialX (ofRealFn f)) (ofRealFn (evalPoly P)) p +
    moyalStar (partialY (ofRealFn f)) (ofRealFn (evalPoly Q)) p

/-- Left Moyal action `(P * f_x + Q * f_y)(p)` of `X = P ∂_x + Q ∂_y` on `f : ℝ² → ℝ`. -/
noncomputable def moyalActionLeft
    (P Q : MvPolynomial (Fin 2) ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  moyalStar (ofRealFn (evalPoly P)) (partialX (ofRealFn f)) p +
    moyalStar (ofRealFn (evalPoly Q)) (partialY (ofRealFn f)) p

theorem main :
    (∀ (P Q : MvPolynomial (Fin 2) ℝ) (γ : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ),
      IsLimitCycle P Q γ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∃ p ∈ γ, moyalActionRight P Q f p = 0) ∨
    (∀ (P Q : MvPolynomial (Fin 2) ℝ) (γ : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ),
      IsLimitCycle P Q γ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∃ p ∈ γ, moyalActionLeft P Q f p = 0) := by
  sorry

end OMA.S_mo_169315
