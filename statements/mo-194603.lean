import Mathlib

/-!
# The initial Bierstone–Milman invariant need not give Whitney strata

Source: https://mathoverflow.net/questions/194603
Credit: @kent234535

The counterexample is the irreducible hypersurface
`x^2z+t z^3+x^4=0` over the complex numbers. The marked-ideal computation
uses Corollary 4.1 and equation (4.1) of Bierstone–Milman,
“Functoriality in resolution of singularities”
(https://arxiv.org/abs/math/0702375).
There are no exceptional divisors in year zero. The first contact coordinate
is half the second x-derivative. Restricting all jets of lengths at most zero,
one, and two to that contact gives the three ideals in the weight-six sum.
The canonical map from the principal open neighborhood to each local ring
gives the coefficient germ. Its generator has order six along the second
contact and the next coefficient ideal vanishes. These calculations give
the values (1,0,infinity) and (3,0,1,0,infinity) on the two level sets.
Whitney (b) is tested using the distance from the secant displacement to the
actual tangent space divided by the length of the displacement.
-/

namespace OMA.S_mo_194603.WhitneyAlgebra

open MvPolynomial

noncomputable section

abbrev Ambient := MvPolynomial (Fin 3) ℂ
abbrev Contact := MvPolynomial (Fin 2) ℂ

def x : Ambient := X 0
def z : Ambient := X 1
def t : Ambient := X 2

def a : Contact := X 0
def b : Contact := X 1

def original : Ambient := x ^ 2 * z + t * z ^ 3 + x ^ 4

def shifted : Ambient :=
  t * z ^ 3 - C 18 * t * x ^ 2 * z ^ 2 +
    (x ^ 2 + C 108 * t * x ^ 4) * z - C 5 * x ^ 4 - C 216 * t * x ^ 6

def toNewCoordinates : Ambient →ₐ[ℂ] Ambient :=
  aeval ![x, z - 6 * x ^ 2, t]

def fromNewCoordinates : Ambient →ₐ[ℂ] Ambient :=
  aeval ![x, z + 6 * x ^ 2, t]

def onContact : Ambient →ₐ[ℂ] Contact := aeval ![a, 0, b]

def openFactor : Contact := 1 + 108 * b * a ^ 2

abbrev Neighbourhood := Localization.Away openFactor
def loc : Contact →+* Neighbourhood := algebraMap Contact Neighbourhood
def localX : Neighbourhood := loc a

def r (f : Ambient) : Neighbourhood := loc (onContact f)

def derivatives₀ : Ideal Neighbourhood :=
  Ideal.span {r shifted}

def derivatives₁ : Ideal Neighbourhood :=
  derivatives₀ ⊔ Ideal.span (Set.range fun i : Fin 3 => r (pderiv i shifted))

def derivatives₂ : Ideal Neighbourhood :=
  derivatives₁ ⊔ Ideal.span (Set.range fun ij : Fin 3 × Fin 3 =>
    r (pderiv ij.1 (pderiv ij.2 shifted)))

def coefficientIdeal : Ideal Neighbourhood :=
  derivatives₀ ^ 2 ⊔ derivatives₁ ^ 3 ⊔ derivatives₂ ^ 6

/-- Iterated coordinate derivatives on the polynomial coordinate ring. -/
def jet {ι : Type} : List ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ
  | [], f => f
  | i :: rest, f => pderiv i (jet rest f)

/-- The characteristic-zero differential description of order at a point. -/
def orderAt {ι : Type} (u : ι → ℂ) (f : MvPolynomial ι ℂ) (k : ℕ) : Prop :=
  (∀ l : List ι, l.length < k → eval u (jet l f) = 0) ∧
    ∃ l : List ι, l.length = k ∧ eval u (jet l f) ≠ 0

def terminalRestriction : Contact →ₐ[ℂ] MvPolynomial Unit ℂ := aeval ![0, (X () : MvPolynomial Unit ℂ)]

def terminalIdeal : Ideal (MvPolynomial Unit ℂ) :=
  Ideal.span (Set.range fun l : {l : List (Fin 2) // l.length < 6} =>
    terminalRestriction (jet l.1 (a ^ 6)))

def axisMaximal (s : ℂ) : Ideal Contact := RingHom.ker (eval ![0, s])

instance axisMaximal_isPrime (s : ℂ) : (axisMaximal s).IsPrime :=
  RingHom.ker_isPrime (eval ![0, s])

abbrev Germ (s : ℂ) := Localization.AtPrime (axisMaximal s)

def restrictionToGerm (s : ℂ) : Neighbourhood →+* Germ s :=
  IsLocalization.Away.lift openFactor
    (g := algebraMap Contact (Germ s))
    (IsLocalization.map_units (Germ s) (⟨openFactor, by
      change openFactor ∉ axisMaximal s
      simp [axisMaximal, openFactor, a, b]⟩ : (axisMaximal s).primeCompl))

end

end OMA.S_mo_194603.WhitneyAlgebra

namespace OMA.S_mo_194603.WhitneyGeometry

noncomputable section

open Filter
open scoped Topology

abbrev Point := ℂ × ℂ × ℂ

def equation (p : Point) : ℂ :=
  p.1 ^ 2 * p.2.1 + p.2.2 * p.2.1 ^ 3 + p.1 ^ 4

def axis : Set Point := {p | p.1 = 0 ∧ p.2.1 = 0}

/-- Tangent velocities of differentiable curves in the actual hypersurface. -/
def curveTangent (p : Point) : Set Point :=
  {v | ∃ g : ℂ → Point, g 0 = p ∧ HasDerivAt g v 0 ∧
    ∀ᶠ w in 𝓝 0, equation (g w) = 0}

/-- The metric formulation of Whitney (b), using a norm on the ambient complex vector space. -/
def WhitneyBAt (high low : Set Point) (q₀ : Point) : Prop :=
  ∀ (p q : ℕ → Point),
    (∀ n, p n ∈ high) → (∀ n, q n ∈ low) → (∀ n, p n ≠ q n) →
    Tendsto p atTop (𝓝 q₀) → Tendsto q atTop (𝓝 q₀) →
    Tendsto (fun n => Metric.infDist (p n - q n) (curveTangent (p n)) / ‖p n - q n‖)
      atTop (𝓝 0)

end

end OMA.S_mo_194603.WhitneyGeometry

namespace OMA.S_mo_194603.WhitneyCounterexample

open Filter
open scoped Topology
open WhitneyGeometry WhitneyAlgebra

noncomputable section

def coordinates (p : Point) : Fin 3 → ℂ := ![p.1, p.2.1, p.2.2]

def hypersurfaceOrder (n : ℕ) : Set Point :=
  {p | equation p = 0 ∧ orderAt (coordinates p) original n}

abbrev Invariant := List (WithTop ℚ)

def smoothOrderIdeal : Ideal Ambient := Ideal.span {original}

def smoothRestriction : Ambient →+* Ambient ⧸ smoothOrderIdeal :=
  Ideal.Quotient.mk smoothOrderIdeal

def smoothTerminal : Ideal (Ambient ⧸ smoothOrderIdeal) :=
  Ideal.span {smoothRestriction original}

def regularValue : Invariant := [1, 0, ⊤]

def residualValue (residualOrder : ℕ) : Invariant :=
  [3, 0, ((residualOrder : ℚ) / 6 : ℚ), 0, ⊤]

/-- The year-zero recursion on this hypersurface. The two zero entries are counts of
exceptional divisors. At an order-one point the smooth contact is the hypersurface itself.
At order three the first coefficient ideal has mark six and is presented in the germ by
`a ^ 6`, so its order divided by six is the next entry. The terminal value is infinity
when the restricted coefficient ideal vanishes. -/
def yearZeroValue (p : Point) (value : Invariant) : Prop :=
  (p ∈ hypersurfaceOrder 1 ∧ smoothTerminal = ⊥ ∧ value = regularValue) ∨
    (p ∈ hypersurfaceOrder 3 ∧
      Ideal.map (restrictionToGerm p.2.2) coefficientIdeal =
        Ideal.span {algebraMap Contact (Germ p.2.2) (a ^ 6)} ∧
      terminalIdeal = ⊥ ∧
      ∃ m, orderAt ![0, p.2.2] (a ^ 6) m ∧ value = residualValue m)

end

end OMA.S_mo_194603.WhitneyCounterexample

namespace OMA.S_mo_194603

open WhitneyAlgebra WhitneyGeometry WhitneyCounterexample

noncomputable section

/-- The year-zero invariant gives two level sets that fail the Whitney (b) condition. -/
theorem main :
    Irreducible original ∧
    (∀ p : Point, MvPolynomial.eval (coordinates p) original = equation p) ∧
    (toNewCoordinates.comp fromNewCoordinates = AlgHom.id ℂ Ambient) ∧
    (fromNewCoordinates.comp toNewCoordinates = AlgHom.id ℂ Ambient) ∧
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 original) = 2 * (z + 6 * x ^ 2)) ∧
    (toNewCoordinates original = shifted) ∧
    (∀ p : Point, MvPolynomial.eval ![p.1, p.2.1 + 6 * p.1 ^ 2, p.2.2] shifted = equation p) ∧
    (∀ q : Ambient, ∀ u s : ℂ,
      MvPolynomial.eval ![u, s] (onContact q) = MvPolynomial.eval ![u, 0, s] q) ∧
    (∀ s : ℂ, Ideal.map (restrictionToGerm s) coefficientIdeal =
      Ideal.span {algebraMap Contact (Germ s) (a ^ 6)}) ∧
    (jet (List.replicate 5 (0 : Fin 2)) (a ^ 6) = 720 * a) ∧
    terminalIdeal = ⊥ ∧
    (∀ p : Point, equation p = 0 → ∃! v : Invariant, yearZeroValue p v) ∧
    ({p | yearZeroValue p regularValue} = {p | equation p = 0 ∧ p ∉ axis}) ∧
    ({p | yearZeroValue p [3, 0, 1, 0, ⊤]} = axis) ∧
    ¬ WhitneyBAt {p | yearZeroValue p regularValue} {p | yearZeroValue p [3, 0, 1, 0, ⊤]} 0 := by
  sorry

end

end OMA.S_mo_194603
