import Mathlib

namespace OMA.S_mo_297087

/-!
The question asks whether a harmonic spinor on the base of a spin fibration
pulls back to a harmonic spinor when the horizontal metric is the pullback
of the base metric and the horizontal and vertical tangent spaces are orthogonal.

It need not. Use the standard spin structures on the Euclidean coordinate
spaces and the projection from three coordinates to the first two, with
the zero section. The base metric is Euclidean and the total metric is
dx² + dy² + exp(2x) dz². Both are written using the lengths of the coordinate
vectors. The first two Clifford matrices give the base spin representation,
and all three give the total-space representation. These trivializations
identify pullback of a base spinor with composition with the projection.

The operator below is the Levi-Civita spin Dirac operator in an orthonormal
frame obtained by rescaling the coordinate vectors. The bracket comes from
the derivatives of the rescaling, the connection coefficients from the
Koszul formula, and the spin connection from the Clifford action. A nonzero
constant spinor solves the base equation but its pullback has nonzero Dirac
derivative. The question page has no answer.
-/

noncomputable section

abbrev Coordinates (n : ℕ) := Fin n → ℝ
abbrev Spinor := Fin 2 → ℂ
abbrev CoordinateLengths (n : ℕ) := Fin n → Coordinates n → ℝ

def projection (p : Coordinates 3) : Coordinates 2 := ![p 0, p 1]

def zeroSection (q : Coordinates 2) : Coordinates 3 := ![q 0, q 1, 0]

def baseLengths : CoordinateLengths 2 := fun _ _ => 1

def totalLengths : CoordinateLengths 3 :=
  fun i p => if i = 2 then Real.exp (p 0) else 1

def partialDerivative {n : ℕ} (f : Coordinates n → ℝ)
    (i : Fin n) (p : Coordinates n) : ℝ :=
  deriv (fun t => f (Function.update p i t)) (p i)

def frameBracket {n : ℕ} (h : CoordinateLengths n)
    (p : Coordinates n) (i j k : Fin n) : ℝ :=
  (if k = i then partialDerivative (h i) j p else 0) / (h i p * h j p) -
  (if k = j then partialDerivative (h j) i p else 0) / (h i p * h j p)

def connectionCoefficient {n : ℕ} (h : CoordinateLengths n)
    (p : Coordinates n) (i j k : Fin n) : ℝ :=
  (frameBracket h p i j k - frameBracket h p j k i + frameBracket h p k i j) / 2

def gamma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

def baseGamma (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := gamma i.castSucc

def dirac {n : ℕ} (h : CoordinateLengths n)
    (c : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Coordinates n → Spinor) (p : Coordinates n) : Spinor :=
  ∑ i, (c i).mulVec
    ((fun a => deriv (fun t => ψ (Function.update p i t) a) (p i) / (h i p : ℂ)) +
      ∑ j, ∑ k, ((connectionCoefficient h p i j k : ℂ) / 4) •
        (c j).mulVec ((c k).mulVec (ψ p)))

theorem main :
    Function.LeftInverse projection zeroSection ∧
    (∀ p, totalLengths 0 p = baseLengths 0 (projection p) ∧
      totalLengths 1 p = baseLengths 1 (projection p) ∧ 0 < totalLengths 2 p) ∧
    ∃ ψ : Coordinates 2 → Spinor, ContDiff ℝ ⊤ ψ ∧
      (∀ q, dirac baseLengths baseGamma ψ q = 0) ∧
      ∃ p, dirac totalLengths gamma (ψ ∘ projection) p ≠ 0 := by
  sorry

end

end OMA.S_mo_297087
