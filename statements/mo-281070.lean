import Mathlib

/-!
Source: https://mathoverflow.net/questions/281070

The source asks: Are there other known structures whose deformation complex admits
a 3-Gerstenhaber algebra structure on cohomology? We give the Lie bialgebra example. Take the two-dimensional rational vector space V with zero Lie bracket
and zero Lie cobracket, concentrated in cohomological degree zero.

Use the big bracket deformation complex (including the (1,1) term for infinitesimal
changes of basis). Before shifting the bracket to degree zero, its cochains are
the positive bidegree part of the graded symmetric algebra on V[-1] ⊕ V*[-1],
equivalently ⊕_{p,q ≥ 1} (∧^p V ⊗ ∧^q V*) in degree p + q. Its differential is
the bracket with the sum of the structure tensors, which is zero here. See
Kravchenko, https://arxiv.org/abs/math/0601301, Proposition 7 and the differential
following its proof. See also Ginot–Yalin, https://arxiv.org/abs/1606.01504, Definition 7.1, for the
positive bidegree construction with the exterior product and evaluation bracket.

On cohomology, the degree zero exterior product and degree −2 evaluation bracket
satisfy graded commutativity, associativity, graded skew symmetry, Jacobi and
Leibniz. Both operations are nonzero in this example. We use the nonunital
convention for 3-Gerstenhaber algebras.
-/

namespace OMA.S_mo_281070

open scoped BigOperators

/-- A mask records an ordered exterior monomial on e₀, e₁, e₀*, e₁*.
Keep exactly the masks having at least one vector and at least one covector. -/
def monomialMask : Fin 9 → ℕ := ![5, 6, 7, 9, 10, 11, 13, 14, 15]

def letters (a : ℕ) : List ℕ :=
  (List.range 4).filter a.testBit

def degree (i : Fin 9) : ℤ := (letters (monomialMask i)).length

abbrev Cochains := Fin 9 → ℚ

def differential : Cochains →ₗ[ℚ] Cochains := 0

/-- All cochains are cycles for this zero differential. -/
abbrev Cohomology := Cochains ⧸ LinearMap.range differential

def coordinates : Cohomology ≃ₗ[ℚ] Cochains :=
  Submodule.quotEquivOfEqBot (LinearMap.range differential) (by simp [differential])

def Homogeneous (d : ℤ) (x : Cochains) : Prop :=
  ∀ i, degree i ≠ d → x i = 0

def koszulSign (p q : ℤ) : ℚ :=
  if (p * q) % 2 = 0 then 1 else -1

def sign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

def wedgeCoeff (a b c : ℕ) : ℤ :=
  if a &&& b = 0 ∧ a ||| b = c then
    sign ((letters a).foldl
      (fun count i => count + ((letters b).filter (· < i)).length) 0)
  else 0

def contractionCoeff (i a : ℕ) : ℤ :=
  if a.testBit i then sign (((letters a).filter (· < i)).length) else 0

/-- Extend {eᵢ,eⱼ*} = δᵢⱼ and zero on pairs of the same kind by the graded
Leibniz rule. Each term deletes a paired letter before taking the exterior product. -/
def bracketCoeff (a b c : ℕ) : ℤ :=
  sign ((letters a).length + 1) *
    ∑ i : Fin 2,
      (contractionCoeff i a * contractionCoeff (i.val + 2) b *
        wedgeCoeff (a - 2 ^ i.val) (b - 2 ^ (i.val + 2)) c +
      contractionCoeff (i.val + 2) a * contractionCoeff i b *
        wedgeCoeff (a - 2 ^ (i.val + 2)) (b - 2 ^ i.val) c)

def evaluate (coeff : ℕ → ℕ → ℕ → ℤ) (x y : Cochains) : Cochains :=
  fun k => ∑ i : Fin 9, ∑ j : Fin 9, x i * y j *
    (coeff (monomialMask i) (monomialMask j) (monomialMask k) : ℚ)

structure IsThreeGerstenhaber
    (mul br : Cohomology →ₗ[ℚ] Cohomology →ₗ[ℚ] Cohomology) : Prop where
  mul_degree {p q : ℤ} {x y : Cohomology} :
    Homogeneous p (coordinates x) → Homogeneous q (coordinates y) →
      Homogeneous (p + q) (coordinates (mul x y))
  br_degree {p q : ℤ} {x y : Cohomology} :
    Homogeneous p (coordinates x) → Homogeneous q (coordinates y) →
      Homogeneous (p + q - 2) (coordinates (br x y))
  comm {p q : ℤ} {x y : Cohomology} :
    Homogeneous p (coordinates x) → Homogeneous q (coordinates y) →
      mul x y = koszulSign p q • mul y x
  assoc (x y z : Cohomology) :
    mul (mul x y) z = mul x (mul y z)
  skew {p q : ℤ} {x y : Cohomology} :
    Homogeneous p (coordinates x) → Homogeneous q (coordinates y) →
      br x y = -(koszulSign p q • br y x)
  jacobi {p q r : ℤ} {x y z : Cohomology} :
    Homogeneous p (coordinates x) → Homogeneous q (coordinates y) →
      Homogeneous r (coordinates z) →
      br x (br y z) = br (br x y) z + koszulSign p q • br y (br x z)
  leibniz {p q r : ℤ} {x y z : Cohomology} :
    Homogeneous p (coordinates x) → Homogeneous q (coordinates y) →
      Homogeneous r (coordinates z) →
      br x (mul y z) = mul (br x y) z + koszulSign p q • mul y (br x z)

theorem main :
    ∃ mul br : Cohomology →ₗ[ℚ] Cohomology →ₗ[ℚ] Cohomology,
      IsThreeGerstenhaber mul br ∧
      (∀ x y, coordinates (mul x y) = evaluate wedgeCoeff (coordinates x) (coordinates y)) ∧
      (∀ x y, coordinates (br x y) = evaluate bracketCoeff (coordinates x) (coordinates y)) ∧
      (∃ x y, mul x y ≠ 0) ∧ (∃ x y, br x y ≠ 0) := by
  sorry

end OMA.S_mo_281070
