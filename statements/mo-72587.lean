import Mathlib

/-!
Source: https://mathoverflow.net/questions/72587

The question asks for the dressing action of the dual of a Poisson–Lie group
whose orbits are the symplectic leaves, and asks whether left dressing vector
fields are Hamiltonian. In the stated generality there need not be a global
dressing action, and left dressing fields need not be Hamiltonian.

The exact claim formalized here is that a real two-dimensional Poisson–Lie
group has a left dressing vector field which is neither complete nor
Hamiltonian. A global dressing action must integrate that field along its
one-parameter subgroup for all real times. Thus incompleteness rules out the
global action in the first question, before imposing its orbit condition.

We use a global chart on the plane. In dimension two every smooth bivector
is Poisson since its Schouten square is a trivector. The scalar function
`coeff` is the coefficient of the standard coordinate bivector.
-/

namespace OMA.S_mo_72587
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def e₁ : Plane := (1, 0)
def e₂ : Plane := (0, 1)

structure PlaneLieGroup where
  mul : Plane → Plane → Plane
  inv : Plane → Plane
  one : Plane
  assoc : ∀ p q r, mul (mul p q) r = mul p (mul q r)
  one_mul : ∀ p, mul one p = p
  mul_one : ∀ p, mul p one = p
  inv_mul : ∀ p, mul (inv p) p = one
  mul_inv : ∀ p, mul p (inv p) = one
  smooth_mul : ContDiff ℝ ∞ (fun p : Plane × Plane => mul p.1 p.2)
  smooth_inv : ContDiff ℝ ∞ inv

def determinant (A : Plane →L[ℝ] Plane) : ℝ :=
  (A e₁).1 * (A e₂).2 - (A e₂).1 * (A e₁).2

structure MultiplicativeBivector (G : PlaneLieGroup) where
  coeff : Plane → ℝ
  smooth_coeff : ContDiff ℝ ∞ coeff
  multiplicative : ∀ p q,
    coeff (G.mul p q) =
      determinant (fderiv ℝ (G.mul p) q) * coeff q +
      determinant (fderiv ℝ (fun r => G.mul r q) p) * coeff p

abbrev OneForm := Plane → (Plane →L[ℝ] ℝ)

def SmoothLeftInvariant (G : PlaneLieGroup) (α : OneForm) : Prop :=
  ContDiff ℝ ∞ (fun p => α p e₁) ∧
  ContDiff ℝ ∞ (fun p => α p e₂) ∧
  ∀ p q v, α (G.mul p q) (fderiv ℝ (G.mul p) q v) = α q v

-- The sharp map uses the convention η(π♯ ξ) = π(ξ, η).
def sharp (b : ℝ) (ξ : Plane →L[ℝ] ℝ) : Plane :=
  (-b * ξ e₂, b * ξ e₁)

def Complete (X : Plane → Plane) : Prop :=
  ∀ p, ∃ c : ℝ → Plane, c 0 = p ∧ ∀ t, HasDerivAt c (X (c t)) t

def Hamiltonian {G : PlaneLieGroup} (π : MultiplicativeBivector G)
    (X : Plane → Plane) : Prop :=
  ∃ H : Plane → ℝ, ContDiff ℝ ∞ H ∧ ∀ p, sharp (π.coeff p) (fderiv ℝ H p) = X p

theorem main :
    ∃ (G : PlaneLieGroup) (π : MultiplicativeBivector G) (α : OneForm),
      SmoothLeftInvariant G α ∧
      ¬ Complete (fun p => sharp (π.coeff p) (α p)) ∧
      ¬ Hamiltonian π (fun p => sharp (π.coeff p) (α p)) := by
  sorry

end OMA.S_mo_72587
