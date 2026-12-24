import Mathlib

namespace OMA.S_mo_267520

abbrev Phase := ℝ × ℝ

def omega (u v : Phase) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A smooth symplectic coordinate change, with a specified smooth inverse. -/
def SymplecticChange (C D : Phase → Phase) : Prop :=
  Function.LeftInverse D C ∧ Function.RightInverse D C ∧
  ContDiff ℝ (⊤ : ℕ∞) C ∧ ContDiff ℝ (⊤ : ℕ∞) D ∧
  ∀ x u v, omega (fderiv ℝ C x u) (fderiv ℝ C x v) = omega u v

noncomputable def a (t : ℝ) : ℝ := Real.smoothTransition t
noncomputable def b (t : ℝ) : ℝ := deriv a t
noncomputable def H (t _q p : ℝ) : ℝ := p ^ 2 / 2 + b t * p
def free (t : ℝ) (x : Phase) : Phase := (x.1 + t * x.2, x.2)
noncomputable def trajectory (x : Phase) (t : ℝ) : Phase :=
  (x.1 + t * x.2 + a t, x.2)
def S (x : Phase) : Phase := (x.1 + 1, x.2)
def C (x : Phase) : Phase := -x

/-- Title: Classical analogue of the theorem of equivalence of the S-matrix.
Source: https://mathoverflow.net/questions/267520

Counterexample to literal invariance. These are Hamiltonian trajectories which
agree exactly with free incoming and outgoing trajectories outside [0,1]. Their
scattering map S changes under the canonical reparametrization C = -Id, whose
transformed map is C ∘ S ∘ C⁻¹ rather than S. -/
theorem main :
  ContDiff ℝ (⊤ : ℕ∞) a ∧
  (∀ t, t < 0 ∨ 1 < t → b t = 0) ∧
  (∀ x t,
    HasDerivAt (fun s => (trajectory x s).1)
      (deriv (fun p => H t (trajectory x t).1 p) (trajectory x t).2) t ∧
    HasDerivAt (fun s => (trajectory x s).2)
      (-deriv (fun q => H t q (trajectory x t).2) (trajectory x t).1) t) ∧
  (∀ x t, t ≤ 0 → trajectory x t = free t x) ∧
  (∀ x t, 1 ≤ t → trajectory x t = free t (S x)) ∧
  SymplecticChange C C ∧
  (C ∘ S ∘ C ≠ S) := by sorry

end OMA.S_mo_267520
