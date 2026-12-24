import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Does having half as many symmetry parameters as phase dimensions
suffice to obtain a Liouville system from the moment map? No.
Use the effective cotangent lift of the affine group of the real line
on the first canonical pair of R^4. The coordinates (a,b), a ≠ 0, are
global coordinates on this open two-dimensional Lie group. All action
formulas are rational with nonvanishing denominators on their domains.

We verify the action law, effectiveness, symplectic differential,
coadjoint transformation law, and the defining Hamiltonian identity
for every infinitesimal generator by differentiating the action and the
moment pairing. The moment components have independent differentials
on p ≠ 0 but do not commute there. Even allowing arbitrary smooth
functions of the two moment coordinates cannot yield independent
commuting integrals anywhere. No claim is made about integrability
using additional observables not supplied by the moment map.
-/

namespace OMA.S_mo_290277
noncomputable section

abbrev Phase := (ℝ × ℝ) × (ℝ × ℝ)

def act (a b : ℝ) (z : Phase) : Phase := ((a*z.1.1 + b, z.1.2/a), z.2)
def omega (u v : Phase) : ℝ :=
  u.1.1*v.1.2 - u.1.2*v.1.1 + u.2.1*v.2.2 - u.2.2*v.2.1
def J (z : Phase) : ℝ × ℝ := (z.1.1*z.1.2, z.1.2)

def gradient (F : Phase → ℝ) (z : Phase) : Phase :=
  ((deriv (fun t => F ((t,z.1.2), z.2)) z.1.1,
    deriv (fun t => F ((z.1.1,t), z.2)) z.1.2),
   (deriv (fun t => F (z.1,(t,z.2.2))) z.2.1,
    deriv (fun t => F (z.1,(z.2.1,t))) z.2.2))

def independent (u v : Phase) : Prop :=
  ∀ r s : ℝ, r • u + s • v = 0 → r = 0 ∧ s = 0

theorem main :
    (∀ a b : ℝ, a ≠ 0 →
      (∀ c d : ℝ, c ≠ 0 → ∀ z, act a b (act c d z) = act (a*c) (a*d+b) z) ∧
      (∀ z, act 1 0 z = z ∧ act a⁻¹ (-b/a) (act a b z) = z) ∧
      ((∀ z, act a b z = z) → a = 1 ∧ b = 0) ∧
      (∀ u v, omega (act a 0 u) (act a 0 v) = omega u v) ∧
      (∀ z, J (act a b z) = ((J z).1 + (b/a)*(J z).2,(J z).2/a))) ∧
    (∀ (r s : ℝ) (z u : Phase),
      let X : Phase := ((r*z.1.1+s,-r*z.1.2),(0,0))
      HasDerivAt (fun t : ℝ => act (1+t*r) (t*s) z) X 0 ∧
      HasDerivAt (fun t : ℝ => r*(J (z + t • u)).1 + s*(J (z + t • u)).2)
        (omega X u) 0) ∧
    (∀ z : Phase, z.1.2 ≠ 0 →
      let u := gradient (fun p => (J p).1) z
      let v := gradient (fun p => (J p).2) z
      independent u v ∧ omega u v = z.1.2) ∧
    (∀ (F G : ℝ × ℝ → ℝ) (z : Phase),
      let u := gradient (F ∘ J) z
      let v := gradient (G ∘ J) z
      omega u v = 0 → ¬ independent u v) := by
  sorry

end
end OMA.S_mo_290277
