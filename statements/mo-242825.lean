import Mathlib
/-! # Can a Hamiltonian perturbation map a submanifold to another?
https://mathoverflow.net/questions/242825

In standard symplectic R⁴ with form da ∧ db + dc ∧ dd, deform the
surface by (x,y) ↦ (exp x,y,t*x,0). The coefficient of the pullback
form in dx ∧ dy is the sum of the two coordinate Jacobians below.
Even an ambient homeomorphism between the endpoint surfaces is impossible. -/
namespace OMA.S_mo_242825
abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
noncomputable def F (t : ℝ) (p : ℝ × ℝ) : V := ((Real.exp p.1,p.2),(t*p.1,0))
def omega (u v : V) : ℝ := u.1.1*v.1.2-u.1.2*v.1.1 + (u.2.1*v.2.2-u.2.2*v.2.1)
theorem main : ContDiff ℝ ⊤ (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) ∧
    (∀ t : ℝ, Topology.IsEmbedding (F t) ∧ ∀ p, 0 < omega (fderiv ℝ (F t) p (1,0)) (fderiv ℝ (F t) p (0,1))) ∧
    ¬ ∃ h : V ≃ₜ V, h '' Set.range (F 0) = Set.range (F 1) := by sorry
end OMA.S_mo_242825
