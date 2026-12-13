import Mathlib
/-! # A counterexample for the real symplectic plane
https://mathoverflow.net/questions/158596

Coordinate presentations: the real metaplectic group consists of SL₂ matrices
with a holomorphic square root of cτ+d, with the automorphy-factor product.
The Jacobi group below uses the alternating-form coordinates on H(R²).
We compare on the Schrödinger model, using only its Heisenberg restriction;
thus no choice of Fourier-transform normalization for the lifts is needed.
-/
namespace OMA.S_mo_158596
abbrev Mat := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev Plane := Fin 2 → ℝ
noncomputable def mob (g : Mat) (u : ℂ) : ℂ := ((g.1 0 0 : ℂ)*u + g.1 0 1) / ((g.1 1 0 : ℂ)*u + g.1 1 1)
structure Lift where
  g : Mat
  j : ℂ → ℂ
  hol : DifferentiableOn ℂ j {u | 0 < u.im}
  root : ∀ u : ℂ, 0 < u.im → j u ^ 2 = (g.1 1 0 : ℂ)*u + g.1 1 1
  outside : ∀ u : ℂ, u.im ≤ 0 → j u = 0
structure Jacobi (G : Type) [Group G] where
  coord : G ≃ Lift × Plane × ℝ
  matrix_mul : ∀ k l, (coord (k*l)).1.g = (coord k).1.g * (coord l).1.g
  factor_mul : ∀ k l (u : ℂ), 0 < u.im → (coord (k*l)).1.j u = (coord k).1.j (mob (coord l).1.g u) * (coord l).1.j u
  vector_mul : ∀ k l, (coord (k*l)).2.1 = (coord k).2.1 + (coord k).1.g.1.mulVec (coord l).2.1
  central_mul : ∀ k l, let v := (coord k).2.1; let w := (coord k).1.g.1.mulVec (coord l).2.1; (coord (k*l)).2.2 = (coord k).2.2 + (coord l).2.2 + (v 0*w 1-v 1*w 0)/2

abbrev Sch := SchwartzMap ℝ ℂ
/-- Schrödinger restriction, written for the identity metaplectic component. -/
def WeilRestriction {G : Type} [Group G] (J : Jacobi G) (ψ : AddChar ℝ ℂ) (ω : Representation ℂ G Sch) : Prop :=
  ∀ (v : Plane) (t : ℝ) (f : Sch) (x : ℝ), ω (J.coord.symm ((J.coord 1).1,v,t)) f x = ψ (t + v 1 * (x + v 0/2)) * f (x + v 0)

theorem main : ∀ (G : Type) [Group G] (J : Jacobi G), ∃ ρ : Representation ℂ G ℂ,
  (∀ S : Submodule ℂ ℂ, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) ∧
  ∀ (ψ : AddChar ℝ ℂ) (ω : Representation ℂ G Sch), Continuous ψ → ψ ≠ 1 → WeilRestriction J ψ ω → ¬ ∃ e : ℂ ≃ₗ[ℂ] Sch, ∀ g v, e (ρ g v) = ω g (e v) := by sorry
end OMA.S_mo_158596
