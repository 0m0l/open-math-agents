import Mathlib
/-! # Variation of the Chern-Simons section by boundary parallel transport
https://mathoverflow.net/questions/321137

The moduli spaces and the Chern-Simons line with its parallel section are input
(their construction is not part of the question). Along a fixed smooth path
we specify the boundary connection in a moving unitary trivialization: its
coefficient is the pullback connection form evaluated on the path velocity.
-/
namespace OMA.S_mo_321137
open Set MeasureTheory

structure CSBoundaryData (MX MY : Type*) where
  restrict : MX → MY
  line : MY → Type*
  [norms : ∀ y, NormedAddCommGroup (line y)]
  [spaces : ∀ y, InnerProductSpace ℂ (line y)]
  action : (x : MX) → line (restrict x)

structure BoundaryFrame {MX MY : Type*} (D : CSBoundaryData MX MY) (path : ℝ → MX) where
  coord : ∀ t, letI := D.norms (D.restrict (path t)); letI := D.spaces (D.restrict (path t)); D.line (D.restrict (path t)) ≃ₗᵢ[ℂ] ℂ
  theta : ℝ → ℂ
  regular : Continuous theta
  unitary : ∀ t, (theta t).re = 0

/-- Vanishing covariant derivative of the section of the pullback line along the path. -/
def Parallel {MX MY : Type*} (D : CSBoundaryData MX MY) (p : ℝ → MX) (e : BoundaryFrame D p) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => e.coord u (D.action (p u)))
    (-e.theta t * e.coord t (D.action (p t))) (Icc 0 1) t

theorem main : ∀ (MX MY : Type*) (D : CSBoundaryData MX MY) (p : ℝ → MX) (e : BoundaryFrame D p), Parallel D p e → ∀ t ∈ Icc (0 : ℝ) 1,
  e.coord t (D.action (p t)) = Complex.exp (-(∫ u in (0 : ℝ)..t, e.theta u)) * e.coord 0 (D.action (p 0)) := by sorry
end OMA.S_mo_321137
