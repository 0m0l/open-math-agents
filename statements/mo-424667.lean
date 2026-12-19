import Mathlib

namespace OMA.S_mo_424667

open Filter Topology Set MeasureTheory

abbrev Field := ℝ → ℝ → ℝ → ℝ

def channel : Set ℝ := Icc (-1) 1

def cell (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ channel

-- At time zero use the right derivative. No smallness bound is imposed
-- on the initial velocity or its spatial derivatives.
def velocityJet (f : Field) (x y t ft fx fy fxx fyy : ℝ) : Prop :=
  HasDerivWithinAt (f x y) ft (Ici 0) t ∧
  HasDerivAt (fun a => f a y t) fx x ∧
  HasDerivAt (fun b => f x b t) fy y ∧
  HasDerivAt (deriv (fun a => f a y t)) fxx x ∧
  HasDerivAt (deriv (fun b => f x b t)) fyy y

def equations (ν : ℝ) (u v p : Field) : Prop :=
  ∀ x : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
    ∃ ut ux uy uxx uyy vt vx vy vxx vyy px py : ℝ,
      velocityJet u x y t ut ux uy uxx uyy ∧
      velocityJet v x y t vt vx vy vxx vyy ∧
      HasDerivAt (fun a => p a y t) px x ∧
      HasDerivAt (fun b => p x b t) py y ∧
      ut + u x y t * ux + v x y t * uy = -px + ν * (uxx + uyy) ∧
      vt + u x y t * vx + v x y t * vy = -py + ν * (vxx + vyy) ∧
      ux + vy = 0

def boundary (L : ℝ) (u v p : Field) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
    ContinuousOn (fun y => u x y t) channel ∧
    ContinuousOn (fun y => v x y t) channel ∧
    (∀ y ∈ channel, u (x + L) y t = u x y t ∧
      v (x + L) y t = v x y t ∧ p (x + L) y t = p x y t) ∧
    (∀ b : ℝ, b = -1 ∨ b = 1 →
      u x b t = b ∧ v x b t = 0 ∧
      HasDerivWithinAt (fun y => p x y t) 0 channel b)

-- Subtracting the instantaneous spatial mean selects zero as the
-- limiting pressure and cancels any additive function of time.
noncomputable def meanPressure (L : ℝ) (p : Field) (t : ℝ) : ℝ :=
  (∫ z in cell L, p z.1 z.2 t) / (2 * L)

-- The source asks for evidence for the following 2D conjecture.
-- It leaves the topology unspecified. We use spatial L² decay on one
-- period, so the velocity term measures perturbation kinetic energy.
-- Continuity of positive-time slices makes all these integrals finite.
theorem main : ∀ (ν L : ℝ), 0 < ν → 0 < L → ∀ (u v p : Field),
    equations ν u v p → boundary L u v p →
    (∀ t : ℝ, 0 < t →
      ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2 t) (cell L) ∧
      ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2 t) (cell L) ∧
      ContinuousOn (fun z : ℝ × ℝ => p z.1 z.2 t) (cell L)) →
    Tendsto (fun t => ∫ z in cell L,
      (u z.1 z.2 t - z.2) ^ 2 + (v z.1 z.2 t) ^ 2 +
      (p z.1 z.2 t - meanPressure L p t) ^ 2) atTop (𝓝 0) := by sorry

end OMA.S_mo_424667
