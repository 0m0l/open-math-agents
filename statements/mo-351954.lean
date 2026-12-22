import Mathlib

/-! # Can one relate the connection expression with some characteristic class?
https://mathoverflow.net/questions/351954

Use the global translation frame on the square torus `ℝ²/ℤ²`. Smooth metric
coefficients lift to doubly periodic smooth functions, and conversely descend
from such functions. Throughout, `X=∂x` and `Y=∂y` are the same global fields,
so that `[X,Y]=0` for both metrics. -/
namespace OMA.S_mo_351954

abbrev P := ℝ × ℝ

def TorusCoeff (f : P → ℝ) : Prop := ContDiff ℝ ⊤ f ∧
  (∀ x y, f (x+1,y) = f (x,y)) ∧ (∀ x y, f (x,y+1) = f (x,y))

/-- The coefficients `(g₁₁,g₁₂,g₂₂)` of a smooth Riemannian torus metric. -/
structure Metric where
  E : P → ℝ
  F : P → ℝ
  G : P → ℝ
  regE : TorusCoeff E
  regF : TorusCoeff F
  regG : TorusCoeff G
  pos : ∀ p, 0 < E p
  detPos : ∀ p, 0 < E p * G p - F p ^ 2

noncomputable section

def Metric.pair (m : Metric) (p v w : P) : ℝ :=
  m.E p * v.1 * w.1 + m.F p * (v.1*w.2 + v.2*w.1) + m.G p * v.2 * w.2

/-- Multiplication by the inverse metric matrix. -/
def Metric.sharp (m : Metric) (p : P) (a b : ℝ) : P :=
  let D := m.E p * m.G p - m.F p ^ 2
  ((m.G p * a - m.F p * b)/D, (m.E p * b - m.F p * a)/D)

def dx (f : P → ℝ) (p : P) := deriv (fun x => f (x,p.2)) p.1
def dy (f : P → ℝ) (p : P) := deriv (fun y => f (p.1,y)) p.2

/-- The Levi-Civita derivative `∇ₓX` from the Koszul formula in the
commuting frame: `2 g(∇ᵢ∂ⱼ,∂ₖ)=∂ᵢgⱼₖ+∂ⱼgᵢₖ-∂ₖgᵢⱼ`. -/
def Metric.XX (m : Metric) (p : P) := m.sharp p (dx m.E p / 2) (dx m.F p - dy m.E p / 2)
/-- The Levi-Civita derivative `∇ᵧY`. -/
def Metric.YY (m : Metric) (p : P) := m.sharp p (dy m.F p - dx m.G p / 2) (dy m.G p / 2)
/-- The Levi-Civita derivative `∇ₓY=∇ᵧX`. -/
def Metric.XY (m : Metric) (p : P) := m.sharp p (dy m.E p / 2) (dx m.G p / 2)

def Metric.density (m : Metric) (p : P) :=
  (m.pair p (m.XX p) (m.YY p) - m.pair p (m.XY p) (m.XY p)) *
    Real.sqrt (m.E p * m.G p - m.F p ^ 2)

/-- Integrate against Riemannian area using a unit fundamental square. -/
def Metric.number (m : Metric) := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, m.density (x,y)

/-- The integral need not vanish and is not a characteristic number of the
underlying tangent bundle: it takes different values even with the torus
and the commuting fields held fixed. -/
theorem main : ∃ g h : Metric, g.number = 0 ∧ h.number < 0 := by sorry
end
end OMA.S_mo_351954
