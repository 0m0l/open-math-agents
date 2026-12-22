import Mathlib

/-!
# Conformal change can destroy geodesic completeness on a compact indefinite manifold

Source: https://mathoverflow.net/questions/323363 (JS.)
Credit: @asieke
Background: M. Sánchez, An introduction to the completeness of compact
semi-Riemannian manifolds, §2.2, https://www.numdam.org/item/TSG_1994-1995__13__37_0/

We give a counterexample in signature (8,2). Here is the coordinate model
and the reduction to ordinary Hamilton equations used in this statement.

Use a mapping torus over s mod T with T = log(3+2√2). The fiber is a
nine-torus with four pairs (x₁,x₁*), (x₂,x₂*), (y₁,y₁*), (y₂,y₂*) and a
circle w. The lattice of each pair is (m+n√2,m−n√2), with m,n integers.
The deck map adds T to s, scales the x pairs by (exp(3T),exp(−3T)) and
the y pairs by (exp(−4T),exp(4T)), and fixes w. These are powers of the
lattice automorphism (m,n) ↦ (3m+4n,2m+3n), of determinant one. This is
a compact connected smooth manifold.

Write z, X, X*, P, P*, W for the momenta conjugate to s,x,x*,y,y*,w.
For a pair of smooth T-periodic functions a,b with a²+b² positive, put

  R(s) = ((a,b), (−b,a)),
  H = z²/2 + W²/2 + exp(−s) Xᵀ R(s) P
      + exp(−6s) |X*|²/2 + exp(8s) |P*|²/2.

This is the kinetic Hamiltonian, half the inverse metric on covectors.
The off-diagonal block is invertible, giving two positive and two
negative squares. The other six directions are positive. Cotangent
momenta scale inversely to the corresponding coordinates, so H descends.
Completeness can be checked on the cover by lifting geodesics.

For H, all momenta except z are constant. The only coupled equations are
s' = z and z' = −V'(s), where V below has A = |X*|²/2, B = |P*|²/2,
C = X₁P₁+X₂P₂ and D = X₁P₂−X₂P₁. The other coordinates are obtained by
integrating continuous functions of s. 'Complete' requires existence for
all initial data for arbitrarily long intervals. Reversal gives negative
times, and smooth ODE uniqueness identifies the solutions on overlaps.

Now take g̃ = exp(2(φ₁+φ₂)) g, where φᵢ depends on (s,yᵢ,yᵢ*). The conditions
in 'Descends' impose all periods. 'Escapes' writes out a geodesic of the
rescaled Hamiltonian exp(−2(φ₁+φ₂)) H, with X=(1,0), both starred momenta
and starred coordinates zero, W=1, w=t. On this orbit H=1/2 and both φᵢ
vanish, so the added forces are just the partial derivatives of φ₁+φ₂.
The two cyclic x equations are included. The deck-invariant vertical
momentum z diverges as t approaches 1. This spacelike geodesic admits no
extension, even downstairs.
-/

namespace OMA.S_mo_323363

open Real Set Filter Function
open scoped ContDiff Topology

noncomputable def T : ℝ := log (3+2*√2)
abbrev Triple := ℝ × ℝ × ℝ
abbrev Phase := Triple → ℝ
abbrev Curve := ℝ → ℝ

def Regular (a b : Curve) :=
  ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ Periodic a T ∧ Periodic b T ∧
    ∀ s, 0 < a s ^ 2 + b s ^ 2

noncomputable def V (a b : Curve) (A B C D s : ℝ) :=
  exp (-6*s) * A + exp (8*s) * B + exp (-s) * (C*a s + D*b s)

def Complete (a b : Curve) :=
  ∀ A B C D : ℝ, 0 ≤ A → 0 ≤ B → ∀ s₀ z₀ : ℝ, ∀ L : ℝ, 0 < L →
    ∃ s z : Curve, s 0 = s₀ ∧ z 0 = z₀ ∧
      ∀ t ∈ Icc 0 L, HasDerivAt s (z t) t ∧ HasDerivAt z (-deriv (V a b A B C D) (s t)) t

def Descends (φ : Phase) :=
  ContDiff ℝ ∞ φ ∧
  (∀ s y q : ℝ, φ (s+T,exp (-4*T)*y,exp (4*T)*q) = φ (s,y,q)) ∧
  ∀ s y q : ℝ, ∀ m n : ℤ, φ (s,y+(m+n*√2),q+(m-n*√2)) = φ (s,y,q)

def Force (φ : Phase) (s y f : ℝ) :=
  φ (s,y,0) = 0 ∧
  HasDerivAt (fun r => φ (r,y,0)) 0 s ∧
  HasDerivAt (fun v => φ (s,v,0)) f y ∧
  HasDerivAt (fun q => φ (s,y,q)) 0 0

def Escapes (a b : Curve) (φ ψ : Phase) :=
  ∃ s z x₁ x₂ y₁ y₂ p₁ p₂ f₁ f₂ : Curve,
    Tendsto z (𝓝[<] 1) atTop ∧
    ∀ t : ℝ, t < 1 →
      let r := s t
      z t ^ 2/2 + exp (-r) * (a r * p₁ t + b r * p₂ t) = 0 ∧
      HasDerivAt s (z t) t ∧
      HasDerivAt z (-deriv (fun u => exp (-u) * (a u * p₁ t + b u * p₂ t)) r) t ∧
      HasDerivAt x₁ (exp (-r) * (a r * p₁ t + b r * p₂ t)) t ∧
      HasDerivAt x₂ (exp (-r) * (-b r * p₁ t + a r * p₂ t)) t ∧
      HasDerivAt y₁ (exp (-r) * a r) t ∧ HasDerivAt y₂ (exp (-r) * b r) t ∧
      Force φ r (y₁ t) (f₁ t) ∧ Force ψ r (y₂ t) (f₂ t) ∧
      HasDerivAt p₁ (f₁ t) t ∧ HasDerivAt p₂ (f₂ t) t

theorem main :
    ∃ (a b : Curve) (φ ψ : Phase),
      Regular a b ∧ Complete a b ∧ Descends φ ∧ Descends ψ ∧ Escapes a b φ ψ := by
  sorry

end OMA.S_mo_323363
