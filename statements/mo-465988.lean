import Mathlib

/-!
Second-order approximation of a periodically forced slow-fast system.
A unique root of the leading fast equation does not ensure attraction.
Two bounded autonomous (hence periodic) examples have identical
coefficients through second order and initial data (1,0), yet different
averages on both fixed and slow time scales. For an attracting fast root,
we give the first graph correction, the second-order periodic averaging
correctors and a residual estimate valid over a slow time interval.
The estimates also apply to the requested moving average.

Source: https://mathoverflow.net/questions/465988
Credit: @dzako.
-/

namespace OMA.S_mo_465988

open MeasureTheory Set

noncomputable section

def period : ℝ := 2*Real.pi
def avg (v : ℝ → ℝ) (t : ℝ) := (∫ s in t..t+period, v s)/period
def primitive (v : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, v s-avg v 0
def fast (σ ε y : ℝ) := Real.tanh y+σ*ε^3/Real.cosh y
def layer (ε t : ℝ) := Real.arsinh (ε^3*(Real.exp (t/ε)-1))
def slow (σ ε t : ℝ) := 1+σ*ε^2*layer ε t

def drift (ε f fy f₂ h : ℝ) := ε*f+ε^2*(f₂+fy*h)
def upper (K κ D : ℝ) := Real.exp (K*D)*(K^2/κ+(2*K+K^2/κ)*D)

structure Tracking (ε K κ T : ℝ) (x y X h : ℝ → ℝ) (F G : ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ) : Prop where
  initial : x 0=1 ∧ y 0=0 ∧ X 0=1 ∧ |h 0| ≤ K
  slowEq : ∀ t ∈ Icc 0 T, HasDerivAt x (F t (x t) (y t)) t
  fastEq : ∀ t ∈ Icc 0 T, HasDerivAt y (G t (x t) (y t)/ε) t
  approximate : ∀ t ∈ Icc 0 T, ∃ d, HasDerivAt X d t ∧ |d-A t (X t)| ≤ K*ε^3
  graph : ∀ t ∈ Icc 0 T, ∃ d, HasDerivAt h d t ∧
    |G t (x t) (ε*h t)-ε^2*d| ≤ K*ε^2
  attracting : ∀ t ∈ Icc 0 T, ∀ u v : ℝ, u ≤ v →
    G t (x t) v-G t (x t) u ≤ -κ*(v-u)
  lipFast : ∀ t ∈ Icc 0 T, ∀ u v : ℝ, |F t (x t) u-F t (x t) v| ≤ ε*K*|u-v|
  atGraph : ∀ t ∈ Icc 0 T, |F t (x t) (ε*h t)-A t (x t)| ≤ K*ε^3
  lipSlow : ∀ t ∈ Icc 0 T, ∀ u v : ℝ, |A t u-A t v| ≤ ε*K*|u-v|

theorem main :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 →
      (∀ y : ℝ, (Real.tanh y=0 ↔ y=0)) ∧
      (∀ σ : ℝ, (σ=1 ∨ σ = -1) →
        (∀ y, |fast σ ε y-Real.tanh y| ≤ ε^3 ∧ |ε*fast σ ε y-ε*Real.tanh y| ≤ ε^4) ∧
        slow σ ε 0=1 ∧ σ*layer ε 0=0 ∧
        ∀ t, HasDerivAt (fun s ↦ σ*layer ε s) (fast σ ε (σ*layer ε t)/ε) t ∧
          HasDerivAt (slow σ ε) (ε*fast σ ε (σ*layer ε t)) t) ∧
      (∀ t : ℝ, 1 ≤ t → ε*t ≤ avg (slow 1 ε) t-avg (slow (-1) ε) t) ∧
      1 ≤ avg (slow 1 ε) (1/ε)-avg (slow (-1) ε) (1/ε)) ∧
    (∀ ε f fy f₂ g gy g₁ y C H full : ℝ, 0 ≤ ε → 0 ≤ C → gy ≠ 0 →
      let h := -g₁/gy
      |h| ≤ H → y=ε*h →
      |g-(gy*y+ε*g₁)| ≤ C*(y^2+ε*|y|+ε^2) →
      |full-(ε*(f+fy*y)+ε^2*f₂)| ≤ C*(ε*y^2+ε^2*|y|+ε^3) →
      |g| ≤ C*(H^2+H+1)*ε^2 ∧ |full-drift ε f fy f₂ h| ≤ C*(H^2+H+1)*ε^3) ∧
    (∀ v : ℝ → ℝ, Continuous v → Function.Periodic v period →
      Function.Periodic (primitive v) period ∧ ∀ t, HasDerivAt (primitive v) (v t-avg v 0) t) ∧
    (∀ (ε f fx g fbar gbar ux vx t : ℝ) (Z U V : ℝ → ℝ),
      HasDerivAt Z (ε*fbar+ε^2*gbar) t →
      HasDerivAt U (f-fbar+ux*(ε*fbar+ε^2*gbar)) t →
      HasDerivAt V (g+fx*U t-ux*fbar-gbar+vx*(ε*fbar+ε^2*gbar)) t →
      HasDerivAt (fun s ↦ Z s+ε*U s+ε^2*V s)
        (ε*f+ε^2*(g+fx*U t)+ε^3*(ux*gbar+vx*fbar+ε*vx*gbar)) t) ∧
    ∀ (ε K κ D T : ℝ), 0 < ε → ε ≤ 1 → 0 < K → 0 < κ → 0 ≤ D →
      0 ≤ T → ε*T ≤ D → ∀ (x y X h : ℝ → ℝ) (F G : ℝ → ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ),
      Tracking ε K κ T x y X h F G A →
      (∀ t ∈ Icc 0 T, |y t-ε*h t| ≤ ε*K*Real.exp (-κ*t/ε)+K*ε^2/κ ∧
        |x t-X t| ≤ ε^2*upper K κ D) ∧
      ∀ t : ℝ, 0 ≤ t → t+period ≤ T → |avg x t-avg X t| ≤ ε^2*upper K κ D := by
  sorry

end

end OMA.S_mo_465988
