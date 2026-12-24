import Mathlib

/-!
The source gives the observations at two symmetric equilibria of a
three-dimensional differential equation, without its equations or its
third eigenvalue. Small periodic orbits born at a crossing conjugate
pair give the oscillatory (Hopf) bifurcation. A transcritical bifurcation
is a crossing of branches of equilibria with exchange of stability in
the crossing direction. A nonzero third eigenvalue rules out such a
crossing. Two polynomial models show why the reported observations alone
do not decide whether a transcritical bifurcation also occurs.

Source: https://mathoverflow.net/questions/466791
Credit: @dzako.
-/

namespace OMA.S_mo_466791

noncomputable section

abbrev E := ℝ × ℝ × ℝ

def block (a b c : ℝ) (v : E) : E :=
  (c*v.1, a*v.2.1-b*v.2.2, b*v.2.1+a*v.2.2)

def axial (mixed : Bool) (μ z : ℝ) : ℝ :=
  if mixed then z*(1-z^2)*(1-z^2-μ) else z*(1-z^2)

def field (mixed : Bool) (μ : ℝ) (v : E) : E :=
  let r := v.2.1^2+v.2.2^2
  (axial mixed μ v.1, (μ-r)*v.2.1-v.2.2, v.2.1+(μ-r)*v.2.2)

def center (z : ℝ) : E := (z,0,0)
def orbit (s r t : ℝ) : E := (s,r*Real.cos t,r*Real.sin t)
def energy (s : ℝ) (v : E) := (v.1-s)^2+v.2.1^2+v.2.2^2
def rate (mixed : Bool) (μ s : ℝ) (v : E) :=
  let f := field mixed μ v
  2*((v.1-s)*f.1+v.2.1*f.2.1+v.2.2*f.2.2)

structure Observations (mixed : Bool) : Prop where
  equilibria : ∀ μ : ℝ, field mixed μ (center 0) = 0 ∧
    ∀ s : ℝ, s^2=1 → field mixed μ (center s) = 0
  derivative : ∀ μ s : ℝ, s^2=1 → ∀ v : E,
    HasDerivAt (fun h : ℝ ↦ field mixed μ (center s+h • v))
      (block μ 1 (if mixed then 2*μ else -2) v) 0
  origin : ∀ μ : ℝ, |μ| < 1/2 → ∃ δ > 0, ∀ z : ℝ, 0 < |z| → |z| < δ →
    z^2/8 ≤ z*axial mixed μ z
  stability : ∀ μ s : ℝ, μ < 0 → s^2=1 → ∃ η > 0, ∃ c > 0, ∀ v : E,
    |v.1-s| < η → rate mixed μ s v ≤ -c*energy s v
  decay : ∀ μ s : ℝ, μ < 0 → s^2=1 → ∃ d > 0, ∃ c > 0,
    ∀ (T : ℝ) (p : ℝ → E), 0 ≤ T →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt p (field mixed μ (p t)) t) →
    energy s (p 0) < d → energy s (p T) ≤ energy s (p 0)*Real.exp (-c*T)
  instability : ∀ μ s : ℝ, 0 < μ → s^2=1 → ∀ x y : ℝ, x^2+y^2 ≤ μ/2 →
    μ*(x^2+y^2) ≤ rate mixed μ s (s,x,y)
  orbitalBirth : ∀ s : ℝ, s^2=1 → ∀ r : ℝ, 0 < r →
    (∀ t, HasDerivAt (orbit s r) (field mixed (r^2) (orbit s r t)) t) ∧
    Function.Periodic (orbit s r) (2*Real.pi) ∧ orbit s r 0 ≠ orbit s r Real.pi ∧
    ∀ t, energy s (orbit s r t) = r^2

theorem main :
    (∀ (F : ℝ × E → E) (D : (ℝ × E) →L[ℝ] E) (m b c : ℝ) (z : E),
      HasFDerivAt F D (m,z) → b ≠ 0 → c ≠ 0 →
      (∀ v, D (0,v) = block 0 b c v) →
      ∀ (u v : ℝ → E) (u' v' : E), u m = z → v m = z →
        HasDerivAt u u' m → HasDerivAt v v' m →
        (∀ᶠ t in nhds m, F (t,u t) = 0) → (∀ᶠ t in nhds m, F (t,v t) = 0) →
        u' = v') ∧
    (∀ mixed : Bool, Observations mixed) ∧
    (∀ μ : ℝ, ∀ v : E, field false μ v = 0 ↔
      v = center 0 ∨ v = center 1 ∨ v = center (-1)) ∧
    (∀ s : ℝ, s^2=1 → ∀ μ : ℝ, |μ| < 1/2 →
      let q := s*Real.sqrt (1-μ)
      field true μ (center q) = 0 ∧ (q = s ↔ μ = 0) ∧
      HasDerivAt (fun t ↦ s*Real.sqrt (1-t)) (-s/(2*Real.sqrt (1-μ))) μ ∧
      HasDerivAt (axial true μ) (2*μ) s ∧
      HasDerivAt (axial true μ) (-2*μ*(1-μ)) q ∧
      (μ ≠ 0 → (2*μ)*(-2*μ*(1-μ)) < 0)) := by
  sorry

end

end OMA.S_mo_466791
