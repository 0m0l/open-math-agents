import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exceptional rulings of a smooth developable surface

Source: https://mathoverflow.net/questions/413652
Credit: @samuelkahessay

There is an ambiguity in "joined". A local classification at every point,
or even away from countably many joining lines, is stronger than the
open dense statement. We construct regular ruled patches for which the
exceptional ruling parameters are *any* closed nowhere dense set K,
including the Cantor set suggested in Anton Petrunin's comments.

We use X(s,t) = (t, st − B(s), s²t − C(s)), on the open region t > f(s).
The theorem gives all path derivatives. The differential is injective
there and annihilated by the nonzero normal (s²,−2s,1), independent of t.
Thus the tangent plane is constant along each ruling (equivalently the
Gauss map has rank at most one, so Gaussian curvature is zero).
Every affine line in the chart has zero s-speed, eliminating alternate
rulings, including the possibility of a planar patch.

A cylinder would have parallel rulings and a cone a common vertex.
For a tangent developable the edge of regression must be an envelope:
a point X(s,r(s)) on each extended ruling with derivative along it.
Since the direction (1,s,s²) has slope s, this is a regular local
parameter of the ruling family. The edge is regular exactly when
the derivative of its first coordinate does not vanish.

The construction has only tangent patches off K. On K it has none
of the standard local forms. It therefore explains why the open dense
qualification matters. Allowing arbitrary exceptional lines in the
word "joined" removes the obstruction but also gives up the assertion
that those lines have standard neighborhoods.
-/
noncomputable section

namespace OMA.S_mo_413652
open Set Filter Topology ContDiff

abbrev Point := ℝ × ℝ × ℝ

def dir (s : ℝ) : Point := (1,s,s^2)

def surface (B C : ℝ → ℝ) (s t : ℝ) : Point :=
  (t, s*t - B s, s^2*t - C s)

def speed (f : ℝ → ℝ) (s t u v : ℝ) : Point :=
  (v, u*(t-f s) + s*v, 2*s*u*(t-f s) + s^2*v)

def normal (s : ℝ) (p : Point) := s^2*p.1 - 2*s*p.2.1 + p.2.2

def envelope (B C : ℝ → ℝ) (s : ℝ) (r d : ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 s, HasDerivAt r (d x) x ∧
    HasDerivAt (fun y => surface B C y (r y)) (d x • dir x) x

theorem main : ∀ K : Set ℝ, IsClosed K → Dense Kᶜ →
    ∃ f B C : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ C ∧
    (∀ s, deriv B s = f s ∧ deriv C s = 2*s*f s ∧ (deriv f s = 0 ↔ s ∈ K)) ∧
    (∀ (a b : ℝ → ℝ) x u v, HasDerivAt a u x → HasDerivAt b v x →
      HasDerivAt (fun y => surface B C (a y) (b y)) (speed f (a x) (b x) u v) x) ∧
    (∀ s t u v, f s < t → normal s (speed f s t u v) = 0 ∧
      (speed f s t u v = 0 ↔ u = 0 ∧ v = 0)) ∧
    (∀ (a b : ℝ → ℝ) (P V : Point) (x : ℝ), f (a x) < b x →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
        surface B C (a y) (b y) = P + y • V) → deriv a x = 0) ∧
    ∀ s, (¬∃ c : ℝ, ∀ᶠ y in 𝓝 s, (dir y).2.1 = c * (dir y).1) ∧
      (¬∃ P : Point, ∀ᶠ y in 𝓝 s, surface B C y P.1 = P) ∧
      (∀ r d, envelope B C s r d → r =ᶠ[𝓝 s] f) ∧
      ((∃ r d, envelope B C s r d ∧ d s ≠ 0) ↔ s ∉ K) := by
  sorry

end OMA.S_mo_413652
