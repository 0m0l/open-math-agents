import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# What parallelism adds to an extrinsic curvature neck

Source: https://mathoverflow.net/questions/327246
Credit: @samuelkahessay

A quantitative answer to the geometric question about Definition 3.1 of
Huisken and Sinestrari (doi:10.1007/s00222-008-0148-4). Work on the given
hypersurface at a single time, after the one allowed homothety. A sphere
has shape operator I. A unit cylinder has I minus projection onto its axis.
The tests use the full tangent space of this hypersurface, including the
axial direction, so even slicing a perfect cylinder by round spheres does
not make its shape operator spherical. No enclosing surface is involved.

Take any unit speed geodesic segment in the specified intrinsic ball.
In a parallel orthonormal frame write A for its Weingarten matrix. Ordinary
differentiation of these entries gives covariant differentiation, since
the frame and the geodesic velocity are parallel. Thus the bounds on
∇^j W imply the bounds below by contraction with j unit velocities.
We use operator norm estimates, also implied by Hilbert-Schmidt bounds.
The result controls variation in this common frame, even the possible
drift of the unoriented approximate axis. Epsilon is a fixed tolerance.
Imposing *every* positive tolerance on the same data forces constancy.
Convergence of a sequence of hypersurfaces is not part of the definition.

Why impose derivatives separately? Rotate a unit speed profile (x,r)
to X(s,u)=(x(s),r(s)u), with u on a unit sphere. Its outward normal is
(-sin θ,cos θ u). The theorem gives the meridian derivatives and angular
action of dν. Thus the principal curvatures are κ and cos θ/r, the latter
with multiplicity n−1. The meridian is a geodesic (its acceleration is
normal), so κ' is a component of ∇W. In the induced metric ds²+r²dΩ²
the intrinsic ball about s=0 of radius L lies in |s|≤L. On this whole
strip both curvature errors can be made arbitrarily small, including in
Hilbert-Schmidt norm in any fixed dimension, while κ'(0) is arbitrarily
large. These examples concern the definition, with no evolution assumed.
-/
noncomputable section
namespace OMA.S_mo_327246
open Set ContDiff
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cylinder (B : E →L[ℝ] E) (e : E) (ε : ℝ) : Prop :=
  ‖e‖ = 1 ∧ ∀ v, ‖v‖ = 1 → ‖B v - (v - ⟪e,v⟫ • e)‖ ≤ ε

def parallelBounds (A : ℝ → E →L[ℝ] E) (k : ℕ) (L ε : ℝ) : Prop :=
  ∀ j < k, ∀ t ∈ Icc (-L) L, DifferentiableAt ℝ (iteratedDeriv j A) t ∧
    ‖iteratedDeriv (j+1) A t‖ ≤ ε

def profile (δ L M : ℝ) : Prop :=
  ∃ x r θ κ : ℝ → ℝ, ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ θ ∧
    r 0 = 1 ∧ M < deriv κ 0 ∧
    ∀ s, |s| ≤ L →
      HasDerivAt x (Real.cos (θ s)) s ∧ HasDerivAt r (Real.sin (θ s)) s ∧
      HasDerivAt θ (-κ s) s ∧ 0 < Real.cos (θ s) ∧ 0 < r s ∧
      |r s - 1| ≤ δ ∧ |κ s| ≤ δ ∧ |Real.cos (θ s) / r s - 1| ≤ 4*δ ∧
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u v : F),
        HasDerivAt (fun y => (x y, r y • u)) (Real.cos (θ s), Real.sin (θ s) • u) s ∧
        HasDerivAt (fun y => (-Real.sin (θ y), Real.cos (θ y) • u))
          (κ s • (Real.cos (θ s), Real.sin (θ s) • u)) s ∧
        Real.cos (θ s) • v = (Real.cos (θ s) / r s) • (r s • v)

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (A : ℝ → E →L[ℝ] E) (k : ℕ) (L : ℝ) (s t : ℝ), 0 < k →
      s ∈ Icc (-L) L → t ∈ Icc (-L) L →
      (∀ ε, parallelBounds A k L ε →
        (∀ j < k, ‖iteratedDeriv j A t - iteratedDeriv j A s‖ ≤ ε * |t-s|) ∧
        (∀ e, cylinder (A s) e ε →
          ((∀ v, ‖v‖ = 1 → ‖A s v - v‖ ≤ ε) → 1 ≤ 2*ε) ∧
          (∀ d, cylinder (A t) d ε → ‖e - ⟪d,e⟫ • d‖ ≤ ε * (2 + |t-s|)))) ∧
      ((∀ ε > 0, parallelBounds A k L ε) → A t = A s)) ∧
    ∀ δ L M : ℝ, 0 < δ → δ ≤ 1/2 → 1 ≤ L → profile δ L M := by
  sorry
end OMA.S_mo_327246
