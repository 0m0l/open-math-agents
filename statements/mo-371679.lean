import Mathlib

/-!
# Prescribed simultaneous retracts of chronological and causal path spaces

Source: https://mathoverflow.net/questions/371679 by Tim Campion
Credit: @asieke

Morales Álvarez and Sánchez, arXiv:1505.02376, exhibit infinitely many
causal and timelike homotopy classes. We address higher homotopy and
the inclusion simultaneously, using a smooth perturbation of the
Einstein cylinder with any prescribed open and closed pair of retracts.

Use a round spatial sphere of radius 1/π, poles at r=0 and r=1,
angular direction z a unit vector in a Euclidean space E. In time t
the metric is

  −(1+χ(t)η(r)h(z))² dt² + dr² + R(r)² |dz|²,    R(r) = sin(πr)/π.

The smooth radial cutoff η vanishes near the poles, so this is smooth
there. The lapse lies between 15/16 and 17/16. The sphere is compact
and t is Cauchy since the spatial speed is bounded in t. Thus the metric
is globally hyperbolic. Taking h = a f with a arbitrarily small gives
C²-small perturbations supported on a fixed compact slab. For spatial
dimension at least three this preserves the strict dominant and null
energy inequalities of the Einstein cylinder, by openness on the
compact normalized cone of causal directions.

We take paths from (0,north) to (1,south) in coordinate time, with
compact-open topology. Their spatial coordinates are (r,R(r)z), a
homeomorphic model including the poles. Equivalently, evaluate a
parametrized future-directed path at each coordinate time. The same
retraction then works, since crossing a time slice is continuous for
monotone time parameters with constant spatial position on plateaus.

Use locally uniformly timelike curves, so in time parametrization the
spatial speed has a uniform positive margin below the lapse on the
compact interval. The chord test below is a direct Lipschitz formulation
of the cone inequality. On each subinterval take any upper bound L
for the lapse and any nonnegative lower bound b for R. The curve in
(r,bz) has Euclidean speed at most L minus the margin. Conversely the
chord inequalities imply local Lipschitz bounds and give the exact
cone inequality by differentiation, shrinking intervals where R > 0.
At a pole b=0 suffices, since the sphere distance to the pole is the
radial distance. At almost every time spent at a pole the speed is zero.
Smooth and piecewise smooth timelike curves satisfy these tests.
The section in the proof uses smooth meridians.

The theorem realizes any open U inside any closed K on the angular
sphere as simultaneous retracts. Here U and K are ambient representatives.
The retraction on the larger space restricts to the smaller one and
the sections agree. Thus every homotopy group of either prescribed
space is a retract of the corresponding path-space homotopy group.

For instance in a planar chart of the angular two-sphere take a closed
disk with countably many disjoint open round holes accumulating at a
single outer boundary point. Take its interior for U and add a separate
isolated point to obtain K from the perforated closed disk. Both sets
have a component whose fundamental group surjects onto a free group
of rank m for every m. Indeed choose the holes along a radius with
disjoint radial ranges increasing to the outer radius. Forget all
but the first m punctures and use the usual based meridians in a
smaller disk containing exactly the first m holes. They are free
generators in the m-punctured plane. Hence both path spaces have a
nonabelian, infinitely generated fundamental group at a suitable
basepoint. The isolated point gives a causal component missed by the
chronological space. The last clause also checks this obstruction
directly with both spaces nonempty, in every nonzero E.
-/

namespace OMA.S_mo_371679

open Set Real Filter Function
open scoped Topology ContDiff

noncomputable def window : ContDiffBump (1/2:ℝ) :=
  ⟨1/8,1/4,by norm_num,by norm_num⟩

noncomputable def belt : ContDiffBump (1/2:ℝ) :=
  ⟨3/8,7/16,by norm_num,by norm_num⟩

noncomputable def R (r : ℝ) := sin (π*r)/π

abbrev Clock := Icc (0:ℝ) 1
abbrev Spatial (E : Type) [TopologicalSpace E] := C(Clock,ℝ × E)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rad (q : Spatial E) (t : ℝ) := (q (projIcc 0 1 zero_le_one t)).1
noncomputable def row (q : Spatial E) (t : ℝ) := (q (projIcc 0 1 zero_le_one t)).2
noncomputable def dir (q : Spatial E) (t : ℝ) := (R (rad q t))⁻¹ • row q t
noncomputable def mid (q : Spatial E) := dir q (1/2)

noncomputable def lapse (h : E → ℝ) (q : Spatial E) (t : ℝ) :=
  1 + window t * belt (rad q t) * h (dir q t)

def Admissible (h : E → ℝ) (δ : ℝ) (q : Spatial E) :=
  0 ≤ δ ∧ rad q 0 = 0 ∧ rad q 1 = 1 ∧
  (∀ t ∈ Icc (0:ℝ) 1, rad q t ∈ Icc 0 1 ∧ ‖row q t‖ = R (rad q t)) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ b L : ℝ, 0 ≤ b →
    (∀ u ∈ Icc s t, b ≤ R (rad q u) ∧ lapse h q u ≤ L) →
    δ ≤ L ∧ (rad q t - rad q s)^2 + b^2 * ‖dir q t - dir q s‖^2 ≤
      ((L-δ)*(t-s))^2

def Causal (h : E → ℝ) := {q : Spatial E | Admissible h 0 q}

def Chronological (h : E → ℝ) := {q : Spatial E | ∃ δ : ℝ, 0 < δ ∧ Admissible h δ q}

def Small (h : E → ℝ) :=
  ContDiff ℝ ∞ h ∧ ∀ z : E, |h z| ≤ 1/16

def Realizes (U K : Set E) (h : E → ℝ) :=
  Small h ∧ Chronological h ⊆ Causal h ∧ ContinuousOn mid (Causal h) ∧
  (∀ q ∈ Causal h, ‖mid q‖ = 1 ∧ mid q ∈ K) ∧
  (∀ q ∈ Chronological h, mid q ∈ U) ∧
  ∃ send : E → Spatial E, Continuous send ∧
    ∀ z : E, ‖z‖ = 1 → z ∈ K → send z ∈ Causal h ∧ mid (send z) = z ∧
      (z ∈ U → send z ∈ Chronological h)

def SplitPiOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) :=
  ∀ z : A, ∃ q : B,
    ∃ i : FundamentalGroup A z →* FundamentalGroup B q,
    ∃ r : FundamentalGroup B q →* FundamentalGroup A z, LeftInverse r i

def Directions (A : Set E) := {z ∈ A | ‖z‖ = 1}

def MissesComponent (h : E → ℝ) :=
  (Chronological h).Nonempty ∧ ∃ q ∈ Causal h,
    ∀ p ∈ Chronological h, ¬ JoinedIn (Causal h) q p

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [Nontrivial E],
      (∀ U K : Set E, IsOpen U → IsClosed K →
        (∀ z ∈ U, ‖z‖ = 1 → z ∈ K) →
        ∃ f : E → ℝ, ∀ a ∈ Ioc (0:ℝ) 1,
          Realizes U K (fun z => a * f z) ∧
          SplitPiOne (Directions U) (Chronological (fun z => a * f z)) ∧
          SplitPiOne (Directions K) (Causal (fun z => a * f z))) ∧
      (∃ f : E → ℝ, ∀ a ∈ Ioc (0:ℝ) 1,
        Small (fun z => a * f z) ∧ MissesComponent (fun z => a * f z)) := by
  sorry

end OMA.S_mo_371679
