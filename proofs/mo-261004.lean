import OMAStatements.S_mo_261004
import Mathlib

-- Credit: @treybeathard-jpg

/-!
## Which immersions give equality?

With the Dirichlet convention on a nonempty boundary, equality at one
positive time is impossible if the boundary is nonempty. For closed M,
it holds exactly for disjoint unions of once-covered great spheres, and
then at all times. A Neumann interpretation would not give the claimed
comparison in general: even a small spherical cap has a zero mode and
a volume ratio strictly less than one.

Here are the geometric inputs to the abstract heat-kernel proof below.
Put d = n-1 ≥ 1. Work on one connected component and on its interior,
using volume measure. Take Y to be the ambient sphere with arc distance,
u(x,y) = ⟨F(x), F(y)⟩ and H(t,x,y) = h_d(t,u(x,y)), with h_d the heat
kernel of the unit d-sphere as a function of the cosine of distance.
Its diagonal is the model heat trace divided by the model volume.
For positive time its minimum is positive. K is the intrinsic kernel,
strictly positive on the interior. At fixed positive times these kernels
are bounded continuous, so all integrals in Comparison exist.

Use the supersolution behind Cheng–Li–Yau, Heat Equations on Minimal
Submanifolds and Their Applications (especially the sphere comparison,
Theorem 5). With the first slot fixed, Δu = -d u by minimality and
|∇u|² ≤ 1-u² by orthogonal projection. The spherical heat equation gives
(∂t - Δ)H = (1-u²-|∇u|²) ∂²ᵤh_d ≥ 0.
For the sign, ∂ᵤh_d(t,u) = 2π exp(-dt) h_{d+2}(t,u), twice applied.
This follows by differentiating the spherical harmonic expansion at
positive time: the coefficient of the degree l Gegenbauer polynomial
of parameter (d-1)/2 is (2l+d-1)/((d-1)vol S^d) times exp(-l(l+d-1)t).
Differentiation shifts l down one and multiplies by d-1, increasing the
parameter by one. Use vol S^{d+2}/vol S^d = 2π/(d+1). For d=1 differentiate
the cosine series, using T_l' = l U_{l-1}. Exponential decay justifies
termwise differentiation also at the endpoints.

Start this supersolution at positive time s. The heat comparison principle,
with nonnegative boundary values, gives the integral inequality in propagate.
The corresponding equality for K is its semigroup property. The same
comparison with initial time decreasing to zero gives K ≤ H: in a normal
neighborhood of an interior pole the model kernel has asymptotic mass one
by the local Gaussian expansion and the isometric differential. Concretely
on a normal ball of radius R sqrt(s), rescale by sqrt(s), obtaining the
Euclidean heat mass of a radius R ball in the limit, then let R grow.
Other sheets add only nonnegative contributions. This also treats a
Dirichlet boundary and self-intersections. Since each component has
nonnegative diagonal deficit, trace equality implies it on each component.

Lean now shows equality of all earlier kernels everywhere and a spatially
uniform positive lower bound at each such time. A Dirichlet kernel would
vanish continuously on the boundary, ruling that out. On a closed component
the two Rate inputs follow from Varadhan's heat kernel small-time formula,
respectively on that component and on the model sphere. The model distance
is the ambient spherical distance. Lean deduces that F preserves distances.
Consequently it is injective and carries short minimizing geodesic arcs to
great-circle arcs. By continuation and completeness all the geodesics from
a fixed point sweep out precisely the great sphere through its image with
the specified tangent space. Conversely such a component has exactly the
model trace and volume. For dimension zero the trace is just the number
of points and the volume-normalized bound is automatically exact.

The geometric inputs and final interpretation are in this comment. The
checked steps are the propagation of equality and the distance conclusion.
-/
open OMA.S_mo_261004 Filter Topology MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_261004.main := by
  intro X _ _ _ μ _ Y _ F K H C T ht h
  have zero_of_int (f : X → ℝ) (hc : Continuous f) (hi : Integrable f μ)
      (hn : ∀ x, 0 ≤ f x) (hi' : (∫ x, f x ∂μ) ≤ 0) (x : X) : f x = 0 := by
    have eq : (∫ x, f x ∂μ) = 0 := le_antisymm hi' (integral_nonneg hn)
    have ae := (integral_eq_zero_iff_of_nonneg hn hi).mp eq
    exact congrFun ((hc.ae_eq_iff_eq μ continuous_const).mp ae) x
  have hd (x : X) : H T x x = K T x x := by
    apply sub_eq_zero.mp
    apply zero_of_int (fun y => H T y y - K T y y)
      (((C.contH T ht).comp (continuous_id.prodMk continuous_id)).sub
       ((C.contK T ht).comp (continuous_id.prodMk continuous_id)))
      ((C.diagH T ht).sub (C.diagK T ht))
      (fun y => sub_nonneg.mpr (C.compare T ht y y))
    rw [integral_sub (C.diagH T ht) (C.diagK T ht), h, sub_self]
  have earlier (s : ℝ) (hs : 0 < s) (hst : s < T) : K s = H s := by
    let t := T-s
    have hp : 0 < t := sub_pos.mpr hst
    have es : s+t = T := by dsimp [t];ring
    funext y x
    obtain ⟨ik, ih, hk, hh⟩ := C.propagate s t hs hp x
    have hz := zero_of_int (fun z => K t x z * H s z x - K t x z * K s z x)
      (by
        have a : Continuous (fun z => K t x z) :=
          (C.contK t hp).comp (continuous_const.prodMk continuous_id)
        have b : Continuous (fun z => H s z x) :=
          (C.contH s hs).comp (continuous_id.prodMk continuous_const)
        have c : Continuous (fun z => K s z x) :=
          (C.contK s hs).comp (continuous_id.prodMk continuous_const)
        exact (a.mul b).sub (a.mul c))
      (ih.sub ik)
      (fun z => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (C.compare s hs z x)
        (C.pos t hp x z).le))
      (by
        rw [integral_sub ih ik, hk, sub_nonpos]
        exact hh.trans (by rw [es, hd])) y
    exact (mul_left_cancel₀ (C.pos t hp x y).ne' (sub_eq_zero.mp hz)).symm
  refine ⟨earlier, ?_, ?_⟩
  · intro s hs hst
    rw [earlier s hs hst]
    exact C.lower s hs
  · intro rK rH
    apply isometry_iff_dist_eq.mpr
    intro x y
    have e := tendsto_nhds_unique_of_eventuallyEq (rK x y) (rH x y) (by
      filter_upwards [eventually_mem_nhdsWithin,
        (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with s h0 hs
      rw [earlier s h0 hs])
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := F x) (y := F y)]
