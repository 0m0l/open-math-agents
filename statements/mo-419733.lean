import Mathlib

/-!
MathOverflow 419733
Source: https://mathoverflow.net/questions/419733/local-strong-solution-to-navier-stokes-equation-by-galerkin-method-without-using
Credit: @asieke

Question: can local-in-time strong solutions of the three dimensional Navier-Stokes equations
(no-slip boundary condition, initial velocity in `V`) be obtained by a Galerkin method whose basis
does not consist of eigenfunctions of the Stokes operator?

Formal answer stated here: yes. For every smoothly bounded domain `Ω`, every viscosity `ν > 0` and
every initial velocity `u₀ ∈ V` there are a Galerkin basis of `V` none of whose Galerkin spaces contains
a (weak) eigenfunction of the Stokes operator, approximate initial data in the Galerkin spaces
converging to `u₀` in `V`, and a time `T > 0` such that the Galerkin approximations exist on `[0, T]`
and a subsequence converges in `L²((0, T) × Ω)` to a local strong solution: a Leray-Hopf weak solution
`u` with initial value `u₀` and `∇u ∈ L^∞(0, T; L²)`.

## In which sense eigenfunctions are avoided

A Galerkin method depends on the basis `w₀, w₁, …` only through the spaces
`V_m = span (w₀, …, w_{m-1})`. It would not be enough to ask that the `w_j` are not all eigenfunctions:
if the first vector `e₀` of a Stokes eigenbasis is replaced by `e₀ + e₁`, where `e₀` and `e₁` have
different eigenvalues, then the new basis has this property, but all spaces `V_m` with `m ≥ 2` are
unchanged. The theorem therefore requires that no element of any `V_m` is a Stokes eigenfunction.
Eigenfunctions are nonzero by definition. In particular no `w_j` is an eigenfunction, and neither is any
value of a Galerkin approximation or any test function used in a Galerkin system.

This is a condition on the spaces. That the argument does not rely on the spectral theory of the Stokes
operator is a property of the proof, which is described now. Below, `|·|` and `(·, ·)` are the norm and
the inner product of `L²(Ω)`.

## The method

*Choice of the basis.* The smooth divergence free fields with compact support in `Ω` ("test fields")
form a dense subspace of the separable space `V`. Choose a countable set of test fields which is dense
in `V` and discard every field that depends linearly on the preceding ones. The remaining sequence is
linearly independent and its span is dense; it is infinite, since `V` is infinite dimensional (see
below). Neither the Stokes operator nor its eigenfunctions enter this choice.

Every element of every `V_m` is again a test field, and a test field `φ ≠ 0` is never a Stokes
eigenfunction. Indeed, suppose that `(∇φ, ∇v) = μ (φ, v)` for all `v ∈ V`. For `t` near `1` the dilation
`v(x) = φ(t x)` is a test field in `Ω`. With `f(t) = ∫ φ(x) · φ(t x) dx` and
`g(t) = ∫ ∇φ(x) : (∇φ)(t x) dx` this gives `t g(t) = μ f(t)`. The substitution `x ↦ x / t` shows
`f(t) = t⁻³ f(1/t)` and `g(t) = t⁻³ g(1/t)`, so the same identity at `1/t` reads `t⁻¹ g(t) = μ f(t)`.
Hence `(t - t⁻¹) g(t) = 0`, so `g(t) = 0` for `t ≠ 1` near `1`, and by continuity
`|∇φ|² = g(1) = 0`, that is, `φ = 0`.

This also shows that `V` is infinite dimensional. Otherwise all elements of `V ≠ 0` would be test
fields, and by linear algebra (a symmetric matrix has an eigenvector) one of them would be a Stokes
eigenfunction.

*Galerkin approximations.* Let `a_m` be the orthogonal projection of `u₀` to `V_m` in `V`. Then
`a_m → u₀` in `V`, and `|∇a_m|` is bounded. The Galerkin system for `u_m(t) ∈ V_m`, `u_m(0) = a_m`, is
an ordinary differential equation with polynomial right-hand side in a finite dimensional space. As
`((u · ∇) v, v) = 0`, it satisfies the energy identity
`|u_m(t)|² / 2 + ν ∫₀ᵗ |∇u_m|² = |a_m|² / 2`. So `u_m` exists for all times and is smooth in time.

*Time-weighted energy estimate.* With an eigenbasis one tests with the Stokes operator applied to `u_m`,
which lies in `V_m` because `V_m` is spanned by eigenfunctions. Here only `∂ₜu_m` is used as a test
function in the gradient estimate; it lies in `V_m` for every basis. By the Hölder and Sobolev
inequalities, with an absolute constant `C`,
`|((u · ∇) v, w)| ≤ C |∇u| |∇v| |w|^{1/2} |∇w|^{1/2}` and
`|((u · ∇) v, w)| ≤ C |u|^{1/2} |∇u|^{1/2} |∇v| |∇w|`.
Put `z = |∇u_m|²`, `y = |∂ₜu_m|²` and `D = |∇∂ₜu_m|²`.
1. The Galerkin system tested with `∂ₜu_m` gives `y + (ν/2) z' ≤ C z y^{1/4} D^{1/4}`.
2. The time derivative of the Galerkin system tested with `∂ₜu_m` gives
   `y'/2 + ν D ≤ C y^{1/4} D^{3/4} z^{1/2}`, because `((u_m · ∇) ∂ₜu_m, ∂ₜu_m) = 0`.
3. For `E(t) = ν z(t) + t y(t)` one has `E' = ν z' + y + t y'`. Insert 1 and 2. By Young's inequality
   the terms `-y` and `-2 ν t D` absorb all factors `y` and `t D` coming from 1 and the factor `t D`
   coming from 2, and what remains is `E' ≤ C₁ t^{-1/2} E² + C₂ E³`, with `C₁, C₂` depending only on `ν`
   and `C`.

The weight `t` removes `|∂ₜu_m(0)|`, for which no bound uniform in `m` is available when `u₀` is only in
`V`, whereas `E(0) = ν |∇a_m|²` is bounded. Since `t^{-1/2}` is integrable at `0`, there are `T > 0` and `M`,
depending only on `ν`, `C` and the bound for `|∇a_m|`, but not on `m`, such that `E ≤ M` on `[0, T]`:
`ν |∇u_m(t)|² + t |∂ₜu_m(t)|² ≤ M` for all `m` and all `t ∈ [0, T]`.

*Convergence and the gradient bound of the limit.* The bound on `t |∂ₜu_m|²` gives
`|u_m(t) - u_m(s)| ≤ 2 √M |√t - √s|`. For fixed `t` the `u_m(t)` are bounded in `V`, which embeds
compactly into `L²(Ω)` as `Ω` is bounded. By the Arzelà-Ascoli theorem a subsequence converges to some
`u` in `L²(Ω)`, uniformly on `[0, T]`, hence also in `L²((0, T) × Ω)`. For every `t` the bound in `V`
turns this into weak convergence `u_m(t) ⇀ u(t)` in `V`. The norm is weakly lower semicontinuous, so
`ν |∇u(t)|² ≤ M` for all `t ∈ [0, T]`. This is `∇u ∈ L^∞(0, T; L²)`, the additional property of a strong
solution.

The limit is a Leray-Hopf solution. In the convection term write
`((u_m · ∇) u_m, v) - ((u · ∇) u, v) = (((u_m - u) · ∇) u_m, v) + ((u · ∇) (u_m - u), v)`. The first
term tends to `0` by the second trilinear estimate, since `|u_m - u| → 0` with bounded gradients, and the
second one by weak convergence. So the Galerkin system, integrated in time, passes to the limit for `v`
in any `V_k`, and by density for all `v ∈ V`. The energy inequality follows from the energy identity by
weak lower semicontinuity, and `u(0) = u₀` because `a_m → u₀`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace OMA.S_mo_419733

/-- Physical space, also the space of velocity vectors. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Values of velocity gradients: the `i`-th entry is the partial derivative in direction `i`. The
norm is the Euclidean (Frobenius) norm. -/
abbrev Grad := PiLp 2 (fun _ : Fin 3 => E)

/-- The classical gradient of a vector field. -/
noncomputable def grad (φ : E → E) (x : E) : Grad :=
  WithLp.toLp 2 fun i => fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Smoothly bounded domains: bounded, nonempty, connected open sets whose boundary is locally the
regular zero set of a smooth function `ρ`, with the set lying locally on the side `ρ < 0`.
(`IsConnected` includes nonemptiness.) -/
structure IsSmoothDomain (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  connected : IsConnected Ω
  smooth_boundary : ∀ x ∈ frontier Ω, ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧
    fderiv ℝ ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ ρ y < 0)

/-- Smooth, divergence free vector fields with compact support in `Ω`. -/
structure IsTest (Ω : Set E) (φ : E → E) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Ω
  div_free : ∀ x, ∑ i, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i = 0

/-- The Hilbert space `L²(Ω; ℝ³) × L²(Ω; ℝ³ˣ³)`, in which `H¹(Ω; ℝ³)` sits isometrically
through `u ↦ (u, ∇u)`. -/
abbrev Pairs (Ω : Set E) :=
  WithLp 2 (Lp E 2 (volume.restrict Ω) × Lp Grad 2 (volume.restrict Ω))

/-- The space `V`: the closure in `H¹(Ω)` of the smooth divergence free vector fields with compact
support in `Ω`. An element is a pair `(u, ∇u)`. -/
noncomputable def V (Ω : Set E) : Submodule ℝ (Pairs Ω) :=
  (Submodule.span ℝ {x : Pairs Ω | ∃ φ : E → E, IsTest Ω φ ∧
    x.fst =ᵐ[volume.restrict Ω] φ ∧ x.snd =ᵐ[volume.restrict Ω] grad φ}).topologicalClosure

variable {Ω : Set E}

/-- The velocity field of an element of `V`, as an element of `L²(Ω; ℝ³)`. -/
noncomputable def vel (u : V Ω) : Lp E 2 (volume.restrict Ω) := (u : Pairs Ω).fst

/-- The (weak) gradient of an element of `V`, as an element of `L²(Ω; ℝ³ˣ³)`. -/
noncomputable def nabla (u : V Ω) : Lp Grad 2 (volume.restrict Ω) := (u : Pairs Ω).snd

/-- The space `H`: the closure in `L²(Ω; ℝ³)` of the smooth divergence free vector fields with
compact support in `Ω`. -/
noncomputable def H (Ω : Set E) : Submodule ℝ (Lp E 2 (volume.restrict Ω)) :=
  (Submodule.span ℝ {f : Lp E 2 (volume.restrict Ω) | ∃ φ : E → E, IsTest Ω φ ∧
    f =ᵐ[volume.restrict Ω] φ}).topologicalClosure

/-- Weak eigenfunctions of the Stokes operator with no-slip boundary condition: nonzero `u ∈ V` with
`(∇u, ∇v) = μ (u, v)` for some real `μ` and all `v ∈ V`. This is the weak form of
`-Δu + ∇p = μ u`, `div u = 0` in `Ω`, `u = 0` on `∂Ω`. -/
def IsStokesEigenfunction (u : V Ω) : Prop :=
  u ≠ 0 ∧ ∃ μ : ℝ, ∀ v : V Ω, ⟪nabla u, nabla v⟫ = μ * ⟪vel u, vel v⟫

/-- The integrand `((u · ∇) v) · w` of the convection term. -/
noncomputable def convIntegrand (u v w : V Ω) (x : E) : ℝ :=
  ∑ i, (vel u x) i * ⟪nabla v x i, vel w x⟫

/-- The convection term `∫_Ω ((u · ∇) v) · w`. -/
noncomputable def conv (u v w : V Ω) : ℝ := ∫ x in Ω, convIntegrand u v w x

/-- The Galerkin space of level `m`: the span of the first `m` basis functions. -/
noncomputable def galerkinSpace (w : ℕ → V Ω) (m : ℕ) : Submodule ℝ (V Ω) :=
  Submodule.span ℝ (w '' {j | j < m})

/-- `U` solves on `[0, T]` the Galerkin system of level `m` for the basis `w`, viscosity `ν` and
initial value `a`: `(U', v) + ν (∇U, ∇v) + ((U · ∇) U, v) = 0` for all `v` in the Galerkin space. -/
structure IsGalerkin (ν T : ℝ) (w : ℕ → V Ω) (m : ℕ) (a : V Ω) (U : ℝ → V Ω) : Prop where
  mem : ∀ t ∈ Icc 0 T, U t ∈ galerkinSpace w m
  init : U 0 = a
  /-- The convection term is given by convergent integrals. -/
  conv_int : ∀ v : V Ω, ∀ t ∈ Icc 0 T, IntegrableOn (convIntegrand (U t) (U t) v) Ω
  eqn : ∀ v ∈ galerkinSpace w m, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s => ⟪vel (U s), vel v⟫)
      (-(ν * ⟪nabla (U t), nabla v⟫ + conv (U t) (U t) v)) (Icc 0 T) t

/-- Leray-Hopf weak solutions of the Navier-Stokes equations in `Ω × (0, T)` with viscosity `ν`,
no-slip boundary condition and initial value `u₀`. The velocity `u` is defined at every time, with
values in `H`; `uV` is its `V`-valued version, which agrees with `u` at almost every time and carries
the gradient `∇u = nabla (uV t)`. -/
structure IsLerayHopf (ν T : ℝ) (u₀ : V Ω) (u : ℝ → Lp E 2 (volume.restrict Ω)) (uV : ℝ → V Ω) :
    Prop where
  mem : ∀ t ∈ Icc 0 T, u t ∈ H Ω
  /-- `u t ∈ V` for almost every `t`. -/
  version : ∀ᵐ t ∂volume.restrict (Ioo 0 T), vel (uV t) = u t
  /-- `uV` is a strongly measurable `V`-valued function. -/
  meas : AEStronglyMeasurable uV (volume.restrict (Ioo 0 T))
  /-- `u ∈ L^∞(0, T; H)`. -/
  bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u t‖ ≤ K
  /-- `u ∈ L²(0, T; V)`. -/
  sq_int : IntegrableOn (fun t => ‖uV t‖ ^ 2) (Ioo 0 T)
  /-- `u` is continuous on `[0, T]` for the weak topology of `L²(Ω; ℝ³)`. -/
  weak_cont : ∀ f : Lp E 2 (volume.restrict Ω), ContinuousOn (fun t => ⟪u t, f⟫) (Icc 0 T)
  init : u 0 = vel u₀
  /-- The convection term is given by convergent integrals. -/
  conv_int : ∀ v : V Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    IntegrableOn (convIntegrand (uV t) (uV t) v) Ω
  rhs_int : ∀ v : V Ω, IntegrableOn
    (fun s => ν * ⟪nabla (uV s), nabla v⟫ + conv (uV s) (uV s) v) (Ioo 0 T)
  /-- The weak formulation, integrated in time. -/
  eqn : ∀ v : V Ω, ∀ t ∈ Icc 0 T, ⟪u t, vel v⟫ +
    ∫ s in (0 : ℝ)..t, (ν * ⟪nabla (uV s), nabla v⟫ + conv (uV s) (uV s) v) = ⟪vel u₀, vel v⟫
  /-- The energy inequality with starting time `0`. -/
  energy_zero : ∀ t ∈ Icc 0 T,
    ‖u t‖ ^ 2 / 2 + ν * ∫ r in (0 : ℝ)..t, ‖nabla (uV r)‖ ^ 2 ≤ ‖vel u₀‖ ^ 2 / 2
  /-- The energy inequality for almost every starting time `s`. -/
  energy : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ t ∈ Icc s T,
    ‖u t‖ ^ 2 / 2 + ν * ∫ r in s..t, ‖nabla (uV r)‖ ^ 2 ≤ ‖u s‖ ^ 2 / 2

/-- Strong solutions: Leray-Hopf weak solutions with `∇u ∈ L^∞(0, T; L²)`. -/
structure IsStrong (ν T : ℝ) (u₀ : V Ω) (u : ℝ → Lp E 2 (volume.restrict Ω)) (uV : ℝ → V Ω) :
    Prop extends IsLerayHopf ν T u₀ u uV where
  grad_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖nabla (uV t)‖ ≤ K

/-- Local strong solutions can be obtained by a Galerkin method without Stokes eigenfunctions. For every
smoothly bounded domain, every viscosity and every initial value in `V` there are a basis `w` of `V`
such that no Stokes eigenfunction occurs in any of the Galerkin spaces, approximate initial data `a m`
in the Galerkin spaces with `a m → u₀` in `V`, a time `T > 0` and Galerkin approximations `U m` on
`[0, T]`, a subsequence of which converges in `L²(0, T; L²(Ω))` to a strong solution. -/
theorem main : ∀ Ω : Set E, IsSmoothDomain Ω → ∀ ν : ℝ, 0 < ν → ∀ u₀ : V Ω,
    ∃ w : ℕ → V Ω, LinearIndependent ℝ w ∧
      Dense (Submodule.span ℝ (range w) : Set (V Ω)) ∧
      (∀ m, ∀ v ∈ galerkinSpace w m, ¬ IsStokesEigenfunction v) ∧
      ∃ a : ℕ → V Ω, (∀ m, a m ∈ galerkinSpace w m) ∧ Tendsto a atTop (𝓝 u₀) ∧
        ∃ T : ℝ, 0 < T ∧ ∃ U : ℕ → ℝ → V Ω, (∀ m, IsGalerkin ν T w m (a m) (U m)) ∧
          ∃ σ : ℕ → ℕ, StrictMono σ ∧
            ∃ (u : ℝ → Lp E 2 (volume.restrict Ω)) (uV : ℝ → V Ω), IsStrong ν T u₀ u uV ∧
              Tendsto (fun k => eLpNorm (fun t => vel (U (σ k) t) - u t) 2
                (volume.restrict (Ioo 0 T))) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_419733
