import Mathlib

/-!
# Exponential map of cotangent bundle and Morse theory on based loop space

Source: https://mathoverflow.net/questions/419124
Author: Someone (2022-03-28)

Let `M` be a compact smooth manifold, `q₀, q₁ ∈ M`, and `L_t : TM → ℝ` a smooth Lagrangian whose
action functional `𝓔_L(γ) = ∫₀¹ L(t, γ(t), γ'(t)) dt` on the based Sobolev path space
`Ω(M, q₀, q₁) = W^{1,2}_{q₀, q₁}([0, 1], M)` satisfies the Palais-Smale condition and has finite
Morse indices (bounded below). Given a critical point `q` of `𝓔_L`, a smooth map
`u : [0, ∞] × [0, 1] → T*M` with `π(u(0, ·)) ∈ Wᵘ(q)`, and a smooth vector field `Y` along `u`
with `dπ_{u(0, t)}(Y(0, t)) ∈ T_{π(u(0, t))} Wᵘ(q)`, the question asks whether
`t ↦ π(exp_{u(0, t)}(Y(0, t)))` lies in `Wᵘ(q)` for a Riemannian-submersion metric `g` on `T*M`,
for some specific complete Riemannian metric `g` on `T*M`, or more generally for some smooth
family of complete Riemannian metrics `(g_t)` on `T*M`.

Because any single (Riemannian-submersion or general) complete Riemannian metric `g` on `T*M`
defines the constant family `g_t ≡ g`, we state the weakest positive form: existence of a smooth
family `(g_t)` of complete Riemannian metrics on `T*M` preserving `Wᵘ(q)` under projected
exponential maps (with vanishing boundary vectors `Y(0, 0) = 0` and `Y(0, 1) = 0` so the
endpoints `q₀, q₁` are preserved). A proof constructs such a metric family; a disproof
simultaneously rules out every Riemannian-submersion metric, every single complete Riemannian
metric, and every smooth time-dependent family of complete Riemannian metrics on `T*M`.
-/

namespace OMA.S_mo_419124

open MeasureTheory Filter Topology
open scoped Manifold ContDiff

/-- Velocity vector `c'(s) ∈ T_{c(s)} N` of a curve `c : ℝ → N` in a smooth `n`-manifold. -/
noncomputable def curveVel (n : ℕ) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (c : ℝ → N) (s : ℝ) :
    TangentSpace (𝓡 n) (c s) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c s (1 : ℝ)

/-- Directional derivative `df_x(v) ∈ ℝ` of `f : M → ℝ` along `v ∈ T_x M`. -/
noncomputable def dirDiff (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (f : M → ℝ) (x : M)
    (v : TangentSpace (𝓡 d) x) : ℝ :=
  mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x v

/-- Canonical section constructor `⟨p, v⟩ ∈ TN` for `v ∈ T_p N`. -/
def mkTangent (n : ℕ) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (p : N) (v : TangentSpace (𝓡 n) p) :
    TangentBundle (𝓡 n) N :=
  Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p v

/-- A smooth Riemannian metric on a smooth `n`-manifold `N`. -/
structure RiemannianMetric (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] where
  inner : ∀ p : N, TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ
  smooth : ∀ V W : ∀ p : N, TangentSpace (𝓡 n) p,
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => mkTangent n p (V p)) →
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => mkTangent n p (W p)) →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => inner p (V p) (W p))
  symm : ∀ p v w, inner p v w = inner p w v
  pos : ∀ p v, v ≠ 0 → 0 < inner p v v

/-- A curve `c : ℝ → N` is a `g`-geodesic when it is smooth and stationary for the Riemannian
energy `r ↦ (1/2) ∫_a^b g(∂_s Γ(r, s), ∂_s Γ(r, s)) ds` under all smooth compactly supported
fixed-endpoint variations `Γ`. -/
def IsGeodesic (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) (c : ℝ → N) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c ∧
    ∀ (a b : ℝ), a < b → ∀ Γ : ℝ × ℝ → N,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Γ →
      (∀ s, Γ (0, s) = c s) →
      (∀ r s, s ∉ Set.Ioo a b → Γ (r, s) = c s) →
      HasDerivAt (fun r => (1 / 2 : ℝ) * ∫ s in a..b,
        g.inner (Γ (r, s)) (curveVel n (fun τ => Γ (r, τ)) s)
          (curveVel n (fun τ => Γ (r, τ)) s)) 0 0

/-- A complete smooth Riemannian metric on `N` with smooth exponential map `exp : TN → N`. -/
structure CompleteRiemannianMetric (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    extends RiemannianMetric n N where
  exp : TangentBundle (𝓡 n) N → N
  exp_smooth : ContMDiff (𝓡 n).tangent (𝓡 n) ∞ exp
  geodesic_unique : ∀ (p : N) (w : TangentSpace (𝓡 n) p),
    ∃! c : ℝ → N, IsGeodesic n N toRiemannianMetric c ∧ c 0 = p ∧ curveVel n c 0 = w
  exp_spec : ∀ (p : N) (w : TangentSpace (𝓡 n) p) (c : ℝ → N),
    IsGeodesic n N toRiemannianMetric c → c 0 = p → curveVel n c 0 = w →
    exp (mkTangent n p w) = c 1

/-- A smooth time-dependent family `(g_t)_{t ∈ ℝ}` of complete Riemannian metrics on `N`. -/
structure SmoothCompleteMetricFamily (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] where
  metric : ℝ → CompleteRiemannianMetric n N
  exp_family_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n).tangent) (𝓡 n) ∞
    (fun x : ℝ × TangentBundle (𝓡 n) N => (metric x.1).exp x.2)

/-- The Levi-Civita covariant derivative along smooth curves in `(M, gM)`. -/
structure LeviCivitaAlong (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : RiemannianMetric d M) where
  covDeriv : ∀ (γ : ℝ → M), (∀ t : ℝ, TangentSpace (𝓡 d) (γ t)) →
    ∀ t : ℝ, TangentSpace (𝓡 d) (γ t)
  covDeriv_smooth : ∀ (γ : ℝ → M) (ξ : ∀ t : ℝ, TangentSpace (𝓡 d) (γ t)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (ξ t)) →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (covDeriv γ ξ t))
  covDeriv_add : ∀ (γ : ℝ → M) (ξ ζ : ∀ t : ℝ, TangentSpace (𝓡 d) (γ t)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (ξ t)) →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (ζ t)) →
    ∀ t, covDeriv γ (fun τ => ξ τ + ζ τ) t = covDeriv γ ξ t + covDeriv γ ζ t
  covDeriv_smul : ∀ (γ : ℝ → M) (f : ℝ → ℝ) (ξ : ∀ t : ℝ, TangentSpace (𝓡 d) (γ t)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ → ContDiff ℝ ∞ f →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (ξ t)) →
    ∀ t, covDeriv γ (fun τ => f τ • ξ τ) t = deriv f t • ξ t + f t • covDeriv γ ξ t
  metric_compat : ∀ (γ : ℝ → M) (ξ ζ : ∀ t : ℝ, TangentSpace (𝓡 d) (γ t)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (ξ t)) →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d).tangent ∞ (fun t => mkTangent d (γ t) (ζ t)) →
    ∀ t, HasDerivAt (fun τ => gM.inner (γ τ) (ξ τ) (ζ τ))
      (gM.inner (γ t) (covDeriv γ ξ t) (ζ t) + gM.inner (γ t) (ξ t) (covDeriv γ ζ t)) t
  torsion_free : ∀ Γ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 d) ∞ Γ → ∀ r t,
    covDeriv (fun ρ => Γ (ρ, t)) (fun ρ => curveVel d (fun τ => Γ (ρ, τ)) t) r =
      covDeriv (fun τ => Γ (r, τ)) (fun τ => curveVel d (fun ρ => Γ (ρ, τ)) r) t
  dirDeriv : ∀ x : M, TangentSpace (𝓡 d) x → (∀ y : M, TangentSpace (𝓡 d) y) →
    TangentSpace (𝓡 d) x
  covDeriv_comp : ∀ (γ : ℝ → M) (V : ∀ y : M, TangentSpace (𝓡 d) y),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ →
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (fun y => mkTangent d y (V y)) →
    ∀ t, covDeriv γ (fun τ => V (γ τ)) t = dirDeriv (γ t) (curveVel d γ t) V

/-- Presentation of the smooth cotangent bundle `π : T*M → M` of a smooth `d`-manifold `M`
(canonically unique up to smooth vector-bundle isomorphism). -/
structure IsCotangentBundle (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (TstarM : Type) [TopologicalSpace TstarM]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) TstarM]
    [IsManifold (𝓡 (2 * d)) ∞ TstarM] where
  proj : TstarM → M
  proj_smooth : ContMDiff (𝓡 (2 * d)) (𝓡 d) ∞ proj
  proj_submersion : ∀ p : TstarM, Function.Surjective (mfderiv (𝓡 (2 * d)) (𝓡 d) proj p)
  pair : ∀ p : TstarM, TangentSpace (𝓡 d) (proj p) →L[ℝ] ℝ
  zeroSection : M → TstarM
  proj_zeroSection : ∀ x, proj (zeroSection x) = x
  pair_zeroSection : ∀ x v, pair (zeroSection x) v = 0
  zeroSection_smooth : ContMDiff (𝓡 d) (𝓡 (2 * d)) ∞ zeroSection
  pair_smooth : ∀ V : ∀ x : M, TangentSpace (𝓡 d) x,
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (fun x => mkTangent d x (V x)) →
    ContMDiff (𝓡 (2 * d)) 𝓘(ℝ, ℝ) ∞ (fun p => pair p (V (proj p)))
  diffSection : (M → ℝ) → M → TstarM
  proj_diffSection : ∀ f x, proj (diffSection f x) = x
  diffSection_smooth : ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓡 d) (𝓡 (2 * d)) ∞ (diffSection f)
  pair_diffSection : ∀ (f : M → ℝ) (V : ∀ x : M, TangentSpace (𝓡 d) x),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
    pair (diffSection f x) (V (proj (diffSection f x))) =
      dirDiff d f (proj (diffSection f x)) (V (proj (diffSection f x)))
  fiber_surj : ∀ (x : M) (α : TangentSpace (𝓡 d) x →L[ℝ] ℝ),
    ∃ p : TstarM, proj p = x ∧ ∀ V : ∀ y : M, TangentSpace (𝓡 d) y,
      pair p (V (proj p)) = α (V x)
  fiber_inj : ∀ p₁ p₂ : TstarM, proj p₁ = proj p₂ →
    (∀ V : ∀ y : M, TangentSpace (𝓡 d) y, pair p₁ (V (proj p₁)) = pair p₂ (V (proj p₂))) →
    p₁ = p₂

/-- Based Sobolev path space `Ω(M, q₀, q₁) = W^{1,2}_{q₀, q₁}([0, 1], M)`. -/
structure BasedPath (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : RiemannianMetric d M) (q₀ q₁ : M) where
  toFun : ℝ → M
  continuousOn : ContinuousOn toFun (Set.Icc 0 1)
  source : toFun 0 = q₀
  target : toFun 1 = q₁
  vel : ∀ t : ℝ, TangentSpace (𝓡 d) (toFun t)
  vel_sq_integrable : IntegrableOn (fun t => gM.inner (toFun t) (vel t) (vel t)) (Set.Icc 0 1)
  vel_measurable : ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
    AEStronglyMeasurable (fun t => dirDiff d f (toFun t) (vel t))
      (volume.restrict (Set.Icc 0 1))
  ftc : ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      f (toFun b) - f (toFun a) = ∫ t in a..b, dirDiff d f (toFun t) (vel t)

/-- Convergence in `Ω(M, q₀, q₁)` (uniform convergence together with `L²` velocity convergence). -/
def ConvergesH1 (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {gM : RiemannianMetric d M} {q₀ q₁ : M} {ι : Type} (l : Filter ι)
    (γs : ι → BasedPath d M gM q₀ q₁) (γ : BasedPath d M gM q₀ q₁) : Prop :=
  ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
    TendstoUniformlyOn (fun k t => f ((γs k).toFun t)) (fun t => f (γ.toFun t))
      l (Set.Icc 0 1) ∧
    Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1,
      (dirDiff d f ((γs k).toFun t) ((γs k).vel t) -
        dirDiff d f (γ.toFun t) (γ.vel t)) ^ 2) l (nhds 0)

/-- Vanishing-endpoint `W^{1,2}_0` tangent vector field `ξ ∈ T_γ Ω(M, q₀, q₁)` along `γ`,
with weak Levi-Civita covariant derivative `covVel`. -/
structure TangentPath (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : RiemannianMetric d M) (conn : LeviCivitaAlong d M gM) {q₀ q₁ : M}
    (γ : BasedPath d M gM q₀ q₁) where
  vec : ∀ t : ℝ, TangentSpace (𝓡 d) (γ.toFun t)
  vec_zero : vec 0 = 0
  vec_one : vec 1 = 0
  vec_continuous : ∀ V : ∀ x : M, TangentSpace (𝓡 d) x,
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (fun x => mkTangent d x (V x)) →
    ContinuousOn (fun t => gM.inner (γ.toFun t) (vec t) (V (γ.toFun t))) (Set.Icc 0 1)
  covVel : ∀ t : ℝ, TangentSpace (𝓡 d) (γ.toFun t)
  covVel_sq_integrable :
    IntegrableOn (fun t => gM.inner (γ.toFun t) (covVel t) (covVel t)) (Set.Icc 0 1)
  covVel_measurable : ∀ V : ∀ x : M, TangentSpace (𝓡 d) x,
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (fun x => mkTangent d x (V x)) →
    AEStronglyMeasurable (fun t => gM.inner (γ.toFun t) (covVel t) (V (γ.toFun t)))
      (volume.restrict (Set.Icc 0 1))
  weak_covDeriv : ∀ V : ∀ x : M, TangentSpace (𝓡 d) x,
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (fun x => mkTangent d x (V x)) →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      gM.inner (γ.toFun b) (vec b) (V (γ.toFun b)) -
        gM.inner (γ.toFun a) (vec a) (V (γ.toFun a)) =
        ∫ t in a..b, (gM.inner (γ.toFun t) (covVel t) (V (γ.toFun t)) +
          gM.inner (γ.toFun t) (vec t) (conn.dirDeriv (γ.toFun t) (γ.vel t) V))

/-- Canonical `H¹₀` inner product `∫₀¹ gM(D_t ξ, D_t ζ) dt` on `T_γ Ω(M, q₀, q₁)`. -/
noncomputable def h1Inner (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : RiemannianMetric d M) (conn : LeviCivitaAlong d M gM) {q₀ q₁ : M}
    (γ : BasedPath d M gM q₀ q₁) (ξ ζ : TangentPath d M gM conn γ) : ℝ :=
  ∫ t in (0 : ℝ)..1, gM.inner (γ.toFun t) (ξ.covVel t) (ζ.covVel t)

/-- Pointwise geodesic perturbation `t ↦ exp^{gM}_{γ(t)}(r • ξ(t))` of `γ` along `ξ`. -/
noncomputable def perturbCurve (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (γ : BasedPath d M gM.toRiemannianMetric q₀ q₁)
    (ξ : TangentPath d M gM.toRiemannianMetric conn γ) (r t : ℝ) : M :=
  gM.exp (mkTangent d (γ.toFun t) (r • ξ.vec t))

/-- Lagrangian action functional `𝓔_L(γ) = ∫₀¹ L(t, γ(t), γ'(t)) dt`. -/
noncomputable def lagrangianAction (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : RiemannianMetric d M) {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (γ : BasedPath d M gM q₀ q₁) : ℝ :=
  ∫ t in (0 : ℝ)..1, L t (mkTangent d (γ.toFun t) (γ.vel t))

/-- First variation `D𝓔_L(γ)[ξ] = d/dr|_{r=0} 𝓔_L(exp_γ(r ξ))`. -/
def HasFirstVar (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (γ : BasedPath d M gM.toRiemannianMetric q₀ q₁)
    (ξ : TangentPath d M gM.toRiemannianMetric conn γ) (val : ℝ) : Prop :=
  ∀ γr : ℝ → BasedPath d M gM.toRiemannianMetric q₀ q₁,
    (∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1, (γr r).toFun t = perturbCurve d M gM conn γ ξ r t) →
    HasDerivAt (fun r => lagrangianAction d M gM.toRiemannianMetric L (γr r)) val 0

/-- Second variation `D²𝓔_L(q)[ξ, ξ] = d²/dr²|_{r=0} 𝓔_L(exp_q(r ξ))`. -/
def HasSecondVar (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (q : BasedPath d M gM.toRiemannianMetric q₀ q₁)
    (ξ : TangentPath d M gM.toRiemannianMetric conn q) (val : ℝ) : Prop :=
  ∀ γr : ℝ → BasedPath d M gM.toRiemannianMetric q₀ q₁,
    (∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1, (γr r).toFun t = perturbCurve d M gM conn q ξ r t) →
    ∃ a : ℝ → ℝ, (∀ r, HasDerivAt
      (fun ρ => lagrangianAction d M gM.toRiemannianMetric L (γr ρ)) (a r) r) ∧
      HasDerivAt a val 0

/-- Every geodesic perturbation `exp_γ(r ξ)` belongs to `Ω(M, q₀, q₁)` and `𝓔_L` has first and
second variations along it. -/
def ActionDifferentiable (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    (q₀ q₁ : M) (L : ℝ → TangentBundle (𝓡 d) M → ℝ) : Prop :=
  (∀ γ : BasedPath d M gM.toRiemannianMetric q₀ q₁,
    ∀ ξ : TangentPath d M gM.toRiemannianMetric conn γ,
      (∃ γr : ℝ → BasedPath d M gM.toRiemannianMetric q₀ q₁,
        ∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1, (γr r).toFun t = perturbCurve d M gM conn γ ξ r t) ∧
      ∃ val : ℝ, HasFirstVar d M gM conn L γ ξ val) ∧
  (∀ γ : BasedPath d M gM.toRiemannianMetric q₀ q₁,
    ∀ ξ : TangentPath d M gM.toRiemannianMetric conn γ,
      ∃ val : ℝ, HasSecondVar d M gM conn L γ ξ val)

/-- A critical path `q ∈ Ω(M, q₀, q₁)` of the Lagrangian action functional `𝓔_L`. -/
def IsCriticalPath (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (q : BasedPath d M gM.toRiemannianMetric q₀ q₁) : Prop :=
  ∀ ξ : TangentPath d M gM.toRiemannianMetric conn q, HasFirstVar d M gM conn L q ξ 0

/-- The Palais-Smale condition on `Ω(M, q₀, q₁)` for `𝓔_L`. -/
def SatisfiesPalaisSmale (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    (q₀ q₁ : M) (L : ℝ → TangentBundle (𝓡 d) M → ℝ) : Prop :=
  ∀ (γs : ℕ → BasedPath d M gM.toRiemannianMetric q₀ q₁) (B : ℝ) (ε : ℕ → ℝ),
    (∀ k, |lagrangianAction d M gM.toRiemannianMetric L (γs k)| ≤ B) →
    Tendsto ε atTop (nhds 0) →
    (∀ k, ∀ ξ : TangentPath d M gM.toRiemannianMetric conn (γs k), ∀ val : ℝ,
      HasFirstVar d M gM conn L (γs k) ξ val →
      |val| ≤ ε k * Real.sqrt (h1Inner d M gM.toRiemannianMetric conn (γs k) ξ ξ)) →
    ∃ (φ : ℕ → ℕ) (γ : BasedPath d M gM.toRiemannianMetric q₀ q₁),
      StrictMono φ ∧ ConvergesH1 d M atTop (fun k => γs (φ k)) γ

/-- Every critical point of `𝓔_L` on `Ω(M, q₀, q₁)` has finite Morse index (automatically
bounded below by `0`). -/
def HasFiniteMorseIndices (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    (q₀ q₁ : M) (L : ℝ → TangentBundle (𝓡 d) M → ℝ) : Prop :=
  ∀ q : BasedPath d M gM.toRiemannianMetric q₀ q₁, IsCriticalPath d M gM conn L q →
    ∃ N : ℕ, ∀ (m : ℕ) (ξ : Fin m → TangentPath d M gM.toRiemannianMetric conn q),
      (∀ c : Fin m → ℝ, c ≠ 0 → ∃ t ∈ Set.Icc (0 : ℝ) 1, ∑ i, c i • (ξ i).vec t ≠ 0) →
      (∀ c : Fin m → ℝ, c ≠ 0 → ∀ ζ : TangentPath d M gM.toRiemannianMetric conn q,
        (∀ t, ζ.vec t = ∑ i, c i • (ξ i).vec t) →
        (∀ t, ζ.covVel t = ∑ i, c i • (ξ i).covVel t) →
        ∀ val : ℝ, HasSecondVar d M gM conn L q ζ val → val < 0) →
      m ≤ N

/-- A smooth Lagrangian `L_t : TM → ℝ` suitable for classical Morse theory on `Ω(M, q₀, q₁)`
(quadratic fiber coercivity, differentiable action, Palais-Smale condition, and finite Morse
indices bounded below). -/
def IsMorseLagrangian (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    (q₀ q₁ : M) (L : ℝ → TangentBundle (𝓡 d) M → ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d).tangent) 𝓘(ℝ, ℝ) ∞ (Function.uncurry L) ∧
    (∃ c₀ > (0 : ℝ), ∃ C₀ : ℝ, ∀ (t : ℝ) (x : M) (v : TangentSpace (𝓡 d) x),
      c₀ * gM.inner x v v - C₀ ≤ L t (mkTangent d x v)) ∧
    ActionDifferentiable d M gM conn q₀ q₁ L ∧
    SatisfiesPalaisSmale d M gM conn q₀ q₁ L ∧
    HasFiniteMorseIndices d M gM conn q₀ q₁ L

/-- A negative `H¹`-gradient flow line `η : ℝ → Ω(M, q₀, q₁)` of `𝓔_L`. -/
def IsNegGradFlowLine (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (η : ℝ → BasedPath d M gM.toRiemannianMetric q₀ q₁) : Prop :=
  (∀ s : ℝ, ConvergesH1 d M (nhds s) η (η s)) ∧
    ∃ dEta : ∀ s : ℝ, TangentPath d M gM.toRiemannianMetric conn (η s),
      (∀ (s t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
        HasDerivAt (fun σ => f ((η σ).toFun t))
          (dirDiff d f ((η s).toFun t) ((dEta s).vec t)) s) ∧
      (∀ (s : ℝ) (ξ : TangentPath d M gM.toRiemannianMetric conn (η s)),
        HasFirstVar d M gM conn L (η s) ξ
          (-h1Inner d M gM.toRiemannianMetric conn (η s) (dEta s) ξ))

/-- The unstable manifold `Wᵘ(q) ⊆ Ω(M, q₀, q₁)` of a critical path `q` of `𝓔_L`. -/
def unstableManifold (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (q : BasedPath d M gM.toRiemannianMetric q₀ q₁) :
    Set (BasedPath d M gM.toRiemannianMetric q₀ q₁) :=
  {γ | ∃ η : ℝ → BasedPath d M gM.toRiemannianMetric q₀ q₁,
    IsNegGradFlowLine d M gM conn L η ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (η 0).toFun t = γ.toFun t) ∧
    ConvergesH1 d M atBot η q}

/-- Membership `ξ ∈ T_γ Wᵘ(q)`: `ξ` is the `H¹`-velocity at `r = 0` of a curve in `Wᵘ(q)`
passing through `γ`. -/
def InTangentUnstable (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    {q₀ q₁ : M} (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (q γ : BasedPath d M gM.toRiemannianMetric q₀ q₁)
    (ξ : TangentPath d M gM.toRiemannianMetric conn γ) : Prop :=
  ∃ (δ : ℝ) (σ : ℝ → BasedPath d M gM.toRiemannianMetric q₀ q₁),
    0 < δ ∧ σ 0 = γ ∧
    (∀ r, |r| < δ → σ r ∈ unstableManifold d M gM conn L q) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
      HasDerivAt (fun r => f ((σ r).toFun t)) (dirDiff d f (γ.toFun t) (ξ.vec t)) 0) ∧
    (∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
      Tendsto (fun r : ℝ => r⁻¹ ^ 2 * ∫ t in Set.Icc (0 : ℝ) 1,
        (dirDiff d f ((σ r).toFun t) ((σ r).vel t) -
          dirDiff d f (γ.toFun t) (γ.vel t) -
          r * deriv (fun τ => dirDiff d f (γ.toFun τ) (ξ.vec τ)) t) ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0))

/-- A smooth map `u : [0, ∞] × [0, 1] → T*M` (smooth with uniform limit as `s → ∞`) and a
smooth vector field `Y` along `u` (with uniform limit as `s → ∞` and vanishing boundary values
at `t = 0, 1`) satisfying `π(u(0, ·)) ∈ Wᵘ(q)` and `dπ_{u(0, t)}(Y(0, t)) ∈ T_{π(u(0, t))} Wᵘ(q)`. -/
def IsAdmissibleLift (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (gM : CompleteRiemannianMetric d M) (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
    (TstarM : Type) [TopologicalSpace TstarM]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) TstarM]
    [IsManifold (𝓡 (2 * d)) ∞ TstarM]
    (cb : IsCotangentBundle d M TstarM) {q₀ q₁ : M}
    (L : ℝ → TangentBundle (𝓡 d) M → ℝ)
    (q : BasedPath d M gM.toRiemannianMetric q₀ q₁)
    (u : ℝ × ℝ → TstarM)
    (Y : ∀ z : ℝ × ℝ, TangentSpace (𝓡 (2 * d)) (u z)) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 (2 * d)) ∞ u ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 (2 * d)).tangent ∞
      (fun z => mkTangent (2 * d) (u z) (Y z)) ∧
    (∃ uInf : ℝ → TstarM, ∀ h : TstarM → ℝ, ContMDiff (𝓡 (2 * d)) 𝓘(ℝ, ℝ) ∞ h →
      TendstoUniformlyOn (fun s t => h (u (s, t))) (fun t => h (uInf t))
        atTop (Set.Icc 0 1)) ∧
    (∃ YInf : ℝ → TangentBundle (𝓡 (2 * d)) TstarM,
      ∀ H : TangentBundle (𝓡 (2 * d)) TstarM → ℝ,
        ContMDiff (𝓡 (2 * d)).tangent 𝓘(ℝ, ℝ) ∞ H →
        TendstoUniformlyOn
          (fun s t => H (mkTangent (2 * d) (u (s, t)) (Y (s, t))))
          (fun t => H (YInf t)) atTop (Set.Icc 0 1)) ∧
    Y (0, 0) = 0 ∧ Y (0, 1) = 0 ∧
    ∃ (γ : BasedPath d M gM.toRiemannianMetric q₀ q₁)
      (ξ : TangentPath d M gM.toRiemannianMetric conn γ),
      (∀ t, γ.toFun t = cb.proj (u (0, t))) ∧
      γ ∈ unstableManifold d M gM conn L q ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
        dirDiff d f (γ.toFun t) (ξ.vec t) =
          dirDiff (2 * d) (f ∘ cb.proj) (u (0, t)) (Y (0, t))) ∧
      InTangentUnstable d M gM conn L q γ ξ

/-- Question of MO 419124: for every compact smooth manifold `M`, endpoints `q₀, q₁ ∈ M`,
Morse-admissible Lagrangian `L_t : TM → ℝ`, and critical point `q` of `𝓔_L`, does there exist a
smooth family of complete Riemannian metrics `(g_t)` on `T*M` (including as special cases a
single complete Riemannian metric or a Riemannian-submersion metric) such that for every smooth
`u : [0, ∞] × [0, 1] → T*M` with `π(u(0, ·)) ∈ Wᵘ(q)` and smooth vector field `Y` along `u` with
`dπ_{u(0, t)}(Y(0, t)) ∈ T_{π(u(0, t))} Wᵘ(q)` (vanishing at `t = 0, 1`), the projected
exponential curve `t ↦ π(exp^{g_t}_{u(0, t)}(Y(0, t)))` lies in `Wᵘ(q)`? -/
theorem main :
    ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (gM : CompleteRiemannianMetric d M)
      (conn : LeviCivitaAlong d M gM.toRiemannianMetric)
      (TstarM : Type) [TopologicalSpace TstarM] [T2Space TstarM]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) TstarM]
      [IsManifold (𝓡 (2 * d)) ∞ TstarM]
      (cb : IsCotangentBundle d M TstarM)
      (q₀ q₁ : M)
      (L : ℝ → TangentBundle (𝓡 d) M → ℝ),
      IsMorseLagrangian d M gM conn q₀ q₁ L →
      ∀ q : BasedPath d M gM.toRiemannianMetric q₀ q₁,
        IsCriticalPath d M gM conn L q →
        ∃ g : SmoothCompleteMetricFamily (2 * d) TstarM,
          ∀ (u : ℝ × ℝ → TstarM) (Y : ∀ z : ℝ × ℝ, TangentSpace (𝓡 (2 * d)) (u z)),
            IsAdmissibleLift d M gM conn TstarM cb L q u Y →
            ∃ γ' : BasedPath d M gM.toRiemannianMetric q₀ q₁,
              (∀ t ∈ Set.Icc (0 : ℝ) 1, γ'.toFun t =
                cb.proj ((g.metric t).exp (mkTangent (2 * d) (u (0, t)) (Y (0, t))))) ∧
              γ' ∈ unstableManifold d M gM conn L q := by
  sorry

end OMA.S_mo_419124
