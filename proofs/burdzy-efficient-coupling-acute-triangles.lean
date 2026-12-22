import OMAStatements.S_burdzy_efficient_coupling_acute_triangles
import Mathlib

/-!
Problem: https://lefttosolve.com/p/burdzy-efficient-coupling-acute-triangles
Upstream: https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @agi2029

In every acute triangle `K` there are two different starting points and a coupling of the two reflected
Brownian motions (generator `Δ`) whose first meeting time `T` satisfies `P(T > t) ≤ exp (-(μ - ε) t)` for
every `ε > 0` and all large `t`, where `μ` is the Neumann spectral gap of `K`.

Scope: the statement asks for a coupling of the two processes on one probability space; it does not ask
that the coupling be Markovian or adapted to a common filtration, and the one built here is not. The two
starting points are chosen by the proof (almost every pair works).

* **Reflected paths.** In an acute triangle the inward normals pairwise meet at obtuse angles. So the
  reflection problem for a continuous path is solved near a corner by a contraction, the solutions are
  concatenated, they are unique, and the distance of two solutions driven by the same path does not
  increase. The solution is a measurable function `F` of the path (limit of projected Euler steps).
* **Uniform distribution.** The reflected motion is compared with the chain that makes the same steps and
  stays put when a step would leave `K`. The chain preserves the uniform distribution exactly; the mean
  square distance of the two tends to `0` with the step size (`sqd_tendsto`), so the reflected motion
  preserves it too (`invariant`).
* **Decay.** By Brownian scaling and Fatou's lemma the mean square of `P_t f` decreases at least at the rate
  given by twice its Dirichlet energy (`loss`). With the variational definition of `μ` this gives decay
  like `exp (-2 μ t)`, and with a Nash inequality a bound in terms of the mean absolute value of `f`
  (`decay_l1`). Summing over finer and finer partitions gives, for almost every starting point, total
  variation distance to equilibrium at most `C (N + 1)² exp (-μ N)` at integer times `N` (`good_ae'`).
* **Coupling.** For two such starting points, let the common part of the two laws at time `N` be their
  infimum. It can only grow along the evolution, and the newly common part is realised as a meeting at
  time `N` by thinning each motion separately. The two pictures have the same law of meeting time and
  place, so they are glued along it (`coupling`). After time `N` the mass not yet common is at most the
  total variation distance.
-/

/-! ## Running maxima -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-- running maximum of the positive part -/
noncomputable def runMax (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sSup ((fun θ : ℝ≥0 => max 0 (f (θ * t))) '' Icc 0 1)

lemma continuous_runMax {f : ℝ≥0 → ℝ} (hf : Continuous f) : Continuous (runMax f) := by
  have : Continuous (fun p : ℝ≥0 × ℝ≥0 => max 0 (f (p.2 * p.1))) := by fun_prop
  exact isCompact_Icc.continuous_sSup (f := fun t θ => max 0 (f (θ * t))) this

lemma runMax_bdd {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    BddAbove ((fun θ : ℝ≥0 => max 0 (f (θ * t))) '' Icc 0 1) :=
  (isCompact_Icc.image (by fun_prop)).bddAbove

lemma le_runMax' {f : ℝ≥0 → ℝ} (hf : Continuous f) {s t : ℝ≥0} (h : s ≤ t) :
    max 0 (f s) ≤ runMax f t := by
  refine le_csSup (runMax_bdd hf t) ⟨s / t, ⟨zero_le, div_le_one_of_le₀ h zero_le⟩, ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp at h; simp [h]
  · simp [div_mul_cancel₀ _ ht]

lemma le_runMax {f : ℝ≥0 → ℝ} (hf : Continuous f) {s t : ℝ≥0} (h : s ≤ t) :
    f s ≤ runMax f t := (le_max_right _ _).trans (le_runMax' hf h)

lemma runMax_nonneg {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) : 0 ≤ runMax f t :=
  (le_max_left _ _).trans (le_runMax' hf le_rfl)

lemma exists_runMax {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∃ s ≤ t, runMax f t = max 0 (f s) := by
  have hc : IsCompact ((fun θ : ℝ≥0 => max 0 (f (θ * t))) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨θ, hθ, h⟩ := hc.sSup_mem ⟨_, mem_image_of_mem _ (⟨le_rfl, zero_le⟩ : (0:ℝ≥0) ∈ Icc 0 1)⟩
  exact ⟨θ * t, mul_le_of_le_one_left' hθ.2, h.symm⟩

lemma runMax_mono {f : ℝ≥0 → ℝ} (hf : Continuous f) : Monotone (runMax f) := by
  intro s t h
  obtain ⟨r, hr, e⟩ := exists_runMax hf s
  rw [e]; exact le_runMax' hf (hr.trans h)

lemma runMax_le {f : ℝ≥0 → ℝ} (hf : Continuous f) {t : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ≤ t, f s ≤ C) : runMax f t ≤ C := by
  obtain ⟨r, hr, e⟩ := exists_runMax hf t
  rw [e]; exact max_le hC (h r hr)

lemma runMax_sub_le {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {C : ℝ}
    (h : ∀ s, |f s - g s| ≤ C) (t : ℝ≥0) : |runMax f t - runMax g t| ≤ C := by
  have key : ∀ {f g : ℝ≥0 → ℝ}, Continuous f → Continuous g → (∀ s, |f s - g s| ≤ C) →
      runMax f t - runMax g t ≤ C := by
    intro f g hf hg h
    obtain ⟨r, hr, e⟩ := exists_runMax hf t
    have h1 := le_runMax' hg hr
    have h2 := (abs_le.1 (h r)).2
    have h3 := (abs_nonneg _).trans (h r)
    rw [e]
    have : max 0 (f r) ≤ max 0 (g r) + C :=
      max_le (by linarith [le_max_left 0 (g r)]) (by linarith [le_max_right 0 (g r)])
    linarith
  exact abs_le.2 ⟨by linarith [key hg hf (fun s => by rw [abs_sub_comm]; exact h s)], key hf hg h⟩

/-- the two-face system -/
lemma exists_pair {g₁ g₂ : ℝ≥0 → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) {δ a : ℝ}
    (hb₁ : ∀ t, |g₁ t| ≤ δ) (hb₂ : ∀ t, |g₂ t| ≤ δ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ p₁ p₂ : ℝ≥0 → ℝ, Continuous p₁ ∧ Continuous p₂ ∧
      p₁ = runMax (fun s => g₁ s + a * p₂ s) ∧ p₂ = runMax (fun s => g₂ s + a * p₁ s) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ t, g₁ t + a * M ≤ M) → (∀ t, g₂ t + a * M ≤ M) →
        ∀ t, p₁ t ≤ M ∧ p₂ t ≤ M := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hb₁ 0)
  have c1 : ∀ p : BoundedContinuousFunction ℝ≥0 ℝ, Continuous (runMax (fun s => g₂ s + a * p s)) :=
    fun p => continuous_runMax (by fun_prop)
  have c3 : ∀ p : BoundedContinuousFunction ℝ≥0 ℝ,
      Continuous (fun s => g₁ s + a * runMax (fun s => g₂ s + a * p s) s) :=
    fun p => h₁.add (continuous_const.mul (c1 p))
  have c2 : ∀ p : BoundedContinuousFunction ℝ≥0 ℝ,
      Continuous (runMax (fun s => g₁ s + a * runMax (fun s => g₂ s + a * p s) s)) :=
    fun p => continuous_runMax (c3 p)
  have b1 : ∀ (p : BoundedContinuousFunction ℝ≥0 ℝ) t,
      runMax (fun s => g₂ s + a * p s) t ≤ δ + a * ‖p‖ := fun p t =>
    runMax_le (by fun_prop) (by positivity) fun s _ => add_le_add (le_of_abs_le (hb₂ s))
      (mul_le_mul_of_nonneg_left (le_of_abs_le (p.norm_coe_le_norm s)) ha0)
  have b2 : ∀ (p : BoundedContinuousFunction ℝ≥0 ℝ) t,
      runMax (fun s => g₁ s + a * runMax (fun s => g₂ s + a * p s) s) t
        ≤ δ + a * (δ + a * ‖p‖) := fun p t =>
    runMax_le (c3 p) (by positivity) fun s _ =>
      add_le_add (le_of_abs_le (hb₁ s)) (mul_le_mul_of_nonneg_left (b1 p s) ha0)
  let Φ : BoundedContinuousFunction ℝ≥0 ℝ → BoundedContinuousFunction ℝ≥0 ℝ := fun p =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (runMax (fun s => g₁ s + a * runMax (fun s => g₂ s + a * p s) s)) (c2 p)
      (δ + a * (δ + a * ‖p‖)) (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (runMax_nonneg (c3 p) t)]
        exact b2 p t)
  have hΦ : ∀ p t, Φ p t = runMax (fun s => g₁ s + a * runMax (fun s => g₂ s + a * p s) s) t :=
    fun p t => rfl
  have haa : a * a < 1 := by nlinarith
  have hK : ContractingWith ⟨a * a, mul_nonneg ha0 ha0⟩ Φ := by
    refine ⟨by exact_mod_cast haa, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg (mul_nonneg ha0 ha0) dist_nonneg)).2 fun t => ?_
    rw [hΦ, hΦ, Real.dist_eq]
    have h0 : (0:ℝ) ≤ dist p p' := dist_nonneg
    refine runMax_sub_le (c3 p) (c3 p') (fun s => ?_) t
    have : |runMax (fun s => g₂ s + a * p s) s - runMax (fun s => g₂ s + a * p' s) s|
        ≤ a * dist p p' := by
      refine runMax_sub_le (by fun_prop) (by fun_prop) (fun s => ?_) s
      have := BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := p') s
      rw [Real.dist_eq] at this
      calc _ = |a * (p s - p' s)| := by congr 1; ring
        _ = a * |p s - p' s| := by rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ _ := by gcongr
    calc _ = |a * (runMax (fun s => g₂ s + a * p s) s - runMax (fun s => g₂ s + a * p' s) s)| := by
          congr 1; rw [mul_sub]; abel
      _ = a * |runMax (fun s => g₂ s + a * p s) s - runMax (fun s => g₂ s + a * p' s) s| := by
          rw [abs_mul, abs_of_nonneg ha0]
      _ ≤ a * (a * dist p p') := by gcongr
      _ = _ := by rw [← mul_assoc]
  obtain ⟨p, hp⟩ : ∃ p, Φ p = p := ⟨_, hK.fixedPoint_isFixedPt⟩
  have hp' : (p : ℝ≥0 → ℝ) = runMax (fun s => g₁ s + a * runMax (fun s => g₂ s + a * p s) s) := by
    conv_lhs => rw [← hp]
    rfl
  refine ⟨p, runMax (fun s => g₂ s + a * p s), p.continuous, c1 p, hp', rfl, ?_⟩
  intro M hM m1 m2
  have key : ∀ n : ℕ, ∀ t, p t ≤ M + (a * a) ^ n * ‖p‖ ∧
      runMax (fun s => g₂ s + a * p s) t ≤ M + (a * a) ^ n * ‖p‖ := by
    have step : ∀ e : ℝ, 0 ≤ e → (∀ t, p t ≤ M + e) → ∀ t,
        runMax (fun s => g₂ s + a * p s) t ≤ M + a * e := fun e he h t =>
      runMax_le (by fun_prop) (by positivity) fun s _ => by nlinarith [m2 s, h s]
    intro n
    induction n with
    | zero =>
      have : ∀ t, p t ≤ M + ‖p‖ := fun t => by linarith [le_of_abs_le (p.norm_coe_le_norm t)]
      intro t
      refine ⟨by simpa using this t, ?_⟩
      have := step _ (norm_nonneg p) this t
      nlinarith [norm_nonneg p]
    | succ n ih =>
      have e0 : 0 ≤ (a * a) ^ n * ‖p‖ := by positivity
      have h2 := step _ e0 (fun t => (ih t).1)
      have h1 : ∀ t, p t ≤ M + (a * a) ^ (n+1) * ‖p‖ := by
        intro t
        rw [hp']
        refine runMax_le (c3 p) (by positivity) fun s _ => ?_
        have := mul_le_mul_of_nonneg_left (h2 s) ha0
        rw [pow_succ]; nlinarith [m1 s]
      intro t
      refine ⟨h1 t, (step _ (by positivity) h1 t).trans ?_⟩
      have : 0 ≤ (a * a) ^ (n+1) * ‖p‖ := by positivity
      nlinarith
  have lim : Tendsto (fun n : ℕ => M + (a * a) ^ n * ‖p‖) atTop (𝓝 (M + 0 * ‖p‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) haa).mul_const _).const_add _
  simp only [zero_mul, add_zero] at lim
  exact fun t => ⟨ge_of_tendsto' lim fun n => (key n t).1, ge_of_tendsto' lim fun n => (key n t).2⟩

end Burdzy

/-! ## The region and the two-face reflection problem -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A planar region with three sides whose inward normals meet at non-acute angles. -/
structure Dom where
  n : Fin 3 → Plane
  b : Fin 3 → ℝ
  q : ℝ
  d0 : ℝ
  c : Plane
  r : ℝ
  norm_n : ∀ i, ‖n i‖ = 1
  q0 : 0 ≤ q
  q1 : q < 1
  obt : ∀ i j, i ≠ j → 0 ≤ -⟪n i, n j⟫ ∧ -⟪n i, n j⟫ ≤ q
  d0pos : 0 < d0
  far : ∀ x, (∀ i, b i ≤ ⟪n i, x⟫) → ∃ i, b i + d0 ≤ ⟪n i, x⟫
  rpos : 0 < r
  ball : ∀ i, b i + r ≤ ⟪n i, c⟫
  bdd : Bornology.IsBounded {x : Plane | ∀ i, b i ≤ ⟪n i, x⟫}

namespace Dom
variable (D : Dom)

def K : Set Plane := {x | ∀ i, D.b i ≤ ⟪D.n i, x⟫}

noncomputable def u (i : Fin 3) (x : Plane) : ℝ := ⟪D.n i, x⟫ - D.b i

lemma mem_K {x : Plane} : x ∈ D.K ↔ ∀ i, 0 ≤ D.u i x := by simp [K, u]

lemma continuous_u (i : Fin 3) : Continuous (D.u i) := by unfold u; fun_prop

lemma u_sub (i : Fin 3) (x y : Plane) : D.u i x - D.u i y = ⟪D.n i, x - y⟫ := by
  simp [u, inner_sub_right]

lemma u_lip (i : Fin 3) (x y : Plane) : D.u i x - D.u i y ≤ ‖x - y‖ := by
  rw [u_sub]; exact (real_inner_le_norm _ _).trans (by rw [D.norm_n, one_mul])

lemma isClosed_K : IsClosed D.K := by
  have : D.K = ⋂ i, {x | D.b i ≤ ⟪D.n i, x⟫} := by ext; simp [K]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

lemma isCompact_K : IsCompact D.K := Metric.isCompact_of_isClosed_isBounded D.isClosed_K D.bdd

lemma convex_K : Convex ℝ D.K := by
  intro x hx y hy a b ha hb hab i
  have h1 := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 := mul_le_mul_of_nonneg_left (hy i) hb
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc D.b i = a * D.b i + b * D.b i := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add h1 h2

/-- A solution up to time `T` of the reflection problem driven by `w`, started at `x`. -/
structure Sol (T : ℝ≥0) (x : Plane) (w X : ℝ≥0 → Plane) (L : ℝ≥0 → Fin 3 → ℝ) : Prop where
  cX : Continuous X
  mem : ∀ t ≤ T, X t ∈ D.K
  cL : Continuous L
  mono : ∀ i, Monotone fun t => L t i
  zero : L 0 = 0
  flat : ∀ i a b, a ≤ b → b ≤ T → (∀ s, a ≤ s → s ≤ b → 0 < D.u i (X s)) → L b i = L a i
  eq : ∀ t, X t = x + w t + ∑ i, L t i • D.n i

lemma three (i₀ : Fin 3) : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₁ ≠ i₂ ∧
    (∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂) := by
  revert i₀; decide

lemma sum_three' {M : Type*} [AddCommMonoid M] {i₀ i₁ i₂ : Fin 3} (h1 : i₁ ≠ i₀) (h2 : i₂ ≠ i₀)
    (h3 : i₁ ≠ i₂) (h : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂) (f : Fin 3 → M) :
    ∑ i, f i = f i₀ + f i₁ + f i₂ := by
  have : (Finset.univ : Finset (Fin 3)) = {i₀, i₁, i₂} := by
    ext i; simpa using h i
  rw [this, Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair h3, add_assoc]

lemma flat_aux {g p₂ p₁ : ℝ≥0 → ℝ} {a : ℝ} (hg : Continuous g) (h2 : Continuous p₂)
    (h : p₁ = runMax (fun s => g s + a * p₂ s)) {s t : ℝ≥0} (hst : s ≤ t)
    (hpos : ∀ r, s ≤ r → r ≤ t → 0 < p₁ r - (g r + a * p₂ r)) : p₁ t = p₁ s := by
  have hc : Continuous (fun s => g s + a * p₂ s) := by fun_prop
  have hm : Monotone p₁ := h ▸ runMax_mono hc
  refine le_antisymm ?_ (hm hst)
  obtain ⟨r, hr, e⟩ := exists_runMax hc t
  rw [← h] at e
  by_cases hrs : r ≤ s
  · rw [e, h]; exact le_runMax' hc hrs
  · rw [e]
    have h0 : 0 ≤ p₁ s := by rw [h]; exact runMax_nonneg hc s
    refine max_le h0 ?_
    by_contra hcon
    push Not at hcon
    have h4 := hpos r (le_of_not_ge hrs) hr
    have h5 := hm hr
    rw [e, max_eq_right (h0.trans hcon.le)] at h5
    linarith

lemma exists_local : ∃ δ > 0, ∀ (h : ℝ≥0) (x : Plane), x ∈ D.K → ∀ w : ℝ≥0 → Plane, Continuous w →
    w 0 = 0 → (∀ t ≤ h, ‖w t‖ ≤ δ) → ∃ X L, D.Sol h x w X L := by
  have q0 := D.q0
  have q1 : 0 < 1 - D.q := by linarith [D.q1]
  have d0 := D.d0pos
  refine ⟨D.d0 * (1 - D.q) / 4, by positivity, fun h x hx w hw w0 hwδ => ?_⟩
  set δ := D.d0 * (1 - D.q) / 4 with hδ
  have hδd : δ ≤ D.d0 / 4 := by rw [hδ]; nlinarith
  obtain ⟨i₀, hi₀⟩ := D.far x hx
  obtain ⟨i₁, i₂, h1, h2, h3, hall⟩ := three i₀
  set a := -⟪D.n i₁, D.n i₂⟫ with ha
  have a0 : 0 ≤ a := (D.obt _ _ h3).1
  have aq : a ≤ D.q := (D.obt _ _ h3).2
  set w' : ℝ≥0 → Plane := fun t => w (min t h) with hw'
  have cw' : Continuous w' := by fun_prop
  have w'δ : ∀ t, ‖w' t‖ ≤ δ := fun t => hwδ _ (min_le_right _ _)
  have hin : ∀ i t, |⟪D.n i, w' t⟫| ≤ δ := fun i t =>
    (abs_real_inner_le_norm _ _).trans (by rw [D.norm_n, one_mul]; exact w'δ t)
  have hux : ∀ i, 0 ≤ D.u i x := D.mem_K.1 hx
  set g : Fin 3 → ℝ≥0 → ℝ := fun i t => -(D.u i x + ⟪D.n i, w' t⟫) with hg
  have cg : ∀ i, Continuous (g i) := fun i => by simp only [hg]; fun_prop
  have hgδ : ∀ i t, g i t ≤ δ := fun i t => by
    have := (abs_le.1 (hin i t)).1
    have := hux i
    simp only [hg]; linarith
  have hgb : ∀ i t, |g i t| ≤ D.u i₁ x + D.u i₂ x + D.u i₀ x + δ := fun i t => by
    have h1' := abs_le.1 (hin i t)
    have := hux i₀; have := hux i₁; have := hux i₂
    have hle : D.u i x ≤ D.u i₁ x + D.u i₂ x + D.u i₀ x := by
      rcases hall i with h | h | h <;> rw [h] <;> linarith
    have := hux i
    simp only [hg, abs_neg]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨p₁, p₂, cp1, cp2, e1, e2, hM⟩ :=
    exists_pair (cg i₁) (cg i₂) (hgb i₁) (hgb i₂) a0 (aq.trans_lt D.q1)
  have hM' := hM (D.d0 / 4) (by positivity)
    (fun t => by have := hgδ i₁ t; nlinarith) (fun t => by have := hgδ i₂ t; nlinarith)
  have f1 : Continuous (fun s => g i₁ s + a * p₂ s) := (cg i₁).add (continuous_const.mul cp2)
  have f2 : Continuous (fun s => g i₂ s + a * p₁ s) := (cg i₂).add (continuous_const.mul cp1)
  have p10 : ∀ t, 0 ≤ p₁ t := fun t => by rw [e1]; exact runMax_nonneg f1 t
  have p20 : ∀ t, 0 ≤ p₂ t := fun t => by rw [e2]; exact runMax_nonneg f2 t
  set L : ℝ≥0 → Fin 3 → ℝ := fun t i => if i = i₁ then p₁ t else if i = i₂ then p₂ t else 0 with hL
  have L0 : ∀ t, L t i₀ = 0 := fun t => by simp [hL, h1.symm, h2.symm]
  have L1 : ∀ t, L t i₁ = p₁ t := fun t => by simp [hL]
  have L2 : ∀ t, L t i₂ = p₂ t := fun t => by simp [hL, h3.symm]
  have hsum : ∀ t, ∑ i, L t i • D.n i = p₁ t • D.n i₁ + p₂ t • D.n i₂ := fun t => by
    rw [sum_three' h1 h2 h3 hall, L0, L1, L2, zero_smul, zero_add]
  set X : ℝ≥0 → Plane := fun t => x + w t + ∑ i, L t i • D.n i with hX
  have cL : Continuous L := by
    refine continuous_pi fun i => ?_
    rcases hall i with h | h | h <;> subst h
    · simp only [L0]; fun_prop
    · simpa only [L1]
    · simpa only [L2]
  have cX : Continuous X := by
    have := fun i => (continuous_apply i).comp cL
    simp only [hX]
    refine (continuous_const.add hw).add (continuous_finsetSum _ fun i _ => ?_)
    exact (this i).smul continuous_const
  have nn : ∀ i, ⟪D.n i, D.n i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, D.norm_n]; norm_num
  have hu : ∀ i, ∀ t ≤ h, D.u i (X t) = -g i t + p₁ t * ⟪D.n i, D.n i₁⟫ + p₂ t * ⟪D.n i, D.n i₂⟫ := by
    intro i t ht
    simp only [hX, hsum, u, hg, hw', min_eq_left ht, inner_add_right, inner_smul_right]
    ring
  have hu1 : ∀ t ≤ h, D.u i₁ (X t) = p₁ t - (g i₁ t + a * p₂ t) := fun t ht => by
    rw [hu _ t ht, nn, ha]; ring
  have hu2 : ∀ t ≤ h, D.u i₂ (X t) = p₂ t - (g i₂ t + a * p₁ t) := fun t ht => by
    rw [hu _ t ht, nn, ha, real_inner_comm]; ring
  refine ⟨X, L, cX, fun t ht => D.mem_K.2 fun i => ?_, cL, fun i => ?_, ?_, fun i s t hst hth hp => ?_,
    fun t => rfl⟩
  · rcases hall i with h' | h' | h' <;> subst h'
    · rw [hu _ t ht]
      have o1 := D.obt i i₁ h1.symm
      have o2 := D.obt i i₂ h2.symm
      have b1 := hM' t
      have := p10 t; have := p20 t
      have g0 : 3 * D.d0 / 4 ≤ -g i t := by
        have := (abs_le.1 (hin i t)).1
        have : D.d0 ≤ D.u i x := by simp only [u]; linarith
        simp only [hg]; linarith
      nlinarith
    · rw [hu1 t ht, sub_nonneg]; conv_rhs => rw [e1]
      exact le_runMax f1 le_rfl
    · rw [hu2 t ht, sub_nonneg]; conv_rhs => rw [e2]
      exact le_runMax f2 le_rfl
  · rcases hall i with h' | h' | h' <;> subst h'
    · simp only [L0]; exact monotone_const
    · simp only [L1]; rw [e1]; exact runMax_mono f1
    · simp only [L2]; rw [e2]; exact runMax_mono f2
  · have w'0 : w' 0 = 0 := by simp [hw', w0]
    have z : ∀ i, g i 0 ≤ 0 := fun i => by simp only [hg, w'0, inner_zero_right]; linarith [hux i]
    have z1 : p₁ 0 ≤ max 0 (a * p₂ 0) := by
      obtain ⟨s, hs, e⟩ := exists_runMax f1 0
      obtain rfl : s = 0 := le_antisymm hs zero_le
      rw [← e1] at e; rw [e]
      exact max_le_max le_rfl (by linarith [z i₁])
    have z2 : p₂ 0 ≤ max 0 (a * p₁ 0) := by
      obtain ⟨s, hs, e⟩ := exists_runMax f2 0
      obtain rfl : s = 0 := le_antisymm hs zero_le
      rw [← e2] at e; rw [e]
      exact max_le_max le_rfl (by linarith [z i₂])
    rw [max_eq_right (mul_nonneg a0 (p20 0))] at z1
    rw [max_eq_right (mul_nonneg a0 (p10 0))] at z2
    have := p10 0; have := p20 0
    have a1 : a < 1 := aq.trans_lt D.q1
    have zz : p₁ 0 = 0 := by nlinarith
    have zz2 : p₂ 0 = 0 := by nlinarith
    funext i
    rcases hall i with h' | h' | h' <;> subst h' <;> simp [L0, L1, L2, zz, zz2]
  · rcases hall i with h' | h' | h' <;> subst h'
    · simp [L0]
    · rw [L1, L1]
      exact flat_aux (cg _) cp2 e1 hst fun r hr hr' => by
        rw [← hu1 r (hr'.trans hth)]; exact hp r hr hr'
    · rw [L2, L2]
      exact flat_aux (cg _) cp1 e2 hst fun r hr hr' => by
        rw [← hu2 r (hr'.trans hth)]; exact hp r hr hr'

end Dom
end Burdzy

/-! ## Uniqueness, contraction and global existence of reflected paths -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable {D : Dom}

lemma Sol.step {T x w X L} (S : D.Sol T x w X L) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {ε : ℝ}
    (hε : ∀ r, s ≤ r → r ≤ t → ‖X t - X r‖ ≤ ε) {y : Plane} (hy : y ∈ D.K) :
    ⟪X t - y, ∑ i, (L t i - L s i) • D.n i⟫ ≤ ε * ∑ i, (L t i - L s i) := by
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_smul_right, mul_comm]
  have h0 : 0 ≤ L t i - L s i := sub_nonneg.2 (S.mono i hst)
  by_cases h : ∀ r, s ≤ r → r ≤ t → 0 < D.u i (X r)
  · rw [S.flat i s t hst htT h]; simp
  · push Not at h
    obtain ⟨r, hr, hr', hu⟩ := h
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h1 := D.u_lip i (X t) (X r)
    have h2 := D.mem_K.1 hy i
    rw [real_inner_comm, ← D.u_sub]
    linarith [hε r hr hr']

lemma Sol.sub_eq {T x w X L} (S : D.Sol T x w X L) (s t : ℝ≥0) :
    X t - X s = (w t - w s) + ∑ i, (L t i - L s i) • D.n i := by
  rw [S.eq, S.eq]; simp only [sub_smul, Finset.sum_sub_distrib]; abel

lemma Sol.zero_eq {T x w X L} (S : D.Sol T x w X L) (hw : w 0 = 0) : X 0 = x := by
  rw [S.eq, S.zero, hw]; simp

lemma sq_step (a b : Plane) : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ 2 * ⟪a, a - b⟫ := by
  have : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖a - b‖]

lemma mesh {X : ℝ≥0 → Plane} (hX : Continuous X) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k < n + 1 → ∀ r r', (k:ℝ≥0) * (T / (n + 1)) ≤ r →
      r ≤ ((k + 1 : ℕ):ℝ≥0) * (T / (n + 1)) → (k:ℝ≥0) * (T / (n + 1)) ≤ r' →
      r' ≤ ((k + 1 : ℕ):ℝ≥0) * (T / (n + 1)) → ‖X r - X r'‖ ≤ ε := by
  have hu := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
    hX.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((T:ℝ) / δ)
  refine ⟨N, fun n hn k hk r r' h1 h2 h3 h4 => ?_⟩
  have hT : ((k + 1 : ℕ):ℝ≥0) * (T / (n + 1)) ≤ T := by
    have : ((k + 1 : ℕ):ℝ≥0) ≤ (n:ℝ≥0) + 1 := by exact_mod_cast hk
    calc _ ≤ ((n:ℝ≥0) + 1) * (T / (n + 1)) := by gcongr
      _ = T := by field_simp
  rw [← dist_eq_norm]
  refine h r ⟨zero_le, h2.trans hT⟩ r' ⟨zero_le, h4.trans hT⟩ ?_
  have hd : ((T:ℝ) / (n + 1)) ≤ δ := by
    have : (T:ℝ) / δ < n + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    rw [div_lt_iff₀ hδ] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have e1 : (k:ℝ) * (T / (n + 1)) ≤ r := by exact_mod_cast h1
  have e2 : (r:ℝ) ≤ ((k:ℝ) + 1) * (T / (n + 1)) := by exact_mod_cast h2
  have e3 : (k:ℝ) * (T / (n + 1)) ≤ r' := by exact_mod_cast h3
  have e4 : (r':ℝ) ≤ ((k:ℝ) + 1) * (T / (n + 1)) := by exact_mod_cast h4
  rw [NNReal.dist_eq]
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma mesh_last (T : ℝ≥0) (n : ℕ) : ((n + 1 : ℕ):ℝ≥0) * (T / (n + 1)) = T := by
  push_cast; field_simp

lemma mesh_le (T : ℝ≥0) {n k : ℕ} (hk : k ≤ n + 1) : (k:ℝ≥0) * (T / (n + 1)) ≤ T := by
  have : (k:ℝ≥0) ≤ (n:ℝ≥0) + 1 := by exact_mod_cast hk
  calc _ ≤ ((n:ℝ≥0) + 1) * (T / (n + 1)) := by gcongr
    _ = T := by field_simp

lemma mesh_mono (T : ℝ≥0) (n k : ℕ) :
    (k:ℝ≥0) * (T / (n + 1)) ≤ ((k + 1 : ℕ):ℝ≥0) * (T / (n + 1)) := by
  gcongr; exact Nat.le_succ k

/-- Two solutions with the same driving path do not separate. -/
lemma Sol.contr {T x y w X L Y M} (S : D.Sol T x w X L) (S' : D.Sol T y w Y M) (hw : w 0 = 0) :
    ‖X T - Y T‖ ≤ ‖x - y‖ := by
  have key : ∀ ε > 0, ‖X T - Y T‖ ^ 2 ≤ ‖x - y‖ ^ 2 + 2 * ε * (∑ i, L T i + ∑ i, M T i) := by
    intro ε hε
    obtain ⟨N₁, h₁⟩ := mesh S.cX T hε
    obtain ⟨N₂, h₂⟩ := mesh S'.cX T hε
    set n := max N₁ N₂
    set τ : ℕ → ℝ≥0 := fun k => (k:ℝ≥0) * (T / (n + 1)) with hτ
    have ind : ∀ k ≤ n + 1, ‖X (τ k) - Y (τ k)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 + 2 * ε * (∑ i, L (τ k) i + ∑ i, M (τ k) i) := by
      intro k
      induction k with
      | zero => intro _; simp [hτ, S.zero_eq hw, S'.zero_eq hw, S.zero, S'.zero]
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have m := mesh_mono T n k
        have le := mesh_le T hk
        have a1 := S.step (y := Y (τ (k+1))) m le (ε := ε)
          (fun r hr hr' => h₁ n (le_max_left _ _) k (by omega) _ r m le_rfl hr hr') (S'.mem _ le)
        have a2 := S'.step (y := X (τ (k+1))) m le (ε := ε)
          (fun r hr hr' => h₂ n (le_max_right _ _) k (by omega) _ r m le_rfl hr hr') (S.mem _ le)
        have a3 := sq_step (X (τ (k+1)) - Y (τ (k+1))) (X (τ k) - Y (τ k))
        have e : X (τ (k+1)) - Y (τ (k+1)) - (X (τ k) - Y (τ k)) =
            ∑ i, (L (τ (k+1)) i - L (τ k) i) • D.n i - ∑ i, (M (τ (k+1)) i - M (τ k) i) • D.n i := by
          have e1 := S.sub_eq (τ k) (τ (k+1))
          have e2 := S'.sub_eq (τ k) (τ (k+1))
          calc _ = (X (τ (k+1)) - X (τ k)) - (Y (τ (k+1)) - Y (τ k)) := by abel
            _ = _ := by rw [e1, e2]; abel
        rw [e, inner_sub_right] at a3
        rw [← neg_sub (X (τ (k+1))), inner_neg_left] at a2
        simp only [Finset.sum_sub_distrib] at a1 a2
        change _ ≤ ε * (∑ i, L (τ (k+1)) i - ∑ i, L (τ k) i) at a1
        change _ ≤ ε * (∑ i, M (τ (k+1)) i - ∑ i, M (τ k) i) at a2
        nlinarith
    have := ind (n+1) le_rfl
    simpa only [hτ, mesh_last] using this
  have lim : Tendsto (fun ε : ℝ => ‖x - y‖ ^ 2 + 2 * ε * (∑ i, L T i + ∑ i, M T i)) (𝓝[>] 0)
      (𝓝 (‖x - y‖ ^ 2 + 2 * 0 * (∑ i, L T i + ∑ i, M T i))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  simp only [mul_zero, zero_mul, add_zero] at lim
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (ge_of_tendsto lim (eventually_mem_nhdsWithin.mono key))

lemma Sol.mono_T {T T' x w X L} (S : D.Sol T x w X L) (h : T' ≤ T) : D.Sol T' x w X L :=
  ⟨S.cX, fun t ht => S.mem t (ht.trans h), S.cL, S.mono, S.zero,
    fun i a b hab hb => S.flat i a b hab (hb.trans h), S.eq⟩

lemma Sol.unique {T x w X L Y M} (S : D.Sol T x w X L) (S' : D.Sol T x w Y M) (hw : w 0 = 0) :
    X T = Y T := by
  have := S.contr S' hw
  simpa [sub_eq_zero] using this

lemma Sol.concat {T h x w X L X' L'} (S : D.Sol T x w X L) (cw : Continuous w)
    (S' : D.Sol h (X T) (fun t => w (T + t) - w T) X' L') :
    ∃ X'' L'', D.Sol (T + h) x w X'' L'' ∧ (∀ t ≤ T, X'' t = X t ∧ L'' t = L t) := by
  set L'' : ℝ≥0 → Fin 3 → ℝ := fun t => L (min t T) + L' (t - T) with hL
  set X'' : ℝ≥0 → Plane := fun t => x + w t + ∑ i, L'' t i • D.n i with hX
  have cL := S.cL
  have cL' := S'.cL
  have cL'' : Continuous L'' := by fun_prop
  have a1 : ∀ t ≤ T, L'' t = L t := fun t ht => by
    simp [hL, min_eq_left ht, tsub_eq_zero_of_le ht, S'.zero]
  have b1 : ∀ t ≤ T, X'' t = X t := fun t ht => by simp only [hX, a1 t ht]; rw [S.eq]
  have a2 : ∀ t, L'' (T + t) = L T + L' t := fun t => by simp [hL]
  have b2 : ∀ t, X'' (T + t) = X' t := fun t => by
    simp only [hX, a2]
    rw [S'.eq, S.eq]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  have cX'' : Continuous X'' := by
    have := fun i => (continuous_apply i).comp cL''
    refine (continuous_const.add cw).add (continuous_finsetSum _ fun i _ => ?_)
    exact (this i).smul continuous_const
  have f1 : ∀ i a b, a ≤ b → b ≤ T → (∀ s, a ≤ s → s ≤ b → 0 < D.u i (X'' s)) →
      L'' b i = L'' a i := by
    intro i a b hab hb h
    rw [a1 b hb, a1 a (hab.trans hb)]
    exact S.flat i a b hab hb fun s hs hs' => by rw [← b1 s (hs'.trans hb)]; exact h s hs hs'
  have f2 : ∀ i a b, T ≤ a → a ≤ b → b ≤ T + h → (∀ s, a ≤ s → s ≤ b → 0 < D.u i (X'' s)) →
      L'' b i = L'' a i := by
    intro i a b hTa hab hb h
    obtain ⟨a, rfl⟩ := exists_add_of_le hTa
    obtain ⟨b, rfl⟩ := exists_add_of_le (hTa.trans hab)
    rw [a2, a2, Pi.add_apply, Pi.add_apply]
    rw [add_le_add_iff_left] at hab hb
    rw [S'.flat i a b hab hb fun s hs hs' => by
      rw [← b2]; exact h _ (by gcongr) (by gcongr)]
  refine ⟨X'', L'', ⟨cX'', ?_, cL'', ?_, ?_, ?_, fun t => rfl⟩, fun t ht => ⟨b1 t ht, a1 t ht⟩⟩
  · intro t ht
    rcases le_total t T with h' | h'
    · rw [b1 t h']; exact S.mem t h'
    · obtain ⟨t, rfl⟩ := exists_add_of_le h'
      rw [b2]; exact S'.mem t (by rwa [add_le_add_iff_left] at ht)
  · intro i s t hst
    exact add_le_add (S.mono i (min_le_min_right _ hst)) (S'.mono i (tsub_le_tsub_right hst _))
  · rw [a1 0 zero_le, S.zero]
  · intro i a b hab hb h
    rcases le_total b T with h1 | h1
    · exact f1 i a b hab h1 h
    · rcases le_total a T with h2 | h2
      · rw [f2 i T b le_rfl h1 hb fun s hs hs' => h s (h2.trans hs) hs',
          f1 i a T h2 le_rfl fun s hs hs' => h s hs (hs'.trans h1)]
      · exact f2 i a b h2 hab hb h

lemma zero_sol {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w) (hw : w 0 = 0) :
    ∃ X L, D.Sol 0 x w X L := by
  obtain ⟨δ, hδ, h⟩ := D.exists_local
  exact h 0 x hx w cw hw fun t ht => by
    obtain rfl : t = 0 := le_antisymm ht zero_le
    rw [hw, norm_zero]; exact hδ.le

/-- extension of a solution -/
lemma Sol.extend {T x w X L} (S : D.Sol T x w X L) (cw : Continuous w) (hw : w 0 = 0) (T' : ℝ≥0)
    (hT : T ≤ T') : ∃ X' L', D.Sol T' x w X' L' ∧ ∀ t ≤ T, X' t = X t ∧ L' t = L t := by
  obtain ⟨δ, hδ, hloc⟩ := D.exists_local
  obtain ⟨N, hN⟩ := mesh cw T' hδ
  have hm := hN N le_rfl
  set h := T' / ((N:ℝ≥0) + 1)
  have ind : ∀ k : ℕ, ∃ X' L', D.Sol (max T (min T' (k * h))) x w X' L' ∧
      ∀ t ≤ T, X' t = X t ∧ L' t = L t := by
    intro k
    induction k with
    | zero => exact ⟨X, L, by simpa using S, fun t _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      obtain ⟨X₁, L₁, S₁, e₁⟩ := ih
      set T₁ := max T (min T' (k * h)) with hT₁
      set T₂ := max T (min T' (((k + 1 : ℕ):ℝ≥0) * h)) with hT₂
      have h12 : T₁ ≤ T₂ := by rw [hT₁, hT₂]; gcongr; exact Nat.le_succ k
      have hd : ∀ t ≤ T₂ - T₁, ‖w (T₁ + t) - w T₁‖ ≤ δ := by
        intro t ht
        by_cases hk : k < N + 1
        · by_cases hc : ((k + 1 : ℕ):ℝ≥0) * h ≤ T
          · have : T₂ = T := by rw [hT₂]; exact max_eq_left ((min_le_right _ _).trans hc)
            have : T₂ - T₁ = 0 := tsub_eq_zero_of_le (by rw [this]; exact le_max_left _ _)
            rw [this] at ht
            obtain rfl : t = 0 := le_antisymm ht zero_le
            simpa using hδ.le
          · push Not at hc
            have g1 : ((k + 1 : ℕ):ℝ≥0) * h ≤ T' := mesh_le T' (by omega)
            have g0 : (k:ℝ≥0) * h ≤ T' := (mesh_mono T' N k).trans g1
            have e2 : T₂ = ((k + 1 : ℕ):ℝ≥0) * h := by
              rw [hT₂, min_eq_right g1, max_eq_right hc.le]
            have e1 : (k:ℝ≥0) * h ≤ T₁ := by rw [hT₁, min_eq_right g0]; exact le_max_right _ _
            have : T₁ + t ≤ T₂ := by
              calc T₁ + t ≤ T₁ + (T₂ - T₁) := by gcongr
                _ = T₂ := add_tsub_cancel_of_le h12
            exact hm k hk _ _ (e1.trans le_self_add) (this.trans e2.le) e1 (h12.trans e2.le)
        · have : T' ≤ (k:ℝ≥0) * h := by
            rw [← mesh_last T' N]
            have : N + 1 ≤ k := by omega
            exact mul_le_mul_left (by exact_mod_cast this) _
          have e : T₂ - T₁ = 0 := tsub_eq_zero_of_le (by
            rw [hT₁, hT₂, min_eq_left this, min_eq_left (this.trans (mesh_mono T' N k))])
          rw [e] at ht
          obtain rfl : t = 0 := le_antisymm ht zero_le
          simpa using hδ.le
      obtain ⟨X', L', S'⟩ := hloc (T₂ - T₁) (X₁ T₁) (S₁.mem _ le_rfl) (fun t => w (T₁ + t) - w T₁)
        (by fun_prop) (by simp) hd
      obtain ⟨X'', L'', S'', e''⟩ := S₁.concat cw S'
      rw [add_tsub_cancel_of_le h12] at S''
      refine ⟨X'', L'', S'', fun t ht => ?_⟩
      have := e'' t (ht.trans (le_max_left _ _))
      rw [this.1, this.2]; exact e₁ t ht
  obtain ⟨X', L', S', e⟩ := ind (N + 1)
  rw [mesh_last, min_self, max_eq_right hT] at S'
  exact ⟨X', L', S', e⟩

/-- **Existence for all times.** -/
theorem exists_sol {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w)
    (hw : w 0 = 0) : ∃ X L, ∀ T, D.Sol T x w X L := by
  obtain ⟨X₀, L₀, S₀⟩ := zero_sol hx cw hw
  let St : ℕ → Type := fun n => {p : (ℝ≥0 → Plane) × (ℝ≥0 → Fin 3 → ℝ) // D.Sol n x w p.1 p.2}
  have ext : ∀ n (p : St n), ∃ p' : St (n+1), ∀ t ≤ (n:ℝ≥0), p'.1.1 t = p.1.1 t ∧ p'.1.2 t = p.1.2 t := by
    intro n p
    obtain ⟨X', L', S', e⟩ := p.2.extend cw hw ((n+1 : ℕ):ℝ≥0) (by exact_mod_cast Nat.le_succ n)
    exact ⟨⟨(X', L'), S'⟩, e⟩
  choose f hf using ext
  let p : ∀ n, St n := fun n => Nat.rec ⟨(X₀, L₀), by simpa using S₀⟩ (fun n q => f n q) n
  have hp : ∀ n : ℕ, ∀ t ≤ (n:ℝ≥0), (p (n+1)).1.1 t = (p n).1.1 t ∧ (p (n+1)).1.2 t = (p n).1.2 t :=
    fun n => hf n (p n)
  have hp' : ∀ n m : ℕ, n ≤ m → ∀ t ≤ (n:ℝ≥0), (p m).1.1 t = (p n).1.1 t ∧ (p m).1.2 t = (p n).1.2 t := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro t _; exact ⟨rfl, rfl⟩
    | succ m hm ih =>
      intro t ht
      have := hp m t (ht.trans (by exact_mod_cast hm))
      rw [this.1, this.2]; exact ih t ht
  let X : ℝ≥0 → Plane := fun t => (p ⌈t⌉₊).1.1 t
  let L : ℝ≥0 → Fin 3 → ℝ := fun t => (p ⌈t⌉₊).1.2 t
  have e : ∀ n : ℕ, ∀ t ≤ (n:ℝ≥0), X t = (p n).1.1 t ∧ L t = (p n).1.2 t := by
    intro n t ht
    have := hp' ⌈t⌉₊ n (Nat.ceil_le.2 ht) t (Nat.le_ceil t)
    exact ⟨this.1.symm, this.2.symm⟩
  have near : ∀ t : ℝ≥0, ∃ n : ℕ, ∀ᶠ s in 𝓝 t, s ≤ (n:ℝ≥0) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, (gt_mem_nhds hn).mono fun s hs => hs.le⟩
  refine ⟨X, L, fun T => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [continuous_iff_continuousAt]; intro t
    obtain ⟨n, hn⟩ := near t
    exact ((p n).2.cX.continuousAt).congr (hn.mono fun s hs => (e n s hs).1.symm)
  · intro t _
    exact (p ⌈t⌉₊).2.mem t (Nat.le_ceil t)
  · rw [continuous_iff_continuousAt]; intro t
    obtain ⟨n, hn⟩ := near t
    exact ((p n).2.cL.continuousAt).congr (hn.mono fun s hs => (e n s hs).2.symm)
  · intro i s t hst
    simp only
    rw [(e _ t (Nat.le_ceil t)).2, (e _ s (hst.trans (Nat.le_ceil t))).2]
    exact (p _).2.mono i hst
  · rw [(e 0 0 (by simp)).2]; exact (p 0).2.zero
  · intro i a b hab _ h
    rw [(e _ b (Nat.le_ceil b)).2, (e _ a (hab.trans (Nat.le_ceil b))).2]
    exact (p _).2.flat i a b hab (Nat.le_ceil b) fun s hs hs' => by
      rw [← (e _ s (hs'.trans (Nat.le_ceil b))).1]; exact h s hs hs'
  · intro t
    rw [(e _ t (Nat.le_ceil t)).1, (e _ t (Nat.le_ceil t)).2]; exact (p _).2.eq t

end Dom
end Burdzy

/-! ## Reflected paths as a measurable function of the noise -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable (D : Dom)

lemma c_mem : D.c ∈ D.K := fun i => by linarith [D.ball i, D.rpos]

lemma exists_proj (x : Plane) : ∃ y ∈ D.K, ∀ z ∈ D.K, ⟪x - y, z - y⟫ ≤ 0 := by
  obtain ⟨y, hy, h⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_, D.c_mem⟩
    D.isClosed_K.isComplete D.convex_K x
  exact ⟨y, hy, (norm_eq_iInf_iff_real_inner_le_zero D.convex_K hy).1 h⟩

/-- nearest point projection -/
noncomputable def pr (x : Plane) : Plane := (D.exists_proj x).choose
lemma pr_mem (x : Plane) : D.pr x ∈ D.K := (D.exists_proj x).choose_spec.1
lemma pr_le (x : Plane) {z : Plane} (hz : z ∈ D.K) : ⟪x - D.pr x, z - D.pr x⟫ ≤ 0 :=
  (D.exists_proj x).choose_spec.2 z hz

lemma continuous_pr : Continuous D.pr := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have h1 := D.pr_le x (D.pr_mem y)
  have h2 := D.pr_le y (D.pr_mem x)
  have h3 : ‖D.pr x - D.pr y‖ ^ 2 ≤ ⟪x - y, D.pr x - D.pr y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    rw [← neg_sub (D.pr x) (D.pr y), inner_neg_right] at h1
    have : ⟪x - y, D.pr x - D.pr y⟫ - ⟪D.pr x - D.pr y, D.pr x - D.pr y⟫ =
        ⟪x - D.pr x, D.pr x - D.pr y⟫ - ⟪y - D.pr y, D.pr x - D.pr y⟫ := by
      rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
    linarith
  have h4 := real_inner_le_norm (x - y) (D.pr x - D.pr y)
  by_contra hc
  push Not at hc
  have := norm_nonneg (x - y)
  nlinarith

/-- projected Euler scheme -/
noncomputable def eul (h : ℝ≥0) (p : Plane × (ℝ≥0 → Plane)) : ℕ → Plane
  | 0 => p.1
  | k + 1 => D.pr (eul h p k + (p.2 (((k + 1 : ℕ):ℝ≥0) * h) - p.2 ((k:ℝ≥0) * h)))

lemma measurable_eul (h : ℝ≥0) (k : ℕ) : Measurable (fun p => D.eul h p k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    simp only [eul]
    refine D.continuous_pr.measurable.comp (ih.add (Measurable.sub ?_ ?_))
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact (measurable_pi_apply _).comp measurable_snd

/-- the flow of the reflection problem, as a measurable functional of the driving path -/
noncomputable def F (t : ℝ≥0) (p : Plane × (ℝ≥0 → Plane)) : Plane :=
  WithLp.toLp 2 fun i => limsup (fun n : ℕ => D.eul (t / (n + 1)) p (n + 1) i) atTop

lemma measurable_F (t : ℝ≥0) : Measurable (D.F t) := by
  unfold F
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
  refine Measurable.limsup fun n => ?_
  have : Measurable fun x : Plane => x i := by fun_prop
  exact this.comp (D.measurable_eul _ _)

variable {D}

lemma Sol.eul_tendsto {T x w X L} (S : D.Sol T x w X L) (hx : x ∈ D.K) (hw : w 0 = 0) :
    Tendsto (fun n : ℕ => D.eul (T / (n + 1)) (x, w) (n + 1)) atTop (𝓝 (X T)) := by
  set M := ∑ i, L T i with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by
    have := S.mono i (zero_le (a := T)); simpa [S.zero] using this
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ‖X T - D.eul (T / (n + 1)) (x, w) (n + 1)‖ ^ 2 ≤ 2 * ε * M := by
    intro ε hε
    obtain ⟨N₁, h₁⟩ := mesh S.cX T hε
    filter_upwards [eventually_ge_atTop N₁] with n hn
    set τ : ℕ → ℝ≥0 := fun k => (k:ℝ≥0) * (T / (n + 1)) with hτ
    set E := D.eul (T / (n + 1)) (x, w) with hE
    have E_mem : ∀ k, E k ∈ D.K := by
      intro k; cases k with
      | zero => exact hx
      | succ k => exact D.pr_mem _
    have ind : ∀ k ≤ n + 1, ‖X (τ k) - E k‖ ^ 2 ≤ 2 * ε * (∑ i, L (τ k) i) := by
      intro k
      induction k with
      | zero => intro _; simp [hτ, S.zero_eq hw, S.zero, hE, eul]
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have m := mesh_mono T n k
        have le := mesh_le T hk
        have a1 := S.step (y := E (k+1)) m le (ε := ε)
          (fun r hr hr' => h₁ n hn k (by omega) _ r m le_rfl hr hr') (E_mem _)
        have a2 := D.pr_le (E k + (w (τ (k+1)) - w (τ k))) (S.mem _ le)
        have hEk : D.pr (E k + (w (τ (k+1)) - w (τ k))) = E (k+1) := rfl
        rw [hEk] at a2
        have a3 := sq_step (X (τ (k+1)) - E (k+1)) (X (τ k) - E k)
        have e : X (τ (k+1)) - E (k+1) - (X (τ k) - E k) =
            ∑ i, (L (τ (k+1)) i - L (τ k) i) • D.n i + (E k + (w (τ (k+1)) - w (τ k)) - E (k+1)) := by
          have e1 := S.sub_eq (τ k) (τ (k+1))
          calc _ = (X (τ (k+1)) - X (τ k)) - (E (k+1) - E k) := by abel
            _ = _ := by rw [e1]; abel
        rw [e, inner_add_right] at a3
        rw [real_inner_comm] at a2
        simp only [Finset.sum_sub_distrib] at a1
        change ⟪X (τ (k+1)) - E (k+1), ∑ i, (L (τ (k+1)) i - L (τ k) i) • D.n i⟫
          ≤ ε * (∑ i, L (τ (k+1)) i - ∑ i, L (τ k) i) at a1
        change ⟪X (τ (k+1)) - E (k+1), _⟫ ≤ 0 at a2
        nlinarith
    have := ind (n+1) le_rfl
    simpa only [hτ, mesh_last] using this
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h := key (ε ^ 2 / (4 * (M + 1))) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn.le
  rw [dist_comm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h.trans_lt ?_)
  have : 2 * (ε ^ 2 / (4 * (M + 1))) * M = ε ^ 2 * (M / (2 * (M + 1))) := by field_simp; ring
  rw [this]
  have h2 : M / (2 * (M + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have : 0 < ε ^ 2 := by positivity
  nlinarith

lemma Sol.eq_F {T x w X L} (S : D.Sol T x w X L) (hx : x ∈ D.K) (hw : w 0 = 0) :
    X T = D.F T (x, w) := by
  have h := S.eul_tendsto hx hw
  unfold F
  ext i
  have hc : Continuous fun x : Plane => x i := by fun_prop
  exact (((hc.tendsto _).comp h).limsup_eq).symm

/-- The flow solves the reflection problem. -/
lemma F_sol {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w) (hw : w 0 = 0) :
    ∃ L, ∀ T, D.Sol T x w (fun t => D.F t (x, w)) L := by
  obtain ⟨X, L, S⟩ := exists_sol hx cw hw
  have : X = fun t => D.F t (x, w) := funext fun t => (S t).eq_F hx hw
  rw [this] at S
  exact ⟨L, S⟩

lemma F_mem {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w) (hw : w 0 = 0)
    (t : ℝ≥0) : D.F t (x, w) ∈ D.K := by
  obtain ⟨L, S⟩ := F_sol hx cw hw
  exact (S t).mem t le_rfl

lemma F_cont {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w) (hw : w 0 = 0) :
    Continuous fun t => D.F t (x, w) := by
  obtain ⟨L, S⟩ := F_sol hx cw hw
  exact (S 0).cX

lemma F_zero {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w) (hw : w 0 = 0) :
    D.F 0 (x, w) = x := by
  obtain ⟨L, S⟩ := F_sol hx cw hw
  have h := (S 0).zero_eq hw
  exact h

lemma F_contr {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w)
    (hw : w 0 = 0) (t : ℝ≥0) : ‖D.F t (x, w) - D.F t (y, w)‖ ≤ ‖x - y‖ := by
  obtain ⟨L, S⟩ := F_sol hx cw hw
  obtain ⟨L', S'⟩ := F_sol hy cw hw
  have h := (S t).contr (S' t) hw
  exact h

/-- The flow property. -/
lemma F_add {x : Plane} (hx : x ∈ D.K) {w : ℝ≥0 → Plane} (cw : Continuous w) (hw : w 0 = 0)
    (s t : ℝ≥0) : D.F (s + t) (x, w) = D.F t (D.F s (x, w), fun r => w (s + r) - w s) := by
  obtain ⟨L, S⟩ := F_sol hx cw hw
  have hs := F_mem hx cw hw s
  have cw' : Continuous (fun r => w (s + r) - w s) := by fun_prop
  have hw' : (fun r => w (s + r) - w s) 0 = 0 := by simp
  obtain ⟨L', S'⟩ := F_sol hs cw' hw'
  obtain ⟨X'', L'', S'', -⟩ := (S s).concat cw (S' t)
  have e1 := S''.unique (S (s + t)) hw
  -- the shifted path is a solution
  set X := fun t => D.F t (x, w) with hX
  have Sh : D.Sol t (X s) (fun r => w (s + r) - w s) (fun r => X (s + r)) (fun r => L (s + r) - L s) := by
    have St := S (s + t)
    refine ⟨St.cX.comp (by fun_prop), fun r hr => St.mem _ (by gcongr), ?_, ?_, ?_, ?_, ?_⟩
    · exact (St.cL.comp (by fun_prop)).sub continuous_const
    · intro i a b hab
      exact sub_le_sub_right (St.mono i (by gcongr)) _
    · simp
    · intro i a b hab hb h
      have := St.flat i (s + a) (s + b) (by gcongr) (by gcongr) fun r hr hr' => by
        obtain ⟨r, rfl⟩ := exists_add_of_le (le_self_add.trans hr)
        exact h r (by simpa using hr) (by simpa using hr')
      simp [this]
    · intro r
      have := St.sub_eq s (s + r)
      rw [sub_eq_iff_eq_add'] at this
      simp only [Pi.sub_apply]
      rw [this]; abel
  have h := Sh.eq_F hs hw'
  exact h

end Dom
end Burdzy

/-! ## Gaussian series -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal

/-- tent function -/
noncomputable def tent (x : ℝ) : ℝ := max 0 (min x (1 - x))
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 1)
/-- covariance of the Brownian bridge -/
noncomputable def brK (s t : ℝ) : ℝ := min (clamp s) (clamp t) - clamp s * clamp t

lemma brK_rec (s t : ℝ) :
    brK s t = tent s * tent t + (brK (2 * s) (2 * t) + brK (2 * s - 1) (2 * t - 1)) / 2 := by
  have h1 : ∀ x : ℝ, x ≤ 0 → clamp x = 0 := fun x h => by
    simp [clamp, h]
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → clamp x = x := fun x h h' => by
    simp [clamp, h, h']
  have h3 : ∀ x : ℝ, 1 ≤ x → clamp x = 1 := fun x h => by
    simp [clamp, h]
  have t1 : ∀ x : ℝ, x ≤ 0 → tent x = 0 := fun x h => by
    simp [tent, h]
  have t2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → tent x = x := fun x h h' => by
    rw [tent, min_eq_left (by linarith), max_eq_right h]
  have t3 : ∀ x : ℝ, 1/2 ≤ x → x ≤ 1 → tent x = 1 - x := fun x h h' => by
    rw [tent, min_eq_right (by linarith), max_eq_right (by linarith)]
  have t4 : ∀ x : ℝ, 1 ≤ x → tent x = 0 := fun x h => by
    rw [tent, min_eq_right (by linarith), max_eq_left (by linarith)]
  unfold brK
  rcases le_total s 0 with s0 | s0
  · rw [h1 s s0, h1 (2*s) (by linarith), h1 (2*s-1) (by linarith), t1 s s0]
    have : ∀ x, 0 ≤ clamp x := fun x => le_max_left _ _
    simp [this]
  rcases le_total t 0 with t0 | t0
  · rw [h1 t t0, h1 (2*t) (by linarith), h1 (2*t-1) (by linarith), t1 t t0]
    have : ∀ x, 0 ≤ clamp x := fun x => le_max_left _ _
    simp [this]
  rcases le_total 1 s with s1 | s1
  · rw [h3 s s1, h3 (2*s) (by linarith), h3 (2*s-1) (by linarith), t4 s s1]
    have : ∀ x, clamp x ≤ 1 := fun x => max_le zero_le_one (min_le_right _ _)
    simp [this]
  rcases le_total 1 t with t1' | t1'
  · rw [h3 t t1', h3 (2*t) (by linarith), h3 (2*t-1) (by linarith), t4 t t1']
    have : ∀ x, clamp x ≤ 1 := fun x => max_le zero_le_one (min_le_right _ _)
    simp [this]
  rw [h2 s s0 s1, h2 t t0 t1']
  rcases le_total s (1/2) with a | a <;> rcases le_total t (1/2) with b | b
  · rw [t2 s s0 a, t2 t t0 b, h2 (2*s) (by linarith) (by linarith), h2 (2*t) (by linarith) (by linarith),
      h1 (2*s-1) (by linarith), h1 (2*t-1) (by linarith)]
    rcases le_total s t with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; simp; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; simp; ring
  · rw [t2 s s0 a, t3 t b t1', h2 (2*s) (by linarith) (by linarith), h3 (2*t) (by linarith),
      h1 (2*s-1) (by linarith), h2 (2*t-1) (by linarith) (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rw [t3 s a s1, t2 t t0 b, h2 (2*t) (by linarith) (by linarith), h3 (2*s) (by linarith),
      h1 (2*t-1) (by linarith), h2 (2*s-1) (by linarith) (by linarith), min_eq_right (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · rw [t3 s a s1, t3 t b t1', h2 (2*s-1) (by linarith) (by linarith),
      h2 (2*t-1) (by linarith) (by linarith),
      h3 (2*s) (by linarith), h3 (2*t) (by linarith)]
    rcases le_total s t with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : 2*s-1 ≤ 2*t-1)]; simp; ring
    · rw [min_eq_right h, min_eq_right (by linarith : 2*t-1 ≤ 2*s-1)]; simp; ring

lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- Schauder function -/
noncomputable def sch (p : ℕ × ℕ) (t : ℝ) : ℝ := (√2)⁻¹ ^ p.1 * tent (2 ^ p.1 * t - p.2)

lemma continuous_tent : Continuous tent := by unfold tent; fun_prop
lemma continuous_sch (p : ℕ × ℕ) : Continuous (sch p) := by
  unfold sch; exact continuous_const.mul (continuous_tent.comp (by fun_prop))

lemma brK_expand (s t : ℝ) (N : ℕ) :
    brK s t = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), sch (n, k) s * sch (n, k) t
      + (1/2) ^ N * ∑ k ∈ Finset.range (2 ^ N), brK (2 ^ N * s - k) (2 ^ N * t - k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    rw [pow_succ 2 N, mul_comm (2 ^ N) 2, sum_range_two_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [brK_rec]
    have h2 : (√2)⁻¹ ^ N * (√2)⁻¹ ^ N = (1/2:ℝ) ^ N := by
      rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have e : sch (N, k) s * sch (N, k) t =
        (1/2) ^ N * (tent (2 ^ N * s - k) * tent (2 ^ N * t - k)) := by
      rw [← h2]; simp only [sch]; ring
    rw [e]
    push_cast
    rw [show 2 ^ (N+1) * s - 2 * (k:ℝ) = 2 * (2 ^ N * s - k) by ring,
      show 2 ^ (N+1) * t - 2 * (k:ℝ) = 2 * (2 ^ N * t - k) by ring,
      show 2 ^ (N+1) * s - (2 * (k:ℝ) + 1) = 2 * (2 ^ N * s - k) - 1 by ring,
      show 2 ^ (N+1) * t - (2 * (k:ℝ) + 1) = 2 * (2 ^ N * t - k) - 1 by ring]
    ring

lemma clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

lemma sum_tele (a : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, (clamp (a - k) - clamp (a - k - 1)) ≤ 1 := by
  have : ∑ k ∈ Finset.range M, (clamp (a - k) - clamp (a - k - 1)) = clamp a - clamp (a - M) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [sub_add_eq_sub_sub]; ring
  rw [this]; linarith [(clamp_mem a).2, (clamp_mem (a - M)).1]

lemma clamp_diff (y : ℝ) : tent y ≤ clamp y - clamp (y - 1) ∧
    clamp y * (1 - clamp y) ≤ clamp y - clamp (y - 1) := by
  unfold tent clamp
  rcases le_total y 0 with h | h
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), max_eq_left h,
      max_eq_left (by linarith)]; simp
  rcases le_total y 1 with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith : y - 1 ≤ 1), max_eq_right h,
      max_eq_left (by linarith : y - 1 ≤ 0)]
    refine ⟨?_, by nlinarith⟩
    rw [sub_zero]; exact max_le h (min_le_left _ _)
  · rw [min_eq_right h1, min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right zero_le_one]
    have : max 0 (min (y-1) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    constructor <;> linarith

lemma sum_tent_le (a : ℝ) (M : ℕ) : ∑ k ∈ Finset.range M, tent (a - k) ≤ 1 :=
  le_trans (Finset.sum_le_sum fun k _ => (clamp_diff (a - (k:ℝ))).1) (sum_tele a M)

lemma brK_bound (s t : ℝ) : 0 ≤ brK s t ∧ brK s t ≤ clamp s * (1 - clamp s) := by
  have hs := clamp_mem s
  have ht := clamp_mem t
  unfold brK
  rcases le_total (clamp s) (clamp t) with h | h
  · rw [min_eq_left h]; constructor <;> nlinarith
  · rw [min_eq_right h]; constructor <;> nlinarith

lemma cov_tendsto (s t : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), sch (n, k) s * sch (n, k) t)
      atTop (𝓝 (brK s t)) := by
  have h : Tendsto (fun N : ℕ => (1/2:ℝ) ^ N *
      ∑ k ∈ Finset.range (2 ^ N), brK (2 ^ N * s - k) (2 ^ N * t - k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (brK_bound _ _).1)
    · refine mul_le_of_le_one_right (by positivity) (le_trans (Finset.sum_le_sum fun k _ => ?_)
        (sum_tele (2 ^ N * s) (2 ^ N)))
      exact (brK_bound _ _).2.trans (clamp_diff _).2
  have := (tendsto_const_nhds (x := brK s t)).sub h
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  rw [sub_eq_iff_eq_add]; exact brK_expand s t N

end Burdzy

/-! ## Interpolation expansion of Brownian motion -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal

abbrev Om1 := ℕ × ℕ → ℝ
noncomputable def P1 : Measure Om1 := Measure.infinitePi fun _ => gaussianReal 0 1
instance : IsProbabilityMeasure P1 := by unfold P1; infer_instance

lemma coord_law (p : ℕ × ℕ) : HasLaw (fun ω : Om1 => ω p) (gaussianReal 0 1) P1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1) p).hasLaw

lemma comb_law (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    HasLaw (fun ω : Om1 => ∑ p ∈ s, c p * ω p) (gaussianReal 0 (∑ p ∈ s, c p ^ 2).toNNReal) P1 := by
  have hind : iIndepFun (fun (p : ℕ × ℕ) (ω : Om1) => c p * ω p) P1 :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1) (X := fun p x => c p * x)
      (fun p => by fun_prop)
  have hg : ∀ p, HasGaussianLaw (fun ω : Om1 => c p * ω p) P1 := fun p =>
    (coord_law p).hasGaussianLaw.fun_smul (c p)
  have hmean : ∀ p, ∫ ω : Om1, c p * ω p ∂P1 = 0 := fun p => by
    rw [integral_const_mul, (coord_law p).integral_eq, integral_id_gaussianReal, mul_zero]
  have hvar : ∀ p, Var[fun ω : Om1 => c p * ω p; P1] = c p ^ 2 := fun p => by
    rw [variance_const_mul, (coord_law p).variance_eq, variance_id_gaussianReal]; simp
  have hG : HasGaussianLaw (fun ω : Om1 => ∑ p : s, c p * ω p) P1 :=
    iIndepFun.hasGaussianLaw_fun_sum (X := fun (p : s) (ω : Om1) => c p * ω p) (fun p => hg p)
      (hind.precomp Subtype.val_injective)
  have e : (fun ω : Om1 => ∑ p : s, c p * ω p) = fun ω => ∑ p ∈ s, c p * ω p := by
    funext ω; exact Finset.sum_coe_sort s (fun p => c p * ω p)
  rw [e] at hG
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  have m : ∫ ω : Om1, ∑ p ∈ s, c p * ω p ∂P1 = 0 := by
    rw [integral_finsetSum _ fun p _ => (hg p).integrable]; simp [hmean]
  have v : Var[fun ω : Om1 => ∑ p ∈ s, c p * ω p; P1] = ∑ p ∈ s, c p ^ 2 := by
    have := IndepFun.variance_sum (μ := P1) (X := fun (p : ℕ × ℕ) (ω : Om1) => c p * ω p) (s := s)
      (fun p _ => (hg p).memLp_two) (fun p _ q _ hpq => hind.indepFun hpq)
    simp only [hvar] at this
    rw [← this]; congr 1; funext ω; simp
  rw [m, v]

lemma limit_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ} {w : ℝ}
    (h : ∀ N, HasLaw (Z N) (gaussianReal 0 (v N).toNNReal) P) (hv : Tendsto v atTop (𝓝 w))
    (hY : ∀ᵐ ω ∂P, Tendsto (fun N => Z N ω) atTop (𝓝 (Y ω))) :
    HasLaw Y (gaussianReal 0 w.toNNReal) P := by
  have hm : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop (fun N => (h N).aemeasurable) hY
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map hm
  refine Measure.ext_of_charFun ?_
  funext t
  have c1 : ∀ N, charFun (P.map (Z N)) t = ∫ ω, Complex.exp (t * Z N ω * Complex.I) ∂P := fun N => by
    rw [charFun_apply_real, integral_map (h N).aemeasurable (by fun_prop)]
  have c2 : charFun (P.map Y) t = ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hm (by fun_prop)]
  have l1 : Tendsto (fun N => charFun (P.map (Z N)) t) atTop (𝓝 (charFun (P.map Y) t)) := by
    simp only [c1, c2]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) ?_
    · have := (h N).aemeasurable
      exact (AEMeasurable.cexp (by fun_prop)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hY] with ω hω
      have hc : Continuous fun y : ℝ => Complex.exp (t * y * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp hω
  have l2 : Tendsto (fun N => charFun (P.map (Z N)) t) atTop
      (𝓝 (charFun (gaussianReal 0 w.toNNReal) t)) := by
    simp only [(h _).map_eq, charFun_gaussianReal]
    have hc : Continuous fun y : ℝ =>
        Complex.exp (t * (0:ℝ) * Complex.I - ((y.toNNReal : ℝ) : ℂ) * t ^ 2 / 2) := by fun_prop
    exact (hc.tendsto _).comp hv
  exact tendsto_nhds_unique l1 l2

/-- level `n` of the Schauder expansion of the bridge -/
noncomputable def lev (n : ℕ) (ω : Om1) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), sch (n, k) t * ω (n, k)

noncomputable def rr : ℝ := √√2
lemma rr_pos : 0 < rr := by unfold rr; positivity
lemma rr_sq : rr * rr = √2 := Real.mul_self_sqrt (by positivity)
lemma one_lt_rr : 1 < rr := by
  unfold rr; rw [Real.lt_sqrt zero_le_one, one_pow, Real.lt_sqrt zero_le_one]; norm_num

def Good (ω : Om1) : Prop := ∃ C : ℝ, ∀ n, ∀ k < 2 ^ n, |ω (n, k)| ≤ C * rr ^ n

lemma lev_bound {n : ℕ} {ω : Om1} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k < 2 ^ n, |ω (n, k)| ≤ C * rr ^ n)
    (t : ℝ) : ‖lev n ω t‖ ≤ C * rr⁻¹ ^ n := by
  have e : ∀ k ∈ Finset.range (2 ^ n), ‖sch (n, k) t * ω (n, k)‖ ≤
      (C * rr⁻¹ ^ n) * tent (2 ^ n * t - k) := by
    intro k hk
    have h1 := h k (Finset.mem_range.1 hk)
    have h2 := tent_nonneg (2 ^ n * t - k)
    have h3 : (√2)⁻¹ ^ n * rr ^ n = rr⁻¹ ^ n := by
      rw [← rr_sq, ← mul_pow]; congr 1; have := rr_pos.ne'; field_simp
    simp only [sch]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2,
      abs_of_nonneg (by positivity : 0 ≤ (√2)⁻¹ ^ n)]
    calc _ ≤ (√2)⁻¹ ^ n * tent (2 ^ n * t - k) * (C * rr ^ n) := by gcongr
      _ = C * ((√2)⁻¹ ^ n * rr ^ n) * tent (2 ^ n * t - k) := by ring
      _ = _ := by rw [h3]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e).trans ?_)
  rw [← Finset.mul_sum]
  have := rr_pos
  exact mul_le_of_le_one_right (by positivity) (sum_tent_le _ _)

lemma continuous_lev (n : ℕ) (ω : Om1) : Continuous (lev n ω) := by
  unfold lev
  exact continuous_finsetSum _ fun k _ => (continuous_sch _).mul continuous_const

lemma summable_rr (C : ℝ) : Summable fun n : ℕ => C * rr⁻¹ ^ n :=
  (summable_geometric_of_lt_one (by have := rr_pos; positivity) (inv_lt_one_of_one_lt₀ one_lt_rr)).mul_left C

/-- the bridge -/
noncomputable def br (ω : Om1) (t : ℝ) : ℝ := ∑' n, lev n ω t

lemma Good.nonneg {ω : Om1} (h : Good ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ k < 2 ^ n, |ω (n, k)| ≤ C * rr ^ n := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, by simpa using (abs_nonneg _).trans (hC 0 0 (by simp)), hC⟩

lemma Good.cont {ω : Om1} (h : Good ω) : Continuous (br ω) := by
  obtain ⟨C, hC, h⟩ := h.nonneg
  exact continuous_tsum (continuous_lev · ω) (summable_rr C) fun n t => lev_bound hC (h n) t

lemma Good.tendsto {ω : Om1} (h : Good ω) (t : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, lev n ω t) atTop (𝓝 (br ω t)) := by
  obtain ⟨C, hC, h⟩ := h.nonneg
  exact ((summable_rr C).of_norm_bounded fun n => lev_bound hC (h n) t).hasSum.tendsto_sum_nat

lemma br_zero (ω : Om1) : br ω 0 = 0 := by
  have : ∀ n, lev n ω 0 = 0 := fun n => Finset.sum_eq_zero fun k _ => by
    have : tent (2 ^ n * 0 - k) = 0 := by
      rw [tent, max_eq_left]; exact (min_le_left _ _).trans (by simp)
    simp only [sch]; rw [this]; simp
  simp [br, this]

lemma ae_good : ∀ᵐ ω ∂P1, Good ω := by
  set C : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x ^ 8) ∂(gaussianReal 0 1) with hC
  have hCt : C ≠ ∞ := by
    have h : Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 1) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) 8).integrable_norm_pow (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [id, Real.norm_eq_abs]; exact (by decide : Even 8).pow_abs x
    rw [hC, ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_ne_top
  have h1 : ∀ (n k : ℕ), P1 {ω | rr ^ n ≤ |ω (n, k)|} ≤ C / ENNReal.ofReal (4 ^ n) := by
    intro n k
    have e8 : (rr ^ n) ^ 8 = 4 ^ n := by
      have : rr ^ 8 = 4 := by
        have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc rr ^ 8 = (rr * rr) * (rr * rr) * ((rr * rr) * (rr * rr)) := by ring
          _ = 4 := by rw [rr_sq, h2]; norm_num
      rw [← pow_mul, mul_comm, pow_mul, this]
    calc _ ≤ P1 {ω | ENNReal.ofReal (4 ^ n) ≤ ENNReal.ofReal (ω (n, k) ^ 8)} := by
          refine measure_mono fun ω hω => ENNReal.ofReal_le_ofReal ?_
          rw [← e8, ← (by decide : Even 8).pow_abs (ω (n, k))]
          exact pow_le_pow_left₀ (pow_pos rr_pos n).le hω 8
      _ ≤ (∫⁻ ω, ENNReal.ofReal (ω (n, k) ^ 8) ∂P1) / ENNReal.ofReal (4 ^ n) :=
          meas_ge_le_lintegral_div (Measurable.aemeasurable (by fun_prop)) (by simp) ENNReal.ofReal_ne_top
      _ = _ := by
          congr 1
          rw [hC, ← (coord_law (n, k)).map_eq, lintegral_map (by fun_prop) (by fun_prop)]
  have h2 : ∀ n : ℕ, P1 (⋃ k ∈ Finset.range (2 ^ n), {ω | rr ^ n ≤ |ω (n, k)|}) ≤
      C * ENNReal.ofReal ((1/2) ^ n) := by
    intro n
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => h1 n k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm C]
    gcongr
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    push_cast
    rw [← inv_pow, ← mul_pow]; norm_num
  have h3 : ∑' n, P1 (⋃ k ∈ Finset.range (2 ^ n), {ω | rr ^ n ≤ |ω (n, k)|}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hCt ?_
    exact Summable.tsum_ofReal_ne_top (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [ae_eventually_notMem h3] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  set S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range (2 ^ N)
  refine ⟨1 + ∑ p ∈ S, |ω p|, fun n k hk => ?_⟩
  have hr : 1 ≤ rr ^ n := one_le_pow₀ one_lt_rr.le
  have hS : 0 ≤ ∑ p ∈ S, |ω p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hn : N ≤ n
  · have := hN n hn
    simp only [mem_iUnion, Finset.mem_range, not_exists] at this
    have := this k hk
    simp only [mem_ofPred_eq, not_le] at this
    nlinarith
  · push Not at hn
    have : |ω (n, k)| ≤ ∑ p ∈ S, |ω p| :=
      Finset.single_le_sum (f := fun p => |ω p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_product.2 ⟨Finset.mem_range.2 hn, Finset.mem_range.2
          (hk.trans_le (Nat.pow_le_pow_right (by norm_num) hn.le))⟩)
    nlinarith

/-- finite linear combinations of the bridge are centred Gaussian with the right variance -/
lemma comb_br {ι : Type*} (I : Finset ι) (c x : ι → ℝ) :
    HasLaw (fun ω => ∑ i ∈ I, c i * br ω (x i))
      (gaussianReal 0 (∑ i ∈ I, ∑ j ∈ I, c i * c j * brK (x i) (x j)).toNNReal) P1 := by
  let S : ℕ → Finset (ℕ × ℕ) := fun N => (Finset.range N).biUnion fun n =>
    (Finset.range (2 ^ n)).map ⟨fun k => (n, k), fun a b h => (Prod.mk.inj h).2⟩
  have hS : ∀ (N : ℕ) (f : ℕ × ℕ → ℝ), ∑ p ∈ S N, f p =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), f (n, k) := by
    intro N f
    rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun n _ => Finset.sum_map _ _ _
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map]
      rintro p ⟨k, _, rfl⟩ ⟨k', _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  refine limit_law (Z := fun N ω => ∑ p ∈ S N, (∑ i ∈ I, c i * sch p (x i)) * ω p)
    (v := fun N => ∑ p ∈ S N, (∑ i ∈ I, c i * sch p (x i)) ^ 2)
    (fun N => comb_law (S N) _) ?_ ?_
  · have h := tendsto_finsetSum (a := fun i => ∑ j ∈ I, c i * c j * brK (x i) (x j)) I fun i _ =>
      tendsto_finsetSum (a := fun j => c i * c j * brK (x i) (x j)) I fun j _ =>
        (cov_tendsto (x i) (x j)).const_mul (c i * c j)
    refine h.congr fun N => ?_
    have e : ∀ i j, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), sch (n, k) (x i) * sch (n, k) (x j)
        = ∑ p ∈ S N, sch p (x i) * sch p (x j) :=
      fun i j => (hS N (fun p => sch p (x i) * sch p (x j))).symm
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · filter_upwards [ae_good] with ω hω
    have h := tendsto_finsetSum (a := fun i => c i * br ω (x i)) I fun i _ =>
      (hω.tendsto (x i)).const_mul (c i)
    refine h.congr fun N => ?_
    have e : ∀ i, ∑ n ∈ Finset.range N, lev n ω (x i) = ∑ p ∈ S N, sch p (x i) * ω p :=
      fun i => (hS N (fun p => sch p (x i) * ω p)).symm
    simp only [e, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring

end Burdzy

/-! ## Brownian motion on the line -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal
noncomputable instance : DecidablePred Good := Classical.decPred _

/-- Brownian motion with everywhere continuous paths, started at `0`. -/
noncomputable def bm (t : ℝ≥0) (ω : Om1) : ℝ :=
  if Good ω then (1 + (t:ℝ)) * br ω (t / (1 + t)) else 0

lemma bm_cont (ω : Om1) : Continuous (bm · ω) := by
  unfold bm
  split_ifs with h
  · have h1 : Continuous fun t : ℝ≥0 => (t:ℝ) / (1 + t) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
    exact (by fun_prop : Continuous fun t : ℝ≥0 => 1 + (t:ℝ)).mul (h.cont.comp h1)
  · exact continuous_const

lemma bm_zero (ω : Om1) : bm 0 ω = 0 := by
  unfold bm; split_ifs <;> simp [br_zero]

lemma measurableSet_good : MeasurableSet {ω | Good ω} := by
  have : {ω | Good ω} = ⋃ C : ℕ, ⋂ n : ℕ, ⋂ k ∈ Finset.range (2 ^ n), {ω : Om1 | |ω (n, k)| ≤ C * rr ^ n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨N, hN⟩ := exists_nat_ge C
      exact ⟨N, fun n k hk => (hC n k hk).trans (by have := rr_pos; gcongr)⟩
    · rintro ⟨N, hN⟩; exact ⟨N, hN⟩
  rw [this]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n => Finset.measurableSet_biInter _ fun k _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const

lemma measurable_lev (n : ℕ) (t : ℝ) : Measurable fun ω => lev n ω t := by
  unfold lev; exact Finset.measurable_sum _ fun k _ => by fun_prop

lemma measurable_bm (t : ℝ≥0) : Measurable (bm t) := by
  have h : ∀ N : ℕ, Measurable fun ω => if Good ω then
      (1 + (t:ℝ)) * ∑ n ∈ Finset.range N, lev n ω (t / (1 + t)) else 0 := fun N =>
    Measurable.ite measurableSet_good
      ((Finset.measurable_sum _ fun n _ => measurable_lev n _).const_mul _) measurable_const
  refine measurable_of_tendsto_metrizable h (tendsto_pi_nhds.2 fun ω => ?_)
  unfold bm
  split_ifs with hω
  · exact (hω.tendsto _).const_mul _
  · exact tendsto_const_nhds

lemma bm_comb (I : Finset ℝ≥0) (c : ℝ≥0 → ℝ) :
    HasLaw (fun ω => ∑ t ∈ I, c t * bm t ω)
      (gaussianReal 0 (∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s:ℝ) t).toNNReal) P1 := by
  have h := comb_br I (fun t => c t * (1 + t)) (fun t => (t:ℝ) / (1 + t))
  have e : ∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s:ℝ) t =
      ∑ s ∈ I, ∑ t ∈ I, (c s * (1 + s)) * (c t * (1 + t)) * brK ((s:ℝ) / (1 + s)) ((t:ℝ) / (1 + t)) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have cl : ∀ r : ℝ≥0, clamp ((r:ℝ) / (1 + r)) = (r:ℝ) / (1 + r) := fun r => by
      have h0 : 0 ≤ (r:ℝ) / (1 + r) := by positivity
      have h1 : (r:ℝ) / (1 + r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      rw [clamp, min_eq_left h1, max_eq_right h0]
    unfold brK
    rw [cl, cl]
    have hs : (0:ℝ) < 1 + s := by positivity
    have ht : (0:ℝ) < 1 + t := by positivity
    rcases le_total (s:ℝ) t with hst | hst
    · have : (s:ℝ) / (1 + s) ≤ t / (1 + t) := by
        rw [div_le_div_iff₀ hs ht]; nlinarith
      rw [min_eq_left hst, min_eq_left this]; field_simp; ring
    · have : (t:ℝ) / (1 + t) ≤ s / (1 + s) := by
        rw [div_le_div_iff₀ ht hs]; nlinarith
      rw [min_eq_right hst, min_eq_right this]; field_simp; ring
  rw [e]
  refine h.congr ?_
  filter_upwards [ae_good] with ω hω
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [bm, if_pos hω]; ring

theorem bm_pre : IsPreBrownianReal bm P1 := by
  have hl : ∀ t, HasLaw (bm t) (gaussianReal 0 t) P1 := fun t => by
    have := bm_comb {t} (fun _ => 1)
    simpa using this
  have h2 : ∀ s t, HasLaw (fun ω => bm s ω + bm t ω) (gaussianReal 0 (s + t + 2 * min s t)) P1 := by
    intro s t
    rcases eq_or_ne s t with rfl | hst
    · have := bm_comb {s} (fun _ => 2)
      simp only [Finset.sum_singleton, min_self] at this
      convert this using 1
      · funext ω; ring
      · congr 1
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]; push_cast; rw [min_self]; ring
    · have := bm_comb {s, t} (fun _ => 1)
      simp only [Finset.sum_pair hst, one_mul, min_self] at this
      convert this using 1
      congr 1
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]; push_cast
      rw [min_comm (t:ℝ) s]; ring
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ⟨?_⟩⟩ (fun t => ?_) (fun s t hst => ?_)
  · have hm : Measurable fun ω => I.restrict (bm · ω) := measurable_pi_lambda _ fun i => measurable_bm _
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    let c : ℝ≥0 → ℝ := fun t => if h : t ∈ I then L (Pi.single ⟨t, h⟩ 1) else 0
    have := bm_comb I c
    refine ⟨0, (∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s:ℝ) t).toNNReal, ?_⟩
    rw [Measure.map_map L.measurable hm, ← this.map_eq]
    congr 1
    funext ω
    simp only [Function.comp]
    conv_lhs => rw [← Finset.univ_sum_single (I.restrict (bm · ω)), map_sum]
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (Pi.single t (I.restrict (bm · ω) t) : I → ℝ) = (bm t ω) • Pi.single t 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
    simp [c]
  · rw [(hl t).integral_eq, integral_id_gaussianReal]
  · have v1 := variance_add (μ := P1) (X := bm s) (Y := bm t) (hl s).hasGaussianLaw.memLp_two
      (hl t).hasGaussianLaw.memLp_two
    have e1 : Var[bm s + bm t; P1] = _ := (h2 s t).variance_eq
    rw [e1, (hl s).variance_eq, (hl t).variance_eq, variance_id_gaussianReal, variance_id_gaussianReal,
      variance_id_gaussianReal, min_eq_left hst] at v1
    push_cast at v1; linarith

end Burdzy

/-! ## Planar Brownian motion: shifts, scaling, isotropy -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-- Wiener measure on `ℝ≥0 → ℝ` -/
noncomputable def lam : Measure (ℝ≥0 → ℝ) := P1.map fun ω t => bm t ω

lemma measurable_bmpath : Measurable fun (ω : Om1) (t : ℝ≥0) => bm t ω :=
  measurable_pi_lambda _ measurable_bm

instance : IsProbabilityMeasure lam := Measure.isProbabilityMeasure_map measurable_bmpath.aemeasurable

lemma pre_law {X : ℝ≥0 → Om1 → ℝ} (h : IsPreBrownianReal X P1) (hm : ∀ t, Measurable (X t)) :
    P1.map (fun ω t => X t ω) = lam := by
  have key : ∀ {X : ℝ≥0 → Om1 → ℝ}, IsPreBrownianReal X P1 → (∀ t, Measurable (X t)) →
      IsProjectiveLimit (P1.map (fun ω t => X t ω)) BrownianReal.projectiveFamily := by
    intro X h hm I
    rw [Measure.map_map (by fun_prop) (measurable_pi_lambda _ hm)]
    exact (h.hasLaw I).map_eq
  exact (key h hm).unique (key bm_pre measurable_bm)

abbrev Om := Om1 × Om1
noncomputable def PP : Measure Om := P1.prod P1
instance : IsProbabilityMeasure PP := by unfold PP; infer_instance

lemma meas_smul {α : Type*} [MeasurableSpace α] {f : α → Plane} (hf : Measurable f) (c : ℝ) :
    Measurable fun a => c • f a := hf.const_smul c

/-- pairing of two real paths to a plane path, scaled by `√2` -/
noncomputable def J (p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : ℝ≥0) : Plane := √2 • !₂[p.1 t, p.2 t]

lemma measurable_vec {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => (!₂[f a, g a] : Plane) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
  fin_cases i <;> simpa

lemma measurable_J : Measurable J := by
  unfold J
  refine measurable_pi_lambda _ fun t => meas_smul (measurable_vec ?_ ?_) _ <;> fun_prop

/-- the driving planar path -/
noncomputable def W (ω : Om) : ℝ≥0 → Plane := J (fun t => bm t ω.1, fun t => bm t ω.2)

lemma measurable_W : Measurable W :=
  measurable_J.comp ((measurable_bmpath.comp measurable_fst).prodMk (measurable_bmpath.comp measurable_snd))

lemma W_cont (ω : Om) : Continuous (W ω) := by
  have h1 := bm_cont ω.1
  have h2 := bm_cont ω.2
  have h : Continuous fun t => (!₂[bm t ω.1, bm t ω.2] : Plane) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simpa
  exact h.const_smul (√2)

lemma W_zero (ω : Om) : W ω 0 = 0 := by
  unfold W J; ext i; fin_cases i <;> simp [bm_zero]

/-- the law of the driving path -/
noncomputable def nu : Measure (ℝ≥0 → Plane) := PP.map W
instance : IsProbabilityMeasure nu := Measure.isProbabilityMeasure_map measurable_W.aemeasurable

lemma pair_law {X Y : ℝ≥0 → Om1 → ℝ} (hX : IsPreBrownianReal X P1) (hY : IsPreBrownianReal Y P1)
    (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t)) :
    PP.map (fun ω => J (fun t => X t ω.1, fun t => Y t ω.2)) = nu := by
  have key : ∀ {X Y : ℝ≥0 → Om1 → ℝ}, IsPreBrownianReal X P1 → IsPreBrownianReal Y P1 →
      (∀ t, Measurable (X t)) → (∀ t, Measurable (Y t)) →
      PP.map (fun ω => J (fun t => X t ω.1, fun t => Y t ω.2)) = (lam.prod lam).map J := by
    intro X Y hX hY mX mY
    rw [show lam.prod lam = (P1.map (fun ω t => X t ω)).prod (P1.map (fun ω t => Y t ω)) by
      rw [pre_law hX mX, pre_law hY mY], Measure.map_prod_map _ _ (measurable_pi_lambda _ mX) (measurable_pi_lambda _ mY),
      Measure.map_map measurable_J ((measurable_pi_lambda _ mX).prodMap (measurable_pi_lambda _ mY))]
    rfl
  rw [key hX hY mX mY]; exact (key bm_pre bm_pre measurable_bm measurable_bm).symm

/-- shifted path -/
def shift (s : ℝ≥0) (w : ℝ≥0 → Plane) : ℝ≥0 → Plane := fun r => w (s + r) - w s
/-- stopped path -/
def stop (s : ℝ≥0) (w : ℝ≥0 → Plane) : ℝ≥0 → Plane := fun r => w (min r s)

lemma measurable_shift (s : ℝ≥0) : Measurable (shift s) := by unfold shift; fun_prop
lemma measurable_stop (s : ℝ≥0) : Measurable (stop s) := by unfold stop; fun_prop

lemma shift_W (s : ℝ≥0) (ω : Om) : shift s (W ω) =
    J (fun t => bm (s + t) ω.1 - bm s ω.1, fun t => bm (s + t) ω.2 - bm s ω.2) := by
  funext t; simp only [shift, W, J]; rw [← smul_sub]; congr 1; ext i; fin_cases i <;> simp

lemma shift_law (s : ℝ≥0) : PP.map (fun ω => shift s (W ω)) = nu := by
  simp only [shift_W]
  exact pair_law (bm_pre.shift s) (bm_pre.shift s) (fun t => by have := measurable_bm; fun_prop)
    (fun t => by have := measurable_bm; fun_prop)

lemma scale_law {s : ℝ≥0} (hs : s ≠ 0) : PP.map (fun ω r => √(s:ℝ) • W ω (r / s)) = nu := by
  have h : ∀ t ω, (√((s⁻¹ : ℝ≥0) : ℝ))⁻¹ * bm (s⁻¹ * t) ω = √(s:ℝ) * bm (t / s) ω := by
    intro t ω
    rw [NNReal.coe_inv, Real.sqrt_inv, inv_inv, mul_comm s⁻¹ t, div_eq_mul_inv]
  have hb := bm_pre.smul (inv_ne_zero hs)
  have e : (fun (ω : Om) r => √(s:ℝ) • W ω (r / s)) = fun ω =>
      J (fun t => (√((s⁻¹ : ℝ≥0) : ℝ))⁻¹ * bm (s⁻¹ * t) ω.1,
        fun t => (√((s⁻¹ : ℝ≥0) : ℝ))⁻¹ * bm (s⁻¹ * t) ω.2) := by
    funext ω r
    simp only [h, W, J]; rw [smul_comm]; congr 1; ext i; fin_cases i <;> simp
  rw [e]
  exact pair_law hb hb (fun t => by have := measurable_bm; fun_prop)
    (fun t => by have := measurable_bm; fun_prop)

noncomputable def fsets {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure (A × B))
    [IsProbabilityMeasure μ] : μ.FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set A | MeasurableSet s} {t : Set B | MeasurableSet t}) :=
  ⟨fun _ => univ, fun _ => ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩,
    fun _ => by simp, iUnion_const _⟩

lemma indep_pair {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {f : Om1 → α} {g : Om1 → β} {f' : Om1 → γ} {g' : Om1 → δ}
    (h : IndepFun f g P1) (h' : IndepFun f' g' P1) (mf : Measurable f) (mg : Measurable g)
    (mf' : Measurable f') (mg' : Measurable g') :
    IndepFun (fun ω : Om => (f ω.1, f' ω.2)) (fun ω : Om => (g ω.1, g' ω.2)) PP := by
  have mF : Measurable fun ω : Om => (f ω.1, f' ω.2) := by fun_prop
  have mG : Measurable fun ω : Om => (g ω.1, g' ω.2) := by fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map mF.aemeasurable mG.aemeasurable]
  have := Measure.isProbabilityMeasure_map (μ := PP) mF.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := PP) mG.aemeasurable
  symm
  refine Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod isPiSystem_prod
    isPiSystem_prod (fsets (PP.map fun ω : Om => (f ω.1, f' ω.2)))
    (fsets (PP.map fun ω : Om => (g ω.1, g' ω.2))) ?_
  rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  simp only [mem_ofPred_eq] at hs₁ hs₂ ht₁ ht₂
  rw [Measure.map_apply (mF.prodMk mG) ((hs₁.prod hs₂).prod (ht₁.prod ht₂)),
    Measure.map_apply mF (hs₁.prod hs₂), Measure.map_apply mG (ht₁.prod ht₂)]
  have e1 : (fun ω : Om => ((f ω.1, f' ω.2), (g ω.1, g' ω.2))) ⁻¹' ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
      (f ⁻¹' s₁ ∩ g ⁻¹' t₁) ×ˢ (f' ⁻¹' s₂ ∩ g' ⁻¹' t₂) := by
    ext ω; simp only [mem_preimage, mem_prod, mem_inter_iff]; tauto
  have e2 : (fun ω : Om => (f ω.1, f' ω.2)) ⁻¹' (s₁ ×ˢ s₂) = (f ⁻¹' s₁) ×ˢ (f' ⁻¹' s₂) := rfl
  have e3 : (fun ω : Om => (g ω.1, g' ω.2)) ⁻¹' (t₁ ×ˢ t₂) = (g ⁻¹' t₁) ×ˢ (g' ⁻¹' t₂) := rfl
  rw [e1, e2, e3]
  unfold PP
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    h.measure_inter_preimage_eq_mul _ _ hs₁ ht₁, h'.measure_inter_preimage_eq_mul _ _ hs₂ ht₂]
  ring

/-- The path up to time `s` is independent of the path after time `s`. -/
lemma stop_shift_indep (s : ℝ≥0) :
    IndepFun (fun ω => stop s (W ω)) (fun ω => shift s (W ω)) PP := by
  have mb := measurable_bm
  have h := (bm_pre.indepFun_shift s).symm
  have m1 : Measurable fun ω (t : Set.Iic s) => bm t ω := by fun_prop
  have m2 : Measurable fun ω (t : ℝ≥0) => bm (s + t) ω - bm s ω := by fun_prop
  have h2 := indep_pair h h m1 m2 m1 m2
  let φ : (Set.Iic s → ℝ) × (Set.Iic s → ℝ) → ℝ≥0 → Plane := fun p r =>
    √2 • !₂[p.1 ⟨min r s, Set.mem_Iic.2 (min_le_right _ _)⟩, p.2 ⟨min r s, Set.mem_Iic.2 (min_le_right _ _)⟩]
  have mφ : Measurable φ := by
    refine measurable_pi_lambda _ fun t => meas_smul (measurable_vec ?_ ?_) _ <;> fun_prop
  have h3 := h2.comp mφ measurable_J
  have e : (fun ω => shift s (W ω)) = J ∘ fun ω : Om =>
      ((fun t => bm (s + t) ω.1 - bm s ω.1), (fun t => bm (s + t) ω.2 - bm s ω.2)) :=
    funext fun ω => shift_W s ω
  rw [e]; exact h3

/-- one-time marginal -/
noncomputable def gam (h : ℝ≥0) : Measure Plane := nu.map fun w => w h
instance (h : ℝ≥0) : IsProbabilityMeasure (gam h) :=
  Measure.isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable

lemma gam_one : gam 1 = (stdGaussian Plane).map (fun x => √2 • x) := by
  have h1 : P1.map (bm 1) = gaussianReal 0 1 := (bm_pre.hasLaw_eval 1).map_eq
  have mb := measurable_bm
  have e : gam 1 = PP.map (fun ω => √2 • (!₂[bm 1 ω.1, bm 1 ω.2] : Plane)) := by
    unfold gam nu; rw [Measure.map_map (measurable_pi_apply _) measurable_W]; rfl
  have e2 : stdGaussian Plane = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane)) := by
    have := (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).symm
    rw [← map_pi_eq_stdGaussian, ← this.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [e, e2, ← h1, Measure.map_prod_map _ _ (mb 1) (mb 1),
    Measure.map_map (measurable_vec measurable_fst measurable_snd) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma gam_isom (A : Plane ≃ₗᵢ[ℝ] Plane) : (gam 1).map A = gam 1 := by
  rw [gam_one, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← stdGaussian_map A, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp

lemma gam_scale (h : ℝ≥0) (hh : h ≠ 0) : gam h = (gam 1).map (fun x => √(h:ℝ) • x) := by
  have h1 : gam h = PP.map (fun ω => √(h:ℝ) • W ω (h / h)) := by
    unfold gam; rw [← scale_law hh, Measure.map_map (by fun_prop)]; rfl
    have := measurable_W
    refine measurable_pi_lambda _ fun t => meas_smul ?_ _
    exact (measurable_pi_apply _).comp this
  rw [h1, div_self hh]
  unfold gam nu
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) measurable_W]
  rfl

lemma gam_memLp (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp id p (gam 1) := by
  have : IsGaussian (gam 1) := by
    rw [gam_one]
    exact isGaussian_map (L := (√2 • ContinuousLinearMap.id ℝ Plane))
  exact IsGaussian.memLp_id _ p hp

end Burdzy

/-! ## Geometry of the region and difference estimates -/

namespace Burdzy
open MeasureTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

lemma lintegral_affine (H : Plane → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (b : Plane) :
    ∫⁻ x, H (a • x + b) = ENNReal.ofReal ((a ^ 2)⁻¹) * ∫⁻ x, H x := by
  have h1 : ∫⁻ x, H (a • x + b) = ∫⁻ x, (fun y => H (y + b)) x ∂(volume.map (fun x : Plane => a • x)) := by
    rw [(measurableEmbedding_const_smul₀ ha.ne').lintegral_map]
  rw [h1, Measure.map_addHaar_smul _ ha.ne', lintegral_smul_measure, lintegral_add_right_eq_self]
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)]; rfl

lemma avg_le {K : Set Plane} (hK : Convex ℝ K) (mK : MeasurableSet K) {G : Plane → ℝ≥0∞}
    (mG : Measurable G) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∫⁻ x in K, ∫⁻ y in K, G ((1 - θ) • x + θ • y) ≤ 4 * volume K * ∫⁻ x in K, G x := by
  have key : ∀ a b : ℝ, 0 ≤ b → 1/2 ≤ a → a + b = 1 → ∀ y ∈ K,
      ∫⁻ x in K, G (a • x + b • y) ≤ 4 * ∫⁻ x in K, G x := by
    intro a b hb ha hab y hy
    have ha' : 0 < a := by linarith
    calc ∫⁻ x in K, G (a • x + b • y) ≤ ∫⁻ x, K.indicator G (a • x + b • y) := by
          rw [← lintegral_indicator mK]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, indicator_of_mem (hK hx hy ha'.le hb hab)]
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = ENNReal.ofReal ((a ^ 2)⁻¹) * ∫⁻ x in K, G x := by
          rw [lintegral_affine (K.indicator G) ha', lintegral_indicator mK]
      _ ≤ _ := by
          gcongr
          rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  rcases le_total θ (1/2) with h | h
  · rw [lintegral_lintegral_swap (by fun_prop)]
    calc _ ≤ ∫⁻ y in K, 4 * ∫⁻ x in K, G x :=
          setLIntegral_mono' mK fun y hy => key (1-θ) θ h0 (by linarith) (by ring) y hy
      _ = _ := by rw [setLIntegral_const]; ring
  · calc _ ≤ ∫⁻ x in K, 4 * ∫⁻ x in K, G x :=
          setLIntegral_mono' mK fun x hx => by
            simp only [add_comm ((1 - θ) • x)]
            exact key θ (1-θ) (by linarith) h (by ring) x hx
      _ = _ := by rw [setLIntegral_const]; ring

namespace Dom
variable (D : Dom)

lemma measurableSet_K : MeasurableSet D.K := D.isClosed_K.measurableSet
lemma vol_K_lt : volume D.K < ∞ := D.isCompact_K.measure_lt_top
lemma ball_sub {y : Plane} (hy : ‖y - D.c‖ ≤ D.r) : y ∈ D.K := D.mem_K.2 fun i => by
  have h1 := D.u_lip i D.c y
  rw [norm_sub_rev] at h1
  have : D.r ≤ D.u i D.c := by have := D.ball i; simp only [u]; linarith
  linarith
lemma vol_K_pos : 0 < volume D.K :=
  (Metric.measure_ball_pos volume D.c D.rpos).trans_le <| measure_mono fun y hy =>
    D.ball_sub (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le)

/-- area of `K` -/
noncomputable def V : ℝ := (volume D.K).toReal
lemma V_pos : 0 < D.V := ENNReal.toReal_pos D.vol_K_pos.ne' D.vol_K_lt.ne
lemma ofReal_V : ENNReal.ofReal D.V = volume D.K := ENNReal.ofReal_toReal D.vol_K_lt.ne

lemma shell_aux {s : ℝ} (hs : 0 ≤ s) :
    volume {y | y ∉ D.K ∧ Metric.infDist y D.K ≤ s} ≤ ENNReal.ofReal (((1 + s / D.r) ^ 2 - 1) * D.V) := by
  have hr := D.rpos
  set a := 1 + s / D.r with ha
  have a1 : 1 ≤ a := by rw [ha]; have : 0 ≤ s / D.r := by positivity
                        linarith
  have a0 : 0 < a := by linarith
  set S := {y | y ∉ D.K ∧ Metric.infDist y D.K ≤ s} with hS
  have mS : MeasurableSet S := by
    refine D.measurableSet_K.compl.inter (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const)
  have hsub : S ∪ D.K ⊆ AffineMap.homothety D.c a '' D.K := by
    have : ∀ y, Metric.infDist y D.K ≤ s → y ∈ AffineMap.homothety D.c a '' D.K := by
      intro y hy
      obtain ⟨k, hk, hd⟩ := D.isCompact_K.exists_infDist_eq_dist ⟨_, D.ball_sub (y := D.c) (by simp [hr.le])⟩ y
      rw [hd, dist_eq_norm] at hy
      refine ⟨a⁻¹ • (y - D.c) + D.c, ?_, ?_⟩
      · by_cases hs0 : s = 0
        · have : y = k := by rw [← sub_eq_zero, ← norm_le_zero_iff]; rw [hs0] at hy; exact hy
          have a1 : a = 1 := by rw [ha, hs0]; simp
          rw [a1, this]; simpa using hk
        have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        have h2 : D.c + (D.r / s) • (y - k) ∈ D.K := D.ball_sub (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
          calc _ ≤ D.r / s * s := by gcongr
            _ = D.r := by field_simp)
        have := D.convex_K hk h2 (a := a⁻¹) (b := a⁻¹ * (s / D.r)) (by positivity) (by positivity)
          (by rw [ha]; field_simp)
        convert this using 1
        have e1 : a⁻¹ * (s / D.r) * (D.r / s) = a⁻¹ := by field_simp
        have e2 : a⁻¹ * (s / D.r) = 1 - a⁻¹ := by rw [ha]; field_simp; ring
        rw [smul_add, smul_smul, e1, e2]; module
      · rw [AffineMap.homothety_apply]; simp [smul_smul, mul_inv_cancel₀ a0.ne']
    rintro y (⟨-, hy⟩ | hy)
    · exact this y hy
    · exact this y (by rw [Metric.infDist_zero_of_mem hy]; exact hs)
  have h1 : volume S + volume D.K ≤ ENNReal.ofReal (a ^ 2) * volume D.K := by
    rw [← measure_union (disjoint_left.2 fun y hy hy' => hy.1 hy') D.measurableSet_K]
    refine (measure_mono hsub).trans ?_
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  rw [← ofReal_V, ← ENNReal.ofReal_mul (by positivity)] at h1
  have hV := D.V_pos
  have h2 : volume S ≤ ENNReal.ofReal (a ^ 2 * D.V) - ENNReal.ofReal D.V :=
    ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h1
  rw [← ENNReal.ofReal_sub _ hV.le] at h2
  refine h2.trans (le_of_eq ?_); congr 1; ring

/-- linear bound for thin boundary layers -/
lemma shell (ξ : Plane) {s : ℝ} (hs : 0 ≤ s) :
    volume {z | z ∈ D.K ∧ z + ξ ∉ D.K ∧ Metric.infDist (z + ξ) D.K ≤ s} ≤
      ENNReal.ofReal (3 * D.V / D.r * s) := by
  have hr := D.rpos
  have hV := D.V_pos
  rcases le_total s D.r with h | h
  · calc _ ≤ volume ((fun z => z + ξ) ⁻¹' {y | y ∉ D.K ∧ Metric.infDist y D.K ≤ s}) :=
          measure_mono fun z hz => hz.2
      _ = volume {y | y ∉ D.K ∧ Metric.infDist y D.K ≤ s} := measure_preimage_add_right _ _ _
      _ ≤ _ := (D.shell_aux hs).trans (ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ s / D.r := by positivity
          have h1 : s / D.r ≤ 1 := by rw [div_le_one hr]; exact h
          have : (1 + s / D.r) ^ 2 - 1 ≤ 3 * (s / D.r) := by nlinarith
          calc _ ≤ 3 * (s / D.r) * D.V := by gcongr
            _ = _ := by ring))
  · calc _ ≤ volume D.K := measure_mono fun z hz => hz.1
      _ = ENNReal.ofReal D.V := D.ofReal_V.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have : 1 ≤ s / D.r := by rw [one_le_div hr]; exact h
          calc D.V = 1 * D.V * 1 := by ring
            _ ≤ 3 * D.V * (s / D.r) := by gcongr; norm_num
            _ = _ := by ring)

lemma shell' (ξ : Plane) :
    volume {z | z ∈ D.K ∧ z + ξ ∉ D.K} ≤ ENNReal.ofReal (3 * D.V / D.r * ‖ξ‖) := by
  refine (measure_mono fun z hz => ?_).trans (D.shell ξ (norm_nonneg ξ))
  refine ⟨hz.1, hz.2, (Metric.infDist_le_dist_of_mem hz.1).trans ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left]

/-- a bound for distances within `K` -/
lemma exists_diam : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ D.K, ∀ y ∈ D.K, ‖x - y‖ ≤ d := by
  obtain ⟨C, hC⟩ := D.isCompact_K.isBounded.exists_norm_le
  have : 0 ≤ C := (norm_nonneg _).trans (hC _ (D.ball_sub (y := D.c) (by simp [D.rpos.le])))
  exact ⟨2 * C + 1, by positivity, fun x hx y hy => (norm_sub_le _ _).trans
    (by linarith [hC x hx, hC y hy])⟩

noncomputable def dia : ℝ := D.exists_diam.choose
lemma dia_pos : 0 < D.dia := D.exists_diam.choose_spec.1
lemma le_dia {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) : ‖x - y‖ ≤ D.dia :=
  D.exists_diam.choose_spec.2 x hx y hy

/-- energy -/
noncomputable def En (f : Plane → ℝ) : ℝ≥0∞ := ∫⁻ x in D.K, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2)

/-- comparison of `f` with its values on the contracted copies of `K` -/
lemma diff_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫⁻ x in D.K, ∫⁻ y in D.K, ENNReal.ofReal ((f x - f ((1 - ρ) • x + ρ • y)) ^ 2) ≤
      ENNReal.ofReal (4 * ρ ^ 2 * D.dia ^ 2 * D.V) * D.En f := by
  have hd := D.dia_pos
  set G : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) with hG
  have cD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have mG : Measurable G := by have := cD.measurable; fun_prop
  have step : ∀ x ∈ D.K, ∀ y ∈ D.K, ENNReal.ofReal ((f x - f ((1 - ρ) • x + ρ • y)) ^ 2) ≤
      ENNReal.ofReal (ρ ^ 2 * D.dia ^ 2) * ∫⁻ θ in Icc (0:ℝ) 1, G ((1 - θ * ρ) • x + (θ * ρ) • y) := by
    intro x hx y hy
    let γ : ℝ → Plane := fun θ => (1 - θ * ρ) • x + (θ * ρ) • y
    have hγ : ∀ θ, HasDerivAt γ (ρ • (y - x)) θ := fun θ => by
      have h1 : HasDerivAt (fun θ : ℝ => θ * ρ) ρ θ := by simpa using (hasDerivAt_id θ).mul_const ρ
      have := ((h1.const_sub 1).smul_const x).add (h1.smul_const y)
      rw [show ρ • (y - x) = -ρ • x + ρ • y by module]
      exact this
    have hd' : ∀ θ, HasDerivAt (fun θ => f (γ θ)) (fderiv ℝ f (γ θ) (ρ • (y - x))) θ := fun θ =>
      ((hf.differentiable (by norm_num)) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ θ)
    have cγ : Continuous γ := by fun_prop
    have ci : Continuous fun θ => fderiv ℝ f (γ θ) (ρ • (y - x)) :=
      (cD.comp cγ).clm_apply continuous_const
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun θ _ => hd' θ) (ci.intervalIntegrable _ _)
    have e0 : γ 0 = x := by simp [γ]
    have e1 : γ 1 = (1 - ρ) • x + ρ • y := by simp [γ]
    rw [e0, e1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at ftc
    have nb : ∀ θ, ‖fderiv ℝ f (γ θ) (ρ • (y - x))‖ ≤ ‖fderiv ℝ f (γ θ)‖ * (ρ * D.dia) := fun θ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg h0]
      gcongr; exact D.le_dia hy hx
    have cN : Continuous fun θ => ‖fderiv ℝ f (γ θ)‖ := (cD.comp cγ).norm
    have iN : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn g (Icc 0 1) := fun h => h.continuousOn.integrableOn_Icc
    have l1 : |f x - f ((1 - ρ) • x + ρ • y)| ≤ (ρ * D.dia) * ∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖ := by
      rw [abs_sub_comm, ← ftc, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (iN ci.norm) (iN (by fun_prop)) fun θ => ?_)
      simp only; rw [mul_comm]; exact nb θ
    have l2 : (∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖) ^ 2 ≤ ∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖ ^ 2 := by
      set m := ∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖ with hm
      have h3 : 0 ≤ ∫ θ in Icc (0:ℝ) 1, (‖fderiv ℝ f (γ θ)‖ - m) ^ 2 := integral_nonneg fun θ => sq_nonneg _
      have h4 : ∫ θ in Icc (0:ℝ) 1, (‖fderiv ℝ f (γ θ)‖ - m) ^ 2 =
          (∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖ ^ 2) - 2 * m * m + m ^ 2 := by
        have : ∀ θ, (‖fderiv ℝ f (γ θ)‖ - m) ^ 2 =
          ‖fderiv ℝ f (γ θ)‖ ^ 2 - 2 * m * ‖fderiv ℝ f (γ θ)‖ + m ^ 2 := fun θ => by ring
        simp only [this]
        rw [integral_add (iN (by fun_prop)) (iN (by fun_prop)), integral_sub (iN (by fun_prop)) (iN (by fun_prop)),
          integral_const_mul, ← hm]
        simp
      nlinarith
    have l3 : (f x - f ((1 - ρ) • x + ρ • y)) ^ 2 ≤
        (ρ ^ 2 * D.dia ^ 2) * ∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖ ^ 2 := by
      have hm : 0 ≤ ∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖ := integral_nonneg fun θ => norm_nonneg _
      rw [← sq_abs]
      calc _ ≤ ((ρ * D.dia) * ∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖) ^ 2 := by gcongr
        _ = (ρ ^ 2 * D.dia ^ 2) * (∫ θ in Icc (0:ℝ) 1, ‖fderiv ℝ f (γ θ)‖) ^ 2 := by ring
        _ ≤ _ := by gcongr
    refine (ENNReal.ofReal_le_ofReal l3).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (iN (by fun_prop))
      (ae_of_all _ fun θ => by positivity)]
  calc _ ≤ ∫⁻ x in D.K, ∫⁻ y in D.K, ENNReal.ofReal (ρ ^ 2 * D.dia ^ 2) *
        ∫⁻ θ in Icc (0:ℝ) 1, G ((1 - θ * ρ) • x + (θ * ρ) • y) :=
        setLIntegral_mono' D.measurableSet_K fun x hx =>
          setLIntegral_mono' D.measurableSet_K fun y hy => step x hx y hy
    _ = ENNReal.ofReal (ρ ^ 2 * D.dia ^ 2) * ∫⁻ x in D.K, ∫⁻ y in D.K,
        ∫⁻ θ in Icc (0:ℝ) 1, G ((1 - θ * ρ) • x + (θ * ρ) • y) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (ρ ^ 2 * D.dia ^ 2) * ∫⁻ θ in Icc (0:ℝ) 1, ∫⁻ x in D.K, ∫⁻ y in D.K,
        G ((1 - θ * ρ) • x + (θ * ρ) • y) := by
        congr 1
        have e : ∀ x : Plane, ∫⁻ y in D.K, ∫⁻ θ in Icc (0:ℝ) 1, G ((1 - θ * ρ) • x + (θ * ρ) • y) =
            ∫⁻ θ in Icc (0:ℝ) 1, ∫⁻ y in D.K, G ((1 - θ * ρ) • x + (θ * ρ) • y) := fun x =>
          lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
        simp_rw [e]
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact Measurable.lintegral_prod_right (ν := volume.restrict D.K)
          (f := fun (p : Plane × ℝ) (y : Plane) => G ((1 - p.2 * ρ) • p.1 + (p.2 * ρ) • y)) (by fun_prop)
    _ ≤ ENNReal.ofReal (ρ ^ 2 * D.dia ^ 2) * ∫⁻ θ in Icc (0:ℝ) 1, 4 * volume D.K * D.En f := by
        refine mul_le_mul le_rfl ?_ zero_le zero_le
        refine setLIntegral_mono' measurableSet_Icc fun θ hθ => ?_
        exact avg_le D.convex_K D.measurableSet_K mG (mul_nonneg hθ.1 h0) (mul_le_one₀ hθ.2 h0 h1)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← D.ofReal_V, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        rw [show 4 * ρ ^ 2 * D.dia ^ 2 * D.V = (ρ ^ 2 * D.dia ^ 2) * (4 * D.V) by ring,
          ENNReal.ofReal_mul (by positivity : 0 ≤ ρ ^ 2 * D.dia ^ 2),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), sub_zero, ENNReal.ofReal_one, mul_one]
        ring

end Dom
end Burdzy

/-! ## Smooth approximation -/

namespace Burdzy
open MeasureTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

lemma sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ} (h1 : Integrable h μ) (h2 : Integrable (fun x => h x ^ 2) μ) :
    (∫ x, h x ∂μ) ^ 2 ≤ ∫ x, h x ^ 2 ∂μ := by
  set m := ∫ x, h x ∂μ with hm
  have h3 : 0 ≤ ∫ x, (h x - m) ^ 2 ∂μ := integral_nonneg fun θ => sq_nonneg _
  have h4 : ∫ x, (h x - m) ^ 2 ∂μ = (∫ x, h x ^ 2 ∂μ) - 2 * m * m + m ^ 2 := by
    have : ∀ x, (h x - m) ^ 2 = h x ^ 2 - 2 * m * h x + m ^ 2 := fun θ => by ring
    simp only [this]
    have a1 : Integrable (fun x => 2 * m * h x) μ := h1.const_mul _
    have a2 : Integrable (fun x => h x ^ 2 - 2 * m * h x) μ := h2.sub a1
    rw [integral_add a2 (integrable_const _), integral_sub h2 a1, integral_const_mul, ← hm]
    simp
  nlinarith

lemma contDiff_conv (R : ℝ) (n : ℕ) : ∀ g : Plane → ℝ, Continuous g → HasCompactSupport g →
    ContDiff ℝ ⊤ fun x => ∫ y, g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n := by
  induction n with
  | zero => intro g _ _; simpa using contDiff_const
  | succ n ih =>
    intro g cg sg
    have c0 : ∀ i : Fin 2, Continuous fun y : Plane => y i := fun i => by fun_prop
    have s0 : ∀ i : Fin 2, HasCompactSupport fun y : Plane => y i * g y := fun i => sg.mul_left
    have s2 : HasCompactSupport fun y : Plane => ‖y‖ ^ 2 * g y := sg.mul_left
    have h1 := ih g cg sg
    have h2 := ih _ ((c0 0).mul cg) (s0 0)
    have h3 := ih _ ((c0 1).mul cg) (s0 1)
    have h4 := ih _ ((continuous_norm.pow 2).mul cg) s2
    have int : ∀ (g : Plane → ℝ), Continuous g → HasCompactSupport g → ∀ x,
        Integrable fun y => g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n := fun g cg sg x =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) sg.mul_right
    have e : (fun x : Plane => ∫ y, g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ (n + 1)) = fun x =>
        (1 - ‖x‖ ^ 2 / R ^ 2) * (∫ y, g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) +
        (2 / R ^ 2 * x 0) * (∫ y, (y 0 * g y) * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) +
        (2 / R ^ 2 * x 1) * (∫ y, (y 1 * g y) * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) -
        (1 / R ^ 2) * (∫ y, (‖y‖ ^ 2 * g y) * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) := by
      funext x
      have i1 : Integrable fun y => (1 - ‖x‖ ^ 2 / R ^ 2) * (g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) :=
        (int g cg sg x).const_mul _
      have i2 : Integrable fun y => (2 / R ^ 2 * x 0) * ((y 0 * g y) * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) :=
        (int _ ((c0 0).mul cg) (s0 0) x).const_mul _
      have i3 : Integrable fun y => (2 / R ^ 2 * x 1) * ((y 1 * g y) * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) :=
        (int _ ((c0 1).mul cg) (s0 1) x).const_mul _
      have i4 : Integrable fun y => (1 / R ^ 2) * ((‖y‖ ^ 2 * g y) * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) :=
        (int _ ((continuous_norm.pow 2).mul cg) s2 x).const_mul _
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add i1 i2, ← integral_add (by exact i1.add i2) i3,
        ← integral_sub (by exact (i1.add i2).add i3) i4]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1) + ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply]; ring
      simp only
      rw [pow_succ]
      have e2 : 1 - ‖x - y‖ ^ 2 / R ^ 2 = 1 - ‖x‖ ^ 2 / R ^ 2 + 2 / R ^ 2 * x 0 * y 0 +
          2 / R ^ 2 * x 1 * y 1 - 1 / R ^ 2 * ‖y‖ ^ 2 := by rw [this]; ring
      calc _ = g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n * (1 - ‖x‖ ^ 2 / R ^ 2 + 2 / R ^ 2 * x 0 * y 0 +
          2 / R ^ 2 * x 1 * y 1 - 1 / R ^ 2 * ‖y‖ ^ 2) := by rw [← e2]; ring
        _ = _ := by ring
    rw [e]
    have cn : ContDiff ℝ ⊤ fun x : Plane => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
    have cx : ∀ i : Fin 2, ContDiff ℝ ⊤ fun x : Plane => x i := fun i => by fun_prop
    exact ((((contDiff_const.sub (cn.div_const _)).mul h1).add
      ((contDiff_const.mul (cx 0)).mul h2)).add ((contDiff_const.mul (cx 1)).mul h3)).sub
      (contDiff_const.mul h4)

/-- smoothing kernels which are polynomial on a large ball -/
lemma exists_kernel {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : ∃ π : Measure Plane,
    IsProbabilityMeasure π ∧ (∀ᵐ z ∂π, ‖z‖ ≤ R) ∧ ∫ z, ‖z‖ ∂π ≤ ε ∧ π ≪ volume ∧
    ∀ g : Plane → ℝ, Continuous g → (∀ y, R / 2 ≤ ‖y‖ → g y = 0) →
      ∃ f : Plane → ℝ, ContDiff ℝ ⊤ f ∧ ∀ x, ‖x‖ ≤ R / 2 → f x = ∫ z, g (x - z) ∂π := by
  set q : Plane → ℝ := fun z => 1 - ‖z‖ ^ 2 / R ^ 2 with hq
  set B : Set Plane := Metric.closedBall 0 R with hB
  have cB : IsCompact B := isCompact_closedBall _ _
  have cq : Continuous q := by fun_prop
  have qB : ∀ z ∈ B, 0 ≤ q z := fun z hz => by
    have h1 : ‖z‖ ≤ R := by simpa [hB] using hz
    have : ‖z‖ ^ 2 / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; gcongr
    simp only [hq]; linarith
  have peak : ∀ g : Plane → ℝ, Continuous g →
      Tendsto (fun n : ℕ => (∫ x in B, q x ^ n)⁻¹ • ∫ x in B, q x ^ n • g x) atTop (𝓝 (g 0)) := fun g cg => by
    refine tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn cB cq.continuousOn
      (fun y _ hy => ?_) qB (by simp [hq]) ?_ cg.continuousOn
    · have : 0 < ‖y‖ := norm_pos_iff.2 hy
      simp only [hq, norm_zero]; have : 0 < ‖y‖ ^ 2 / R ^ 2 := by positivity
      simp; positivity
    · rw [hB, interior_closedBall _ hR.ne']
      exact subset_closure (Metric.mem_ball_self hR)
  have p1 := peak (fun _ => 1) continuous_const
  have p2 := peak (fun z => ‖z‖) continuous_norm
  simp only [norm_zero, smul_eq_mul, mul_one] at p1 p2
  obtain ⟨n, h1, h2⟩ := ((p1.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
    (p2.eventually (gt_mem_nhds hε))).exists
  set Z := ∫ x in B, q x ^ n with hZ
  have Z0 : 0 ≤ Z := setIntegral_nonneg cB.measurableSet fun x hx => pow_nonneg (qB x hx) n
  have Zpos : 0 < Z := lt_of_le_of_ne Z0 fun h => by rw [← h] at h1; simp at h1
  set dens : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (Z⁻¹ * q z ^ n) with hdens
  have mdens : Measurable dens := by fun_prop
  set π := (volume.restrict B).withDensity dens with hπ
  have nn : ∀ᵐ z ∂(volume.restrict B), 0 ≤ Z⁻¹ * q z ^ n :=
    (ae_restrict_iff' cB.measurableSet).2 (ae_of_all _ fun z hz =>
      mul_nonneg (inv_nonneg.2 Z0) (pow_nonneg (qB z hz) n))
  have iq : IntegrableOn (fun z => Z⁻¹ * q z ^ n) B := (by fun_prop : Continuous _).continuousOn.integrableOn_compact cB
  have int : ∀ h : Plane → ℝ, ∫ z, h z ∂π = Z⁻¹ * ∫ z in B, q z ^ n * h z := fun h => by
    rw [hπ, integral_withDensity_eq_integral_toReal_smul mdens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (nn.mono fun z hz => ?_)
    simp only [hdens, ENNReal.toReal_ofReal hz, smul_eq_mul]; ring
  refine ⟨π, ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hπ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal iq nn, integral_const_mul, inv_mul_cancel₀ Zpos.ne']; simp
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    refine (ae_restrict_iff' cB.measurableSet).2 (ae_of_all _ fun z hz => by simpa [hB] using hz)
  · rw [int]; exact h2.le
  · exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  · intro g cg hg
    have sg : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0:Plane) (R/2)) fun y hy =>
      hg y (by simp at hy; exact hy.le)
    refine ⟨fun x => Z⁻¹ * ∫ y, g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n, contDiff_const.mul (contDiff_conv R n g cg sg),
      fun x hx => ?_⟩
    rw [int]
    beta_reduce
    congr 1
    rw [← integral_sub_left_eq_self (fun y => g y * (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ n) volume x,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hq, sub_sub_cancel]; ring
    · intro z hz
      have h3 : R < ‖z‖ := by simpa [hB] using hz
      rw [hg (x - z), mul_zero]
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this; linarith

/-- cutting off a Lipschitz function -/
lemma exists_cutoff {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (g' : Plane → ℝ) (Λ' : ℝ≥0) (R : ℝ), LipschitzWith Λ' g' ∧ ρ < R / 2 ∧
      (∀ x, ‖x‖ ≤ ρ → g' x = g x) ∧ ∀ y, R / 2 ≤ ‖y‖ → g' y = 0 := by
  set A := |g 0| + Λ * ρ + ρ + 1 with hA
  have hb : ∀ x, ‖x‖ ≤ ρ → |g x| ≤ A - ‖x‖ := fun x hx => by
    have h1 := hg.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at h1
    have h2 : |g x| ≤ |g x - g 0| + |g 0| := by
      calc |g x| = |(g x - g 0) + g 0| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have : (Λ:ℝ) * ‖x‖ ≤ Λ * ρ := by gcongr
    linarith
  have A0 : ρ < A := by have : 0 ≤ |g 0| := abs_nonneg _; have : 0 ≤ (Λ:ℝ) * ρ := by positivity
                        linarith
  have lψ : LipschitzWith 1 fun x : Plane => max 0 (A - ‖x‖) :=
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, show A - ‖x‖ - (A - ‖y‖) = ‖y‖ - ‖x‖ by ring,
        abs_sub_comm]
      exact abs_norm_sub_norm_le x y).const_max 0
  refine ⟨fun x => max (-(max 0 (A - ‖x‖))) (min (max 0 (A - ‖x‖)) (g x)), max 1 (max 1 Λ), 2 * A,
    lψ.neg.max (lψ.min hg), by linarith, fun x hx => ?_, fun y hy => ?_⟩
  · have h1 := hb x hx
    have h2 : 0 ≤ A - ‖x‖ := (abs_nonneg _).trans h1
    have h3 := abs_le.1 h1
    simp only
    rw [max_eq_right h2, min_eq_right h3.2, max_eq_right h3.1]
  · have : A - ‖y‖ ≤ 0 := by linarith
    simp only
    rw [max_eq_left this, neg_zero, max_eq_left (min_le_left _ _)]

namespace Dom
variable (D : Dom)

/-- Lipschitz functions are approximated by analytic ones, without loss of energy. -/
theorem approx {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Plane → ℝ, ContDiff ℝ ⊤ f ∧ (∀ x ∈ D.K, |f x - g x| ≤ ε) ∧ D.En f ≤ D.En g + ENNReal.ofReal ε := by
  obtain ⟨C, hC⟩ := D.isCompact_K.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (D.ball_sub (y := D.c) (by simp [D.rpos.le])))
  set ρ := C + 1 with hρ
  have hKρ : ∀ x ∈ D.K, ‖x‖ < ρ := fun x hx => by linarith [hC x hx]
  obtain ⟨g', Λ', R, lg', hR, e1, e2⟩ := exists_cutoff hg ρ (by linarith)
  have mD : Measurable (fderiv ℝ g') := measurable_fderiv ℝ g'
  have bD : ∀ x, ‖fderiv ℝ g' x‖ ≤ Λ' := fun x => norm_fderiv_le_of_lipschitz ℝ lg'
  set M := 3 * D.V / D.r with hM
  have M0 : 0 ≤ M := by have := D.V_pos; have := D.rpos; positivity
  set ε' := ε / ((Λ':ℝ) + (Λ':ℝ) ^ 2 * M + 1) with hε'
  have dpos : 0 < (Λ':ℝ) + (Λ':ℝ) ^ 2 * M + 1 := by positivity
  have hε'0 : 0 < ε' := by positivity
  have hε1 : (Λ':ℝ) * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ dpos]
    have : 0 ≤ ε * ((Λ':ℝ) ^ 2 * M + 1) := by positivity
    linarith
  have hε2 : (Λ':ℝ) ^ 2 * M * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ dpos]
    have : 0 ≤ ε * ((Λ':ℝ) + 1) := by positivity
    linarith
  obtain ⟨π, hπ, bπ, mπ, acπ, ker⟩ := exists_kernel (R := R) (by linarith) hε'0
  obtain ⟨f, cf, hf⟩ := ker g' lg'.continuous e2
  have iN : Integrable (fun z : Plane => ‖z‖) π :=
    Integrable.of_bound (by fun_prop) R (bπ.mono fun z hz => by simpa using hz)
  have bint : ∀ {h : Plane → ℝ} (m : ℝ), Measurable h → (∀ z, |h z| ≤ m) → Integrable h π := fun m mh hb =>
    Integrable.of_bound mh.aestronglyMeasurable m (ae_of_all _ hb)
  -- boundedness of g'
  obtain ⟨m, hm⟩ : ∃ m, ∀ y, |g' y| ≤ m := by
    have sg : HasCompactSupport g' := HasCompactSupport.intro (isCompact_closedBall (0:Plane) (R/2)) fun y hy =>
      e2 y (by simp at hy; exact hy.le)
    obtain ⟨m, hm⟩ := sg.exists_bound_of_continuous lg'.continuous
    exact ⟨m, hm⟩
  have mg' := lg'.continuous.measurable
  have ig : ∀ x, Integrable (fun z => g' (x - z)) π := fun x => bint m (by fun_prop) fun z => hm _
  -- derivative
  have der : ∀ x, ‖x‖ < R / 2 → fderiv ℝ f x = ∫ z, fderiv ℝ g' (x - z) ∂π := by
    intro x hx
    have hdiff : ∀ᵐ z ∂π, HasFDerivAt (fun x => g' (x - z)) (fderiv ℝ g' (x - z)) x := by
      have h1 : ∀ᵐ y : Plane, DifferentiableAt ℝ g' y := lg'.ae_differentiableAt
      have h2 : ∀ᵐ z : Plane, DifferentiableAt ℝ g' (x - z) :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h1
      filter_upwards [acπ.ae_le h2] with z hz
      have := hz.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    have h := (hasFDerivAt_integral_of_dominated_loc_of_lip (μ := π) (F := fun x z => g' (x - z))
      (F' := fun z => fderiv ℝ g' (x - z)) (bound := fun _ => (Λ':ℝ)) (s := univ) (x₀ := x) univ_mem
      (Eventually.of_forall fun x => (ig x).aestronglyMeasurable) (ig x)
      (mD.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        have : LipschitzWith Λ' fun x => g' (x - z) :=
          LipschitzWith.of_dist_le_mul fun a b => by simpa using lg'.dist_le_mul (a - z) (b - z)
        have e : Real.nnabs (Λ':ℝ) = Λ' := by simp
        rw [e]; exact this.lipschitzOnWith) (integrable_const _) hdiff).2
    have ev : f =ᶠ[𝓝 x] fun x => ∫ z, g' (x - z) ∂π := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact hf y hy.le
    exact (h.congr_of_eventuallyEq ev).fderiv
  refine ⟨f, cf, fun x hx => ?_, ?_⟩
  · have hx' := hKρ x hx
    rw [hf x (by linarith), ← e1 x hx'.le]
    have : (∫ z, g' (x - z) ∂π) - g' x = ∫ z, (g' (x - z) - g' x) ∂π := by
      rw [integral_sub (ig x) (integrable_const _)]; simp
    rw [this]
    calc _ ≤ ∫ z, ‖g' (x - z) - g' x‖ ∂π := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (Λ':ℝ) * ‖z‖ ∂π := by
          refine integral_mono ((ig x).sub (integrable_const _)).norm (iN.const_mul _) fun z => ?_
          have := lg'.dist_le_mul (x - z) x
          rw [dist_eq_norm, dist_eq_norm] at this
          simpa using this
      _ ≤ Λ' * ε' := by rw [integral_const_mul]; gcongr
      _ ≤ ε := hε1
  · have eg : D.En g' = D.En g := by
      refine setLIntegral_congr_fun D.measurableSet_K fun x hx => ?_
      have ev : g' =ᶠ[𝓝 x] g := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hKρ x hx)] with y hy
        exact e1 y (le_of_lt hy)
      simp only [ev.fderiv_eq]
    set G : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (‖fderiv ℝ g' x‖ ^ 2) with hG
    have mG : Measurable G := by fun_prop
    have pt : ∀ x ∈ D.K, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) ≤ ∫⁻ z, G (x - z) ∂π := by
      intro x hx
      rw [der x (by linarith [hKρ x hx])]
      have mn : Measurable fun z => ‖fderiv ℝ g' (x - z)‖ := (mD.comp (by fun_prop)).norm
      have i1 : Integrable (fun z => ‖fderiv ℝ g' (x - z)‖) π := bint Λ' mn fun z => by
        rw [abs_norm]; exact bD _
      have i2 : Integrable (fun z => ‖fderiv ℝ g' (x - z)‖ ^ 2) π := bint ((Λ':ℝ) ^ 2) (mn.pow_const 2) fun z => by
        rw [abs_of_nonneg (by positivity)]; gcongr; exact bD _
      rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun z => by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (sq_integral_le i1 i2))
      gcongr; exact norm_integral_le_integral_norm _
    have inner : ∀ z, ∫⁻ x in D.K, G (x - z) ≤ D.En g' + ENNReal.ofReal ((Λ':ℝ) ^ 2 * M * ‖z‖) := by
      intro z
      have h1 : ∀ x ∈ D.K, G (x - z) ≤ D.K.indicator G (x - z) +
          {x | x ∈ D.K ∧ x + -z ∉ D.K}.indicator (fun _ => ENNReal.ofReal ((Λ':ℝ) ^ 2)) x := by
        intro x hx
        by_cases h : x - z ∈ D.K
        · rw [indicator_of_mem h]; exact le_self_add
        · rw [indicator_of_mem (s := {x | x ∈ D.K ∧ x + -z ∉ D.K}) ⟨hx, by rwa [← sub_eq_add_neg]⟩]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
          gcongr; exact bD _
      have mS : MeasurableSet {x | x ∈ D.K ∧ x + -z ∉ D.K} :=
        D.measurableSet_K.inter ((by fun_prop : Measurable fun x : Plane => x + -z) D.measurableSet_K.compl)
      have mI : Measurable fun x => D.K.indicator G (x - z) := (mG.indicator D.measurableSet_K).comp (by fun_prop)
      calc _ ≤ ∫⁻ x in D.K, (D.K.indicator G (x - z) +
          {x | x ∈ D.K ∧ x + -z ∉ D.K}.indicator (fun _ => ENNReal.ofReal ((Λ':ℝ) ^ 2)) x) :=
            setLIntegral_mono' D.measurableSet_K h1
        _ ≤ ∫⁻ x, (D.K.indicator G (x - z) +
          {x | x ∈ D.K ∧ x + -z ∉ D.K}.indicator (fun _ => ENNReal.ofReal ((Λ':ℝ) ^ 2)) x) := setLIntegral_le_lintegral _ _
        _ = D.En g' + ENNReal.ofReal ((Λ':ℝ) ^ 2) * volume {x | x ∈ D.K ∧ x + -z ∉ D.K} := by
            rw [lintegral_add_left mI, lintegral_sub_right_eq_self (D.K.indicator G) z,
              lintegral_indicator D.measurableSet_K, lintegral_indicator_const mS]; rfl
        _ ≤ _ := by
            gcongr
            rw [mul_assoc ((Λ':ℝ) ^ 2), ENNReal.ofReal_mul (by positivity)]
            gcongr
            have := D.shell' (-z)
            rwa [norm_neg] at this
    calc D.En f ≤ ∫⁻ x in D.K, ∫⁻ z, G (x - z) ∂π := setLIntegral_mono' D.measurableSet_K pt
      _ = ∫⁻ z, (∫⁻ x in D.K, G (x - z)) ∂π := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
      _ ≤ ∫⁻ z, (D.En g' + ENNReal.ofReal ((Λ':ℝ) ^ 2 * M * ‖z‖)) ∂π := lintegral_mono inner
      _ = D.En g + ENNReal.ofReal (∫ z, (Λ':ℝ) ^ 2 * M * ‖z‖ ∂π) := by
          rw [lintegral_add_left measurable_const, eg,
            ofReal_integral_eq_lintegral_ofReal (iN.const_mul _) (ae_of_all _ fun z => by positivity)]
          simp
      _ ≤ _ := by
          gcongr
          rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left mπ (by positivity)).trans hε2

end Dom
end Burdzy

/-! ## The spectral gap for Lipschitz functions and a Nash inequality -/

namespace Burdzy
open MeasureTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

lemma ofReal_int_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ} (hh : Integrable h μ) :
    ENNReal.ofReal (∫ x, h x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  calc _ ≤ ENNReal.ofReal (∫ x, max (h x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hh hh.pos_part fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (h x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hh.pos_part (ae_of_all _ fun x => le_max_right _ _)
    _ = _ := by simp

namespace Dom
variable (D : Dom)

/-- the Neumann spectral gap, as a Rayleigh quotient over `K` -/
noncomputable def mu : ℝ := sInf {r | ∃ f : Plane → ℝ, ContDiff ℝ ⊤ f ∧
    (∫ x in D.K, f x) = 0 ∧ 0 < (∫ x in D.K, f x ^ 2) ∧
    r = (∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) / (∫ x in D.K, f x ^ 2)}

lemma intK {f : Plane → ℝ} (hf : Continuous f) : IntegrableOn f D.K :=
  hf.continuousOn.integrableOn_compact D.isCompact_K

lemma En_eq {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    D.En f = ENNReal.ofReal (∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) := by
  have c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal (D.intK (by fun_prop)) (ae_of_all _ fun x => by positivity)]; rfl

lemma measureReal_K : volume.real D.K = D.V := rfl

/-- Poincaré inequality -/
lemma poincare {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (h0 : ∫ x in D.K, f x = 0) :
    ∫ x in D.K, f x ^ 2 ≤ 2 * D.dia ^ 2 * ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := by
  have cf := hf.continuous
  have hV := D.V_pos
  have h := D.diff_le hf zero_le_one le_rfl
  rw [D.En_eq hf, ← ENNReal.ofReal_mul (by positivity)] at h
  have inner : ∀ x, ∫⁻ y in D.K, ENNReal.ofReal ((f x - f ((1 - (1:ℝ)) • x + (1:ℝ) • y)) ^ 2) =
      ENNReal.ofReal (f x ^ 2 * D.V + ∫ y in D.K, f y ^ 2) := by
    intro x
    simp only [sub_self, zero_smul, zero_add, one_smul]
    rw [← ofReal_integral_eq_lintegral_ofReal (D.intK (by fun_prop)) (ae_of_all _ fun x => by positivity)]
    congr 1
    have : ∀ y, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y => by ring
    simp only [this]
    rw [integral_add (D.intK (by fun_prop)) (D.intK (by fun_prop)),
      integral_sub (D.intK (by fun_prop)) (D.intK (by fun_prop)), integral_const_mul, h0, setIntegral_const,
      measureReal_K, smul_eq_mul]; ring
  simp_rw [inner] at h
  have nn : 0 ≤ ∫ y in D.K, f y ^ 2 := integral_nonneg fun y => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal (D.intK (by fun_prop)) (ae_of_all _ fun x => by positivity),
    ENNReal.ofReal_le_ofReal_iff (by have : 0 ≤ ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
                                     positivity),
    integral_add (D.intK (by fun_prop)) (D.intK (by fun_prop)), integral_mul_const, setIntegral_const,
      measureReal_K, smul_eq_mul] at h
  have h2 : (2 * D.V) * (∫ x in D.K, f x ^ 2) ≤ (2 * D.V) * (2 * D.dia ^ 2 * ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma mu_nonempty : ∃ r, ∃ f : Plane → ℝ, ContDiff ℝ ⊤ f ∧
    (∫ x in D.K, f x) = 0 ∧ 0 < (∫ x in D.K, f x ^ 2) ∧
    r = (∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) / (∫ x in D.K, f x ^ 2) := by
  have hV := D.V_pos
  set m := (∫ x in D.K, (x : Plane) 0) / D.V with hm
  have c0 : Continuous fun x : Plane => x 0 := by fun_prop
  refine ⟨_, fun x => x 0 - m, by fun_prop, ?_, ?_, rfl⟩
  · rw [integral_sub (D.intK c0) (D.intK continuous_const), setIntegral_const, measureReal_K, hm, smul_eq_mul]
    field_simp; ring
  · by_contra hc
    have h0 : ∫ x in D.K, ((x : Plane) 0 - m) ^ 2 = 0 :=
      le_antisymm (not_lt.1 hc) (integral_nonneg fun x => sq_nonneg _)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) (D.intK (by fun_prop))] at h0
    have h1 : ∀ᵐ x : Plane, x ∈ Metric.ball D.c D.r → x 0 = m := by
      have := (ae_restrict_iff' D.measurableSet_K).1 h0
      filter_upwards [this] with x hx hxb
      have := hx (D.ball_sub (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hxb).le))
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    have h2 : ∀ x ∈ Metric.ball D.c D.r, x 0 = m := by
      have h3 := (ae_restrict_iff' measurableSet_ball).2 h1
      intro x hx
      exact Measure.eqOn_open_of_ae_eq (μ := volume) (U := Metric.ball D.c D.r) (f := fun x : Plane => x 0)
        (g := fun _ => m) h3 Metric.isOpen_ball c0.continuousOn continuousOn_const hx
    have hr := D.rpos
    have a := h2 D.c (Metric.mem_ball_self hr)
    have b := h2 (D.c + EuclideanSpace.single 0 (D.r / 2)) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity)]; linarith)
    simp at b; rw [a] at b; linarith

lemma mu_pos : 0 < D.mu := by
  have hd := D.dia_pos
  refine lt_of_lt_of_le (by positivity : 0 < (2 * D.dia ^ 2)⁻¹) (le_csInf D.mu_nonempty ?_)
  rintro r ⟨f, hf, h0, hp, rfl⟩
  rw [le_div_iff₀ hp, inv_mul_le_iff₀ (by positivity)]
  exact D.poincare (hf.of_le le_top) h0

lemma mu_le {f : Plane → ℝ} (hf : ContDiff ℝ ⊤ f) (h0 : ∫ x in D.K, f x = 0) :
    D.mu * ∫ x in D.K, f x ^ 2 ≤ ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := by
  have h1 : 0 ≤ ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  rcases (integral_nonneg fun y => sq_nonneg _ : 0 ≤ ∫ x in D.K, f x ^ 2).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact h1
  · rw [← le_div_iff₀ h]
    refine csInf_le ⟨0, ?_⟩ ⟨f, hf, h0, h, rfl⟩
    rintro r ⟨f, hf, h0, hp, rfl⟩
    exact div_nonneg (integral_nonneg fun y => sq_nonneg _) hp.le

/-- variance form for analytic functions -/
lemma mu_var {f : Plane → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∃ m, D.mu * ∫ x in D.K, (f x - m) ^ 2 ≤ ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := by
  have hV := D.V_pos
  refine ⟨(∫ x in D.K, f x) / D.V, ?_⟩
  have h := D.mu_le (f := fun x => f x - (∫ x in D.K, f x) / D.V) (hf.sub contDiff_const) (by
    rw [integral_sub (D.intK hf.continuous) (D.intK continuous_const), setIntegral_const, measureReal_K,
      smul_eq_mul]
    field_simp; ring)
  simpa only [fderiv_sub_const] using h

/-- crude Nash inequality for smooth functions -/
lemma nash_smooth {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    ∫ x in D.K, f x ^ 2 ≤ 8 * ρ ^ 2 * D.dia ^ 2 * (∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) +
      2 * (ρ ^ 4)⁻¹ * (∫ x in D.K, |f x|) ^ 2 / D.V := by
  have cf := hf.continuous
  have hV := D.V_pos
  have h := D.diff_le hf h0.le h1
  rw [D.En_eq hf, ← ENNReal.ofReal_mul (by positivity)] at h
  set I := ∫ x in D.K, |f x| with hI
  have I0 : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  have inner : ∀ x ∈ D.K, ENNReal.ofReal (f x ^ 2 * D.V / 2 - (ρ ^ 4)⁻¹ * I ^ 2 / D.V) ≤
      ∫⁻ y in D.K, ENNReal.ofReal ((f x - f ((1 - ρ) • x + ρ • y)) ^ 2) := by
    intro x hx
    have cg : Continuous fun y => f ((1 - ρ) • x + ρ • y) := by fun_prop
    set A := ∫ y in D.K, f ((1 - ρ) • x + ρ • y) with hA
    have hA' : |A| ≤ (ρ ^ 2)⁻¹ * I := by
      have e1 : ENNReal.ofReal (∫ y in D.K, |f ((1 - ρ) • x + ρ • y)|) ≤ ENNReal.ofReal ((ρ ^ 2)⁻¹ * I) := by
        rw [ofReal_integral_eq_lintegral_ofReal (D.intK cg.abs) (ae_of_all _ fun x => abs_nonneg _),
          ENNReal.ofReal_mul (by positivity), hI,
          ofReal_integral_eq_lintegral_ofReal (D.intK cf.abs) (ae_of_all _ fun x => abs_nonneg _)]
        calc _ ≤ ∫⁻ y, D.K.indicator (fun z => ENNReal.ofReal |f z|) (ρ • y + (1 - ρ) • x) := by
              rw [← lintegral_indicator D.measurableSet_K]
              refine lintegral_mono fun y => ?_
              by_cases hy : y ∈ D.K
              · have : ρ • y + (1 - ρ) • x ∈ D.K := D.convex_K hy hx h0.le (by linarith) (by ring)
                rw [indicator_of_mem hy, indicator_of_mem this, add_comm]
              · rw [indicator_of_notMem hy]; exact zero_le
          _ = _ := by rw [lintegral_affine _ h0, lintegral_indicator D.measurableSet_K]
      have p0 : 0 ≤ (ρ ^ 2)⁻¹ * I := by positivity
      have e2 := (ENNReal.ofReal_le_ofReal_iff p0).1 e1
      have e3 : ‖A‖ ≤ ∫ y in D.K, ‖f ((1 - ρ) • x + ρ • y)‖ := norm_integral_le_integral_norm _
      simp only [Real.norm_eq_abs] at e3
      exact e3.trans e2
    have A2 : A ^ 2 ≤ (ρ ^ 4)⁻¹ * I ^ 2 := by
      calc A ^ 2 = |A| ^ 2 := (sq_abs A).symm
        _ ≤ ((ρ ^ 2)⁻¹ * I) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, inv_pow, ← pow_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (D.intK (by fun_prop)) (ae_of_all _ fun x => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- expand around the mean
    have e : ∀ y, f x ^ 2 - 2 * f x * f ((1 - ρ) • x + ρ • y) +
        (2 * (A / D.V) * f ((1 - ρ) • x + ρ • y) - (A / D.V) ^ 2) ≤ (f x - f ((1 - ρ) • x + ρ • y)) ^ 2 :=
      fun y => by nlinarith [sq_nonneg (f ((1 - ρ) • x + ρ • y) - A / D.V)]
    have h3 := integral_mono (μ := volume.restrict D.K) (D.intK (by fun_prop)) (D.intK (by fun_prop)) e
    rw [integral_add (D.intK (by fun_prop)) (D.intK (by fun_prop)),
      integral_sub (D.intK (by fun_prop)) (D.intK (by fun_prop)),
      integral_sub (D.intK (by fun_prop)) (D.intK (by fun_prop)), integral_const_mul, integral_const_mul,
      ← hA, setIntegral_const, setIntegral_const, measureReal_K, smul_eq_mul, smul_eq_mul] at h3
    refine le_trans ?_ h3
    have e2 : D.V * f x ^ 2 - 2 * f x * A + (2 * (A / D.V) * A - D.V * (A / D.V) ^ 2) =
        f x ^ 2 * D.V / 2 - A ^ 2 / D.V + (f x * D.V - 2 * A) ^ 2 / (2 * D.V) := by field_simp; ring
    have e3 : 0 ≤ (f x * D.V - 2 * A) ^ 2 / (2 * D.V) := by positivity
    have e4 : A ^ 2 / D.V ≤ (ρ ^ 4)⁻¹ * I ^ 2 / D.V := by gcongr
    linarith
  have h4 : ∫ x in D.K, (f x ^ 2 * D.V / 2 - (ρ ^ 4)⁻¹ * I ^ 2 / D.V) ≤
      4 * ρ ^ 2 * D.dia ^ 2 * D.V * ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := by
    have hE : 0 ≤ ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
    have := (setLIntegral_mono' D.measurableSet_K inner).trans h
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ this)
    exact ofReal_int_le (D.intK (by fun_prop))
  rw [integral_sub (D.intK (by fun_prop)) (D.intK (by fun_prop)), integral_div, integral_mul_const,
    setIntegral_const, measureReal_K, smul_eq_mul, mul_div_cancel₀ _ hV.ne'] at h4
  have h5 : (D.V / 2) * (∫ x in D.K, f x ^ 2) ≤ (D.V / 2) * (8 * ρ ^ 2 * D.dia ^ 2 * (∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) +
      2 * (ρ ^ 4)⁻¹ * I ^ 2 / D.V) := by
    calc _ ≤ 4 * ρ ^ 2 * D.dia ^ 2 * D.V * (∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2) + (ρ ^ 4)⁻¹ * I ^ 2 := by linarith
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_left h5 (by positivity)

lemma sq_add_le (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have : (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by field_simp; ring
  have h : 0 ≤ (ε * a - b) ^ 2 / ε := by positivity
  linarith

lemma sq_approx {f g : Plane → ℝ} (cf : Continuous f) (cg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ D.K, |f x - g x| ≤ ε) :
    ∫ x in D.K, g x ^ 2 ≤ (1 + ε) * (∫ x in D.K, f x ^ 2) + (ε ^ 2 + ε) * D.V := by
  have h1 : ∀ x ∈ D.K, g x ^ 2 ≤ (1 + ε) * f x ^ 2 + (ε ^ 2 + ε) := fun x hx => by
    have h2 := sq_add_le (f x) (g x - f x) hε
    have h3 : (g x - f x) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; gcongr; exact h x hx
    calc g x ^ 2 = (f x + (g x - f x)) ^ 2 := by ring
      _ ≤ _ := h2
      _ ≤ (1 + ε) * f x ^ 2 + (1 + 1 / ε) * ε ^ 2 := by gcongr
      _ = _ := by field_simp
  have := setIntegral_mono_on (D.intK (by fun_prop)) (D.intK (by fun_prop)) D.measurableSet_K h1
  rwa [integral_add (D.intK (by fun_prop)) (D.intK (by fun_prop)), integral_const_mul, setIntegral_const,
    measureReal_K, smul_eq_mul, mul_comm D.V] at this

/-- real energy of a Lipschitz function -/
lemma En_ne_top {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) : D.En g ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((Λ:ℝ) ^ 2) * volume D.K)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.vol_K_lt.ne) ?_
  rw [← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  gcongr; exact norm_fderiv_le_of_lipschitz ℝ hg

lemma approx' {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Plane → ℝ, ContDiff ℝ ⊤ f ∧ (∀ x ∈ D.K, |f x - g x| ≤ ε) ∧
      ∫ x in D.K, ‖fderiv ℝ f x‖ ^ 2 ≤ (D.En g).toReal + ε := by
  obtain ⟨f, hf, h1, h2⟩ := D.approx hg hε
  refine ⟨f, hf, h1, ?_⟩
  rw [D.En_eq (hf.of_le le_top), ← ENNReal.ofReal_toReal (D.En_ne_top hg),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- spectral gap inequality for Lipschitz functions -/
theorem gap_lip {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) (h0 : ∫ x in D.K, g x = 0) :
    D.mu * ∫ x in D.K, g x ^ 2 ≤ (D.En g).toReal := by
  have hμ := D.mu_pos
  have hV := D.V_pos
  have cg := hg.continuous
  have key : ∀ ε > 0, D.mu * ∫ x in D.K, g x ^ 2 ≤
      (1 + ε) * ((D.En g).toReal + ε) + D.mu * ((ε ^ 2 + ε) * D.V) := by
    intro ε hε
    obtain ⟨f, hf, h1, h2⟩ := D.approx' hg hε
    obtain ⟨m, hm⟩ := D.mu_var hf
    have h3 := D.sq_approx (f := fun x => f x - m) (g := fun x => g x - m) (hf.continuous.sub continuous_const)
      (cg.sub continuous_const) hε (fun x hx => by simpa using h1 x hx)
    have h4 : ∫ x in D.K, g x ^ 2 ≤ ∫ x in D.K, (g x - m) ^ 2 := by
      have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := fun y => by ring
      simp only [this]
      rw [integral_add (D.intK (by fun_prop)) (D.intK (by fun_prop)),
        integral_sub (D.intK (by fun_prop)) (D.intK (by fun_prop)), integral_const_mul, h0, setIntegral_const,
        measureReal_K, smul_eq_mul]
      have : 0 ≤ D.V * m ^ 2 := by positivity
      linarith
    calc _ ≤ D.mu * ((1 + ε) * (∫ x in D.K, (f x - m) ^ 2) + (ε ^ 2 + ε) * D.V) := by
          gcongr; exact h4.trans h3
      _ = (1 + ε) * (D.mu * ∫ x in D.K, (f x - m) ^ 2) + D.mu * ((ε ^ 2 + ε) * D.V) := by ring
      _ ≤ _ := by gcongr; exact hm.trans h2
  have lim : Tendsto (fun ε : ℝ => (1 + ε) * ((D.En g).toReal + ε) + D.mu * ((ε ^ 2 + ε) * D.V)) (𝓝[>] 0)
      (𝓝 ((1 + 0) * ((D.En g).toReal + 0) + D.mu * ((0 ^ 2 + 0) * D.V))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto lim (eventually_mem_nhdsWithin.mono key)
  simpa using this

/-- crude Nash inequality for Lipschitz functions -/
theorem nash_lip {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫ x in D.K, g x ^ 2 ≤ 8 * ρ ^ 2 * D.dia ^ 2 * (D.En g).toReal +
      2 * (ρ ^ 4)⁻¹ * (∫ x in D.K, |g x|) ^ 2 / D.V := by
  have hV := D.V_pos
  have cg := hg.continuous
  have key : ∀ ε > 0, ∫ x in D.K, g x ^ 2 ≤
      (1 + ε) * (8 * ρ ^ 2 * D.dia ^ 2 * ((D.En g).toReal + ε) +
      2 * (ρ ^ 4)⁻¹ * ((∫ x in D.K, |g x|) + ε * D.V) ^ 2 / D.V) + (ε ^ 2 + ε) * D.V := by
    intro ε hε
    obtain ⟨f, hf, h1, h2⟩ := D.approx' hg hε
    have cf := hf.continuous
    refine (D.sq_approx cf cg hε h1).trans ?_
    have h3 := D.nash_smooth (hf.of_le le_top) hρ hρ1
    have h4 : ∫ x in D.K, |f x| ≤ (∫ x in D.K, |g x|) + ε * D.V := by
      have := setIntegral_mono_on (D.intK cf.abs) (D.intK (f := fun x => |g x| + ε) (by fun_prop)) D.measurableSet_K
        (fun x hx => by
          have a := h1 x hx
          have b := abs_add_le (f x - g x) (g x)
          rw [sub_add_cancel] at b; linarith)
      rwa [integral_add (D.intK (by fun_prop)) (D.intK (by fun_prop)), setIntegral_const,
        measureReal_K, smul_eq_mul, mul_comm D.V] at this
    have h5 : 0 ≤ ∫ x in D.K, |f x| := integral_nonneg fun x => abs_nonneg _
    refine add_le_add ?_ le_rfl
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by linarith)
    gcongr
  have lim : Tendsto (fun ε : ℝ => (1 + ε) * (8 * ρ ^ 2 * D.dia ^ 2 * ((D.En g).toReal + ε) +
      2 * (ρ ^ 4)⁻¹ * ((∫ x in D.K, |g x|) + ε * D.V) ^ 2 / D.V) + (ε ^ 2 + ε) * D.V) (𝓝[>] 0)
      (𝓝 ((1 + 0) * (8 * ρ ^ 2 * D.dia ^ 2 * ((D.En g).toReal + 0) +
      2 * (ρ ^ 4)⁻¹ * ((∫ x in D.K, |g x|) + 0 * D.V) ^ 2 / D.V) + (0 ^ 2 + 0) * D.V)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto lim (eventually_mem_nhdsWithin.mono key)
  simpa using this

end Dom
end Burdzy

/-! ## Reflected Brownian motion, the Markov property, and a comparison chain -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

abbrev Path := ℝ≥0 → Plane

lemma stop_of_le {s r : ℝ≥0} (h : r ≤ s) (w : Path) : stop s w r = w r := by simp [stop, min_eq_left h]

/-- Markov property in integrated form -/
lemma markov {β : Type*} [MeasurableSpace β] (s : ℝ≥0) {Φ : Path → β} (mΦ : Measurable Φ)
    {H : β × Path → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ ω, H (Φ (stop s (W ω)), shift s (W ω)) ∂PP = ∫⁻ ω, ∫⁻ w, H (Φ (stop s (W ω)), w) ∂nu ∂PP := by
  have m1 : Measurable fun ω => Φ (stop s (W ω)) := mΦ.comp ((measurable_stop s).comp measurable_W)
  have m2 : Measurable fun ω => shift s (W ω) := (measurable_shift s).comp measurable_W
  have ind := (stop_shift_indep s).comp mΦ measurable_id
  have e := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 ind
  have := Measure.isProbabilityMeasure_map (μ := PP) m1.aemeasurable
  calc _ = ∫⁻ q, H q ∂(PP.map fun ω => (Φ (stop s (W ω)), shift s (W ω))) := by
        rw [lintegral_map mH (m1.prodMk m2)]
    _ = ∫⁻ q, H q ∂((PP.map fun ω => Φ (stop s (W ω))).prod nu) := by
        rw [← shift_law s]; exact congrArg (fun μ => ∫⁻ q, H q ∂μ) e
    _ = ∫⁻ b, ∫⁻ w, H (b, w) ∂nu ∂(PP.map fun ω => Φ (stop s (W ω))) := lintegral_prod _ mH.aemeasurable
    _ = _ := by rw [lintegral_map mH.lintegral_prod_right' m1]

namespace Dom
variable (D : Dom)

lemma eul_congr {h : ℝ≥0} {x : Plane} {w w' : Path} (k : ℕ)
    (e : ∀ r ≤ (k:ℝ≥0) * h, w r = w' r) : D.eul h (x, w) k = D.eul h (x, w') k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (k:ℝ≥0) * h ≤ ((k + 1 : ℕ):ℝ≥0) * h := by gcongr; exact Nat.le_succ k
    simp only [eul]
    rw [ih fun r hr => e r (hr.trans hk), e _ le_rfl, e _ hk]

lemma F_congr {t : ℝ≥0} {x : Plane} {w w' : Path} (e : ∀ r ≤ t, w r = w' r) :
    D.F t (x, w) = D.F t (x, w') := by
  unfold F
  congr 1; funext i; congr 1; funext n
  rw [D.eul_congr (n+1) fun r hr => e r (by rwa [mesh_last] at hr)]

lemma F_stop {s t : ℝ≥0} (h : s ≤ t) (x : Plane) (w : Path) : D.F s (x, stop t w) = D.F s (x, w) :=
  D.F_congr fun _ hr => stop_of_le (hr.trans h) w

/-- reflected Brownian motion -/
noncomputable def X (t : ℝ≥0) (x : Plane) (ω : Om) : Plane := D.F t (x, W ω)

lemma measurable_X (t : ℝ≥0) : Measurable fun p : Plane × Om => D.X t p.1 p.2 :=
  (D.measurable_F t).comp (measurable_fst.prodMk (measurable_W.comp measurable_snd))

lemma measurable_X' (t : ℝ≥0) (x : Plane) : Measurable (D.X t x) :=
  (D.measurable_F t).comp (measurable_const.prodMk measurable_W)

variable {D}
lemma X_mem {x : Plane} (hx : x ∈ D.K) (t : ℝ≥0) (ω : Om) : D.X t x ω ∈ D.K := by
  have h := F_mem hx (W_cont ω) (W_zero ω) t
  exact h
lemma X_cont {x : Plane} (hx : x ∈ D.K) (ω : Om) : Continuous fun t => D.X t x ω := by
  have h := F_cont hx (W_cont ω) (W_zero ω)
  exact h
lemma X_zero {x : Plane} (hx : x ∈ D.K) (ω : Om) : D.X 0 x ω = x := by
  have h := F_zero hx (W_cont ω) (W_zero ω)
  exact h
lemma X_contr {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (t : ℝ≥0) (ω : Om) :
    ‖D.X t x ω - D.X t y ω‖ ≤ ‖x - y‖ := by
  have h := F_contr hx hy (W_cont ω) (W_zero ω) t
  exact h
lemma X_add {x : Plane} (hx : x ∈ D.K) (s t : ℝ≥0) (ω : Om) :
    D.X (s + t) x ω = D.F t (D.X s x ω, shift s (W ω)) := by
  have h := F_add hx (W_cont ω) (W_zero ω) s t
  exact h
variable (D)

/-- Markov property of the reflected process, with a functional of the past -/
lemma X_markov {β : Type*} [MeasurableSpace β] {x : Plane} (hx : x ∈ D.K) (s t : ℝ≥0) {Φ : Path → β}
    (mΦ : Measurable Φ) {H : β × Plane → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ ω, H (Φ (stop s (W ω)), D.X (s + t) x ω) ∂PP =
      ∫⁻ ω, ∫⁻ ω', H (Φ (stop s (W ω)), D.X t (D.X s x ω) ω') ∂PP ∂PP := by
  have mF := D.measurable_F
  have h := markov s (Φ := fun w => (Φ w, D.F s (x, w))) (by fun_prop)
    (H := fun q => H (q.1.1, D.F t (q.1.2, q.2))) (by fun_prop)
  simp only [D.F_stop le_rfl] at h
  simp only [X_add hx]
  refine h.trans (lintegral_congr fun ω => ?_)
  unfold nu
  rw [lintegral_map (by fun_prop) measurable_W]; rfl

/-! ### The Metropolis chain -/

open Classical in
/-- one step: move if the new position is in `K`, otherwise stay -/
noncomputable def mst (z ξ : Plane) : Plane := if z + ξ ∈ D.K then z + ξ else z

lemma measurable_mst : Measurable fun p : Plane × Plane => D.mst p.1 p.2 := by
  classical
  exact Measurable.ite ((by fun_prop : Measurable fun p : Plane × Plane => p.1 + p.2) D.measurableSet_K)
    (by fun_prop) (by fun_prop)

lemma mst_comp {α : Type*} [MeasurableSpace α] {f g : α → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => D.mst (f a) (g a)) := by
  have h : Measurable fun a => (f a, g a) := hf.prodMk hg
  have h2 : (fun a => D.mst (f a) (g a)) =
      (fun p : Plane × Plane => D.mst p.1 p.2) ∘ (fun a => (f a, g a)) := by funext a; rfl
  rw [h2]
  apply Measurable.comp
  · exact D.measurable_mst
  · exact h

lemma mst_mem {z : Plane} (hz : z ∈ D.K) (ξ : Plane) : D.mst z ξ ∈ D.K := by
  unfold mst; split_ifs with h; exacts [h, hz]

lemma gam_neg (h : ℝ≥0) : (gam h).map (fun x => -x) = gam h := by
  have h1 : (gam 1).map (fun x => -x) = gam 1 := gam_isom (LinearIsometryEquiv.neg ℝ)
  rcases eq_or_ne h 0 with rfl | hh
  · have : gam 0 = Measure.dirac 0 := by
      unfold gam nu
      rw [Measure.map_map (by fun_prop) measurable_W,
        show (fun w : Path => w 0) ∘ W = fun _ => 0 from funext W_zero, Measure.map_const]; simp
    rw [this, Measure.map_dirac' (by fun_prop), neg_zero]
  · rw [gam_scale h hh]
    conv_rhs => rw [← h1]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp

/-- the uniform measure on `K` is invariant for the Metropolis step -/
lemma mst_inv (h : ℝ≥0) {G : Plane → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z in D.K, ∫⁻ ξ, G (D.mst z ξ) ∂(gam h) = ∫⁻ z in D.K, G z := by
  have mm := D.measurable_mst
  have mK := D.measurableSet_K
  have mI : Measurable (D.K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator mK
  have mJ : Measurable (D.Kᶜ.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator mK.compl
  have split : ∀ z ξ, G (D.mst z ξ) = D.K.indicator G (z + ξ) + G z * D.Kᶜ.indicator 1 (z + ξ) := by
    intro z ξ
    unfold mst
    by_cases h : z + ξ ∈ D.K
    · simp [h]
    · simp [h]
  have mKG : Measurable (D.K.indicator G) := mG.indicator mK
  have e1 : ∀ ξ, ∫⁻ z in D.K, D.K.indicator G (z + ξ) = ∫⁻ z in D.K, G z * D.K.indicator 1 (z + -ξ) := by
    intro ξ
    rw [← lintegral_indicator mK, ← lintegral_indicator mK,
      ← lintegral_add_right_eq_self (μ := volume) (fun z => D.K.indicator (fun z => G z * D.K.indicator 1 (z + -ξ)) z) ξ]
    refine lintegral_congr fun z => ?_
    by_cases h1 : z ∈ D.K <;> by_cases h2 : z + ξ ∈ D.K <;> simp [h1, h2]
  calc _ = ∫⁻ z in D.K, ∫⁻ ξ, (D.K.indicator G (z + ξ) + G z * D.Kᶜ.indicator 1 (z + ξ)) ∂(gam h) := by simp only [split]
    _ = (∫⁻ z in D.K, ∫⁻ ξ, D.K.indicator G (z + ξ) ∂(gam h)) +
        ∫⁻ z in D.K, ∫⁻ ξ, G z * D.Kᶜ.indicator 1 (z + ξ) ∂(gam h) := by
        rw [← lintegral_add_left (Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => D.K.indicator G (p.1 + p.2)) (by fun_prop))]
        refine lintegral_congr fun z => ?_
        rw [lintegral_add_left (by fun_prop)]
    _ = (∫⁻ z in D.K, ∫⁻ ξ, G z * D.K.indicator 1 (z + ξ) ∂(gam h)) +
        ∫⁻ z in D.K, ∫⁻ ξ, G z * D.Kᶜ.indicator 1 (z + ξ) ∂(gam h) := by
        congr 1
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        simp_rw [e1]
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        refine lintegral_congr fun z => ?_
        conv_rhs => rw [← gam_neg h]
        rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
        rw [← lintegral_add_left (Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => G p.1 * D.K.indicator 1 (p.1 + p.2)) (by fun_prop))]
        refine lintegral_congr fun z => ?_
        rw [← lintegral_add_left (by fun_prop)]
        have : ∀ ξ, G z * D.K.indicator 1 (z + ξ) + G z * D.Kᶜ.indicator 1 (z + ξ) = G z := by
          intro ξ
          by_cases h : z + ξ ∈ D.K <;> simp [h]
        simp [this]

/-- the chain driven by the increments of the path -/
noncomputable def chn (h : ℝ≥0) (p : Plane × Path) : ℕ → Plane
  | 0 => p.1
  | k + 1 => D.mst (chn h p k) (p.2 (((k + 1 : ℕ):ℝ≥0) * h) - p.2 ((k:ℝ≥0) * h))

lemma measurable_chn (h : ℝ≥0) (k : ℕ) : Measurable (fun p => D.chn h p k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    simp only [chn]
    have a : Measurable fun p : Plane × Path =>
        p.2 (((k + 1 : ℕ):ℝ≥0) * h) - p.2 ((k:ℝ≥0) * h) := by fun_prop
    exact D.mst_comp ih a

lemma chn_mem {h : ℝ≥0} {p : Plane × Path} (hp : p.1 ∈ D.K) (k : ℕ) : D.chn h p k ∈ D.K := by
  induction k with
  | zero => exact hp
  | succ k ih => exact D.mst_mem ih _

lemma chn_congr {h : ℝ≥0} {x : Plane} {w w' : Path} (k : ℕ)
    (e : ∀ r ≤ (k:ℝ≥0) * h, w r = w' r) : D.chn h (x, w) k = D.chn h (x, w') k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (k:ℝ≥0) * h ≤ ((k + 1 : ℕ):ℝ≥0) * h := by gcongr; exact Nat.le_succ k
    simp only [chn]
    rw [ih fun r hr => e r (hr.trans hk), e _ le_rfl, e _ hk]

lemma chn_stop {h t : ℝ≥0} (k : ℕ) (hk : (k:ℝ≥0) * h ≤ t) (x : Plane) (w : Path) :
    D.chn h (x, stop t w) k = D.chn h (x, w) k :=
  D.chn_congr k fun _ hr => stop_of_le (hr.trans hk) w

/-- the chain step in terms of the shifted path -/
lemma chn_succ (h : ℝ≥0) (k : ℕ) (x : Plane) (w : Path) :
    D.chn h (x, w) (k+1) = D.mst (D.chn h (x, w) k) (shift ((k:ℝ≥0) * h) w h) := by
  simp only [chn, shift]; congr 3; push_cast; ring

/-- the chain started from the uniform measure stays uniform -/
lemma chn_inv (h : ℝ≥0) (k : ℕ) {G : Plane → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ x in D.K, ∫⁻ ω, G (D.chn h (x, W ω) k) ∂PP = ∫⁻ x in D.K, G x := by
  have mc := D.measurable_chn h
  have mm := D.measurable_mst
  induction k generalizing G with
  | zero => simp [chn]
  | succ k ih =>
    have mG' : Measurable fun z => ∫⁻ ξ, G (D.mst z ξ) ∂(gam h) :=
      Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => G (D.mst p.1 p.2)) (by fun_prop)
    rw [← D.mst_inv h mG, ← ih mG']
    refine lintegral_congr fun x => ?_
    simp only [chn_succ]
    have := markov ((k:ℝ≥0) * h) (Φ := fun w => D.chn h (x, w) k) (by have := mc k; fun_prop)
      (H := fun q => G (D.mst q.1 (q.2 h))) (by fun_prop)
    simp only [D.chn_stop k le_rfl] at this
    rw [this]
    refine lintegral_congr fun ω => ?_
    unfold gam
    rw [lintegral_map (by fun_prop) (by fun_prop)]

end Dom
end Burdzy

/-! ## The drift caused by rejected steps -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

lemma gam_zero : gam 0 = Measure.dirac 0 := by
  unfold gam nu
  rw [Measure.map_map (by fun_prop) measurable_W,
    show (fun w : Path => w 0) ∘ W = fun _ => 0 from funext W_zero, Measure.map_const]; simp

lemma gam_isom' (h : ℝ≥0) (A : Plane ≃ₗᵢ[ℝ] Plane) : (gam h).map A = gam h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [gam_zero, Measure.map_dirac' (by fun_prop), map_zero]
  · rw [gam_scale h hh]
    conv_rhs => rw [← gam_isom A]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp

/-- moments -/
noncomputable def mom (p : ℕ) : ℝ := ∫ x, ‖x‖ ^ p ∂(gam 1)
lemma mom_nonneg (p : ℕ) : 0 ≤ mom p := integral_nonneg fun x => by positivity

lemma gam_int (p : ℕ) (hp : p ≠ 0) (h : ℝ≥0) :
    Integrable (fun x => ‖x‖ ^ p) (gam h) ∧ ∫ x, ‖x‖ ^ p ∂(gam h) = √(h:ℝ) ^ p * mom p := by
  have i1 : Integrable (fun x : Plane => ‖x‖ ^ p) (gam 1) := by
    simpa using (gam_memLp p (by simp)).integrable_norm_pow hp
  rcases eq_or_ne h 0 with rfl | hh
  · rw [gam_zero]; simp [hp]
    exact integrable_dirac (by simp)
  · have e : ∀ x : Plane, ‖√(h:ℝ) • x‖ ^ p = √(h:ℝ) ^ p * ‖x‖ ^ p := fun x => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [gam_scale h hh]
    constructor
    · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def, e]; exact i1.const_mul _
    · rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [e]; rw [integral_const_mul]; rfl

namespace Dom
variable (D : Dom)

/-- the rejection indicator -/
noncomputable def rej (z ξ : Plane) : ℝ := D.Kᶜ.indicator 1 (z + ξ)

lemma rej_eq (z ξ : Plane) : (z + ξ ∈ D.K ∧ D.rej z ξ = 0) ∨ (z + ξ ∉ D.K ∧ D.rej z ξ = 1) := by
  unfold rej
  by_cases h : z + ξ ∈ D.K
  · left; simp [h]
  · right; simp [h]

lemma rej_01 (z ξ : Plane) : 0 ≤ D.rej z ξ ∧ D.rej z ξ ≤ 1 := by
  rcases D.rej_eq z ξ with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num

lemma measurable_rej : Measurable fun p : Plane × Plane => D.rej p.1 p.2 :=
  (measurable_one.indicator D.measurableSet_K.compl).comp (by fun_prop)

lemma measurable_rej' (z : Plane) : Measurable fun ξ => D.rej z ξ := by
  unfold rej
  exact (measurable_one.indicator D.measurableSet_K.compl).comp (by fun_prop)

/-- the set of dangerous moves -/
def dang (δ : ℝ) (ξ : Plane) : Set Plane :=
  {z | z ∈ D.K ∧ z + ξ ∉ D.K ∧ Metric.infDist (z + ξ) D.K ≤ 2 * ‖ξ‖ ^ 2 / δ}

/-- pointwise majorant of the drift caused by rejections -/
noncomputable def gd (δ : ℝ) (z ξ : Plane) : ℝ :=
  δ * ‖ξ‖ * D.rej z ξ + D.dia * ‖ξ‖ * (D.dang δ ξ).indicator 1 z

lemma gd_nonneg {δ : ℝ} (hδ : 0 < δ) (z ξ : Plane) : 0 ≤ D.gd δ z ξ := by
  have h1 := (D.rej_01 z ξ).1
  have h2 : 0 ≤ (D.dang δ ξ).indicator (1 : Plane → ℝ) z := indicator_nonneg (fun _ _ => zero_le_one) _
  have h3 := D.dia_pos
  unfold gd; positivity

lemma gd_le {δ : ℝ} (hδ : 0 < δ) (z ξ : Plane) : D.gd δ z ξ ≤ (δ + D.dia) * ‖ξ‖ := by
  have h1 := (D.rej_01 z ξ).2
  have h2 : (D.dang δ ξ).indicator (1 : Plane → ℝ) z ≤ 1 := by
    by_cases h : z ∈ D.dang δ ξ <;> simp [h]
  have h3 := D.dia_pos
  unfold gd
  calc _ ≤ δ * ‖ξ‖ * 1 + D.dia * ‖ξ‖ * 1 := by gcongr
    _ = _ := by ring

lemma measurableSet_dang (δ : ℝ) : MeasurableSet {p : Plane × Plane | p.1 ∈ D.dang δ p.2} := by
  have m : Measurable fun p : Plane × Plane => p.1 + p.2 := by fun_prop
  have m2 : Measurable fun p : Plane × Plane => Metric.infDist (p.1 + p.2) D.K :=
    (Metric.continuous_infDist_pt _).measurable.comp m
  exact (measurable_fst D.measurableSet_K).inter ((m D.measurableSet_K.compl).inter
    (measurableSet_le m2 (by fun_prop)))

lemma measurable_gd (δ : ℝ) : Measurable fun p : Plane × Plane => D.gd δ p.1 p.2 := by
  have h1 := D.measurable_rej
  have h2 : Measurable fun p : Plane × Plane => (D.dang δ p.2).indicator (1 : Plane → ℝ) p.1 :=
    (measurable_const (a := (1:ℝ))).indicator (D.measurableSet_dang δ)
  unfold gd; fun_prop

lemma measurable_gd' (δ : ℝ) (z : Plane) : Measurable fun ξ => D.gd δ z ξ :=
  Measurable.of_uncurry_left (f := fun z ξ => D.gd δ z ξ) (D.measurable_gd δ)

/-- reflections and convexity: a rejected move whose mirror image is accepted lands close to `K` -/
lemma mirror {z y ξ ξ' : Plane} (hz : z ∈ D.K) (hy : y ∈ D.K) {δ : ℝ} (hδ : 0 < δ) (hd : δ < ‖y - z‖)
    (hξ' : ξ' = ξ - (2 * (⟪y - z, ξ⟫ / ‖y - z‖ ^ 2)) • (y - z)) (hp : 0 < ⟪y - z, ξ⟫)
    (h1 : z + ξ ∉ D.K) (h2 : z + ξ' ∈ D.K) : z ∈ D.dang δ ξ := by
  refine ⟨hz, h1, ?_⟩
  have ha : 0 < ‖y - z‖ := hδ.trans hd
  set c := ⟪y - z, ξ⟫ / ‖y - z‖ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hcb : c ≤ ‖ξ‖ / δ := by
    rw [hc, div_le_div_iff₀ (by positivity) hδ]
    have := real_inner_le_norm (y - z) ξ
    calc _ ≤ ‖y - z‖ * ‖ξ‖ * ‖y - z‖ := by gcongr
      _ = _ := by ring
  have hmem : z + (1 + 2 * c)⁻¹ • ξ ∈ D.K := by
    have := D.convex_K h2 hy (a := (1 + 2 * c)⁻¹) (b := 2 * c * (1 + 2 * c)⁻¹) (by positivity)
      (by positivity) (by field_simp)
    convert this using 1
    have e : 2 * c * (1 + 2 * c)⁻¹ = 1 - (1 + 2 * c)⁻¹ := by field_simp; ring
    have e2 : (1 + 2 * c)⁻¹ * (2 * c) = 1 - (1 + 2 * c)⁻¹ := by rw [← e]; ring
    rw [hξ']
    calc _ = z + (1 + 2 * c)⁻¹ • ξ + ((1 - (1 + 2 * c)⁻¹) - (1 + 2 * c)⁻¹ * (2 * c)) • (y - z) := by
          rw [e2, sub_self, zero_smul, add_zero]
      _ = _ := by rw [e]; module
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have e : z + ξ - (z + (1 + 2 * c)⁻¹ • ξ) = (1 - (1 + 2 * c)⁻¹) • ξ := by module
  rw [dist_eq_norm, e, norm_smul]
  have h3 : 1 - (1 + 2 * c)⁻¹ = 2 * c / (1 + 2 * c) := by field_simp; ring
  have h4 : 2 * c / (1 + 2 * c) ≤ 2 * c := div_le_self (by positivity) (by linarith)
  rw [h3, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 2 * c * ‖ξ‖ := by gcongr
    _ ≤ 2 * (‖ξ‖ / δ) * ‖ξ‖ := by gcongr
    _ = _ := by ring

/-- the drift caused by rejections almost points inwards -/
lemma drift {z y : Plane} (hz : z ∈ D.K) (hy : y ∈ D.K) {δ : ℝ} (hδ : 0 < δ) (h : ℝ≥0) :
    ∫ ξ, ⟪y - z, ξ⟫ * D.rej z ξ ∂(gam h) ≤ ∫ ξ, D.gd δ z ξ ∂(gam h) := by
  have hd := D.dia_pos
  have hdy := D.le_dia hy hz
  have iN : Integrable (fun ξ : Plane => ‖ξ‖) (gam h) := by simpa using (gam_int 1 one_ne_zero h).1
  have mr := D.measurable_rej' z
  have mg := D.measurable_gd' δ z
  have ig : Integrable (fun ξ => D.gd δ z ξ) (gam h) := (iN.const_mul (δ + D.dia)).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (D.gd_nonneg hδ _ _)]; exact D.gd_le hδ _ _)
  have dom : ∀ {g : Plane → ℝ}, Measurable g → (∀ ξ, |g ξ| ≤ D.dia * ‖ξ‖) → Integrable g (gam h) := fun mg hb =>
    (iN.const_mul D.dia).mono' mg.aestronglyMeasurable (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hb ξ)
  have inb : ∀ ξ, |⟪y - z, ξ⟫| ≤ D.dia * ‖ξ‖ := fun ξ =>
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have rb : ∀ (a : ℝ) (ξ ξ' : Plane), |a| ≤ D.dia * ‖ξ‖ → |a * D.rej z ξ'| ≤ D.dia * ‖ξ‖ := fun a ξ ξ' ha => by
    rw [abs_mul, abs_of_nonneg (D.rej_01 z ξ').1]
    calc _ ≤ |a| * 1 := by gcongr; exact (D.rej_01 z ξ').2
      _ ≤ _ := by rwa [mul_one]
  rcases le_or_gt ‖y - z‖ δ with hs | hs
  · refine integral_mono (dom (by fun_prop) fun ξ => rb _ ξ ξ (inb ξ)) ig fun ξ => ?_
    have h1 := (D.rej_01 z ξ).1
    have h2 : 0 ≤ (D.dang δ ξ).indicator (1 : Plane → ℝ) z := indicator_nonneg (fun _ _ => zero_le_one) _
    have h3 : ⟪y - z, ξ⟫ ≤ δ * ‖ξ‖ := (real_inner_le_norm _ _).trans (by gcongr)
    simp only [gd]
    have : 0 ≤ D.dia * ‖ξ‖ * (D.dang δ ξ).indicator (1 : Plane → ℝ) z := by positivity
    nlinarith
  · set a := y - z with ha
    have ha0 : 0 < ‖a‖ := hδ.trans hs
    set σ : Plane ≃ₗᵢ[ℝ] Plane := (Submodule.span ℝ {a})ᗮ.reflection with hσ
    have hσe : ∀ ξ, σ ξ = ξ - (2 * (⟪a, ξ⟫ / ‖a‖ ^ 2)) • a := fun ξ => by
      rw [hσ, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id]; module
    have hσi : ∀ ξ, ⟪a, σ ξ⟫ = -⟪a, ξ⟫ := fun ξ => by
      rw [hσe, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring
    set p : Plane → ℝ := fun ξ => max ⟪a, ξ⟫ 0 with hp
    have mp : Measurable p := by fun_prop
    have pb : ∀ ξ, |p ξ| ≤ D.dia * ‖ξ‖ := fun ξ => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (inb ξ)) (by positivity)
    have e1 : ∀ ξ, ⟪a, ξ⟫ * D.rej z ξ = p ξ * D.rej z ξ - p (σ ξ) * D.rej z ξ := fun ξ => by
      simp only [hp, hσi]
      rcases le_total 0 ⟪a, ξ⟫ with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have i1 : Integrable (fun ξ => p ξ * D.rej z ξ) (gam h) := dom (by fun_prop) fun ξ => rb _ ξ ξ (pb ξ)
    have i2 : Integrable (fun ξ => p (σ ξ) * D.rej z ξ) (gam h) := dom (by fun_prop) fun ξ =>
      rb _ ξ ξ (by simpa using pb (σ ξ))
    have i3 : Integrable (fun ξ => p ξ * D.rej z (σ ξ)) (gam h) := dom (by fun_prop) fun ξ => rb _ ξ (σ ξ) (pb ξ)
    have hσσ : ∀ ξ, σ (σ ξ) = ξ := fun ξ => Submodule.reflection_reflection _ ξ
    have e2 : ∫ ξ, p (σ ξ) * D.rej z ξ ∂(gam h) = ∫ ξ, p ξ * D.rej z (σ ξ) ∂(gam h) := by
      conv_rhs => rw [← gam_isom' h σ]
      rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
      simp only [hσσ]
    simp only [e1]
    rw [integral_sub i1 i2, e2, ← integral_sub i1 i3]
    refine integral_mono (i1.sub i3) ig fun ξ => ?_
    have g0 := D.gd_nonneg hδ z ξ
    have p0 : 0 ≤ p ξ := le_max_right _ _
    simp only
    rcases D.rej_eq z ξ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases D.rej_eq z (σ ξ) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1', h2']
    · simpa
    · linarith
    · rcases le_or_gt ⟪a, ξ⟫ 0 with h3 | h3
      · have : p ξ = 0 := max_eq_right h3
        rw [this]; simpa
      · have h4 := D.mirror hz hy hδ hs (hσe ξ) h3 h1 h2
        have h5 : p ξ ≤ D.dia * ‖ξ‖ := (le_abs_self _).trans (pb ξ)
        simp only [gd, h1', indicator_of_mem h4, Pi.one_apply]
        have : 0 ≤ δ * ‖ξ‖ := by positivity
        linarith
    · linarith

/-- constant in the thin layer estimates -/
noncomputable def lay : ℝ := 3 * D.V / D.r
lemma lay_nonneg : 0 ≤ D.lay := by have := D.V_pos; have := D.rpos; unfold lay; positivity

/-- one-step error -/
noncomputable def err (δ : ℝ) (z ξ : Plane) : ℝ := 2 * D.gd δ z ξ + ‖ξ‖ ^ 2 * D.rej z ξ

lemma measurable_err (δ : ℝ) : Measurable fun p : Plane × Plane => D.err δ p.1 p.2 := by
  have h1 := D.measurable_rej
  have h2 := D.measurable_gd δ
  unfold err; fun_prop

lemma err_nonneg {δ : ℝ} (hδ : 0 < δ) (z ξ : Plane) : 0 ≤ D.err δ z ξ := by
  have h1 := (D.rej_01 z ξ).1
  have h2 := D.gd_nonneg hδ z ξ
  unfold err; positivity

lemma err_avg {δ : ℝ} (hδ : 0 < δ) (h : ℝ≥0) :
    ∫⁻ z in D.K, ∫⁻ ξ, ENNReal.ofReal (D.err δ z ξ) ∂(gam h) ≤
      ENNReal.ofReal (2 * δ * D.lay * mom 2 * h + (4 * D.dia / δ + 1) * D.lay * mom 3 * (√(h:ℝ) * h)) := by
  have hL := D.lay_nonneg
  have hd := D.dia_pos
  have me := D.measurable_err δ
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  have inner : ∀ ξ, ∫⁻ z in D.K, ENNReal.ofReal (D.err δ z ξ) ≤
      ENNReal.ofReal (2 * δ * D.lay * ‖ξ‖ ^ 2 + (4 * D.dia / δ + 1) * D.lay * ‖ξ‖ ^ 3) := by
    intro ξ
    set S1 : Set Plane := {z | z ∈ D.K ∧ z + ξ ∉ D.K}
    have mS1 : MeasurableSet S1 :=
      D.measurableSet_K.inter ((by fun_prop : Measurable fun x : Plane => x + ξ) D.measurableSet_K.compl)
    have mS2 : MeasurableSet (D.dang δ ξ) :=
      (measurable_prodMk_right (y := ξ)) (D.measurableSet_dang δ)
    have pt : ∀ z ∈ D.K, ENNReal.ofReal (D.err δ z ξ) ≤
        S1.indicator (fun _ => ENNReal.ofReal (2 * δ * ‖ξ‖ + ‖ξ‖ ^ 2)) z +
        (D.dang δ ξ).indicator (fun _ => ENNReal.ofReal (2 * D.dia * ‖ξ‖)) z := by
      intro z hz
      by_cases h1 : z + ξ ∈ D.K
      · have : z ∉ D.dang δ ξ := fun h => h.2.1 h1
        have h0 : D.rej z ξ = 0 := by simp [rej, h1]
        have : D.err δ z ξ = 0 := by simp [err, gd, h0, this]
        rw [this]; simp
      · have h0 : D.rej z ξ = 1 := by simp [rej, h1]
        rw [indicator_of_mem (s := S1) ⟨hz, h1⟩]
        by_cases h2 : z ∈ D.dang δ ξ
        · rw [indicator_of_mem h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp [err, gd, h0, h2]; ring
        · rw [indicator_of_notMem h2, add_zero]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp [err, gd, h0, h2]; ring
    calc _ ≤ ∫⁻ z in D.K, (S1.indicator (fun _ => ENNReal.ofReal (2 * δ * ‖ξ‖ + ‖ξ‖ ^ 2)) z +
        (D.dang δ ξ).indicator (fun _ => ENNReal.ofReal (2 * D.dia * ‖ξ‖)) z) := setLIntegral_mono' D.measurableSet_K pt
      _ ≤ ∫⁻ z, (S1.indicator (fun _ => ENNReal.ofReal (2 * δ * ‖ξ‖ + ‖ξ‖ ^ 2)) z +
        (D.dang δ ξ).indicator (fun _ => ENNReal.ofReal (2 * D.dia * ‖ξ‖)) z) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (2 * δ * ‖ξ‖ + ‖ξ‖ ^ 2) * volume S1 + ENNReal.ofReal (2 * D.dia * ‖ξ‖) * volume (D.dang δ ξ) := by
          rw [lintegral_add_left (measurable_const.indicator mS1), lintegral_indicator_const mS1,
            lintegral_indicator_const mS2]
      _ ≤ ENNReal.ofReal (2 * δ * ‖ξ‖ + ‖ξ‖ ^ 2) * ENNReal.ofReal (D.lay * ‖ξ‖) +
          ENNReal.ofReal (2 * D.dia * ‖ξ‖) * ENNReal.ofReal (D.lay * (2 * ‖ξ‖ ^ 2 / δ)) := by
          gcongr
          · exact D.shell' ξ
          · exact D.shell ξ (by positivity)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine (lintegral_mono inner).trans ?_
  obtain ⟨i2, e2⟩ := gam_int 2 two_ne_zero h
  obtain ⟨i3, e3⟩ := gam_int 3 three_ne_zero h
  have j2 : Integrable (fun ξ : Plane => 2 * δ * D.lay * ‖ξ‖ ^ 2) (gam h) := i2.const_mul _
  have j3 : Integrable (fun ξ : Plane => (4 * D.dia / δ + 1) * D.lay * ‖ξ‖ ^ 3) (gam h) := i3.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal (by exact j2.add j3)
    (ae_of_all _ fun ξ => by positivity), integral_add j2 j3, integral_const_mul,
    integral_const_mul, e2, e3]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : √(h:ℝ) ^ 2 = h := Real.sq_sqrt (by positivity)
  rw [show √(h:ℝ) ^ 3 = √(h:ℝ) * √(h:ℝ) ^ 2 by ring, this]; ring

end Dom
end Burdzy

/-! ## Pathwise comparison of the flow and the chain -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-- pairs of nearby times up to `t` -/
def nearS (H t : ℝ≥0) : Set (ℝ≥0 × ℝ≥0) := {q | q.1 ≤ t ∧ q.2 ≤ t ∧ dist q.1 q.2 ≤ H}

lemma exists_nearT (H t : ℝ≥0) : ∃ T ⊆ nearS H t, T.Countable ∧ nearS H t ⊆ closure T := by
  obtain ⟨T, hT, hc, hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (nearS H t)).exists_countable_dense_subset
  exact ⟨T, hT, hc, hd⟩

noncomputable def nearT (H t : ℝ≥0) : Set (ℝ≥0 × ℝ≥0) := (exists_nearT H t).choose
lemma nearT_sub (H t : ℝ≥0) : nearT H t ⊆ nearS H t := (exists_nearT H t).choose_spec.1
lemma nearT_countable (H t : ℝ≥0) : (nearT H t).Countable := (exists_nearT H t).choose_spec.2.1
lemma nearT_dense (H t : ℝ≥0) : nearS H t ⊆ closure (nearT H t) := (exists_nearT H t).choose_spec.2.2

namespace Dom
variable (D : Dom)

/-- the modulus of continuity up to time `t` is under control -/
def tame (H t : ℝ≥0) : Set (Plane × Path) :=
  ⋂ q ∈ nearT H t, {p | ‖D.F q.1 p - D.F q.2 p‖ ≤ D.r / 2 ∧ ‖p.2 q.1 - p.2 q.2‖ ≤ 1}

lemma measurableSet_tame (H t : ℝ≥0) : MeasurableSet (D.tame H t) := by
  refine MeasurableSet.biInter (nearT_countable H t) fun q _ => ?_
  have m1 := D.measurable_F q.1
  have m2 := D.measurable_F q.2
  have m3 : Measurable fun p : Plane × Path => p.2 q.1 := by fun_prop
  have m4 : Measurable fun p : Plane × Path => p.2 q.2 := by fun_prop
  exact (measurableSet_le (m1.sub m2).norm measurable_const).inter
    (measurableSet_le (m3.sub m4).norm measurable_const)

variable {D}

lemma tame_iff {H t : ℝ≥0} {x : Plane} (hx : x ∈ D.K) {w : Path} (cw : Continuous w) (hw : w 0 = 0) :
    (x, w) ∈ D.tame H t ↔ ∀ q ∈ nearS H t,
      ‖D.F q.1 (x, w) - D.F q.2 (x, w)‖ ≤ D.r / 2 ∧ ‖w q.1 - w q.2‖ ≤ 1 := by
  have cF := F_cont hx cw hw
  constructor
  · intro h q hq
    have hcl : IsClosed {q : ℝ≥0 × ℝ≥0 | ‖D.F q.1 (x, w) - D.F q.2 (x, w)‖ ≤ D.r / 2 ∧ ‖w q.1 - w q.2‖ ≤ 1} :=
      (isClosed_le ((cF.comp continuous_fst).sub (cF.comp continuous_snd)).norm continuous_const).inter
        (isClosed_le ((cw.comp continuous_fst).sub (cw.comp continuous_snd)).norm continuous_const)
    refine (closure_minimal (fun q hq => ?_) hcl) (nearT_dense H t hq)
    simp only [tame, mem_iInter] at h
    exact h q hq
  · intro h
    simp only [tame, mem_iInter]
    exact fun q hq => h q (nearT_sub H t hq)

lemma tame_mono {H s t : ℝ≥0} (hst : s ≤ t) {x : Plane} (hx : x ∈ D.K) {w : Path} (cw : Continuous w)
    (hw : w 0 = 0) (h : (x, w) ∈ D.tame H t) : (x, w) ∈ D.tame H s := by
  rw [tame_iff hx cw hw] at h ⊢
  exact fun q hq => h q ⟨hq.1.trans hst, hq.2.1.trans hst, hq.2.2⟩

lemma tame_stop {H s t : ℝ≥0} (hst : s ≤ t) (x : Plane) (w : Path) :
    (x, stop t w) ∈ D.tame H s ↔ (x, w) ∈ D.tame H s := by
  simp only [tame, mem_iInter]
  refine forall₂_congr fun q hq => ?_
  have hq := nearT_sub H s hq
  simp only [mem_ofPred_eq]
  rw [D.F_stop (hq.1.trans hst), D.F_stop (hq.2.1.trans hst), stop_of_le (hq.1.trans hst),
    stop_of_le (hq.2.1.trans hst)]

/-- eventually every path is tame -/
lemma tame_eventually {x : Plane} (hx : x ∈ D.K) {w : Path} (cw : Continuous w) (hw : w 0 = 0) (t : ℝ≥0) :
    ∃ N : ℕ, ∀ n ≥ N, (x, w) ∈ D.tame (1 / (n + 1)) t := by
  have hr := D.rpos
  have key : ∀ {g : Path}, Continuous g → ∀ ε > 0, ∃ δ > 0, ∀ s ≤ t, ∀ s' ≤ t, dist s s' ≤ δ → ‖g s - g s'‖ ≤ ε := by
    intro g cg ε hε
    have hu := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous cg.continuousOn
    rw [Metric.uniformContinuousOn_iff_le] at hu
    obtain ⟨δ, hδ, h⟩ := hu ε hε
    exact ⟨δ, hδ, fun s hs s' hs' hd => by rw [← dist_eq_norm]; exact h s ⟨zero_le, hs⟩ s' ⟨zero_le, hs'⟩ hd⟩
  obtain ⟨δ₁, h₁, k₁⟩ := key (F_cont hx cw hw) (D.r / 2) (by positivity)
  obtain ⟨δ₂, h₂, k₂⟩ := key cw 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min h₁ h₂)
  refine ⟨N, fun n hn => (tame_iff hx cw hw).2 fun q hq => ?_⟩
  have h3 : dist q.1 q.2 ≤ min δ₁ δ₂ := by
    refine hq.2.2.trans (le_trans ?_ hN.le)
    push_cast
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    gcongr
  exact ⟨k₁ _ hq.1 _ hq.2.1 (h3.trans (min_le_left _ _)), k₂ _ hq.1 _ hq.2.1 (h3.trans (min_le_right _ _))⟩

/-- bound for the total push on a short interval -/
lemma Sol.push_le {T x w X L} (S : D.Sol T x w X L) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (h1 : ∀ r, s ≤ r → r ≤ t → ‖X t - X r‖ ≤ D.r / 2) (h2 : ‖w t - w s‖ ≤ 1) :
    ∑ i, (L t i - L s i) ≤ 2 / D.r * (D.dia * (D.dia + 1)) := by
  have hr := D.rpos
  have hd := D.dia_pos
  set Λ := ∑ i, (L t i - L s i) with hΛ
  have k : ∀ i, (L t i - L s i) * (D.r / 2) ≤ (L t i - L s i) * ⟪D.n i, D.c - X t⟫ := by
    intro i
    have h0 : 0 ≤ L t i - L s i := sub_nonneg.2 (S.mono i hst)
    by_cases h : ∀ r, s ≤ r → r ≤ t → 0 < D.u i (X r)
    · rw [S.flat i s t hst htT h]; simp
    · push Not at h
      obtain ⟨r, hr, hr', hu⟩ := h
      refine mul_le_mul_of_nonneg_left ?_ h0
      have a := D.u_lip i (X t) (X r)
      have b := D.ball i
      rw [← D.u_sub]
      have : D.r ≤ D.u i D.c := by simp only [u]; linarith
      linarith [h1 r hr hr']
  have k2 : Λ * (D.r / 2) ≤ ⟪D.c - X t, ∑ i, (L t i - L s i) • D.n i⟫ := by
    rw [inner_sum, hΛ, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_smul_right, real_inner_comm]; exact k i
  have e : ∑ i, (L t i - L s i) • D.n i = (X t - X s) - (w t - w s) := by rw [S.sub_eq s t]; abel
  have k3 : ⟪D.c - X t, ∑ i, (L t i - L s i) • D.n i⟫ ≤ D.dia * (D.dia + 1) := by
    refine (real_inner_le_norm _ _).trans ?_
    have a1 := D.le_dia D.c_mem (S.mem t htT)
    have a2 : ‖∑ i, (L t i - L s i) • D.n i‖ ≤ D.dia + 1 := by
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (D.le_dia (S.mem t htT) (S.mem s (hst.trans htT))) h2)
    gcongr
  have : Λ * (D.r / 2) ≤ D.dia * (D.dia + 1) := k2.trans k3
  calc Λ = 2 / D.r * (Λ * (D.r / 2)) := by field_simp
    _ ≤ _ := by gcongr

variable (D) in
noncomputable def pushC : ℝ := 2 / D.r * (D.dia * (D.dia + 1))

lemma pushC_nonneg : 0 ≤ D.pushC := by have := D.rpos; have := D.dia_pos; unfold pushC; positivity

lemma push_total {H t : ℝ≥0} (N : ℕ) (hN : t ≤ N * H) {x : Plane} (hx : x ∈ D.K) {w : Path}
    (cw : Continuous w) (hw : w 0 = 0) (ht : (x, w) ∈ D.tame H t) {L : ℝ≥0 → Fin 3 → ℝ}
    (S : ∀ T, D.Sol T x w (fun t => D.F t (x, w)) L) : ∑ i, L t i ≤ N * D.pushC := by
  have hC := D.pushC_nonneg
  rw [tame_iff hx cw hw] at ht
  have ind : ∀ k : ℕ, ∑ i, L (min t (k * H)) i ≤ k * D.pushC := by
    intro k
    induction k with
    | zero => simp [(S 0).zero]
    | succ k ih =>
      have hle : min t (k * H) ≤ min t ((k+1 : ℕ) * H) := by gcongr; exact Nat.le_succ k
      have hd : ∀ r, min t (k * H) ≤ r → r ≤ min t ((k+1 : ℕ) * H) → (min t ((k+1 : ℕ) * H), r) ∈ nearS H t := by
        intro r hr hr'
        refine ⟨min_le_left _ _, hr'.trans (min_le_left _ _), ?_⟩
        rw [dist_comm, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hr'))]
        have : min t ((k+1 : ℕ) * H) ≤ min t (k * H) + H := by
          rcases le_total t (k * H) with h | h
          · rw [min_eq_left h]; exact (min_le_left _ _).trans le_self_add
          · rw [min_eq_right h]; refine (min_le_right _ _).trans (le_of_eq ?_); push_cast; ring
        have h2 : min t ((k+1 : ℕ) * H) ≤ r + H := this.trans (by gcongr)
        have h3 : ((min t ((k+1 : ℕ) * H) : ℝ≥0) : ℝ) ≤ r + H := by exact_mod_cast h2
        linarith
      have := (S t).push_le hle (min_le_left _ _) (fun r hr hr' => (ht _ (hd r hr hr')).1)
        (ht _ (hd _ le_rfl hle)).2
      rw [Finset.sum_sub_distrib] at this
      change _ ≤ D.pushC at this
      push_cast at this ⊢
      linarith
  have := ind N
  rwa [min_eq_left hN] at this

/-- quantities attached to one path and one mesh -/
noncomputable def rho (D : Dom) (H t : ℝ≥0) (p : Plane × Path) : ℝ := (D.tame H t).indicator 1 p

lemma measurable_rho (H t : ℝ≥0) : Measurable (D.rho H t) := measurable_one.indicator (D.measurableSet_tame H t)

lemma rho_01 (H t : ℝ≥0) (p : Plane × Path) : (p ∈ D.tame H t ∧ D.rho H t p = 1) ∨ (p ∉ D.tame H t ∧ D.rho H t p = 0) := by
  unfold rho
  by_cases h : p ∈ D.tame H t
  · left; simp [h]
  · right; simp [h]

/-- increment of the path over the `k`-th step -/
def inc (h : ℝ≥0) (k : ℕ) (p : Plane × Path) : Plane := shift ((k:ℝ≥0) * h) p.2 h

/-- difference of the flow and the chain -/
noncomputable def dif (D : Dom) (h : ℝ≥0) (k : ℕ) (p : Plane × Path) : Plane := D.F ((k:ℝ≥0) * h) p - D.chn h p k

/-- total push of the flow over the `k`-th step -/
noncomputable def psh (D : Dom) (h : ℝ≥0) (k : ℕ) (p : Plane × Path) : Plane :=
  D.F (((k+1 : ℕ):ℝ≥0) * h) p - D.F ((k:ℝ≥0) * h) p - inc h k p

noncomputable def tp (D : Dom) (h : ℝ≥0) (k : ℕ) (p : Plane × Path) : ℝ :=
  max 0 (2 * ⟪D.dif h (k+1) p, D.psh h k p⟫ - ‖D.psh h k p‖ ^ 2)

noncomputable def dr (D : Dom) (h : ℝ≥0) (k : ℕ) (p : Plane × Path) : ℝ :=
  2 * (⟪D.dif h k p, inc h k p⟫ * D.rej (D.chn h p k) (inc h k p)) + ‖inc h k p‖ ^ 2 * D.rej (D.chn h p k) (inc h k p)

lemma dif_succ (h : ℝ≥0) (k : ℕ) (p : Plane × Path) :
    ‖D.dif h (k+1) p‖ ^ 2 = ‖D.dif h k p‖ ^ 2 + (2 * ⟪D.dif h (k+1) p, D.psh h k p⟫ - ‖D.psh h k p‖ ^ 2) + D.dr h k p := by
  have e : D.dif h (k+1) p = D.dif h k p + D.psh h k p + D.rej (D.chn h p k) (inc h k p) • inc h k p := by
    have h1 : D.chn h p (k+1) = D.mst (D.chn h p k) (inc h k p) := D.chn_succ h k p.1 p.2
    simp only [dif, psh]
    rw [h1]
    rcases D.rej_eq (D.chn h p k) (inc h k p) with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b, mst, if_pos a]; module
    · rw [b, mst, if_neg a]; module
  have r2 : D.rej (D.chn h p k) (inc h k p) ^ 2 = D.rej (D.chn h p k) (inc h k p) := by
    rcases D.rej_eq (D.chn h p k) (inc h k p) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] <;> norm_num
  unfold dr
  rw [e]
  set a := D.dif h k p
  set b := D.psh h k p
  set c := inc h k p
  set r := D.rej (D.chn h p k) c
  have e1 : ‖a + b + r • c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2 * ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * r * ⟪a, c⟫ + 2 * r * ⟪b, c⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]; ring
  have e2 : ⟪a + b + r • c, b⟫ = ⟪a, b⟫ + ‖b‖ ^ 2 + r * ⟪b, c⟫ := by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_self_eq_norm_sq, real_inner_comm c b]
  rw [e1, e2, r2]; ring

lemma dr_ge (h : ℝ≥0) (k : ℕ) (p : Plane × Path) : 0 ≤ ‖D.dif h k p‖ ^ 2 + D.dr h k p := by
  unfold dr
  set r := D.rej (D.chn h p k) (inc h k p)
  have r2 : r ^ 2 = r := by
    rcases D.rej_eq (D.chn h p k) (inc h k p) with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [r, b] <;> norm_num
  have : ‖D.dif h k p + r • inc h k p‖ ^ 2 = ‖D.dif h k p‖ ^ 2 + 2 * (⟪D.dif h k p, inc h k p⟫ * r) + ‖inc h k p‖ ^ 2 * r := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, r2]; ring
  have h2 : 0 ≤ ‖D.dif h k p + r • inc h k p‖ ^ 2 := by positivity
  linarith

/-- deterministic comparison between flow and chain -/
lemma path_bound {H h : ℝ≥0} {x : Plane} (hx : x ∈ D.K) {w : Path} (cw : Continuous w) (hw : w 0 = 0) (m : ℕ) :
    D.rho H (m * h) (x, w) * ‖D.dif h m (x, w)‖ ^ 2 ≤
      (∑ k ∈ Finset.range m, D.rho H ((k+1 : ℕ) * h) (x, w) * D.tp h k (x, w)) +
      D.dia ^ 2 * (1 - D.rho H (m * h) (x, w)) +
      ∑ k ∈ Finset.range m, D.rho H (k * h) (x, w) * D.dr h k (x, w) := by
  set p : Plane × Path := (x, w) with hp
  have hdif : ∀ k, ‖D.dif h k p‖ ^ 2 ≤ D.dia ^ 2 := fun k => by
    gcongr; exact D.le_dia (F_mem hx cw hw _) (D.chn_mem hx k)
  have tp0 : ∀ k, 0 ≤ D.tp h k p := fun k => le_max_left _ _
  induction m with
  | zero =>
    have : D.dif h 0 p = 0 := by
      have := F_zero hx cw hw
      simp only [dif, Nat.cast_zero, zero_mul, chn]; rw [hp, this]; simp
    rw [this]
    rcases D.rho_01 H (((0:ℕ):ℝ≥0) * h) p with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> simp; positivity
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hm : (m:ℝ≥0) * h ≤ ((m+1 : ℕ):ℝ≥0) * h := by gcongr; exact Nat.le_succ m
    have h1 := dif_succ (D := D) h m p
    have h2 := dr_ge (D := D) h m p
    have h3 : 2 * ⟪D.dif h (m+1) p, D.psh h m p⟫ - ‖D.psh h m p‖ ^ 2 ≤ D.tp h m p := le_max_right _ _
    have h4 := hdif m
    have d0 : 0 ≤ D.dia ^ 2 := by positivity
    rcases D.rho_01 H (((m+1 : ℕ):ℝ≥0) * h) p with ⟨a, a'⟩ | ⟨a, a'⟩
    · have b : D.rho H (m * h) p = 1 := by
        have := tame_mono hm hx cw hw a
        rcases D.rho_01 H (m * h) p with ⟨_, c⟩ | ⟨c, _⟩
        exacts [c, absurd this c]
      rw [b] at ih ⊢; rw [a']; linarith
    · rw [a']
      rcases D.rho_01 H (m * h) p with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b] at ih ⊢ <;> linarith

/-- the pushes contribute little -/
lemma push_bound {H T : ℝ≥0} (N : ℕ) (hN : T ≤ N * H) (n : ℕ) {x : Plane} (hx : x ∈ D.K) {w : Path}
    (cw : Continuous w) (hw : w 0 = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (osc : ∀ k < n + 1, ∀ r, (k:ℝ≥0) * (T / (n + 1)) ≤ r → r ≤ ((k + 1 : ℕ):ℝ≥0) * (T / (n + 1)) →
      ‖D.F (((k + 1 : ℕ):ℝ≥0) * (T / (n + 1))) (x, w) - D.F r (x, w)‖ ≤ ε) :
    ∑ k ∈ Finset.range (n + 1), D.rho H ((k+1 : ℕ) * (T / (n + 1))) (x, w) * D.tp (T / (n + 1)) k (x, w)
      ≤ 2 * ε * (N * D.pushC) := by
  obtain ⟨L, S⟩ := F_sol hx cw hw
  set h := T / ((n:ℝ≥0) + 1) with hh
  set p : Plane × Path := (x, w) with hp
  have hC := D.pushC_nonneg
  have Lnn : ∀ t i, 0 ≤ L t i := fun t i => by
    have := (S 0).mono i (zero_le (a := t)); simpa [(S 0).zero] using this
  have step : ∀ k < n + 1, D.tp h k p ≤ 2 * ε * (∑ i, L ((k+1 : ℕ) * h) i - ∑ i, L (k * h) i) := by
    intro k hk
    have m := mesh_mono T n k
    have st := (S (((k+1 : ℕ):ℝ≥0) * h)).step (y := D.chn h p (k+1)) m le_rfl (osc k hk) (D.chn_mem hx _)
    have e : D.psh h k p = ∑ i, (L ((k+1 : ℕ) * h) i - L (k * h) i) • D.n i := by
      have := (S 0).sub_eq (k * h) ((k+1 : ℕ) * h)
      simp only [psh, inc, shift]
      rw [this, show (k:ℝ≥0) * h + h = ((k+1 : ℕ):ℝ≥0) * h by push_cast; ring]; abel
    have mon : 0 ≤ ∑ i, (L ((k+1 : ℕ) * h) i - L (k * h) i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.2 ((S 0).mono i m)
    rw [← Finset.sum_sub_distrib]
    refine max_le (by positivity) ?_
    rw [e]
    have : 0 ≤ ‖∑ i, (L ((k+1 : ℕ) * h) i - L (k * h) i) • D.n i‖ ^ 2 := by positivity
    change ⟪D.dif h (k+1) p, _⟫ ≤ _ at st
    linarith
  have ind : ∀ m ≤ n + 1, (∑ k ∈ Finset.range m, D.rho H ((k+1 : ℕ) * h) p * D.tp h k p ≤ 2 * ε * (N * D.pushC)) ∧
      (p ∈ D.tame H (m * h) → ∑ k ∈ Finset.range m, D.rho H ((k+1 : ℕ) * h) p * D.tp h k p ≤ 2 * ε * ∑ i, L (m * h) i) := by
    intro m
    induction m with
    | zero => intro _; simp [(S 0).zero]; positivity
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hle : (m:ℝ≥0) * h ≤ ((m+1 : ℕ):ℝ≥0) * h := mesh_mono T n m
      have hT : ((m+1 : ℕ):ℝ≥0) * h ≤ T := mesh_le T hm
      rw [Finset.sum_range_succ]
      rcases D.rho_01 H (((m+1 : ℕ):ℝ≥0) * h) p with ⟨a, a'⟩ | ⟨a, a'⟩
      · have h5 := ih2 (tame_mono hle hx cw hw a)
        have h6 := step m (by omega)
        have h7 : ∑ k ∈ Finset.range m, D.rho H ((k+1 : ℕ) * h) p * D.tp h k p + D.rho H (((m+1 : ℕ):ℝ≥0) * h) p * D.tp h m p
            ≤ 2 * ε * ∑ i, L ((m+1 : ℕ) * h) i := by rw [a']; linarith
        have h8 := push_total N (hT.trans hN) hx cw hw a S
        exact ⟨h7.trans (by gcongr), fun _ => h7⟩
      · rw [a']; refine ⟨by simpa using ih1, fun h => absurd h a⟩
  exact (ind (n+1) le_rfl).1

end Dom
end Burdzy

/-! ## Averaging the comparison -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-- Markov property for integrable real functions -/
lemma markov_real {β : Type*} [MeasurableSpace β] (s : ℝ≥0) {Φ : Path → β} (mΦ : Measurable Φ)
    {H : β × Path → ℝ} (mH : Measurable H) (hi : Integrable (fun ω => H (Φ (stop s (W ω)), shift s (W ω))) PP) :
    ∫ ω, H (Φ (stop s (W ω)), shift s (W ω)) ∂PP = ∫ ω, ∫ w, H (Φ (stop s (W ω)), w) ∂nu ∂PP := by
  have m1 : Measurable fun ω => Φ (stop s (W ω)) := mΦ.comp ((measurable_stop s).comp measurable_W)
  have m2 : Measurable fun ω => shift s (W ω) := (measurable_shift s).comp measurable_W
  have ind : IndepFun (fun ω => Φ (stop s (W ω))) (fun ω => shift s (W ω)) PP :=
    (stop_shift_indep s).comp mΦ measurable_id
  have e := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 ind
  rw [shift_law] at e
  have : IsProbabilityMeasure (PP.map fun ω => Φ (stop s (W ω))) := Measure.isProbabilityMeasure_map m1.aemeasurable
  have e1 : ∫ ω, H (Φ (stop s (W ω)), shift s (W ω)) ∂PP
      = ∫ q, H q ∂((PP.map fun ω => Φ (stop s (W ω))).prod nu) := by
    rw [← e, integral_map (m1.prodMk m2).aemeasurable mH.aestronglyMeasurable]
  have hi2 : Integrable H ((PP.map fun ω => Φ (stop s (W ω))).prod nu) := by
    rw [← e]; exact (integrable_map_measure mH.aestronglyMeasurable (m1.prodMk m2).aemeasurable).2 hi
  rw [e1, integral_prod _ hi2, integral_map m1.aemeasurable]
  exact hi2.integral_prod_left.aestronglyMeasurable

namespace Dom
variable (D : Dom)

lemma measurable_inc (h : ℝ≥0) (k : ℕ) : Measurable (inc h k) := by
  unfold inc shift; fun_prop

lemma measurable_dif (h : ℝ≥0) (k : ℕ) : Measurable (D.dif h k) :=
  (D.measurable_F _).sub (D.measurable_chn h k)

lemma measurable_psh (h : ℝ≥0) (k : ℕ) : Measurable (D.psh h k) :=
  ((D.measurable_F _).sub (D.measurable_F _)).sub (measurable_inc h k)

lemma measurable_tp (h : ℝ≥0) (k : ℕ) : Measurable (D.tp h k) := by
  have h1 := D.measurable_dif h (k+1)
  have h2 := D.measurable_psh h k
  unfold tp; fun_prop

lemma rej_comp {α : Type*} [MeasurableSpace α] {f g : α → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => D.rej (f a) (g a)) := by
  have h : Measurable fun a => (f a, g a) := hf.prodMk hg
  have h2 : (fun a => D.rej (f a) (g a)) =
      (fun p : Plane × Plane => D.rej p.1 p.2) ∘ (fun a => (f a, g a)) := by funext a; rfl
  rw [h2]; exact D.measurable_rej.comp h

lemma measurable_rejc (h : ℝ≥0) (k : ℕ) : Measurable fun p => D.rej (D.chn h p k) (inc h k p) :=
  D.rej_comp (D.measurable_chn h k) (measurable_inc h k)

lemma measurable_dr (h : ℝ≥0) (k : ℕ) : Measurable (D.dr h k) := by
  have h1 := D.measurable_dif h k
  have h2 := D.measurable_rejc h k
  have h3 := measurable_inc h k
  unfold dr; fun_prop

/-- the measure on starting points and noise -/
noncomputable def Pi : Measure (Plane × Om) := (volume.restrict D.K).prod PP

instance : IsFiniteMeasure (volume.restrict D.K) := ⟨by rw [Measure.restrict_apply_univ]; exact D.vol_K_lt⟩
instance : IsFiniteMeasure D.Pi := by unfold Pi; infer_instance

lemma Pi_ae : ∀ᵐ p ∂D.Pi, p.1 ∈ D.K :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem D.measurableSet_K)

/-- start and noise -/
noncomputable def pw (p : Plane × Om) : Plane × Path := (p.1, W p.2)
lemma measurable_pw : Measurable pw := measurable_fst.prodMk (measurable_W.comp measurable_snd)

lemma inc_law (h : ℝ≥0) (k : ℕ) (x : Plane) : PP.map (fun ω => inc h k (x, W ω)) = gam h := by
  have m2 : Measurable fun ω => shift ((k:ℝ≥0) * h) (W ω) := (measurable_shift _).comp measurable_W
  unfold gam
  rw [← shift_law ((k:ℝ≥0) * h), Measure.map_map (by fun_prop) m2]; rfl

lemma inc_int (h : ℝ≥0) (k : ℕ) (x : Plane) (j : ℕ) (hj : j ≠ 0) :
    Integrable (fun ω => ‖inc h k (x, W ω)‖ ^ j) PP := by
  have := (gam_int j hj h).1
  rw [← inc_law h k x] at this
  exact (integrable_map_measure (by fun_prop)
    ((measurable_inc h k).comp (measurable_const.prodMk measurable_W)).aemeasurable).1 this

variable {D}
lemma dr_abs {h : ℝ≥0} (k : ℕ) {x : Plane} (hx : x ∈ D.K) (ω : Om) :
    |D.dr h k (x, W ω)| ≤ 2 * D.dia * ‖inc h k (x, W ω)‖ + ‖inc h k (x, W ω)‖ ^ 2 := by
  have r := D.rej_01 (D.chn h (x, W ω) k) (inc h k (x, W ω))
  have d : ‖D.dif h k (x, W ω)‖ ≤ D.dia := D.le_dia (F_mem hx (W_cont ω) (W_zero ω) _) (D.chn_mem hx k)
  have := D.dia_pos
  unfold dr
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg r.1, mul_assoc 2]
    have h1 := abs_real_inner_le_norm (D.dif h k (x, W ω)) (inc h k (x, W ω))
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h2 := h1.trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))
    exact (mul_le_mul h2 r.2 r.1 (by positivity)).trans_eq (mul_one _)
  · rw [abs_mul, abs_of_nonneg r.1, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) r.2

variable (D) in
/-- averaged one-step error -/
noncomputable def Er (δ : ℝ) (h : ℝ≥0) (z : Plane) : ℝ := ∫ ξ, D.err δ z ξ ∂(gam h)

lemma err_int {δ : ℝ} (hδ : 0 < δ) (h : ℝ≥0) (z : Plane) : Integrable (fun ξ => D.err δ z ξ) (gam h) := by
  have i1 := ((gam_int 1 one_ne_zero h).1.const_mul (2 * (δ + D.dia))).add (gam_int 2 two_ne_zero h).1
  refine i1.mono' (Measurable.of_uncurry_left (f := fun z ξ => D.err δ z ξ) (D.measurable_err δ)).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  have h1 := (D.rej_01 z ξ).2
  have h2 := D.gd_le hδ z ξ
  rw [Real.norm_of_nonneg (D.err_nonneg hδ z ξ)]
  simp only [err, Pi.add_apply, pow_one]
  have : ‖ξ‖ ^ 2 * D.rej z ξ ≤ ‖ξ‖ ^ 2 * 1 := by gcongr
  linarith

lemma ofReal_int_le' {α : Type*} [MeasurableSpace α] {μ : Measure α} (h : α → ℝ) :
    ENNReal.ofReal (∫ x, h x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  by_cases hh : Integrable h μ
  · exact ofReal_int_le hh
  · rw [integral_undef hh]; simp

lemma inner_le {a z : Plane} (ha : a ∈ D.K) (hz : z ∈ D.K) {δ : ℝ} (hδ : 0 < δ) (h : ℝ≥0) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = 0) :
    ∫ ξ, ρ * (2 * (⟪a - z, ξ⟫ * D.rej z ξ) + ‖ξ‖ ^ 2 * D.rej z ξ) ∂(gam h) ≤ D.Er δ h z := by
  have En0 : 0 ≤ D.Er δ h z := integral_nonneg fun ξ => D.err_nonneg hδ z ξ
  have hd := D.dia_pos
  have iN : Integrable (fun ξ : Plane => ‖ξ‖) (gam h) := by simpa using (gam_int 1 one_ne_zero h).1
  have mr := D.measurable_rej' z
  have i1 : Integrable (fun ξ => ⟪a - z, ξ⟫ * D.rej z ξ) (gam h) := by
    refine (iN.const_mul D.dia).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    have r := D.rej_01 z ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg r.1]
    have h2 := (abs_real_inner_le_norm (a - z) ξ).trans (mul_le_mul_of_nonneg_right (D.le_dia ha hz) (norm_nonneg _))
    exact (mul_le_mul h2 r.2 r.1 (by positivity)).trans_eq (mul_one _)
  have i2 : Integrable (fun ξ => ‖ξ‖ ^ 2 * D.rej z ξ) (gam h) := by
    refine (gam_int 2 two_ne_zero h).1.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    have r := D.rej_01 z ξ
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) r.1)]
    exact mul_le_of_le_one_right (by positivity) r.2
  have ig : Integrable (fun ξ => D.gd δ z ξ) (gam h) :=
    (iN.const_mul (δ + D.dia)).mono' (D.measurable_gd' δ z).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (D.gd_nonneg hδ _ _)]; exact D.gd_le hδ _ _)
  have e4 : ∫ ξ, (2 * (⟪a - z, ξ⟫ * D.rej z ξ) + ‖ξ‖ ^ 2 * D.rej z ξ) ∂(gam h) ≤ D.Er δ h z := by
    unfold Er err
    rw [integral_add (i1.const_mul 2) i2, integral_add (ig.const_mul 2) i2, integral_const_mul, integral_const_mul]
    have := D.drift hz ha hδ h
    linarith
  rw [integral_const_mul]
  rcases hρ with b | b <;> rw [b]
  · rw [one_mul]; exact e4
  · rw [zero_mul]; exact En0

variable (D) in
/-- the one-step quantity as a function of the past and the increment -/
noncomputable def gq (q : (ℝ × Plane × Plane) × Plane) : ℝ :=
  q.1.1 * (2 * (⟪q.1.2.1 - q.1.2.2, q.2⟫ * D.rej q.1.2.2 q.2) + ‖q.2‖ ^ 2 * D.rej q.1.2.2 q.2)

lemma measurable_gq : Measurable D.gq := by
  have h1 : Measurable fun q : (ℝ × Plane × Plane) × Plane => D.rej q.1.2.2 q.2 :=
    D.rej_comp (by fun_prop) (by fun_prop)
  unfold gq; fun_prop

variable (D) in
/-- the relevant part of the past -/
noncomputable def past (H h : ℝ≥0) (k : ℕ) (x : Plane) (w : Path) : ℝ × Plane × Plane :=
  (D.rho H (k * h) (x, w), D.F (k * h) (x, w), D.chn h (x, w) k)

lemma measurable_past (H h : ℝ≥0) (k : ℕ) (x : Plane) : Measurable (D.past H h k x) := by
  have mx : Measurable fun w : Path => (x, w) := measurable_const.prodMk measurable_id
  have h1 : Measurable fun w => D.rho H (k * h) (x, w) := (D.measurable_rho H _).comp mx
  have h2 : Measurable fun w => D.F (k * h) (x, w) := (D.measurable_F _).comp mx
  have h3 : Measurable fun w => D.chn h (x, w) k := (D.measurable_chn h k).comp mx
  exact h1.prodMk (h2.prodMk h3)

lemma past_stop (H h : ℝ≥0) (k : ℕ) (x : Plane) (w : Path) :
    D.past H h k x (stop ((k:ℝ≥0) * h) w) = D.past H h k x w := by
  unfold past
  rw [D.F_stop le_rfl, D.chn_stop k le_rfl]
  congr 1
  unfold rho
  by_cases c : (x, w) ∈ D.tame H ((k:ℝ≥0) * h)
  · rw [indicator_of_mem c, indicator_of_mem ((tame_stop le_rfl x w).2 c)]; rfl
  · rw [indicator_of_notMem c, indicator_of_notMem (fun c' => c ((tame_stop le_rfl x w).1 c'))]

lemma step_int {H h : ℝ≥0} (k : ℕ) {x : Plane} (hx : x ∈ D.K) :
    Integrable (fun ω => D.rho H (k * h) (x, W ω) * D.dr h k (x, W ω)) PP := by
  have mp : Measurable fun ω => (x, W ω) := measurable_const.prodMk measurable_W
  have m1 : Measurable fun ω => D.rho H (k * h) (x, W ω) := (D.measurable_rho H _).comp mp
  have m2 : Measurable fun ω => D.dr h k (x, W ω) := (D.measurable_dr h k).comp mp
  refine (((inc_int h k x 1 one_ne_zero).const_mul (2 * D.dia)).add (inc_int h k x 2 two_ne_zero)).mono'
    (m1.mul m2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply, pow_one]
  refine le_trans ?_ (dr_abs k hx ω)
  rcases D.rho_01 H (k * h) (x, W ω) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> simp

/-- one step, conditionally on the past -/
lemma step_exp {H h : ℝ≥0} (k : ℕ) {x : Plane} (hx : x ∈ D.K) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (∫ ω, D.rho H (k * h) (x, W ω) * D.dr h k (x, W ω) ∂PP) ≤
      ∫⁻ ω, ENNReal.ofReal (D.Er δ h (D.chn h (x, W ω) k)) ∂PP := by
  have me : Measurable fun w : Path => w h := by fun_prop
  have e1 : ∀ ω, D.rho H (k * h) (x, W ω) * D.dr h k (x, W ω) =
      D.gq (D.past H h k x (stop ((k:ℝ≥0) * h) (W ω)), shift ((k:ℝ≥0) * h) (W ω) h) := fun ω => by
    rw [past_stop]; rfl
  have hi := step_int (H := H) (h := h) k hx
  have mq := measurable_gq (D := D)
  have mH : Measurable (fun q : (ℝ × Plane × Plane) × Path => D.gq (q.1, q.2 h)) :=
    mq.comp (measurable_fst.prodMk (me.comp measurable_snd))
  have key := markov_real ((k:ℝ≥0) * h) (measurable_past H h k x) mH (by simpa only [e1] using hi)
  rw [integral_congr_ae (ae_of_all _ e1)]
  refine (ENNReal.ofReal_le_ofReal key.le).trans ((ofReal_int_le' _).trans ?_)
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  simp only [past_stop]
  have e2 : ∫ w, D.gq (D.past H h k x (W ω), w h) ∂nu = ∫ ξ, D.gq (D.past H h k x (W ω), ξ) ∂(gam h) := by
    unfold gam
    rw [integral_map me.aemeasurable]
    exact (mq.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [e2]
  refine inner_le (F_mem hx (W_cont ω) (W_zero ω) _) (D.chn_mem hx k) hδ h ?_
  rcases D.rho_01 H (k * h) (x, W ω) with ⟨_, b⟩ | ⟨_, b⟩
  exacts [Or.inl b, Or.inr b]

lemma measurable_Er (δ : ℝ) (h : ℝ≥0) : Measurable (D.Er δ h) := by
  have : StronglyMeasurable (Function.uncurry fun z ξ => D.err δ z ξ) := (D.measurable_err δ).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- averaged one-step error over all starting points -/
lemma step_avg {H h : ℝ≥0} (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p => D.rho H (k * h) (pw p) * D.dr h k (pw p)) D.Pi ∧
    ∫ p, D.rho H (k * h) (pw p) * D.dr h k (pw p) ∂D.Pi ≤
      2 * δ * D.lay * mom 2 * h + (4 * D.dia / δ + 1) * D.lay * mom 3 * (√(h:ℝ) * h) := by
  have hL := D.lay_nonneg
  have hd := D.dia_pos
  have m2 := mom_nonneg 2
  have m3 := mom_nonneg 3
  have mm : Measurable fun p => D.rho H (k * h) (pw p) * D.dr h k (pw p) :=
    ((D.measurable_rho H _).comp measurable_pw).mul ((D.measurable_dr h k).comp measurable_pw)
  have hi : Integrable (fun p => D.rho H (k * h) (pw p) * D.dr h k (pw p)) D.Pi := by
    unfold Pi
    rw [integrable_prod_iff mm.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem D.measurableSet_K).mono fun x hx => step_int k hx, ?_⟩
    refine Integrable.mono' (g := fun _ => 2 * D.dia * (√(h:ℝ) ^ 1 * mom 1) + √(h:ℝ) ^ 2 * mom 2) (integrable_const _)
      (mm.norm.stronglyMeasurable.integral_prod_right (ν := PP)).aestronglyMeasurable
      ((ae_restrict_mem D.measurableSet_K).mono fun x hx => ?_)
    have ex : ∀ j ≠ 0, ∫ ω, ‖inc h k (x, W ω)‖ ^ j ∂PP = √(h:ℝ) ^ j * mom j := fun j hj => by
      have mi : Measurable fun ω => inc h k (x, W ω) := (measurable_inc h k).comp (measurable_const.prodMk measurable_W)
      rw [← (gam_int j hj h).2, ← inc_law h k x, integral_map mi.aemeasurable (by fun_prop)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← ex 1 one_ne_zero, ← ex 2 two_ne_zero,
      ← integral_const_mul, ← integral_add ((inc_int h k x 1 one_ne_zero).const_mul _) (inc_int h k x 2 two_ne_zero)]
    refine integral_mono (step_int k hx).norm (((inc_int h k x 1 one_ne_zero).const_mul _).add (inc_int h k x 2 two_ne_zero)) fun ω => ?_
    simp only [pw, Real.norm_eq_abs, abs_mul, Pi.add_apply, pow_one]
    refine le_trans ?_ (dr_abs k hx ω)
    rcases D.rho_01 H (k * h) (x, W ω) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> simp
  refine ⟨hi, ?_⟩
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ (D.err_avg hδ h))
  have e1 : ∫ p, D.rho H (k * h) (pw p) * D.dr h k (pw p) ∂D.Pi =
      ∫ x in D.K, ∫ ω, D.rho H (k * h) (x, W ω) * D.dr h k (x, W ω) ∂PP := by
    unfold Pi at hi ⊢; exact integral_prod _ hi
  rw [e1]
  refine (ofReal_int_le' _).trans ?_
  have e2 : ∫⁻ z in D.K, ∫⁻ ξ, ENNReal.ofReal (D.err δ z ξ) ∂(gam h) = ∫⁻ z in D.K, ENNReal.ofReal (D.Er δ h z) := by
    refine lintegral_congr fun z => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (err_int hδ h z) (ae_of_all _ fun ξ => D.err_nonneg hδ z ξ)).symm
  rw [e2, ← D.chn_inv h k (D.measurable_Er δ h).ennreal_ofReal]
  exact setLIntegral_mono' D.measurableSet_K fun x hx => step_exp k hx hδ

end Dom
end Burdzy

/-! ## The uniform distribution is preserved -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable {D : Dom}

/-- squared distance between flow and chain at the final time -/
noncomputable def sqd (D : Dom) (T : ℝ≥0) (n : ℕ) (p : Plane × Om) : ℝ := ‖D.dif (T / (n + 1)) (n + 1) (pw p)‖ ^ 2

noncomputable def pushes (D : Dom) (H T : ℝ≥0) (n : ℕ) (p : Plane × Om) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), D.rho H ((k+1 : ℕ) * (T / (n + 1))) (pw p) * D.tp (T / (n + 1)) k (pw p)

lemma measurable_pushes (H T : ℝ≥0) (n : ℕ) : Measurable (D.pushes H T n) := by
  unfold pushes
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  exact ((D.measurable_rho H _).comp measurable_pw).mul ((D.measurable_tp _ k).comp measurable_pw)

lemma measurable_sqd (T : ℝ≥0) (n : ℕ) : Measurable (D.sqd T n) :=
  ((D.measurable_dif _ _).comp measurable_pw).norm.pow_const 2

lemma pushes_nonneg (H T : ℝ≥0) (n : ℕ) (p : Plane × Om) : 0 ≤ D.pushes H T n p := by
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (le_max_left _ _)
  rcases D.rho_01 H (((k+1 : ℕ):ℝ≥0) * (T / (n + 1))) (pw p) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> norm_num

lemma exists_steps {H : ℝ≥0} (hH : 0 < H) (T : ℝ≥0) : ∃ N : ℕ, T ≤ N * H := by
  obtain ⟨N, hN⟩ := exists_nat_ge (T / H)
  exact ⟨N, by rwa [div_le_iff₀ hH] at hN⟩

lemma pushes_tendsto {H : ℝ≥0} (hH : 0 < H) (T : ℝ≥0) :
    Tendsto (fun n => ∫ p, D.pushes H T n p ∂D.Pi) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_steps hH T
  have hC := D.pushC_nonneg
  have hd := D.dia_pos
  have key : ∀ᵐ p ∂D.Pi, ∀ (ε : ℝ) (n : ℕ), 0 ≤ ε →
      (∀ k < n + 1, ∀ r, (k:ℝ≥0) * (T / (n + 1)) ≤ r → r ≤ ((k + 1 : ℕ):ℝ≥0) * (T / (n + 1)) →
      ‖D.F (((k + 1 : ℕ):ℝ≥0) * (T / (n + 1))) (pw p) - D.F r (pw p)‖ ≤ ε) → D.pushes H T n p ≤ 2 * ε * (N * D.pushC) := by
    filter_upwards [D.Pi_ae] with p hp ε n hε osc
    exact push_bound N hN n hp (W_cont _) (W_zero _) hε osc
  have := tendsto_integral_of_dominated_convergence (μ := D.Pi) (F := fun n => D.pushes H T n) (f := fun _ => 0)
    (fun _ => 2 * D.dia * (N * D.pushC)) (fun n => (measurable_pushes H T n).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · simpa using this
  · filter_upwards [D.Pi_ae, key] with p hp hk
    rw [Real.norm_of_nonneg (pushes_nonneg _ _ _ _)]
    exact hk D.dia n hd.le fun k _ r _ _ =>
      D.le_dia (F_mem hp (W_cont _) (W_zero _) _) (F_mem hp (W_cont _) (W_zero _) _)
  · filter_upwards [D.Pi_ae, key] with p hp hk
    rw [Metric.tendsto_atTop]
    intro ε hε
    set A := (N:ℝ) * D.pushC with hA
    have hA0 : 0 ≤ A := by positivity
    obtain ⟨N', h'⟩ := mesh (F_cont hp (W_cont p.2) (W_zero p.2)) T (ε := ε / (4 * (A + 1))) (by positivity)
    refine ⟨N', fun n hn => ?_⟩
    have := hk (ε / (4 * (A + 1))) n (by positivity) fun k hk r hr hr' =>
      h' n hn k hk _ r (mesh_mono T n k) le_rfl hr hr'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pushes_nonneg _ _ _ _)]
    refine this.trans_lt ?_
    rw [show 2 * (ε / (4 * (A + 1))) * A = ε * (A / (2 * (A + 1))) by field_simp; ring]
    have : A / (2 * (A + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc _ < ε * 1 := by gcongr
      _ = ε := mul_one _

lemma rho_tendsto (T : ℝ≥0) :
    Tendsto (fun M : ℕ => ∫ p, (1 - D.rho (1 / (M + 1)) T (pw p)) ∂D.Pi) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := D.Pi) (F := fun M : ℕ => fun p => (1 - D.rho (1 / (M + 1)) T (pw p)))
    (f := fun _ => 0) (fun _ => 1) (fun n => (measurable_const.sub ((D.measurable_rho _ _).comp measurable_pw)).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · simpa using this
  · refine ae_of_all _ fun p => ?_
    rcases D.rho_01 (1 / ((n:ℝ≥0) + 1)) T (pw p) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> simp
  · filter_upwards [D.Pi_ae] with p hp
    obtain ⟨N, hN⟩ := tame_eventually hp (W_cont p.2) (W_zero p.2) T
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rcases D.rho_01 (1 / ((n:ℝ≥0) + 1)) T (pw p) with ⟨_, a⟩ | ⟨a, _⟩
    · rw [a]; simp
    · exact absurd (hN n hn) a

lemma rho_int (H t : ℝ≥0) : Integrable (fun p => D.rho H t (pw p)) D.Pi := by
  refine (integrable_const (1:ℝ)).mono' ((D.measurable_rho _ _).comp measurable_pw).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rcases D.rho_01 H t (pw p) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> simp

lemma sqd_int (T : ℝ≥0) (n : ℕ) : Integrable (D.sqd T n) D.Pi := by
  refine (integrable_const (D.dia ^ 2)).mono' (measurable_sqd T n).aestronglyMeasurable ?_
  filter_upwards [D.Pi_ae] with p hp
  rw [Real.norm_of_nonneg (by unfold sqd; positivity)]
  unfold sqd
  gcongr
  exact D.le_dia (F_mem hp (W_cont _) (W_zero _) _) (D.chn_mem hp _)

lemma pushes_int {H : ℝ≥0} (hH : 0 < H) (T : ℝ≥0) (n : ℕ) : Integrable (D.pushes H T n) D.Pi := by
  obtain ⟨N, hN⟩ := exists_steps hH T
  refine (integrable_const (2 * D.dia * (N * D.pushC))).mono' (measurable_pushes H T n).aestronglyMeasurable ?_
  filter_upwards [D.Pi_ae] with p hp
  rw [Real.norm_of_nonneg (pushes_nonneg _ _ _ _)]
  exact push_bound N hN n hp (W_cont _) (W_zero _) D.dia_pos.le fun k _ r _ _ =>
      D.le_dia (F_mem hp (W_cont _) (W_zero _) _) (F_mem hp (W_cont _) (W_zero _) _)

lemma sqd_le {H : ℝ≥0} (hH : 0 < H) (T : ℝ≥0) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ p, D.sqd T n p ∂D.Pi ≤ ∫ p, D.pushes H T n p ∂D.Pi + 2 * D.dia ^ 2 * ∫ p, (1 - D.rho H T (pw p)) ∂D.Pi +
      T * (2 * δ * D.lay * mom 2 + (4 * D.dia / δ + 1) * D.lay * mom 3 * √((T / (n + 1) : ℝ≥0) : ℝ)) := by
  set h : ℝ≥0 := T / (n + 1) with hh
  have i0 := D.sqd_int T n
  have i1 := D.pushes_int hH T n
  have i2 : Integrable (fun p => 2 * D.dia ^ 2 * (1 - D.rho H T (pw p))) D.Pi :=
    ((integrable_const 1).sub (rho_int H T)).const_mul _
  have i3 : ∀ k ∈ Finset.range (n+1), Integrable (fun p => D.rho H (k * h) (pw p) * D.dr h k (pw p)) D.Pi :=
    fun k _ => (step_avg k hδ).1
  have i4 : Integrable (fun p => ∑ k ∈ Finset.range (n+1), D.rho H (k * h) (pw p) * D.dr h k (pw p)) D.Pi :=
    integrable_finsetSum _ i3
  have hT : ((n + 1 : ℕ):ℝ≥0) * h = T := mesh_last T n
  calc ∫ p, D.sqd T n p ∂D.Pi ≤ ∫ p, (D.pushes H T n p + 2 * D.dia ^ 2 * (1 - D.rho H T (pw p)) +
        ∑ k ∈ Finset.range (n+1), D.rho H (k * h) (pw p) * D.dr h k (pw p)) ∂D.Pi := by
        refine integral_mono_ae i0 ((i1.add i2).add i4) ?_
        filter_upwards [D.Pi_ae] with p hp
        have key := path_bound (H := H) (h := h) hp (W_cont p.2) (W_zero p.2) (n+1)
        rw [hT] at key
        have b : ‖D.dif h (n+1) (pw p)‖ ^ 2 ≤ D.dia ^ 2 := by
          gcongr; exact D.le_dia (F_mem hp (W_cont _) (W_zero _) _) (D.chn_mem hp _)
        change D.rho H T (pw p) * D.sqd T n p ≤ D.pushes H T n p + _ + _ at key
        change D.sqd T n p ≤ _ at b
        have r : 0 ≤ (1 - D.rho H T (pw p)) * (D.dia ^ 2 - D.sqd T n p) := by
          refine mul_nonneg ?_ (by linarith)
          rcases D.rho_01 H T (pw p) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> norm_num
        change _ ≤ _ + _ * (1 - D.rho H T (pw p)) + _ at key
        change D.sqd T n p ≤ D.pushes H T n p + _ + _
        simp only [pw] at *
        nlinarith
    _ = ∫ p, D.pushes H T n p ∂D.Pi + 2 * D.dia ^ 2 * ∫ p, (1 - D.rho H T (pw p)) ∂D.Pi +
        ∑ k ∈ Finset.range (n+1), ∫ p, D.rho H (k * h) (pw p) * D.dr h k (pw p) ∂D.Pi := by
        rw [integral_add (by exact i1.add i2) i4, integral_add i1 i2, integral_const_mul, integral_finsetSum _ i3]
    _ ≤ _ := by
        gcongr
        refine (Finset.sum_le_sum fun k _ => (step_avg (H := H) (h := h) k hδ).2).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ((n + 1 : ℕ):ℝ) * (h:ℝ) = T := by rw [← hT]; push_cast; rfl
        rw [← this]; ring

lemma sqd_tendsto (T : ℝ≥0) : Tendsto (fun n => ∫ p, D.sqd T n p ∂D.Pi) atTop (𝓝 0) := by
  have hd := D.dia_pos
  have hL := D.lay_nonneg
  have m2 := mom_nonneg 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : Tendsto (fun M : ℕ => 2 * D.dia ^ 2 * ∫ p, (1 - D.rho (1 / (M + 1)) T (pw p)) ∂D.Pi) atTop (𝓝 0) := by
    simpa using (rho_tendsto T).const_mul (2 * D.dia ^ 2)
  obtain ⟨M, hM⟩ := (h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  set H : ℝ≥0 := 1 / ((M:ℝ≥0) + 1) with hH
  have hH0 : 0 < H := by positivity
  set B := (T:ℝ) * 2 * D.lay * mom 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set δ := ε / (4 * (B + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h2 : B * δ ≤ ε / 4 := by
    rw [hδ, show B * (ε / (4 * (B + 1))) = ε / 4 * (B / (B + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have h3 : Tendsto (fun n : ℕ => (T:ℝ) * ((4 * D.dia / δ + 1) * D.lay * mom 3 * √((T / (n + 1) : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => ((T / (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
      simpa [div_eq_mul_inv] using this
    have b := (Real.continuous_sqrt.tendsto 0).comp a
    simp only [Real.sqrt_zero] at b
    simpa using (b.const_mul ((4 * D.dia / δ + 1) * D.lay * mom 3)).const_mul (T:ℝ)
  have h4 := (pushes_tendsto (D := D) hH0 T).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  have h5 := h3.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.and h5)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hN n hn
  have a3 := sqd_le (D := D) hH0 T n hδ0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => by unfold sqd; positivity)]
  have e : (T:ℝ) * (2 * δ * D.lay * mom 2 + (4 * D.dia / δ + 1) * D.lay * mom 3 * √((T / (n + 1) : ℝ≥0) : ℝ)) =
    B * δ + (T:ℝ) * ((4 * D.dia / δ + 1) * D.lay * mom 3 * √((T / (n + 1) : ℝ≥0) : ℝ)) := by rw [hB]; ring
  rw [e] at a3
  linarith

lemma uc_bound {G : Plane → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ D.K, ∀ b ∈ D.K, |G a - G b| ≤ ε + C * ‖a - b‖ ^ 2 := by
  have hu := D.isCompact_K.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  obtain ⟨M, hM⟩ := D.isCompact_K.exists_bound_of_continuousOn hG.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ D.c_mem)
  refine ⟨2 * M / δ ^ 2, by positivity, fun a ha b hb => ?_⟩
  rcases le_or_gt ‖a - b‖ δ with c | c
  · have := h a ha b hb (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at this
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · have h1 : |G a - G b| ≤ 2 * M := by
      have := abs_sub (G a) (G b)
      have := hM a ha; have := hM b hb
      simp only [Real.norm_eq_abs] at *; linarith
    have h2 : 2 * M ≤ 2 * M / δ ^ 2 * ‖a - b‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
    linarith

/-- the uniform distribution is preserved -/
theorem invariant (T : ℝ≥0) : D.Pi.map (fun p => D.X T p.1 p.2) = volume.restrict D.K := by
  have mX := D.measurable_X T
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map mX.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  have mg := g.continuous.measurable
  have bg : ∀ x, ‖g x‖ ≤ ‖g‖ := g.norm_coe_le_norm
  have mc : ∀ n : ℕ, Measurable fun p => D.chn (T / (n + 1)) (pw p) (n + 1) := fun n => by
    have h1 := D.measurable_chn (T / (n + 1)) (n + 1)
    exact h1.comp measurable_pw
  have i1 : Integrable (fun p => g (D.X T p.1 p.2)) D.Pi :=
    (integrable_const ‖g‖).mono' (mg.comp mX).aestronglyMeasurable (ae_of_all _ fun p => bg _)
  have i2 : ∀ n : ℕ, Integrable (fun p => g (D.chn (T / (n + 1)) (pw p) (n + 1))) D.Pi := fun n =>
    (integrable_const ‖g‖).mono' (mg.comp (mc n)).aestronglyMeasurable (ae_of_all _ fun p => bg _)
  have e : ∀ n : ℕ, ∫ p, g (D.chn (T / (n + 1)) (pw p) (n + 1)) ∂D.Pi = ∫ x in D.K, g x := by
    intro n
    have m : D.Pi.map (fun p => D.chn (T / (n + 1)) (pw p) (n + 1)) = volume.restrict D.K := by
      refine Measure.ext_of_lintegral _ fun G mG => ?_
      rw [lintegral_map mG (mc n), ← D.chn_inv (T / (n+1)) (n+1) mG]
      unfold Pi
      exact lintegral_prod _ (mG.comp (mc n)).aemeasurable
    rw [← m, integral_map (mc n).aemeasurable mg.aestronglyMeasurable]
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
  set V := (D.Pi.real univ) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  obtain ⟨C, hC, hb⟩ := uc_bound (D := D) g.continuous (ε := ε / (2 * (V + 1))) (by positivity)
  have t := (sqd_tendsto (D := D) T).const_mul C
  rw [mul_zero] at t
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
  rw [← e n, ← integral_sub i1 (i2 n)]
  have h1 : ∫ p, |g (D.X T p.1 p.2) - g (D.chn (T / (n + 1)) (pw p) (n + 1))| ∂D.Pi ≤
      ∫ p, (ε / (2 * (V + 1)) + C * D.sqd T n p) ∂D.Pi := by
    refine integral_mono_ae (i1.sub (i2 n)).abs ((integrable_const _).add ((sqd_int T n).const_mul C)) ?_
    filter_upwards [D.Pi_ae] with p hp
    have := hb _ (D.X_mem hp T p.2) _ (D.chn_mem (h := T / (n+1)) (p := pw p) hp (n+1))
    refine this.trans (le_of_eq ?_)
    unfold sqd dif
    rw [mesh_last]; rfl
  rw [integral_add (integrable_const _) ((sqd_int T n).const_mul C), integral_const, integral_const_mul, ← hV, smul_eq_mul] at h1
  have h2 : V * (ε / (2 * (V + 1))) ≤ ε / 2 := by
    rw [show V * (ε / (2 * (V + 1))) = ε / 2 * (V / (V + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have := abs_integral_le_integral_abs (μ := D.Pi) (f := fun p => g (D.X T p.1 p.2) - g (D.chn (T / (n + 1)) (pw p) (n + 1)))
  linarith

end Dom
end Burdzy

/-! ## The semigroup -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable (D : Dom)

/-- measurable and bounded on `K` -/
def Bd (f : Plane → ℝ) : Prop := Measurable f ∧ ∃ M, ∀ x ∈ D.K, |f x| ≤ M

variable {D}
lemma Bd.of_cont {f : Plane → ℝ} (hf : Continuous f) : D.Bd f :=
  ⟨hf.measurable, by simpa using D.isCompact_K.exists_bound_of_continuousOn hf.continuousOn⟩
lemma Bd.abs {f : Plane → ℝ} (hf : D.Bd f) : D.Bd fun x => |f x| := by
  obtain ⟨m, M, h⟩ := hf
  exact ⟨m.norm, M, fun x hx => by rw [abs_abs]; exact h x hx⟩
lemma Bd.sq {f : Plane → ℝ} (hf : D.Bd f) : D.Bd fun x => f x ^ 2 := by
  obtain ⟨m, M, h⟩ := hf
  exact ⟨m.pow_const 2, M ^ 2, fun x hx => by rw [abs_pow]; gcongr; exact h x hx⟩
lemma Bd.sub {f g : Plane → ℝ} (hf : D.Bd f) (hg : D.Bd g) : D.Bd fun x => f x - g x := by
  obtain ⟨m, M, h⟩ := hf
  obtain ⟨m', M', h'⟩ := hg
  exact ⟨m.sub m', M + M', fun x hx => (abs_sub _ _).trans (add_le_add (h x hx) (h' x hx))⟩
lemma Bd.const (c : ℝ) : D.Bd fun _ => c := ⟨measurable_const, |c|, fun _ _ => le_rfl⟩

lemma Bd.intOn {f : Plane → ℝ} (hf : D.Bd f) : IntegrableOn f D.K := by
  obtain ⟨m, M, h⟩ := hf
  exact (integrable_const M).mono' m.aestronglyMeasurable
    ((ae_restrict_mem D.measurableSet_K).mono fun x hx => h x hx)

lemma Bd.intX {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) {x : Plane} (hx : x ∈ D.K) :
    Integrable (fun ω => f (D.X t x ω)) PP := by
  obtain ⟨m, M, h⟩ := hf
  have := D.measurable_X' t x
  exact (integrable_const M).mono' (m.comp this).aestronglyMeasurable
    (ae_of_all _ fun ω => h _ (D.X_mem hx t ω))

lemma Bd.intPi {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) :
    Integrable (fun p => f (D.X t p.1 p.2)) D.Pi := by
  obtain ⟨m, M, h⟩ := hf
  have := D.measurable_X t
  refine (integrable_const M).mono' (m.comp this).aestronglyMeasurable ?_
  filter_upwards [D.Pi_ae] with p hp
  exact h _ (D.X_mem hp t p.2)

variable (D) in
/-- the transition semigroup -/
noncomputable def P (t : ℝ≥0) (f : Plane → ℝ) (x : Plane) : ℝ := ∫ ω, f (D.X t x ω) ∂PP

lemma P_abs_le (t : ℝ≥0) {f : Plane → ℝ} {M : ℝ} (hM : ∀ x ∈ D.K, |f x| ≤ M) {x : Plane} (hx : x ∈ D.K) :
    |D.P t f x| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := PP) (f := fun ω => f (D.X t x ω)) (C := M)
    (ae_of_all _ fun ω => hM _ (D.X_mem hx t ω))
  simpa [P] using this

lemma Bd.P {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) : D.Bd (D.P t f) := by
  obtain ⟨M, h⟩ := hf.2
  refine ⟨?_, M, fun x hx => P_abs_le t h hx⟩
  have h1 : Measurable fun p : Plane × Om => f (D.X t p.1 p.2) := hf.1.comp (D.measurable_X t)
  have h2 : StronglyMeasurable (Function.uncurry fun x ω => f (D.X t x ω)) := h1.stronglyMeasurable
  exact (h2.integral_prod_right (ν := PP)).measurable

lemma P_integral {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) : ∫ x in D.K, D.P t f x = ∫ x in D.K, f x := by
  have h1 := hf.intPi t
  have h2 : ∫ p, f (D.X t p.1 p.2) ∂D.Pi = ∫ x in D.K, f x := by
    rw [← D.invariant t, integral_map (D.measurable_X t).aemeasurable hf.1.aestronglyMeasurable]
  rw [← h2]
  unfold Pi at h1 ⊢
  exact (integral_prod _ h1).symm

lemma P_congr (t : ℝ≥0) {f g : Plane → ℝ} (h : ∀ x ∈ D.K, f x = g x) {x : Plane} (hx : x ∈ D.K) :
    D.P t f x = D.P t g x :=
  integral_congr_ae (ae_of_all _ fun ω => h _ (D.X_mem hx t ω))

lemma P_sub {f g : Plane → ℝ} (hf : D.Bd f) (hg : D.Bd g) (t : ℝ≥0) {x : Plane} (hx : x ∈ D.K) :
    D.P t (fun x => f x - g x) x = D.P t f x - D.P t g x := integral_sub (hf.intX t hx) (hg.intX t hx)

lemma P_const (t : ℝ≥0) (c : ℝ) (x : Plane) : D.P t (fun _ => c) x = c := by simp [P]

lemma P_mono {f g : Plane → ℝ} (hf : D.Bd f) (hg : D.Bd g) (t : ℝ≥0) (h : ∀ x ∈ D.K, f x ≤ g x) {x : Plane} (hx : x ∈ D.K) :
    D.P t f x ≤ D.P t g x := integral_mono (hf.intX t hx) (hg.intX t hx) fun ω => h _ (D.X_mem hx t ω)

lemma P_l1 {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) : ∫ x in D.K, |D.P t f x| ≤ ∫ x in D.K, |f x| := by
  rw [← P_integral hf.abs t]
  exact integral_mono (hf.P t).abs.intOn (hf.abs.P t).intOn fun x => abs_integral_le_integral_abs

lemma P_jensen {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) {x : Plane} (hx : x ∈ D.K) :
    D.P t f x ^ 2 ≤ D.P t (fun x => f x ^ 2) x := by
  have h1 : 0 ≤ ∫ ω, (f (D.X t x ω) - D.P t f x) ^ 2 ∂PP := integral_nonneg fun ω => sq_nonneg _
  have h2 : ∀ ω, (f (D.X t x ω) - D.P t f x) ^ 2 =
      f (D.X t x ω) ^ 2 - (2 * D.P t f x) * f (D.X t x ω) + D.P t f x ^ 2 := fun ω => by ring
  have i1 := hf.sq.intX t hx
  have i2 := (hf.intX t hx).const_mul (2 * D.P t f x)
  simp only [h2] at h1
  rw [integral_add (by exact i1.sub i2) (integrable_const _), integral_sub i1 i2, integral_const_mul] at h1
  change 0 ≤ D.P t (fun x => f x ^ 2) x - 2 * D.P t f x * D.P t f x + _ at h1
  simp at h1; linarith

lemma P_l2 {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) : ∫ x in D.K, D.P t f x ^ 2 ≤ ∫ x in D.K, f x ^ 2 := by
  rw [← P_integral hf.sq t]
  exact setIntegral_mono_on (hf.P t).sq.intOn (hf.sq.P t).intOn D.measurableSet_K fun x hx => P_jensen hf t hx

lemma P_add {f : Plane → ℝ} (hf : D.Bd f) (s t : ℝ≥0) {x : Plane} (hx : x ∈ D.K) :
    D.P (s + t) f x = D.P s (D.P t f) x := by
  have mx : Measurable fun w : Path => (x, w) := measurable_const.prodMk measurable_id
  have mΦ : Measurable fun w : Path => D.F s (x, w) := (D.measurable_F s).comp mx
  have mH : Measurable fun q : Plane × Path => f (D.F t q) := hf.1.comp (D.measurable_F t)
  have e : ∀ ω, f (D.X (s + t) x ω) = f (D.F t (D.F s (x, stop s (W ω)), shift s (W ω))) := fun ω => by
    rw [D.X_add hx, D.F_stop le_rfl]; rfl
  have key := markov_real s mΦ mH (by simpa only [e] using hf.intX (s + t) hx)
  unfold P
  rw [integral_congr_ae (ae_of_all _ e), key]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [D.F_stop le_rfl]
  unfold nu
  rw [integral_map measurable_W.aemeasurable]
  · rfl
  · exact (mH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

lemma P_lip {f : Plane → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) (t : ℝ≥0) : LipschitzOnWith Λ (D.P t f) D.K := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have b := Bd.of_cont (D := D) hf.continuous
  rw [Real.dist_eq, P, P, ← integral_sub (b.intX t hx) (b.intX t hy)]
  have := norm_integral_le_of_norm_le_const (μ := PP) (f := fun ω => f (D.X t x ω) - f (D.X t y ω)) (C := Λ * dist x y)
    (ae_of_all _ fun ω => by
      rw [← dist_eq_norm]
      refine (hf.dist_le_mul _ _).trans ?_
      gcongr; rw [dist_eq_norm, dist_eq_norm]; exact D.X_contr hx hy t ω)
  simpa using this

lemma P_ext {f : Plane → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) (t : ℝ≥0) :
    ∃ g : Plane → ℝ, LipschitzWith Λ g ∧ ∀ x ∈ D.K, D.P t f x = g x := by
  obtain ⟨g, h1, h2⟩ := (P_lip (D := D) hf t).extend_real
  exact ⟨g, h1, fun x hx => h2 hx⟩

lemma P_zero {f : Plane → ℝ} {x : Plane} (hx : x ∈ D.K) : D.P 0 f x = f x := by
  unfold P
  rw [integral_congr_ae (ae_of_all _ fun ω => by rw [D.X_zero hx])]; simp

lemma P_cont {f : Plane → ℝ} (hf : Continuous f) {x : Plane} (hx : x ∈ D.K) : Continuous fun t => D.P t f x := by
  have b := Bd.of_cont (D := D) hf
  obtain ⟨M, hM⟩ := b.2
  refine continuous_of_dominated (bound := fun _ => M) (fun t => (b.intX t hx).aestronglyMeasurable)
    (fun t => ae_of_all _ fun ω => hM _ (D.X_mem hx t ω)) (integrable_const _)
    (ae_of_all _ fun ω => hf.comp (D.X_cont hx ω))

variable (D) in
/-- squared size after time `t` -/
noncomputable def phi (f : Plane → ℝ) (t : ℝ≥0) : ℝ := ∫ x in D.K, D.P t f x ^ 2

lemma phi_nonneg (f : Plane → ℝ) (t : ℝ≥0) : 0 ≤ D.phi f t := integral_nonneg fun x => sq_nonneg _

lemma phi_cont {f : Plane → ℝ} (hf : Continuous f) : Continuous (D.phi f) := by
  have b := Bd.of_cont (D := D) hf
  obtain ⟨M, hM⟩ := b.2
  refine continuous_of_dominated (bound := fun _ => M ^ 2) (fun t => (b.P t).sq.intOn.aestronglyMeasurable)
    (fun t => (ae_restrict_mem D.measurableSet_K).mono fun x hx => ?_) (integrable_const _)
    ((ae_restrict_mem D.measurableSet_K).mono fun x hx => (P_cont hf hx).pow 2)
  rw [Real.norm_eq_abs, abs_pow]; gcongr; exact P_abs_le t hM hx

lemma var_eq {Y : Om → ℝ} (i1 : Integrable Y PP) (i2 : Integrable (fun ω => Y ω ^ 2) PP) :
    ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((Y ω - Y ω') ^ 2) ∂PP ∂PP =
      ENNReal.ofReal (2 * ((∫ ω, Y ω ^ 2 ∂PP) - (∫ ω, Y ω ∂PP) ^ 2)) := by
  set m := ∫ ω, Y ω ∂PP with hm
  set q := ∫ ω, Y ω ^ 2 ∂PP with hq
  have h1 : ∀ ω, ∫ ω', (Y ω - Y ω') ^ 2 ∂PP = Y ω ^ 2 - 2 * m * Y ω + q := fun ω => by
    have e : ∀ ω', (Y ω - Y ω') ^ 2 = Y ω ^ 2 - 2 * Y ω * Y ω' + Y ω' ^ 2 := fun ω' => by ring
    simp only [e]
    rw [integral_add (by exact (integrable_const _).sub (i1.const_mul _)) i2, integral_sub (integrable_const _) (i1.const_mul _),
      integral_const_mul]
    simp; ring
  have i3 : ∀ ω, Integrable (fun ω' => (Y ω - Y ω') ^ 2) PP := fun ω => by
    have e : (fun ω' => (Y ω - Y ω') ^ 2) = fun ω' => Y ω ^ 2 - 2 * Y ω * Y ω' + Y ω' ^ 2 := by funext ω'; ring
    rw [e]; exact ((integrable_const _).sub (i1.const_mul _)).add i2
  have h2 : ∀ ω, ∫⁻ ω', ENNReal.ofReal ((Y ω - Y ω') ^ 2) ∂PP = ENNReal.ofReal (Y ω ^ 2 - 2 * m * Y ω + q) := fun ω => by
    rw [← h1, ofReal_integral_eq_lintegral_ofReal (i3 ω) (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [h2]
  have i4 : Integrable (fun ω => Y ω ^ 2 - 2 * m * Y ω + q) PP := (i2.sub (i1.const_mul _)).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun ω => by
    change 0 ≤ Y ω ^ 2 - 2 * m * Y ω + q; rw [← h1]; exact integral_nonneg fun _ => sq_nonneg _)]
  rw [integral_add (by exact i2.sub (i1.const_mul _)) (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul]
  congr 1; simp; ring

variable (D) in
/-- total spread at time `s` -/
noncomputable def spr (g : Plane → ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x in D.K, ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((g (D.X s x ω) - g (D.X s x ω')) ^ 2) ∂PP ∂PP

lemma spr_eq {g : Plane → ℝ} (hg : D.Bd g) (s : ℝ≥0) :
    D.spr g s = ENNReal.ofReal (2 * ((∫ x in D.K, g x ^ 2) - ∫ x in D.K, D.P s g x ^ 2)) := by
  have h1 : ∀ x ∈ D.K, ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((g (D.X s x ω) - g (D.X s x ω')) ^ 2) ∂PP ∂PP =
      ENNReal.ofReal (2 * (D.P s (fun x => g x ^ 2) x - D.P s g x ^ 2)) := fun x hx =>
    var_eq (hg.intX s hx) (hg.sq.intX s hx)
  unfold spr
  rw [setLIntegral_congr_fun D.measurableSet_K h1, ← P_integral hg.sq s, ← integral_sub (hg.sq.P s).intOn (hg.P s).sq.intOn,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
  · exact ((hg.sq.P s).sub (hg.P s).sq).intOn.const_mul 2
  · filter_upwards [ae_restrict_mem D.measurableSet_K] with x hx
    have := P_jensen hg s hx
    simp only [Pi.zero_apply]; linarith

end Dom
end Burdzy

/-! ## The loss of mean square over short times -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable {D : Dom}

/-- before touching the boundary the flow is a translate of the noise -/
lemma F_free {x : Plane} {w : Path} (cw : Continuous w) (hw : w 0 = 0) (s : ℝ≥0)
    (h : ∀ r ≤ s, x + w r ∈ D.K) : D.F s (x, w) = x + w s := by
  have S : D.Sol s x w (fun t => x + w t) (fun _ => 0) :=
    { cX := continuous_const.add cw
      mem := h
      cL := continuous_const
      mono := fun i a b _ => le_rfl
      zero := rfl
      flat := fun _ _ _ _ _ _ => rfl
      eq := fun t => by simp }
  have hx : x ∈ D.K := by have := h 0 zero_le; rwa [hw, add_zero] at this
  exact (S.eq_F hx hw).symm

/-- scaled path -/
noncomputable def sc (s : ℝ≥0) (w : Path) : Path := fun r => √(s:ℝ) • w (r / s)

lemma measurable_sc (s : ℝ≥0) : Measurable (sc s) :=
  measurable_pi_lambda _ fun t => by
    have h : Measurable fun w : Path => w (t / s) := measurable_pi_apply _
    exact meas_smul h _

/-- small times -/
noncomputable def tn (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0) + 1)
lemma tn_pos (n : ℕ) : 0 < tn n := by unfold tn; positivity
lemma tn_tendsto : Tendsto (fun n => ((tn n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [tn] using this
lemma sqrt_tn_tendsto : Tendsto (fun n => √((tn n : ℝ≥0) : ℝ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have := (Real.continuous_sqrt.tendsto 0).comp tn_tendsto
    rwa [Real.sqrt_zero] at this
  · exact (Real.sqrt_pos.2 (by exact_mod_cast tn_pos n)).ne'

lemma F_sc {x : Plane} (hx : x ∈ interior D.K) {w : Path} (cw : Continuous w) (hw : w 0 = 0) :
    ∀ᶠ n in atTop, D.F (tn n) (x, sc (tn n) w) = x + √((tn n : ℝ≥0) : ℝ) • w 1 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := 1)).exists_bound_of_continuousOn cw.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : Tendsto (fun n => √((tn n : ℝ≥0) : ℝ) * M) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.1 sqrt_tn_tendsto).1.mul_const M
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn
  have hs := tn_pos n
  have c : Continuous (sc (tn n) w) := (cw.comp (continuous_id.div_const (tn n))).const_smul (√((tn n : ℝ≥0) : ℝ))
  have := F_free (D := D) (x := x) c (by simp [sc, hw]) (tn n) fun r hr => by
    refine interior_subset (hb ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ hn
    rw [sc, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exact hM _ ⟨zero_le, (div_le_one hs).2 hr⟩
  rw [this, sc, div_self hs.ne']

variable (D) in
/-- difference quotient of two independent copies -/
noncomputable def dq (g : Plane → ℝ) (n : ℕ) (q : Plane × Om × Om) : ℝ :=
  (√((tn n : ℝ≥0) : ℝ))⁻¹ * (g (D.F (tn n) (q.1, sc (tn n) (W q.2.1))) - g (D.F (tn n) (q.1, sc (tn n) (W q.2.2))))

lemma measurable_dq {g : Plane → ℝ} (mg : Measurable g) (n : ℕ) : Measurable (D.dq g n) := by
  have m := mg.comp (D.measurable_F (tn n))
  have a1 : Measurable fun q : Plane × Om × Om => (q.1, sc (tn n) (W q.2.1)) :=
    measurable_fst.prodMk ((measurable_sc _).comp (measurable_W.comp (by fun_prop)))
  have a2 : Measurable fun q : Plane × Om × Om => (q.1, sc (tn n) (W q.2.2)) :=
    measurable_fst.prodMk ((measurable_sc _).comp (measurable_W.comp (by fun_prop)))
  have b1 := m.comp a1
  have b2 := m.comp a2
  exact (b1.sub b2).const_mul _

lemma dq_tendsto {g : Plane → ℝ} {x : Plane} (hx : x ∈ interior D.K) (hg : DifferentiableAt ℝ g x) (ω ω' : Om) :
    Tendsto (fun n => D.dq g n (x, ω, ω')) atTop (𝓝 (fderiv ℝ g x (W ω 1) - fderiv ℝ g x (W ω' 1))) := by
  have k : ∀ v : Plane, Tendsto (fun n => (√((tn n : ℝ≥0) : ℝ))⁻¹ * (g (x + √((tn n : ℝ≥0) : ℝ) • v) - g x)) atTop
      (𝓝 (fderiv ℝ g x v)) := fun v => by
    have := (hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp sqrt_tn_tendsto
    exact this
  refine ((k (W ω 1)).sub (k (W ω' 1))).congr' ?_
  filter_upwards [F_sc hx (W_cont ω) (W_zero ω), F_sc hx (W_cont ω') (W_zero ω')] with n h1 h2
  simp only [dq]
  rw [h1, h2]; ring

lemma sc_law {s : ℝ≥0} (hs : s ≠ 0) {H : Path × Path → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ ω, ∫⁻ ω', H (W ω, W ω') ∂PP ∂PP = ∫⁻ ω, ∫⁻ ω', H (sc s (W ω), sc s (W ω')) ∂PP ∂PP := by
  have m1 : Measurable fun ω => sc s (W ω) := (measurable_sc s).comp measurable_W
  have k : ∀ {V : Om → Path}, Measurable V → PP.map V = nu →
      ∫⁻ ω, ∫⁻ ω', H (V ω, V ω') ∂PP ∂PP = ∫⁻ a, ∫⁻ b, H (a, b) ∂nu ∂nu := fun {V} mV e => by
    have : ∀ a, ∫⁻ ω', H (a, V ω') ∂PP = ∫⁻ b, H (a, b) ∂nu := fun a => by
      have mm : Measurable fun b => H (a, b) := mH.comp (measurable_const.prodMk measurable_id)
      rw [← e, lintegral_map mm mV]
    simp only [this]
    rw [← e, lintegral_map (by rw [e]; exact mH.lintegral_prod_right') mV]
  rw [k measurable_W rfl, k m1 (scale_law hs)]

lemma spr_dq {g : Plane → ℝ} (mg : Measurable g) (n : ℕ) :
    ENNReal.ofReal ((tn n : ℝ≥0) : ℝ)⁻¹ * D.spr g (tn n) =
      ∫⁻ q, ENNReal.ofReal (D.dq g n q ^ 2) ∂((volume.restrict D.K).prod (PP.prod PP)) := by
  have m := measurable_dq (D := D) mg n
  have hs := tn_pos n
  have mq : Measurable fun q => ENNReal.ofReal (D.dq g n q ^ 2) := (m.pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ mq.aemeasurable]
  unfold spr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have mx : Measurable fun q : Om × Om => ENNReal.ofReal (D.dq g n (x, q) ^ 2) := mq.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ mx.aemeasurable]
  have mg' : Measurable fun w : Path => g (D.F (tn n) (x, w)) :=
    (mg.comp (D.measurable_F (tn n))).comp (measurable_const.prodMk measurable_id)
  have mH : Measurable fun q : Path × Path => ENNReal.ofReal ((g (D.F (tn n) (x, q.1)) - g (D.F (tn n) (x, q.2))) ^ 2) :=
    (((mg'.comp measurable_fst).sub (mg'.comp measurable_snd)).pow_const 2).ennreal_ofReal
  have e := sc_law hs.ne' mH
  have e' : ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((g (D.X (tn n) x ω) - g (D.X (tn n) x ω')) ^ 2) ∂PP ∂PP =
      ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((g (D.F (tn n) (x, sc (tn n) (W ω))) - g (D.F (tn n) (x, sc (tn n) (W ω')))) ^ 2) ∂PP ∂PP := e
  rw [e', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω' => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [dq]
  rw [mul_pow, inv_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]

lemma W_one (L : Plane →L[ℝ] ℝ) : Integrable (fun ω => L (W ω 1)) PP ∧ Integrable (fun ω => L (W ω 1) ^ 2) PP ∧
    ∫ ω, L (W ω 1) ∂PP = 0 ∧ ∫ ω, L (W ω 1) ^ 2 ∂PP = 2 * ‖L‖ ^ 2 := by
  have m1 : Measurable fun ω => W ω 1 := (measurable_pi_apply 1).comp measurable_W
  have e : PP.map (fun ω => W ω 1) = (stdGaussian Plane).map (fun x => √2 • x) := by
    rw [← gam_one]; unfold gam nu; rw [Measure.map_map (measurable_pi_apply _) measurable_W]; rfl
  have ms : Measurable fun x : Plane => √2 • x := by fun_prop
  have cL := L.continuous.measurable
  have i2 : MemLp (fun x => L x) 2 (stdGaussian Plane) := IsGaussian.memLp_dual (stdGaussian Plane) L 2 (by simp)
  have i1 : Integrable (fun x => L x) (stdGaussian Plane) := i2.integrable (by norm_num)
  have h0 : ∫ x, L x ∂(stdGaussian Plane) = 0 := integral_strongDual_stdGaussian L
  have h2 : ∫ x, L x ^ 2 ∂(stdGaussian Plane) = ‖L‖ ^ 2 := by
    rw [← variance_dual_stdGaussian L, variance_of_integral_eq_zero cL.aemeasurable h0]
  have t : ∀ {H : ℝ → ℝ}, Measurable H → (∫ ω, H (L (W ω 1)) ∂PP = ∫ x, H (√2 * L x) ∂(stdGaussian Plane)) ∧
      (Integrable (fun x => H (√2 * L x)) (stdGaussian Plane) → Integrable (fun ω => H (L (W ω 1))) PP) := by
    intro H mH
    have mHL : Measurable fun x => H (L x) := mH.comp cL
    constructor
    · have a : ∫ ω, H (L (W ω 1)) ∂PP = ∫ x, H (L x) ∂(PP.map fun ω => W ω 1) :=
        (integral_map m1.aemeasurable mHL.aestronglyMeasurable).symm
      rw [a, e, integral_map ms.aemeasurable mHL.aestronglyMeasurable]; simp
    · intro h
      have a : Integrable (fun x => H (L x)) (PP.map fun ω => W ω 1) := by
        rw [e, integrable_map_measure mHL.aestronglyMeasurable ms.aemeasurable]
        simpa [Function.comp_def] using h
      exact (integrable_map_measure mHL.aestronglyMeasurable m1.aemeasurable).1 a
  have sq : ∀ x, (√2 * L x) ^ 2 = 2 * L x ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt zero_le_two]
  refine ⟨(t measurable_id).2 (i1.const_mul _), (t (measurable_id.pow_const 2)).2 ?_, ?_, ?_⟩
  · simp only [id, sq]; exact i2.integrable_sq.const_mul 2
  · have := (t measurable_id).1
    simp only [id] at this
    rw [this, integral_const_mul, h0, mul_zero]
  · have := (t (measurable_id.pow_const 2)).1
    simp only [id, sq] at this
    rw [this, integral_const_mul, h2]

/-- lower bound for the loss over short times -/
lemma fatou {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) :
    4 * D.En g ≤ liminf (fun n => ENNReal.ofReal ((tn n : ℝ≥0) : ℝ)⁻¹ * D.spr g (tn n)) atTop := by
  have mg := hg.continuous.measurable
  simp only [spr_dq mg]
  refine le_trans ?_ (lintegral_liminf_le fun n => ((measurable_dq mg n).pow_const 2).ennreal_ofReal)
  have mD : Measurable (fderiv ℝ g) := measurable_fderiv ℝ g
  have h1 : ∀ᵐ q ∂((volume.restrict D.K).prod (PP.prod PP)), q.1 ∈ interior D.K ∧ DifferentiableAt ℝ g q.1 := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun x => x ∈ interior D.K ∧ DifferentiableAt ℝ g x) ?_
    have a1 : ∀ᵐ x ∂(volume.restrict D.K), x ∈ interior D.K := by
      have := D.convex_K.addHaar_frontier (volume : Measure Plane)
      have h2 : ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier D.K := measure_eq_zero_iff_ae_notMem.1 this
      filter_upwards [ae_restrict_mem D.measurableSet_K, ae_restrict_of_ae h2] with x hx hx'
      by_contra hc
      exact hx' ⟨subset_closure hx, hc⟩
    exact a1.and (ae_restrict_of_ae hg.ae_differentiableAt)
  have mL : Measurable fun q : Plane × Om × Om => ENNReal.ofReal ((fderiv ℝ g q.1 (W q.2.1 1) - fderiv ℝ g q.1 (W q.2.2 1)) ^ 2) := by
    have w1 : Measurable fun ω => W ω 1 := (measurable_pi_apply 1).comp measurable_W
    have b1 : Measurable fun q : Plane × Om × Om => W q.2.1 1 := w1.comp (by fun_prop)
    have b2 : Measurable fun q : Plane × Om × Om => W q.2.2 1 := w1.comp (by fun_prop)
    have b3 : Measurable fun q : Plane × Om × Om => fderiv ℝ g q.1 := mD.comp measurable_fst
    have c1 : Measurable fun q : Plane × Om × Om => fderiv ℝ g q.1 (W q.2.1 1) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (b3.prodMk b1)
    have c2 : Measurable fun q : Plane × Om × Om => fderiv ℝ g q.1 (W q.2.2 1) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (b3.prodMk b2)
    exact ((c1.sub c2).pow_const 2).ennreal_ofReal
  have h2 : 4 * D.En g = ∫⁻ q, ENNReal.ofReal ((fderiv ℝ g q.1 (W q.2.1 1) - fderiv ℝ g q.1 (W q.2.2 1)) ^ 2)
      ∂((volume.restrict D.K).prod (PP.prod PP)) := by
    rw [lintegral_prod _ mL.aemeasurable]
    unfold En
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun x => ?_
    have mx := mL.comp (measurable_const.prodMk measurable_id : Measurable fun q : Om × Om => (x, q))
    obtain ⟨i1, i2, e1, e2⟩ := W_one (fderiv ℝ g x)
    have := lintegral_prod _ mx.aemeasurable (μ := PP) (ν := PP)
    simp only [Function.comp_def] at this
    rw [this, var_eq i1 i2, e1, e2, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h2]
  refine lintegral_mono_ae ?_
  filter_upwards [h1] with q hq
  have t := dq_tendsto hq.1 hq.2 q.2.1 q.2.2
  have t2 := (ENNReal.continuous_ofReal.tendsto _).comp (t.pow 2)
  exact t2.liminf_eq.ge

/-- the loss is at least (almost) twice the energy, infinitely often -/
lemma loss {g : Plane → ℝ} {Λ : ℝ≥0} (hg : LipschitzWith Λ g) {c : ℝ} (hc : c < 2 * (D.En g).toReal) :
    ∃ᶠ n in atTop, c < ((tn n : ℝ≥0) : ℝ)⁻¹ * ((∫ x in D.K, g x ^ 2) - ∫ x in D.K, D.P (tn n) g x ^ 2) := by
  have hb := Bd.of_cont (D := D) hg.continuous
  intro h
  simp only [not_lt] at h
  have h1 : ∀ n, 0 ≤ ((tn n : ℝ≥0) : ℝ)⁻¹ * ((∫ x in D.K, g x ^ 2) - ∫ x in D.K, D.P (tn n) g x ^ 2) := fun n =>
    mul_nonneg (by positivity) (sub_nonneg.2 (P_l2 hb _))
  have h2 : liminf (fun n => ENNReal.ofReal ((tn n : ℝ≥0) : ℝ)⁻¹ * D.spr g (tn n)) atTop ≤ ENNReal.ofReal (2 * c) := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [h] with n hn
    rw [spr_eq hb, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have h3 := (fatou hg).trans h2
  obtain ⟨n, hn⟩ := h.exists
  have hc0 : 0 ≤ c := (h1 n).trans hn
  rw [← ENNReal.ofReal_toReal (D.En_ne_top hg), show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

end Dom
end Burdzy

/-! ## Exponential decay at the rate of the spectral gap -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable {D : Dom}

/-- slopes of the squared size -/
lemma slope_phi {f : Plane → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) (t : ℝ≥0) {g : Plane → ℝ}
    (hg : LipschitzWith Λ g) (e : ∀ x ∈ D.K, D.P t f x = g x) {r : ℝ} (hr : -2 * (D.En g).toReal < r) :
    ∃ᶠ z in 𝓝[>] (t:ℝ), slope (fun z : ℝ => D.phi f z.toNNReal) t z < r := by
  have hb := Bd.of_cont (D := D) hf.continuous
  have h := loss hg (c := -r) (by linarith)
  have T : Tendsto (fun n => (t:ℝ) + ((tn n : ℝ≥0) : ℝ)) atTop (𝓝[>] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tn_tendsto.const_add (t:ℝ), Eventually.of_forall fun n => ?_⟩
    have := tn_pos n
    have h2 : (0:ℝ) < tn n := by exact_mod_cast this
    simp only [mem_Ioi]; linarith
  refine T.frequently (h.mono fun n hn => ?_)
  have hs : (0:ℝ) < tn n := by exact_mod_cast tn_pos n
  have e1 : D.phi f ((t:ℝ) + ((tn n : ℝ≥0) : ℝ)).toNNReal = ∫ x in D.K, D.P (tn n) g x ^ 2 := by
    rw [show ((t:ℝ) + ((tn n : ℝ≥0) : ℝ)).toNNReal = tn n + t by
      rw [← NNReal.coe_add, Real.toNNReal_coe, add_comm]]
    refine setIntegral_congr_fun D.measurableSet_K fun x hx => ?_
    rw [P_add hb _ _ hx, P_congr _ e hx]
  have e2 : D.phi f ((t:ℝ)).toNNReal = ∫ x in D.K, g x ^ 2 := by
    rw [Real.toNNReal_coe]
    refine setIntegral_congr_fun D.measurableSet_K fun x hx => ?_
    rw [e x hx]
  rw [slope_def_field, e1, e2, add_sub_cancel_left, div_eq_inv_mul]
  linarith

lemma phi_cont' {f : Plane → ℝ} (hf : Continuous f) : Continuous fun z : ℝ => D.phi f z.toNNReal :=
  (phi_cont hf).comp continuous_real_toNNReal

lemma g_facts {f : Plane → ℝ} (hf : D.Bd f) (t : ℝ≥0) {g : Plane → ℝ} (e : ∀ x ∈ D.K, D.P t f x = g x) :
    ∫ x in D.K, g x = ∫ x in D.K, f x ∧ ∫ x in D.K, |g x| ≤ ∫ x in D.K, |f x| ∧ ∫ x in D.K, g x ^ 2 = D.phi f t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← P_integral hf t]; exact setIntegral_congr_fun D.measurableSet_K fun x hx => (e x hx).symm
  · refine le_trans (le_of_eq ?_) (P_l1 hf t)
    exact setIntegral_congr_fun D.measurableSet_K fun x hx => by rw [e x hx]
  · exact setIntegral_congr_fun D.measurableSet_K fun x hx => by rw [e x hx]

/-- exponential decay with the best rate -/
lemma decay {f : Plane → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) (h0 : ∫ x in D.K, f x = 0) {s t : ℝ≥0} (hst : s ≤ t) :
    D.phi f t ≤ D.phi f s * Real.exp (-(2 * D.mu) * (t - s)) := by
  have hb := Bd.of_cont (D := D) hf.continuous
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := fun z : ℝ => D.phi f z.toNNReal)
    (f' := fun z => -(2 * D.mu) * D.phi f z.toNNReal) (δ := D.phi f s) (K := -(2 * D.mu)) (ε := 0) (a := s) (b := t)
    (phi_cont' hf.continuous).continuousOn (fun z hz r hr => ?_) (by simp) (fun z hz => by simp) t ⟨by exact_mod_cast hst, le_rfl⟩
  · rw [gronwallBound_ε0] at key
    simpa using key
  · lift z to ℝ≥0 using (NNReal.coe_nonneg s).trans hz.1
    obtain ⟨g, hg, e⟩ := P_ext (D := D) hf z
    obtain ⟨a1, a2, a3⟩ := g_facts hb z e
    have gap := D.gap_lip hg (a1.trans h0)
    rw [a3] at gap
    simp only [Real.toNNReal_coe] at hr
    refine (slope_phi hf z hg e (r := r) (by linarith)).mono fun y hy => ?_
    rw [slope_def_field, div_eq_inv_mul] at hy
    exact hy

variable (D) in
noncomputable def cS : ℝ := 32 * D.dia ^ 2 + 2
variable (D) in
/-- smoothing constant -/
noncomputable def cA : ℝ := D.cS ^ 2 / D.V

/-- smoothing: the size at time one is controlled by the mean absolute value -/
lemma smoothing {f : Plane → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) (hM : 0 < ∫ x in D.K, |f x|) :
    D.phi f 1 ≤ D.cA * (∫ x in D.K, |f x|) ^ 2 := by
  have hb := Bd.of_cont (D := D) hf.continuous
  have hV := D.V_pos
  have hd := D.dia_pos
  set M := ∫ x in D.K, |f x| with hMd
  have hS : 32 * D.dia ^ 2 < D.cS := by unfold cS; linarith
  have hS2 : 2 ≤ D.cS := by unfold cS; have : 0 ≤ D.dia ^ 2 := by positivity
                            linarith
  have hS0 : 0 < D.cS := by linarith
  have hA : 0 < D.cA := by unfold cA; positivity
  set φ₀ := ∫ x in D.K, f x ^ 2 with hφ
  have hφ0 : 0 ≤ φ₀ := integral_nonneg fun x => sq_nonneg _
  -- a small starting time
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ φ₀ ≤ D.cA * M ^ 2 / a ^ 2 := by
    refine ⟨min 1 (D.cA * M ^ 2 / (φ₀ + 1)), by positivity, min_le_left _ _, ?_⟩
    set b := min 1 (D.cA * M ^ 2 / (φ₀ + 1)) with hb
    have hb0 : 0 < b := by positivity
    have h1 : b ^ 2 ≤ D.cA * M ^ 2 / (φ₀ + 1) := by
      calc b ^ 2 = b * b := sq b
        _ ≤ 1 * b := by gcongr; exact min_le_left _ _
        _ ≤ _ := by rw [one_mul]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [sq_nonneg b]
  have hex : ∀ z : ℝ, ∃ g : Plane → ℝ, LipschitzWith Λ g ∧ ∀ x ∈ D.K, D.P z.toNNReal f x = g x := fun z => P_ext hf _
  choose G hG eG using hex
  have key := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun z : ℝ => D.phi f z.toNNReal)
    (f' := fun z => -2 * (D.En (G z)).toReal) (a := a) (b := 1) (B := fun z => D.cA * M ^ 2 / z ^ 2)
    (B' := fun z => -(2 * (D.cA * M ^ 2 / z ^ 3)))
    (phi_cont' hf.continuous).continuousOn (fun z hz r hr => ?_) ?_ ?_ ?_ ?_ (x := 1) ⟨ha1, le_rfl⟩
  · simpa using key
  · have := slope_phi hf z.toNNReal (hG z) (eG z) hr
    rwa [Real.coe_toNNReal _ (ha0.le.trans hz.1)] at this
  · refine le_trans ?_ ha
    exact P_l2 hb _
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_
    have : 0 < z := ha0.trans_le hz.1
    positivity
  · intro z hz
    have hz0 : 0 < z := ha0.trans_le hz.1
    have h1 : HasDerivAt (fun z : ℝ => D.cA * M ^ 2 / z ^ 2) (-(2 * (D.cA * M ^ 2 / z ^ 3))) z := by
      have := (hasDerivAt_const z (D.cA * M ^ 2)).div (hasDerivAt_pow 2 z) (by positivity)
      refine this.congr_deriv ?_
      push_cast
      field_simp
      ring
    exact h1.hasDerivWithinAt
  · intro z hz hB
    have hz0 : 0 < z := ha0.trans_le hz.1
    have hz1 : z ≤ 1 := hz.2.le
    obtain ⟨a1, a2, a3⟩ := g_facts hb z.toNNReal (eG z)
    have hρ2 : √(2 * z / D.cS) ^ 2 = 2 * z / D.cS := Real.sq_sqrt (by positivity)
    have nash := D.nash_lip (hG z) (ρ := √(2 * z / D.cS)) (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_one.2 (by rw [div_le_one hS0]; linarith))
    rw [a3, show √(2 * z / D.cS) ^ 4 = (√(2 * z / D.cS) ^ 2) ^ 2 by ring, hρ2] at nash
    rw [hB] at nash
    set E := (D.En (G z)).toReal with hE
    have h3 : 2 * ((2 * z / D.cS) ^ 2)⁻¹ * (∫ x in D.K, |G z x|) ^ 2 / D.V ≤ 2 * ((2 * z / D.cS) ^ 2)⁻¹ * M ^ 2 / D.V := by
      have : 0 ≤ ∫ x in D.K, |G z x| := integral_nonneg fun x => abs_nonneg _
      gcongr
    have h4 : 2 * ((2 * z / D.cS) ^ 2)⁻¹ * M ^ 2 / D.V = D.cA * M ^ 2 / z ^ 2 / 2 := by
      unfold cA; field_simp; try norm_num
    have h5 : D.cA * M ^ 2 / z ^ 2 / 2 ≤ 8 * (2 * z / D.cS) * D.dia ^ 2 * E := by linarith
    have h6 : D.cA * M ^ 2 / z ^ 3 * D.cS ≤ 32 * D.dia ^ 2 * E := by
      have : D.cA * M ^ 2 / z ^ 3 * D.cS = (D.cA * M ^ 2 / z ^ 2 / 2) * (2 * D.cS / z) := by field_simp
      rw [this]
      calc _ ≤ (8 * (2 * z / D.cS) * D.dia ^ 2 * E) * (2 * D.cS / z) := by gcongr
        _ = _ := by field_simp; norm_num; ring
    have hE0 : 0 < E := by
      have : 0 < D.cA * M ^ 2 / z ^ 3 * D.cS := by positivity
      by_contra hc
      have : 32 * D.dia ^ 2 * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hc)
      linarith
    have h7 : D.cA * M ^ 2 / z ^ 3 < E := by
      have : D.cA * M ^ 2 / z ^ 3 * D.cS < E * D.cS := h6.trans_lt (by rw [mul_comm]; gcongr)
      exact lt_of_mul_lt_mul_right this hS0.le
    linarith

/-- smooth data: decay in terms of the mean absolute value -/
lemma decay_lip {f : Plane → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) (h0 : ∫ x in D.K, f x = 0) {t : ℝ≥0} (ht : 1 ≤ t) :
    D.phi f t ≤ D.cA * (∫ x in D.K, |f x|) ^ 2 * Real.exp (-(2 * D.mu) * (t - 1)) := by
  have hb := Bd.of_cont (D := D) hf.continuous
  have h1 := decay hf h0 ht
  refine h1.trans ?_
  rw [NNReal.coe_one]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases (integral_nonneg fun x => abs_nonneg _ : 0 ≤ ∫ x in D.K, |f x|).eq_or_lt with h | h
  · have e : (fun x => |f x|) =ᵐ[volume.restrict D.K] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) hb.abs.intOn).1 h.symm
    have e2 : ∫ x in D.K, f x ^ 2 = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [e] with x hx
      have : f x = 0 := abs_eq_zero.1 hx
      simp [this]
    rw [← h]
    have := P_l2 hb 1
    rw [e2] at this
    simpa [phi] using this
  · exact smoothing hf h

end Dom
end Burdzy

/-! ## Bounded measurable data -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace ContDiff
namespace Dom
variable {D : Dom}

lemma l1_l2 {h : Plane → ℝ} (hb : D.Bd h) : (∫ x in D.K, |h x|) ^ 2 ≤ D.V * ∫ x in D.K, h x ^ 2 := by
  have hV := D.V_pos
  set m := (∫ x in D.K, |h x|) / D.V with hm
  have h1 : 0 ≤ ∫ x in D.K, (|h x| - m) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (|h x| - m) ^ 2 = h x ^ 2 - 2 * m * |h x| + m ^ 2 := fun x => by rw [← sq_abs (h x)]; ring
  simp only [e] at h1
  have i1 : Integrable (fun x => h x ^ 2) (volume.restrict D.K) := hb.sq.intOn
  have i2 : Integrable (fun x => 2 * m * |h x|) (volume.restrict D.K) := hb.abs.intOn.const_mul (2 * m)
  rw [integral_add (by exact i1.sub i2) (integrable_const _), integral_sub i1 i2, integral_const_mul, setIntegral_const,
    measureReal_K, smul_eq_mul] at h1
  have h2 : ∫ x in D.K, |h x| = m * D.V := by rw [hm]; field_simp
  rw [h2] at h1 ⊢
  nlinarith

lemma dense {f : Plane → ℝ} (hf : D.Bd f) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Plane → ℝ) (Λ : ℝ≥0), LipschitzWith Λ g ∧ ∫ x in D.K, (f x - g x) ^ 2 ≤ η ^ 2 := by
  obtain ⟨M, hM⟩ := hf.2
  have m2 : MemLp f 2 (volume.restrict D.K) := MemLp.of_bound hf.1.aestronglyMeasurable M
    ((ae_restrict_mem D.measurableSet_K).mono fun x hx => hM x hx)
  obtain ⟨g, h1, h2, h3⟩ := m2.exist_eLpNorm_sub_le (by simp) (by simp) hη
  obtain ⟨Λ, hΛ⟩ := h2.lipschitzWith_of_hasCompactSupport h1 (by simp)
  refine ⟨g, Λ, hΛ, ?_⟩
  have hb : D.Bd fun x => f x - g x := hf.sub (Bd.of_cont hΛ.continuous)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hb.sq.intOn (ae_of_all _ fun x => sq_nonneg _)]
  have e : ∫⁻ x in D.K, ENNReal.ofReal ((f x - g x) ^ 2) = eLpNorm (f - g) 2 (volume.restrict D.K) ^ 2 := by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f - g) (p := 2) (μ := volume.restrict D.K) (by norm_num)
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at this
    rw [this]
    refine lintegral_congr fun x => ?_
    rw [Pi.sub_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [e, ENNReal.ofReal_pow hη.le]
  gcongr

/-- decay for bounded measurable data -/
lemma decay_bd {f : Plane → ℝ} (hf : D.Bd f) (h0 : ∫ x in D.K, f x = 0) {t : ℝ≥0} (ht : 1 ≤ t) :
    D.phi f t ≤ D.cA * (∫ x in D.K, |f x|) ^ 2 * Real.exp (-(2 * D.mu) * (t - 1)) := by
  have hV := D.V_pos
  have hA : 0 ≤ D.cA := by unfold cA; positivity
  set I := ∫ x in D.K, |f x| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  set E := Real.exp (-(2 * D.mu) * (t - 1)) with hE
  have key : ∀ η > 0, D.phi f t ≤ (1 + η) * (D.cA * (I + 2 * √D.V * η) ^ 2 * E) + (4 * η ^ 2 + 4 * η) := by
    intro η hη
    obtain ⟨g₀, Λ, hg₀, hd⟩ := dense hf hη
    have b₀ := Bd.of_cont (D := D) hg₀.continuous
    set m := (∫ x in D.K, g₀ x) / D.V with hm
    set g : Plane → ℝ := fun x => g₀ x - m with hg
    have lg : LipschitzWith Λ g := by
      have := hg₀.sub (LipschitzWith.const m)
      simpa using this
    have bg := Bd.of_cont (D := D) lg.continuous
    have g0 : ∫ x in D.K, g x = 0 := by
      rw [hg, integral_sub b₀.intOn (Bd.const m).intOn, setIntegral_const, measureReal_K, smul_eq_mul, hm]
      field_simp; ring
    have bd := hf.sub b₀
    have hmV : m ^ 2 * D.V ≤ η ^ 2 := by
      have e1 : m * D.V = -∫ x in D.K, (f x - g₀ x) := by
        rw [integral_sub hf.intOn b₀.intOn, h0, hm]; field_simp; ring
      have e2 : (m * D.V) ^ 2 ≤ D.V * η ^ 2 := by
        rw [e1, neg_sq, ← sq_abs]
        calc _ ≤ (∫ x in D.K, |f x - g₀ x|) ^ 2 := by gcongr; exact abs_integral_le_integral_abs
          _ ≤ _ := (l1_l2 bd).trans (by gcongr)
      have : D.V * (m ^ 2 * D.V) ≤ D.V * η ^ 2 := by linarith [e2, show (m * D.V) ^ 2 = D.V * (m ^ 2 * D.V) by ring]
      exact le_of_mul_le_mul_left this hV
    have b1 := hf.sub bg
    have hdist : ∫ x in D.K, (f x - g x) ^ 2 ≤ 4 * η ^ 2 := by
      calc _ ≤ ∫ x in D.K, (2 * (f x - g₀ x) ^ 2 + 2 * m ^ 2) := by
            refine integral_mono b1.sq.intOn ((bd.sq.intOn.const_mul 2).add (integrable_const _)) fun x => ?_
            simp only [hg]; nlinarith [sq_nonneg (f x - g₀ x - m)]
        _ = 2 * (∫ x in D.K, (f x - g₀ x) ^ 2) + 2 * (m ^ 2 * D.V) := by
            rw [integral_add (bd.sq.intOn.const_mul 2) (integrable_const _), integral_const_mul, setIntegral_const,
              measureReal_K, smul_eq_mul]; ring
        _ ≤ _ := by linarith
    have hl1 : ∫ x in D.K, |g x| ≤ I + 2 * √D.V * η := by
      have h1 : ∫ x in D.K, |f x - g x| ≤ 2 * √D.V * η := by
        refine le_of_sq_le_sq ?_ (by positivity)
        refine (l1_l2 b1).trans ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hV.le]
        calc _ ≤ D.V * (4 * η ^ 2) := by gcongr
          _ = _ := by ring
      have h2 : ∫ x in D.K, |g x| ≤ ∫ x in D.K, (|f x| + |f x - g x|) :=
        integral_mono bg.abs.intOn (hf.abs.intOn.add b1.abs.intOn) fun x => by
          have := abs_sub_abs_le_abs_sub (g x) (f x)
          rw [abs_sub_comm (g x) (f x)] at this
          change |g x| ≤ |f x| + |f x - g x|; linarith
      rw [integral_add hf.abs.intOn b1.abs.intOn] at h2
      linarith
    have hg2 := decay_lip lg g0 ht
    have hl0 : 0 ≤ ∫ x in D.K, |g x| := integral_nonneg fun x => abs_nonneg _
    have hg3 : D.phi g t ≤ D.cA * (I + 2 * √D.V * η) ^ 2 * E := hg2.trans (by gcongr)
    have h5 : D.phi f t ≤ (1 + η) * D.phi g t + (1 + 1 / η) * D.phi (fun x => f x - g x) t := by
      unfold phi
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((bg.P t).sq.intOn.const_mul _) ((b1.P t).sq.intOn.const_mul _)]
      refine setIntegral_mono_on (hf.P t).sq.intOn (((bg.P t).sq.intOn.const_mul _).add ((b1.P t).sq.intOn.const_mul _))
        D.measurableSet_K fun x hx => ?_
      have := sq_add_le (D.P t g x) (D.P t (fun x => f x - g x) x) hη
      rw [P_sub hf bg t hx, add_sub_cancel] at this
      rw [P_sub hf bg t hx]
      exact this
    have h6 : D.phi (fun x => f x - g x) t ≤ 4 * η ^ 2 := (P_l2 b1 t).trans hdist
    calc _ ≤ _ := h5
      _ ≤ (1 + η) * (D.cA * (I + 2 * √D.V * η) ^ 2 * E) + (1 + 1 / η) * (4 * η ^ 2) := by gcongr
      _ = _ := by field_simp
  have T : Tendsto (fun η : ℝ => (1 + η) * (D.cA * (I + 2 * √D.V * η) ^ 2 * E) + (4 * η ^ 2 + 4 * η)) (𝓝[>] 0)
      (𝓝 ((1 + 0) * (D.cA * (I + 2 * √D.V * 0) ^ 2 * E) + (4 * 0 ^ 2 + 4 * 0))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)
  have := ge_of_tendsto T (eventually_mem_nhdsWithin.mono fun η hη => key η hη)
  simpa using this

/-- decay of the mean absolute value -/
lemma decay_l1 {f : Plane → ℝ} (hf : D.Bd f) (h0 : ∫ x in D.K, f x = 0) {t : ℝ≥0} (ht : 1 ≤ t) :
    ∫ x in D.K, |D.P t f x| ≤ √(D.V * D.cA) * (∫ x in D.K, |f x|) * Real.exp (-D.mu * (t - 1)) := by
  have hV := D.V_pos
  have hA : 0 ≤ D.cA := by unfold cA; positivity
  have hI0 : 0 ≤ ∫ x in D.K, |f x| := integral_nonneg fun x => abs_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (l1_l2 (hf.P t)).trans ?_
  have := decay_bd hf h0 ht
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  calc _ ≤ D.V * (D.cA * (∫ x in D.K, |f x|) ^ 2 * Real.exp (-(2 * D.mu) * (t - 1))) := by gcongr; exact this
    _ = _ := by rw [show -(2 * D.mu) * ((t:ℝ) - 1) = ((2:ℕ):ℝ) * (-D.mu * (t - 1)) by push_cast; ring]; ring

end Dom
end Burdzy

/-! ## Total variation for almost every starting point -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped BigOperators NNReal ENNReal RealInnerProductSpace symmDiff
namespace Dom
variable (D : Dom)

/-- share of the area -/
noncomputable def un (A : Set Plane) : ℝ := (volume.restrict D.K).real A / D.V

/-- law at time `t` -/
noncomputable def law (t : ℝ≥0) (x : Plane) : Measure Plane := PP.map (D.X t x)
instance (t : ℝ≥0) (x : Plane) : IsProbabilityMeasure (D.law t x) :=
  Measure.isProbabilityMeasure_map (D.measurable_X' t x).aemeasurable

noncomputable def prt (j : ℕ) : Finset (Set Plane) := (finite_countablePartition Plane j).toFinset

lemma prt_meas {j : ℕ} {A : Set Plane} (hA : A ∈ prt j) : MeasurableSet A :=
  measurableSet_countablePartition j ((finite_countablePartition Plane j).mem_toFinset.1 hA)

lemma prt_disj (j : ℕ) : (prt j : Set (Set Plane)).PairwiseDisjoint id := fun _ hA _ hB h =>
  disjoint_countablePartition ((finite_countablePartition Plane j).mem_toFinset.1 hA)
    ((finite_countablePartition Plane j).mem_toFinset.1 hB) h

variable {D}

lemma un_nonneg (A : Set Plane) : 0 ≤ D.un A := div_nonneg measureReal_nonneg D.V_pos.le

lemma sum_real {ρ : Measure Plane} [IsFiniteMeasure ρ] {j : ℕ} {S : Finset (Set Plane)} (hS : S ⊆ prt j) :
    ρ.real (⋃₀ (S : Set (Set Plane))) = ∑ A ∈ S, ρ.real A := by
  rw [sUnion_eq_biUnion]
  exact measureReal_biUnion_finset ((prt_disj j).subset (by exact_mod_cast hS)) fun A hA => prt_meas (hS hA)

lemma sum_un (j : ℕ) : ∑ A ∈ prt j, D.un A = 1 := by
  have h := sum_real (ρ := volume.restrict D.K) (Finset.Subset.refl (prt j))
  have e : (⋃₀ ((prt j : Finset (Set Plane)) : Set (Set Plane))) = univ := by
    rw [prt, Set.Finite.coe_toFinset]; exact sUnion_countablePartition Plane j
  unfold un
  rw [← Finset.sum_div, ← h, e, measureReal_restrict_apply_univ, measureReal_K, div_self D.V_pos.ne']

lemma P_ind (t : ℝ≥0) (x : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    D.P t (A.indicator 1) x = (D.law t x).real A := by
  have m := D.measurable_X' t x
  have e : (fun ω => A.indicator (1 : Plane → ℝ) (D.X t x ω)) = (D.X t x ⁻¹' A).indicator 1 := rfl
  unfold P law
  rw [e, integral_indicator_one (m hA), map_measureReal_apply m hA]

variable (D) in
/-- distance to equilibrium on a partition -/
noncomputable def FF (j N : ℕ) (x : Plane) : ℝ := ∑ A ∈ prt j, |D.P N (A.indicator 1) x - D.un A|

lemma bd_ind {A : Set Plane} (hA : MeasurableSet A) : D.Bd (A.indicator (1 : Plane → ℝ)) :=
  ⟨measurable_one.indicator hA, 1, fun x _ => by by_cases h : x ∈ A <;> simp [h]⟩

variable (D) in
noncomputable def cB : ℝ := √(D.V * D.cA) * (2 * D.V)

lemma FF_nonneg (j N : ℕ) (x : Plane) : 0 ≤ D.FF j N x := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma cell {A : Set Plane} (hA : MeasurableSet A) {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun x => |D.P N (A.indicator 1) x - D.un A|) D.K ∧
    ∫ x in D.K, |D.P N (A.indicator 1) x - D.un A| ≤ D.cB * D.un A * Real.exp (-D.mu * (N - 1)) := by
  have hV := D.V_pos
  have b := bd_ind (D := D) hA
  have bc := Bd.const (D := D) (D.un A)
  have hi : ∫ x in D.K, A.indicator (1 : Plane → ℝ) x = D.un A * D.V := by
    rw [integral_indicator_one hA]; unfold un; field_simp
  have h0 : ∫ x in D.K, (A.indicator (1 : Plane → ℝ) x - D.un A) = 0 := by
    rw [integral_sub b.intOn bc.intOn, setIntegral_const, measureReal_K, smul_eq_mul, hi]; ring
  have e : ∀ x ∈ D.K, D.P N (fun x => A.indicator (1 : Plane → ℝ) x - D.un A) x = D.P N (A.indicator 1) x - D.un A :=
    fun x hx => by rw [P_sub b bc _ hx, P_const]
  have h1 := decay_l1 (b.sub bc) h0 (t := (N:ℝ≥0)) (by exact_mod_cast hN)
  have h2 : ∫ x in D.K, |A.indicator (1 : Plane → ℝ) x - D.un A| ≤ 2 * D.V * D.un A := by
    calc _ ≤ ∫ x in D.K, (A.indicator (1 : Plane → ℝ) x + D.un A) := by
          refine integral_mono (b.sub bc).abs.intOn (b.intOn.add bc.intOn) fun x => ?_
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg (un_nonneg A), abs_of_nonneg (indicator_nonneg (f := (1 : Plane → ℝ)) (fun _ _ => zero_le_one) _)]
      _ = _ := by rw [integral_add b.intOn bc.intOn, setIntegral_const, measureReal_K, smul_eq_mul, hi]; ring
  refine ⟨((b.P N).sub bc).abs.intOn, ?_⟩
  rw [setIntegral_congr_fun D.measurableSet_K fun x hx => by rw [← e x hx]]
  refine h1.trans ?_
  unfold cB
  calc _ ≤ √(D.V * D.cA) * (2 * D.V * D.un A) * Real.exp (-D.mu * (N - 1)) := by
        rw [NNReal.coe_natCast]; gcongr
    _ = _ := by ring

lemma measurable_FF (j N : ℕ) : Measurable (D.FF j N) := by
  unfold FF
  exact Finset.measurable_fun_sum _ fun A hA =>
    (((bd_ind (prt_meas hA)).P N).sub (Bd.const (D.un A))).abs.1

lemma FF_int (j : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ x in D.K, ENNReal.ofReal (D.FF j N x) ≤ ENNReal.ofReal (D.cB * Real.exp (-D.mu * (N - 1))) := by
  have i := fun A (hA : A ∈ prt j) => (cell (D := D) (prt_meas hA) hN)
  have i1 : IntegrableOn (D.FF j N) D.K := integrable_finsetSum _ fun A hA => (i A hA).1
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => FF_nonneg j N x)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold FF
  rw [integral_finsetSum _ fun A hA => (i A hA).1]
  refine (Finset.sum_le_sum fun A hA => (i A hA).2).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_un, mul_one]

variable (D) in
/-- weights -/
noncomputable def wt (N : ℕ) : ℝ := Real.exp (D.mu * N) / ((N:ℝ) + 1) ^ 2

lemma wt_pos (N : ℕ) : 0 < D.wt N := by unfold wt; positivity

variable (D) in
noncomputable def LL (N : ℕ) (x : Plane) : ℝ≥0∞ := liminf (fun j => ENNReal.ofReal (D.FF j N x)) atTop

lemma measurable_LL (N : ℕ) : Measurable (D.LL N) :=
  Measurable.liminf fun j => (measurable_FF j N).ennreal_ofReal

lemma good_ae : ∀ᵐ x ∂(volume.restrict D.K), ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → D.LL N x ≤ ENNReal.ofReal (C / D.wt N) := by
  have hB : 0 ≤ D.cB := by unfold cB; have := D.V_pos; positivity
  have h1 : ∀ N : ℕ, ∫⁻ x in D.K, ENNReal.ofReal (D.wt (N+1)) * D.LL (N+1) x ≤
      ENNReal.ofReal (D.cB * Real.exp D.mu * (1 / (((N+1 : ℕ):ℝ) + 1) ^ 2)) := fun N => by
    rw [lintegral_const_mul _ (measurable_LL _)]
    have : ∫⁻ x in D.K, D.LL (N+1) x ≤ ENNReal.ofReal (D.cB * Real.exp (-D.mu * (((N+1 : ℕ):ℝ) - 1))) := by
      refine (lintegral_liminf_le fun j => (measurable_FF j _).ennreal_ofReal).trans ?_
      exact liminf_le_of_frequently_le' (Eventually.of_forall fun j => FF_int j (Nat.le_add_left 1 N)).frequently
    refine (mul_le_mul le_rfl this zero_le zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (wt_pos _).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold wt
    rw [show Real.exp D.mu = Real.exp (D.mu * ((N+1:ℕ):ℝ)) * Real.exp (-D.mu * (((N+1 : ℕ):ℝ) - 1)) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  have hs : Summable fun N : ℕ => D.cB * Real.exp D.mu * (1 / (((N+1 : ℕ):ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow (p := 2).2 one_lt_two)
    refine this.congr fun N => ?_
    push_cast; ring_nf
  have h2 : ∫⁻ x in D.K, ∑' N : ℕ, ENNReal.ofReal (D.wt (N+1)) * D.LL (N+1) x ≠ ∞ := by
    rw [lintegral_tsum fun N => ((measurable_LL _).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have m : Measurable fun x => ∑' N : ℕ, ENNReal.ofReal (D.wt (N+1)) * D.LL (N+1) x :=
    Measurable.tsum fun N => (measurable_LL _).const_mul _
  filter_upwards [ae_lt_top m h2] with x hx
  refine ⟨(∑' N : ℕ, ENNReal.ofReal (D.wt (N+1)) * D.LL (N+1) x).toReal, ENNReal.toReal_nonneg, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h3 : ENNReal.ofReal (D.wt (M+1)) * D.LL (M+1) x ≤ ∑' N : ℕ, ENNReal.ofReal (D.wt (N+1)) * D.LL (N+1) x :=
    ENNReal.le_tsum M
  rw [ENNReal.ofReal_div_of_pos (wt_pos _), ENNReal.ofReal_toReal hx.ne,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using wt_pos _)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3

/-- on sets of a partition level -/
lemma lev_le {x : Plane} {N j : ℕ} {A : Set Plane} (hA : MeasurableSet[countableFiltration Plane j] A) :
    |(D.law N x).real A - D.un A| ≤ D.FF j N x := by
  obtain ⟨S, hS, rfl⟩ := (measurableSet_generateFrom_countablePartition_iff j A).1 hA
  have hS' : S ⊆ prt j := fun B hB => (finite_countablePartition Plane j).mem_toFinset.2 (hS hB)
  unfold un
  rw [sum_real hS', sum_real hS', Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold FF
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS' fun _ _ _ => abs_nonneg _).trans' (le_of_eq ?_)
  exact Finset.sum_congr rfl fun B hB => by rw [P_ind _ _ (prt_meas (hS' hB))]; rfl

/-- all sets which appear in some partition level -/
def lev : Set (Set Plane) := {A | ∃ j, MeasurableSet[countableFiltration Plane j] A}

lemma lev_ring : IsSetRing lev where
  empty_mem := ⟨0, @MeasurableSet.empty _ (countableFiltration Plane 0)⟩
  union_mem := by
    rintro s t ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, ((countableFiltration Plane).mono (le_max_left i j) _ hi).union
      ((countableFiltration Plane).mono (le_max_right i j) _ hj)⟩
  sdiff_mem := by
    rintro s t ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, ((countableFiltration Plane).mono (le_max_left i j) _ hi).diff
      ((countableFiltration Plane).mono (le_max_right i j) _ hj)⟩

lemma lev_gen : (inferInstance : MeasurableSpace Plane) = generateFrom lev := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · conv_lhs => rw [← iSup_countableFiltration Plane]
    exact iSup_le fun j s hs => measurableSet_generateFrom ⟨j, hs⟩
  · rintro s ⟨j, hs⟩
    exact (countableFiltration Plane).le j s hs

lemma lev_bound {x : Plane} {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : D.LL N x ≤ ENNReal.ofReal B) {A : Set Plane} (hA : A ∈ lev) :
    |(D.law N x).real A - D.un A| ≤ B := by
  obtain ⟨j, hj⟩ := hA
  refine (ENNReal.ofReal_le_ofReal_iff hB).1 (le_trans ?_ h)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  exact ENNReal.ofReal_le_ofReal (lev_le ((countableFiltration Plane).mono hi _ hj))

lemma all_bound {x : Plane} {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : D.LL N x ≤ ENNReal.ofReal B) {A : Set Plane}
    (hA : MeasurableSet A) : |(D.law N x).real A - D.un A| ≤ B := by
  have hV := D.V_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ρ : Measure Plane := D.law N x + volume.restrict D.K with hρ
  set η : ℝ := ε / (1 + 1 / D.V) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨T, hT, hTA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ρ) lev_ring
    ⟨{univ}, by simp, by simpa using ⟨0, @MeasurableSet.univ _ (countableFiltration Plane 0)⟩, by simp⟩ lev_gen hA
    (ENNReal.ofReal_pos.2 hη0)
  have mT : MeasurableSet T := by obtain ⟨j, hj⟩ := hT; exact (countableFiltration Plane).le j _ hj
  have k : ∀ (κ : Measure Plane) [IsFiniteMeasure κ], κ ≤ ρ → |κ.real A - κ.real T| ≤ η := fun κ _ hκ => by
    rw [abs_sub_comm]
    refine (abs_measureReal_sub_le_measureReal_symmDiff mT.nullMeasurableSet hA.nullMeasurableSet).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal hη0.le ((hκ _).trans hTA.le)
  have k1 := k (D.law N x) (Measure.le_add_right le_rfl)
  have k2 := k (volume.restrict D.K) (Measure.le_add_left le_rfl)
  have k3 : |D.un A - D.un T| ≤ η / D.V := by
    unfold un; rw [← sub_div, abs_div, abs_of_pos hV]; gcongr
  have k4 := lev_bound hB h hT
  have e : (D.law N x).real A - D.un A = ((D.law N x).real A - (D.law N x).real T) + ((D.law N x).real T - D.un T) - (D.un A - D.un T) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have : η + η / D.V = ε := by rw [hη]; field_simp
  linarith

variable (D) in
/-- starting points from which equilibrium is approached at the best rate -/
def Good (x : Plane) : Prop := x ∈ D.K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A, MeasurableSet A →
  |(D.law N x).real A - D.un A| ≤ C * ((N:ℝ) + 1) ^ 2 * Real.exp (-D.mu * N)

lemma good_ae' : ∀ᵐ x ∂(volume.restrict D.K), D.Good x := by
  filter_upwards [good_ae, ae_restrict_mem D.measurableSet_K] with x ⟨C, hC, h⟩ hx
  refine ⟨hx, C, hC, fun N hN A hA => ?_⟩
  refine (all_bound (div_nonneg hC (wt_pos N).le) (h N hN) hA).trans (le_of_eq ?_)
  unfold wt
  rw [neg_mul, Real.exp_neg]; field_simp

/-- two different good starting points -/
lemma exists_good : ∃ x y, x ≠ y ∧ D.Good x ∧ D.Good y := by
  have h : volume {x | x ∈ D.K ∧ ¬ D.Good x} = 0 := by
    have := (ae_restrict_iff' D.measurableSet_K).1 (good_ae' (D := D))
    rw [ae_iff] at this
    simpa using this
  have hp : 0 < volume {x | D.Good x} := by
    by_contra hc
    have h0 : volume {x | D.Good x} = 0 := le_antisymm (not_lt.1 hc) zero_le
    have : volume D.K ≤ 0 := by
      calc _ ≤ volume ({x | x ∈ D.K ∧ ¬ D.Good x} ∪ {x | D.Good x}) := measure_mono fun x hx => by
            by_cases g : D.Good x
            exacts [Or.inr g, Or.inl ⟨hx, g⟩]
        _ ≤ _ := (measure_union_le _ _).trans (by rw [h, h0, add_zero])
    exact absurd D.vol_K_pos (not_lt.2 this)
  have hnt : ¬ {x | D.Good x}.Subsingleton := fun hs => hp.ne' (hs.measure_zero _)
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.1 hnt
  exact ⟨x, y, hxy, hx, hy⟩

end Dom
end Burdzy

/-! ## Common parts of two laws -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable (D : Dom)

/-- one step of the transition on measures -/
noncomputable def T (m : Measure Plane) : Measure Plane := (m.prod PP).map (fun p => D.X 1 p.1 p.2)

instance (m : Measure Plane) [IsFiniteMeasure m] : IsFiniteMeasure (D.T m) := by unfold T; infer_instance

lemma T_lint (m : Measure Plane) [SFinite m] {G : Plane → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, G z ∂(D.T m) = ∫⁻ z, ∫⁻ ω, G (D.X 1 z ω) ∂PP ∂m := by
  unfold T
  rw [lintegral_map mG (D.measurable_X 1)]
  exact lintegral_prod _ (mG.comp (D.measurable_X 1)).aemeasurable

lemma T_add (m m' : Measure Plane) [SFinite m] [SFinite m'] : D.T (m + m') = D.T m + D.T m' := by
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  rw [lintegral_add_measure, T_lint _ _ mG, T_lint _ _ mG, T_lint _ _ mG, lintegral_add_measure]

lemma T_univ (m : Measure Plane) [SFinite m] : D.T m univ = m univ := by
  rw [← lintegral_one, T_lint _ _ measurable_const]; simp

lemma T_mono {m m' : Measure Plane} [IsFiniteMeasure m] [IsFiniteMeasure m'] (h : m ≤ m') : D.T m ≤ D.T m' := by
  have e := Measure.sub_add_cancel_of_le h
  rw [← e, T_add]
  exact Measure.le_add_left le_rfl

variable {D}
lemma T_law {x : Plane} (hx : x ∈ D.K) (N : ℕ) : D.T (D.law N x) = D.law ((N+1 : ℕ):ℝ≥0) x := by
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  have m1 := D.measurable_X' (N:ℝ≥0) x
  have m2 := D.measurable_X' ((N+1 : ℕ):ℝ≥0) x
  have m3 : Measurable fun z => ∫⁻ ω, G (D.X 1 z ω) ∂PP := (mG.comp (D.measurable_X 1)).lintegral_prod_right'
  rw [T_lint _ _ mG]
  unfold law
  rw [lintegral_map m3 m1, lintegral_map mG m2]
  have := D.X_markov hx N 1 (Φ := fun _ => ()) measurable_const (H := fun q => G q.2) (mG.comp measurable_snd)
  rw [show ((N+1 : ℕ):ℝ≥0) = N + 1 by push_cast; rfl]
  exact this.symm

variable (D) in
/-- common part of the two laws -/
noncomputable def cm (x y : Plane) (N : ℕ) : Measure Plane := D.law N x ⊓ D.law N y
lemma cm_comm (x y : Plane) (N : ℕ) : D.cm x y N = D.cm y x N := inf_comm _ _
lemma cm_le (x y : Plane) (N : ℕ) : D.cm x y N ≤ D.law N x := inf_le_left
instance (x y : Plane) (N : ℕ) : IsFiniteMeasure (D.cm x y N) := isFiniteMeasure_of_le _ (cm_le x y N)

variable (D) in
/-- newly common part -/
noncomputable def ev (x y : Plane) : ℕ → Measure Plane
  | 0 => D.cm x y 0
  | N + 1 => D.cm x y (N + 1) - D.T (D.cm x y N)

lemma ev_comm (x y : Plane) (N : ℕ) : D.ev x y N = D.ev y x N := by
  cases N <;> simp only [ev, cm_comm x y]

variable (D) in
/-- part of the law not yet common -/
noncomputable def rs (x y : Plane) (N : ℕ) : Measure Plane := D.law N x - D.cm x y N

variable (D) in
noncomputable def pre (x y : Plane) : ℕ → Measure Plane
  | 0 => D.law ((0:ℕ):ℝ≥0) x
  | N + 1 => D.T (D.rs x y N)

instance (x y : Plane) (N : ℕ) : IsFiniteMeasure (D.rs x y N) := by unfold rs; infer_instance
instance (x y : Plane) (N : ℕ) : IsFiniteMeasure (D.ev x y N) := by cases N <;> (unfold ev; infer_instance)
instance (x y : Plane) (N : ℕ) : IsFiniteMeasure (D.pre x y N) := by cases N <;> (unfold pre; infer_instance)

lemma rs_add (x y : Plane) (N : ℕ) : D.rs x y N + D.cm x y N = D.law N x :=
  Measure.sub_add_cancel_of_le (cm_le x y N)

lemma cancel {m m' k : Measure Plane} [IsFiniteMeasure k] (h : m + k = m' + k) : m = m' := by
  ext A hA
  have := congrArg (fun q : Measure Plane => q A) h
  simp only [Measure.add_apply] at this
  exact (ENNReal.add_left_inj (measure_ne_top k A)).1 this

lemma split {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (N : ℕ) : D.rs x y N + D.ev x y N = D.pre x y N := by
  cases N with
  | zero => exact rs_add x y 0
  | succ N =>
    have h1 : D.T (D.cm x y N) ≤ D.cm x y (N+1) := by
      refine le_inf ?_ ?_
      · rw [← T_law hx]; exact D.T_mono (cm_le x y N)
      · rw [← T_law hy]; exact D.T_mono inf_le_right
    refine cancel (k := D.T (D.cm x y N)) ?_
    simp only [ev, pre]
    rw [add_assoc, Measure.sub_add_cancel_of_le h1, rs_add, ← T_add, rs_add, T_law hx]

/-- the remaining mass is controlled by the largest difference of probabilities -/
lemma rs_le {x y : Plane} {N : ℕ} {B : ℝ} (h : ∀ A, MeasurableSet A → |(D.law N x).real A - (D.law N y).real A| ≤ B) :
    D.rs x y N univ ≤ ENNReal.ofReal B := by
  obtain ⟨S, mS, h1, h2⟩ := hahn_decomposition (D.law N x) (D.law N y)
  have hc : (D.law N x).restrict Sᶜ + (D.law N y).restrict S ≤ D.cm x y N := by
    refine le_inf (Measure.le_iff.2 fun A hA => ?_) (Measure.le_iff.2 fun A hA => ?_)
    · rw [Measure.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, ← measure_inter_add_sdiff A mS, add_comm]
      exact add_le_add (h1 _ (hA.inter mS) inter_subset_right) (le_of_eq (by rw [Set.sdiff_eq]))
    · rw [Measure.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, ← measure_inter_add_sdiff A mS, add_comm]
      rw [Set.sdiff_eq]
      exact add_le_add le_rfl (h2 _ (hA.inter mS.compl) inter_subset_right)
  have h3 := hc univ
  rw [Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h3
  have h4 : D.rs x y N univ + D.cm x y N univ = D.law N x univ := by rw [← Measure.add_apply, rs_add]
  have h5 : D.law N x univ = D.law N x S + D.law N x Sᶜ := (measure_add_measure_compl mS).symm
  have h6 : D.law N x S ≤ D.law N y S + ENNReal.ofReal B := by
    have hh := (le_abs_self _).trans (h S mS)
    have hB : 0 ≤ B := (abs_nonneg _).trans (h S mS)
    rw [← ofReal_measureReal (μ := D.law N x), ← ofReal_measureReal (μ := D.law N y), ← ENNReal.ofReal_add measureReal_nonneg hB]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h7 : D.rs x y N univ + D.cm x y N univ ≤ ENNReal.ofReal B + D.cm x y N univ := by
    rw [h4, h5]
    calc _ ≤ (D.law N y S + ENNReal.ofReal B) + D.law N x Sᶜ := by gcongr
      _ = ENNReal.ofReal B + (D.law N x Sᶜ + D.law N y S) := by ring
      _ ≤ _ := by gcongr
  exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 h7

variable (D) in
/-- meeting probabilities -/
noncomputable def rr (x y : Plane) (N : ℕ) (z : Plane) : ℝ≥0∞ := min 1 ((D.ev x y N).rnDeriv (D.pre x y N) z)
lemma rr_le (x y : Plane) (N : ℕ) (z : Plane) : D.rr x y N z ≤ 1 := min_le_left _ _
lemma measurable_rr (x y : Plane) (N : ℕ) : Measurable (D.rr x y N) := measurable_const.min (Measure.measurable_rnDeriv _ _)

lemma ev_eq {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (N : ℕ) :
    (D.pre x y N).withDensity (D.rr x y N) = D.ev x y N := by
  have hle : D.ev x y N ≤ D.pre x y N := by rw [← split hx hy]; exact Measure.le_add_left le_rfl
  have h1 := Measure.rnDeriv_le_one_of_le hle
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite (D.ev x y N) (D.pre x y N)
  have h2 := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)
  conv_rhs => rw [← h2]
  refine withDensity_congr_ae ?_
  filter_upwards [h1] with z hz
  exact min_eq_right hz

lemma rs_eq {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (N : ℕ) :
    (D.pre x y N).withDensity (fun z => 1 - D.rr x y N z) = D.rs x y N := by
  refine cancel (k := D.ev x y N) ?_
  rw [split hx hy]
  conv_lhs => rw [← ev_eq hx hy]
  have m := measurable_rr (D := D) x y N
  rw [← withDensity_add_right _ m]
  have : (fun z => 1 - D.rr x y N z) + D.rr x y N = 1 := by
    funext z; exact tsub_add_cancel_of_le (rr_le x y N z)
  rw [this, withDensity_one]

end Dom
end Burdzy

/-! ## Meeting probabilities -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable (D : Dom)

/-- probability of not having met before step `N`, along a path -/
noncomputable def SV (x y : Plane) : ℕ → Path → ℝ≥0∞
  | 0, _ => 1
  | N + 1, w => SV x y N w * (1 - D.rr x y N (D.F N (x, w)))

lemma measurable_SV (x y : Plane) (N : ℕ) : Measurable (D.SV x y N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    have m : Measurable fun w : Path => D.F N (x, w) := (D.measurable_F _).comp (measurable_const.prodMk measurable_id)
    exact ih.mul (measurable_const.sub ((measurable_rr x y N).comp m))

lemma SV_stop (x y : Plane) (N : ℕ) (t : ℝ≥0) (h : ∀ j < N, (j:ℝ≥0) ≤ t) (w : Path) :
    D.SV x y N (stop t w) = D.SV x y N w := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [SV]
    rw [ih fun j hj => h j (by omega), D.F_stop (h N (by omega))]

variable {D}

lemma pre_law {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (N : ℕ) {G : Plane → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ ω, D.SV x y N (W ω) * G (D.X N x ω) ∂PP = ∫⁻ z, G z ∂(D.pre x y N) := by
  induction N generalizing G with
  | zero =>
    simp only [SV, one_mul, pre, law]
    rw [lintegral_map mG (D.measurable_X' _ x)]
  | succ N ih =>
    have mS := D.measurable_SV x y (N+1)
    have mr := measurable_rr (D := D) x y N
    have mH : Measurable fun q : ℝ≥0∞ × Plane => q.1 * G q.2 := measurable_fst.mul (mG.comp measurable_snd)
    have k := D.X_markov hx N 1 mS mH
    have mG' : Measurable fun z => ∫⁻ ω, G (D.X 1 z ω) ∂PP := (mG.comp (D.measurable_X 1)).lintegral_prod_right'
    have st : ∀ ω, D.SV x y (N+1) (stop (N:ℝ≥0) (W ω)) = D.SV x y (N+1) (W ω) := fun ω =>
      D.SV_stop x y (N+1) N (fun j hj => by exact_mod_cast Nat.lt_succ_iff.1 hj) _
    simp only [st] at k
    rw [show ((N+1 : ℕ):ℝ≥0) = N + 1 by push_cast; rfl, k]
    have e : ∀ ω, ∫⁻ ω', D.SV x y (N+1) (W ω) * G (D.X 1 (D.X N x ω) ω') ∂PP =
        D.SV x y N (W ω) * ((1 - D.rr x y N (D.X N x ω)) * ∫⁻ ω', G (D.X 1 (D.X N x ω) ω') ∂PP) := fun ω => by
      have mg : Measurable fun ω' => G (D.X 1 (D.X N x ω) ω') := mG.comp (D.measurable_X' 1 _)
      rw [lintegral_const_mul _ mg, ← mul_assoc]; rfl
    simp only [e]
    rw [ih (G := fun z => (1 - D.rr x y N z) * ∫⁻ ω', G (D.X 1 z ω') ∂PP) ((measurable_const.sub mr).mul mG')]
    have md : Measurable fun z => 1 - D.rr x y N z := measurable_const.sub mr
    change _ = ∫⁻ z, G z ∂(D.T (D.rs x y N))
    rw [T_lint _ _ mG, ← rs_eq hx hy, lintegral_withDensity_eq_lintegral_mul _ md mG']
    rfl

lemma SV_add {x y : Plane} (N : ℕ) (w : Path) :
    D.SV x y N w * D.rr x y N (D.F N (x, w)) + D.SV x y (N+1) w = D.SV x y N w := by
  simp only [SV]
  rw [← mul_add, add_tsub_cancel_of_le (rr_le _ _ _ _), mul_one]

lemma SV_sum {x y : Plane} (n m : ℕ) (w : Path) :
    ∑ k ∈ Finset.range m, D.SV x y (n+k) w * D.rr x y (n+k) (D.F ((n+k : ℕ):ℝ≥0) (x, w)) + D.SV x y (n+m) w = D.SV x y n w := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_assoc, ← add_assoc n m 1, SV_add, ih]

variable (D) in
/-- probability of meeting at step `N`, along the noise -/
noncomputable def qq (x y : Plane) (N : ℕ) (ω : Om) : ℝ≥0∞ := D.SV x y N (W ω) * D.rr x y N (D.X N x ω)

lemma measurable_qq (x y : Plane) (N : ℕ) : Measurable (D.qq x y N) :=
  ((D.measurable_SV x y N).comp measurable_W).mul ((measurable_rr x y N).comp (D.measurable_X' _ x))

lemma SV_int {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (N : ℕ) : ∫⁻ ω, D.SV x y (N+1) (W ω) ∂PP = D.rs x y N univ := by
  have := pre_law hx hy (N+1) (G := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_one] at this
  rw [this]; exact D.T_univ _

lemma tail_le (x y : Plane) (n : ℕ) (ω : Om) : ∑' k, D.qq x y (n+k) ω ≤ D.SV x y n (W ω) := by
  refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
  rw [← SV_sum n m]; exact le_self_add

lemma qq_total {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (h : Tendsto (fun N => D.rs x y N univ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂PP, ∑' k, D.qq x y k ω = 1 := by
  have m : Measurable fun ω => 1 - ∑' k, D.qq x y k ω := measurable_const.sub (Measurable.tsum fun k => measurable_qq x y k)
  have h1 : ∫⁻ ω, (1 - ∑' k, D.qq x y k ω) ∂PP = 0 := by
    refine le_antisymm (ge_of_tendsto' h fun N => ?_) zero_le
    rw [← SV_int hx hy]
    refine lintegral_mono fun ω => ?_
    rw [tsub_le_iff_left]
    have := SV_sum (D := D) (x := x) (y := y) 0 (N+1) (W ω)
    simp only [zero_add] at this
    calc (1:ℝ≥0∞) = D.SV x y 0 (W ω) := rfl
      _ = _ := this.symm
      _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum (f := fun k => D.qq x y k ω) _
  filter_upwards [(lintegral_eq_zero_iff m).1 h1] with ω hω
  refine le_antisymm ?_ (tsub_eq_zero_iff_le.1 hω)
  have := tail_le (D := D) x y 0 ω
  simpa [SV] using this

variable (D) in
/-- joint law of the meeting step, the meeting place and the noise -/
noncomputable def rh (x y : Plane) : Measure ((ℕ × Plane) × Om) :=
  Measure.sum fun N => (PP.withDensity (D.qq x y N)).map fun ω => ((N, D.X N x ω), ω)

lemma measurable_tag (x : Plane) (N : ℕ) : Measurable fun ω => (((N, D.X N x ω), ω) : (ℕ × Plane) × Om) :=
  (measurable_const.prodMk (D.measurable_X' _ x)).prodMk measurable_id

lemma rh_lint (x y : Plane) {G : (ℕ × Plane) × Om → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ p, G p ∂(D.rh x y) = ∑' N, ∫⁻ ω, D.qq x y N ω * G ((N, D.X N x ω), ω) ∂PP := by
  unfold rh
  rw [lintegral_sum_measure]
  refine tsum_congr fun N => ?_
  have mt : Measurable fun ω => G ((N, D.X N x ω), ω) := mG.comp (measurable_tag x N)
  rw [lintegral_map mG (measurable_tag x N), lintegral_withDensity_eq_lintegral_mul _ (measurable_qq x y N) mt]
  rfl

lemma rh_fst_lint {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) {G : ℕ × Plane → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ p, G p ∂(D.rh x y).fst = ∑' N, ∫⁻ z, G (N, z) ∂(D.ev x y N) := by
  have mf : Measurable fun p : (ℕ × Plane) × Om => G p.1 := mG.comp measurable_fst
  rw [Measure.fst, lintegral_map mG measurable_fst, rh_lint x y mf]
  refine tsum_congr fun N => ?_
  have mN : Measurable fun z => G (N, z) := mG.comp (measurable_const.prodMk measurable_id)
  have mr := measurable_rr (D := D) x y N
  rw [← ev_eq hx hy, lintegral_withDensity_eq_lintegral_mul _ mr mN]
  have := pre_law hx hy N (mr.mul mN)
  rw [← this]
  refine lintegral_congr fun ω => ?_
  simp only [qq, Pi.mul_apply]; ring

lemma rh_fst {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) : (D.rh x y).fst = (D.rh y x).fst := by
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  rw [rh_fst_lint hx hy mG, rh_fst_lint hy hx mG]
  simp only [ev_comm x y]

lemma rh_snd {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (h : Tendsto (fun N => D.rs x y N univ) atTop (𝓝 0)) :
    (D.rh x y).snd = PP := by
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  have mf : Measurable fun p : (ℕ × Plane) × Om => G p.2 := mG.comp measurable_snd
  rw [Measure.snd, lintegral_map mG measurable_snd, rh_lint x y mf]
  have ma : ∀ N, AEMeasurable (fun ω => D.qq x y N ω * G ω) PP := fun N => ((measurable_qq x y N).mul mG).aemeasurable
  simp only
  rw [← lintegral_tsum ma]
  refine lintegral_congr_ae ?_
  filter_upwards [qq_total hx hy h] with ω hω
  rw [ENNReal.tsum_mul_right, hω, one_mul]

lemma tail_int (x y : Plane) (n : ℕ) : ∑' k, ∫⁻ ω, D.qq x y (n+k) ω ∂PP ≤ ∫⁻ ω, D.SV x y n (W ω) ∂PP := by
  have ma : ∀ k, AEMeasurable (D.qq x y (n+k)) PP := fun k => (measurable_qq x y _).aemeasurable
  rw [← lintegral_tsum ma]
  exact lintegral_mono fun ω => tail_le x y n ω

lemma shift_sum (f : ℕ → ℝ≥0∞) (n : ℕ) : ∑' N, (if n < N then f N else 0) = ∑' k, f (n+1+k) := by
  have h1 := Summable.sum_add_tsum_nat_add' (f := fun N => if n < N then f N else 0) (k := n+1) ENNReal.summable
  have h0 : ∑ N ∈ Finset.range (n+1), (if n < N then f N else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [if_neg (by omega)]
  rw [h0, zero_add] at h1
  rw [← h1]
  refine tsum_congr fun k => ?_
  rw [if_pos (by omega), add_comm k]

lemma tail_sum {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (n : ℕ) :
    ∑' N, (if n < N then ∫⁻ ω, D.qq x y N ω ∂PP else 0) ≤ D.rs x y n univ := by
  rw [shift_sum (fun N => ∫⁻ ω, D.qq x y N ω ∂PP) n]
  have h := tail_int (D := D) x y (n+1)
  rwa [SV_int hx hy] at h

/-- indicator of a late meeting -/
noncomputable def late (n N : ℕ) : ℝ≥0∞ := if n < N then 1 else 0

lemma rh_tail {x y : Plane} (hx : x ∈ D.K) (hy : y ∈ D.K) (n : ℕ) :
    (D.rh x y).fst {p | n < p.1} ≤ D.rs x y n univ := by
  have mS : MeasurableSet {p : ℕ × Plane | n < p.1} := measurable_fst (measurableSet_Ioi (a := n))
  have mL : Measurable (late n) := measurable_from_top
  have mG' : Measurable fun p : (ℕ × Plane) × Om => late n p.1.1 := mL.comp (measurable_fst.comp measurable_fst)
  have mG : Measurable fun p : ℕ × Plane => late n p.1 := mL.comp measurable_fst
  have e1 : (D.rh x y).fst {p | n < p.1} = ∫⁻ p, late n p.1 ∂(D.rh x y).fst := by
    rw [← lintegral_indicator_one mS]
    refine lintegral_congr fun p => ?_
    simp [indicator_apply, late]
  have e2 : ∀ N, ∫⁻ ω, D.qq x y N ω * late n N ∂PP = (if n < N then ∫⁻ ω, D.qq x y N ω ∂PP else 0) :=
    fun N => by unfold late; split_ifs <;> simp
  have e4 := rh_lint (D := D) x y mG'
  rw [e1, Measure.fst, lintegral_map mG measurable_fst, e4]
  refine le_trans (le_of_eq (tsum_congr fun N => ?_)) (tail_sum hx hy n)
  exact e2 N

lemma rh_graph (x y : Plane) : ∀ᵐ p ∂(D.rh x y), p.1.2 = D.X p.1.1 x p.2 := by
  unfold rh
  rw [Measure.ae_sum_iff]
  intro N
  have m1 : Measurable fun ω => D.X N x ω := D.measurable_X' _ x
  have m2 : Measurable fun p : (ℕ × Plane) × Om => (N, D.X N x p.2) := measurable_const.prodMk (m1.comp measurable_snd)
  have h : ∀ᵐ p ∂((PP.withDensity (D.qq x y N)).map fun ω => (((N, D.X N x ω), ω) : (ℕ × Plane) × Om)), p.1 = (N, D.X N x p.2) := by
    rw [ae_map_iff (measurable_tag x N).aemeasurable (measurableSet_eq_fun measurable_fst m2)]
    exact ae_of_all _ fun ω => rfl
  filter_upwards [h] with p hp
  rw [hp]

end Dom
end Burdzy

/-! ## The coupling -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
namespace Dom
variable {D : Dom}

/-- sample space of the coupling -/
abbrev Sp : Type := (ℕ × Plane) × (Om × Om)

lemma good_diff {x y : Plane} (hx : D.Good x) (hy : D.Good y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    D.rs x y N univ ≤ ENNReal.ofReal (C * ((N:ℝ) + 1) ^ 2 * Real.exp (-D.mu * N)) := by
  obtain ⟨_, C, hC, h⟩ := hx
  obtain ⟨_, C', hC', h'⟩ := hy
  refine ⟨C + C', by positivity, fun N hN => rs_le fun A hA => ?_⟩
  have e : (D.law N x).real A - (D.law N y).real A = ((D.law N x).real A - D.un A) - ((D.law N y).real A - D.un A) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (h N hN A hA) (h' N hN A hA)).trans (le_of_eq (by ring)))

lemma poly_exp (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => C * ((N:ℝ) + 1) ^ 2 * Real.exp (-a * N)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ha |>.atTop_add (tendsto_const_nhds (x := a)))
  have h2 := h1.const_mul (C * Real.exp a / a ^ 2)
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp]
  rw [show -(((N:ℝ)) * a + a) = -a * N + -a by ring, Real.exp_add, Real.exp_neg a]
  field_simp

/-- gluing two measures with the same first marginal -/
lemma glue {α : Type} [MeasurableSpace α] (ρ₁ ρ₂ : Measure (α × Om)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h : ρ₁.fst = ρ₂.fst) : ∃ μ : Measure (α × (Om × Om)), IsProbabilityMeasure μ ∧
      μ.map (fun p => (p.1, p.2.1)) = ρ₁ ∧ μ.map (fun p => (p.1, p.2.2)) = ρ₂ := by
  have : Nonempty Om := ⟨0⟩
  have e1 := ρ₁.disintegrate ρ₁.condKernel
  have e2 := ρ₂.disintegrate ρ₂.condKernel
  rw [← h] at e2
  refine ⟨ρ₁.fst ⊗ₘ (ρ₁.condKernel ×ₖ ρ₂.condKernel), inferInstance, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun G mG => ?_
    conv_rhs => rw [← e1]
    rw [lintegral_map mG (by fun_prop), Measure.lintegral_compProd (by fun_prop), Measure.lintegral_compProd mG]
    refine lintegral_congr fun a => ?_
    rw [Kernel.prod_apply, lintegral_prod _ (by fun_prop)]
    simp
  · refine Measure.ext_of_lintegral _ fun G mG => ?_
    conv_rhs => rw [← e2]
    rw [lintegral_map mG (by fun_prop), Measure.lintegral_compProd (by fun_prop), Measure.lintegral_compProd mG]
    refine lintegral_congr fun a => ?_
    rw [Kernel.prod_apply, lintegral_prod _ (by fun_prop)]
    simp

/-- the coupling -/
theorem coupling {x y : Plane} (gx : D.Good x) (gy : D.Good y) :
    ∃ (μ : Measure Sp), IsProbabilityMeasure μ ∧ μ.map (fun p => p.2.1) = PP ∧ μ.map (fun p => p.2.2) = PP ∧
      (∀ᵐ p ∂μ, D.X p.1.1 x p.2.1 = D.X p.1.1 y p.2.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → μ {p | N < p.1.1} ≤ ENNReal.ofReal (C * ((N:ℝ) + 1) ^ 2 * Real.exp (-D.mu * N)) := by
  have hx := gx.1
  have hy := gy.1
  obtain ⟨C, hC, h⟩ := good_diff gx gy
  obtain ⟨C', hC', h'⟩ := good_diff gy gx
  have lim : ∀ {x y : Plane} {C : ℝ}, (∀ N : ℕ, 1 ≤ N →
    D.rs x y N univ ≤ ENNReal.ofReal (C * ((N:ℝ) + 1) ^ 2 * Real.exp (-D.mu * N))) → Tendsto (fun N => D.rs x y N univ) atTop (𝓝 0) := by
    intro x y C h
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (poly_exp C D.mu_pos)
    rw [ENNReal.ofReal_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this (Eventually.of_forall fun _ => zero_le)
      ((eventually_ge_atTop 1).mono h)
  have s1 := rh_snd hx hy (lim h)
  have s2 := rh_snd hy hx (lim h')
  have p1 : IsProbabilityMeasure (D.rh x y) := ⟨by rw [← Measure.snd_univ, s1, measure_univ]⟩
  have p2 : IsProbabilityMeasure (D.rh y x) := ⟨by rw [← Measure.snd_univ, s2, measure_univ]⟩
  obtain ⟨μ, hμ, m1, m2⟩ := glue (D.rh x y) (D.rh y x) (rh_fst hx hy)
  have a1 : Measurable fun p : Sp => (p.1, p.2.1) := by fun_prop
  have a2 : Measurable fun p : Sp => (p.1, p.2.2) := by fun_prop
  refine ⟨μ, hμ, ?_, ?_, ?_, C, hC, fun N hN => ?_⟩
  · rw [← s1, ← m1, Measure.snd, Measure.map_map measurable_snd a1]; rfl
  · rw [← s2, ← m2, Measure.snd, Measure.map_map measurable_snd a2]; rfl
  · have g1 := rh_graph (D := D) x y
    have g2 := rh_graph (D := D) y x
    rw [← m1] at g1
    rw [← m2] at g2
    filter_upwards [ae_of_ae_map a1.aemeasurable g1, ae_of_ae_map a2.aemeasurable g2] with p h1 h2
    exact h1.symm.trans h2
  · refine le_trans ?_ (h N hN)
    refine le_trans (le_of_eq ?_) (rh_tail hx hy N)
    have mS : MeasurableSet {p : ℕ × Plane | N < p.1} := measurable_fst (measurableSet_Ioi (a := N))
    rw [Measure.fst_apply mS, ← m1, Measure.map_apply a1 (measurable_fst mS)]; rfl

end Dom
end Burdzy

/-! ## Acute triangles -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

lemma inn (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma nsq (x : Plane) : ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := by rw [← real_inner_self_eq_norm_sq, inn]

/-- quarter turn -/
noncomputable def rot (x : Plane) : Plane := !₂[-x 1, x 0]
lemma rot0 (x : Plane) : rot x 0 = -x 1 := rfl
lemma rot1 (x : Plane) : rot x 1 = x 0 := rfl

section
variable (v : Fin 3 → Plane)

/-- the side opposite to vertex `i` -/
def edg (i : Fin 3) : Plane := v (i + 2) - v (i + 1)
/-- twice the signed area -/
noncomputable def ar : ℝ := (v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 1 1 - v 0 1) * (v 2 0 - v 0 0)

/-- inward normals -/
noncomputable def nrm (i : Fin 3) : Plane := (ar v / (|ar v| * ‖edg v i‖)) • rot (edg v i)

lemma edg_cross (i : Fin 3) (x : Plane) : ⟪rot (edg v i), x - v (i + 1)⟫ =
    (v (i+2) 0 - v (i+1) 0) * (x 1 - v (i+1) 1) - (v (i+2) 1 - v (i+1) 1) * (x 0 - v (i+1) 0) := by
  rw [inn, rot0, rot1]; simp only [edg, PiLp.sub_apply]; ring

lemma edg_area (i : Fin 3) : ⟪rot (edg v i), v i - v (i + 1)⟫ = ar v := by
  rw [edg_cross]; unfold ar; fin_cases i <;> simp <;> ring

variable {v}
variable (hS : ar v ≠ 0)
include hS

lemma edg_pos (i : Fin 3) : 0 < ‖edg v i‖ := by
  rw [norm_pos_iff]; intro h
  have := edg_area v i
  rw [h, inn, rot0, rot1] at this; simp at this; exact hS this.symm

lemma nrm_norm (i : Fin 3) : ‖nrm v i‖ = 1 := by
  have h1 := edg_pos hS i
  have h2 : 0 < |ar v| := abs_pos.2 hS
  have h3 : ‖rot (edg v i)‖ = ‖edg v i‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nsq, nsq, rot0, rot1]; ring
  rw [nrm, norm_smul, h3, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < |ar v| * ‖edg v i‖)]
  field_simp

/-- heights -/
lemma nrm_height (i : Fin 3) : ⟪nrm v i, v i - v (i + 1)⟫ = |ar v| / ‖edg v i‖ := by
  have h1 := edg_pos hS i
  have h2 : 0 < |ar v| := abs_pos.2 hS
  rw [nrm, inner_smul_left, edg_area]; simp only [RCLike.conj_to_real]
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) h1.ne', ← abs_mul_abs_self (ar v)]; ring

omit hS in
lemma nrm_edge (i : Fin 3) : ⟪nrm v i, v (i + 2) - v (i + 1)⟫ = 0 := by
  rw [nrm, inner_smul_left, edg_cross]; simp only [RCLike.conj_to_real]; ring

/-- barycentric coordinates -/
noncomputable def lm (v : Fin 3 → Plane) (i : Fin 3) (x : Plane) : ℝ := ⟪rot (edg v i), x - v (i+1)⟫ / ar v

lemma lm_nrm (i : Fin 3) (x : Plane) : ⟪nrm v i, x - v (i+1)⟫ = |ar v| / ‖edg v i‖ * lm v i x := by
  have h1 := edg_pos hS i
  have h2 : 0 < |ar v| := abs_pos.2 hS
  rw [nrm, inner_smul_left, lm]; simp only [RCLike.conj_to_real]
  rw [show |ar v| / ‖edg v i‖ * (⟪rot (edg v i), x - v (i+1)⟫ / ar v) = (|ar v| / (ar v * ‖edg v i‖)) * ⟪rot (edg v i), x - v (i+1)⟫ by
    field_simp]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have := abs_mul_abs_self (ar v)
  linear_combination (-‖edg v i‖) * this

lemma lm_sum (x : Plane) : ∑ i, lm v i x = 1 := by
  unfold lm
  rw [← Finset.sum_div, div_eq_one_iff_eq hS, Fin.sum_univ_three]
  simp only [edg_cross]; unfold ar; simp; ring

lemma lm_comb (x : Plane) : ∑ i, lm v i x • v i = x := by
  have h : ∑ i, (⟪rot (edg v i), x - v (i+1)⟫) • v i = ar v • x := by
    rw [Fin.sum_univ_three]
    simp only [edg_cross]; unfold ar
    ext j; fin_cases j <;> simp <;> ring
  have e : ∑ i, lm v i x • v i = (ar v)⁻¹ • ∑ i, (⟪rot (edg v i), x - v (i+1)⟫) • v i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, lm, div_eq_inv_mul]
  rw [e, h, smul_smul, inv_mul_cancel₀ hS, one_smul]

lemma hull_eq : convexHull ℝ (range v) = {x | ∀ i, ⟪nrm v i, v (i+1)⟫ ≤ ⟪nrm v i, x⟫} := by
  have h2 : 0 < |ar v| := abs_pos.2 hS
  refine Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · rintro _ ⟨j, rfl⟩ i
    rw [← sub_nonneg, ← inner_sub_right]
    have c : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
    have h1 := edg_pos hS i
    have c := c i j
    rcases c with rfl | rfl | rfl
    · rw [nrm_height hS]; positivity
    · simp
    · rw [nrm_edge]
  · intro x hx y hy a b ha hb hab i
    have h1 := mul_le_mul_of_nonneg_left (hx i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy i) hb
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc ⟪nrm v i, v (i+1)⟫ = a * ⟪nrm v i, v (i+1)⟫ + b * ⟪nrm v i, v (i+1)⟫ := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add h1 h2
  · have hl : ∀ i, 0 ≤ lm v i x := fun i => by
      have h3 : 0 ≤ ⟪nrm v i, x - v (i+1)⟫ := by rw [inner_sub_right]; exact sub_nonneg.2 (hx i)
      rw [lm_nrm hS] at h3
      have h1 := edg_pos hS i
      exact nonneg_of_mul_nonneg_right h3 (by positivity)
    rw [← lm_comb hS x]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hl i) (lm_sum hS x) fun i _ => subset_convexHull _ _ ⟨i, rfl⟩

omit hS in
lemma nrm_inner (hS : ar v ≠ 0) (i j : Fin 3) : ⟪nrm v i, nrm v j⟫ = ⟪edg v i, edg v j⟫ / (‖edg v i‖ * ‖edg v j‖) := by
  have h1 := edg_pos hS i
  have h1' := edg_pos hS j
  have h2 : 0 < |ar v| := abs_pos.2 hS
  have h3 : ⟪rot (edg v i), rot (edg v j)⟫ = ⟪edg v i, edg v j⟫ := by simp only [inn, rot0, rot1]; ring
  rw [nrm, nrm, inner_smul_left, inner_smul_right, h3]; simp only [RCLike.conj_to_real]
  have := abs_mul_abs_self (ar v)
  field_simp
  rw [← sq_abs]

omit hS in
lemma gram (i j : Fin 3) (hij : i ≠ j) : ⟪edg v i, edg v j⟫ ^ 2 = ‖edg v i‖ ^ 2 * ‖edg v j‖ ^ 2 - ar v ^ 2 := by
  rw [nsq, nsq, inn]; unfold ar edg
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring

end

lemma acute_area {v : Fin 3 → Plane} (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪v j - v i, v k - v i⟫) : ar v ≠ 0 := by
  have h0 := h 0 1 2 (by decide) (by decide) (by decide)
  have h1 := h 1 0 2 (by decide) (by decide) (by decide)
  have h2 := h 2 0 1 (by decide) (by decide) (by decide)
  simp only [inn, PiLp.sub_apply] at h0 h1 h2
  intro hS
  set a := v 1 0 - v 0 0 with ha
  set b := v 1 1 - v 0 1 with hb
  set c := v 2 0 - v 0 0 with hc
  set d := v 2 1 - v 0 1 with hd
  have hS' : a * d - b * c = 0 := hS
  have g0 : 0 < a * c + b * d := h0
  have g1 : a * c + b * d < a ^ 2 + b ^ 2 := by
    have : v 2 0 - v 1 0 = c - a := by rw [hc, ha]; ring
    have h' : v 2 1 - v 1 1 = d - b := by rw [hd, hb]; ring
    rw [this, h', show v 0 0 - v 1 0 = -a by rw [ha]; ring, show v 0 1 - v 1 1 = -b by rw [hb]; ring] at h1
    nlinarith
  have g2 : a * c + b * d < c ^ 2 + d ^ 2 := by
    have : v 1 0 - v 2 0 = a - c := by rw [hc, ha]; ring
    have h' : v 1 1 - v 2 1 = b - d := by rw [hd, hb]; ring
    rw [this, h', show v 0 0 - v 2 0 = -c by rw [hc]; ring, show v 0 1 - v 2 1 = -d by rw [hd]; ring] at h2
    nlinarith
  have e : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by ring
  rw [hS'] at e
  have : (a * c + b * d) * (a * c + b * d) < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    apply mul_lt_mul'' g1 g2 g0.le g0.le
  nlinarith

/-- the triangle as a region with three faces -/
theorem exists_dom {v : Fin 3 → Plane} (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪v j - v i, v k - v i⟫) :
    ∃ D : Dom, D.n = nrm v ∧ (∀ i, D.b i = ⟪nrm v i, v (i+1)⟫) ∧ D.K = convexHull ℝ (range v) := by
  have hS := acute_area h
  have h2 : 0 < |ar v| := abs_pos.2 hS
  have ed : ∀ i j, i ≠ j → ⟪edg v i, edg v j⟫ < 0 := by
    intro i j hij
    have h0 := h 0 1 2 (by decide) (by decide) (by decide)
    have h1 := h 1 0 2 (by decide) (by decide) (by decide)
    have h2 := h 2 0 1 (by decide) (by decide) (by decide)
    simp only [inn, PiLp.sub_apply] at h0 h1 h2
    rw [inn]; unfold edg
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> nlinarith
  have co : ∀ i j, i ≠ j → 0 ≤ -⟪nrm v i, nrm v j⟫ ∧ -⟪nrm v i, nrm v j⟫ < 1 := by
    intro i j hij
    have p1 := edg_pos hS i
    have p2 := edg_pos hS j
    have e := ed i j hij
    rw [nrm_inner hS, ← neg_div]
    refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [neg_sq, gram i j hij, mul_pow]
    have : 0 < ar v ^ 2 := by positivity
    linarith
  obtain ⟨q, q0, q1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i j, i ≠ j → -⟪nrm v i, nrm v j⟫ ≤ q := by
    have hne : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).Nonempty := ⟨(0, 1), by simp⟩
    refine ⟨(Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).sup' hne fun p => -⟪nrm v p.1, nrm v p.2⟫, ?_, ?_, ?_⟩
    · exact (co 0 1 (by decide)).1.trans (Finset.le_sup' (fun p : Fin 3 × Fin 3 => -⟪nrm v p.1, nrm v p.2⟫) (by simp : ((0:Fin 3), (1:Fin 3)) ∈ _))
    · rw [Finset.sup'_lt_iff]; intro p hp; exact (co p.1 p.2 (by simpa using hp)).2
    · intro i j hij
      exact Finset.le_sup' (fun p : Fin 3 × Fin 3 => -⟪nrm v p.1, nrm v p.2⟫) (by simp [hij] : (i, j) ∈ _)
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ |ar v| / ‖edg v i‖ / 3 := by
    have p := edg_pos hS
    refine ⟨Finset.univ.inf' Finset.univ_nonempty fun i => |ar v| / ‖edg v i‖ / 3, ?_, fun i => Finset.inf'_le _ (by simp)⟩
    refine (Finset.lt_inf'_iff _).2 fun i _ => ?_
    have := p i; positivity
  have sub : ∀ i x, ⟪nrm v i, x⟫ = ⟪nrm v i, v (i+1)⟫ + |ar v| / ‖edg v i‖ * lm v i x := fun i x => by
    rw [← lm_nrm hS, inner_sub_right]; ring
  refine ⟨{ n := nrm v, b := fun i => ⟪nrm v i, v (i+1)⟫, q := q, d0 := d, c := (3:ℝ)⁻¹ • ∑ i, v i, r := d
            norm_n := nrm_norm hS, q0 := q0, q1 := q1, obt := fun i j hij => ⟨(co i j hij).1, hq i j hij⟩
            d0pos := d0, far := ?_, rpos := d0, ball := ?_, bdd := ?_ }, rfl, fun _ => rfl, (hull_eq hS).symm⟩
  · intro x _
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 3)), (1:ℝ)/3 ≤ lm v i x := by
      refine Finset.exists_le_of_sum_le (by simp) ?_
      rw [lm_sum hS]; simp
    refine ⟨i, ?_⟩
    rw [sub i x]
    have := hd i
    have p := edg_pos hS i
    have : |ar v| / ‖edg v i‖ / 3 ≤ |ar v| / ‖edg v i‖ * lm v i x := by
      calc _ = |ar v| / ‖edg v i‖ * (1/3) := by ring
        _ ≤ _ := by gcongr
    linarith
  · intro i
    have : lm v i ((3:ℝ)⁻¹ • ∑ i, v i) = 1/3 := by
      unfold lm
      rw [div_eq_iff hS, edg_cross]; unfold ar
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    have e := sub i ((3:ℝ)⁻¹ • ∑ i, v i)
    rw [this] at e
    change ⟪nrm v i, v (i+1)⟫ + d ≤ ⟪nrm v i, (3:ℝ)⁻¹ • ∑ i, v i⟫
    rw [e]; linarith [hd i]
  · rw [← hull_eq hS]
    exact (isBounded_convexHull).2 (finite_range v).isBounded

end Burdzy

/-! ## Conclusion -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-- unscaled planar noise -/
noncomputable def Bp (ω : Om) (t : ℝ≥0) : Plane := !₂[bm t ω.1, bm t ω.2]
lemma W_Bp (ω : Om) (t : ℝ≥0) : √2 • Bp ω t = W ω t := rfl

lemma bm_transfer {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → Om1} (mV : Measurable V) (h : μ.map V = P1) :
    IsBrownianReal (fun t ω => bm t (V ω)) μ where
  hasLaw I := (bm_pre.hasLaw I).comp ⟨mV.aemeasurable, h⟩
  cont := ae_of_all _ fun ω => bm_cont (V ω)

lemma planar {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → Om} (mU : Measurable U) (h : μ.map U = PP) :
    OMA.S_burdzy_efficient_coupling_acute_triangles.IsPlanarBrownian μ (fun t ω => Bp (U ω) t) := by
  have h1 : μ.map (fun ω => (U ω).1) = P1 := by
    have : μ.map (fun ω => (U ω).1) = (μ.map U).map Prod.fst := by rw [Measure.map_map measurable_fst mU]; rfl
    rw [this, h]; exact Measure.map_fst_prod.trans (by simp)
  have h2 : μ.map (fun ω => (U ω).2) = P1 := by
    have : μ.map (fun ω => (U ω).2) = (μ.map U).map Prod.snd := by rw [Measure.map_map measurable_snd mU]; rfl
    rw [this, h]; exact Measure.map_snd_prod.trans (by simp)
  constructor
  · intro i
    fin_cases i
    · exact bm_transfer (measurable_fst.comp mU) h1
    · exact bm_transfer (measurable_snd.comp mU) h2
  · have mb : Measurable fun (ω : Om1) (t : ℝ≥0) => bm t ω := measurable_pi_lambda _ measurable_bm
    have ind : IndepFun (fun ω : Om => fun t => bm t ω.1) (fun ω : Om => fun t => bm t ω.2) PP := indepFun_prod mb mb
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at ind ⊢
    intro s t hs ht
    have k := ind s t hs ht
    have ms : MeasurableSet ((fun ω : Om => fun t => bm t ω.1) ⁻¹' s) := (mb.comp measurable_fst) hs
    have mt : MeasurableSet ((fun ω : Om => fun t => bm t ω.2) ⁻¹' t) := (mb.comp measurable_snd) ht
    rw [← h, Measure.map_apply mU (ms.inter mt), Measure.map_apply mU ms, Measure.map_apply mU mt] at k
    exact k

namespace Dom
variable {D : Dom}

/-- the regulator as a Stieltjes function -/
noncomputable def reg {x : Plane} {w : Path} {L : ℝ≥0 → Fin 3 → ℝ} (S : ∀ T, D.Sol T x w (fun t => D.F t (x, w)) L)
    (i : Fin 3) : StieltjesFunction ℝ where
  toFun s := L s.toNNReal i
  mono' _ _ h := (S 0).mono i (Real.toNNReal_mono h)
  right_continuous' _ := (((continuous_apply i).comp (S 0).cL).comp continuous_real_toNNReal).continuousWithinAt

lemma reg_null {x : Plane} {w : Path} {L : ℝ≥0 → Fin 3 → ℝ} (S : ∀ T, D.Sol T x w (fun t => D.F t (x, w)) L)
    (i : Fin 3) : (reg S i).measure {s : ℝ | 0 < D.u i (D.F s.toNNReal (x, w))} = 0 := by
  have cg : Continuous fun s : ℝ => D.u i (D.F s.toNNReal (x, w)) :=
    (D.continuous_u i).comp ((S 0).cX.comp continuous_real_toNNReal)
  refine measure_null_of_locally_null _ fun s hs => ?_
  have hO : {s : ℝ | 0 < D.u i (D.F s.toNNReal (x, w))} ∈ 𝓝 s := (isOpen_lt continuous_const cg).mem_nhds hs
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨Ioc (s - ε/2) (s + ε/2), mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds (by linarith) (by linarith)), ?_⟩
  rw [StieltjesFunction.measure_Ioc]
  have hin : ∀ y, s - ε/2 ≤ y → y ≤ s + ε/2 → 0 < D.u i (D.F y.toNNReal (x, w)) := fun y h1 h2 =>
    hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hle : (s - ε/2).toNNReal ≤ (s + ε/2).toNNReal := Real.toNNReal_mono (by linarith)
  have key := (S (s + ε/2).toNNReal).flat i (s - ε/2).toNNReal (s + ε/2).toNNReal hle le_rfl fun r h1 h2 => by
    rcases le_or_gt 0 (s + ε/2) with c | c
    · have a1 : s - ε/2 ≤ r := (Real.le_coe_toNNReal _).trans (by exact_mod_cast h1)
      have a2 : (r:ℝ) ≤ s + ε/2 := by
        have : (r:ℝ) ≤ ((s + ε/2).toNNReal : ℝ) := by exact_mod_cast h2
        rwa [Real.coe_toNNReal _ c] at this
      have := hin r a1 a2
      rwa [Real.toNNReal_coe] at this
    · have a := hin (s + ε/2) (by linarith) le_rfl
      rw [Real.toNNReal_of_nonpos c.le] at h2 a
      rwa [le_antisymm h2 zero_le]
  change ENNReal.ofReal (L (s + ε/2).toNNReal i - L (s - ε/2).toNNReal i) = 0
  rw [key]; simp

lemma reflects {v : Fin 3 → Plane} (hn : D.n = nrm v) (hb : ∀ i, D.b i = ⟪nrm v i, v (i+1)⟫) (hK : D.K = convexHull ℝ (range v))
    {x : Plane} (hx : x ∈ D.K) (ω : Om) : ∃ L : Fin 3 → StieltjesFunction ℝ,
      OMA.S_burdzy_efficient_coupling_acute_triangles.Reflects v (nrm v) x (fun t => Bp ω t) (fun t => D.X t x ω) L := by
  obtain ⟨L, S⟩ := F_sol hx (W_cont ω) (W_zero ω)
  refine ⟨reg S, X_cont hx ω, fun t => hK ▸ X_mem hx t ω, fun i => ⟨?_, ?_, ?_⟩, fun t => ?_⟩
  · exact ((continuous_apply i).comp (S 0).cL).comp continuous_real_toNNReal
  · change L (0:ℝ).toNNReal i = 0
    rw [Real.toNNReal_zero, (S 0).zero]; rfl
  · refine measure_mono_null (fun s hs => ?_) (reg_null S i)
    have h1 := D.mem_K.1 (X_mem hx s.toNNReal ω) i
    have h2 : D.u i (D.X s.toNNReal x ω) = ⟪nrm v i, D.X s.toNNReal x ω - v (i+1)⟫ := by
      rw [u, hb, hn, inner_sub_right]
    exact lt_of_le_of_ne h1 (by rw [h2]; exact hs.2.symm)
  · have := (S 0).eq t
    rw [hn] at this
    refine this.trans ?_
    rw [← W_Bp]
    have e : ∀ i, (reg S i) (t:ℝ) = L t i := fun i => by
      change L (t:ℝ).toNNReal i = _; rw [Real.toNNReal_coe]
    simp only [e]

lemma gap_eq : OMA.S_burdzy_efficient_coupling_acute_triangles.neumannGap (interior D.K) = D.mu := by
  have hi : (interior D.K : Set Plane) =ᵐ[volume] D.K := by
    have h0 := D.convex_K.addHaar_frontier (volume : Measure Plane)
    refine (ae_eq_set).2 ⟨by rw [sdiff_eq_empty.2 interior_subset, measure_empty], ?_⟩
    refine measure_mono_null (fun x hx => ?_) h0
    exact ⟨subset_closure hx.1, hx.2⟩
  have e : ∀ f : Plane → ℝ, ∫ x in interior D.K, f x = ∫ x in D.K, f x := fun f => setIntegral_congr_set hi
  unfold OMA.S_burdzy_efficient_coupling_acute_triangles.neumannGap mu
  simp only [e]

lemma tail_real (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, C * ((t:ℝ) + 1) ^ 2 ≤ Real.exp (ε * t) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_id (α := ℝ) (x := atTop)).atTop_mul_const hε |>.atTop_add (tendsto_const_nhds (x := ε)))
  have h2 := h1.const_mul (|C| * Real.exp ε / ε ^ 2)
  rw [mul_zero] at h2
  have h3 := (h2.eventually (ge_mem_nhds one_pos))
  have h4 : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  filter_upwards [h4.eventually h3] with t ht
  simp only [Function.comp, id] at ht
  rw [show -((t:ℝ) * ε + ε) = -(ε * t) + -ε by ring, Real.exp_add, Real.exp_neg ε, Real.exp_neg (ε * t)] at ht
  have e : |C| * Real.exp ε / ε ^ 2 * (((t:ℝ) * ε + ε) ^ 2 * ((Real.exp (ε * t))⁻¹ * (Real.exp ε)⁻¹)) =
      |C| * ((t:ℝ) + 1) ^ 2 / Real.exp (ε * t) := by field_simp
  rw [e, div_le_one (Real.exp_pos _)] at ht
  exact le_trans (by gcongr; exact le_abs_self C) ht

end Dom
end Burdzy

section
open MeasureTheory ProbabilityTheory Filter Topology Set Burdzy
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_burdzy_efficient_coupling_acute_triangles.main := by
  intro v hv K
  obtain ⟨D, hn, hb, hK⟩ := exists_dom hv
  have hS := acute_area hv
  refine ⟨nrm v, fun i => ⟨nrm_norm hS i, ?_, nrm_edge i⟩, ?_⟩
  · have h1 := edg_pos hS i
    have h2 : 0 < |ar v| := abs_pos.2 hS
    rw [nrm_height hS]; positivity
  obtain ⟨x, y, hxy, gx, gy⟩ := Dom.exists_good (D := D)
  have hx := gx.1
  have hy := gy.1
  have hK' : K = D.K := hK.symm
  refine ⟨x, hK' ▸ hx, y, hK' ▸ hy, hxy, Dom.Sp, inferInstance, ?_⟩
  obtain ⟨μ, hμ, m1, m2, hm, C, hC, tail⟩ := Dom.coupling gx gy
  have mU : Measurable fun p : Dom.Sp => p.2.1 := by fun_prop
  have mV : Measurable fun p : Dom.Sp => p.2.2 := by fun_prop
  choose Lx hLx using fun ω => Dom.reflects (D := D) hn hb hK hx ω
  choose Ly hLy using fun ω => Dom.reflects (D := D) hn hb hK hy ω
  refine ⟨μ, hμ, fun t p => Bp p.2.1 t, fun t p => Bp p.2.2 t, fun t p => D.X t x p.2.1, fun t p => D.X t y p.2.2,
    fun p => Lx p.2.1, fun p => Ly p.2.2, planar mU m1, planar mV m2,
    fun t => ⟨(D.measurable_X' t x).comp mU, (D.measurable_X' t y).comp mV⟩, ?_, ?_⟩
  · filter_upwards [hm] with p hp
    exact ⟨hLx _, hLy _, p.1.1, hp⟩
  · intro ε hε
    rw [hK', Dom.gap_eq]
    have hmu := D.mu_pos
    filter_upwards [Dom.tail_real (C * Real.exp D.mu) hε, eventually_ge_atTop 1] with t ht h1
    set N := ⌊t⌋₊ with hN
    have hN1 : 1 ≤ N := Nat.one_le_floor_iff t |>.2 h1
    have hNt : ((N:ℕ):ℝ≥0) ≤ t := Nat.floor_le zero_le
    have hNt' : (N:ℝ) ≤ t := by exact_mod_cast hNt
    have htN : (t:ℝ) < N + 1 := by
      have := Nat.lt_floor_add_one t
      exact_mod_cast this
    calc μ {ω | ∀ s ≤ t, D.X s x ω.2.1 ≠ D.X s y ω.2.2} ≤ μ {p | N < p.1.1} := by
          refine measure_mono_ae ?_
          filter_upwards [hm] with p hp h
          by_contra hc
          have hc : p.1.1 ≤ N := not_lt.1 hc
          exact h p.1.1 ((by exact_mod_cast hc : ((p.1.1:ℕ):ℝ≥0) ≤ N).trans hNt) hp
      _ ≤ _ := tail N hN1
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C * ((N:ℝ) + 1) ^ 2 * Real.exp (-D.mu * N) ≤ C * ((t:ℝ) + 1) ^ 2 * (Real.exp D.mu * Real.exp (-D.mu * t)) := by
                rw [← Real.exp_add]
                gcongr
                nlinarith
            _ = (C * Real.exp D.mu * ((t:ℝ) + 1) ^ 2) * Real.exp (-D.mu * t) := by ring
            _ ≤ Real.exp (ε * t) * Real.exp (-D.mu * t) := by gcongr
            _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
