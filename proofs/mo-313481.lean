import OMAStatements.S_mo_313481
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Disproof of MathOverflow 313481

We construct a maximal holomorphic flow `φ : D_φ → ℂ` of the polynomial holomorphic vector field
`Z(z) = z^3` on `ℂ^1` whose domain `D_φ ⊆ ℂ × ℂ^1` is not a domain of holomorphy (and hence not
pseudoconvex).

Using the algebraic branch-point monodromy of the local solution `z (1 - 2 t z^2)^{-1/2}`, define
the smooth angular shift `c(w) = (π / 8) cos(‖w - 1‖^2) ∈ [-π / 8, π / 8]` and the open sector
bounds `a(w) = -5π / 8 + c(w)`, `b(w) = 5π / 8 + c(w)`, which lie strictly inside `(-π, π)`. Let
`D_φ = {(t, z) ∈ ℂ × ℂ^1 : u = 1 - 2 t z^2 ∈ slitPlane ∧ a(z) < arg u < b(z)}` with the
principal-branch flow `φ(t, z) = z exp(-(1 / 2) log(1 - 2 t z^2))`.

1. **Holomorphic flow and global group law**: `D_φ` is open, contains `{0} × ℂ^1`, has connected
   open time fibers, and `φ` is holomorphic on `D_φ` with `φ(0, z) = z` and `∂_t φ = φ^3 = Z(φ)`.
   Whenever `(t, z), (s, φ(t, z)), (s + t, z) ∈ D_φ`, setting `u₁ = 1 - 2 t z^2`,
   `u₂ = 1 - 2 s φ(t, z)^2 = u₃ / u₁`, and `u₃ = 1 - 2 (s + t) z^2`, we have
   `|arg u₃ - arg u₁| < 5π / 4` and `|arg u₂| < 3π / 4`, so `|arg u₂ - (arg u₃ - arg u₁)| < 2π`,
   forcing `log u₁ + log u₂ = log u₃` and `φ(s, φ(t, z)) = φ(s + t, z)`.
2. **Inclusion-maximality**: Any extension `(D', φ')` to a strictly larger flow domain produces a
   fiber boundary point `tb` of `{t : (t, z₀) ∈ D_φ}` inside `{t : (t, z₀) ∈ D'}` (`z₀ ≠ 0`).
   Norm blow-up excludes `1 - 2 tb z₀^2 = 0`, so `arg(1 - 2 tb z₀^2) ∈ {a(z₀), b(z₀)}`.
   Perturbing the argument by `±ε` inside `D'` (where `φ'` agrees with the principal branch by
   analytic continuation) and choosing `(t₃, z₀) ∈ D_φ` near the opposite sector edge scaled so
   that `c(φ(t₃, z₀)) = ∓π / 8` gives `(t₁ - t₃, φ(t₃, z₀)) ∈ D_φ` with a `2π` argument wrap,
   yielding `φ'(t₁ - t₃, φ'(t₃, z₀)) = -φ'(t₁, z₀) ≠ φ'(t₁, z₀)`, a contradiction.
3. **Failure of domain of holomorphy**: The lower angle `a(w)` achieves its strict local and
   global maximum `-π / 2` at `w = 1`, while on the circle `|ζ - 1| = 1 / 2` it takes the
   strictly smaller constant value `-5π / 8 + (π / 8) cos(1 / 4) < α₀ < -π / 2`. Thus every
   holomorphic `f` on `D_φ` extends from `U₁ = {|z - 1| < 1 / 2, -π / 2 < arg u < 0} ⊆ U₂ ∩ D_φ`
   to the connected open set `U₂ = {|z - 1| < 1 / 2, α₀ < arg u < 0}` (containing the boundary
   point `((1 + i) / 2, 1) ∉ D_φ`) via the Hartogs-Cauchy integral
   `F(t, z) = (2π i)⁻¹ ∮_{|ζ - 1| = 1 / 2} f(t z^2 / ζ^2, ζ) / (ζ - z) dζ`.
-/

namespace MO313481

open Complex Filter MeasureTheory Metric Set Topology
open OMA.S_mo_313481

/-- Abbreviated ambient space `ℂ × ℂ^1` for the `n = 1` counterexample. -/
private abbrev P1 : Type := ℂ × (Fin 1 → ℂ)

/-- The polynomial holomorphic vector field `Z(z) = z^3` on `ℂ^1`. -/
private def vecField (z : Fin 1 → ℂ) : Fin 1 → ℂ :=
  fun _ => (z 0) ^ 3

private lemma differentiable_vecField : Differentiable ℂ vecField := by
  rw [differentiable_pi]
  intro _
  exact (differentiable_apply 0).pow 3

/-- Smooth angular shift `c(w) = (π / 8) cos(‖w - 1‖^2) ∈ [-π / 8, π / 8]`. -/
private noncomputable def angShift (w : ℂ) : ℝ :=
  (Real.pi / 8) * Real.cos (‖w - 1‖ ^ 2)

/-- Lower sector angle `a(w) = -5π / 8 + c(w) ∈ [-3π / 4, -π / 2]`. -/
private noncomputable def loAng (w : ℂ) : ℝ :=
  -(5 * Real.pi / 8) + angShift w

/-- Upper sector angle `b(w) = 5π / 8 + c(w) ∈ [π / 2, 3π / 4]`. -/
private noncomputable def hiAng (w : ℂ) : ℝ :=
  5 * Real.pi / 8 + angShift w

private lemma abs_angShift_le (w : ℂ) : |angShift w| ≤ Real.pi / 8 := by
  rw [angShift, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma angShift_bounds (w : ℂ) :
    -(Real.pi / 8) ≤ angShift w ∧ angShift w ≤ Real.pi / 8 :=
  abs_le.mp (abs_angShift_le w)

private lemma loAng_bounds (w : ℂ) :
    -(3 * Real.pi / 4) ≤ loAng w ∧ loAng w ≤ -(Real.pi / 2) := by
  have h := angShift_bounds w
  unfold loAng
  constructor <;> linarith

private lemma hiAng_bounds (w : ℂ) :
    Real.pi / 2 ≤ hiAng w ∧ hiAng w ≤ 3 * Real.pi / 4 := by
  have h := angShift_bounds w
  unfold hiAng
  constructor <;> linarith

private lemma hiAng_sub_loAng (w : ℂ) : hiAng w - loAng w = 5 * Real.pi / 4 := by
  unfold hiAng loAng
  ring

private lemma continuous_angShift : Continuous angShift :=
  continuous_const.mul (Real.continuous_cos.comp ((continuous_id.sub continuous_const).norm.pow 2))

private lemma continuous_loAng : Continuous loAng :=
  continuous_const.add continuous_angShift

private lemma continuous_hiAng : Continuous hiAng :=
  continuous_const.add continuous_angShift

/-- Auxiliary holomorphic function `u(t, z) = 1 - 2 t z_0^2`. -/
private def disc (p : P1) : ℂ :=
  1 - 2 * p.1 * (p.2 0) ^ 2

private lemma differentiable_snd0 : Differentiable ℂ (fun p : P1 => p.2 0) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))).differentiable

private lemma continuous_snd0 : Continuous (fun p : P1 => p.2 0) :=
  differentiable_snd0.continuous

private lemma differentiable_disc : Differentiable ℂ disc := by
  unfold disc
  exact (differentiable_const (1 : ℂ)).sub
    (((differentiable_const (2 : ℂ)).mul differentiable_fst).mul
      (differentiable_snd0.pow 2))

private lemma continuous_disc : Continuous disc :=
  differentiable_disc.continuous

/-- The maximal flow domain `D_φ = {(t, z) : u(t, z) ∈ slitPlane ∧ a(z_0) < arg u < b(z_0)}`. -/
private def flowDom : Set P1 :=
  {p : P1 | disc p ∈ Complex.slitPlane ∧ loAng (p.2 0) < (disc p).arg ∧
    (disc p).arg < hiAng (p.2 0)}

/-- Principal-branch holomorphic flow `φ(t, z) = z_0 exp(-(1/2) log(1 - 2 t z_0^2))`. -/
private noncomputable def flowMap (p : P1) : Fin 1 → ℂ :=
  fun _ => (p.2 0) * Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc p))

private lemma isOpen_slit_arg_between {f g : P1 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {p : P1 | disc p ∈ Complex.slitPlane ∧ f p < (disc p).arg ∧ (disc p).arg < g p} := by
  rw [Metric.isOpen_iff]
  intro p ⟨hslit, hlo, hhi⟩
  have harg : ContinuousAt (fun q : P1 => (disc q).arg) p :=
    (Complex.continuousAt_arg hslit).comp continuous_disc.continuousAt
  have h1 : ∀ᶠ q in 𝓝 p, disc q ∈ Complex.slitPlane :=
    continuous_disc.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds hslit)
  have h2 : ∀ᶠ q in 𝓝 p, f q < (disc q).arg :=
    hf.continuousAt.tendsto.eventually_lt harg.tendsto hlo
  have h3 : ∀ᶠ q in 𝓝 p, (disc q).arg < g q :=
    harg.tendsto.eventually_lt hg.continuousAt.tendsto hhi
  exact Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))

private lemma isOpen_flowDom : IsOpen flowDom :=
  isOpen_slit_arg_between
    (continuous_loAng.comp ((continuous_apply 0).comp continuous_snd))
    (continuous_hiAng.comp ((continuous_apply 0).comp continuous_snd))

private lemma zero_mem_flowDom (z : Fin 1 → ℂ) : ((0 : ℂ), z) ∈ flowDom := by
  have hd : disc ((0 : ℂ), z) = 1 := by simp [disc]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hd]
  · exact Complex.one_mem_slitPlane
  · rw [Complex.arg_one]; linarith [(loAng_bounds (z 0)).2, Real.pi_pos]
  · rw [Complex.arg_one]; linarith [(hiAng_bounds (z 0)).1, Real.pi_pos]

private lemma polar_mem_slitPlane_and_arg {r α : ℝ} (hr : 0 < r)
    (h1 : -Real.pi < α) (h2 : α < Real.pi) :
    (↑r * Complex.exp (↑α * Complex.I)) ∈ Complex.slitPlane ∧
      (↑r * Complex.exp (↑α * Complex.I)).arg = α ∧
      Complex.log (↑r * Complex.exp (↑α * Complex.I)) = ↑(Real.log r) + ↑α * Complex.I := by
  have harg : (↑r * Complex.exp (↑α * Complex.I)).arg = α := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    rw [toIocMod_eq_self]
    exact ⟨h1, by linarith⟩
  have hne : (↑r * Complex.exp (↑α * Complex.I) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hslit : (↑r * Complex.exp (↑α * Complex.I)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hns
    push Not at hns
    set w : ℂ := ↑r * Complex.exp (↑α * Complex.I)
    have hw : w = ↑w.re := Complex.ext rfl (by simp [hns.2])
    have hlt : w.re < 0 := lt_of_le_of_ne hns.1 (fun h0 => hne (hw.trans (by simp [h0])))
    have hpi : w.arg = Real.pi := by rw [hw, Complex.arg_ofReal_of_neg hlt]
    linarith
  have hnorm : ‖(↑r * Complex.exp (↑α * Complex.I) : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hslit, harg, ?_⟩
  apply Complex.ext
  · simp [Complex.log_re, abs_of_pos hr]
  · simp [Complex.log_im, harg]

private lemma log_of_slit {r α : ℝ} (hr : 0 < r) (h1 : -Real.pi < α) (h2 : α < Real.pi) :
    Complex.log (↑r * Complex.exp (↑α * Complex.I)) = ↑(Real.log r) + ↑α * Complex.I :=
  (polar_mem_slitPlane_and_arg hr h1 h2).2.2

private lemma isConnected_fiber_flowDom (z : Fin 1 → ℂ) :
    IsConnected {t : ℂ | (t, z) ∈ flowDom} := by
  by_cases hw : z 0 = 0
  · have heq : {t : ℂ | (t, z) ∈ flowDom} = Set.univ := by
      ext t
      simp only [Set.mem_univ, iff_true]
      change (t, z) ∈ flowDom
      have hd : disc (t, z) = 1 := by simp [disc, hw]
      refine ⟨?_, ?_, ?_⟩ <;> rw [hd]
      · exact Complex.one_mem_slitPlane
      · rw [Complex.arg_one]; linarith [(loAng_bounds (z 0)).2, Real.pi_pos]
      · rw [Complex.arg_one]; linarith [(hiAng_bounds (z 0)).1, Real.pi_pos]
    rw [heq]
    exact isConnected_univ
  · let S : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioo (loAng (z 0)) (hiAng (z 0))
    let g : ℝ × ℝ → ℂ := fun q =>
      (1 - ↑q.1 * Complex.exp (↑q.2 * Complex.I)) / (2 * (z 0) ^ 2)
    have hS : IsConnected S :=
      isConnected_Ioi.prod (isConnected_Ioo (by
        linarith [(loAng_bounds (z 0)).2, (hiAng_bounds (z 0)).1, Real.pi_pos]))
    have hg : Continuous g :=
      (continuous_const.sub
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))).div_const _
    have h2w : 2 * (z 0) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hw)
    have himg : g '' S = {t : ℂ | (t, z) ∈ flowDom} := by
      ext t
      constructor
      · rintro ⟨⟨r, α⟩, ⟨hr, hα1, hα2⟩, rfl⟩
        change (g (r, α), z) ∈ flowDom
        have hd : disc (g (r, α), z) = ↑r * Complex.exp (↑α * Complex.I) := by
          simp only [disc, g]
          field_simp [h2w]
          ring
        have hpi1 : -Real.pi < α := by linarith [(loAng_bounds (z 0)).1, Real.pi_pos]
        have hpi2 : α < Real.pi := by linarith [(hiAng_bounds (z 0)).2, Real.pi_pos]
        obtain ⟨hsl, harg, _⟩ := polar_mem_slitPlane_and_arg hr hpi1 hpi2
        refine ⟨?_, ?_, ?_⟩ <;> simp only [hd, hsl, harg]
        · exact hα1
        · exact hα2
      · intro ht
        obtain ⟨hsl, hlo, hhi⟩ := ht
        have hne : disc (t, z) ≠ 0 := Complex.slitPlane_ne_zero hsl
        refine ⟨(‖disc (t, z)‖, (disc (t, z)).arg), ⟨norm_pos_iff.mpr hne, hlo, hhi⟩, ?_⟩
        simp only [g, Complex.norm_mul_exp_arg_mul_I, disc]
        field_simp [h2w]
        ring
    rw [← himg]
    exact hS.image g hg.continuousOn

private lemma differentiableAt_flowMap {p : P1} (hslit : disc p ∈ Complex.slitPlane) :
    DifferentiableAt ℂ flowMap p := by
  rw [differentiableAt_pi]
  intro _
  have hlog : DifferentiableAt ℂ (fun q : P1 => Complex.log (disc q)) p :=
    (Complex.differentiableAt_log hslit).comp p (differentiable_disc.differentiableAt)
  exact differentiable_snd0.differentiableAt.mul
    ((hlog.const_mul (-(1 / 2 : ℂ))).cexp)

private lemma differentiableOn_flowMap : DifferentiableOn ℂ flowMap flowDom :=
  fun _ hp => (differentiableAt_flowMap hp.1).differentiableWithinAt

private lemma flowMap_zero (z : Fin 1 → ℂ) : flowMap ((0 : ℂ), z) = z := by
  ext i
  fin_cases i
  simp [flowMap, disc]

private lemma flowMap_sq {p : P1} (hne : disc p ≠ 0) :
    (flowMap p 0) ^ 2 = (p.2 0) ^ 2 / disc p := by
  simp only [flowMap, mul_pow, ← Complex.exp_nat_mul]
  have hexp : (↑(2 : ℕ) : ℂ) * (-(1 / 2 : ℂ) * Complex.log (disc p)) =
      -Complex.log (disc p) := by ring
  rw [hexp, Complex.exp_neg, Complex.exp_log hne, div_eq_mul_inv]

private lemma flowMap_ode (p : P1) (hp : p ∈ flowDom) :
    HasDerivAt (fun t : ℂ => flowMap (t, p.2)) (vecField (flowMap p)) p.1 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  have hslit : disc p ∈ Complex.slitPlane := hp.1
  have hne : disc p ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hu : HasDerivAt (fun t : ℂ => disc (t, p.2)) (-2 * (p.2 0) ^ 2) p.1 := by
    have h1 : HasDerivAt (fun t : ℂ => 2 * t * (p.2 0) ^ 2) (2 * 1 * (p.2 0) ^ 2) p.1 :=
      ((hasDerivAt_id p.1).const_mul (2 : ℂ)).mul_const ((p.2 0) ^ 2)
    simpa [disc, neg_mul] using h1.const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun t : ℂ => Complex.log (disc (t, p.2)))
      ((-2 * (p.2 0) ^ 2) / disc p) p.1 :=
    hu.clog hslit
  have hexp : HasDerivAt
      (fun t : ℂ => Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t, p.2))))
      (Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc p)) *
        (-(1 / 2 : ℂ) * ((-2 * (p.2 0) ^ 2) / disc p))) p.1 :=
    (hlog.const_mul (-(1 / 2 : ℂ))).cexp
  have hmul := hexp.const_mul (p.2 0)
  have hval : vecField (flowMap p) 0 =
      p.2 0 * (Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc p)) *
        (-(1 / 2 : ℂ) * (-2 * (p.2 0) ^ 2 / disc p))) := by
    change (flowMap p 0) ^ 3 = _
    rw [pow_succ _ 2, flowMap_sq hne]
    change (p.2 0) ^ 2 / disc p * (p.2 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc p))) = _
    field_simp [hne]
  change HasDerivAt (fun t : ℂ => flowMap (t, p.2) 0) (vecField (flowMap p) 0) p.1
  rw [hval]
  exact hmul

private lemma flowMap_cocycle (z : Fin 1 → ℂ) (t s : ℂ)
    (ht : (t, z) ∈ flowDom) (hs : (s, flowMap (t, z)) ∈ flowDom)
    (hst : (s + t, z) ∈ flowDom) :
    flowMap (s, flowMap (t, z)) = flowMap (s + t, z) := by
  ext i
  fin_cases i
  set u₁ : ℂ := disc (t, z)
  set u₂ : ℂ := disc (s, flowMap (t, z))
  set u₃ : ℂ := disc (s + t, z)
  have hu₁ : u₁ ≠ 0 := Complex.slitPlane_ne_zero ht.1
  have hu₂ : u₂ ≠ 0 := Complex.slitPlane_ne_zero hs.1
  have hu₃ : u₃ ≠ 0 := Complex.slitPlane_ne_zero hst.1
  have hprod : u₁ * u₂ = u₃ := by
    have hsq : (flowMap (t, z) 0) ^ 2 = (z 0) ^ 2 / u₁ := flowMap_sq hu₁
    change u₁ * (1 - 2 * s * (flowMap (t, z) 0) ^ 2) = 1 - 2 * (s + t) * (z 0) ^ 2
    rw [hsq]
    have hu₁_def : u₁ = 1 - 2 * t * (z 0) ^ 2 := rfl
    field_simp [hu₁]
    rw [hu₁_def]
    ring
  have hexp : Complex.exp (Complex.log u₁ + Complex.log u₂) = Complex.exp (Complex.log u₃) := by
    rw [Complex.exp_add, Complex.exp_log hu₁, Complex.exp_log hu₂, Complex.exp_log hu₃, hprod]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : u₁.arg + u₂.arg = u₃.arg + (k : ℝ) * (2 * Real.pi) := by
    have := congr_arg Complex.im hk
    simpa [Complex.log_im, mul_assoc] using this
  have hdiff13 : |u₃.arg - u₁.arg| < 5 * Real.pi / 4 := by
    rw [abs_lt]
    have hspan := hiAng_sub_loAng (z 0)
    have := ht.2.1; have := ht.2.2; have := hst.2.1; have := hst.2.2
    constructor <;> linarith
  have habs2 : |u₂.arg| < 3 * Real.pi / 4 := by
    rw [abs_lt]
    have := hs.2.1; have := hs.2.2
    have := (loAng_bounds (flowMap (t, z) 0)).1
    have := (hiAng_bounds (flowMap (t, z) 0)).2
    constructor <;> linarith
  have hk0 : k = 0 := by
    have hlt : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      have heq : (k : ℝ) * (2 * Real.pi) = u₂.arg - (u₃.arg - u₁.arg) := by linarith
      calc |(k : ℝ)| * (2 * Real.pi)
          = |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
        _ = |u₂.arg - (u₃.arg - u₁.arg)| := by rw [heq]
        _ ≤ |u₂.arg| + |u₃.arg - u₁.arg| := abs_sub _ _
        _ < 3 * Real.pi / 4 + 5 * Real.pi / 4 := add_lt_add habs2 hdiff13
        _ = 2 * Real.pi := by ring
    have hk1 : |(k : ℝ)| < 1 := (mul_lt_iff_lt_one_left (mul_pos two_pos Real.pi_pos)).mp hlt
    have hk1' : -1 < k ∧ k < 1 := abs_lt.mp (by exact_mod_cast hk1)
    omega
  have hlog : Complex.log u₁ + Complex.log u₂ = Complex.log u₃ := by
    simpa [hk0] using hk
  change (z 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log u₁)) *
      Complex.exp (-(1 / 2 : ℂ) * Complex.log u₂) =
    z 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log u₃)
  rw [mul_assoc, ← Complex.exp_add, ← mul_add, hlog]

private lemma isHolomorphicFlow_witness :
    IsHolomorphicFlow vecField flowDom flowMap :=
  ⟨isOpen_flowDom, zero_mem_flowDom, isConnected_fiber_flowDom, differentiableOn_flowMap,
    flowMap_zero, flowMap_ode, flowMap_cocycle⟩

/-- Helper finding a positive radius `s₀` along any unit direction `v` such that
`‖s₀ v - 1‖^2 = target` for `target ∈ (4, 16)`. -/
private lemma exists_scale_norm_sq {v : ℂ} (hv : ‖v‖ = 1) {target : ℝ}
    (ht1 : 4 < target) (ht2 : target < 16) :
    ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) * v - 1‖ ^ 2 = target := by
  let g : ℝ → ℝ := fun s => ‖(s : ℂ) * v - 1‖ ^ 2
  have hg : Continuous g :=
    ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).norm.pow 2
  have hg1 : g 1 ≤ 4 := by
    have hle : ‖(1 : ℂ) * v - 1‖ ≤ 2 := by
      calc ‖(1 : ℂ) * v - 1‖ ≤ ‖(1 : ℂ) * v‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [hv]
    change ‖(1 : ℂ) * v - 1‖ ^ 2 ≤ 4
    nlinarith [norm_nonneg ((1 : ℂ) * v - 1)]
  have hg5 : 16 ≤ g 5 := by
    have hge : 4 ≤ ‖(5 : ℂ) * v - 1‖ := by
      have := norm_sub_norm_le ((5 : ℂ) * v) (1 : ℂ)
      have h5 : ‖(5 : ℂ) * v‖ = 5 := by simp [hv]
      have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
      linarith
    change 16 ≤ ‖(5 : ℂ) * v - 1‖ ^ 2
    nlinarith
  have hmem : target ∈ Set.Icc (g 1) (g 5) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 5) hg.continuousOn hmem
  exact ⟨s, by linarith [hs.1], hgs⟩

/-- Constructing a point `(t₃, z₀) ∈ flowDom` with prescribed argument `α₃ ∈ (a(w₀), b(w₀))`
and prescribed `‖φ(t₃, z₀)_0 - 1‖^2 = target ∈ (4, 16)`. -/
private lemma exists_aux_time {z₀ : Fin 1 → ℂ} (hw₀ : z₀ 0 ≠ 0) {α₃ : ℝ}
    (hα1 : loAng (z₀ 0) < α₃) (hα2 : α₃ < hiAng (z₀ 0)) {target : ℝ}
    (ht1 : 4 < target) (ht2 : target < 16) :
    ∃ (t₃ : ℂ) (r₃ : ℝ), 0 < r₃ ∧
      disc (t₃, z₀) = ↑r₃ * Complex.exp (↑α₃ * Complex.I) ∧
      (t₃, z₀) ∈ flowDom ∧
      ‖flowMap (t₃, z₀) 0 - 1‖ ^ 2 = target := by
  have hn₀ : 0 < ‖z₀ 0‖ := norm_pos_iff.mpr hw₀
  let v : ℂ := (z₀ 0 / ↑‖z₀ 0‖) * Complex.exp (↑(-(α₃ / 2)) * Complex.I)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hn₀.le,
      div_self hn₀.ne', one_mul, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨s, hs, hgs⟩ := exists_scale_norm_sq hv ht1 ht2
  let r₃ : ℝ := (‖z₀ 0‖ / s) ^ 2
  have hr₃ : 0 < r₃ := by positivity
  have h2w : 2 * (z₀ 0) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hw₀)
  let t₃ : ℂ := (1 - ↑r₃ * Complex.exp (↑α₃ * Complex.I)) / (2 * (z₀ 0) ^ 2)
  have hdisc : disc (t₃, z₀) = ↑r₃ * Complex.exp (↑α₃ * Complex.I) := by
    simp only [disc, t₃]
    field_simp [h2w]
    ring
  have hpi1 : -Real.pi < α₃ := by linarith [(loAng_bounds (z₀ 0)).1, Real.pi_pos]
  have hpi2 : α₃ < Real.pi := by linarith [(hiAng_bounds (z₀ 0)).2, Real.pi_pos]
  obtain ⟨hsl, harg, hlog⟩ := polar_mem_slitPlane_and_arg hr₃ hpi1 hpi2
  have hmem : (t₃, z₀) ∈ flowDom := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hdisc, hsl, harg, hα1, hα2]
  have hlogr : Real.log r₃ = 2 * Real.log (‖z₀ 0‖ / s) := by
    simp only [r₃, Real.log_pow, Nat.cast_ofNat]
  have hflow : flowMap (t₃, z₀) 0 = (s : ℂ) * v := by
    simp only [flowMap, hdisc, hlog, hlogr]
    have hexp_eq : -(1 / 2 : ℂ) * (↑(2 * Real.log (‖z₀ 0‖ / s)) + ↑α₃ * Complex.I) =
        ↑(Real.log (s / ‖z₀ 0‖)) + ↑(-(α₃ / 2)) * Complex.I := by
      have hlr : Real.log (s / ‖z₀ 0‖) = -Real.log (‖z₀ 0‖ / s) := by
        rw [← Real.log_inv, inv_div]
      rw [hlr]
      push_cast
      ring
    rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (div_pos hs hn₀)]
    simp only [v]
    have hnC : (↑‖z₀ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀.ne'
    push_cast
    field_simp [hnC]
  exact ⟨t₃, r₃, hr₃, hdisc, hmem, hflow ▸ hgs⟩

/-- Strict inclusion-maximality of `(flowDom, flowMap)` among all holomorphic flows of `Z`. -/
private lemma isMaximalHolomorphicFlow_witness :
    IsMaximalHolomorphicFlow vecField flowDom flowMap := by
  refine ⟨isHolomorphicFlow_witness, ?_⟩
  intro D' φ' hD' hsub heq
  obtain ⟨hopen', _, hconn', hdiff', _, _, hcoc'⟩ := hD'
  refine Set.Subset.antisymm ?_ hsub
  by_contra hnot
  obtain ⟨⟨t₀, z₀⟩, ht₀', ht₀not⟩ := Set.not_subset.mp hnot
  have hw₀ : z₀ 0 ≠ 0 := by
    intro h0
    apply ht₀not
    have hd : disc (t₀, z₀) = 1 := by simp [disc, h0]
    refine ⟨hd ▸ Complex.one_mem_slitPlane, ?_, ?_⟩ <;> rw [hd, Complex.arg_one]
    · linarith [(loAng_bounds (z₀ 0)).2, Real.pi_pos]
    · linarith [(hiAng_bounds (z₀ 0)).1, Real.pi_pos]
  have h2w : 2 * (z₀ 0) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hw₀)
  -- Find a boundary point tb of T = {t | (t, z₀) ∈ flowDom} inside S = {t | (t, z₀) ∈ D'}.
  let S : Set ℂ := {t : ℂ | (t, z₀) ∈ D'}
  let T : Set ℂ := {t : ℂ | (t, z₀) ∈ flowDom}
  have hopenS : IsOpen S := hopen'.preimage (continuous_id.prodMk continuous_const)
  have hopenT : IsOpen T := isOpen_flowDom.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨tb, htbS, htbcl, htbnot⟩ : ∃ tb ∈ S, tb ∈ closure T ∧ tb ∉ T := by
    by_contra hall
    push Not at hall
    have hopenST : IsOpen (S \ T) := by
      have heqST : S \ T = S \ closure T := by
        ext t
        refine ⟨fun ⟨hS, hT⟩ => ⟨hS, fun hcl => hT (hall t hS hcl)⟩,
          fun ⟨hS, hcl⟩ => ⟨hS, fun hT => hcl (subset_closure hT)⟩⟩
      rw [heqST]
      exact hopenS.sdiff isClosed_closure
    have hdisj : ¬ (S ∩ (T ∩ (S \ T))).Nonempty := by
      rintro ⟨t, _, hT, _, hnT⟩
      exact hnT hT
    refine hdisj ((hconn' z₀).isPreconnected T (S \ T) hopenT hopenST
      (fun t ht => by_cases (fun h : t ∈ T => Or.inl h) (fun h => Or.inr ⟨ht, h⟩))
      ⟨0, hsub (zero_mem_flowDom z₀), zero_mem_flowDom z₀⟩
      ⟨t₀, ht₀', ht₀', ht₀not⟩)
  -- Step 1: ub = disc (tb, z₀) ≠ 0 (otherwise φ' blows up near tb).
  set ub : ℂ := disc (tb, z₀)
  have hubne : ub ≠ 0 := by
    intro hu0
    have hcont1 : ContinuousAt (fun t : ℂ => φ' (t, z₀)) tb :=
      ContinuousAt.comp (g := φ') (f := fun t : ℂ => (t, z₀))
        (hdiff'.continuousOn.continuousAt (hopen'.mem_nhds htbS))
        (continuous_id.prodMk continuous_const).continuousAt
    have hcont : ContinuousAt (fun t : ℂ => φ' (t, z₀) 0) tb :=
      ContinuousAt.comp (g := fun v : Fin 1 → ℂ => v 0) (continuous_apply 0).continuousAt hcont1
    let M : ℝ := ‖φ' (tb, z₀) 0‖ + 1
    have hM : 0 < M := by positivity
    have hev : ∀ᶠ t in 𝓝 tb, ‖φ' (t, z₀) 0‖ < M :=
      hcont.norm.tendsto.eventually_lt tendsto_const_nhds (by simp [M])
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hev
    let δ₂ : ℝ := 1 / (2 * M ^ 2)
    have hδ₂ : 0 < δ₂ := by positivity
    obtain ⟨t, htT, htdist⟩ :=
      Metric.mem_closure_iff.mp htbcl (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    rw [dist_comm] at htdist
    have hbound : ‖φ' (t, z₀) 0‖ < M := hball₁ (lt_of_lt_of_le htdist (min_le_left _ _))
    have hfeq : φ' (t, z₀) = flowMap (t, z₀) := (heq htT).symm
    have hut_ne : disc (t, z₀) ≠ 0 := Complex.slitPlane_ne_zero htT.1
    have hsq : ‖φ' (t, z₀) 0‖ ^ 2 = ‖z₀ 0‖ ^ 2 / ‖disc (t, z₀)‖ := by
      rw [hfeq, ← norm_pow, flowMap_sq hut_ne, norm_div, norm_pow]
    have hudiff : disc (t, z₀) = -2 * (t - tb) * (z₀ 0) ^ 2 := by
      have : disc (t, z₀) = disc (t, z₀) - ub := by simp [hu0]
      rw [this]
      change (1 - 2 * t * (z₀ 0) ^ 2) - (1 - 2 * tb * (z₀ 0) ^ 2) = _
      ring
    have hunorm : ‖disc (t, z₀)‖ < ‖z₀ 0‖ ^ 2 / M ^ 2 := by
      have hlt2 : ‖t - tb‖ < δ₂ := by
        simpa [dist_eq_norm] using lt_of_lt_of_le htdist (min_le_right _ _)
      have hposw : 0 < ‖z₀ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀)
      rw [hudiff, norm_mul, norm_mul, norm_neg, norm_ofNat, norm_pow]
      calc 2 * ‖t - tb‖ * ‖z₀ 0‖ ^ 2
          < 2 * δ₂ * ‖z₀ 0‖ ^ 2 := by gcongr
        _ = ‖z₀ 0‖ ^ 2 / M ^ 2 := by simp only [δ₂]; field_simp [hM.ne']
    have hunorm_pos : 0 < ‖disc (t, z₀)‖ := norm_pos_iff.mpr hut_ne
    have hltM : ‖φ' (t, z₀) 0‖ ^ 2 < M ^ 2 := by
      nlinarith [norm_nonneg (φ' (t, z₀) 0)]
    rw [hsq, div_lt_iff₀ hunorm_pos] at hltM
    have : ‖z₀ 0‖ ^ 2 < ‖z₀ 0‖ ^ 2 := by
      calc ‖z₀ 0‖ ^ 2 < M ^ 2 * ‖disc (t, z₀)‖ := hltM
        _ < M ^ 2 * (‖z₀ 0‖ ^ 2 / M ^ 2) := by gcongr
        _ = ‖z₀ 0‖ ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hM.ne')
    exact lt_irrefl _ this
  -- Step 2: ub ∈ slitPlane and ub.arg ∈ {loAng (z₀ 0), hiAng (z₀ 0)}.
  obtain ⟨t_seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp htbcl
  have hdisc_lim : Tendsto (fun n => disc (t_seq n, z₀)) atTop (𝓝 ub) :=
    (continuous_disc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      hseq_lim
  have hubslit : ub ∈ Complex.slitPlane := by
    have hre_ge : ∀ n, Real.cos (3 * Real.pi / 4) * ‖disc (t_seq n, z₀)‖ ≤
        (disc (t_seq n, z₀)).re := by
      intro n
      have hn := hseq_mem n
      have hne_n : disc (t_seq n, z₀) ≠ 0 := Complex.slitPlane_ne_zero hn.1
      have hre_n : (disc (t_seq n, z₀)).re =
          Real.cos (disc (t_seq n, z₀)).arg * ‖disc (t_seq n, z₀)‖ := by
        rw [Complex.cos_arg hne_n, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne_n)]
      rw [hre_n]
      have habs : |(disc (t_seq n, z₀)).arg| ≤ 3 * Real.pi / 4 := by
        rw [abs_le]
        exact ⟨by linarith [hn.2.1, (loAng_bounds (z₀ 0)).1],
          by linarith [hn.2.2, (hiAng_bounds (z₀ 0)).2]⟩
      have hcos : Real.cos (3 * Real.pi / 4) ≤ Real.cos (disc (t_seq n, z₀)).arg := by
        rw [← Real.cos_abs (disc (t_seq n, z₀)).arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
      exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
    have hlim_re : Real.cos (3 * Real.pi / 4) * ‖ub‖ ≤ ub.re :=
      le_of_tendsto_of_tendsto (hdisc_lim.norm.const_mul _)
        (Complex.continuous_re.continuousAt.tendsto.comp hdisc_lim)
        (Eventually.of_forall hre_ge)
    rw [Complex.mem_slitPlane_iff]
    by_contra hns
    push Not at hns
    obtain ⟨hre_le, him_eq⟩ := hns
    have hnorm_eq : ‖ub‖ = -ub.re := by
      have hu_eq : ub = ↑ub.re := Complex.ext rfl (by simp [him_eq])
      calc ‖ub‖ = ‖(↑ub.re : ℂ)‖ := congr_arg norm hu_eq
        _ = -ub.re := by rw [Complex.norm_real, Real.norm_of_nonpos hre_le]
    have hpos : 0 < ‖ub‖ := norm_pos_iff.mpr hubne
    have hc1 : -1 < Real.cos (3 * Real.pi / 4) := by
      rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith [Real.pi_pos])
    nlinarith
  have harg_lim : Tendsto (fun n => (disc (t_seq n, z₀)).arg) atTop (𝓝 ub.arg) :=
    (Complex.continuousAt_arg hubslit).tendsto.comp hdisc_lim
  have harg_le : ub.arg ≤ hiAng (z₀ 0) :=
    le_of_tendsto harg_lim (Eventually.of_forall fun n => (hseq_mem n).2.2.le)
  have harg_ge : loAng (z₀ 0) ≤ ub.arg :=
    ge_of_tendsto harg_lim (Eventually.of_forall fun n => (hseq_mem n).2.1.le)
  have harg_bd : ub.arg = loAng (z₀ 0) ∨ ub.arg = hiAng (z₀ 0) := by
    rcases eq_or_lt_of_le harg_ge with heq1 | hgt1
    · exact Or.inl heq1.symm
    · rcases eq_or_lt_of_le harg_le with heq2 | hlt2
      · exact Or.inr heq2
      · exact False.elim (htbnot ⟨hubslit, hgt1, hlt2⟩)
  -- Step 3: On a small ball around tb, φ'(t, z₀) = flowMap(t, z₀) by analytic continuation.
  have hnhd : ∀ᶠ t in 𝓝 tb, t ∈ S ∧ disc (t, z₀) ∈ Complex.slitPlane :=
    Filter.inter_mem (hopenS.mem_nhds htbS)
      ((continuous_disc.comp
        (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hubslit))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhd
  have hφ'_eq : ∀ t ∈ Metric.ball tb δ, φ' (t, z₀) = flowMap (t, z₀) := by
    intro t ht
    ext i
    fin_cases i
    have han1 : AnalyticOnNhd ℂ (fun s : ℂ => φ' (s, z₀) 0) (Metric.ball tb δ) :=
      DifferentiableOn.analyticOnNhd (fun s hs => by
        have h1 : DifferentiableAt ℂ (fun x : ℂ => φ' (x, z₀)) s :=
          DifferentiableAt.comp (g := φ') (f := fun x : ℂ => (x, z₀)) s
            (hdiff'.differentiableAt (hopen'.mem_nhds (hball hs).1))
            (differentiableAt_id.prodMk (differentiableAt_const z₀))
        exact (differentiableAt_pi.mp h1 0).differentiableWithinAt) Metric.isOpen_ball
    have han2 : AnalyticOnNhd ℂ (fun s : ℂ => flowMap (s, z₀) 0) (Metric.ball tb δ) :=
      DifferentiableOn.analyticOnNhd (fun s hs => by
        have h1 : DifferentiableAt ℂ (fun x : ℂ => flowMap (x, z₀)) s :=
          DifferentiableAt.comp (g := flowMap) (f := fun x : ℂ => (x, z₀)) s
            (differentiableAt_flowMap (hball hs).2)
            (differentiableAt_id.prodMk (differentiableAt_const z₀))
        exact (differentiableAt_pi.mp h1 0).differentiableWithinAt) Metric.isOpen_ball
    obtain ⟨t_in, htinT, htinB⟩ := Metric.mem_closure_iff.mp htbcl δ hδ
    rw [dist_comm] at htinB
    have hev_eq : (fun s : ℂ => φ' (s, z₀) 0) =ᶠ[𝓝 t_in] (fun s : ℂ => flowMap (s, z₀) 0) :=
      Filter.eventually_of_mem (hopenT.mem_nhds htinT) fun s hs => congr_fun (heq hs).symm 0
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball tb δ).isPreconnected
      htinB hev_eq ht
  -- Step 4: Perturb ub.arg slightly outside (a(w₀), b(w₀)) inside ball tb δ and violate cocycle.
  let rb : ℝ := ‖ub‖
  have hrb : 0 < rb := norm_pos_iff.mpr hubne
  let tOf : ℝ → ℂ := fun α =>
    (1 - ↑rb * Complex.exp (↑α * Complex.I)) / (2 * (z₀ 0) ^ 2)
  have htOf_cont : Continuous tOf :=
    (continuous_const.sub
      (continuous_const.mul
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)))).div_const _
  have htOf_self : tOf ub.arg = tb := by
    change (1 - ↑‖ub‖ * Complex.exp (↑ub.arg * Complex.I)) / (2 * (z₀ 0) ^ 2) = tb
    rw [Complex.norm_mul_exp_arg_mul_I]
    change (1 - (1 - 2 * tb * (z₀ 0) ^ 2)) / (2 * (z₀ 0) ^ 2) = tb
    field_simp [hw₀]
    ring
  have htOf_ev : ∀ᶠ α in 𝓝 ub.arg, tOf α ∈ Metric.ball tb δ :=
    htOf_cont.continuousAt.preimage_mem_nhds (htOf_self ▸ Metric.ball_mem_nhds tb hδ)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.mp htOf_ev
  let ε : ℝ := min (η / 2) (Real.pi / 16)
  have hε : 0 < ε := lt_min (half_pos hη) (by positivity)
  have hε_lt : ε < Real.pi / 8 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hε_η : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  rcases harg_bd with hcase_lo | hcase_hi
  · -- Lower boundary: ub.arg = loAng (z₀ 0).
    let α₁ : ℝ := loAng (z₀ 0) - ε
    have ht₁B : tOf α₁ ∈ Metric.ball tb δ := hηball (by
      rw [Real.dist_eq, hcase_lo]
      have : α₁ - loAng (z₀ 0) = -ε := by simp [α₁]
      rw [this, abs_neg, abs_of_pos hε]
      exact hε_η)
    let t₁ : ℂ := tOf α₁
    have hu₁_eq : disc (t₁, z₀) = ↑rb * Complex.exp (↑α₁ * Complex.I) := by
      simp only [disc, t₁, tOf]; field_simp [h2w]; ring
    have hα₁_pi1 : -Real.pi < α₁ := by linarith [(loAng_bounds (z₀ 0)).1]
    have hα₁_pi2 : α₁ < Real.pi := by linarith [(loAng_bounds (z₀ 0)).2]
    have hlog₁ := hu₁_eq ▸ log_of_slit hrb hα₁_pi1 hα₁_pi2
    let α₃ : ℝ := hiAng (z₀ 0) - ε / 2
    have hα₃_lo : loAng (z₀ 0) < α₃ := by
      have := hiAng_sub_loAng (z₀ 0); simp only [α₃]; linarith
    have hα₃_hi : α₃ < hiAng (z₀ 0) := by simp only [α₃]; linarith
    obtain ⟨t₃, r₃, hr₃, hu₃_eq, ht₃_mem, hnorm₃⟩ :=
      exists_aux_time hw₀ hα₃_lo hα₃_hi (show 4 < 2 * Real.pi by linarith)
        (show 2 * Real.pi < 16 by linarith)
    have hlog₃ : Complex.log (disc (t₃, z₀)) = ↑(Real.log r₃) + ↑α₃ * Complex.I :=
      hu₃_eq ▸ log_of_slit hr₃ (by linarith [(loAng_bounds (z₀ 0)).1])
        (by linarith [(hiAng_bounds (z₀ 0)).2])
    let w₃ : Fin 1 → ℂ := flowMap (t₃, z₀)
    have hc₃ : angShift (w₃ 0) = Real.pi / 8 := by
      simp [angShift, w₃, hnorm₃]
    let α₂ : ℝ := 3 * Real.pi / 4 - ε / 2
    have hα₂ : α₂ = 3 * Real.pi / 4 - ε / 2 := rfl
    have hu₂_eq : disc (t₁ - t₃, w₃) = ↑(rb / r₃) * Complex.exp (↑α₂ * Complex.I) := by
      have hu₃_ne : disc (t₃, z₀) ≠ 0 := Complex.slitPlane_ne_zero ht₃_mem.1
      have hratio : disc (t₁ - t₃, w₃) = disc (t₁, z₀) / disc (t₃, z₀) := by
        have hsq : (w₃ 0) ^ 2 = (z₀ 0) ^ 2 / disc (t₃, z₀) := flowMap_sq hu₃_ne
        change 1 - 2 * (t₁ - t₃) * (w₃ 0) ^ 2 = disc (t₁, z₀) / disc (t₃, z₀)
        rw [hsq]
        have hd1 : disc (t₁, z₀) = 1 - 2 * t₁ * (z₀ 0) ^ 2 := rfl
        have hd3 : disc (t₃, z₀) = 1 - 2 * t₃ * (z₀ 0) ^ 2 := rfl
        field_simp [hu₃_ne]
        rw [hd1, hd3]; ring
      rw [hratio, hu₁_eq, hu₃_eq, mul_div_mul_comm, ← Complex.exp_sub, Complex.ofReal_div]
      congr 1
      have hdiff : α₁ - α₃ = α₂ - 2 * Real.pi := by
        have := hiAng_sub_loAng (z₀ 0); simp only [α₁, α₃, α₂]; linarith
      have hexp : (↑α₁ : ℂ) * Complex.I - ↑α₃ * Complex.I =
          ↑α₂ * Complex.I - ↑(2 * Real.pi) * Complex.I := by
        rw [← sub_mul, ← Complex.ofReal_sub, hdiff]; push_cast; ring
      rw [hexp, Complex.exp_sub, show (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * Real.pi * Complex.I
        by push_cast; rfl, Complex.exp_two_pi_mul_I, div_one]
    obtain ⟨hsl₂, harg₂, hlog₂⟩ := polar_mem_slitPlane_and_arg (r := rb / r₃) (α := α₂)
      (div_pos hrb hr₃) (by linarith) (by linarith)
    have hs_mem : (t₁ - t₃, w₃) ∈ flowDom := by
      refine ⟨hu₂_eq ▸ hsl₂, ?_, ?_⟩ <;> rw [hu₂_eq, harg₂]
      · have hlo3 : loAng (w₃ 0) = -(5 * Real.pi / 8) + angShift (w₃ 0) := rfl
        rw [hlo3, hc₃]; linarith
      · have hhi3 : hiAng (w₃ 0) = 5 * Real.pi / 8 + angShift (w₃ 0) := rfl
        rw [hhi3, hc₃]; linarith
    have hcoc_eq : φ' (t₁ - t₃, φ' (t₃, z₀)) = φ' (t₁, z₀) := by
      have hsum : (t₁ - t₃) + t₃ = t₁ := sub_add_cancel t₁ t₃
      have hs' : (t₁ - t₃, φ' (t₃, z₀)) ∈ D' := by
        rw [← heq ht₃_mem]; exact hsub hs_mem
      have ht₁' : ((t₁ - t₃) + t₃, z₀) ∈ D' := by
        rw [hsum]; exact (hball ht₁B).1
      simpa [hsum] using hcoc' z₀ t₃ (t₁ - t₃) (hsub ht₃_mem) hs' ht₁'
    have hlhs : φ' (t₁ - t₃, φ' (t₃, z₀)) 0 = -flowMap (t₁, z₀) 0 := by
      rw [← heq ht₃_mem, ← heq hs_mem]
      change (z₀ 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t₃, z₀)))) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t₁ - t₃, w₃))) =
        -(z₀ 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t₁, z₀))))
      rw [mul_assoc, ← Complex.exp_add, ← mul_add, hlog₃, hu₂_eq, hlog₂, hlog₁]
      have hlr : Real.log r₃ + Real.log (rb / r₃) = Real.log rb := by
        rw [Real.log_div hrb.ne' hr₃.ne']; ring
      have hang : α₃ + α₂ = α₁ + 2 * Real.pi := by
        have := hiAng_sub_loAng (z₀ 0); simp only [α₁, α₃, α₂]; linarith
      have hexp_sum : -(1 / 2 : ℂ) *
          (↑(Real.log r₃) + ↑α₃ * Complex.I + (↑(Real.log (rb / r₃)) + ↑α₂ * Complex.I)) =
          -(1 / 2 : ℂ) * (↑(Real.log rb) + ↑α₁ * Complex.I) - ↑Real.pi * Complex.I := by
        have h1 : (↑(Real.log r₃) : ℂ) + ↑(Real.log (rb / r₃)) = ↑(Real.log rb) := by
          exact_mod_cast hlr
        have h2 : (↑α₃ : ℂ) + ↑α₂ = ↑α₁ + 2 * ↑Real.pi := by exact_mod_cast hang
        linear_combination -(1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * Complex.I * h2
      rw [hexp_sum, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg]
    have hrhs : φ' (t₁, z₀) 0 = flowMap (t₁, z₀) 0 := by rw [hφ'_eq t₁ ht₁B]
    have hne_fl : flowMap (t₁, z₀) 0 ≠ 0 :=
      mul_ne_zero hw₀ (Complex.exp_ne_zero _)
    have hneg_self : -flowMap (t₁, z₀) 0 = flowMap (t₁, z₀) 0 := by
      rw [← hlhs, ← hrhs, hcoc_eq]
    exact hne_fl (neg_eq_self.mp hneg_self)
  · -- Upper boundary: ub.arg = hiAng (z₀ 0).
    let α₁ : ℝ := hiAng (z₀ 0) + ε
    have ht₁B : tOf α₁ ∈ Metric.ball tb δ := hηball (by
      rw [Real.dist_eq, hcase_hi]
      have : α₁ - hiAng (z₀ 0) = ε := by simp [α₁]
      rw [this, abs_of_pos hε]
      exact hε_η)
    let t₁ : ℂ := tOf α₁
    have hu₁_eq : disc (t₁, z₀) = ↑rb * Complex.exp (↑α₁ * Complex.I) := by
      simp only [disc, t₁, tOf]; field_simp [h2w]; ring
    have hα₁_pi1 : -Real.pi < α₁ := by linarith [(hiAng_bounds (z₀ 0)).1]
    have hα₁_pi2 : α₁ < Real.pi := by linarith [(hiAng_bounds (z₀ 0)).2]
    have hlog₁ := hu₁_eq ▸ log_of_slit hrb hα₁_pi1 hα₁_pi2
    let α₃ : ℝ := loAng (z₀ 0) + ε / 2
    have hα₃_lo : loAng (z₀ 0) < α₃ := by simp only [α₃]; linarith
    have hα₃_hi : α₃ < hiAng (z₀ 0) := by
      have := hiAng_sub_loAng (z₀ 0); simp only [α₃]; linarith
    obtain ⟨t₃, r₃, hr₃, hu₃_eq, ht₃_mem, hnorm₃⟩ :=
      exists_aux_time hw₀ hα₃_lo hα₃_hi (show 4 < 3 * Real.pi by linarith)
        (show 3 * Real.pi < 16 by linarith)
    have hlog₃ : Complex.log (disc (t₃, z₀)) = ↑(Real.log r₃) + ↑α₃ * Complex.I :=
      hu₃_eq ▸ log_of_slit hr₃ (by linarith [(loAng_bounds (z₀ 0)).1])
        (by linarith [(hiAng_bounds (z₀ 0)).2])
    let w₃ : Fin 1 → ℂ := flowMap (t₃, z₀)
    have hc₃ : angShift (w₃ 0) = -(Real.pi / 8) := by
      have hcos3 : Real.cos (3 * Real.pi) = -1 := by
        rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_pi]
      simp only [angShift, w₃, hnorm₃, hcos3]
      ring
    let α₂ : ℝ := -(3 * Real.pi / 4) + ε / 2
    have hα₂ : α₂ = -(3 * Real.pi / 4) + ε / 2 := rfl
    have hu₂_eq : disc (t₁ - t₃, w₃) = ↑(rb / r₃) * Complex.exp (↑α₂ * Complex.I) := by
      have hu₃_ne : disc (t₃, z₀) ≠ 0 := Complex.slitPlane_ne_zero ht₃_mem.1
      have hratio : disc (t₁ - t₃, w₃) = disc (t₁, z₀) / disc (t₃, z₀) := by
        have hsq : (w₃ 0) ^ 2 = (z₀ 0) ^ 2 / disc (t₃, z₀) := flowMap_sq hu₃_ne
        change 1 - 2 * (t₁ - t₃) * (w₃ 0) ^ 2 = disc (t₁, z₀) / disc (t₃, z₀)
        rw [hsq]
        have hd1 : disc (t₁, z₀) = 1 - 2 * t₁ * (z₀ 0) ^ 2 := rfl
        have hd3 : disc (t₃, z₀) = 1 - 2 * t₃ * (z₀ 0) ^ 2 := rfl
        field_simp [hu₃_ne]
        rw [hd1, hd3]; ring
      rw [hratio, hu₁_eq, hu₃_eq, mul_div_mul_comm, ← Complex.exp_sub, Complex.ofReal_div]
      congr 1
      have hdiff : α₁ - α₃ = α₂ + 2 * Real.pi := by
        have := hiAng_sub_loAng (z₀ 0); simp only [α₁, α₃, α₂]; linarith
      have hexp : (↑α₁ : ℂ) * Complex.I - ↑α₃ * Complex.I =
          ↑α₂ * Complex.I + ↑(2 * Real.pi) * Complex.I := by
        rw [← sub_mul, ← Complex.ofReal_sub, hdiff]; push_cast; ring
      rw [hexp, Complex.exp_add, show (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * Real.pi * Complex.I
        by push_cast; rfl, Complex.exp_two_pi_mul_I, mul_one]
    obtain ⟨hsl₂, harg₂, hlog₂⟩ := polar_mem_slitPlane_and_arg (r := rb / r₃) (α := α₂)
      (div_pos hrb hr₃) (by linarith) (by linarith)
    have hs_mem : (t₁ - t₃, w₃) ∈ flowDom := by
      refine ⟨hu₂_eq ▸ hsl₂, ?_, ?_⟩ <;> rw [hu₂_eq, harg₂]
      · have hlo3 : loAng (w₃ 0) = -(5 * Real.pi / 8) + angShift (w₃ 0) := rfl
        rw [hlo3, hc₃]; linarith
      · have hhi3 : hiAng (w₃ 0) = 5 * Real.pi / 8 + angShift (w₃ 0) := rfl
        rw [hhi3, hc₃]; linarith
    have hcoc_eq : φ' (t₁ - t₃, φ' (t₃, z₀)) = φ' (t₁, z₀) := by
      have hsum : (t₁ - t₃) + t₃ = t₁ := sub_add_cancel t₁ t₃
      have hs' : (t₁ - t₃, φ' (t₃, z₀)) ∈ D' := by
        rw [← heq ht₃_mem]; exact hsub hs_mem
      have ht₁' : ((t₁ - t₃) + t₃, z₀) ∈ D' := by
        rw [hsum]; exact (hball ht₁B).1
      simpa [hsum] using hcoc' z₀ t₃ (t₁ - t₃) (hsub ht₃_mem) hs' ht₁'
    have hlhs : φ' (t₁ - t₃, φ' (t₃, z₀)) 0 = -flowMap (t₁, z₀) 0 := by
      rw [← heq ht₃_mem, ← heq hs_mem]
      change (z₀ 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t₃, z₀)))) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t₁ - t₃, w₃))) =
        -(z₀ 0 * Complex.exp (-(1 / 2 : ℂ) * Complex.log (disc (t₁, z₀))))
      rw [mul_assoc, ← Complex.exp_add, ← mul_add, hlog₃, hu₂_eq, hlog₂, hlog₁]
      have hlr : Real.log r₃ + Real.log (rb / r₃) = Real.log rb := by
        rw [Real.log_div hrb.ne' hr₃.ne']; ring
      have hang : α₃ + α₂ = α₁ - 2 * Real.pi := by
        have := hiAng_sub_loAng (z₀ 0); simp only [α₁, α₃, α₂]; linarith
      have hexp_sum : -(1 / 2 : ℂ) *
          (↑(Real.log r₃) + ↑α₃ * Complex.I + (↑(Real.log (rb / r₃)) + ↑α₂ * Complex.I)) =
          -(1 / 2 : ℂ) * (↑(Real.log rb) + ↑α₁ * Complex.I) + ↑Real.pi * Complex.I := by
        have h1 : (↑(Real.log r₃) : ℂ) + ↑(Real.log (rb / r₃)) = ↑(Real.log rb) := by
          exact_mod_cast hlr
        have h2 : (↑α₃ : ℂ) + ↑α₂ = ↑α₁ - 2 * ↑Real.pi := by exact_mod_cast hang
        linear_combination -(1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * Complex.I * h2
      rw [hexp_sum, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one, mul_neg]
    have hrhs : φ' (t₁, z₀) 0 = flowMap (t₁, z₀) 0 := by rw [hφ'_eq t₁ ht₁B]
    have hne_fl : flowMap (t₁, z₀) 0 ≠ 0 :=
      mul_ne_zero hw₀ (Complex.exp_ne_zero _)
    have hneg_self : -flowMap (t₁, z₀) 0 = flowMap (t₁, z₀) 0 := by
      rw [← hlhs, ← hrhs, hcoc_eq]
    exact hne_fl (neg_eq_self.mp hneg_self)

/-! ### Failure of `IsDomainOfHolomorphy` via Hartogs-Cauchy analytic continuation -/

/-- Value of `loAng` on the circle `‖ζ - 1‖ = 1 / 2`, strictly less than `loAng 1 = -π / 2`. -/
private noncomputable def circleLoAng : ℝ :=
  -(5 * Real.pi / 8) + (Real.pi / 8) * Real.cos ((1 / 2 : ℝ) ^ 2)

/-- Cutoff angle `α_* ∈ (circleLoAng, -π / 2)`. -/
private noncomputable def cutAng : ℝ :=
  (circleLoAng + -(Real.pi / 2)) / 2

private lemma cutAng_bounds :
    -(3 * Real.pi / 4) < circleLoAng ∧ circleLoAng < cutAng ∧ cutAng < -(Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt : Real.cos ((1 / 2 : ℝ) ^ 2) < 1 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := (1 / 2 : ℝ) ^ 2)
        le_rfl (by linarith) (by norm_num)
  have hcos_gt : -1 < Real.cos ((1 / 2 : ℝ) ^ 2) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl
      (by linarith [Real.pi_gt_three])
  have h1 : -(3 * Real.pi / 4) < circleLoAng := by
    unfold circleLoAng; nlinarith
  have h2 : circleLoAng < -(Real.pi / 2) := by
    unfold circleLoAng; nlinarith
  unfold cutAng
  exact ⟨h1, by linarith, by linarith⟩

/-- Open region `reg a₀ = {(t, z) : ‖z_0 - 1‖ < 1/2, u ∈ slitPlane, arg u ∈ (a₀, 0)}`. -/
private def hartogsReg (a₀ : ℝ) : Set P1 :=
  {p : P1 | ‖p.2 0 - 1‖ < 1 / 2 ∧ disc p ∈ Complex.slitPlane ∧
    a₀ < (disc p).arg ∧ (disc p).arg < 0}

private lemma isOpen_hartogsReg (a₀ : ℝ) : IsOpen (hartogsReg a₀) :=
  (isOpen_lt (((continuous_apply 0).comp continuous_snd).sub continuous_const).norm
    continuous_const).inter
    (isOpen_slit_arg_between continuous_const continuous_const)

private lemma isConnected_hartogsReg {a₀ : ℝ} (ha1 : -Real.pi < a₀) (ha2 : a₀ < 0) :
    IsConnected (hartogsReg a₀) := by
  let B : Set ((ℝ × ℝ) × ℂ) := (Set.Ioi 0 ×ˢ Set.Ioo a₀ 0) ×ˢ Metric.ball (1 : ℂ) (1 / 2)
  have hB : IsConnected B :=
    (isConnected_Ioi.prod (isConnected_Ioo ha2)).prod
      ((convex_ball (1 : ℂ) (1 / 2)).isConnected
        (Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1 / 2)))
  let Φ : (ℝ × ℝ) × ℂ → P1 := fun q =>
    ((1 - ↑q.1.1 * Complex.exp (↑q.1.2 * Complex.I)) / (2 * q.2 ^ 2), fun _ => q.2)
  have hne_ball : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2), 2 * w ^ 2 ≠ 0 := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_ball, dist_zero_left, norm_one] at hw
      norm_num at hw
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hw0)
  have hΦ : ContinuousOn Φ B := by
    refine ContinuousOn.prodMk ?_ (continuous_pi fun _ => continuous_snd).continuousOn
    refine ContinuousOn.div ?_ ?_ (fun q hq => hne_ball q.2 hq.2)
    · exact (continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
              continuous_const)))).continuousOn
    · exact (continuous_const.mul (continuous_snd.pow 2)).continuousOn
  have himg : Φ '' B = hartogsReg a₀ := by
    ext p
    constructor
    · rintro ⟨⟨⟨r, α⟩, w⟩, ⟨⟨hr, hα1, hα2⟩, hw⟩, rfl⟩
      have hw0 : w ≠ 0 := fun h0 => (hne_ball w hw) (by simp [h0])
      have hd : disc (Φ ((r, α), w)) = ↑r * Complex.exp (↑α * Complex.I) := by
        simp only [disc, Φ]; field_simp [hw0]; ring
      obtain ⟨hsl, harg, _⟩ :=
        polar_mem_slitPlane_and_arg hr (lt_trans ha1 hα1) (lt_trans hα2 Real.pi_pos)
      have hw' : ‖w - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      refine ⟨hw', ?_, ?_, ?_⟩ <;> simp only [hd, hsl, harg, hα1, hα2]
    · rintro ⟨hw, hsl, hlo, hhi⟩
      have hwB : p.2 0 ∈ Metric.ball (1 : ℂ) (1 / 2) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw0 : p.2 0 ≠ 0 := fun h0 => (hne_ball (p.2 0) hwB) (by simp [h0])
      have hne : disc p ≠ 0 := Complex.slitPlane_ne_zero hsl
      refine ⟨((‖disc p‖, (disc p).arg), p.2 0),
        ⟨⟨norm_pos_iff.mpr hne, hlo, hhi⟩, hwB⟩, ?_⟩
      apply Prod.ext
      · change (1 - ↑‖disc p‖ * Complex.exp (↑(disc p).arg * Complex.I)) / (2 * (p.2 0) ^ 2) =
            p.1
        rw [Complex.norm_mul_exp_arg_mul_I]
        simp only [disc]
        field_simp [hw0]
        ring
      · ext i; fin_cases i; rfl
  rw [← himg]
  exact hB.image Φ hΦ

/-- Auxiliary map shifting the second coordinate to `ζ` while keeping `disc` invariant. -/
private noncomputable def shiftPt (p : P1) (ζ : ℂ) : P1 :=
  (p.1 * (p.2 0) ^ 2 / ζ ^ 2, fun _ => ζ)

private lemma disc_shiftPt (p : P1) {ζ : ℂ} (hζ : ζ ≠ 0) :
    disc (shiftPt p ζ) = disc p := by
  simp only [disc, shiftPt]
  have hζ2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ
  field_simp [hζ2]

private lemma ne_zero_of_dist_one_le {ζ : ℂ} (hζ : ‖ζ - 1‖ ≤ 1 / 2) : ζ ≠ 0 := by
  intro h0
  rw [h0] at hζ
  norm_num at hζ

private lemma shiftPt_mem_flowDom_on_circle {p : P1} (hp : p ∈ hartogsReg cutAng)
    {ζ : ℂ} (hζ : ‖ζ - 1‖ = 1 / 2) : shiftPt p ζ ∈ flowDom := by
  have hζ0 : ζ ≠ 0 := ne_zero_of_dist_one_le hζ.le
  rw [flowDom]
  change disc (shiftPt p ζ) ∈ Complex.slitPlane ∧
    loAng ζ < (disc (shiftPt p ζ)).arg ∧ (disc (shiftPt p ζ)).arg < hiAng ζ
  rw [disc_shiftPt p hζ0]
  have hlo : loAng ζ = circleLoAng := by simp [loAng, angShift, circleLoAng, hζ]
  exact ⟨hp.2.1, hlo ▸ lt_trans cutAng_bounds.2.1 hp.2.2.1,
    lt_trans hp.2.2.2 (lt_of_lt_of_le (by positivity) (hiAng_bounds ζ).1)⟩

private lemma eq_cauchy_integral_of_mem_ball {g : ℂ → ℂ} {w₀ u : ℂ} {R ρ : ℝ}
    (hRρ : R < ρ) (hg : DifferentiableOn ℂ g (Metric.ball w₀ ρ)) (hu : u ∈ Metric.ball w₀ R) :
    g u = (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap w₀ R) α * (g (circleMap w₀ R α) / (circleMap w₀ R α - u)) := by
  have hci := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    Set.countable_empty hu
    (hg.continuousOn.mono (Metric.closedBall_subset_ball hRρ))
    (fun v hv => hg.differentiableAt
      (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hv.1) hRρ))))
  have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h1 : (2 * ↑Real.pi * Complex.I)⁻¹ * (∮ v in C(w₀, R), g v / (v - u)) = g u := by
    rw [hci, inv_mul_cancel_left₀ h2pi_ne]
  simpa only [circleIntegral, smul_eq_mul] using h1.symm

/-- Parametric differentiation of the Cauchy kernel integral on a subball. -/
private lemma hasDerivAt_cauchy_integral {g : ℂ → ℂ} {w₀ z : ℂ} {R ρ : ℝ}
    (hR : 0 < R) (hRρ : R < ρ) (hcont : ContinuousOn g (Metric.ball w₀ ρ))
    (hz : dist z w₀ < R) :
    HasDerivAt
      (fun u : ℂ => ∫ α in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap w₀ R) α * (g (circleMap w₀ R α) / (circleMap w₀ R α - u)))
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap w₀ R) α * (g (circleMap w₀ R α) / (circleMap w₀ R α - z) ^ 2)) z := by
  let c : ℝ → ℂ := circleMap w₀ R
  let c' : ℝ → ℂ := deriv c
  have hc_cont : Continuous c := continuous_circleMap w₀ R
  have hc'_cont : Continuous c' := by
    have heq : c' = fun α : ℝ => circleMap 0 R α * Complex.I :=
      funext fun α => deriv_circleMap w₀ R α
    rw [heq]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hcdist : ∀ α : ℝ, ‖c α - w₀‖ = R := fun α => by
    simp only [c, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let ε : ℝ := (R - dist z w₀) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hden_lb : ∀ u ∈ Metric.ball z ε, ∀ α : ℝ, ε ≤ ‖c α - u‖ := by
    intro u hu α
    have h1 : ‖u - z‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have h2 : ‖z - w₀‖ = dist z w₀ := (dist_eq_norm z w₀).symm
    have h3 := norm_add_le (u - z) (z - w₀)
    rw [sub_add_sub_cancel] at h3
    have h4 := norm_sub_norm_le (c α - w₀) (u - w₀)
    rw [sub_sub_sub_cancel_right, hcdist α] at h4
    simp only [ε] at h1 ⊢
    linarith
  have hfc_cont : Continuous (fun α : ℝ => c' α * g (c α)) :=
    hc'_cont.mul (hcont.comp_continuous hc_cont fun α => by
      rw [Metric.mem_ball, dist_eq_norm, hcdist α]; exact hRρ)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hfc_cont.continuousOn
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := (mul_pos two_pos Real.pi_pos).le
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u α => c' α * (g (c α) / (c α - u)))
    (F' := fun u α => c' α * (g (c α) / (c α - u) ^ 2))
    (bound := fun _ => max C₀ 0 / ε ^ 2)
    (Metric.ball_mem_nhds z hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hε) fun u hu => ?_
    have hne : ∀ α : ℝ, c α - u ≠ 0 := fun α h0 => by
      have := hden_lb u hu α; rw [h0, norm_zero] at this; linarith
    exact ((hfc_cont.div (hc_cont.sub continuous_const) hne).congr
      fun _ => mul_div_assoc _ _ _).aestronglyMeasurable
  · have hne : ∀ α : ℝ, c α - z ≠ 0 := fun α h0 => by
      have := hden_lb z (Metric.mem_ball_self hε) α; rw [h0, norm_zero] at this; linarith
    exact ((hfc_cont.div (hc_cont.sub continuous_const) hne).congr
      fun _ => mul_div_assoc _ _ _).intervalIntegrable _ _
  · have hne : ∀ α : ℝ, (c α - z) ^ 2 ≠ 0 := fun α => pow_ne_zero 2 fun h0 => by
      have := hden_lb z (Metric.mem_ball_self hε) α; rw [h0, norm_zero] at this; linarith
    exact ((hfc_cont.div ((hc_cont.sub continuous_const).pow 2) hne).congr
      fun _ => mul_div_assoc _ _ _).aestronglyMeasurable
  · refine Eventually.of_forall fun α hα u hu => ?_
    rw [Set.uIoc_of_le h2pi] at hα
    have hlb := hden_lb u hu α
    have hnum_le : ‖c' α * g (c α)‖ ≤ max C₀ 0 :=
      le_trans (hC₀ α (Set.Ioc_subset_Icc_self hα)) (le_max_left _ _)
    rw [← mul_div_assoc, norm_div, norm_pow]
    exact div_le_div₀ (le_max_right C₀ 0) hnum_le (sq_pos_of_pos hε) (by nlinarith)
  · refine Eventually.of_forall fun α _ u hu => ?_
    have hne : c α - u ≠ 0 := fun h0 => by
      have := hden_lb u hu α; rw [h0, norm_zero] at this; linarith
    have hsub : HasDerivAt (fun v : ℂ => c α - v) (-1) u := (hasDerivAt_id u).const_sub (c α)
    have hinv := (hasDerivAt_inv hne).comp (h₂ := fun y : ℂ => y⁻¹) u hsub
    have hmul := (hinv.const_mul (g (c α))).const_mul (c' α)
    have hd_eq : c' α * (g (c α) * (-((c α - u) ^ 2)⁻¹ * -1)) =
        c' α * (g (c α) / (c α - u) ^ 2) := by
      simp only [div_eq_mul_inv]; ring
    rw [hd_eq] at hmul
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      change c' α * (g (c α) / (c α - v)) = c' α * (g (c α) * (c α - v)⁻¹)
      rw [div_eq_mul_inv])

/-- One-variable Cauchy integral formula for the first derivative on a disk. -/
private lemma deriv_eq_cauchy_integral {g : ℂ → ℂ} {w₀ z : ℂ} {R ρ : ℝ}
    (hR : 0 < R) (hRρ : R < ρ) (hg : DifferentiableOn ℂ g (Metric.ball w₀ ρ))
    (hz : dist z w₀ < R) :
    deriv g z = (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap w₀ R) α * (g (circleMap w₀ R α) / (circleMap w₀ R α - z) ^ 2) := by
  have hd := (hasDerivAt_cauchy_integral hR hRρ hg.continuousOn hz).const_mul
    (2 * ↑Real.pi * Complex.I)⁻¹
  let ε : ℝ := (R - dist z w₀) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hev : ∀ᶠ u in 𝓝 z, g u = (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap w₀ R) α * (g (circleMap w₀ R α) / (circleMap w₀ R α - u)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hε) fun u hu => ?_
    have h1 : dist u z < ε := Metric.mem_ball.mp hu
    have hu_b : u ∈ Metric.ball w₀ R := Metric.mem_ball.mpr
      (lt_of_le_of_lt (dist_triangle u z w₀) (by simp only [ε] at h1; linarith))
    exact eq_cauchy_integral_of_mem_ball hRρ hg hu_b
  exact (HasDerivAt.congr_of_eventuallyEq hd hev).deriv

/-- Continuity at a point of an interval integral with jointly continuous integrand on a
closed-ball neighborhood times `[0, 2π]`. -/
private lemma continuousAt_twoPi_integral
    {H : ℂ × ℂ → ℝ → ℂ} {x₀ : ℂ × ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hH : ContinuousOn (fun z : (ℂ × ℂ) × ℝ => H z.1 z.2)
      (Metric.closedBall x₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) :
    ContinuousAt (fun x : ℂ × ℂ => ∫ α in (0 : ℝ)..(2 * Real.pi), H x α) x₀ := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn hH
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := (mul_pos two_pos Real.pi_pos).le
  have hnhd : Metric.closedBall x₀ δ ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hδ
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => M) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.eventually_of_mem hnhd fun x hx => ?_
    exact (hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hα => ⟨hx, Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le h2pi] at hα)⟩)
      ).aestronglyMeasurable measurableSet_uIoc
  · refine Filter.eventually_of_mem hnhd fun x hx => Eventually.of_forall fun α hα =>
      hM (x, α) ⟨hx, Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le h2pi] at hα)⟩
  · exact Eventually.of_forall fun α hα =>
      (hH.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le h2pi] at hα)⟩)
        ).continuousAt hnhd

/-- Joint continuity of a parametric Cauchy-derivative integral on a half-radius ball. -/
private noncomputable def cderivKer (g : ℂ × ℂ → ℂ) (w₀ : ℂ) (R : ℝ) (x : ℂ × ℂ) (α : ℝ) : ℂ :=
  deriv (circleMap w₀ R) α * (g (circleMap w₀ R α, x.2) / (circleMap w₀ R α - x.1) ^ 2)

private lemma continuousOn_cauchy_deriv_kernel {g : ℂ × ℂ → ℂ} {w₀ ζ₀ : ℂ} {r R ρ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRρ : R < ρ) (hg : ContinuousOn g (Metric.ball (w₀, ζ₀) ρ)) :
    ContinuousOn (fun z : (ℂ × ℂ) × ℝ => cderivKer g w₀ R z.1 z.2)
      (Metric.closedBall (w₀, ζ₀) (r / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hR : 0 < R := lt_trans hr hrR
  have hc_cont : Continuous (circleMap w₀ R) := continuous_circleMap w₀ R
  have hc'_cont : Continuous (deriv (circleMap w₀ R)) := by
    have heq : deriv (circleMap w₀ R) = fun α : ℝ => circleMap 0 R α * Complex.I :=
      funext fun α => deriv_circleMap w₀ R α
    rw [heq]
    exact (continuous_mul_const Complex.I).comp (continuous_circleMap 0 R)
  have hcdist : ∀ α : ℝ, dist (circleMap w₀ R α) w₀ = R := fun α => by
    rw [dist_eq_norm]
    simp only [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let Kset : Set ((ℂ × ℂ) × ℝ) :=
    Metric.closedBall (w₀, ζ₀) (r / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hnum_c : ContinuousOn (fun z : (ℂ × ℂ) × ℝ => g (circleMap w₀ R z.2, z.1.2)) Kset :=
    hg.comp ((hc_cont.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn fun z hz => by
        have h1 : dist z.1 (w₀, ζ₀) < r :=
          lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1) (half_lt_self hr)
        have hx2 : dist z.1.2 ζ₀ < ρ :=
          lt_trans (lt_of_le_of_lt (le_max_right _ _) h1) (lt_trans hrR hRρ)
        refine Metric.mem_ball.mpr (max_lt ?_ hx2)
        rw [hcdist z.2]; exact hRρ
  have hden_c : Continuous (fun z : (ℂ × ℂ) × ℝ => (circleMap w₀ R z.2 - z.1.1) ^ 2) :=
    ((hc_cont.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).pow 2
  have hden_nz : ∀ z ∈ Kset, (circleMap w₀ R z.2 - z.1.1) ^ 2 ≠ 0 := fun z hz =>
    pow_ne_zero 2 (sub_ne_zero.mpr fun heq => by
      have h1 : dist z.1 (w₀, ζ₀) < r :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1) (half_lt_self hr)
      have hx1 : dist z.1.1 w₀ < R := lt_trans (lt_of_le_of_lt (le_max_left _ _) h1) hrR
      have hd1 : dist (circleMap w₀ R z.2) w₀ = R := hcdist z.2
      rw [heq] at hd1; linarith)
  exact (hc'_cont.comp continuous_snd).continuousOn.mul (hnum_c.div hden_c.continuousOn hden_nz)

private lemma continuousAt_const_mul_fn {X : Type*} [TopologicalSpace X]
    {F : X → ℂ} {x₀ : X} (c : ℂ) (hF : ContinuousAt F x₀) :
    ContinuousAt (fun x : X => c * F x) x₀ :=
  continuousAt_const.mul hF

/-- Joint continuity of the partial complex derivative `∂_w f(w, ζ)` on
`{(w, ζ) : (w, fun _ => ζ) ∈ flowDom}`, proved via Cauchy's derivative integral formula. -/
private lemma continuousOn_partial_fst {f : P1 → ℂ} (hf : DifferentiableOn ℂ f flowDom) :
    ContinuousOn (fun x : ℂ × ℂ => deriv (fun u : ℂ => f (u, fun _ => x.2)) x.1)
      {x : ℂ × ℂ | (x.1, fun _ => x.2) ∈ flowDom} := by
  let emb : ℂ × ℂ → P1 := fun x => (x.1, fun _ => x.2)
  have hemb_diff : Differentiable ℂ emb :=
    differentiable_fst.prodMk (differentiable_pi.mpr fun _ => differentiable_snd)
  intro ⟨w₀, ζ₀⟩ hw₀
  obtain ⟨ρ, hρ, hρsub⟩ :=
    Metric.isOpen_iff.mp (isOpen_flowDom.preimage hemb_diff.continuous) (w₀, ζ₀) hw₀
  have hr : 0 < ρ / 3 := by linarith
  have hrρ : 2 * (ρ / 3) < ρ := by linarith
  let g : ℂ × ℂ → ℂ := f ∘ emb
  have hg_cont : ContinuousOn g (Metric.ball (w₀, ζ₀) ρ) :=
    hf.continuousOn.comp hemb_diff.continuous.continuousOn hρsub
  have hker := continuousOn_cauchy_deriv_kernel hr (by linarith : ρ / 3 < 2 * (ρ / 3)) hrρ hg_cont
  have hint0 := continuousAt_twoPi_integral (H := cderivKer g w₀ (2 * (ρ / 3))) (half_pos hr) hker
  have hint := continuousAt_const_mul_fn (X := ℂ × ℂ)
    (F := fun x : ℂ × ℂ => ∫ α in (0 : ℝ)..(2 * Real.pi), cderivKer g w₀ (2 * (ρ / 3)) x α)
    (x₀ := (w₀, ζ₀)) ((2 * ↑Real.pi * Complex.I)⁻¹ : ℂ) hint0
  have hev : ∀ᶠ x in 𝓝 (w₀, ζ₀),
      (2 * ↑Real.pi * Complex.I)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi), cderivKer g w₀ (2 * (ρ / 3)) x α =
        deriv (fun u : ℂ => f (u, fun _ => x.2)) x.1 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (w₀, ζ₀) hr) fun x hx => ?_
    have hx' := max_lt_iff.mp (Metric.mem_ball.mp hx)
    have hdiff_u : DifferentiableOn ℂ (fun u : ℂ => g (u, x.2)) (Metric.ball w₀ ρ) := by
      intro u hu
      have hmem : emb (u, x.2) ∈ flowDom :=
        hρsub (Metric.mem_ball.mpr (max_lt_iff.mpr ⟨Metric.mem_ball.mp hu, by linarith [hx'.2]⟩))
      have h1 : DifferentiableAt ℂ f (emb (u, x.2)) :=
        hf.differentiableAt (isOpen_flowDom.mem_nhds hmem)
      have h2 : DifferentiableAt ℂ (fun v : ℂ => emb (v, x.2)) u :=
        differentiableAt_id.prodMk (differentiableAt_const (fun _ : Fin 1 => x.2))
      exact (DifferentiableAt.comp (g := f) u h1 h2).differentiableWithinAt
    exact (deriv_eq_cauchy_integral (mul_pos two_pos hr) hrρ hdiff_u (by linarith [hx'.1])).symm
  exact (hint.congr hev).continuousWithinAt

private lemma cauchy_eqOn {f : P1 → ℂ} (hf : DifferentiableOn ℂ f flowDom)
    {p : P1} (hp : p ∈ hartogsReg (-(Real.pi / 2))) :
    f p = (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap (1 : ℂ) (1 / 2)) θ *
          (f (shiftPt p (circleMap (1 : ℂ) (1 / 2) θ)) /
            (circleMap (1 : ℂ) (1 / 2) θ - p.2 0)) := by
  have hshift_ball : ∀ ζ ∈ Metric.closedBall (1 : ℂ) (1 / 2), shiftPt p ζ ∈ flowDom := by
    intro ζ hζ
    have hζle : ‖ζ - 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have hζ0 : ζ ≠ 0 := ne_zero_of_dist_one_le hζle
    refine ⟨?_, ?_, ?_⟩ <;> rw [disc_shiftPt p hζ0]
    · exact hp.2.1
    · exact lt_of_le_of_lt (loAng_bounds ζ).2 hp.2.2.1
    · exact lt_trans hp.2.2.2 (lt_of_lt_of_le (half_pos Real.pi_pos) (hiAng_bounds ζ).1)
  let g : ℂ → ℂ := fun ζ => f (shiftPt p ζ)
  have hg_diff : ∀ ζ ∈ Metric.closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ g ζ := by
    intro ζ hζ
    have hζle : ‖ζ - 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have hζ0 : ζ ≠ 0 := ne_zero_of_dist_one_le hζle
    have h1 : DifferentiableAt ℂ (fun u : ℂ => p.1 * (p.2 0) ^ 2 / u ^ 2) ζ :=
      (differentiableAt_const (p.1 * (p.2 0) ^ 2)).div (differentiableAt_id.pow 2)
        (pow_ne_zero 2 hζ0)
    have h2 : DifferentiableAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) ζ :=
      differentiableAt_pi.mpr fun _ => differentiableAt_id
    have hs : DifferentiableAt ℂ (shiftPt p) ζ := h1.prodMk h2
    exact DifferentiableAt.comp (g := f) ζ
      (hf.differentiableAt (isOpen_flowDom.mem_nhds (hshift_ball ζ hζ))) hs
  have hcauchy : (∮ ζ in C((1 : ℂ), 1 / 2), g ζ / (ζ - p.2 0)) =
      (2 * ↑Real.pi * Complex.I) * g (p.2 0) :=
    Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      Set.countable_empty
      (by simpa [Metric.mem_ball, dist_eq_norm] using hp.1)
      (fun ζ hζ => (hg_diff ζ hζ).continuousAt.continuousWithinAt)
      (fun ζ ⟨hζ, _⟩ => hg_diff ζ (Metric.ball_subset_closedBall hζ))
  have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hg_self : g (p.2 0) = f p := by
    have hw2 : (p.2 0) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_dist_one_le hp.1.le)
    have hsp : shiftPt p (p.2 0) = p := by
      apply Prod.ext
      · simp only [shiftPt, mul_div_cancel_right₀ _ hw2]
      · ext i; fin_cases i; rfl
    change f (shiftPt p (p.2 0)) = f p
    rw [hsp]
  have hrhs : (2 * ↑Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((1 : ℂ), 1 / 2), g ζ / (ζ - p.2 0)) = f p := by
    rw [hcauchy, inv_mul_cancel_left₀ h2pi_ne, hg_self]
  simpa only [circleIntegral, g, smul_eq_mul] using hrhs.symm

private noncomputable def cauchyKernel (f : P1 → ℂ) (p : P1) (θ : ℝ) : ℂ :=
  let γθ : ℂ := circleMap (1 : ℂ) (1 / 2) θ
  deriv (circleMap (1 : ℂ) (1 / 2)) θ * (f (shiftPt p γθ) / (γθ - p.2 0))

private noncomputable def fstCLM : P1 →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)

private noncomputable def snd0CLM : P1 →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))

private noncomputable def cauchyKernelFDeriv (f : P1 → ℂ) (p : P1) (θ : ℝ) : P1 →L[ℂ] ℂ :=
  let γθ : ℂ := circleMap (1 : ℂ) (1 / 2) θ
  let γ'θ : ℂ := deriv (circleMap (1 : ℂ) (1 / 2)) θ
  let w : ℂ := p.1 * (p.2 0) ^ 2 / γθ ^ 2
  let dw : P1 →L[ℂ] ℂ :=
    ((p.2 0) ^ 2 / γθ ^ 2) • fstCLM + (2 * p.1 * p.2 0 / γθ ^ 2) • snd0CLM
  let d1 : ℂ := deriv (fun u : ℂ => f (u, fun _ => γθ)) w
  let den : ℂ := γθ - p.2 0
  (γ'θ / den ^ 2) • ((den * d1) • dw + f (shiftPt p γθ) • snd0CLM)

private lemma circleMap_half_dist (θ : ℝ) : ‖circleMap (1 : ℂ) (1 / 2) θ - 1‖ = 1 / 2 := by
  simp [circleMap]

private lemma circleMap_half_ne_zero (θ : ℝ) : circleMap (1 : ℂ) (1 / 2) θ ≠ 0 :=
  ne_zero_of_dist_one_le (circleMap_half_dist θ).le

private lemma circleMap_half_sub_ne {p : P1} (hp : ‖p.2 0 - 1‖ < 1 / 2) (θ : ℝ) :
    circleMap (1 : ℂ) (1 / 2) θ - p.2 0 ≠ 0 := by
  intro h0
  have := circleMap_half_dist θ
  rw [sub_eq_zero.mp h0] at this
  linarith

private lemma continuous_deriv_circleMap_half :
    Continuous (deriv (circleMap (1 : ℂ) (1 / 2))) := by
  have heq : deriv (circleMap (1 : ℂ) (1 / 2)) =
      fun θ : ℝ => circleMap 0 (1 / 2) θ * Complex.I :=
    funext fun θ => deriv_circleMap (1 : ℂ) (1 / 2) θ
  rw [heq]
  exact (continuous_circleMap 0 (1 / 2)).mul continuous_const

private lemma hasFDerivAt_cauchyKernel {f : P1 → ℂ} (hf : DifferentiableOn ℂ f flowDom)
    {p : P1} (hp : p ∈ hartogsReg cutAng) (θ : ℝ) :
    HasFDerivAt (fun q : P1 => cauchyKernel f q θ) (cauchyKernelFDeriv f p θ) p := by
  set γθ : ℂ := circleMap (1 : ℂ) (1 / 2) θ
  set γ'θ : ℂ := deriv (circleMap (1 : ℂ) (1 / 2)) θ
  have hf1 : HasFDerivAt (fun q : P1 => q.1) fstCLM p := fstCLM.hasFDerivAt
  have hf2 : HasFDerivAt (fun q : P1 => q.2 0) snd0CLM p := snd0CLM.hasFDerivAt
  have hsq' : HasFDerivAt (fun q : P1 => (q.2 0) ^ 2) ((2 * p.2 0) • snd0CLM) p := by
    have hsq := hf2.mul hf2
    have heq : p.2 0 • snd0CLM + p.2 0 • snd0CLM = (2 * p.2 0) • snd0CLM :=
      ContinuousLinearMap.ext fun _ => by simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rw [heq] at hsq
    exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun q => sq (q.2 0))
  have hprod := hf1.mul hsq'
  let dw : P1 →L[ℂ] ℂ :=
    ((p.2 0) ^ 2 / γθ ^ 2) • fstCLM + (2 * p.1 * p.2 0 / γθ ^ 2) • snd0CLM
  have hw : HasFDerivAt (fun q : P1 => q.1 * (q.2 0) ^ 2 / γθ ^ 2) dw p := by
    have hsm := hprod.const_smul ((γθ ^ 2)⁻¹)
    have hdl : (γθ ^ 2)⁻¹ • (p.1 • ((2 * p.2 0) • snd0CLM) + (p.2 0) ^ 2 • fstCLM) = dw :=
      ContinuousLinearMap.ext fun _ => by
        simp only [dw, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
    rw [hdl] at hsm
    exact hsm.congr_of_eventuallyEq (Eventually.of_forall fun q => by
      change q.1 * (q.2 0) ^ 2 / γθ ^ 2 = (γθ ^ 2)⁻¹ * (q.1 * (q.2 0) ^ 2); ring)
  let w : ℂ := p.1 * (p.2 0) ^ 2 / γθ ^ 2
  let d1 : ℂ := deriv (fun u : ℂ => f (u, fun _ => γθ)) w
  have hfw : HasDerivAt (fun u : ℂ => f (u, fun _ => γθ)) d1 w := by
    have h1 : DifferentiableAt ℂ f (w, fun _ => γθ) :=
      hf.differentiableAt (isOpen_flowDom.mem_nhds
        (shiftPt_mem_flowDom_on_circle hp (circleMap_half_dist θ)))
    have h2 : DifferentiableAt ℂ (fun u : ℂ => (u, fun _ : Fin 1 => γθ)) w :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := f) w h1 h2).hasDerivAt
  have hnum : HasFDerivAt (fun q : P1 => f (shiftPt q γθ)) (d1 • dw) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun u : ℂ => f (u, fun _ => γθ)) p hfw hw
  have hden : HasFDerivAt (fun q : P1 => γθ - q.2 0) (0 - snd0CLM) p :=
    (hasFDerivAt_const γθ p).sub hf2
  have hden_ne : γθ - p.2 0 ≠ 0 := circleMap_half_sub_ne hp.1 θ
  have hinv : HasFDerivAt (fun q : P1 => (γθ - q.2 0)⁻¹)
      ((-((γθ - p.2 0) ^ 2)⁻¹) • (0 - snd0CLM)) p :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt p hden
  have hscaled := (hnum.mul hinv).const_smul γ'θ
  have hlin_eq : γ'θ • (f (shiftPt p γθ) • ((-((γθ - p.2 0) ^ 2)⁻¹) • (0 - snd0CLM)) +
      (γθ - p.2 0)⁻¹ • (d1 • dw)) = cauchyKernelFDeriv f p θ :=
    ContinuousLinearMap.ext fun _ => by
      simp only [cauchyKernelFDeriv, γθ, γ'θ, dw, w, d1, add_apply, smul_apply, sub_apply,
        zero_apply, smul_eq_mul]
      field_simp [hden_ne]
      ring
  rw [hlin_eq] at hscaled
  exact hscaled.congr_of_eventuallyEq (Eventually.of_forall fun q => by
    change γ'θ * (f (shiftPt q γθ) * (γθ - q.2 0)⁻¹) =
      γ'θ * (f (shiftPt q γθ) / (γθ - q.2 0))
    rw [div_eq_mul_inv])

private lemma continuousOn_cauchyKernel {f : P1 → ℂ} (hf : DifferentiableOn ℂ f flowDom) :
    ContinuousOn (fun y : P1 × ℝ => cauchyKernel f y.1 y.2) (hartogsReg cutAng ×ˢ Set.univ) := by
  have hp1 : Continuous (fun y : P1 × ℝ => y.1.1) := continuous_fst.comp continuous_fst
  have hp2 : Continuous (fun y : P1 × ℝ => y.1.2 0) := continuous_snd0.comp continuous_fst
  have hg1 : Continuous (fun y : P1 × ℝ => circleMap (1 : ℂ) (1 / 2) y.2) :=
    (continuous_circleMap (1 : ℂ) (1 / 2)).comp continuous_snd
  have hw_c : Continuous
      (fun y : P1 × ℝ => y.1.1 * (y.1.2 0) ^ 2 / (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2) :=
    (hp1.mul (hp2.pow 2)).div (hg1.pow 2) (fun y => pow_ne_zero 2 (circleMap_half_ne_zero y.2))
  have hnum_c : ContinuousOn
      (fun y : P1 × ℝ => f (shiftPt y.1 (circleMap (1 : ℂ) (1 / 2) y.2)))
      (hartogsReg cutAng ×ˢ Set.univ) :=
    hf.continuousOn.comp (hw_c.prodMk (continuous_pi fun _ => hg1)).continuousOn
      (fun y hy => shiftPt_mem_flowDom_on_circle hy.1 (circleMap_half_dist y.2))
  refine (continuous_deriv_circleMap_half.comp continuous_snd).continuousOn.mul ?_
  exact hnum_c.div (hg1.sub hp2).continuousOn (fun y hy => circleMap_half_sub_ne hy.1.1 y.2)

private lemma continuousOn_cauchyKernelFDeriv {f : P1 → ℂ} (hf : DifferentiableOn ℂ f flowDom) :
    ContinuousOn (fun y : P1 × ℝ => cauchyKernelFDeriv f y.1 y.2)
      (hartogsReg cutAng ×ˢ Set.univ) := by
  have hp1 : Continuous (fun y : P1 × ℝ => y.1.1) := continuous_fst.comp continuous_fst
  have hp2 : Continuous (fun y : P1 × ℝ => y.1.2 0) := continuous_snd0.comp continuous_fst
  have hg1 : Continuous (fun y : P1 × ℝ => circleMap (1 : ℂ) (1 / 2) y.2) :=
    (continuous_circleMap (1 : ℂ) (1 / 2)).comp continuous_snd
  have hg2 : Continuous (fun y : P1 × ℝ => (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2) := hg1.pow 2
  have hg2_ne : ∀ y : P1 × ℝ, (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2 ≠ 0 :=
    fun y => pow_ne_zero 2 (circleMap_half_ne_zero y.2)
  have hw_c : Continuous
      (fun y : P1 × ℝ => y.1.1 * (y.1.2 0) ^ 2 / (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2) :=
    (hp1.mul (hp2.pow 2)).div hg2 hg2_ne
  have hdw_c : Continuous (fun y : P1 × ℝ =>
      ((y.1.2 0) ^ 2 / (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2) • fstCLM +
        (2 * y.1.1 * y.1.2 0 / (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2) • snd0CLM) :=
    (((hp2.pow 2).div hg2 hg2_ne).smul continuous_const).add
      ((((hp1.const_mul (2 : ℂ)).mul hp2).div hg2 hg2_ne).smul continuous_const)
  have hden_c : Continuous (fun y : P1 × ℝ => circleMap (1 : ℂ) (1 / 2) y.2 - y.1.2 0) :=
    hg1.sub hp2
  have hd1_c : ContinuousOn (fun y : P1 × ℝ =>
      deriv (fun u : ℂ => f (u, fun _ => circleMap (1 : ℂ) (1 / 2) y.2))
        (y.1.1 * (y.1.2 0) ^ 2 / (circleMap (1 : ℂ) (1 / 2) y.2) ^ 2))
      (hartogsReg cutAng ×ˢ Set.univ) :=
    (continuousOn_partial_fst hf).comp (hw_c.prodMk hg1).continuousOn
      (fun y hy => shiftPt_mem_flowDom_on_circle hy.1 (circleMap_half_dist y.2))
  have hnum_c : ContinuousOn
      (fun y : P1 × ℝ => f (shiftPt y.1 (circleMap (1 : ℂ) (1 / 2) y.2)))
      (hartogsReg cutAng ×ˢ Set.univ) :=
    hf.continuousOn.comp (hw_c.prodMk (continuous_pi fun _ => hg1)).continuousOn
      (fun y hy => shiftPt_mem_flowDom_on_circle hy.1 (circleMap_half_dist y.2))
  have hpref : ContinuousOn (fun y : P1 × ℝ =>
      deriv (circleMap (1 : ℂ) (1 / 2)) y.2 / (circleMap (1 : ℂ) (1 / 2) y.2 - y.1.2 0) ^ 2)
      (hartogsReg cutAng ×ˢ Set.univ) :=
    (continuous_deriv_circleMap_half.comp continuous_snd).continuousOn.div
      (hden_c.pow 2).continuousOn (fun y hy => pow_ne_zero 2 (circleMap_half_sub_ne hy.1.1 y.2))
  exact hpref.smul (((hden_c.continuousOn.mul hd1_c).smul hdw_c.continuousOn).add
    (hnum_c.smul continuousOn_const))

/-- Holomorphic extension from `U₁ = hartogsReg (-π / 2)` to `U₂ = hartogsReg cutAng` for any
holomorphic function `f` on `flowDom`, via Cauchy's integral formula on `|ζ - 1| = 1 / 2`. -/
private lemma cauchy_extend {f : P1 → ℂ} (hf : DifferentiableOn ℂ f flowDom) :
    ∃ F : P1 → ℂ, DifferentiableOn ℂ F (hartogsReg cutAng) ∧
      Set.EqOn f F (hartogsReg (-(Real.pi / 2))) := by
  refine ⟨fun p => (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), cauchyKernel f p θ, ?_, fun _ hp => cauchy_eqOn hf hp⟩
  intro p₀ hp₀
  have hK_cont := continuousOn_cauchyKernel hf
  have hfd_cont := continuousOn_cauchyKernelFDeriv hf
  obtain ⟨δ, hδ, hcb⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_hartogsReg cutAng).mem_nhds hp₀)
  have hcomp : IsCompact (Metric.closedBall p₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall p₀ δ).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hfd_cont.mono (Set.prod_mono hcb (Set.subset_univ _)))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := (mul_pos two_pos Real.pi_pos).le
  have hparam : HasFDerivAt
      (fun p : P1 => ∫ θ in (0 : ℝ)..(2 * Real.pi), cauchyKernel f p θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), cauchyKernelFDeriv f p₀ θ) p₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ) (F := cauchyKernel f) (F' := cauchyKernelFDeriv f) (bound := fun _ => B)
      (Metric.ball_mem_nhds p₀ hδ) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hδ) fun p hp => ?_
      exact (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hcb (Metric.ball_subset_closedBall hp), trivial⟩)
        ).aestronglyMeasurable measurableSet_uIoc
    · exact (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hp₀, trivial⟩)).intervalIntegrable
    · exact (hfd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hp₀, trivial⟩)).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun θ hθ p hp => ?_
      rw [Set.uIoc_of_le h2pi] at hθ
      exact hB (p, θ) ⟨Metric.ball_subset_closedBall hp, Set.Ioc_subset_Icc_self hθ⟩
    · exact Eventually.of_forall fun θ _ p hp =>
        hasFDerivAt_cauchyKernel hf (hcb (Metric.ball_subset_closedBall hp)) θ
  have hsm := hparam.const_smul ((2 * ↑Real.pi * Complex.I)⁻¹ : ℂ)
  exact hsm.differentiableAt.differentiableWithinAt

private lemma not_isDomainOfHolomorphy_flowDom : ¬ IsDomainOfHolomorphy flowDom := by
  intro ⟨_, hno⟩
  refine hno ⟨hartogsReg (-(Real.pi / 2)), hartogsReg cutAng,
    isOpen_hartogsReg _, isOpen_hartogsReg _, ?_, ?_, ?_, ?_, fun f hf => cauchy_extend hf⟩
  · -- U₁ is nonempty.
    let p₁ : P1 := ((1 - Complex.exp (↑(-(Real.pi / 4)) * Complex.I)) / 2, fun _ => 1)
    refine ⟨p₁, ?_⟩
    have hd : disc p₁ = (↑(1 : ℝ) : ℂ) * Complex.exp (↑(-(Real.pi / 4)) * Complex.I) := by
      simp only [disc, p₁]; norm_num; ring
    obtain ⟨hsl, harg, _⟩ := polar_mem_slitPlane_and_arg (r := 1) (α := -(Real.pi / 4))
      one_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨by simp [p₁], hd ▸ hsl, ?_, ?_⟩ <;> rw [hd, harg] <;> linarith [Real.pi_pos]
  · -- U₁ ⊆ U₂ ∩ flowDom.
    intro p hp
    refine ⟨⟨hp.1, hp.2.1, lt_trans cutAng_bounds.2.2 hp.2.2.1, hp.2.2.2⟩,
      ⟨hp.2.1, lt_of_le_of_lt (loAng_bounds (p.2 0)).2 hp.2.2.1,
        lt_trans hp.2.2.2 (lt_of_lt_of_le (by positivity) (hiAng_bounds (p.2 0)).1)⟩⟩
  · -- U₂ is connected.
    exact isConnected_hartogsReg
      (by linarith [cutAng_bounds.1, cutAng_bounds.2.1, Real.pi_pos])
      (by linarith [cutAng_bounds.2.2, Real.pi_pos])
  · -- ¬ U₂ ⊆ flowDom, witnessed by p₀ = ((1 + i) / 2, 1) with disc p₀ = -i.
    intro hsub
    let p₀ : P1 := ((1 + Complex.I) / 2, fun _ => 1)
    have hd : disc p₀ = -Complex.I := by simp only [disc, p₀]; ring
    have hsl : (-Complex.I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))
    have harg : (-Complex.I).arg = -(Real.pi / 2) := Complex.arg_neg_I
    have hp₀U₂ : p₀ ∈ hartogsReg cutAng :=
      ⟨by simp [p₀], hd ▸ hsl, hd ▸ harg ▸ cutAng_bounds.2.2,
        hd ▸ harg ▸ by linarith [Real.pi_pos]⟩
    have hp₀D : p₀ ∈ flowDom := hsub hp₀U₂
    have hlo1 : loAng 1 = -(Real.pi / 2) := by
      simp only [loAng, angShift, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.cos_zero]
      ring
    have hlt := hp₀D.2.1
    rw [hd, harg, hlo1] at hlt
    exact lt_irrefl _ hlt

end MO313481

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313481.main) := by
  intro h
  exact MO313481.not_isDomainOfHolomorphy_flowDom
    (h 1 Nat.one_pos MO313481.vecField MO313481.differentiable_vecField
      MO313481.flowDom MO313481.flowMap MO313481.isMaximalHolomorphicFlow_witness)
