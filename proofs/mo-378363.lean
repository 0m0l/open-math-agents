import OMAStatements.S_mo_378363
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum

/-!
# Integral trajectories and separatrices of rational vector fields

A closed set contains a short analytic arc in the field direction at each
regular nonzero point. At a pole of order m it contains such an arc in each
of the m + 1 outgoing directions specified by the leading Laurent coefficient.
The conjecture says that the set contains the forward integral trajectories
from its regular points and the outgoing separatrices from its poles.

The field is given by coprime complex polynomials. Near a pole the forward
time parameter is s = t^(m + 1)/(m + 1), so the separatrix satisfies
γ'(t) = t^m V(γ(t)) and has the prescribed nonzero initial velocity.

Source: https://mathoverflow.net/questions/378363
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_378363

open Filter Set
open scoped Topology




open Polynomial

/-- The order and coefficient prescribed by the punctured limit are the
polynomial multiplicity and the value of the regularized numerator. -/
theorem pole_factor {p q : Polynomial ℂ} {a c : ℂ} {m : ℕ}
    (hq : q ≠ 0) (hc : IsCoprime p q) (hpole : HasPole p q a m c) :
    q.rootMultiplicity a = m ∧ ∃ r : Polynomial ℂ,
      q = (X - C a) ^ m * r ∧ r.eval a ≠ 0 ∧ p.eval a / r.eval a = c := by
  obtain ⟨hqa, _, hc0, hlim⟩ := hpole
  have hpa : p.eval a ≠ 0 := by
    intro hpa0
    obtain ⟨u, v, huv⟩ := hc
    have h := congrArg (Polynomial.eval a) huv
    simp [hpa0, hqa] at h
  let k := q.rootMultiplicity a
  obtain ⟨r, hr, hndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq a
  have hr0 : r.eval a ≠ 0 := by
    intro h
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  let g : ℂ → ℂ := fun z => p.eval z / r.eval z
  have hgnz : g a ≠ 0 := div_ne_zero hpa hr0
  have hgc : ContinuousAt g a :=
    p.continuous.continuousAt.div r.continuous.continuousAt hr0
  have hg : Tendsto g (𝓝[≠] a) (𝓝 (g a)) :=
    hgc.tendsto.mono_left nhdsWithin_le_nhds
  have hre : ∀ z : ℂ, q.eval z = (z - a) ^ k * r.eval z := by
    intro z
    simpa only [k, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using
      congrArg (Polynomial.eval z) hr
  have hav : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have hrv : ∀ᶠ z in 𝓝[≠] a, r.eval z ≠ 0 :=
    (r.continuous.continuousAt.eventually_ne hr0).filter_mono nhdsWithin_le_nhds
  have heq : (fun z => field p q z * (z - a) ^ k) =ᶠ[𝓝[≠] a] g := by
    filter_upwards [hav, hrv] with z hz hz'
    have hpw : (z - a) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    simp only [field, hre]
    dsimp [g]
    field_simp
  have hpow (n : ℕ) (hn : n ≠ 0) : Tendsto (fun z : ℂ => (z - a) ^ n) (𝓝[≠] a) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝 0) := by
      have hsub : Continuous (fun z : ℂ => z - a) := continuous_id.sub continuous_const
      have hsubT : Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝 (a - a)) :=
        hsub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using hsubT
    simpa only [zero_pow hn] using h.pow n
  have hmk : ¬ k < m := by
    intro hlt
    have hmul : Tendsto (fun z => g z * (z - a) ^ (m - k)) (𝓝[≠] a) (𝓝 0) := by
      simpa only [mul_zero] using hg.mul (hpow (m - k) (Nat.sub_ne_zero_of_lt hlt))
    have hconvert : (fun z => g z * (z - a) ^ (m - k)) =ᶠ[𝓝[≠] a]
        (fun z => field p q z * (z - a) ^ m) := by
      filter_upwards [heq] with z hz
      rw [← hz, mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact hc0 (tendsto_nhds_unique hlim (hmul.congr' hconvert))
  have hkm : ¬ m < k := by
    intro hlt
    have hmul : Tendsto (fun z => (field p q z * (z - a) ^ m) * (z - a) ^ (k - m))
        (𝓝[≠] a) (𝓝 0) := by
      simpa only [mul_zero] using hlim.mul (hpow (k - m) (Nat.sub_ne_zero_of_lt hlt))
    have hconvert : (fun z => (field p q z * (z - a) ^ m) * (z - a) ^ (k - m))
        =ᶠ[𝓝[≠] a] g := by
      filter_upwards [heq] with z hz
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
      exact hz
    exact hgnz (tendsto_nhds_unique hg (hmul.congr' hconvert))
  have hk : k = m := le_antisymm (le_of_not_gt hkm) (le_of_not_gt hmk)
  refine ⟨hk, r, ?_, hr0, ?_⟩
  · simpa only [← hk] using hr
  · have h := hg.congr' heq.symm
    rw [hk] at h
    exact tendsto_nhds_unique h hlim


end OMA.S_mo_378363

open Filter Set
open scoped Topology

namespace LTS.MO378363

/-- Local rightward invariance from every visited point in a closed set
extends through the whole half-open time interval. -/
theorem mapsTo_Ico_of_short_forward {X : Type*} [TopologicalSpace X]
    {S : Set X} {γ : ℝ → X} {T : ℝ} (hS : IsClosed S)
    (hγ : ContinuousOn γ (Ico 0 T)) (hstart : γ 0 ∈ S)
    (hforward : ∀ t ∈ Ico 0 T, γ t ∈ S →
      ∃ u ∈ Ioo t T, MapsTo γ (Icc t u) S) : MapsTo γ (Ico 0 T) S := by
  intro b hb
  let G : Set ℝ := {t | t ∈ Icc 0 b ∧ MapsTo γ (Icc 0 t) S}
  have h0 : 0 ∈ G := by
    exact ⟨⟨le_rfl, hb.1⟩, fun t ht => by simpa [le_antisymm ht.2 ht.1] using hstart⟩
  have hne : G.Nonempty := ⟨0, h0⟩
  have hbd : BddAbove G := ⟨b, fun _ ht => ht.1.2⟩
  let z := sSup G
  have hz0 : 0 ≤ z := le_csSup hbd h0
  have hzb : z ≤ b := csSup_le hne fun _ ht => ht.1.2
  have hprev : MapsTo γ (Ico 0 z) S := by
    intro u hu
    obtain ⟨w, hw, huw⟩ := exists_lt_of_lt_csSup hne hu.2
    exact hw.2 ⟨hu.1, huw.le⟩
  have hzS : γ z ∈ S := by
    rcases lt_or_eq_of_le hz0 with hz | hz
    · have hcont : ContinuousOn γ (closure (Ico 0 z)) := by
        rw [closure_Ico hz.ne]
        exact hγ.mono fun _ ht => ⟨ht.1, lt_of_le_of_lt (ht.2.trans hzb) hb.2⟩
      have hcl := hprev.closure_of_continuousOn hcont
      rw [closure_Ico hz.ne, hS.closure_eq] at hcl
      exact hcl ⟨hz0, le_rfl⟩
    · simpa only [← hz] using hstart
  have heq : z = b := by
    by_contra hn
    have hlt : z < b := lt_of_le_of_ne hzb hn
    obtain ⟨u, hu, hnew⟩ := hforward z ⟨hz0, hlt.trans hb.2⟩ hzS
    let w := min b u
    have hzw : z < w := lt_min hlt hu.1
    have hwG : w ∈ G := by
      refine ⟨⟨hz0.trans hzw.le, min_le_left _ _⟩, ?_⟩
      intro s hs
      by_cases hsz : s < z
      · exact hprev ⟨hs.1, hsz⟩
      · exact hnew ⟨le_of_not_gt hsz, hs.2.trans (min_le_right _ _)⟩
    exact hzw.not_ge (le_csSup hbd hwG)
  simpa only [heq] using hzS


end LTS.MO378363

open Filter Set
open scoped Topology

namespace LTS.MO378363

noncomputable def scaledPole (g : ℂ → ℂ) (m : ℕ) (a t u : ℂ) : ℂ :=
  g (a + t * u) / u ^ m

noncomputable def scaledPoleD (g g' : ℂ → ℂ) (m : ℕ) (a t u : ℂ) : ℂ :=
  ((g' (a + t * u) * t) * u ^ m -
    g (a + t * u) * ((m : ℂ) * u ^ (m - 1))) / (u ^ m) ^ 2

theorem hasDerivAt_scaledPole {g g' : ℂ → ℂ} {m : ℕ} {a t u : ℂ}
    (hg : HasDerivAt g (g' (a + t * u)) (a + t * u)) (hu : u ≠ 0) :
    HasDerivAt (scaledPole g m a t) (scaledPoleD g g' m a t u) u := by
  have hlin : HasDerivAt (fun x : ℂ => a + t * x) t u := by
    simpa only [id_eq, mul_one] using ((HasDerivAt.const_mul t (hasDerivAt_id u)).const_add a)
  have hnum : HasDerivAt (fun x => g (a + t * x)) (g' (a + t * u) * t) u :=
    hg.comp u hlin
  have hden : HasDerivAt (fun x : ℂ => x ^ m) ((m : ℂ) * u ^ (m - 1)) u := by
    exact hasDerivAt_pow m u
  exact hnum.fun_div hden (pow_ne_zero m hu)

theorem scaledPoleD_at_zero {g g' : ℂ → ℂ} {m : ℕ} {a v : ℂ}
    (hv : v ≠ 0) (hg : g a = v ^ (m + 1)) :
    scaledPoleD g g' m a 0 v = -(m : ℂ) := by
  cases m with
  | zero => simp [scaledPoleD]
  | succ m =>
    simp only [scaledPoleD, zero_mul, add_zero, mul_zero, zero_sub, hg, Nat.add_sub_cancel]
    rw [pow_succ v (m + 1), pow_succ v m]
    field_simp

theorem continuousAt_scaledPoleD {g g' : ℂ → ℂ} {m : ℕ} {a v : ℂ}
    (hg : ContinuousAt g a) (hg' : ContinuousAt g' a) (hv : v ≠ 0) :
    ContinuousAt (fun tu : ℂ × ℂ => scaledPoleD g g' m a tu.1 tu.2) (0, v) := by
  have he : ContinuousAt (fun tu : ℂ × ℂ => a + tu.1 * tu.2) (0, v) := by fun_prop
  have heq : (fun tu : ℂ × ℂ => a + tu.1 * tu.2) (0, v) = a := by simp
  have hc : ContinuousAt (fun tu : ℂ × ℂ => g (a + tu.1 * tu.2)) (0, v) := by
    exact hg.comp_of_eq he heq
  have hc' : ContinuousAt (fun tu : ℂ × ℂ => g' (a + tu.1 * tu.2)) (0, v) := by
    exact hg'.comp_of_eq he heq
  unfold scaledPoleD
  have ht : ContinuousAt (fun tu : ℂ × ℂ => tu.1) (0, v) := continuousAt_fst
  have hu : ContinuousAt (fun tu : ℂ × ℂ => tu.2) (0, v) := continuousAt_snd
  refine (((hc'.mul ht).mul (hu.pow m)).sub
    (hc.mul (continuousAt_const.mul (hu.pow (m - 1))))).div ((hu.pow m).pow 2) ?_
  exact pow_ne_zero _ (pow_ne_zero _ hv)


theorem dissipative_of_centered_secant {H : ℂ → ℂ} {M : ℝ} {x y : ℂ}
    (h : ‖H x - H y + (M : ℂ) * (x - y)‖ ≤ M * ‖x - y‖) :
    ((star (x - y)) * (H x - H y)).re ≤ 0 := by
  let d := x - y
  let e := H x - H y
  change ‖e + (M : ℂ) * d‖ ≤ M * ‖d‖ at h
  change (star d * e).re ≤ 0
  have hnorm : ‖star d‖ = ‖d‖ := Complex.norm_conj d
  have hreal : (star d * ((M : ℂ) * d)).re = M * ‖d‖ ^ 2 := by
    change ((starRingEnd ℂ) d * ((M : ℂ) * d)).re = _
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre := Complex.re_le_norm (star d * (e + (M : ℂ) * d))
  rw [norm_mul, hnorm, mul_add, Complex.add_re, hreal] at hre
  have hmul := mul_le_mul_of_nonneg_left h (norm_nonneg d)
  nlinarith only [hre, hmul]

/-- The rescaled field is dissipative in a single disk and in a uniform
neighborhood of time zero. -/
theorem scaledPole_dissipative {g g' : ℂ → ℂ} {m : ℕ} {a v : ℂ}
    (hm : 0 < m) (hv : v ≠ 0) (hg₀ : g a = v ^ (m + 1))
    (hg : ContinuousAt g a) (hg' : ContinuousAt g' a)
    (hd : ∀ᶠ z in 𝓝 a, HasDerivAt g (g' z) z) :
    ∃ r : ℝ, 0 < r ∧ ∀ t x y : ℂ, dist t 0 < r →
      x ∈ Metric.ball v r → y ∈ Metric.ball v r →
      (star (x - y) * (scaledPole g m a t x - scaledPole g m a t y)).re ≤ 0 := by
  let D : ℂ × ℂ → ℂ := fun tu => scaledPoleD g g' m a tu.1 tu.2
  have hD : ContinuousAt D (0, v) := continuousAt_scaledPoleD hg hg' hv
  have hcenter : D (0, v) + (m : ℂ) = 0 := by
    simp only [D, scaledPoleD_at_zero hv hg₀, neg_add_cancel]
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcont : ContinuousAt (fun tu => ‖D tu + (m : ℂ)‖) (0, v) :=
    (hD.add continuousAt_const).norm
  have hsmall : ∀ᶠ tu in 𝓝 ((0 : ℂ), v), ‖D tu + (m : ℂ)‖ < (m : ℝ) := by
    have hlim : Tendsto (fun tu => ‖D tu + (m : ℂ)‖) (𝓝 (0, v)) (𝓝 0) := by
      simpa only [hcenter, norm_zero] using hcont.tendsto
    exact hlim.eventually_lt_const hpos
  have he : ContinuousAt (fun tu : ℂ × ℂ => a + tu.1 * tu.2) (0, v) := by fun_prop
  have heT : Tendsto (fun tu : ℂ × ℂ => a + tu.1 * tu.2) (𝓝 (0, v)) (𝓝 a) := by
    simpa using he.tendsto
  have hgs : ∀ᶠ tu : ℂ × ℂ in 𝓝 (0, v),
      HasDerivAt g (g' (a + tu.1 * tu.2)) (a + tu.1 * tu.2) :=
    heT.eventually hd
  have hvs : ∀ᶠ tu : ℂ × ℂ in 𝓝 (0, v), tu.2 ≠ 0 :=
    continuousAt_snd.eventually_ne hv
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hsmall.and (hgs.and hvs))
  refine ⟨r, hr, ?_⟩
  intro t x y ht hx hy
  have hgood (z : ℂ) (hz : z ∈ Metric.ball v r) :
      ‖D (t, z) + (m : ℂ)‖ < (m : ℝ) ∧
      HasDerivAt g (g' (a + t * z)) (a + t * z) ∧ z ≠ 0 := by
    apply hsub
    exact max_lt ht hz
  let F : ℂ → ℂ := fun z => scaledPole g m a t z + (m : ℂ) * z
  have hder (z : ℂ) (hz : z ∈ Metric.ball v r) :
      HasDerivWithinAt F (D (t, z) + (m : ℂ)) (Metric.ball v r) z := by
    have hlin : HasDerivAt (fun z : ℂ => (m : ℂ) * z) (m : ℂ) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (m : ℂ)
    have hfield := hasDerivAt_scaledPole (m := m) (hgood z hz).2.1 (hgood z hz).2.2
    exact (hfield.fun_add hlin).hasDerivWithinAt
  have hLip := (convex_ball v r).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun z hz => (hgood z hz).1.le) hy hx
  apply dissipative_of_centered_secant (M := (m : ℝ))
  have heq : F x - F y =
      scaledPole g m a t x - scaledPole g m a t y + (m : ℂ) * (x - y) := by
    unfold F
    ring
  simpa only [heq, Complex.ofReal_natCast] using hLip


/-- After peeling off the pole factor, the time scaling cancels it exactly. -/
theorem scaledPole_eq_time_mul_field {p q r : ℂ → ℂ} {m : ℕ} {a t u : ℂ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hr : r (a + t * u) ≠ 0)
    (hq : q (a + t * u) = (a + t * u - a) ^ m * r (a + t * u)) :
    t ^ m * (p (a + t * u) / q (a + t * u)) =
      scaledPole (fun z => p z / r z) m a t u := by
  have hdiff : a + t * u - a = t * u := by ring
  rw [hq, hdiff, mul_pow]
  unfold scaledPole
  field_simp [pow_ne_zero m ht, pow_ne_zero m hu, hr]

/-- Moving back from the rescaled coordinate preserves dissipativity at a
nonnegative real time. -/
theorem dissipative_rescale {a x y p q : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : (star (x - y) * (p - q)).re ≤ 0) :
    (star ((a + (t : ℂ) * x) - (a + (t : ℂ) * y)) * (p - q)).re ≤ 0 := by
  rw [show (a + (t : ℂ) * x) - (a + (t : ℂ) * y) = (t : ℂ) * (x - y) by ring]
  have hstar : star ((t : ℂ) * (x - y)) = (t : ℂ) * star (x - y) := by
    change (starRingEnd ℂ) ((t : ℂ) * (x - y)) = _
    rw [map_mul]
    simp
  rw [hstar, mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos ht h


end LTS.MO378363

open Filter Set
open scoped Topology

namespace LTS.MO378363

/-- A projection that is at least as close as a tangent comparison arc has
the same first-order asymptotics at the pole. No continuity of the projection
selection is assumed. -/
theorem tendsto_scaled_nearest {a v : ℂ} {γ β y : ℝ → ℂ}
    (hγ₀ : γ 0 = a) (hβ₀ : β 0 = a)
    (hγ : HasDerivAt γ v 0) (hβ : HasDerivAt β v 0)
    (hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖y t - γ t‖ ≤ ‖β t - γ t‖) :
    Tendsto (fun t : ℝ => t⁻¹ • (y t - a)) (𝓝[>] 0) (𝓝 v) := by
  let scale : (ℝ → ℂ) → ℝ → ℂ := fun f t => t⁻¹ • (f t - a)
  have hγs : Tendsto (scale γ) (𝓝[>] 0) (𝓝 v) := by
    simpa only [scale, zero_add, hγ₀] using hγ.tendsto_slope_zero_right
  have hβs : Tendsto (scale β) (𝓝[>] 0) (𝓝 v) := by
    simpa only [scale, zero_add, hβ₀] using hβ.tendsto_slope_zero_right
  have hβdist : Tendsto (fun t => ‖scale β t - scale γ t‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hβs.sub hγs).norm
  have hydist : Tendsto (fun t => ‖scale y t - scale γ t‖) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hβdist
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [hnear] with t ht
      simp only [scale, ← smul_sub, sub_sub_sub_cancel_right, norm_smul]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have hdiff : Tendsto (fun t => scale y t - scale γ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hydist
  simpa only [sub_add_cancel, zero_add] using hdiff.add hγs


/-- Select actual closest points of a closed set and obtain the scaled limit
needed to put both inputs of the contractive field in the same disk. -/
theorem exists_tendsto_scaled_nearest {S : Set ℂ} {a v : ℂ} {γ β : ℝ → ℂ}
    (hS : IsClosed S) (ha : a ∈ S)
    (hγ₀ : γ 0 = a) (hβ₀ : β 0 = a)
    (hγ : HasDerivAt γ v 0) (hβ : HasDerivAt β v 0)
    (hβS : ∀ᶠ t in 𝓝[>] (0 : ℝ), β t ∈ S) :
    ∃ y : ℝ → ℂ, (∀ t, y t ∈ S ∧ Metric.infDist (γ t) S = dist (γ t) (y t)) ∧
      Tendsto (fun t : ℝ => t⁻¹ • (y t - a)) (𝓝[>] 0) (𝓝 v) := by
  classical
  choose y hy using fun t => hS.exists_infDist_eq_dist ⟨a, ha⟩ (γ t)
  refine ⟨y, hy, tendsto_scaled_nearest hγ₀ hβ₀ hγ hβ ?_⟩
  filter_upwards [hβS] with t ht
  have hdist := (hy t).2.symm.trans_le (Metric.infDist_le_dist_of_mem (x := γ t) ht)
  simpa only [dist_comm (γ t) (y t), dist_comm (γ t) (β t), dist_eq_norm] using hdist


end LTS.MO378363

open Filter Set
open scoped Topology InnerProductSpace

namespace LTS.MO378363

/-- A moving point of the closed set gives a right upper support for the
squared distance whenever it agrees with a nearest point at the base time. -/
theorem squared_distance_arc_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {γ β : ℝ → E} {t : ℝ} {p q : E}
    (hγ : HasDerivWithinAt γ p (Ici t) t)
    (hβ : HasDerivWithinAt β q (Ici t) t)
    (hnear : Metric.infDist (γ t) S = dist (γ t) (β t))
    (hmem : ∀ᶠ u in 𝓝[>] t, β u ∈ S) :
    ∃ g : ℝ → ℝ,
      HasDerivWithinAt g (2 * ⟪γ t - β t, p - q⟫_ℝ) (Ici t) t ∧
      Metric.infDist (γ t) S ^ 2 = g t ∧
      ∀ᶠ u in 𝓝[>] t, Metric.infDist (γ u) S ^ 2 ≤ g u := by
  refine ⟨fun u => ‖γ u - β u‖ ^ 2, ?_, ?_, ?_⟩
  · have h := (hγ.sub hβ).inner ℝ (hγ.sub hβ)
    have heq : ⟪γ t - β t, p - q⟫_ℝ + ⟪p - q, γ t - β t⟫_ℝ =
        2 * ⟪γ t - β t, p - q⟫_ℝ := by
      rw [real_inner_comm (γ t - β t) (p - q)]
      ring
    simpa only [Pi.sub_apply, real_inner_self_eq_norm_sq, heq] using h
  · rw [hnear, dist_eq_norm]
  · filter_upwards [hmem] with u hu
    have hdist := Metric.infDist_le_dist_of_mem (x := γ u) hu
    rw [dist_eq_norm] at hdist
    exact pow_le_pow_left₀ Metric.infDist_nonneg hdist 2



/-- A differentiable right majorant at each time suffices for Gronwall.
For a squared distance, the majorant comes from a fixed nearest point. -/
theorem nonpos_of_right_comparison {f : ℝ → ℝ} {a b K : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hstart : f a ≤ 0)
    (hcomp : ∀ x ∈ Ico a b, ∃ (g : ℝ → ℝ) (d : ℝ),
      HasDerivWithinAt g d (Ici x) x ∧ d ≤ K * f x ∧
      f x = g x ∧ ∀ᶠ t in 𝓝[>] x, f t ≤ g t) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  have hs : ∀ x ∈ Ico a b, ∀ r, K * f x < r →
      ∃ᶠ t in 𝓝[>] x, (t - x)⁻¹ * (f t - f x) < r := by
    intro x hx r hr
    obtain ⟨g, d, hd, hbound, hxEq, hmajor⟩ := hcomp x hx
    refine (hd.liminf_right_slope_le (hbound.trans_lt hr)).mp ?_
    filter_upwards [hmajor, (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] x, t ∈ Ioi x)] with t hEt hxt
    intro hsl
    rw [slope_def_field, div_eq_mul_inv, mul_comm] at hsl
    have hcoeff : 0 ≤ (t - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hxt.le)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hcoeff) hsl
    rw [hxEq]
    exact sub_le_sub_right hEt _
  intro x hx
  have h := le_gronwallBound_of_liminf_deriv_right_le (ε := 0) hf hs hstart
    (fun t _ => by rw [add_zero]) x hx
  simpa only [gronwallBound_ε0_δ0] using h


/-- Closed-set propagation from moving comparison arcs. The dissipative pole
slice uses K = 0; a regular field may supply a positive local bound. -/
theorem mapsTo_of_arc_distance_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {γ : ℝ → E} {a b K : ℝ}
    (hS : IsClosed S) (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ S)
    (arcs : ∀ t ∈ Ico a b, ∃ (β : ℝ → E) (p q : E),
      HasDerivWithinAt γ p (Ici t) t ∧ HasDerivWithinAt β q (Ici t) t ∧
      Metric.infDist (γ t) S = dist (γ t) (β t) ∧
      (∀ᶠ u in 𝓝[>] t, β u ∈ S) ∧
      2 * ⟪γ t - β t, p - q⟫_ℝ ≤ K * Metric.infDist (γ t) S ^ 2) :
    MapsTo γ (Icc a b) S := by
  let F : ℝ → ℝ := fun t => Metric.infDist (γ t) S ^ 2
  have hF : ContinuousOn F (Icc a b) :=
    ((Metric.continuous_infDist_pt S).comp_continuousOn hγ).pow 2
  have hF₀ : F a ≤ 0 := by simp [F, Metric.infDist_zero_of_mem ha]
  have support : ∀ t ∈ Ico a b, ∃ (g : ℝ → ℝ) (d : ℝ),
      HasDerivWithinAt g d (Ici t) t ∧ d ≤ K * F t ∧
      F t = g t ∧ ∀ᶠ u in 𝓝[>] t, F u ≤ g u := by
    intro t ht
    obtain ⟨β, p, q, hγt, hβt, hnear, hβmem, hbound⟩ := arcs t ht
    obtain ⟨g, hd, hEq, hRest⟩ := squared_distance_arc_support hγt hβt hnear hβmem
    exact ⟨g, _, hd, hbound, hEq, hRest⟩
  have hzero := nonpos_of_right_comparison hF hF₀ support
  intro t ht
  have hsq : F t = 0 := le_antisymm (hzero t ht) (sq_nonneg _)
  have hmem := (Metric.mem_closure_iff_infDist_zero ⟨γ a, ha⟩).mpr
    (sq_eq_zero_iff.mp hsq)
  rwa [hS.closure_eq] at hmem


end LTS.MO378363

namespace OMA.S_mo_378363

noncomputable def timedField (p q : Polynomial ℂ) (m : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) ^ m * field p q z

theorem continuousAt_field {p q : Polynomial ℂ} {z : ℂ} (h : q.eval z ≠ 0) :
    ContinuousAt (field p q) z :=
  p.continuous.continuousAt.div q.continuous.continuousAt h

theorem follows_hasDerivWithinAt {p q : Polynomial ℂ} {γ : ℝ → ℂ}
    {m : ℕ} {T t : ℝ} (h : FollowsField p q γ m T) (ht : t ∈ Ico 0 T)
    (hq : q.eval (γ t) ≠ 0) :
    HasDerivWithinAt γ (timedField p q m t (γ t)) (Ici t) t := by
  rcases eq_or_lt_of_le ht.1 with hz | hz
  · subst t
    have hGt : Ioo (0 : ℝ) T ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT ht.2
    have hc : ContinuousWithinAt γ (Ioo 0 T) 0 :=
      (h.1 0 ht).mono Ioo_subset_Ico_self
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
      hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hGt))
    have htime : Tendsto (fun u : ℝ => (u : ℂ) ^ m) (𝓝[>] 0) (𝓝 (((0 : ℝ) : ℂ) ^ m)) :=
      (Complex.continuous_ofReal.pow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hspeed : Tendsto (fun u : ℝ => timedField p q m u (γ u)) (𝓝[>] 0)
        (𝓝 (timedField p q m 0 (γ 0))) :=
      htime.mul ((continuousAt_field hq).tendsto.comp hγ)
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun u hu => (h.2 u hu).2.differentiableAt.differentiableWithinAt) hc hGt ?_
    apply hspeed.congr'
    filter_upwards [hGt] with u hu
    exact ((h.2 u hu).2.deriv).symm
  · exact ((h.2 t ⟨hz, ht.2⟩).2).hasDerivWithinAt

theorem tangentArc_reparam_right {S : Set ℂ} {y v : ℂ} {t k : ℝ}
    (hArc : HasTangentArc S y v) (hk : 0 ≤ k) :
    ∃ β : ℝ → ℂ, β t = y ∧ HasDerivWithinAt β (k • v) (Ici t) t ∧
      ∀ᶠ u in 𝓝[>] t, β u ∈ S := by
  obtain ⟨T, β, hT, hzero, hβ, _, hmap⟩ := hArc
  let f : ℝ → ℝ := fun u => k * (u - t)
  have hf : HasDerivAt f k t := by
    simpa only [f, id_eq, mul_one] using ((hasDerivAt_id t).sub_const t).const_mul k
  have hf0 : f t = 0 := by simp [f]
  refine ⟨β ∘ f, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, hf0] using hzero
  · exact (hβ.scomp_of_eq t hf hf0.symm).hasDerivWithinAt
  · have hlim : Tendsto f (𝓝[>] t) (𝓝 0) := by
      simpa only [hf0] using hf.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)
    filter_upwards [hlim.eventually_lt_const hT, (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] t, u ∈ Ioi t)]
      with u hu hut
    exact hmap ⟨mul_nonneg hk (sub_nonneg.mpr hut.le), hu⟩

theorem timed_regular_arc {p q : Polynomial ℂ} {m : ℕ} {S : Set ℂ} {y : ℂ} {t : ℝ}
    (hreg : ∀ z ∈ S, q.eval z ≠ 0 → p.eval z ≠ 0 → HasTangentArc S z (field p q z))
    (hy : y ∈ S) (hq : q.eval y ≠ 0) (ht : 0 ≤ t) :
    ∃ β : ℝ → ℂ, β t = y ∧ HasDerivWithinAt β (timedField p q m t y) (Ici t) t ∧
      ∀ᶠ u in 𝓝[>] t, β u ∈ S := by
  by_cases hp : p.eval y = 0
  · refine ⟨fun _ => y, rfl, ?_, Filter.Eventually.of_forall fun _ => hy⟩
    simpa [timedField, field, hp] using (hasDerivAt_const t y).hasDerivWithinAt
  · simpa only [timedField, Complex.real_smul, Complex.ofReal_pow] using
      tangentArc_reparam_right (t := t) (k := t ^ m) (hreg y hy hq hp) (pow_nonneg ht m)

end OMA.S_mo_378363

namespace OMA.S_mo_378363

open LTS.MO378363

theorem regular_short_forward {p q : Polynomial ℂ} {S : Set ℂ}
    {γ : ℝ → ℂ} {T t : ℝ} {m : ℕ} (hS : IsClosed S)
    (hreg : ∀ z ∈ S, q.eval z ≠ 0 → p.eval z ≠ 0 → HasTangentArc S z (field p q z))
    (h : FollowsField p q γ m T) (ht : t ∈ Ico 0 T) (htS : γ t ∈ S)
    (htq : q.eval (γ t) ≠ 0) :
    ∃ b ∈ Ioo t T, MapsTo γ (Icc t b) S := by
  have hd := (p.hasStrictDerivAt (γ t)).fun_div (q.hasStrictDerivAt (γ t)) htq
  obtain ⟨K, U, hUn, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
  have hqN : ∀ᶠ z in 𝓝 (γ t), q.eval z ≠ 0 := q.continuous.continuousAt.eventually_ne htq
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ z in 𝓝 (γ t), z ∈ U from hUn).and hqN)
  have hc0 : Ico (0 : ℝ) T ∈ 𝓝[>] t := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
    exact ⟨ht.1.trans hu.1.le, hu.2⟩
  have hlim : Tendsto γ (𝓝[>] t) (𝓝 (γ t)) :=
    (h.1 t ht).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hc0))
  have hsmall : ∀ᶠ u in 𝓝[>] t, γ u ∈ Metric.ball (γ t) (r / 2) :=
    hlim.eventually (Metric.ball_mem_nhds _ (by linarith))
  obtain ⟨b, htb, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hsmall.and (Ioo_mem_nhdsGT ht.2))
  have hbT : b < T := (hb (show b ∈ Ioc t b from ⟨htb, le_rfl⟩)).2.2
  have hnear (u : ℝ) (hu : u ∈ Icc t b) : dist (γ u) (γ t) < r / 2 := by
    rcases eq_or_lt_of_le hu.1 with hEq | hLt
    · rw [← hEq, dist_self]
      linarith
    · exact (hb (show u ∈ Ioc t b from ⟨hLt, hu.2⟩)).1
  have hγ : ContinuousOn γ (Icc t b) :=
    h.1.mono fun u hu => ⟨ht.1.trans hu.1, hu.2.trans_lt hbT⟩
  refine ⟨b, ⟨htb, hbT⟩, mapsTo_of_arc_distance_comparison (K := 2 * (T ^ m * K))
    hS hγ htS ?_⟩
  intro u hu
  have hu0 : 0 ≤ u := ht.1.trans hu.1
  have huT : u < T := hu.2.trans hbT
  have hu' : u ∈ Icc t b := ⟨hu.1, hu.2.le⟩
  have hx : γ u ∈ Metric.ball (γ t) r := by
    rw [Metric.mem_ball]
    linarith [hnear u hu']
  obtain ⟨y, hy, hyDist⟩ := hS.exists_infDist_eq_dist ⟨γ t, htS⟩ (γ u)
  have hyNear : y ∈ Metric.ball (γ t) r := by
    have hD := dist_triangle y (γ u) (γ t)
    rw [dist_comm y (γ u), ← hyDist] at hD
    have hm := Metric.infDist_le_dist_of_mem (x := γ u) htS
    rw [Metric.mem_ball]
    linarith [hnear u hu']
  have hxGood := hBall hx
  have hyGood := hBall hyNear
  obtain ⟨β, hβ, hβd, hβS⟩ := timed_regular_arc (m := m) hreg hy hyGood.2 hu0
  have hγd := follows_hasDerivWithinAt h ⟨hu0, huT⟩ hxGood.2
  have hnorm : ‖field p q (γ u) - field p q y‖ ≤ K * ‖γ u - y‖ := by
    simpa only [dist_eq_norm, field] using hLip.dist_le_mul (γ u) hxGood.1 y hyGood.1
  have htime : ‖(u : ℂ) ^ m‖ ≤ T ^ m := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    exact pow_le_pow_left₀ hu0 huT.le m
  have hspeed : ‖timedField p q m u (γ u) - timedField p q m u y‖ ≤
      (T ^ m * K) * ‖γ u - y‖ := by
    simp only [timedField, ← mul_sub, norm_mul]
    calc
      _ ≤ T ^ m * (K * ‖γ u - y‖) :=
        mul_le_mul htime hnorm (norm_nonneg _) (pow_nonneg (hu0.trans huT.le) m)
      _ = _ := by ring
  refine ⟨β, _, _, hγd, hβd, by rw [hβ, hyDist], hβS, ?_⟩
  rw [hβ, hyDist, dist_eq_norm]
  calc
    _ ≤ 2 * (‖γ u - y‖ * ‖timedField p q m u (γ u) - timedField p q m u y‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
    _ ≤ 2 * (‖γ u - y‖ * ((T ^ m * K) * ‖γ u - y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspeed (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

end OMA.S_mo_378363

namespace OMA.S_mo_378363

open LTS.MO378363

noncomputable def scaledCoordinate (a : ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  u⁻¹ • (f u - a)

theorem scale_coordinate_eq {a : ℂ} (f : ℝ → ℂ) {u : ℝ} (hu : u ≠ 0) :
    a + (u : ℂ) * scaledCoordinate a f u = f u := by
  rw [scaledCoordinate, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu), one_mul]
  ring

theorem tendsto_of_scaled_coordinate {a v : ℂ} {f : ℝ → ℂ}
    (hf : Tendsto (scaledCoordinate a f) (𝓝[>] 0) (𝓝 v)) :
    Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have hcoe : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim : Tendsto (fun u : ℝ => a + (u : ℂ) * scaledCoordinate a f u) (𝓝[>] 0) (𝓝 a) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hcoe.mul hf)
  apply hlim.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioi 0)] with u hu
  exact scale_coordinate_eq f hu.ne'

theorem pole_short_forward {p q : Polynomial ℂ} {S : Set ℂ}
    {γ : ℝ → ℂ} {T : ℝ} {m : ℕ} {c v : ℂ}
    (hq : q ≠ 0) (hc : IsCoprime p q) (hS : IsClosed S)
    (hreg : ∀ z ∈ S, q.eval z ≠ 0 → p.eval z ≠ 0 → HasTangentArc S z (field p q z))
    (hT : 0 < T) (hstart : γ 0 ∈ S) (hpole : HasPole p q (γ 0) m c)
    (hv : v ^ (m + 1) = c) (hγ₀ : HasDerivAt γ v 0)
    (hdir : HasTangentArc S (γ 0) v) (h : FollowsField p q γ m T) :
    ∃ b ∈ Ioo 0 T, MapsTo γ (Icc 0 b) S := by
  let a := γ 0
  obtain ⟨_, r, hfac, hr₀, hg₀⟩ := pole_factor hq hc hpole
  have hv₀ : v ≠ 0 := by
    intro hn
    subst v
    exact hpole.2.2.1 (by simpa using hv.symm)
  let g : ℂ → ℂ := field p r
  let g' : ℂ → ℂ := fun z =>
    (p.derivative.eval z * r.eval z - p.eval z * r.derivative.eval z) / (r.eval z) ^ 2
  have hrg : ∀ᶠ z in 𝓝 a, r.eval z ≠ 0 := r.continuous.continuousAt.eventually_ne hr₀
  have hgd : ∀ᶠ z in 𝓝 a, HasDerivAt g (g' z) z := by
    filter_upwards [hrg] with z hz
    exact (p.hasDerivAt z).fun_div (r.hasDerivAt z) hz
  have hgc : ContinuousAt g a := continuousAt_field hr₀
  have hg'c : ContinuousAt g' a :=
    ((p.derivative.continuous.continuousAt.mul r.continuous.continuousAt).sub
      (p.continuous.continuousAt.mul r.derivative.continuous.continuousAt)).div
      (r.continuous.continuousAt.pow 2) (pow_ne_zero _ hr₀)
  have hga : g a = v ^ (m + 1) := hg₀.trans hv.symm
  obtain ⟨δ, hδ, hcontr⟩ := scaledPole_dissipative hpole.2.1 hv₀ hga hgc hg'c hgd
  obtain ⟨Tb, β₀, hTb, hβ₀, hβd, _, hβS⟩ := hdir
  have hβN : ∀ᶠ u in 𝓝[>] (0 : ℝ), β₀ u ∈ S := by
    filter_upwards [Ioo_mem_nhdsGT hTb] with u hu
    exact hβS ⟨hu.1.le, hu.2⟩
  obtain ⟨y, hy, hyL⟩ := exists_tendsto_scaled_nearest hS hstart (rfl : γ 0 = a) hβ₀ hγ₀ hβd hβN
  have hxL : Tendsto (scaledCoordinate a γ) (𝓝[>] 0) (𝓝 v) := by
    change Tendsto (fun u : ℝ => u⁻¹ • (γ u - γ 0)) (𝓝[>] 0) (𝓝 v)
    simpa only [zero_add] using hγ₀.tendsto_slope_zero_right
  have hyL' : Tendsto (scaledCoordinate a y) (𝓝[>] 0) (𝓝 v) := hyL
  have hrx : ∀ᶠ u in 𝓝[>] (0 : ℝ), r.eval (γ u) ≠ 0 :=
    (tendsto_of_scaled_coordinate hxL).eventually hrg
  have hry : ∀ᶠ u in 𝓝[>] (0 : ℝ), r.eval (y u) ≠ 0 :=
    (tendsto_of_scaled_coordinate hyL').eventually hrg
  have hbx : ∀ᶠ u in 𝓝[>] (0 : ℝ), scaledCoordinate a γ u ∈ Metric.ball v δ :=
    hxL.eventually (Metric.ball_mem_nhds _ hδ)
  have hby : ∀ᶠ u in 𝓝[>] (0 : ℝ), scaledCoordinate a y u ∈ Metric.ball v δ :=
    hyL'.eventually (Metric.ball_mem_nhds _ hδ)
  have hxn := hxL.eventually_ne hv₀
  have hyn := hyL'.eventually_ne hv₀
  have htime : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), dist (u : ℂ) 0 < δ := by
    have hcoe : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact hcoe.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ)
  have hlocal : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u ∈ Ioo 0 T ∧ dist (u : ℂ) 0 < δ ∧
      scaledCoordinate a γ u ∈ Metric.ball v δ ∧ scaledCoordinate a y u ∈ Metric.ball v δ ∧
      scaledCoordinate a γ u ≠ 0 ∧ scaledCoordinate a y u ≠ 0 ∧
      r.eval (γ u) ≠ 0 ∧ r.eval (y u) ≠ 0 :=
    (show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 T from Ioo_mem_nhdsGT hT).and (htime.and (hbx.and (hby.and (hxn.and (hyn.and (hrx.and hry))))))
  obtain ⟨b, hb, hbsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hlocal
  have hbT : b < T := (hbsub (show b ∈ Ioc 0 b from ⟨hb, le_rfl⟩)).1.2
  have hcont : ContinuousOn γ (Icc 0 b) :=
    h.1.mono (fun _ hu => ⟨hu.1, hu.2.trans_lt hbT⟩)
  have heval (z : ℂ) : q.eval z = (z - a) ^ m * r.eval z := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using congrArg (Polynomial.eval z) hfac
  refine ⟨b, ⟨hb, hbT⟩, mapsTo_of_arc_distance_comparison (K := 0)
    hS hcont hstart ?_⟩
  intro u hu
  rcases eq_or_lt_of_le hu.1 with hzero | hpos
  · subst u
    refine ⟨β₀, v, v, hγ₀.hasDerivWithinAt, hβd.hasDerivWithinAt, ?_, hβN, ?_⟩
    · rw [Metric.infDist_zero_of_mem hstart, hβ₀, dist_self]
    · simp
  · obtain ⟨huT, huδ, hX, hY, hX₀, hY₀, hXr, hYr⟩ :=
      hbsub (show u ∈ Ioc 0 b from ⟨hpos, hu.2.le⟩)
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hcx := scale_coordinate_eq (a := a) γ hpos.ne'
    have hcy := scale_coordinate_eq (a := a) y hpos.ne'
    have hyq : q.eval (y u) ≠ 0 := by
      rw [heval]
      refine mul_ne_zero (pow_ne_zero m ?_) hYr
      rw [← hcy, add_sub_cancel_left]
      exact mul_ne_zero hu0 hY₀
    obtain ⟨β, hβ, hβd, hβmem⟩ := timed_regular_arc (m := m) hreg (hy u).1 hyq hpos.le
    have hγd := ((h.2 u huT).2).hasDerivWithinAt (s := Ici u)
    refine ⟨β, timedField p q m u (γ u), timedField p q m u (y u),
      hγd, hβd, by rw [hβ, (hy u).2], hβmem, ?_⟩
    have hscaleField {z w : ℂ} (hw : w ≠ 0) (hz : r.eval z ≠ 0) (he : a + (u : ℂ) * w = z) :
        timedField p q m u z = scaledPole g m a (u : ℂ) w := by
      subst z
      exact scaledPole_eq_time_mul_field (p := p.eval) (q := q.eval) (r := r.eval) hu0 hw hz (heval _)
    have hXeq := hscaleField hX₀ hXr hcx
    have hYeq := hscaleField hY₀ hYr hcy
    have hBan := hcontr (u : ℂ) _ _ huδ hX hY
    have hpair := dissipative_rescale (a := a) hpos.le hBan
    rw [hcx, hcy, ← hXeq, ← hYeq] at hpair
    rw [hβ, zero_mul]
    have hin : ⟪γ u - y u, timedField p q m u (γ u) - timedField p q m u (y u)⟫_ℝ ≤ 0 := by
      rw [Complex.inner, mul_comm]
      exact hpair
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hin

end OMA.S_mo_378363

open OMA.S_mo_378363 in
theorem OMA.solution : type_of% @OMA.S_mo_378363.main := by
  intro p q hq hc S hS hreg hsing
  constructor
  · intro γ T hT hstart hqstart _ h
    refine LTS.MO378363.mapsTo_Ico_of_short_forward hS h.1 hstart ?_
    intro t ht htS
    apply regular_short_forward hS hreg h ht htS
    rcases eq_or_lt_of_le ht.1 with hz | hz
    · simpa only [← hz] using hqstart
    · exact (h.2 t ⟨hz, ht.2⟩).1
  · intro γ T m c v hT hstart hpole hv hvder h
    refine LTS.MO378363.mapsTo_Ico_of_short_forward hS h.1 hstart ?_
    intro t ht htS
    rcases eq_or_lt_of_le ht.1 with hz | hz
    · subst t
      exact pole_short_forward hq hc hS hreg hT hstart hpole hv hvder
        (hsing (γ 0) hstart m c v hpole hv) h
    · exact regular_short_forward hS hreg h ht htS ((h.2 t ⟨hz, ht.2⟩).1)
