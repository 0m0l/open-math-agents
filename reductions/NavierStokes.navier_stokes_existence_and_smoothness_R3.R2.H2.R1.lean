import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2
import Mathlib


/-
# High-speed occupation and uniform mixed jets for regularized Navier–Stokes

Reduction of NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H2.
Credit to @rautej1. Uses @Ethant35's slice lemmas from PR 264058.

Assuming a short-time mild estimate with constants independent of the
mollifier, crossing a speed R above twice the initial maximum forces
concentration near a single vector of norm R. For every relative
resolution 0 < δ ≤ 1 one finds a spatial ball of radius δ²/(16R) on
which the space-time volume in that velocity cap is at least

    δ¹⁰ / (2 · 16⁵ · A⁶ · R⁵).

Thus a single deficient level and resolution per flow suffice. The speed
bound propagates to all fixed orders by short-interval absorption. Recover
the projected pressure gradient by differentiating spatial averages.
Higher symmetry and the trace p(0,t) = 0 give even the pure time jets.
Finite intersections then synchronize the stages.

H1 (analytic mild estimate) and H2 (high-speed gap) are open inputs.
The latter is the central critical-scale obstruction. This is a
conditional result about the compactness criterion, not a regularity proof.
-/

/- Concentration of a probability average near an exposed point of
a Hilbert ball. The estimates use the norm and a first moment. -/
namespace VelocityCaps
open Set Filter Topology MeasureTheory Metric ContDiff
open scoped RealInnerProductSpace
variable {F X : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace X] {μ : Measure X}

/-- A probability average near the sphere forces at least three
quarters of the mass to lie in the cap, with a quadratic deficit. -/
lemma cap [CompleteSpace F] [IsProbabilityMeasure μ] {f : X → F}
    (hf : Integrable f μ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hb : ∀ y, ‖f y‖ ≤ R) {c : F} (hc : ‖c‖ = R)
    (hm : MeasurableSet {y | ‖f y - c‖ < δ * R})
    (ha : ‖c - ∫ y, f y ∂μ‖ ≤ δ^2 * R / 8) :
    3 / 4 ≤ μ.real {y | ‖f y - c‖ < δ * R} := by
  let D : Set X := {y | ‖f y - c‖ < δ * R}
  let q := (δ * R)^2 / 2
  have hq : 0 < q := by unfold q; positivity
  have cmp (y : X) : ⟪c, f y⟫ ≤ (R^2-q) + D.indicator (fun _ => q) y := by
    by_cases h : y ∈ D
    · rw [indicator_of_mem h]
      have hcy := real_inner_le_norm c (f y)
      rw [hc] at hcy
      nlinarith [mul_le_mul_of_nonneg_left (hb y) hR.le]
    · rw [indicator_of_notMem h]
      have hh := sq_le_sq₀ (show 0 ≤ δ*R by positivity) (norm_nonneg (f y - c))
      have hd := hh.mpr (le_of_not_gt (show ¬ ‖f y - c‖ < δ * R from h))
      rw [norm_sub_sq_real, hc, real_inner_comm c (f y)] at hd
      unfold q
      nlinarith [(sq_le_sq₀ (norm_nonneg _) hR.le).mpr (hb y)]
  have hs := integral_mono (hf.const_inner c)
    ((integrable_const (R^2-q)).add ((integrable_const q).indicator hm)) cmp
  change (∫ y, ⟪c,f y⟫ ∂μ) ≤ ∫ y, (R^2-q)+ D.indicator (fun _ => q) y ∂μ at hs
  rw [integral_inner hf, integral_add (integrable_const _) ((integrable_const q).indicator hm),
    integral_const, integral_indicator_const q hm, probReal_univ, one_smul,
    smul_eq_mul] at hs
  have hn := real_inner_le_norm c (c - ∫ y, f y ∂μ)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hc] at hn
  change 3/4 ≤ μ.real D
  apply le_of_mul_le_mul_right _ hq
  have hsmall : R * ‖c - ∫ y, f y ∂μ‖ ≤ q/4 := by
    unfold q
    linarith [mul_le_mul_of_nonneg_left ha hR.le]
  linarith

/-- A spatial set containing three quarters of the probability still
contains at least half the mass in the velocity cap. -/
lemma local_cap [CompleteSpace F] [IsProbabilityMeasure μ] {f : X → F}
    (hf : Integrable f μ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hb : ∀ y, ‖f y‖ ≤ R) {c : F} (hc : ‖c‖ = R)
    (hm : MeasurableSet {y | ‖f y - c‖ < δ * R})
    (ha : ‖c - ∫ y, f y ∂μ‖ ≤ δ^2 * R / 8)
    {B : Set X} (hB : 3/4 ≤ μ.real B) :
    1/2 ≤ μ.real (B ∩ {y | ‖f y - c‖ < δ * R}) := by
  let D := {y | ‖f y - c‖ < δ * R}
  have eq : μ.real (B ∪ D) + μ.real (B ∩ D) = μ.real B + μ.real D :=
    measureReal_union_add_inter hm
  have one : μ.real (B ∪ D) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h : 3/4 ≤ μ.real D := cap hf hR hδ hb hc hm ha
  change 1/2 ≤ μ.real (B ∩ D)
  linarith

/-- Replace a near-maximal vector by a point of the sphere. -/
lemma radial {R e : ℝ} (hR : 0 < R) (he : e < R)
    {u : F} (hu : R-e < ‖u‖) (hb : ‖u‖ ≤ R) :
    ∃ c : F, ‖c‖ = R ∧ ‖c-u‖ < e := by
  have hn : 0 < ‖u‖ := by linarith
  refine ⟨(R / ‖u‖) • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
  · rw [show (R / ‖u‖) • u - u = (R/‖u‖-1) • u by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hn).mpr (by simpa using hb))),
      sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
    linarith

/-- First crossing with a spatial point near the peak. The spatial
supremum is not assumed to be attained. -/
lemma first {Y G : Type} [Nonempty Y] [NormedAddCommGroup G]
    {v : Y → ℝ → G} {T R η : ℝ}
    (hη : 0 < η) (hV : ContinuousOn (fun t => ⨆ x, ‖v x t‖) (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, BddAbove (range fun x => ‖v x t‖))
    (h0 : (⨆ x, ‖v x 0‖) < R)
    (hh : ∃ t ∈ Icc 0 T, ∃ x, R < ‖v x t‖) :
    ∃ t ∈ Ioc 0 T, (∀ s ∈ Icc 0 t, ∀ x, ‖v x s‖ ≤ R) ∧
      ∃ x, R-η < ‖v x t‖ := by
  let V (t : ℝ) := ⨆ x, ‖v x t‖
  let S := Icc 0 T ∩ V ⁻¹' {R}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have cross (u : ℝ) (hu : u ∈ Icc 0 T) (hr : R ≤ V u) : ∃ t ∈ S, t ≤ u := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu.1
      (hV.mono (Icc_subset_Icc_right hu.2)) (show R ∈ Icc (V 0) (V u) from ⟨h0.le,hr⟩)
    exact ⟨t,⟨⟨ht.1,ht.2.trans hu.2⟩,he⟩,ht.2⟩
  obtain ⟨u,hu,y,hy⟩ := hh
  obtain ⟨t,ht,_⟩ := cross u hu (hy.le.trans (le_ciSup (hB u hu) y))
  obtain ⟨s,hs,hmin⟩ := compact.exists_isLeast ⟨t,ht⟩
  have eqs : V s = R := hs.2
  have pos : 0 < s := lt_of_le_of_ne hs.1.1 fun e => h0.ne (e ▸ eqs)
  refine ⟨s,⟨pos,hs.1.2⟩,?_,exists_lt_of_lt_ciSup
    (show R-η < V s by rw [eqs]; linarith)⟩
  intro r hr x
  have hmem : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans hs.1.2⟩
  refine (le_ciSup (hB r hmem) x).trans ?_
  by_contra! h
  obtain ⟨u,hu,hur⟩ := cross r hmem h.le
  have esr : s = r := le_antisymm ((hmin hu).trans hur) hr.2
  exact h.ne (esr ▸ eqs.symm)

/-- A first passage forces a cap of velocities, in the same spatial
ball and with the same central velocity, on an entire interval of
earlier times. No parabolic regularity estimate is used here. -/
theorem first_cap [MetricSpace X] [OpensMeasurableSpace X] [Nonempty X] [CompleteSpace F]
    {dx : Measure X} {v : X → ℝ → F} {T A R δ : ℝ}
    (hT : 0 ≤ T) (hA : 0 < A) (hR : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, Continuous (fun x => v x t))
    (hV : ContinuousOn (fun t => ⨆ x, ‖v x t‖) (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, BddAbove (range fun x => ‖v x t‖))
    (hi : ∀ x, ‖v x 0‖ ≤ R / 2)
    (heat : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →
      ∀ R : ℝ, 0 ≤ R → (∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ R) →
      ∀ x, ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Integrable (fun y => v y s) μ ∧
        ‖v x t - ∫ y, v y s ∂μ‖ ≤ A*r*R^2 ∧
        (r^2 ≤ t-s → 3/4 ≤ μ.real (ball x (A*r)) ∧
          ∀ S ⊆ ball x (A*r), MeasurableSet S → r^3 * μ.real S ≤ A * dx.real S))
    (hh : ∃ t ∈ Icc 0 T, ∃ x, R < ‖v x t‖) :
    let r := δ^2 / (16*A*R)
    ∃ (t : ℝ) (x : X) (c : F), 2*r^2 < t ∧ t ≤ T ∧ ‖c‖ = R ∧
      (∀ s ∈ Icc 0 t, ∀ y, ‖v y s‖ ≤ R) ∧
      ∀ s ∈ Icc (t-2*r^2) (t-r^2),
        r^3 / (2*A) ≤ dx.real (ball x (A*r) ∩ {y | ‖v y s - c‖ < δ*R}) := by
  intro r
  let η := δ^2 * R / 16
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ R / 16 := by
    have hu := mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hd' (n := 2)) hR.le
    unfold η
    linarith
  have hr : 0 < r := by unfold r; positivity
  have hsc : A*r*R^2 = η := by unfold r η; field_simp
  have h0 : (⨆ x, ‖v x 0‖) < R := (ciSup_le hi).trans_lt (by linarith)
  obtain ⟨t,ht,b,x,hx⟩ := first he hV hB h0 hh
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have long : 2*r^2 < t := by
    by_contra! h
    obtain ⟨μ,pm,int,err,_⟩ := heat 0 ⟨le_rfl,hT⟩ t ht' ht.1 r hr
      (by simpa using h) R hR.le b x
    have hmean : ‖∫ y, v y 0 ∂μ‖ ≤ R / 2 := by
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono int.norm (integrable_const _) hi).trans_eq (by simp))
    have ht0 := norm_le_norm_sub_add (v x t) (∫ y, v y 0 ∂μ)
    linarith
  obtain ⟨c,hc,hdist⟩ := radial hR (show η < R by linarith) hx (b t ⟨ht.1.le,le_rfl⟩ x)
  refine ⟨t,x,c,long,ht.2,hc,b,?_⟩
  intro s hs
  have hsp : 0 ≤ s := (sub_nonneg.mpr long.le).trans hs.1
  have hst : s < t := hs.2.trans_lt (sub_lt_self _ (by positivity))
  have hs' : s ∈ Icc 0 T := ⟨hsp,hst.le.trans ht.2⟩
  obtain ⟨μ,pm,int,err,q⟩ := heat s hs' t ht' hst r hr (by linarith [hs.1])
    R hR.le (fun u hu => b u ⟨hsp.trans hu.1,hu.2⟩) x
  obtain ⟨hball,hdom⟩ := q (by linarith [hs.2])
  have hmean : ‖c - ∫ y, v y s ∂μ‖ ≤ δ^2 * R / 8 := by
    have tri := dist_triangle c (v x t) (∫ y, v y s ∂μ)
    simp only [dist_eq_norm_sub] at tri
    refine tri.trans ?_
    unfold η at hdist hsc
    linarith
  have hmeas : MeasurableSet {y | ‖v y s - c‖ < δ*R} :=
    (isOpen_lt ((hv s hs').sub continuous_const).norm continuous_const).measurableSet
  have small := local_cap int hR hd (b s ⟨hsp,hst.le⟩) hc hmeas hmean hball
  have dom := hdom _ inter_subset_left (measurableSet_ball.inter hmeas)
  rw [div_le_iff₀ (by positivity : 0 < 2*A)]
  linarith [mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ r^3)]

/-- A necessary phase-space occupation bound at every crossed speed R
and every relative resolution δ up to one. The location and the velocity
center are fixed before integrating over time. -/
theorem occupation [MetricSpace X] [OpensMeasurableSpace X] [Nonempty X] [CompleteSpace F]
    {dx : Measure X} {v : X → ℝ → F} {T A R δ : ℝ}
    (hT : 0 ≤ T) (hA : 0 < A) (hR : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, Continuous (fun x => v x t))
    (hV : ContinuousOn (fun t => ⨆ x, ‖v x t‖) (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, BddAbove (range fun x => ‖v x t‖))
    (hi : ∀ x, ‖v x 0‖ ≤ R / 2)
    (heat : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →
      ∀ R : ℝ, 0 ≤ R → (∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ R) →
      ∀ x, ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Integrable (fun y => v y s) μ ∧
        ‖v x t - ∫ y, v y s ∂μ‖ ≤ A*r*R^2 ∧
        (r^2 ≤ t-s → 3/4 ≤ μ.real (ball x (A*r)) ∧
          ∀ S ⊆ ball x (A*r), MeasurableSet S → r^3 * μ.real S ≤ A * dx.real S))
    (hh : ∃ t ∈ Icc 0 T, ∃ x, R < ‖v x t‖) :
    ∃ (x : X) (c : F), ‖c‖ = R ∧
      ENNReal.ofReal ((1 / (2 * 16^5 * A^6)) * δ^10) ≤ ENNReal.ofReal (R^5) *
        ∫⁻ s in Icc 0 T, dx (ball x (δ^2/(16*R)) ∩ {y | ‖v y s - c‖ < δ*R}) := by
  let r := δ^2 / (16*A*R)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨t,x,c,hl,ht,hc,_,hb⟩ := first_cap hT hA hR hd hd' hv hV hB hi heat hh
  refine ⟨x,c,hc,?_⟩
  let Q := fun s => dx (ball x (A*r) ∩ {y | ‖v y s - c‖ < δ*R})
  let I := Icc (t-2*r^2) (t-r^2)
  have hsub : I ⊆ Icc 0 T :=
    Icc_subset_Icc (sub_nonneg.mpr hl.le) ((sub_le_self _ (sq_nonneg r)).trans ht)
  have hiQ : ENNReal.ofReal (r^5/(2*A)) ≤ ∫⁻ s in Icc 0 T, Q s := by
    calc
      _ = ∫⁻ _s in I, ENNReal.ofReal (r^3/(2*A)) := by
        unfold I
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ∫⁻ s in I, Q s := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        exact (ENNReal.ofReal_le_ofReal (hb s hs)).trans ENNReal.ofReal_toReal_le
      _ ≤ _ := lintegral_mono_set hsub
  have he : δ^2/(16*R) = A*r := by unfold r; field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hiQ (show 0 ≤ ENNReal.ofReal (R^5) from bot_le))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold r
  field_simp

end VelocityCaps

/- Iterating a short-interval heat comparison. -/
namespace JetPropagation
open Set Filter Topology MeasureTheory Metric ContDiff

/-- A bound for one solution, of arbitrary size, suffices to absorb the
last half of its unknown supremum anew on each interval. -/
lemma absorb {X : Type} {f : X → ℝ → ℝ} {T h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (h0 : ∀ x, f x 0 ≤ C)
    (hB : ∃ D : ℝ, ∀ t ∈ Icc 0 T, ∀ x, f x t ≤ D)
    (step : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → t-s ≤ h →
      ∀ U B : ℝ, C ≤ U → U ≤ B →
      (∀ x, f x s ≤ U) → (∀ u ∈ Icc s t, ∀ x, f x u ≤ B) →
      ∀ x, f x t ≤ U + B / 2) :
    ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ (n:ℝ)*h → ∀ x, f x t ≤ 2^n*C := by
  obtain ⟨D,hD⟩ := hB
  intro n
  induction n with
  | zero =>
    intro t ht h x
    have e : t = 0 := le_antisymm (by simpa using h) ht.1
    simpa [e] using h0 x
  | succ n ih =>
    let U : ℝ := 2^n * C
    let s := (n:ℝ)*h
    let S : Set ℝ := insert U {y | ∃ t ∈ Icc 0 T, t ≤ s+h ∧ ∃ x, f x t = y}
    have hbound : BddAbove S := by
      refine ⟨max U D, ?_⟩
      rintro y (rfl | ⟨t,ht,_,x,rfl⟩)
      · exact le_max_left _ _
      · exact (hD t ht x).trans (le_max_right _ _)
    let B := sSup S
    have hU : C ≤ U := le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num))
    have hUB : U ≤ B := le_csSup hbound (mem_insert _ _)
    have hB0 : 0 ≤ B := hC.trans (hU.trans hUB)
    have hB (t : ℝ) (ht : t ∈ Icc 0 T) (hts : t ≤ s+h) (x : X) : f x t ≤ B :=
      le_csSup hbound (Or.inr ⟨t,ht,hts,x,rfl⟩)
    have hsmall : B ≤ U + B/2 := by
      refine csSup_le ⟨U,mem_insert _ _⟩ ?_
      rintro y (rfl | ⟨t,ht,hts,x,rfl⟩)
      · linarith
      rcases le_or_gt t s with hlt | hgt
      · exact (ih t ht hlt x).trans (le_add_of_nonneg_right (by positivity))
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,hgt.le.trans ht.2⟩
      exact step s hs t ht hgt (by linarith) U B hU hUB
        (ih s hs le_rfl) (fun u hu => hB u ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
          (hu.2.trans hts)) x
    intro t ht hts x
    rw [Nat.cast_succ, add_mul, one_mul] at hts
    have htx := hB t ht hts x
    rw [pow_succ]
    unfold U at hsmall
    linarith

/-- A bilinear comparison has at least one lower-order factor for
every positive order. Consequently each fixed jet is bounded uniformly
from bounds through half that order. -/
theorem lift_order {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : E × ℝ → F,
    (∀ x, ‖iteratedFDeriv ℝ m f (x,0)‖ ≤ A) →
    (∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ m f (x,t)‖ ≤ B) →
    (∀ j < m, ∀ t ∈ Icc 0 T, ∀ y, ‖iteratedFDeriv ℝ j f (y,t)‖ ≤ C) →
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ j ≤ m/2, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j f (y,u)‖ ≤ b) →
      (∀ j ≤ m, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j f (y,u)‖ ≤ B) →
      ∀ x, ∃ μ : Measure E, IsProbabilityMeasure μ ∧
        ∀ e : Fin m → E × ℝ,
          Integrable (fun y => iteratedFDeriv ℝ m f (y,s) e) μ ∧
          ‖iteratedFDeriv ℝ m f (x,t) e - ∫ y, iteratedFDeriv ℝ m f (y,s) e ∂μ‖ ≤
            A*r*b*B * ∏ j, ‖e j‖) →
    ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ m f (x,t)‖ ≤ D := by
  let r := 1/(2*A*C)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hr : 0 < r := by unfold r; positivity
  have hr2 : 0 < 2 * r^2 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (T / (2*r^2))
  have htime := (div_le_iff₀ hr2).mp hn
  refine ⟨2^n * max C A, by positivity, ?_⟩
  intro f hi hb hlo heat t ht
  refine absorb (f := fun x s => ‖iteratedFDeriv ℝ m f (x,s)‖) hr2
    (by positivity : 0 ≤ max C A) (fun x => (hi x).trans (le_max_right _ _)) hb
    ?_ n t ht (ht.2.trans htime)
  intro s hs t' ht' hst hshort U B hU hB start bound x
  have hu := (le_max_left C A).trans hU
  have hu0 := hC0.le.trans hu
  have hb0 := hu0.trans hB
  have mid (u : ℝ) (h : u ∈ Icc s t') : u ∈ Icc 0 T :=
    ⟨hs.1.trans h.1,h.2.trans ht'.2⟩
  obtain ⟨μ,pm,hcomp⟩ := heat s hs t' ht' hst r hr hshort C B hC0.le hb0
    (fun j hj u h y => hlo j (by omega) u (mid u h) y) (by
      intro j hj u h y
      rcases lt_or_eq_of_le hj with hl|rfl
      · exact (hlo j hl u (mid u h) y).trans (hu.trans hB)
      · exact bound u h y) x
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro e
  obtain ⟨hint,error⟩ := hcomp e
  let g (y : E) := iteratedFDeriv ℝ m f (y,s) e
  have int : Integrable g μ := hint
  have hg : ‖∫ y, g y ∂μ‖ ≤ U * ∏ j, ‖e j‖ := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono int.norm (integrable_const (U * ∏ j, ‖e j‖)) ?_).trans_eq ?_)
    · exact fun y => ((iteratedFDeriv ℝ m f (y,s)).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (start y) (by positivity))
    · simp
  have hc : A*r*C*B = B/2 := by unfold r; field_simp
  rw [hc] at error
  have hd := norm_le_norm_sub_add (iteratedFDeriv ℝ m f (x,t') e) (∫ y, g y ∂μ)
  unfold g at hg hd
  rw [add_mul]
  linarith

end JetPropagation

/- Mixed derivative control from horizontal derivatives and a trace. -/
namespace HorizontalJets
open Set Filter Topology MeasureTheory Metric ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma commuted (Q : E →L[ℝ] E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    (fun z => (fderiv ℝ (fderiv ℝ f) z).comp Q) =
      (ContinuousLinearMap.flipₗᵢ ℝ E E F) ∘
        fderiv ℝ (fun z => (fderiv ℝ f z).comp Q) := by
  let L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := Q.precomp F
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  funext z
  have h := (L.hasFDerivAt.comp z ((hD.differentiable (by simp)) z).hasFDerivAt).fderiv
  change _ = (ContinuousLinearMap.flipₗᵢ ℝ E E F) (fderiv ℝ (L ∘ fderiv ℝ f) z)
  rw [h]
  ext u v
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq (Q u) v

lemma projected {f : E → F} (hf : ContDiff ℝ ∞ f)
    (P Q : E →L[ℝ] E) (hpq : ∀ z, P z + Q z = z) :
    fderiv ℝ (f - f ∘ P) =
      (fderiv ℝ f - fderiv ℝ f ∘ P) + (fun z => (fderiv ℝ f z).comp Q) ∘ P := by
  funext z
  have hd := hf.differentiable (by simp)
  have he := ((hd z).hasFDerivAt.sub (((hd (P z)).hasFDerivAt).comp z P.hasFDerivAt)).fderiv
  rw [he]
  ext v
  change fderiv ℝ f z v - fderiv ℝ f (P z) (P v) =
    (fderiv ℝ f z v - fderiv ℝ f (P z) v) + fderiv ℝ f (P z) (Q v)
  have hv := congrArg (fderiv ℝ f (P z)) (hpq v)
  rw [map_add] at hv
  rw [← hv]
  abel

set_option maxHeartbeats 1300000 in
/-- Subtracting the trace controls even derivatives whose every slot
is vertical. Commuting one horizontal slot past a derivative uses only
symmetry of the second derivative of an auxiliary Banach-valued map. -/
theorem subtract_trace {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (P Q : E →L[ℝ] E) (hpq : ∀ z, P z + Q z = z) (hp : ‖P‖ ≤ 1)
    (hrect : ∀ z ∈ s, ∀ y ∈ s, P z + Q y ∈ s)
    {f : E → F} (hf : ContDiff ℝ ∞ f) {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j ≤ m, ∀ y ∈ s,
      ‖iteratedFDeriv ℝ j (fun z => (fderiv ℝ f z).comp Q) y‖ ≤ C)
    (x : E) (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ m (f - f ∘ P) x‖ ≤ (‖x‖ + m) * C := by
  induction m generalizing F with
  | zero =>
    let g (y : E) := f (P x + Q y)
    have hder (y : E) : HasFDerivAt g ((fderiv ℝ f (P x + Q y)).comp Q) y :=
      ((hf.differentiable (by simp)) _).hasFDerivAt.comp y
        (Q.hasFDerivAt.const_add (P x))
    have hg := hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
      (fun y _ => (hder y).differentiableAt) (C := C) (fun y hy => by
        rw [(hder y).fderiv]
        simpa using hb 0 le_rfl _ (hrect x hx y hy)) h0 hx
    simpa [g,hpq,mul_comm] using hg
  | succ m ih =>
    let D := fderiv ℝ f
    let H := fun z => (D z).comp Q
    have hD : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
    let L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := Q.precomp F
    have hH : ContDiff ℝ ∞ H := L.contDiff.comp hD
    have hm : (m : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
    have hx' : P x ∈ s := by simpa using hrect x hx 0 h0
    have hstep : ∀ j ≤ m, ∀ y ∈ s,
        ‖iteratedFDeriv ℝ j (fun z => (fderiv ℝ D z).comp Q) y‖ ≤ C := by
      intro j hj y hy
      unfold D
      rw [commuted Q hf]
      have he := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ)
        (E := E) (F := E →L[ℝ] E →L[ℝ] F) (G := E →L[ℝ] E →L[ℝ] F)
        (ContinuousLinearMap.flipₗᵢ ℝ E E F) (fderiv ℝ H) y j
      rw [norm_iteratedFDeriv_fderiv] at he
      exact he.le.trans (hb (j+1) (by omega) y hy)
    have upper : ‖iteratedFDeriv ℝ m (H ∘ P) x‖ ≤ C := by
      rw [P.iteratedFDeriv_comp_right hH x hm]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_le_mul (hb m (by omega) _ hx') (pow_le_one₀ (norm_nonneg _) hp)
        (by positivity) hC).trans_eq (mul_one C)
    rw [← norm_iteratedFDeriv_fderiv, projected hf P Q hpq]
    have ds : ContDiff ℝ ∞ (D - D ∘ P) := hD.sub (hD.comp P.contDiff)
    change ‖iteratedFDeriv ℝ m ((D - D ∘ P) + H ∘ P) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (ds.of_le hm).contDiffAt
        ((hH.comp P.contDiff).of_le hm).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add (ih hD hstep) upper).trans ?_)
    push_cast
    linarith

lemma transfer {s : Set E} (hs : UniqueDiffOn ℝ s) {f g : E → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : EqOn f g s)
    {x : E} (hx : x ∈ s) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  have hj : (j : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le hj).contDiffAt hx,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le hj).contDiffAt hx]
  exact iteratedFDerivWithin_congr he hx j

/-- Control a normalized field directly from its projected gradient.
The constant is linear in the order and in the distance from zero. -/
theorem normalized {s : Set E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (h0 : (0:E) ∈ s)
    (P Q : E →L[ℝ] E) (hpq : ∀ z, P z + Q z = z) (hp : ‖P‖ ≤ 1)
    (hrect : ∀ z ∈ s, ∀ y ∈ s, P z + Q y ∈ s)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (ht : ∀ z ∈ s, f (P z) = 0)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j ≤ m, ∀ y ∈ s,
      ‖iteratedFDeriv ℝ j (fun z => (fderiv ℝ f z).comp Q) y‖ ≤ C)
    (x : E) (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ (‖x‖ + m) * C := by
  have hsub : ContDiff ℝ ∞ (f - f ∘ P) := hf.sub (hf.comp P.contDiff)
  have he : EqOn f (f - f ∘ P) s := by intro z hz; simp [ht z hz]
  rw [transfer hu hf hsub he hx m]
  exact subtract_trace hs h0 P Q hpq hp hrect hf hC hb x hx

end HorizontalJets

/- Translates averaged against compactly supported probability laws. -/
namespace TranslatedJets
open Set Filter Topology MeasureTheory Metric ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Set X} {L : X → E}

lemma integrable {G : Type} [NormedAddCommGroup G] (hk : IsCompact K) (hm : ∀ᵐ y ∂μ, y ∈ K) {g : X → G}
    (hg : Continuous g) : Integrable g μ := by
  obtain ⟨C,h⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (hm.mono h)

variable [FiniteDimensional ℝ E]

lemma derivative (hk : IsCompact K) (hm : ∀ᵐ y ∂μ, y ∈ K)
    (hL : Continuous L) {f : E → F} (hf : ContDiff ℝ ∞ f) (z : E) :
    HasFDerivAt (fun x => ∫ y, f (x + L y) ∂μ)
      (∫ y, fderiv ℝ f (z + L y) ∂μ) z := by
  let G (x : E) (y : X) := f (x + L y)
  let H (x : E) (y : X) := fderiv ℝ f (x + L y)
  have hc : Continuous (fderiv ℝ f) := (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).continuous
  have hc' : Continuous (fun p : E × X => H p.1 p.2) :=
    hc.comp (continuous_fst.add (hL.comp continuous_snd))
  have hg (x : E) : Continuous (G x) := hf.continuous.comp (continuous_const.add hL)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hk).exists_bound_of_continuousOn
    hc'.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := H)
    (closedBall_mem_nhds z zero_lt_one) (Eventually.of_forall fun x => (hg x).aestronglyMeasurable)
    (integrable hk hm (hg z)) ((hc.comp (continuous_const.add hL)).aestronglyMeasurable)
    ?_ (integrable_const C) ?_
  · filter_upwards [hm] with y hy x hx
    exact hC (x,y) ⟨hx,hy⟩
  · exact Eventually.of_forall fun y x _ =>
      ((hf.differentiable (by simp)) (x + L y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (L y))

/-- No decay at infinity is required. Each differentiation uses
compactness of a single translated neighborhood. -/
theorem smooth (hk : IsCompact K) (hm : ∀ᵐ y ∂μ, y ∈ K)
    (hL : Continuous L) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (x + L y) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero,continuous_iff_continuousAt]
    exact fun z => (derivative hk hm hL hf z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (hf.fderiv_right (by simp)),derivative hk hm hL hf⟩

theorem bound (hk : IsCompact K) (hm : ∀ᵐ y ∂μ, y ∈ K)
    (hL : Continuous L) {f : E → F} (hf : ContDiff ℝ ∞ f) (z : E)
    {m : ℕ} {C : ℝ} (hb : ∀ y ∈ K, ‖iteratedFDeriv ℝ m f (z + L y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun x => ∫ y, f (x + L y) ∂μ) z‖ ≤ C := by
  induction m generalizing F with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have hi := integrable hk hm (hf.continuous.comp (continuous_const.add hL) :
      Continuous (fun y => f (z + L y)))
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hi.norm (integrable_const C) ?_).trans_eq (by simp))
    filter_upwards [hm] with y hy
    simpa using hb y hy
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x => ∫ y, f (x + L y) ∂μ) =
      fun x => ∫ y, fderiv ℝ f (x + L y) ∂μ from
        funext fun x => (derivative hk hm hL hf x).fderiv]
    exact ih (hf.fderiv_right (by simp)) fun y hy => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb y hy

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Spatial averaging over balls commutes with mixed jet bounds with
constant one, uniformly in the positive radius. -/
theorem ball_average {r : ℝ} (hr : 0 < r) {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    let b := fun z : E × ℝ => ⨍ y in ball z.1 r, f (y,z.2)
    ContDiff ℝ ∞ b ∧ ∀ (m : ℕ) (C : ℝ) (t : ℝ),
      (∀ y : E, ‖iteratedFDeriv ℝ m f (y,t)‖ ≤ C) →
      ∀ x : E, ‖iteratedFDeriv ℝ m b (x,t)‖ ≤ C := by
  intro b
  let S := ball (0:E) r
  let a := (volume S)⁻¹
  let ν : Measure E := a • volume.restrict S
  have pm : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    unfold ν a
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  have hs : ∀ᵐ y ∂ν, y ∈ closedBall (0:E) r :=
    Measure.ae_smul_measure
      ((ae_restrict_mem (μ := volume) (show MeasurableSet S from measurableSet_ball)).mono
        fun _ h => ball_subset_closedBall h) a
  let L : E → E × ℝ := fun y => (y,0)
  have hc : Continuous L := by unfold L; fun_prop
  have eq : b = fun z => ∫ y, f (z + L y) ∂ν := by
    funext z
    let x := z.1
    have mp : MeasurePreserving (fun y => x+y) (volume.restrict S)
        (volume.restrict (ball x r)) := by
      have pre : (fun y => x+y) ⁻¹' ball x r = S := by
        ext y
        simp [S,mem_ball,dist_eq_norm_sub]
      have h := (measurePreserving_add_left (volume : Measure E) x).restrict_preimage
        (show MeasurableSet (ball x r) from measurableSet_ball)
      rw [pre] at h
      exact h
    have emb : MeasurableEmbedding (fun y => x+y) :=
      (MeasurableEquiv.addLeft x).measurableEmbedding
    have tr := mp.integral_comp emb (fun y => f (y,z.2))
    unfold b ν
    rw [setAverage_eq, Measure.addHaar_real_ball_center,integral_smul_measure]
    have ha : a.toReal = (volume.real S)⁻¹ := ENNReal.toReal_inv _
    rw [ha]
    have hh : (fun y => f (z + L y)) = fun y => f (x+y,z.2) := by
      funext y
      change f (x+y,z.2+0) = _
      rw [add_zero]
    rw [hh]
    exact congrArg (fun u => (volume.real S)⁻¹ • u) tr.symm
  rw [eq]
  refine ⟨smooth (isCompact_closedBall _ _) hs hc hf,?_⟩
  intro m C t hb x
  apply bound (isCompact_closedBall _ _) hs hc hf
  intro y _
  simpa [L,Prod.mk_add_mk] using hb (x+y)

end TranslatedJets

/- An explicit bound for a linear second-order expression with a
bilinear transport term. -/
namespace ForceJets
open Set Filter Topology MeasureTheory Metric ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma cmp {f : E → F} (hf : ContDiff ℝ ∞ f)
    (L : F →L[ℝ] G) {j : ℕ} {x : E} {C : ℝ} (h : ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ ‖L‖ * C :=
  (L.norm_iteratedFDeriv_comp_left hf.contDiffAt
    (show (j : WithTop ℕ∞) ≤ ∞ from mod_cast le_top)).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma minus {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {j : ℕ} {x : E} {C D : ℝ} (h : ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (h' : ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (f-g) x‖ ≤ C+D := by
  have hj : (j : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  rw [iteratedFDeriv_sub_apply (hf.of_le hj).contDiffAt (hg.of_le hj).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add h h')

lemma linear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → Y}, ContDiff ℝ ∞ f → ∀ {j : ℕ} {x : E} {B : ℝ},
      ‖iteratedFDeriv ℝ j f x‖ ≤ B → ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ C*B := by
  refine ⟨‖L‖,norm_nonneg _,?_⟩
  intro f hf j x B hb
  exact cmp hf L hb

set_option maxHeartbeats 1300000 in
/-- The order-j estimate uses velocity derivatives through j+2 and
drift derivatives through j. -/
theorem bound (L : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) (D : (E →L[ℝ] F) →L[ℝ] F)
    (J : F →L[ℝ] E) (P : F →L[ℝ] G) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f b : E → F),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ b →
      let X := fderiv ℝ f
      let g := P ∘ ((L ∘ fderiv ℝ X - D ∘ X) - (fun z => X z (J (b z))))
      ContDiff ℝ ∞ g ∧
      ∀ x : E, (∀ i ≤ m+2, ‖iteratedFDeriv ℝ i f x‖ ≤ B) →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i b x‖ ≤ B) →
        ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  obtain ⟨A,hA,hL⟩ := linear (E := E) (Y := E →L[ℝ] E →L[ℝ] F) (F := F) L
  let c (j : ℕ) := ‖P‖ * ((A*B+‖D‖*B) +
    ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * B * (‖J‖ * B))
  have pos (j) : 0 ≤ c j := by unfold c; positivity
  refine ⟨∑ j ∈ Finset.range (m+1), c j, Finset.sum_nonneg fun j _ => pos j, ?_⟩
  intro f b hf hb X g
  have hX : ContDiff ℝ ∞ X := hf.fderiv_right (by simp)
  have hY : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ (L ∘ fderiv ℝ X) := L.contDiff.comp hY
  have h2 : ContDiff ℝ ∞ (D ∘ X) := D.contDiff.comp hX
  have hJ : ContDiff ℝ ∞ (J ∘ b) := J.contDiff.comp hb
  have h3 : ContDiff ℝ ∞ (fun z => X z (J (b z))) := hX.clm_apply hJ
  have h12 : ContDiff ℝ ∞ (L ∘ fderiv ℝ X - D ∘ X) := h1.sub h2
  have h123 : ContDiff ℝ ∞ ((L ∘ fderiv ℝ X - D ∘ X) -
      (fun z => X z (J (b z)))) := h12.sub h3
  refine ⟨P.contDiff.comp h123,?_⟩
  intro x hf' hb' j hj
  have hx (i : ℕ) (hi : i ≤ m+1) : ‖iteratedFDeriv ℝ i X x‖ ≤ B := by
    unfold X
    rw [norm_iteratedFDeriv_fderiv]
    exact hf' (i+1) (by omega)
  have hy : ‖iteratedFDeriv ℝ j (fderiv ℝ X) x‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hx _ (by omega)
  have h3' : ‖iteratedFDeriv ℝ j (fun z => X z (J (b z))) x‖ ≤
      ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * B * (‖J‖ * B) := by
    refine (norm_iteratedFDeriv_clm_apply hX hJ x
      (show (j : WithTop ℕ∞) ≤ ∞ from mod_cast le_top)).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    have le := Finset.mem_range.mp hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i (by omega)) (by positivity))
      (cmp hb J (hb' (j-i) (by omega))) (norm_nonneg _) (by positivity)
  have h12' := minus h1 h2 (hL hY hy) (cmp hX D (hx j (by omega)))
  have he : ‖iteratedFDeriv ℝ j g x‖ ≤ c j := cmp h123 P (minus h12 h3 h12' h3')
  exact he.trans (Finset.single_le_sum (f := c) (fun i _ => pos i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

end ForceJets

/- High-speed occupation and uniform regularity of smoothed flows. -/
open NavierStokes OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2
open Set Filter Topology MeasureTheory Metric InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal
namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1

/-- Fixed-order mild comparison. Individual slabs have bounded jets.
Only the initial values and the short-time comparison constants need to
be uniform in N. The heat kernel, a probability measure, has mass at
least 3/4 in a parabolic ball and density bounded by A/r³ on that ball
when the time increment lies in [r²,2r²]. In the nonlinear error one
factor involves derivatives only through half the chosen order. -/
def H1 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, M < ⊤ →
    ∀ T : ℝ, 0 < T → ∀ m : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    (∀ x, ‖iteratedFDeriv ℝ m (↿v) (x,0)‖ ≤ A) ∧
    (∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ m (↿v) (x,t)‖ ≤ B) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ j ≤ m/2, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ b) →
      (∀ j ≤ m, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ B) →
      ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧
        (r^2 ≤ t-s → 3/4 ≤ μ.real (ball x (A*r)) ∧
          ∀ S ⊆ ball x (A*r), MeasurableSet S → r^3 * μ.real S ≤ A * volume.real S) ∧
        ∀ e : Fin m → ℝ³ × ℝ,
          Integrable (fun y => iteratedFDeriv ℝ m (↿v) (y,s) e) μ ∧
          ‖iteratedFDeriv ℝ m (↿v) (x,t) e - ∫ y, iteratedFDeriv ℝ m (↿v) (y,s) e ∂μ‖ ≤
            A*r*b*B * ∏ j, ‖e j‖

/-- A gap in concentration at some high speed for each flow. The
speed R may be chosen anywhere in [L,U] with U independent of the flow
and horizon N. The relative velocity resolution δ can be arbitrarily
small and depend on the flow. Only one common cofinal filter is needed.
This is the unresolved high-speed condition. -/
def H2 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, M < ⊤ →
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∀ T : ℝ, 0 < T → ∀ ε L : ℝ, 0 < ε → 0 < L →
    ∃ U : ℝ, L ≤ U ∧ ∀ᶠ (N : ℕ) in l,
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    ∃ R ∈ Icc L U, ∃ δ ∈ Ioc (0:ℝ) 1, ∀ (x c : ℝ³), ‖c‖ = R →
      ENNReal.ofReal (R^5) *
        (∫⁻ s in Icc 0 T, volume (ball x (δ^2/(16*R)) ∩
          {y | ‖v y s - c‖ < δ*R})) < ENNReal.ofReal (ε*δ^10)

lemma peak_continuous {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → ℝ → F} {T : ℝ}
    (hv : ContDiff ℝ ∞ (↿v))
    (hB : ∀ t ∈ Icc 0 T, BddAbove (range fun x => ‖v x t‖))
    (hD : ∃ D : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 1 (↿v) (x,t)‖ ≤ D) :
    ContinuousOn (fun t => ⨆ x, ‖v x t‖) (Icc 0 T) := by
  obtain ⟨D,h⟩ := hD
  let L : NNReal := ⟨|D|,abs_nonneg _⟩
  have cmp (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (⨆ x, ‖v x s‖) ≤ (⨆ x, ‖v x t‖) + (L:ℝ) * dist s t := by
    refine ciSup_le fun x => ?_
    have hb (z : E × ℝ) (hz : z ∈ univ ×ˢ Icc 0 T) :
        ‖fderiv ℝ (↿v) z‖ ≤ |D| := by
      simpa only [norm_iteratedFDeriv_one] using! (h z.2 hz.2 z.1).trans (le_abs_self _)
    have hu := (convex_univ.prod (convex_Icc 0 T)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := (↿v)) (fun z _ => hv.differentiable (by simp) z) hb
      (show (x,t) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)
      (show (x,s) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hs⟩)
    have hy : ‖v x s - v x t‖ ≤ (L:ℝ) * dist s t := by
      simpa [L, Prod.norm_def, dist_eq_norm_sub] using! hu
    linarith [le_ciSup (hB t ht) x, norm_le_norm_sub_add (v x s) (v x t)]
  apply LipschitzOnWith.continuousOn (K := L)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq]
  have h1 := cmp s hs t ht
  have h2 := cmp t ht s hs
  rw [dist_comm t s] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma velocity_heat {T A : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ j ≤ 0/2, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ b) →
      (∀ j ≤ 0, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ B) →
      ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧
        (r^2 ≤ t-s → 3/4 ≤ μ.real (ball x (A*r)) ∧
          ∀ S ⊆ ball x (A*r), MeasurableSet S → r^3 * μ.real S ≤ A * volume.real S) ∧
        ∀ e : Fin 0 → ℝ³ × ℝ,
          Integrable (fun y => iteratedFDeriv ℝ 0 (↿v) (y,s) e) μ ∧
          ‖iteratedFDeriv ℝ 0 (↿v) (x,t) e - ∫ y, iteratedFDeriv ℝ 0 (↿v) (y,s) e ∂μ‖ ≤
            A*r*b*B * ∏ j, ‖e j‖) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →
      ∀ R : ℝ, 0 ≤ R → (∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ R) →
      ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧ Integrable (fun y => v y s) μ ∧
        ‖v x t - ∫ y, v y s ∂μ‖ ≤ A*r*R^2 ∧
        (r^2 ≤ t-s → 3/4 ≤ μ.real (ball x (A*r)) ∧
          ∀ S ⊆ ball x (A*r), MeasurableSet S → r^3 * μ.real S ≤ A * volume.real S) := by
  intro s hs t ht hst r hr hst' R hR hb x
  have bd (j : ℕ) (hj : j ≤ 0) : ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ R := by
    have e : j = 0 := by omega
    subst j
    intro u hu y
    simpa using! hb u hu y
  obtain ⟨μ,pm,hμ,h⟩ := hc s hs t ht hst r hr hst' R R hR hR bd bd x
  obtain ⟨hi,he⟩ := h (fun _ => 0)
  refine ⟨μ,pm,?_,?_,hμ⟩
  · simpa only [iteratedFDeriv_zero_apply] using! hi
  · simpa [iteratedFDeriv_zero_apply,pow_two, mul_assoc] using! he

/- First turn a single gap per flow into a uniform speed bound, then
propagate all fixed velocity jets on every fixed time interval. -/
set_option maxHeartbeats 1300000 in
lemma velocity_bounds (h1 : H1) (h2 : H2) {ν : ℝ} (hν : 0 < ν) {u₀ : ℝ³ → ℝ³} (hu : InitialVelocityConditionDecay u₀)
    {M : ℝ≥0∞} (hM : M < ⊤) :
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∀ T : ℝ, 0 < T → ∀ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ (N : ℕ) in l,
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (↿v) (x,t)‖ ≤ B := by
  obtain ⟨l,hl,hco,gap⟩ := h2 ν hν u₀ hu M hM
  refine ⟨l,hl,hco,?_⟩
  intro T hT
  have large : ∀ᶠ (N : ℕ) in l, T ≤ (N:ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop T)).filter_mono hco
  have hh := h1 ν hν u₀ hu M hM T hT
  intro m
  induction m with
  | zero =>
    obtain ⟨A,hA,h0⟩ := hh 0
    obtain ⟨D,_,hD⟩ := hh 1
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    obtain ⟨U,hU,g⟩ := gap T hT (1 / (2 * 16^5 * A^6)) (2*A) (by positivity) (by positivity)
    refine ⟨U, by linarith, ?_⟩
    filter_upwards [large,g] with N hn hg
    intro v p h j hj t ht x
    obtain ⟨hi,⟨B,hb⟩,comp⟩ := h0 N hn v p h
    obtain ⟨R,hR,δ,hd,thin⟩ := hg v p h
    have init (y) : ‖v y 0‖ ≤ R/2 := by
      have hh' : ‖v y 0‖ ≤ A := by simpa using! hi y
      linarith [hR.1]
    have bounded (s) (hs : s ∈ Icc 0 T) : BddAbove (range fun y => ‖v y s‖) := by
      refine ⟨B,?_⟩
      rintro _ ⟨y,rfl⟩
      simpa using! hb s hs y
    have hc := peak_continuous h.1 bounded (hD N hn v p h).2.1
    have hv (s : ℝ) (_ : s ∈ Icc 0 T) : Continuous (fun y => v y s) :=
      h.1.continuous.comp (continuous_id.prodMk continuous_const)
    have hR0 : 0 < R := by linarith [hR.1]
    have hv' : ‖v x t‖ ≤ R := by
      by_contra! hbad
      obtain ⟨y,c,hc',occ⟩ := VelocityCaps.occupation hT.le hA0 hR0 hd.1 hd.2 hv hc
        bounded init (velocity_heat comp) ⟨t,ht,x,hbad⟩
      exact (thin y c hc').not_ge occ
    have ej : j = 0 := by omega
    rw [ej, norm_iteratedFDeriv_zero]
    exact hv'.trans hR.2
  | succ m ih =>
    obtain ⟨C,hC,low⟩ := ih
    obtain ⟨A,hA,cmp⟩ := hh (m+1)
    obtain ⟨D,_,high⟩ := JetPropagation.lift_order (E := ℝ³) (F := ℝ³) (T := T)
      hA hC (m := m+1) (by omega)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    filter_upwards [large,low] with N hn hlo
    intro v p h j hj t ht x
    rcases lt_or_eq_of_le hj with hj' | rfl
    · exact (hlo v p h j (by omega) t ht x).trans (le_max_left _ _)
    · obtain ⟨hi,hb,he⟩ := cmp N hn v p h
      refine (high (↿v) hi hb (fun i hl => hlo v p h i (by omega)) ?_ t ht x).trans
        (le_max_right _ _)
      intro s hs u hu' hsu r hr hu'' b B h₁ h₂ hb' hB y
      obtain ⟨μ,pm,_,a⟩ := he s hs u hu' hsu r hr hu'' b B h₁ h₂ hb' hB y
      exact ⟨μ,pm,a⟩

set_option maxHeartbeats 3200000 in
/-- Uniform recovery of pressure on a forward compactum. The constants
are independent of both the particular velocity and the averaging scale. -/
lemma pressure_estimate (ν : ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ContDiff ℝ ∞ (↿v) → ContDiff ℝ ∞ (↿p) →
      (∀ t ∈ Icc 0 T, p 0 t = 0) →
      (∀ x, ∀ t ∈ Icc 0 T, derivWithin (v x ·) (Ici 0) t +
        fderiv ℝ (v · t) x (⨍ y in ball x r, v y t) =
          ν • Δ (v · t) x - gradient (p · t) x) →
      (∀ i ≤ m+2, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ i (↿v) (x,t)‖ ≤ B) →
      ∀ j ≤ m, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ j (↿p) z‖ ≤ (‖z‖ + j) * C := by
  let S := (univ : Set ℝ³) ×ˢ Icc (0:ℝ) T
  have hs : Convex ℝ S := convex_univ.prod (convex_Icc _ _)
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have h0 : (0 : ℝ³ × ℝ) ∈ S := ⟨mem_univ _, le_rfl, hT.le⟩
  let J := ContinuousLinearMap.inl ℝ ℝ³ ℝ
  let Q := J.comp (ContinuousLinearMap.fst ℝ ℝ³ ℝ)
  let P := (ContinuousLinearMap.inr ℝ ℝ³ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ)
  have hpq : ∀ z, P z + Q z = z := by
    intro z
    change ((0,z.2) + (z.1,0) : ℝ³ × ℝ) = z
    simp [Prod.mk_add_mk]
  have hp : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖((0,z.2) : ℝ³ × ℝ)‖ ≤ 1 * ‖z‖
    simp [Prod.norm_def]
  have hrect : ∀ z ∈ S, ∀ y ∈ S, P z + Q y ∈ S := by
    intro z hz y _
    refine ⟨mem_univ _,?_⟩
    change z.2 + 0 ∈ Icc (0:ℝ) T
    rw [add_zero]
    exact hz.2
  let kd : ℝ³ →L[ℝ] (ℝ³ →L[ℝ] ℝ) := (toDual ℝ ℝ³).toContinuousLinearEquiv.toContinuousLinearMap
  let kk : (ℝ³ →L[ℝ] ℝ) →L[ℝ] (ℝ³ × ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ).precomp ℝ
  let K := kk.comp kd
  let e (i : Fin (Module.finrank ℝ ℝ³)) : ℝ³ × ℝ :=
    (stdOrthonormalBasis ℝ ℝ³ i,0)
  let ev (z : ℝ³ × ℝ) := ContinuousLinearMap.apply ℝ ℝ³ z
  let ev₂ (z : ℝ³ × ℝ) := ContinuousLinearMap.apply ℝ (ℝ³ × ℝ →L[ℝ] ℝ³) z
  let D := ev (0,1)
  let L : (ℝ³ × ℝ →L[ℝ] ℝ³ × ℝ →L[ℝ] ℝ³) →L[ℝ] ℝ³ :=
    ν • ∑ i, (ev (e i)).comp (ev₂ (e i))
  obtain ⟨C,hC,h⟩ := ForceJets.bound L D J K m hB
  refine ⟨C,hC,?_⟩
  intro r hr v p hv hp' hn heq hvb
  let X := fderiv ℝ (↿v)
  let b := fun z : ℝ³ × ℝ => ⨍ y in ball z.1 r, v y z.2
  let g := K ∘ ((L ∘ fderiv ℝ X - D ∘ X) - (fun z => X z (J (b z))))
  obtain ⟨hb,hbs⟩ := TranslatedJets.ball_average hr hv
  obtain ⟨hg,hg'⟩ := h (↿v) b hv hb
  have hX : ContDiff ℝ ∞ X := hv.fderiv_right (by simp)
  have hdx : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0:ℝ), HasFDerivWithinAt (↿v) (X z)
      (univ ×ˢ Ici 0) z :=
    fun z _ => ((hv.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt
  have hdxx : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0:ℝ), HasFDerivWithinAt X (fderiv ℝ X z)
      (univ ×ˢ Ici 0) z :=
    fun z _ => ((hX.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt
  have hdp : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0:ℝ), HasFDerivWithinAt (↿p) (fderiv ℝ (↿p) z)
      (univ ×ˢ Ici 0) z :=
    fun z _ => ((hp'.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt
  have he : EqOn (fun z => (fderiv ℝ (↿p) z).comp Q) g S := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t ∈ Icc (0:ℝ) T at ht
    have lap : L (fderiv ℝ X (x,t)) = ν • Δ (v · t) x := by
      unfold L
      rw [smul_apply,sum_apply]
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (horizontal_two t ht.1 hdx hdxx x (stdOrthonormalBasis ℝ ℝ³ i)).symm
    have dt : D (X (x,t)) = derivWithin (v x ·) (Ici 0) t := (vertical x t ht.1 hdx).symm
    have adv : X (x,t) (J (b (x,t))) =
        fderiv ℝ (v · t) x (⨍ y in ball x r, v y t) := by
      rw [show (v · t) = (fun y => (↿v) (y,t)) from rfl, horizontal t ht.1 hdx]
      rfl
    have he' : L (fderiv ℝ X (x,t)) - D (X (x,t)) - X (x,t) (J (b (x,t))) =
        gradient (p · t) x := by
      rw [lap,dt,adv,sub_sub,heq x t ht]
      abel
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (↿p) (x,t) (w.1,0) =
      ⟪L (fderiv ℝ X (x,t)) - D (X (x,t)) - X (x,t) (J (b (x,t))), w.1⟫
    rw [he', inner_gradient_left, show (p · t) = (fun y => (↿p) (y,t)) from rfl,
      horizontal t ht.1 hdp]
    rfl
  let Q' : (ℝ³ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ³ × ℝ →L[ℝ] ℝ := Q.precomp ℝ
  have hproj : ContDiff ℝ ∞ (fun z => (fderiv ℝ (↿p) z).comp Q) :=
    Q'.contDiff.comp (hp'.fderiv_right (by simp))
  have ht : ∀ z ∈ S, (↿p) (P z) = 0 := fun z hz => hn z.2 hz.2
  intro j hj z hz
  refine HorizontalJets.normalized hs hu h0 P Q hpq hp hrect hp' ht hC ?_ z ⟨mem_univ _,hz⟩
  intro k hk y hy
  rw [HorizontalJets.transfer hu hproj hg he hy k]
  exact hg' y (fun i hi => hvb i hi _ hy.2 y.1)
    (fun i hi => hbs i B y.2 (hvb i (by omega) _ hy.2) y.1) k (hk.trans hj)

set_option maxHeartbeats 1300000 in
/-- Each compactum and order cutoff costs a fixed budget. Finite
intersection in the common cofinal filter realizes all earlier budgets
at a single stage, with no uniform pressure hypothesis. -/
theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2.H2 := by
  intro h1 h2 ν hν u₀ hu M hM
  obtain ⟨l,hl,hco,h⟩ := velocity_bounds h1 h2 hν hu hM
  let Good (k : ℕ) (D : ℝ) (N : ℕ) : Prop :=
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    ∀ m ≤ k, ∀ z : ℝ³ × ℝ, 0 ≤ z.2 → ‖z‖ ≤ (k : ℝ) →
      ‖iteratedFDeriv ℝ m (↿v) z‖ ≤ D ∧ ‖iteratedFDeriv ℝ m (↿p) z‖ ≤ D
  have fixed (k : ℕ) : ∃ D : ℝ, ∀ᶠ N in l, Good k D N := by
    let T := (k:ℝ)+1
    have hT : 0 < T := by unfold T; positivity
    obtain ⟨B,hB,hv⟩ := h T hT (k+2)
    obtain ⟨C,hC,hp⟩ := pressure_estimate ν hT (zero_le_one.trans hB) k
    have large : ∀ᶠ (N : ℕ) in l, T ≤ (N:ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop T)).filter_mono hco
    refine ⟨max B (((k:ℝ)+k)*C),?_⟩
    filter_upwards [large,hv] with N hn hb
    intro v p hvp m hm z hz hzk
    have ht : z.2 ∈ Icc 0 T := by
      refine ⟨hz,?_⟩
      have hh := (norm_snd_le z).trans hzk
      rw [Real.norm_eq_abs,abs_of_nonneg hz] at hh
      exact hh.trans (le_add_of_nonneg_right zero_le_one)
    have hvel := hb v p hvp
    refine ⟨(hvel m (by omega) _ ht z.1).trans (le_max_left _ _),?_⟩
    have hr : 0 < 1 / ((N:ℝ)+1) := by positivity
    have hpr := hp hr v p hvp.1 hvp.2.1
      (fun t h' => hvp.2.2.2.1 t (Icc_subset_Icc_right hn h'))
      (fun x t h' => hvp.2.2.2.2.2.2 x t (Icc_subset_Icc_right hn h')) hvel m hm z ht
    exact hpr.trans ((mul_le_mul_of_nonneg_right
      (add_le_add hzk (Nat.cast_le.mpr hm)) hC).trans (le_max_right _ _))
  choose C hc using fixed
  refine ⟨C,?_⟩
  intro r
  have hall : ∀ᶠ N in l, ∀ k ∈ Finset.range (r+1), Good k (C k) N :=
    (eventually_all_finset _).mpr fun k _ => hc k
  obtain ⟨N,hN,hN'⟩ := (((eventually_ge_atTop r).filter_mono hco).and hall).exists
  exact ⟨N,hN,fun v p hvp k hk => hN' k (Finset.mem_range.mpr (by omega)) v p hvp⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1
