import OMAStatements.S_mo_433179

open OMA.S_mo_433179 Filter Topology Asymptotics
open scoped Filter
namespace OMA_Helpers
noncomputable section

lemma punct (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, riemannZeta s ≠ 0 := by
  have h : riemannZetaZerosᶜ ∈ codiscrete ℂ :=
    mem_codiscrete'.mpr ⟨isClosed_riemannZetaZeros.isOpen_compl, by
      simpa using isDiscrete_riemannZetaZeros⟩
  have H := disjoint_principal_right.mp (mem_codiscrete.mp h z)
  rw [compl_compl] at H
  exact H

lemma an (t : ℝ) : AnalyticAt ℂ riemannZeta (point t) := by
  apply analyticOn_riemannZeta
  change point t ≠ 1
  intro h
  have := congrArg Complex.re h
  norm_num [point] at this

lemma fac (t : ℝ) : ∃ (n : ℕ) (h : ℂ → ℂ), AnalyticAt ℂ h (point t) ∧
    h (point t) ≠ 0 ∧ ∀ᶠ z in 𝓝 (point t),
      riemannZeta z = (z - point t) ^ n * h z := by
  apply (an t).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
  intro h
  obtain ⟨s, hs, hs'⟩ := ((punct (point t)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact hs hs'

lemma hor (z : ℂ) : Tendsto (fun d : ℝ => z + d) (𝓝[>] 0) (𝓝[≠] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : ContinuousAt (fun d : ℝ => z + d) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    simpa using (show 0 < d from hd).ne'

lemma vert : Tendsto point (𝓝[>] 0) (𝓝[≠] (point 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous point by unfold point; fun_prop).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  change point d ≠ point 0
  intro h
  exact (show 0 < d from hd).ne' (by simpa [point] using congrArg Complex.im h)

lemma prodPhase {x y : ℂ} {a b : ℝ} (ha : polarAt x a) (hb : polarAt y b) :
    polarAt (x * y) (a + b) := by
  unfold polarAt at *
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_mul_mul_comm, ha, hb]

lemma phaseAux {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hn : f 0 ≠ 0)
    {u : ℝ} (hu : polarAt (f 0) u) :
    ∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧ a 0 = u ∧ ∀ t, polarAt (f t) (a t) := by
  let r := fun t => f t / f 0
  have hr : r 0 = 1 := div_self hn
  refine ⟨fun t => (Complex.log (r t)).im + u, ?_, by simp [hr], fun t => ?_⟩
  · have hd : DifferentiableAt ℝ r 0 := hf.div_const _
    have hl := (Complex.differentiableAt_log (z := r 0)
      (by rw [hr]; exact Complex.one_mem_slitPlane)).restrictScalars ℝ
    exact (Complex.imCLM.differentiableAt.comp 0 (hl.comp 0 hd)).add_const u
  · simp only [Complex.log_im]
    have h := prodPhase (x := r t) (a := (r t).arg) (Complex.norm_mul_exp_arg_mul_I _) hu
    rwa [show r t * f 0 = f t from div_mul_cancel₀ _ hn] at h

lemma scalePhase {z : ℂ} {a d : ℝ} (hd : 0 < d) (n : ℕ) (h : polarAt z a) :
    polarAt ((d : ℂ) ^ n * z) a := by
  unfold polarAt at *
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hd.le, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_assoc, h]

lemma dz (z : ℂ) : DifferentiableAt ℝ (fun d : ℝ => z + d) 0 :=
  Complex.ofRealCLM.differentiableAt.const_add _

lemma lim (t : ℝ) : ∃ u, zetaLimit t u := by
  obtain ⟨n,h,ha,hn,he⟩ := fac t
  have hd := (ha.differentiableAt.restrictScalars ℝ)
  have he' : DifferentiableAt ℝ (fun d : ℝ => h (point t + d)) 0 :=
    (show DifferentiableAt ℝ h (point t + ((0 : ℝ) : ℂ)) by simpa using hd).comp (f := fun d : ℝ => point t + d) 0 (dz _)
  obtain ⟨a,da,_,pa⟩ := phaseAux he' (by simpa using hn) (u := (h (point t)).arg)
    (by simp [polarAt])
  refine ⟨a 0, a, ?_, da.continuousAt.continuousWithinAt⟩
  filter_upwards [(hor (point t) |>.mono_right nhdsWithin_le_nhds).eventually he,
    self_mem_nhdsWithin] with d ed hd
  rw [ed, add_sub_cancel_left]
  exact scalePhase hd n (pa d)

lemma near : ∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), polarAt (riemannZeta (point t)) (a t) := by
  obtain ⟨n,h,ha,hn,he⟩ := fac 0
  let f := fun t => Complex.I ^ n * h (point t)
  have dp : DifferentiableAt ℝ point 0 := by unfold point; fun_prop
  have df : DifferentiableAt ℝ f 0 :=
    ((ha.differentiableAt.restrictScalars ℝ).comp 0 dp).const_mul _
  have nf : f 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hn
  obtain ⟨a,da,_,pa⟩ := phaseAux df nf (u := (f 0).arg) (Complex.norm_mul_exp_arg_mul_I _)
  refine ⟨a, da, ?_⟩
  filter_upwards [(vert.mono_right nhdsWithin_le_nhds).eventually he,
    self_mem_nhdsWithin] with t et ht
  rw [et, show point t - point 0 = (t : ℂ) * Complex.I by simp [point],
    mul_pow, mul_assoc]
  exact scalePhase ht n (pa t)

lemma mkBranch : ∃ a, branch a ∧ DifferentiableAt ℝ a 0 := by
  classical
  obtain ⟨a, da, pa⟩ := near
  let b := fun t => if 0 < t ∧ ¬ zetaLimit t (a t) then (lim t).choose else a t
  refine ⟨b, fun t ht => ?_, da.congr_of_eventuallyEq ?_⟩
  · by_cases h : zetaLimit t (a t)
    · simp [b,h]
    · simpa [b,ht,h] using (lim t).choose_spec
  · rw [eventually_nhdsWithin_iff] at pa
    filter_upwards [pa, eventually_nhdsWithin_iff.mp (vert.eventually (punct _))] with t hp hn
    by_cases ht : 0 < t
    · have hd : DifferentiableAt ℝ (fun d : ℝ => riemannZeta (point t + d)) 0 :=
        (show DifferentiableAt ℝ riemannZeta (point t + ((0 : ℝ) : ℂ)) by
          simpa using (an t).differentiableAt.restrictScalars ℝ).comp
            (f := fun d : ℝ => point t + d) 0 (dz _)
      obtain ⟨v,dv,hv,pv⟩ := phaseAux hd (by simpa using hn ht) (u := a t)
        (by simpa using hp ht)
      have h : zetaLimit t (a t) :=
        ⟨v, Eventually.of_forall pv, hv ▸ dv.continuousAt.continuousWithinAt⟩
      simp [b,h]
    · simp [b,ht]

lemma complete (t : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, completedRiemannZeta (point t + d) ≠ 0 := by
  filter_upwards [(hor (point t)).eventually (punct _), self_mem_nhdsWithin] with d hd h
  have hp : point t + d ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    norm_num [point] at H
    linarith [show 0 < d from h]
  intro e
  exact hd (by rw [riemannZeta_def_of_ne_zero hp, e, zero_div])

lemma noPair (t : ℝ) : ¬ Tendsto (fun d : ℝ => pairB (point t + d)) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have h' : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 ‖(0 : ℂ)‖) := by
    apply h.norm.congr
    intro d
    simp [pairB, completedRiemannZeta_one_sub, ← two_mul, Complex.norm_exp]
  have := tendsto_nhds_unique h' tendsto_const_nhds
  norm_num at this

lemma fin (x y : ℝ) : (lineZeros x y).Finite := by
  have hc : Continuous point := by unfold point; fun_prop
  have hi : Function.Injective point := by
    intro a b h
    simpa [point] using congrArg Complex.im h
  apply (((isCompact_Icc (a := x) (b := y)).image hc).inter_riemannZetaZeros_finite.preimage
    hi.injOn).subset
  exact fun t ht => ⟨⟨t, ⟨ht.1.le, ht.2.1⟩, rfl⟩, ht.2.2⟩

lemma countAdd {x z y : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    (zeroCount x y : ℝ) = zeroCount x z + (zeroCount z y : ℝ) := by
  have he : lineZeros x y = lineZeros x z ∪ lineZeros z y := by
    ext t
    simp only [lineZeros, Set.mem_ofPred_eq, Set.mem_union]
    grind
  have hd : Disjoint (lineZeros x z) (lineZeros z y) :=
    Set.disjoint_left.mpr fun _ h k => k.1.not_ge h.2.1
  unfold zeroCount
  rw [he, finsum_mem_union hd (fin _ _) (fin _ _), Nat.cast_add]

lemma steps {D : Set ℝ} {F : ℝ → ℝ} (h : localSteps D F)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hlt : x < y) :
    F y - F x = zeroCount x y := by
  suffices ∀ n : ℕ, ∀ x ∈ D, ∀ y ∈ D, x < y → (lineZeros x y).ncard ≤ n →
      F y - F x = zeroCount x y from this _ x hx y hy hlt le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha b hb hab hn
    by_cases q : ∃ z ∈ D, a < z ∧ z < b ∧
        (lineZeros a z).Nonempty ∧ (lineZeros z b).Nonempty
    · obtain ⟨z,hz,az,zb,⟨u,hu⟩,⟨v,hv⟩⟩ := q
      have l : lineZeros a z ⊂ lineZeros a b :=
        ⟨fun _ h => ⟨h.1,h.2.1.trans zb.le,h.2.2⟩,
          fun e => hv.1.not_ge (e (show v ∈ lineZeros a b from
            ⟨az.trans hv.1,hv.2⟩)).2.1⟩
      have r : lineZeros z b ⊂ lineZeros a b :=
        ⟨fun _ h => ⟨az.trans h.1,h.2⟩,
          fun e => (e (show u ∈ lineZeros a b from
            ⟨hu.1,hu.2.1.trans zb.le,hu.2.2⟩)).1.not_ge hu.2.1⟩
      rw [countAdd az.le zb.le,
        ← ih _ ((Set.ncard_lt_ncard l (fin _ _)).trans_le hn) a ha z hz az le_rfl,
        ← ih _ ((Set.ncard_lt_ncard r (fin _ _)).trans_le hn) z hz b hb zb le_rfl]
      ring
    · exact h a ha b hb hab q

lemma equivSteps (D : Set ℝ) (hd : D ⊆ Set.Ioi 0) (F : ℝ → ℝ) :
    (∃ C : ℝ, ∀ t ∈ D, F t = (zeroCount 0 t : ℝ) + C) ↔ localSteps D F := by
  constructor
  · rintro ⟨C,h⟩ x hx y hy xy _
    rw [h x hx, h y hy, countAdd (show 0 < x from hd hx).le xy.le]
    ring
  · intro h
    have H : ∀ x ∈ D, ∀ y ∈ D, x < y →
        F y - zeroCount 0 y = F x - zeroCount 0 x := by
      intro x hx y hy xy
      rw [countAdd (show 0 < x from hd hx).le xy.le, ← steps h hx hy xy]
      ring
    rcases D.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨0, by simp⟩
    refine ⟨F x - zeroCount 0 x, fun y hy => ?_⟩
    rcases lt_trichotomy x y with xy | rfl | yx
    · linarith [H x hx y hy xy]
    · ring
    · linarith [H y hy x hx yx]

lemma cont {a : ℝ → ℝ} (ha : ContinuousAt a 0) : ContinuousAt (lhs a) 0 := by
  let f := fun t : ℝ => t / (2 * Real.pi * Real.exp 1)
  have hf : Continuous f := by unfold f; fun_prop
  have he : lhs a = fun t => Real.exp 1 * (f t * Real.log (f t)) + a t / Real.pi := by
    funext t
    unfold lhs f
    field_simp
  rw [he]
  exact ((Real.continuous_mul_log.comp hf).continuousAt.const_mul _).add (ha.div_const _)

lemma down {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a 0) {D : Set ℝ}
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ D) : ¬ MonotoneOn (lhs a) D := by
  intro hm
  let f := fun t : ℝ => t / (2 * Real.pi * Real.exp 1)
  have hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous f := by unfold f; fun_prop
      simpa [f] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t / (2 * Real.pi * Real.exp 1)
      exact div_pos (show 0 < t from ht) (by positivity)
  have hs := (hasDerivAt_iff_tendsto_slope.mp ha.hasDerivAt).mono_left (nhdsGT_le_nhdsNE 0)
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htD,hts,htl⟩ := (pos.and (hd.and
      ((hs.eventually (gt_mem_nhds (lt_add_one _))).and
      ((Real.tendsto_log_nhdsGT_zero.comp hf).eventually
        (eventually_lt_atBot (-2 * (deriv a 0 + 1))))))).exists
  have hl : lhs a 0 ≤ lhs a t := by
    apply le_of_tendsto ((cont ha.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [hd, (gt_mem_nhds ht : Set.Iio t ∈ 𝓝 (0 : ℝ)) |> mem_nhdsWithin_of_mem_nhds]
      with s hs hst
    exact hm hs htD (le_of_lt hst)
  change slope a 0 t < _ at hts
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht] at hts
  change Real.log (t / (2 * Real.pi * Real.exp 1)) < _ at htl
  simp only [lhs, zero_div, zero_mul, zero_add] at hl
  field_simp at hl
  rw [mul_comm Real.pi (2 : ℝ)] at hl
  nlinarith [mul_lt_mul_of_pos_left htl ht]

lemma remNon {g : ℝ → ℝ} (hg : siegelPhase g) :
    ¬ ∀ᶠ t in atTop, remainder g t = 0 := by
  intro he
  have ha : AnalyticOnNhd ℝ (remainder g) (Set.Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    unfold remainder lhs
    exact (((hg.1 x trivial).div_const).sub
      ((analyticAt_id.div_const.mul (analyticAt_id.div_const.log (by
        change 0 < x / (2 * Real.pi * Real.exp 1)
        positivity))).add analyticAt_const)).add analyticAt_const
  obtain ⟨b,hb⟩ := eventually_atTop.1 he
  obtain ⟨c,hc⟩ := exists_gt (max b 0)
  have hall := ha.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Ioi
    (show c ∈ Set.Ioi (0 : ℝ) from (le_max_right _ _).trans_lt hc)
    (by filter_upwards [lt_mem_nhds ((le_max_left _ _).trans_lt hc)] with t ht
        exact hb t (le_of_lt ht))
  have h0 : ContinuousAt (remainder g) 0 :=
    (((hg.1 0 trivial).continuousAt.div_const _).sub (cont continuousAt_const)).add
      continuousAt_const
  have hlim : Tendsto (remainder g) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hall ht).symm)
  have := tendsto_nhds_unique (h0.tendsto.mono_left nhdsWithin_le_nhds) hlim
  norm_num [remainder,lhs,hg.2.1] at this

lemma corr (g a : ℝ → ℝ) (t : ℝ) :
    corrected g a t = exactIndex g a t - 11/8 := by
  unfold corrected remainder lhs exactIndex
  ring

lemma label (g a : ℝ → ℝ) (t n : ℝ) :
    g t + a t = (n - 3/2) * Real.pi ↔ exactIndex g a t = n := by
  unfold exactIndex
  rw [← div_eq_iff Real.pi_ne_zero, eq_sub_iff_add_eq]

lemma err {g a : ℝ → ℝ} {t : ℝ} {n : ℤ} (h : phaseLabel g a t n) :
    lhs a t - ((n : ℝ) - 11/8) = -remainder g t := by
  have H := corr g a t
  rw [(label _ _ _ _).mp h] at H
  unfold corrected at H
  linarith

lemma estimate {g a : ℝ → ℝ} {t C : ℝ} (h : stirlingBound g C t)
    (ht : 1 < t) (hc : 96*C < t) {n : ℤ} (hn : phaseLabel g a t n) :
    |lhs a t - ((n : ℝ) - 11/8) + 1 / (48 * Real.pi * t)| ≤ C / (Real.pi * t ^ 3) ∧
    lhs a t < (n : ℝ) - 11/8 - 1 / (96 * Real.pi * t) ∧
    lhs a t ≠ (n : ℝ) - 11/8 := by
  have tp : 0 < t := by linarith
  have small : C / (Real.pi * t ^ 3) < 1 / (96 * Real.pi * t) := by
    have H : 96 * C < t ^ 2 := by nlinarith
    field_simp
    linarith
  have e := err hn
  have b : |-remainder g t + 1 / (48 * Real.pi * t)| ≤ C / (Real.pi * t ^ 3) := by
    have eq : -remainder g t + 1 / (48 * Real.pi * t) =
        -(g t - (t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8)
          - 1 / (48 * t)) / Real.pi := by
      unfold remainder lhs
      field_simp
      ring
    rw [eq, abs_div, abs_neg, abs_of_pos Real.pi_pos, mul_comm Real.pi, ← div_div C]
    exact div_le_div_of_nonneg_right h Real.pi_pos.le
  have half : 1 / (48 * Real.pi * t) = 2 * (1 / (96 * Real.pi * t)) := by
    field_simp
    ring
  have lt := lt_of_le_of_lt (abs_le.mp b).2 small
  have p : 0 < 1 / (96 * Real.pi * t) := by positivity
  exact ⟨by rwa [e], by linarith, by linarith⟩

lemma monot {g a : ℝ → ℝ} {D : Set ℝ} (h : localSteps D (exactIndex g a)) :
    MonotoneOn (corrected g a) D ∧
    (MonotoneOn (lhs a) D ↔ ∀ x ∈ D, ∀ y ∈ D, x < y →
      remainder g y - remainder g x ≤ (zeroCount x y : ℝ)) := by
  have H : ∀ x ∈ D, ∀ y ∈ D, x < y →
      corrected g a y - corrected g a x = zeroCount x y := by
    intro x hx y hy xy
    rw [corr, corr, ← steps h hx hy xy]
    ring
  constructor
  · intro x hx y hy xy
    rcases xy.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact sub_nonneg.mp ((H x hx y hy lt).symm ▸ (Nat.cast_nonneg _ : (0 : ℝ) ≤ zeroCount x y))
  · unfold corrected at H
    constructor
    · intro hm x hx y hy xy
      linarith [hm hx hy xy.le, H x hx y hy xy]
    · intro hm x hx y hy xy
      rcases xy.eq_or_lt with rfl | lt
      · exact le_rfl
      · linarith [hm x hx y hy lt, H x hx y hy lt]

lemma fill {D : Set ℝ} {F : ℝ → ℝ}
    (ints : ∀ t ∈ D, ∃ n : ℤ, F t = (n : ℝ) - 11/8)
    (mono : StrictMonoOn F D)
    (split : ∀ x ∈ D, ∀ y ∈ D, x < y → 1 < F y - F x → ∃ z ∈ D, x < z ∧ z < y)
    (n : ℤ) (k : ℕ) :
    ∀ x ∈ D, ∀ y ∈ D, ∀ l r : ℤ, F x = (l : ℝ) - 11/8 → F y = (r : ℝ) - 11/8 →
      l ≤ n → n ≤ r → r - l ≤ (k : ℤ) → ∃ t ∈ D, F t = (n : ℝ) - 11/8 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx y hy l r hl hr hln hnr hkr
    rcases hln.eq_or_lt with e | e
    · exact ⟨x,hx,by rwa [← e]⟩
    rcases hnr.eq_or_lt with f | f
    · exact ⟨y,hy,by rwa [f]⟩
    have hr' : (l : ℝ) + 1 < (r : ℝ) := by exact_mod_cast (show l + 1 < r by omega)
    have hxy : x < y := by
      by_contra! h
      linarith [mono.monotoneOn hy hx h]
    obtain ⟨z,hz,xz,zy⟩ := split x hx y hy hxy (by linarith)
    obtain ⟨m,hm⟩ := ints z hz
    have lm : l < m := by
      exact_mod_cast (show (l : ℝ) < m by linarith [mono hx hz xz])
    have mr : m < r := by
      exact_mod_cast (show (m : ℝ) < r by linarith [mono hz hy zy])
    rcases le_total n m with h | h
    · exact ih (k-1) (by omega) x hx z hz l m hl hm e.le h (by omega)
    · exact ih (k-1) (by omega) z hz y hy m r hm hr h f.le (by omega)

lemma allConclusions {g a : ℝ → ℝ} (ha : branch a) : conclusions g a := by
  refine ⟨?_, ?_, ?_, fun _ h => monot h, ?_, ?_⟩
  · intro t ht
    obtain ⟨v,pv,hv⟩ := ha t ht.1
    refine ⟨v,pv,hv,fun n => ?_⟩
    have h := hv.const_add (g t)
    unfold phaseLabel
    exact ⟨fun e => e ▸ h, fun h' => tendsto_nhds_unique h h'⟩
  · intro t _ n hn
    exact ⟨err hn, by constructor <;> intro h <;> linarith [err hn]⟩
  · intro C hC
    filter_upwards [hC, eventually_gt_atTop 1, eventually_gt_atTop (96*C)]
      with t ht ht' hc _ n hn using estimate ht ht' hc hn
  · intro da hs
    refine ⟨down da ?_, (monot hs).1⟩
    filter_upwards [self_mem_nhdsWithin, vert.eventually (punct _)] with t ht hn
      using ⟨ht,hn⟩
  · intro n₀ ints mono base unb split n hn
    obtain ⟨x,hx,hl⟩ := base
    obtain ⟨y,hy,he⟩ := unb n
    have trans : ∀ t, ∀ m : ℤ, phaseLabel g a t m →
        corrected g a t = (m : ℝ) - 11/8 := by
      intro t m hm
      rw [corr, (label _ _ _ _).mp hm]
    have labels : ∀ t ∈ heights, ∃ m : ℤ, corrected g a t = (m : ℝ) - 11/8 := by
      intro t ht
      obtain ⟨m,hm⟩ := ints t ht
      exact ⟨m,trans t m hm⟩
    obtain ⟨r,hr⟩ := ints y hy
    rw [(label _ _ _ _).mp hr] at he
    have nr : n ≤ r := by exact_mod_cast he
    obtain ⟨t,ht,et⟩ := fill labels mono split n (r-n₀).toNat x hx y hy n₀ r
      (trans _ _ hl) (trans _ _ hr) hn nr (by omega)
    exact ⟨t, ⟨ht,et⟩, fun s hs => mono.injOn hs.1 ht (hs.2.trans et.symm)⟩

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_433179.main := by
  refine ⟨mkBranch, fun _ _ _ ha => allConclusions ha, complete, noPair, lim, near,
    fun _ ha => down ha self_mem_nhdsWithin, ?_, ?_, equivSteps⟩
  · exact ⟨fun t => Real.exp t + 1, Real.exp_strictMono.add_const _,
      tendsto_atTop_mono (fun t => le_add_of_nonneg_right zero_le_one) Real.tendsto_exp_atTop,
      fun t => ne_of_gt (by linarith [Real.exp_pos t])⟩
  · intro g hg
    refine ⟨remNon hg, ?_, ?_, ?_⟩
    · intro a t n
      change _ ↔ corrected g a t = _
      rw [label, corr, sub_left_inj]
    · intro h D a N hn
      refine (h.neg_left.mono inf_le_left).congr' ?_ EventuallyEq.rfl
      apply eventually_inf_principal.mpr
      filter_upwards with t ht
      have e := corr g a t
      rw [hn t ht] at e
      unfold corrected at e
      linarith
    · rintro h a hs ⟨b,hb,eb⟩
      obtain ⟨C,hC⟩ := (equivSteps betweenZeros (fun _ ht => ht.1) _).mpr hs
      have ec : C = 1/2 := by linarith [hC b hb]
      refine (h.mono inf_le_left).congr' ?_ EventuallyEq.rfl
      apply eventually_inf_principal.mpr
      filter_upwards with t ht
      have e := corr g a t
      rw [hC t ht, ec] at e
      unfold corrected at e
      linarith
