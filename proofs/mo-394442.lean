import OMAStatements.S_mo_394442

open OMA.S_mo_394442
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff

namespace OMA.P_mo_394442

instance fact_one : Fact ((0:ℝ) < 1) := ⟨one_pos⟩

abbrev R4 := Fin 4 → ℝ
abbrev X := Fin 4 → AddCircle (1:ℝ)

noncomputable def pr (y : R4) : X := fun k => (y k : AddCircle (1:ℝ))

lemma pr_add (y y' : R4) : pr (y + y') = pr y + pr y' := by
  funext k; simp [pr]

lemma pr_single (i : Fin 4) : pr (Pi.single i 1) = 0 := by
  funext k
  by_cases h : k = i
  · subst h; simp [pr]
  · simp [pr, Pi.single_apply, h]

lemma continuous_pr : Continuous pr := by
  unfold pr; fun_prop

noncomputable def s2 : ℝ := √2
noncomputable def s3 : ℝ := √3
lemma s2sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s3sq : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma s2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)

noncomputable def u1 : E 2 := ![1, 0]
noncomputable def u2 : E 2 := ![0, 1]
noncomputable def Wv : Fin 4 → E 2 :=
  ![u1, u2, ![Complex.I, Complex.I * ((s2 * s3 : ℝ) : ℂ)], ![Complex.I * (s3 : ℂ), Complex.I * (s2 : ℂ)]]

lemma Wv_li : LinearIndependent ℝ Wv := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp [Fin.sum_univ_four, Wv, u1, u2] at h0 h1
  have a0 := congrArg Complex.re h0
  have b0 := congrArg Complex.im h0
  have a1 := congrArg Complex.re h1
  have b1 := congrArg Complex.im h1
  simp at a0 b0 a1 b1
  have e3 : g 3 = 0 := by
    have : s2 * (s3 * s3 - 1) * g 3 = 0 := by linear_combination (s2 * s3) * b0 - b1
    rw [s3sq] at this
    have := s2pos
    nlinarith
  have e2 : g 2 = 0 := by rw [e3] at b0; linarith
  intro k; fin_cases k <;> simp [a0, a1, e2, e3]

lemma finrank_E2 : Module.finrank ℝ (E 2) = 4 := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]

noncomputable def bW : Module.Basis (Fin 4) ℝ (E 2) :=
  basisOfLinearIndependentOfCardEqFinrank Wv_li (by simp [finrank_E2])

noncomputable def Φ : R4 ≃L[ℝ] E 2 := bW.equivFun.symm.toContinuousLinearEquiv

lemma Φ_single (k : Fin 4) : Φ (Pi.single k 1) = Wv k := by
  simp [Φ, bW]

noncomputable def L (a : R4) : OpenPartialHomeomorph R4 X :=
  OpenPartialHomeomorph.pi (fun k => AddCircle.openPartialHomeomorphCoe (1:ℝ) (a k))

noncomputable def ch (a : R4) : OpenPartialHomeomorph X (E 2) :=
  (L a).symm.trans Φ.toHomeomorph.toOpenPartialHomeomorph

lemma ch_symm_apply (a : R4) (z : E 2) : (ch a).symm z = pr (Φ.symm z) := rfl

lemma ch_apply (a : R4) (p : X) : ch a p = Φ ((L a).symm p) := rfl

lemma L_source (a : R4) : (L a).source = univ.pi (fun k => Ioo (a k) (a k + 1)) := rfl

lemma mem_ch_target (a : R4) (z : E 2) :
    z ∈ (ch a).target ↔ ∀ k, Φ.symm z k ∈ Ioo (a k) (a k + 1) := by
  simp [ch, L_source]

lemma mem_ch_source (a : R4) (p : X) : p ∈ (ch a).source ↔ p ∈ (L a).target := by
  simp [ch]

lemma L_apply (a y : R4) : L a y = pr y := rfl

lemma pr_mem_source (a y : R4) (hy : ∀ k, y k ∈ Ioo (a k) (a k + 1)) :
    pr y ∈ (ch a).source ∧ ch a (pr y) = Φ y := by
  have hy' : y ∈ (L a).source := by rw [L_source]; simpa using hy
  refine ⟨(mem_ch_source a _).2 ((L a).map_source hy'), ?_⟩
  rw [ch_apply, ← L_apply, (L a).left_inv hy']

noncomputable def rep (p : X) : R4 := fun k => (AddCircle.equivIco 1 0 (p k) : ℝ)

lemma pr_rep (p : X) : pr (rep p) = p := by
  funext k; simp [pr, rep]

noncomputable def cbase (p : X) : R4 := rep p - fun _ => 1/2

lemma rep_mem (p : X) (k : Fin 4) : rep p k ∈ Ioo (cbase p k) (cbase p k + 1) := by
  simp only [cbase, Pi.sub_apply, mem_Ioo]; constructor <;> linarith

noncomputable instance chartedX : ChartedSpace (E 2) X where
  atlas := range ch
  chartAt p := ch (cbase p)
  mem_chart_source p := by
    have := (pr_mem_source (cbase p) (rep p) (rep_mem p)).1
    rwa [pr_rep] at this
  chart_mem_atlas p := mem_range_self _

lemma chartAt_eq (p : X) : chartAt (E 2) p = ch (cbase p) := rfl

lemma chartAt_self (p : X) : chartAt (E 2) p p = Φ (rep p) := by
  have := (pr_mem_source (cbase p) (rep p) (rep_mem p)).2
  rwa [pr_rep] at this

/-- integer-valued continuous functions are locally constant -/
lemma ev_const {f : E 2 → ℝ} {z0 : E 2} (hf : ContinuousAt f z0)
    (hint : ∀ z, ∃ n : ℤ, f z = n) : ∀ᶠ z in 𝓝 z0, f z = f z0 := by
  have := hf (Metric.ball_mem_nhds (f z0) (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [this] with z hz0
  have hz : f z ∈ Metric.ball (f z0) (1/2) := hz0
  obtain ⟨n, hn⟩ := hint z
  obtain ⟨n0, hn0⟩ := hint z0
  rw [Metric.mem_ball, Real.dist_eq, hn, hn0] at hz
  rw [hn, hn0]
  have h1 : ((n - n0 : ℤ) : ℝ) < 1 := by push_cast; linarith [abs_lt.mp hz]
  have h2 : (-1 : ℝ) < ((n - n0 : ℤ) : ℝ) := by push_cast; linarith [abs_lt.mp hz]
  have h1' : n - n0 < 1 := by exact_mod_cast h1
  have h2' : -1 < n - n0 := by exact_mod_cast h2
  have : n = n0 := by omega
  rw [this]

lemma equivIco_int (b : ℝ) (y : ℝ) :
    ∃ n : ℤ, (AddCircle.equivIco 1 b (y : AddCircle (1:ℝ)) : ℝ) - y = n := by
  have h : ((AddCircle.equivIco 1 b (y : AddCircle (1:ℝ)) : ℝ) : AddCircle (1:ℝ)) = y := by
    simp
  have h' := (QuotientAddGroup.eq_iff_sub_mem).1 h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h'
  exact ⟨n, by rw [← hn]; simp⟩

/-- transition maps are locally translations -/
lemma trans_local (a b : R4) (z0 : E 2) (h : (ch a).symm z0 ∈ (ch b).source) :
    ∃ m : R4, ∀ᶠ z in 𝓝 z0, ch b ((ch a).symm z) = z + Φ m := by
  rw [mem_ch_source, ch_symm_apply] at h
  let F : E 2 → R4 := fun z => (L b).symm (pr (Φ.symm z)) - Φ.symm z
  have hc : ContinuousAt F z0 := by
    apply ContinuousAt.sub _ Φ.symm.continuous.continuousAt
    exact ContinuousAt.comp (g := (L b).symm) (f := fun z => pr (Φ.symm z))
      ((L b).continuousAt_symm h) (continuous_pr.comp Φ.symm.continuous).continuousAt
  have hk : ∀ k, ∀ᶠ z in 𝓝 z0, F z k = F z0 k := by
    intro k
    apply ev_const (f := fun z => F z k) ((continuous_apply k).continuousAt.comp hc)
    intro z
    exact equivIco_int (b k) (Φ.symm z k)
  refine ⟨F z0, ?_⟩
  filter_upwards [eventually_all.2 hk] with z hz
  have : F z = F z0 := funext hz
  rw [ch_apply, ch_symm_apply, ← this]
  simp [F]

lemma trans_contDiff (a b : R4) :
    ContDiffOn ℂ ∞ ((ch a).symm ≫ₕ ch b) ((ch a).symm ≫ₕ ch b).source := by
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  obtain ⟨m, hm⟩ := trans_local a b z hz.2
  have : ContDiffAt ℂ ∞ (fun z => z + Φ m) z := (contDiff_id.add contDiff_const).contDiffAt
  exact (this.congr_of_eventuallyEq hm).contDiffWithinAt

instance manX : IsManifold 𝓘(ℂ, E 2) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simpa using trans_contDiff a b

lemma trans_fderiv (e e' : OpenPartialHomeomorph X (E 2)) (he : e ∈ range ch) (he' : e' ∈ range ch)
    (z0 : E 2) (h : e.symm z0 ∈ e'.source) :
    fderiv ℝ (e' ∘ e.symm) z0 = ContinuousLinearMap.id ℝ (E 2) := by
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  obtain ⟨m, hm⟩ := trans_local a b z0 h
  have : HasFDerivAt (fun z => z + Φ m) (ContinuousLinearMap.id ℝ (E 2)) z0 :=
    (hasFDerivAt_id z0).add_const _
  exact (this.congr_of_eventuallyEq hm).fderiv

noncomputable def Ω (w : Form 2 X 2) (p : X) : E 2 [⋀^Fin 2]→L[ℝ] ℂ :=
  w ⟨chartAt (E 2) p, chart_mem_atlas (E 2) p⟩ (chartAt (E 2) p p)

lemma compat {w : Form 2 X 2} (hw : ClosedForm w) (c : atlas (E 2) X) (z : E 2)
    (hz : z ∈ c.val.target) : w c z = Ω w (c.val.symm z) := by
  ext v
  have hsrc : c.val.symm z ∈ (chartAt (E 2) (c.val.symm z)).source := mem_chart_source _ _
  have := ((hw c).2 z hz).2 ⟨chartAt (E 2) (c.val.symm z), chart_mem_atlas _ _⟩ hsrc v
  rw [this]
  have hf := trans_fderiv c.val (chartAt (E 2) (c.val.symm z)) c.property
    (chart_mem_atlas (E 2) _) z hsrc
  simp only [hf]
  rfl

lemma Ω_cont {w : Form 2 X 2} (hw : ClosedForm w) : Continuous (Ω w) := by
  rw [continuous_iff_continuousAt]; intro p0
  let c0 : atlas (E 2) X := ⟨chartAt (E 2) p0, chart_mem_atlas _ _⟩
  have hp0 : p0 ∈ c0.val.source := mem_chart_source _ p0
  have h1 : ContinuousAt (fun p => w c0 (c0.val p)) p0 := by
    have hw0 : ContinuousAt (w c0) (c0.val p0) :=
      ((hw c0).1.continuousOn).continuousAt (c0.val.open_target.mem_nhds (c0.val.map_source hp0))
    exact hw0.comp (c0.val.continuousAt hp0)
  apply h1.congr
  filter_upwards [c0.val.open_source.mem_nhds hp0] with p hp
  rw [compat hw c0 _ (c0.val.map_source hp), c0.val.left_inv hp]

lemma Ω_kahler {w : Form 2 X 2} (hw : Kahler w) (p : X) :
    (∀ v, (Ω w p v).im = 0 ∧ Ω w p (Complex.I • v) = Ω w p v) ∧
    ∀ v : E 2, v ≠ 0 → 0 < (Ω w p ![v, Complex.I • v]).re :=
  hw.2 _ _ ((chartAt (E 2) p).map_source (mem_chart_source _ p))

lemma Ω_eval_cont {w : Form 2 X 2} (hw : ClosedForm w) (v : Fin 2 → E 2) :
    Continuous (fun p => (Ω w p v).re) := by
  have := Ω_cont hw
  fun_prop

noncomputable def G (w : Form 2 X 2) (i j : Fin 4) (p : X) : ℝ := (Ω w p ![Wv i, Wv j]).re

noncomputable def e (i : Fin 4) : R4 := Pi.single i 1

lemma pr_e (i : Fin 4) : pr (e i) = 0 := pr_single i

noncomputable def Mc (i j : Fin 4) : D 2 →L[ℝ] R4 :=
  (1/2 : ℝ) • ((ContinuousLinearMap.proj 0).smulRight (e i) +
    (ContinuousLinearMap.proj 1).smulRight (e j))

lemma Mc_apply (i j : Fin 4) (t : D 2) : Mc i j t = (1/2:ℝ) • (t 0 • e i + t 1 • e j) := by
  simp [Mc]

noncomputable def cube (o : R4) (i j : Fin 4) (hij : i ≠ j) : Cube 2 X 2 where
  c := ⟨ch (o - fun _ => 1/4), mem_range_self _⟩
  f := fun t => Φ (o + Mc i j t)
  smooth := Φ.contDiff.comp (contDiff_const.add (Mc i j).contDiff)
  inside := by
    intro t ht
    rw [mem_ch_target]
    intro k
    have h0 := ht.1 0; have h0' := ht.2 0; have h1 := ht.1 1; have h1' := ht.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h0' h1 h1'
    simp only [ContinuousLinearEquiv.symm_apply_apply, Mc_apply, e, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Pi.single_apply, mem_Ioo]
    split_ifs with ha hb hb
    · exact absurd (ha.symm.trans hb) hij
    all_goals constructor <;> nlinarith

noncomputable def Hf (i j : Fin 4) (o : R4) (b : ℝ) : Icc (0 : D 2) 1 → X :=
  fun u => pr (o + (1/2:ℝ) • (b • e i + u.val 0 • e j))
noncomputable def Vf (i j : Fin 4) (o : R4) (b : ℝ) : Icc (0 : D 2) 1 → X :=
  fun u => pr (o + (1/2:ℝ) • (u.val 0 • e i + b • e j))

lemma face0 (o : R4) (i j : Fin 4) (hij : i ≠ j) (b : ℝ) :
    face (cube o i j hij) 0 b = Hf i j o b := by
  funext u
  simp [face, cube, Hf, ch_symm_apply, Mc_apply]

lemma face1 (o : R4) (i j : Fin 4) (hij : i ≠ j) (b : ℝ) :
    face (cube o i j hij) 1 b = Vf i j o b := by
  funext u
  simp [face, cube, Vf, ch_symm_apply, Mc_apply]

lemma Hf_shift (i j : Fin 4) (o : R4) : Hf i j o 1 = Hf i j (o + (1/2:ℝ) • e i) 0 := by
  funext u; simp only [Hf]; congr 1; module

lemma Hf_per (i j : Fin 4) (o : R4) : Hf i j (o + (1/2:ℝ) • e i) 1 = Hf i j o 0 := by
  funext u; simp only [Hf]
  rw [show o + (1/2:ℝ) • e i + (1/2:ℝ) • ((1:ℝ) • e i + u.val 0 • e j) =
    (o + (1/2:ℝ) • ((0:ℝ) • e i + u.val 0 • e j)) + e i by module, pr_add, pr_e, add_zero]

lemma Vf_shift (i j : Fin 4) (o : R4) : Vf i j o 1 = Vf i j (o + (1/2:ℝ) • e j) 0 := by
  funext u; simp only [Vf]; congr 1; module

lemma Vf_per (i j : Fin 4) (o : R4) : Vf i j (o + (1/2:ℝ) • e j) 1 = Vf i j o 0 := by
  funext u; simp only [Vf]
  rw [show o + (1/2:ℝ) • e j + (1/2:ℝ) • (u.val 0 • e i + (1:ℝ) • e j) =
    (o + (1/2:ℝ) • (u.val 0 • e i + (0:ℝ) • e j)) + e j by module, pr_add, pr_e, add_zero]

lemma sum4 {M : Type*} [AddCommMonoid M] (g : Cube 2 X 2 → ℤ → M) (h0 : ∀ a, g a 0 = 0)
    (hadd : ∀ a m n, g a (m + n) = g a m + g a n) (a1 a2 a3 a4 : Cube 2 X 2) :
    (Finsupp.single a1 1 + Finsupp.single a2 1 + Finsupp.single a3 1 +
      Finsupp.single a4 (1:ℤ)).sum g = g a1 1 + g a2 1 + g a3 1 + g a4 1 := by
  rw [Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    Finsupp.sum_add_index' h0 hadd, Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _)]

noncomputable def tz (x : R4) (i j : Fin 4) (hij : i ≠ j) : Cube 2 X 2 →₀ ℤ :=
  Finsupp.single (cube x i j hij) 1 + Finsupp.single (cube (x + (1/2:ℝ) • e i) i j hij) 1 +
    Finsupp.single (cube (x + (1/2:ℝ) • e j) i j hij) 1 +
    Finsupp.single (cube (x + (1/2:ℝ) • e j + (1/2:ℝ) • e i) i j hij) 1

noncomputable def torus (x : R4) (i j : Fin 4) (hij : i ≠ j) : Cycle 2 X 2 :=
  ⟨tz x i j hij, by
    intro h
    rw [tz, sum4 _ (by simp) (by intros; ring)]
    simp only [Fin.sum_univ_two, face0, face1, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have hc : x + (1/2:ℝ) • e j + (1/2:ℝ) • e i = x + (1/2:ℝ) • e i + (1/2:ℝ) • e j :=
      add_right_comm _ _ _
    have v3 : Vf i j (x + (1/2:ℝ) • e i) 1 = Vf i j (x + (1/2:ℝ) • e j + (1/2:ℝ) • e i) 0 := by
      rw [hc]; exact Vf_shift _ _ _
    have v4 : Vf i j (x + (1/2:ℝ) • e j + (1/2:ℝ) • e i) 1 = Vf i j (x + (1/2:ℝ) • e i) 0 := by
      rw [hc]; exact Vf_per _ _ _
    rw [Hf_shift i j x, Hf_per i j x, Hf_shift i j (x + (1/2:ℝ) • e j), Hf_per i j (x + (1/2:ℝ) • e j),
      Vf_shift i j x, Vf_per i j x, v3, v4]
    ring⟩

-- period of the torus cycle

lemma int_cube {w : Form 2 X 2} (hw : Kahler w) (o : R4) (i j : Fin 4) (hij : i ≠ j) :
    ∫ t in Icc (0 : D 2) 1, w (cube o i j hij).c ((cube o i j hij).f t)
      (fun l => fderiv ℝ (cube o i j hij).f t (Pi.single l 1)) =
    ((∫ t in Icc (0 : D 2) 1, (1/4:ℝ) * G w i j (pr o + pr (Mc i j t)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  beta_reduce
  have hf : fderiv ℝ (cube o i j hij).f t = (Φ : R4 →L[ℝ] E 2).comp (Mc i j) := by
    have : HasFDerivAt (fun t => Φ (o + Mc i j t)) ((Φ : R4 →L[ℝ] E 2).comp (Mc i j)) t :=
      Φ.hasFDerivAt.comp t (((Mc i j).hasFDerivAt).const_add o)
    exact this.fderiv
  have hv : (fun l => fderiv ℝ (cube o i j hij).f t (Pi.single l 1)) =
      fun l => (fun _ => (1/2:ℝ)) l • (![Wv i, Wv j] : Fin 2 → E 2) l := by
    rw [hf]; funext l; fin_cases l <;> simp [Mc_apply, e, Φ_single]
  rw [hv, ContinuousAlternatingMap.map_smul_univ, compat hw.1 _ _ ((cube o i j hij).inside ht)]
  have hs : (cube o i j hij).c.val.symm ((cube o i j hij).f t) = pr o + pr (Mc i j t) := by
    simp only [cube, ch_symm_apply, ContinuousLinearEquiv.symm_apply_apply, pr_add]
  rw [hs]
  have him := ((Ω_kahler hw (pr o + pr (Mc i j t))).1 ![Wv i, Wv j]).1
  rw [Fin.prod_univ_two, Complex.real_smul]
  have hz : Ω w (pr o + pr (Mc i j t)) ![Wv i, Wv j] = ((G w i j (pr o + pr (Mc i j t)) : ℝ) : ℂ) :=
    Complex.ext (by simp [G]) (by simp [him])
  rw [hz]; push_cast; ring

noncomputable def J (w : Form 2 X 2) (i j : Fin 4) (p : X) : ℝ :=
  ∫ t in Icc (0 : D 2) 1, (1/4:ℝ) * G w i j (p + pr (Mc i j t))

noncomputable def K (w : Form 2 X 2) (i j : Fin 4) (p : X) : ℝ :=
  J w i j p + J w i j (p + pr ((1/2:ℝ) • e i)) + J w i j (p + pr ((1/2:ℝ) • e j)) +
    J w i j (p + pr ((1/2:ℝ) • e j) + pr ((1/2:ℝ) • e i))

lemma period_torus {w : Form 2 X 2} (hw : Kahler w) (x : R4) (i j : Fin 4) (hij : i ≠ j) :
    period w (torus x i j hij) = ((K w i j (pr x) : ℝ) : ℂ) := by
  simp only [period, torus]
  rw [tz, sum4 _ (by simp) (by intros; push_cast; ring)]
  simp only [Int.cast_one, one_mul, int_cube hw]
  simp only [K, J, pr_add]
  push_cast; ring

lemma G_cont {w : Form 2 X 2} (hw : Kahler w) (i j : Fin 4) : Continuous (G w i j) :=
  Ω_eval_cont hw.1 _

lemma J_cont {w : Form 2 X 2} (hw : Kahler w) (i j : Fin 4) : Continuous (J w i j) := by
  have hG := G_cont hw i j
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact continuous_const.mul (hG.comp (continuous_fst.add
    (continuous_pr.comp ((Mc i j).continuous.comp continuous_snd))))

lemma K_cont {w : Form 2 X 2} (hw : Kahler w) (i j : Fin 4) : Continuous (K w i j) := by
  have := J_cont hw i j
  unfold K
  fun_prop

lemma intX {f : X → ℝ} (hf : Continuous f) : Integrable f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

lemma volX : (volume : Measure X) univ = 1 := by
  rw [volume_pi, Measure.pi_univ]; simp [AddCircle.measure_univ]

lemma intJ {w : Form 2 X 2} (hw : Kahler w) (i j : Fin 4) (g : X) :
    ∫ p, J w i j (p + g) = (1/4:ℝ) * ∫ p, G w i j p := by
  rw [integral_add_right_eq_self (fun p => J w i j p) g]
  have hG := G_cont hw i j
  haveI : IsFiniteMeasure ((volume : Measure (D 2)).restrict (Icc 0 1)) :=
    isFiniteMeasure_restrict.2 (measure_Icc_lt_top (a := (0 : D 2)) (b := 1)).ne
  unfold J
  rw [integral_integral_swap]
  · have : ∀ t : D 2, ∫ p, (1/4:ℝ) * G w i j (p + pr (Mc i j t)) = (1/4:ℝ) * ∫ p, G w i j p := by
      intro t
      rw [integral_const_mul, integral_add_right_eq_self (fun p => G w i j p)]
    simp only [this, setIntegral_const, smul_eq_mul]
    simp [Measure.real, Real.volume_Icc_pi]
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
    apply Integrable.of_bound _ ((1/4:ℝ) * C)
    · apply Eventually.of_forall
      intro q
      show ‖(1/4:ℝ) * G w i j (q.1 + pr (Mc i j q.2))‖ ≤ 1/4 * C
      have := hC (q.1 + pr (Mc i j q.2)) (mem_univ _)
      rw [Real.norm_eq_abs] at this
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      nlinarith [abs_nonneg (G w i j (q.1 + pr (Mc i j q.2)))]
    · exact (continuous_const.mul (hG.comp (continuous_fst.add
        (continuous_pr.comp ((Mc i j).continuous.comp continuous_snd))))).aestronglyMeasurable

lemma intK {w : Form 2 X 2} (hw : Kahler w) (i j : Fin 4) :
    ∫ p, K w i j p = ∫ p, G w i j p := by
  have hJ := J_cont hw i j
  have hsplit : ∫ p, K w i j p = (∫ p, J w i j p) + (∫ p, J w i j (p + pr ((1/2:ℝ) • e i))) +
      (∫ p, J w i j (p + pr ((1/2:ℝ) • e j))) +
      (∫ p, J w i j (p + pr ((1/2:ℝ) • e j) + pr ((1/2:ℝ) • e i))) := by
    unfold K
    rw [integral_add, integral_add, integral_add] <;> exact intX (by fun_prop)
  rw [hsplit]
  have h0 : ∫ p, J w i j p = (1/4:ℝ) * ∫ p, G w i j p := by simpa using intJ hw i j 0
  have h4 : ∫ p, J w i j (p + pr ((1/2:ℝ) • e j) + pr ((1/2:ℝ) • e i)) = (1/4:ℝ) * ∫ p, G w i j p := by
    simpa [add_assoc] using intJ hw i j (pr ((1/2:ℝ) • e j) + pr ((1/2:ℝ) • e i))
  rw [h0, intJ hw, intJ hw, h4]; ring

lemma rat_const {f : R4 → ℝ} (hf : Continuous f) (hq : ∀ x, ∃ q : ℚ, f x = q) (x : R4) :
    f x = f 0 := by
  by_contra hne
  have hpc : IsPreconnected (range f) := isPreconnected_range hf
  have key : ∀ a b : R4, f a < f b → False := by
    intro a b hab
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hab
    obtain ⟨y, hy⟩ := hpc.Icc_subset (mem_range_self a) (mem_range_self b) ⟨h1.le, h2.le⟩
    obtain ⟨q, hq'⟩ := hq y
    exact hr ⟨q, by rw [← hq', hy]⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key _ _ h
  · exact key _ _ h

lemma intG_rat {w : Form 2 X 2} (hw : Kahler w)
    (hrat : ∀ z : Cycle 2 X 2, ∃ a : ℚ, period w z = a) (i j : Fin 4) (hij : i ≠ j) :
    ∃ q : ℚ, ∫ p, G w i j p = q := by
  have hq : ∀ x, ∃ q : ℚ, K w i j (pr x) = q := by
    intro x
    obtain ⟨q, hq⟩ := hrat (torus x i j hij)
    rw [period_torus hw] at hq
    exact ⟨q, by exact_mod_cast hq⟩
  obtain ⟨q0, hq0⟩ := hq 0
  have hconst : ∀ p, K w i j p = q0 := by
    intro p
    rw [← pr_rep p]
    have := rat_const ((K_cont hw i j).comp continuous_pr) hq (rep p)
    simp only [Function.comp] at this
    rw [this, hq0]
  refine ⟨q0, ?_⟩
  rw [← intK hw i j]
  simp only [hconst, integral_const, smul_eq_mul, Measure.real, volX]
  simp

-- algebra

lemma lin1 (p q : ℚ) {α : ℝ} (hα : Irrational α) (h : (p:ℝ) + q * α = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply hα
    refine ⟨-p / q, ?_⟩
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    linarith

lemma irr6 : Irrational (s2 * s3) := by
  have h6 : s2 * s3 = √((6:ℕ):ℝ) := by
    rw [s2, s3, ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h6]
  apply irrational_sqrt_natCast_iff.mpr
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

lemma no6 (x y : ℚ) (h : x ^ 2 = 6 * y ^ 2) : y = 0 := by
  by_contra hy
  apply irr6
  refine ⟨|x / y|, ?_⟩
  have h6 : s2 * s3 = √6 := by rw [s2, s3, ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h6]
  have hy' : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  have : ((x / y : ℚ) : ℝ) ^ 2 = 6 := by
    push_cast
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy')]
    exact_mod_cast h
  rw [← this, Real.sqrt_sq_eq_abs]; push_cast; rfl

lemma indep (a b c d : ℚ) (h : (a:ℝ) + b * s2 + c * s3 + d * (s2 * s3) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs2 : Irrational s2 := irrational_sqrt_two
  have hs3 : Irrational s3 := by simpa [s3] using Nat.prime_three.irrational_sqrt
  have T1 : ((a^2 + 2*b^2 - 3*c^2 - 6*d^2 : ℚ) : ℝ) + ((2*a*b - 6*c*d : ℚ) : ℝ) * s2 = 0 := by
    push_cast
    linear_combination ((a:ℝ) + b*s2 - c*s3 - d*s2*s3) * h + (-(b:ℝ)^2 + 3*(d:ℝ)^2) * s2sq +
      ((c:ℝ)^2 + (d:ℝ)^2*s2^2 + 2*c*d*s2) * s3sq
  have T2 : ((a^2 + 3*c^2 - 2*b^2 - 6*d^2 : ℚ) : ℝ) + ((2*a*c - 4*b*d : ℚ) : ℝ) * s3 = 0 := by
    push_cast
    linear_combination ((a:ℝ) + c*s3 - b*s2 - d*s2*s3) * h + ((b:ℝ)^2 + (d:ℝ)^2*s3^2 + 2*b*d*s3) * s2sq +
      (-(c:ℝ)^2 + 2*(d:ℝ)^2) * s3sq
  have P1 := (lin1 _ _ hs2 T1).1
  have P2 := (lin1 _ _ hs3 T2).1
  have hc : c = 0 := no6 (2*b) c (by linear_combination P1 - P2)
  subst hc
  have hb : b = 0 := by nlinarith
  subst hb
  have hd : d = 0 := no6 a d (by linear_combination P1)
  subst hd
  have ha : a = 0 := by nlinarith
  exact ⟨ha, rfl, rfl, rfl⟩

lemma slot (om : E 2 [⋀^Fin 2]→L[ℝ] ℂ) (u v v' : E 2) (a b : ℝ) :
    om ![u, a • v + b • v'] = a • om ![u, v] + b • om ![u, v'] := by
  have key : ∀ x : E 2, (![u, x] : Fin 2 → E 2) = Function.update ![u, 0] 1 x := by
    intro x; funext l; fin_cases l <;> simp
  rw [key, key v, key v', om.map_update_add, om.map_update_smul, om.map_update_smul]

lemma antisym (om : E 2 [⋀^Fin 2]→L[ℝ] ℂ) (x y : E 2) : om ![x, y] = -om ![y, x] := by
  have := om.toAlternatingMap.map_swap ![y, x] (i := 0) (j := 1) (by decide)
  have h2 : (![y, x] ∘ Equiv.swap 0 1 : Fin 2 → E 2) = ![x, y] := by
    funext l; fin_cases l <;> simp
  rw [h2] at this
  exact this

lemma Wv2 : Wv 2 = (1:ℝ) • (Complex.I • u1) + (s2 * s3) • (Complex.I • u2) := by
  funext l; fin_cases l <;> simp [Wv, u1, u2, Complex.real_smul] <;> ring
lemma Wv3 : Wv 3 = s3 • (Complex.I • u1) + s2 • (Complex.I • u2) := by
  funext l; fin_cases l <;> simp [Wv, u1, u2, Complex.real_smul] <;> ring

theorem clause2 (w : Form 2 X 2) (hw : Kahler w) :
    ∃ z : Cycle 2 X 2, ∀ a : ℚ, period w z ≠ a := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨q02, h02⟩ := intG_rat hw hcon 0 2 (by decide)
  obtain ⟨q03, h03⟩ := intG_rat hw hcon 0 3 (by decide)
  obtain ⟨q12, h12⟩ := intG_rat hw hcon 1 2 (by decide)
  obtain ⟨q13, h13⟩ := intG_rat hw hcon 1 3 (by decide)
  let B := fun p => (Ω w p ![u1, Complex.I • u1]).re
  let Ee := fun p => (Ω w p ![u1, Complex.I • u2]).re
  let Dd := fun p => (Ω w p ![u2, Complex.I • u2]).re
  have hB : Continuous B := Ω_eval_cont hw.1 _
  have hE : Continuous Ee := Ω_eval_cont hw.1 _
  have hD : Continuous Dd := Ω_eval_cont hw.1 _
  have swapE : ∀ p, (Ω w p ![u2, Complex.I • u1]).re = Ee p := by
    intro p
    have hJ := fun v => ((Ω_kahler hw p).1 v).2
    have e1 : Ω w p ![u2, Complex.I • u1] = - Ω w p ![Complex.I • u1, u2] := antisym _ _ _
    have e2 : Ω w p ![Complex.I • u1, u2] = Ω w p ![-u1, Complex.I • u2] := by
      rw [← hJ ![Complex.I • u1, u2]]; congr 1; funext l; fin_cases l <;> simp [smul_smul]
    have e3 : Ω w p ![-u1, Complex.I • u2] = - Ω w p ![Complex.I • u2, -u1] := antisym _ _ _
    have e4 : Ω w p ![Complex.I • u2, -u1] = - Ω w p ![Complex.I • u2, u1] := by
      have := slot (Ω w p) (Complex.I • u2) u1 u1 (-1) 0
      simp only [neg_one_smul, zero_smul, add_zero] at this
      rw [this]
    have e5 : Ω w p ![Complex.I • u2, u1] = - Ω w p ![u1, Complex.I • u2] := antisym _ _ _
    rw [e1, e2, e3, e4, e5]; simp [Ee]
  have p02 : ∀ p, G w 0 2 p = B p + (s2*s3) * Ee p := by
    intro p; simp only [G, B, Ee]
    rw [Wv2, slot]; simp [Wv, Complex.smul_re]
  have p03 : ∀ p, G w 0 3 p = s3 * B p + s2 * Ee p := by
    intro p; simp only [G, B, Ee]
    rw [Wv3, slot]; simp [Wv, Complex.smul_re]
  have p12 : ∀ p, G w 1 2 p = Ee p + (s2*s3) * Dd p := by
    intro p; simp only [G, Dd]
    rw [show Wv 1 = u2 from rfl, Wv2, slot, Complex.add_re, Complex.smul_re, Complex.smul_re, swapE]
    ring
  have p13 : ∀ p, G w 1 3 p = s3 * Ee p + s2 * Dd p := by
    intro p; simp only [G, Dd]
    rw [show Wv 1 = u2 from rfl, Wv3, slot, Complex.add_re, Complex.smul_re, Complex.smul_re, swapE]
    rfl
  have iB := intX hB
  have iE := intX hE
  have iD := intX hD
  have i02 : (q02:ℝ) = (∫ p, B p) + (s2*s3) * ∫ p, Ee p := by
    rw [← h02, funext p02, integral_add iB (iE.const_mul _), integral_const_mul]
  have i03 : (q03:ℝ) = s3 * (∫ p, B p) + s2 * ∫ p, Ee p := by
    rw [← h03, funext p03, integral_add (iB.const_mul _) (iE.const_mul _), integral_const_mul,
      integral_const_mul]
  have i12 : (q12:ℝ) = (∫ p, Ee p) + (s2*s3) * ∫ p, Dd p := by
    rw [← h12, funext p12, integral_add iE (iD.const_mul _), integral_const_mul]
  have i13 : (q13:ℝ) = s3 * (∫ p, Ee p) + s2 * ∫ p, Dd p := by
    rw [← h13, funext p13, integral_add (iE.const_mul _) (iD.const_mul _), integral_const_mul,
      integral_const_mul]
  have hcons : ((-q03 : ℚ) : ℝ) + (q12 : ℝ) * s2 + (q02 : ℝ) * s3 + ((-q13 : ℚ) : ℝ) * (s2 * s3) = 0 := by
    push_cast; rw [i02, i03, i12, i13]; ring
  obtain ⟨h3, -, h2, -⟩ := indep _ _ _ _ hcons
  have hq02 : q02 = 0 := h2
  have hq03 : q03 = 0 := by simpa using h3
  rw [hq02] at i02; rw [hq03] at i03
  push_cast at i02 i03
  have hpos : 0 < ∫ p, B p := by
    have hBp : ∀ p, 0 < B p := fun p => (Ω_kahler hw p).2 u1 (by
      intro h; have := congrFun h 0; simp [u1] at this)
    rw [integral_pos_iff_support_of_nonneg (fun p => (hBp p).le) iB]
    have : Function.support B = univ := eq_univ_of_forall (fun p => (hBp p).ne')
    rw [this, volX]; norm_num
  have : s2 * (∫ p, B p) * (s3 * s3 - 1) = 0 := by linear_combination (-(s2*s3)) * i03 + s2 * i02
  rw [s3sq] at this
  have := s2pos
  nlinarith

-- a Kähler form

noncomputable def ω0 : E 2 [⋀^Fin 2]→L[ℝ] ℂ where
  toFun v := ((∑ k : Fin 2, ((v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re) : ℝ) : ℂ)
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp [Fin.sum_univ_two] <;> ring
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [Fin.sum_univ_two, Complex.real_smul] <;> ring
  cont := by fun_prop
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two] <;> ring

lemma ω0_apply (v : Fin 2 → E 2) :
    ω0 v = ((∑ k : Fin 2, ((v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re) : ℝ) : ℂ) := rfl

theorem kahler0 : Kahler (n := 2) (X := X) (fun _ _ => ω0) := by
  refine ⟨fun c => ⟨contDiffOn_const, fun x hx => ⟨?_, fun d hd v => ?_⟩⟩, fun c x hx => ⟨fun v => ⟨?_, ?_⟩, fun v hv => ?_⟩⟩
  · ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · rw [trans_fderiv c.val d.val c.property d.property x hd]
    rfl
  · simp [ω0_apply]
  · simp [ω0_apply, Fin.sum_univ_two]; ring
  · simp only [ω0_apply, Fin.sum_univ_two, Complex.ofReal_re]
    simp
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc; push_neg at hc; apply hv; funext l; fin_cases l <;> simp [hc]
    rcases h with h | h
    · have := Complex.normSq_pos.2 h
      rw [Complex.normSq_apply] at this
      nlinarith [Complex.normSq_nonneg (v 1), Complex.normSq_apply (v 1)]
    · have := Complex.normSq_pos.2 h
      rw [Complex.normSq_apply] at this
      nlinarith [Complex.normSq_nonneg (v 0), Complex.normSq_apply (v 0)]

-- polarizable in degree 5

lemma zero5 (f : E 2 [⋀^Fin 5]→L[ℝ] ℂ) (v : Fin 5 → E 2) : f v = 0 := by
  have hnot : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [finrank_E2] at this
    simp at this
  exact f.toAlternatingMap.map_linearDependent v hnot

theorem polar : Polarizable 2 X 5 := by
  refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  intro B p w _
  have hp : ∀ t : Cycle 2 X 5, period w t = 0 := by
    intro t; simp [period, zero5]
  refine ⟨fun _ _ _ _ => by simp [B], fun ⟨t, ht⟩ => absurd (hp t) ht⟩

end OMA.P_mo_394442

theorem OMA.solution : type_of% @OMA.S_mo_394442.main :=
  ⟨2, OMA.P_mo_394442.X, inferInstance, inferInstance, inferInstance, OMA.P_mo_394442.chartedX,
    OMA.P_mo_394442.manX, ⟨_, OMA.P_mo_394442.kahler0⟩, OMA.P_mo_394442.clause2, 5,
    OMA.P_mo_394442.polar⟩
