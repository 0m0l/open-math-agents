import OMAStatements.S_mo_314849

namespace OMA.S_mo_314849
open MeasureTheory Filter Topology
noncomputable section

private lemma pairInt {f φ : Field} (hf : Continuous f) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun z => f z * φ z) :=
  (hf.mul hφ).integrable_of_hasCompactSupport (hc.mul_left (f := f))

private lemma dc {f : Field} (hf : ContDiff ℝ 1 f) (i : Fin 3) : Continuous (D i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma ibp {f φ : Field} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (i : Fin 3) :
    (∫ z, f z * D i φ z) = -(∫ z, D i f z * φ z) := by
  have hs : HasCompactSupport (D i φ) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L (Pi.single i 1)) rfl
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := φ) (v := Pi.single i 1)
    (pairInt (dc hf i) hφ.continuous hc) (pairInt hf.continuous (dc hφ i) hs)
    (pairInt hf.continuous hφ.continuous hc)
    (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hφ.differentiable one_ne_zero z)

private lemma conserve (n : ℕ) {a b c : Field} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hc : ContDiff ℝ 1 c) (h : ∀ z, D 0 a z + D 1 b z + D 2 c z = 0) :
    Balance a b c ∧ Projects n a b c := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro t _ ψ _
    simp [h]
  intro φ ⟨hp, hs, _⟩
  have ia := pairInt (dc ha 0) hp.continuous hs
  have ib := pairInt (dc hb 1) hp.continuous hs
  have ic := pairInt (dc hc 2) hp.continuous hs
  have iab : Integrable (fun z => D 0 a z * φ z + D 1 b z * φ z) := ia.add ib
  rw [ibp ha hp hs, ibp hb hp hs, ibp hc hp hs, ← neg_add, ← neg_add,
    ← integral_add ia ib, ← integral_add iab ic]
  simp only [← add_mul, h, zero_mul, integral_zero, neg_zero]

private lemma coord (i : Fin 3) (z : Space) :
    fderiv ℝ (fun x : Space => x i) z = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply i z).fderiv


private abbrev C (f : Field) := ContDiff ℝ 1 f

private structure Block (s l r h d : Field) : Prop where
  cs : C s
  cl : C l
  cr : C r
  ch : C h
  cd : C d
  sx : ∀ z, D 1 s z = 0
  sy : ∀ z, D 2 s z = 0
  lx : ∀ z, D 1 l z = 0
  ly : ∀ z, D 2 l z = 0
  rx : ∀ z, D 1 r z = 0
  ry : ∀ z, D 2 r z = 0
  lt' : ∀ z, D 0 l z = s z
  rt : ∀ z, D 0 r z = l z
  hx : ∀ z, D 1 h z = 0
  hy : ∀ z, D 2 h z = d z
  eq : ∀ z, D 0 h z + d z - D 2 d z = 0

set_option maxHeartbeats 1200000 in
private lemma singleBlock (a b ω : Seq) (hw : ∀ j, 1 ≤ ω j) (j : ℕ) :
    Block (shear b ω j) (prim b ω j) (twice b ω j) (heat a j) (slope a j) := by
  have hn : ω j ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hw j))
  unfold shear prim twice heat slope
  constructor
  all_goals try unfold C; fun_prop
  all_goals
    intro z
    unfold D
    simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub,
      coord, Pi.single_apply] <;> field_simp <;> ring

private lemma dplus {f g : Field} (hf : C f) (hg : C g) (i : Fin 3) (z : Space) :
    D i (f + g) z = D i f z + D i g z := by
  unfold D
  rw [fderiv_add (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
  rfl

private lemma blocks (a b ω : Seq) (hw : ∀ j, 1 ≤ ω j) (n : ℕ) :
    Block (part n (shear b ω)) (part n (prim b ω)) (part n (twice b ω))
      (part n (heat a)) (part n (slope a)) := by
  induction n with
  | zero =>
    simp only [part, Finset.range_zero, Finset.sum_empty]
    constructor <;> first | (exact contDiff_const) | (intro z; simp [D])
  | succ n ih =>
    have q := singleBlock a b ω hw n
    simp only [part, Finset.sum_range_succ] at ih ⊢
    refine ⟨ih.cs.add q.cs, ih.cl.add q.cl, ih.cr.add q.cr, ih.ch.add q.ch,
      ih.cd.add q.cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro z
      simp only [dplus ih.cs q.cs, dplus ih.cl q.cl, dplus ih.cr q.cr, dplus ih.ch q.ch,
        dplus ih.cd q.cd, Pi.add_apply, ih.sx, q.sx, ih.sy, q.sy, ih.lx, q.lx, ih.ly, q.ly,
        ih.rx, q.rx, ih.ry, q.ry, ih.lt', q.lt', ih.rt, q.rt, ih.hx, q.hx, ih.hy, q.hy,
        zero_add]
    linarith only [ih.eq z, q.eq z]

private lemma gradOf {f g : Field} (hf : C f) (i : Fin 3) (he : ∀ z, D i f z = g z) :
    Grad i f g := by
  intro φ h
  rw [ibp hf h.1 h.2.1, funext he]

private lemma combine {A B C E P Q R S U V W X : Prop}
    (a : A) (b : B) (c : C) (e : E) (p : P ∧ U) (q : Q ∧ V) (r : R ∧ W) (s : S ∧ X) :
    (A ∧ B ∧ C ∧ E ∧ P ∧ Q ∧ R ∧ S) ∧ (U ∧ V ∧ W ∧ X) :=
  ⟨⟨a, b, c, e, p.1, q.1, r.1, s.1⟩, p.2, q.2, r.2, s.2⟩

set_option maxHeartbeats 2400000 in
private lemma finiteWeak (n : ℕ) {s l r h d : Space → ℝ} (q : Block s l r h d) :
    Weak (assemble s l r h d) ∧ Galerkin n (assemble s l r h d) := by
  rcases q with ⟨cs, cl, cr, ch, cd, sx, sy, lx, ly, rx, ry, lt', rt, hx, hy, eq⟩
  unfold C at cs cl cr ch cd
  have fs := cs.differentiable one_ne_zero
  have fl := cl.differentiable one_ne_zero
  have fr := cr.differentiable one_ne_zero
  have fh := ch.differentiable one_ne_zero
  have fd := cd.differentiable one_ne_zero
  unfold D at sx sy lx ly rx ry lt' rt hx hy eq
  unfold Weak Galerkin assemble
  simp only [Pi.mul_def, Pi.add_def, Pi.sub_def, Pi.zero_def, Pi.one_def]
  apply combine
  all_goals first | apply gradOf | apply conserve
  all_goals try unfold C
  all_goals try fun_prop
  all_goals
    intro z
    simp (disch := fun_prop (disch := assumption)) [D, fderiv_fun_add, fderiv_fun_mul, fderiv_fun_sub,
      fderiv_fun_pow, coord, Pi.single_apply, sx, sy, lx, ly, rx, ry, lt', rt, hx, hy]
    <;> first | ring1 | linear_combination eq z

private lemma trials (a b ω : Seq) (n : ℕ) :
    Trial n (spectral (part n) a b ω).v ∧ Trial n (spectral (part n) a b ω).p ∧
    Trial n (spectral (part n) a b ω).u := by
  let S := fun t : ℝ => ∑ j ∈ Finset.range n, b j * Real.cos (ω j * t)
  let L := fun t : ℝ => ∑ j ∈ Finset.range n, b j / ω j * Real.sin (ω j * t)
  let R := fun t : ℝ => ∑ j ∈ Finset.range n, b j / ω j ^ 2 * (1 - Real.cos (ω j * t))
  let P := fun (t : ℝ) j => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * t)
  let Q := fun (t : ℝ) j => -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * t))
  have he (t : ℝ) (z : Space) (hz : z 0 = t) :
      part n (heat a) z = ∑ j ∈ Finset.range n,
        (P t j * Real.sin (k j * z 2) + Q t j * Real.cos (k j * z 2)) := by
    rw [part, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [heat, hz, mul_sub, Real.sin_sub, P, Q]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨t, 0, 1 + S t, 0, 0, 0, ?_⟩
    intro z hz
    simp [spectral, assemble, part, shear, Finset.sum_apply, hz, S]
  · intro t
    refine ⟨t^2 + 2*t + R t, -S t, -3*t - L t, 1, P t, Q t, ?_⟩
    intro z hz
    simp only [spectral, assemble, he t z hz]
    simp only [part, Finset.sum_apply, shear, prim, twice, hz, S, L, R]
    ring
  · intro t
    refine ⟨t^2 + 2*t + R t, 1, -3*t - L t, 1, P t, Q t, ?_⟩
    intro z hz
    simp only [spectral, assemble, he t z hz]
    simp only [part, Finset.sum_apply, prim, twice, hz, L, R]
    ring

/-- Pointwise convergence with a continuous majorant on nonnegative times. -/
private structure Track (f : ℕ → Field) (g : Field) : Prop where
  cont : ∀ n, Continuous (f n)
  lim : ∀ z : Space, 0 ≤ z 0 → Tendsto (fun n => f n z) atTop (𝓝 (g z))
  reg : ContinuousOn g {z : Space | 0 ≤ z 0}
  bound : ∃ M : Field, Continuous M ∧ ∀ n (z : Space), 0 ≤ z 0 → |f n z| ≤ M z

private lemma fixed {f : Field} (hf : Continuous f) : Track (fun _ => f) f :=
  ⟨fun _ => hf, fun _ _ => tendsto_const_nhds, hf.continuousOn, fun z => |f z|, hf.abs, fun _ _ _ => le_rfl⟩

private lemma Track.add {f h : ℕ → Field} {g k : Field} (x : Track f g) (y : Track h k) :
    Track (fun n => f n + h n) (g + k) := by
  obtain ⟨M, m, u⟩ := x.bound
  obtain ⟨N, l, v⟩ := y.bound
  exact ⟨fun n => (x.cont n).add (y.cont n), fun z e => (x.lim z e).add (y.lim z e), x.reg.add y.reg,
    M + N, m.add l, fun n z e => (abs_add_le _ _).trans (add_le_add (u n z e) (v n z e))⟩

private lemma Track.sub {f h : ℕ → Field} {g k : Field} (x : Track f g) (y : Track h k) :
    Track (fun n => f n - h n) (g - k) := by
  obtain ⟨M, m, u⟩ := x.bound
  obtain ⟨N, l, v⟩ := y.bound
  refine ⟨fun n => (x.cont n).sub (y.cont n), fun z e => (x.lim z e).sub (y.lim z e), x.reg.sub y.reg,
    M + N, m.add l, fun n z e => ?_⟩
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (u n z e) (by rw [abs_neg]; exact v n z e))

private lemma Track.mul {f h : ℕ → Field} {g k : Field} (x : Track f g) (y : Track h k) :
    Track (fun n => f n * h n) (g * k) := by
  obtain ⟨M, m, u⟩ := x.bound
  obtain ⟨N, l, v⟩ := y.bound
  refine ⟨fun n => (x.cont n).mul (y.cont n), fun z e => (x.lim z e).mul (y.lim z e), x.reg.mul y.reg,
    M * N, m.mul l, fun n z e => ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (u n z e) (v n z e) (abs_nonneg _) ((abs_nonneg _).trans (u n z e))


private lemma Track.test {f : ℕ → Field} {g ψ : Field} (x : Track f g)
    (h : Continuous ψ) (hc : HasCompactSupport ψ) (hs : ∀ z : Space, ψ z ≠ 0 → 0 ≤ z 0) :
    Tendsto (fun n => ∫ z, f n z * ψ z) atTop (𝓝 (∫ z, g z * ψ z)) := by
  obtain ⟨M, m, u⟩ := x.bound
  apply tendsto_integral_of_dominated_convergence (fun z => M z * |ψ z|)
    (fun n => ((x.cont n).mul h).aestronglyMeasurable)
    (pairInt m h.abs (hc.comp_left (g := abs) abs_zero))
  · intro n
    filter_upwards with z
    by_cases e : ψ z = 0
    · simp [e]
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right (u n z (hs z e)) (abs_nonneg _)
  · filter_upwards with z
    by_cases e : ψ z = 0
    · simp [e]
    exact (x.lim z (hs z e)).mul tendsto_const_nhds

private lemma Track.pass {f : ℕ → Field} {g : Field} (x : Track f g) : Pass f g := by
  refine ⟨x.lim, x.reg, fun φ h i => x.test (dc h.1 i)
    ((h.2.1.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L (Pi.single i 1)) rfl) ?_⟩
  intro z hz
  by_contra e
  have hz' : z ∉ tsupport φ := fun w => e (h.2.2 z w).le
  exact hz (by simp [D, fderiv_of_notMem_tsupport ℝ hz'])

private lemma gradLimit {f h : ℕ → Field} {g k : Field} (x : Track f g) (y : Track h k)
    (i : Fin 3) (p : ∀ n, Grad i (f n) (h n)) : Grad i g k := by
  intro φ e
  have t := x.pass.2.2 φ e i
  simp only [p _ φ e] at t
  exact tendsto_nhds_unique t (y.test e.1.continuous e.2.1 (fun z hz =>
    (e.2.2 z (Classical.byContradiction fun w => hz (image_eq_zero_of_notMem_tsupport w))).le)).neg

private lemma balanceLimit {a b c : ℕ → Field} {A B E : Field}
    (x : Track a A) (y : Track b B) (w : Track c E)
    (p : ∀ n, Balance (a n) (b n) (c n)) : Balance A B E := by
  intro φ e
  have t := ((x.pass.2.2 φ e 0).add (y.pass.2.2 φ e 1)).add (w.pass.2.2 φ e 2)
  simp only [p _ φ e] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

private lemma series {m : Modes} {w : Seq} (hm : ∀ j, Continuous (m j))
    (hw : Summable w) (h : ∀ j (z : Space), 0 ≤ z 0 → |m j z| ≤ w j) :
    Track (fun n => part n m) (full m) := by
  refine ⟨?_, ?_, ?_, fun _ => ∑' j, w j, continuous_const, ?_⟩
  · intro n
    change Continuous (fun z => part n m z)
    simp only [part, Finset.sum_apply]
    exact continuous_finsetSum _ (fun j _ => hm j)
  · intro z e
    simp only [part, Finset.sum_apply, full]
    exact (Summable.of_norm_bounded hw (fun j => by rw [Real.norm_eq_abs]; exact h j z e)).hasSum.tendsto_sum_nat
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_tsum (f := fun j (z : {z : Space | 0 ≤ z 0}) => m j z)
      (fun j => (hm j).comp continuous_subtype_val) hw
      (fun j z => by rw [Real.norm_eq_abs]; exact h j z z.property)
  · intro n z e
    rw [part, Finset.sum_apply, ← Real.norm_eq_abs]
    exact (norm_sum_le_of_le _ (fun j _ => by rw [Real.norm_eq_abs]; exact h j z e)).trans
      (hw.sum_le_tsum _ (fun j _ => (abs_nonneg _).trans (h j z e)))

private lemma damp (x t y : ℝ) (ht : |t| ≤ 1) (hy : |y| ≤ 1) : |x * t * y| ≤ |x| := by
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hy).trans
    (mul_le_of_le_one_right (abs_nonneg _) ht)

private lemma heatTrack (a : Seq) (ha : Summable (fun j => |a j| * k j)) :
    Track (fun n => part n (heat a)) (full (heat a)) ∧
    Track (fun n => part n (slope a)) (full (slope a)) := by
  have hk (j : ℕ) : 1 ≤ k j := by unfold k; simp
  have ex (j : ℕ) (z : Space) (e : 0 ≤ z 0) : |Real.exp (-(k j)^2 * z 0)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) e
  constructor
  · apply series (fun j => by unfold heat; fun_prop) ha
    intro j z e
    exact (damp (a j) _ _ (ex j z e) (Real.abs_sin_le_one (k j * (z 2 - z 0)))).trans
      (le_mul_of_one_le_right (abs_nonneg _) (hk j))
  · apply series (fun j => by unfold slope; fun_prop) ha
    intro j z e
    have h0 := zero_le_one.trans (hk j)
    rw [slope, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (damp _ _ _ (ex j z e) (Real.abs_cos_le_one _)) h0

private lemma shearTrack (b ω : Seq) (hb : Summable (fun j => |b j|)) (hw : ∀ j, 1 ≤ ω j) :
    Track (fun n => part n (shear b ω)) (full (shear b ω)) ∧
    Track (fun n => part n (prim b ω)) (full (prim b ω)) ∧
    Track (fun n => part n (twice b ω)) (full (twice b ω)) := by
  refine ⟨series (fun j => by unfold shear; fun_prop) hb ?_,
    series (fun j => by unfold prim; fun_prop) hb ?_,
    series (fun j => by unfold twice; fun_prop) (hb.mul_right 2) ?_⟩
  · intro j z _
    rw [shear, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · intro j z _
    rw [prim, abs_mul, abs_div, abs_of_nonneg (zero_le_one.trans (hw j))]
    exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (zero_le_one.trans (hw j)))
      (Real.abs_sin_le_one _)).trans (div_le_self (abs_nonneg _) (hw j))
  · intro j z _
    rw [twice, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (ω j))]
    apply mul_le_mul (div_le_self (abs_nonneg _) (one_le_pow₀ (hw j))) _ (abs_nonneg _) (abs_nonneg _)
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_neg]
    linarith [Real.abs_cos_le_one (ω j * z 0)]


private lemma weakLimit {F : ℕ → Flow} {L : Flow} (hf : ∀ n, Weak (F n))
    (v : Track (fun n => (F n).v) L.v) (p : Track (fun n => (F n).p) L.p)
    (u : Track (fun n => (F n).u) L.u) (c : Track (fun n => (F n).c) L.c)
    (g : Track (fun n => (F n).g) L.g) : Weak L := by
  have o := fixed (f := (0 : Field)) continuous_const
  have i := fixed (f := (1 : Field)) continuous_const
  exact ⟨gradLimit v o 1 (fun n => (hf n).1),
    gradLimit v c 2 (fun n => (hf n).2.1),
    gradLimit u i 1 (fun n => (hf n).2.2.1),
    gradLimit u g 2 (fun n => (hf n).2.2.2.1),
    balanceLimit o v i (fun n => (hf n).2.2.2.2.1),
    balanceLimit o ((v.mul v).add (p.sub u)) (v.sub c) (fun n => (hf n).2.2.2.2.2.1),
    balanceLimit o v (i.add (p.sub u)) (fun n => (hf n).2.2.2.2.2.2.1),
    balanceLimit u ((v.mul u).sub i) (u.sub g) (fun n => (hf n).2.2.2.2.2.2.2)⟩

end
end OMA.S_mo_314849

open OMA.S_mo_314849

theorem OMA.solution : type_of% @OMA.S_mo_314849.main := by
  intro a b ω ha hb hw
  let F := fun n => spectral (part n) a b ω
  let L := spectral full a b ω
  have hfg (n : ℕ) : Weak (F n) ∧ Galerkin n (F n) := finiteWeak n (blocks a b ω hw n)
  have hf (n : ℕ) := (hfg n).1
  obtain ⟨s, l, r⟩ := shearTrack b ω hb hw
  obtain ⟨h, d⟩ := heatTrack a ha
  have t := fixed (f := fun z : Space => z 0) (by fun_prop)
  have x := fixed (f := fun z : Space => z 1) (by fun_prop)
  have y := fixed (f := fun z : Space => z 2) (by fun_prop)
  have m := fixed (f := fun z : Space => z 1 + (z 2 - z 0)^2) (by fun_prop)
  have j := fixed (f := fun z : Space => 2 * z 0) (by fun_prop)
  have e := fixed (f := fun z : Space => 2 * (z 2 - z 0)) (by fun_prop)
  have c : Track (fun n => (F n).c) L.c := (fixed (f := (1 : Field)) continuous_const).add s
  have v : Track (fun n => (F n).v) L.v := t.add (c.mul y)
  have u : Track (fun n => (F n).u) L.u := (((m.sub ((t.add l).mul y)).add j).add r).add h
  have p : Track (fun n => (F n).p) L.p := u.sub (c.mul x)
  have g : Track (fun n => (F n).g) L.g := (e.sub (t.add l)).add d
  have wl := weakLimit hf v p u c g
  refine ⟨F, L, ?_, rfl, ?_, v.pass, u.pass, p.pass, c.pass, g.pass,
    (v.mul v).pass, (v.mul u).pass, wl, ?_, ?_⟩
  · intro n
    obtain ⟨hv, hp, hu⟩ := trials a b ω n
    refine ⟨rfl, hv, hp, hu, (hfg n).2, hf n, ?_⟩
    intro z hz
    simp [F, spectral, assemble, part, Finset.sum_apply, prim, twice, heat, hz]
  · intro z hz
    simp [L, spectral, assemble, full, prim, twice, heat, hz]
  · intro v c p U
    simp only [Momentum, sub_zero]
  · refine ⟨fun U => L.p - L.u + U, sub_add_cancel _ _, ?_, ?_⟩
    · intro U hU
      refine ⟨(p.reg.sub u.reg).add hU, ?_⟩
      unfold Momentum
      rw [add_sub_cancel_right]
      exact ⟨wl.1, wl.2.1, wl.2.2.2.2.1, wl.2.2.2.2.2.1, wl.2.2.2.2.2.2.1⟩
    · intro U V
      funext z
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
