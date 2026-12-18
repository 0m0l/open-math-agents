import OMAStatements.S_mo_157802

namespace OMA.Mo157802Proof

open TopologicalSpace Metric
open OMA.S_mo_157802

private abbrev I := unitInterval
private abbrev K := NonemptyCompacts I
private abbrev Y := attached (id : I → I)

private noncomputable def lo (s : K) : ℝ := infDist (0 : I) (s : Set I)
private noncomputable def hi (s : K) : ℝ := 1 - infDist (1 : I) (s : Set I)

private lemma continuous_lo : Continuous lo :=
  (lipschitz_infDist_set (0 : I)).continuous

private lemma continuous_hi : Continuous hi :=
  continuous_const.sub (lipschitz_infDist_set (1 : I)).continuous

private lemma dist_zero (x : I) : dist (0 : I) x = (x : ℝ) := by
  change |0 - (x : ℝ)| = _
  rw [zero_sub, abs_neg, abs_of_nonneg x.2.1]

private lemma dist_one (x : I) : dist (1 : I) x = 1 - (x : ℝ) := by
  change |1 - (x : ℝ)| = _
  exact abs_of_nonneg (sub_nonneg.mpr x.2.2)

private lemma lo_mem (s : K) : ∃ a ∈ s, (a : ℝ) = lo s := by
  obtain ⟨a, ha, h⟩ := s.isCompact.exists_infDist_eq_dist s.nonempty (0 : I)
  exact ⟨a, ha, (dist_zero a).symm.trans h.symm⟩

private lemma hi_mem (s : K) : ∃ a ∈ s, (a : ℝ) = hi s := by
  obtain ⟨a, ha, h⟩ := s.isCompact.exists_infDist_eq_dist s.nonempty (1 : I)
  refine ⟨a, ha, ?_⟩
  rw [hi, h, dist_one]
  ring

private lemma lo_le {s : K} {x : I} (hx : x ∈ s) : lo s ≤ (x : ℝ) :=
  (infDist_le_dist_of_mem hx).trans_eq (dist_zero x)

private lemma le_hi {s : K} {x : I} (hx : x ∈ s) : (x : ℝ) ≤ hi s := by
  have h := (infDist_le_dist_of_mem (x := (1 : I)) hx).trans_eq (dist_one x)
  dsimp [hi]
  linarith

private lemma lo_bounds (s : K) : lo s ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a, _, ha⟩ := lo_mem s
  rw [← ha]
  exact a.2

private lemma lo_sing (x : I) : lo (sing x) = (x : ℝ) := by
  obtain ⟨a, ha, h⟩ := lo_mem (sing x)
  exact h.symm.trans (congrArg Subtype.val (Set.mem_singleton_iff.mp ha))

private lemma hi_sing (x : I) : hi (sing x) = (x : ℝ) := by
  obtain ⟨a, ha, h⟩ := hi_mem (sing x)
  exact h.symm.trans (congrArg Subtype.val (Set.mem_singleton_iff.mp ha))

private lemma eq_sing_of_extrema {s : K} {x : I}
    (hl : lo s = (x : ℝ)) (hh : hi s = (x : ℝ)) : s = sing x := by
  have he : ∀ a ∈ s, a = x := fun a ha =>
    Subtype.ext (le_antisymm ((le_hi ha).trans_eq hh) (hl.symm.trans_le (lo_le ha)))
  obtain ⟨a, ha⟩ := s.nonempty
  have hx := he a ha ▸ ha
  apply NonemptyCompacts.ext
  ext b
  change b ∈ s ↔ b ∈ ({x} : Set I)
  rw [Set.mem_singleton_iff]
  exact ⟨fun hb => he b hb, fun h => h.symm ▸ hx⟩

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def seam : Y := Quot.mk _ (Sum.inl (sing half))

private noncomputable def chartAux : K ⊕ K → ℂ
  | .inl s => ⟨2 * (lo s + hi s - 1), -2 * (hi s - lo s)⟩
  | .inr s => ⟨2 * (lo s + hi s - 1), 2 * (hi s - lo s)⟩

private noncomputable def chart : Y → ℂ :=
  Quot.lift chartAux (by
    rintro _ _ ⟨x, rfl, rfl⟩
    simp [chartAux, lo_sing, hi_sing])

private lemma continuous_mk_complex {A : Type*} [TopologicalSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

private lemma continuous_chart : Continuous chart := by
  refine continuous_quot_lift _ ?_
  apply continuous_sum_dom.mpr
  have hr : Continuous (fun s => 2 * (lo s + hi s - 1)) :=
    continuous_const.mul ((continuous_lo.add continuous_hi).sub continuous_const)
  have hn : Continuous (fun s => (-2 : ℝ) * (hi s - lo s)) :=
    continuous_const.mul (continuous_hi.sub continuous_lo)
  have hp : Continuous (fun s => (2 : ℝ) * (hi s - lo s)) :=
    continuous_const.mul (continuous_hi.sub continuous_lo)
  exact ⟨continuous_mk_complex hr hn, continuous_mk_complex hr hp⟩

private lemma chart_zero {y : Y} (h : chart y = 0) : y = seam := by
  induction y using Quot.ind with
  | _ a =>
    have hr := congrArg Complex.re h
    have hi' := congrArg Complex.im h
    rcases a with s | s
    · change 2 * (lo s + hi s - 1) = 0 at hr
      change -2 * (hi s - lo s) = 0 at hi'
      have hs : s = sing half := eq_sing_of_extrema (by change lo s = 1 / 2; linarith)
        (by change hi s = 1 / 2; linarith)
      subst s
      rfl
    · change 2 * (lo s + hi s - 1) = 0 at hr
      change 2 * (hi s - lo s) = 0 at hi'
      have hs : s = sing half := eq_sing_of_extrema (by change lo s = 1 / 2; linarith)
        (by change hi s = 1 / 2; linarith)
      subst s
      exact (Quot.sound ⟨half, rfl, rfl⟩).symm

private def segment (a b : I) (h : a ≤ b) : K :=
  ⟨⟨Set.Icc a b, isCompact_Icc⟩, Set.nonempty_Icc.mpr h⟩

private lemma lo_segment {a b : I} (h : a ≤ b) : lo (segment a b h) = (a : ℝ) := by
  obtain ⟨x, hx, he⟩ := lo_mem (segment a b h)
  exact le_antisymm (lo_le (s := segment a b h) (x := a) ⟨le_rfl, h⟩)
    (show (a : ℝ) ≤ lo (segment a b h) from he ▸ hx.1)

private lemma hi_segment {a b : I} (h : a ≤ b) : hi (segment a b h) = (b : ℝ) := by
  obtain ⟨x, hx, he⟩ := hi_mem (segment a b h)
  exact le_antisymm (show hi (segment a b h) ≤ (b : ℝ) from he ▸ hx.2)
    (le_hi (s := segment a b h) (x := b) ⟨h, le_rfl⟩)

private lemma segment_bound {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d) {x : I}
    (hx : x ∈ segment a b hab) :
    ∃ y ∈ (segment c d hcd : Set I), dist x y ≤ max (dist a c) (dist b d) := by
  change a ≤ x ∧ x ≤ b at hx
  by_cases hxc : x < c
  · refine ⟨c, ⟨le_rfl, hcd⟩, le_trans ?_ (le_max_left _ _)⟩
    change |(x : ℝ) - (c : ℝ)| ≤ |(a : ℝ) - (c : ℝ)|
    have h₁ : (a : ℝ) ≤ (x : ℝ) := hx.1
    have h₂ : (x : ℝ) < (c : ℝ) := hxc
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  by_cases hdx : d < x
  · refine ⟨d, ⟨hcd, le_rfl⟩, le_trans ?_ (le_max_right _ _)⟩
    change |(x : ℝ) - (d : ℝ)| ≤ |(b : ℝ) - (d : ℝ)|
    have h₁ : (x : ℝ) ≤ (b : ℝ) := hx.2
    have h₂ : (d : ℝ) < (x : ℝ) := hdx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  exact ⟨x, ⟨le_of_not_gt hxc, le_of_not_gt hdx⟩, by simp⟩

private lemma continuous_segment {A : Type*} [MetricSpace A] {a b : A → I}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ p, a p ≤ b p) :
    Continuous (fun p => segment (a p) (b p) (h p)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δa, hδa, Ha⟩ := Metric.continuous_iff.mp ha p ε hε
  obtain ⟨δb, hδb, Hb⟩ := Metric.continuous_iff.mp hb p ε hε
  refine ⟨min δa δb, lt_min hδa hδb, fun q hq => ?_⟩
  have h₁ := Ha q (hq.trans_le (min_le_left _ _))
  have h₂ := Hb q (hq.trans_le (min_le_right _ _))
  rw [NonemptyCompacts.dist_eq]
  refine (hausdorffDist_le_of_mem_dist (le_trans dist_nonneg (le_max_left _ _)) ?_ ?_).trans_lt
    (max_lt h₁ h₂)
  · exact fun _ hx => segment_bound (h q) (h p) hx
  · intro x hx
    simpa only [dist_comm (a p) (a q), dist_comm (b p) (b q)] using
      segment_bound (h p) (h q) (x := x) hx

private noncomputable def edge (p : I × I) (e : ℝ) (he : |e| ≤ 1) : I :=
  ⟨1 / 4 + (p.1 : ℝ) / 2 + e * |(p.2 : ℝ) - 1 / 2| / 2, by
    have hp : |(p.2 : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr
      ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
    have hh := abs_le.mp he
    have hz := abs_nonneg ((p.2 : ℝ) - 1 / 2)
    have h₁ := mul_le_mul_of_nonneg_right hh.1 hz
    have h₂ := mul_le_mul_of_nonneg_right hh.2 hz
    exact ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩

private noncomputable def block (p : I × I) : K :=
  segment (edge p (-1) (by norm_num)) (edge p 1 (by norm_num))
    (show (edge p (-1) (by norm_num) : ℝ) ≤ (edge p 1 (by norm_num) : ℝ) from by
      dsimp [edge]
      linarith [abs_nonneg ((p.2 : ℝ) - 1 / 2)])

private lemma continuous_block : Continuous block := by
  apply continuous_segment
  all_goals
    apply Continuous.subtype_mk
    change Continuous (fun p : I × I => 1 / 4 + (p.1 : ℝ) / 2 + _ * |(p.2 : ℝ) - 1 / 2| / 2)
    fun_prop

private noncomputable def sheet (p : I × I) : Y :=
  if (p.2 : ℝ) ≤ 1 / 2 then Quot.mk _ (Sum.inl (block p))
  else Quot.mk _ (Sum.inr (block p))

private lemma continuous_sheet : Continuous sheet := by
  have hc : Continuous (fun p : I × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  refine continuous_if_le hc continuous_const
    (continuous_quot_mk.comp (continuous_inl.comp continuous_block)).continuousOn
    (continuous_quot_mk.comp (continuous_inr.comp continuous_block)).continuousOn ?_
  intro p hp
  have he : edge p (-1) (by norm_num) = edge p 1 (by norm_num) := by
    apply Subtype.ext
    dsimp [edge]
    rw [show (p.2 : ℝ) = 1 / 2 from hp]
    norm_num
  have hb : block p = sing (edge p 1 (by norm_num)) :=
    eq_sing_of_extrema (by rw [block, lo_segment, he]) (by rw [block, hi_segment])
  exact Quot.sound ⟨_, congrArg Sum.inl hb, congrArg Sum.inr hb⟩

private noncomputable def square (p : I × I) : ℂ := ⟨2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1⟩

private lemma chart_sheet (p : I × I) : chart (sheet p) = square p := by
  by_cases ht : (p.2 : ℝ) ≤ 1 / 2
  · simp only [sheet, if_pos ht, chart, chartAux, block, lo_segment, hi_segment]
    apply Complex.ext <;> dsimp [edge, square] <;> rw [abs_of_nonpos (sub_nonpos.mpr ht)] <;> ring
  · simp only [sheet, if_neg ht, chart, chartAux, block, lo_segment, hi_segment]
    apply Complex.ext <;> dsimp [edge, square] <;> rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht))] <;> ring

private noncomputable def scale (r x : I) : I :=
  ⟨(r : ℝ) * (x : ℝ), mul_nonneg r.2.1 x.2.1, mul_le_one₀ r.2.2 x.2.1 x.2.2⟩

private lemma log_lift (F : I × I → ℂ) (hF : Continuous F) (hn : ∀ p, F p ≠ 0) :
    ∃ G : I × I → ℂ, Continuous G ∧ ∀ p, Complex.exp (G p) = F p := by
  let H : C(I × (I × I), {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F (scale p.1 p.2.1, scale p.1 p.2.2), hn _⟩,
      (hF.comp (by
        apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop)).subtype_mk _⟩
  let g : C(I × I, ℂ) := ⟨fun _ => Complex.log (F (0, 0)), continuous_const⟩
  have h₀ (p : I × I) :
      (⟨Complex.exp (g p), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = H (0, p) := by
    apply Subtype.ext
    have hz (x : I) : scale 0 x = 0 := Subtype.ext (by change 0 * (x : ℝ) = 0; simp)
    change Complex.exp (Complex.log (F (0, 0))) = F (scale 0 p.1, scale 0 p.2)
    rw [hz, hz, Complex.exp_log (hn _)]
  let L := Complex.isCoveringMap_exp.liftHomotopy H g (fun p => (h₀ p).symm)
  refine ⟨fun p => L (1, p), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro p
  have h := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H g (fun p => (h₀ p).symm)) (1, p))
  change Complex.exp (L (1, p)) = F (scale 1 p.1, scale 1 p.2) at h
  have ho (x : I) : scale 1 x = x := Subtype.ext (by change 1 * (x : ℝ) = (x : ℝ); simp)
  rwa [ho, ho] at h

private noncomputable def angle (t : I) : ℂ :=
  (t : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)

private lemma continuous_angle : Continuous angle := by unfold angle; fun_prop

private lemma circle_norm (t : I) : ‖Complex.exp (angle t)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [angle, Complex.mul_re, Complex.mul_im]

private noncomputable def rim (t : I) : I × I := by
  let z := Complex.exp (angle t)
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans (circle_norm t).le)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans (circle_norm t).le)
  exact (⟨(1 + z.re) / 2, by linarith [hr.1], by linarith [hr.2]⟩,
    ⟨(1 + z.im) / 2, by linarith [hi.1], by linarith [hi.2]⟩)

private lemma continuous_rim : Continuous rim := by
  apply Continuous.prodMk <;> apply Continuous.subtype_mk
  · exact (continuous_const.add (Complex.continuous_re.comp continuous_angle.cexp)).div_const _
  · exact (continuous_const.add (Complex.continuous_im.comp continuous_angle.cexp)).div_const _

private lemma square_rim (t : I) : square (rim t) = Complex.exp (angle t) := by
  apply Complex.ext <;> dsimp [square, rim] <;> ring

private lemma angle_zero : angle 0 = 0 := by simp [angle]
private lemma angle_one : angle 1 = 2 * (Real.pi : ℂ) * Complex.I := by simp [angle]

private lemma rim_loop : rim 1 = rim 0 := by
  have h : Complex.exp (angle 1) = Complex.exp (angle 0) := by
    rw [angle_one, angle_zero, Complex.exp_zero, Complex.exp_two_pi_mul_I]
  apply Prod.ext <;> apply Subtype.ext <;> dsimp [rim] <;> rw [h]

private lemma zero_of_close (F : I × I → ℂ) (hF : Continuous F)
    (hc : ∀ p, ‖F p - square p‖ < 1) : ∃ p, F p = 0 := by
  by_contra! hn
  obtain ⟨G, hG, he⟩ := log_lift F hF hn
  let D : I → ℂ := fun t => G (rim t) - angle t
  have hD : Continuous D := (hG.comp continuous_rim).sub continuous_angle
  have hslit (t : I) : Complex.exp (D t) ∈ Complex.slitPlane := by
    have hnorm : ‖Complex.exp (D t) - 1‖ < 1 := by
      change ‖Complex.exp (G (rim t) - angle t) - 1‖ < 1
      rw [Complex.exp_sub, he]
      calc
        _ = ‖(F (rim t) - Complex.exp (angle t)) / Complex.exp (angle t)‖ := by
          rw [sub_div, div_self (Complex.exp_ne_zero _)]
        _ < 1 := by rw [norm_div, circle_norm, div_one, ← square_rim]; exact hc (rim t)
    have hr := (Complex.abs_re_le_norm (Complex.exp (D t) - 1)).trans_lt hnorm
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hr
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hr.1]))
  let B : I → ℂ := fun t => Complex.log (Complex.exp (D t))
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (f := fun u : I => Complex.exp (D u)) (x := t)
      (continuousAt_clog (hslit t)) hD.cexp.continuousAt
  have hEB (t : I) : Complex.exp (B t) = Complex.exp (D t) :=
    Complex.exp_log (Complex.exp_ne_zero _)
  let c := D 0 - B 0
  have hc' : Complex.exp c = 1 := by
    rw [Complex.exp_sub, hEB, div_self (Complex.exp_ne_zero _)]
  have heq : D = fun t => B t + c :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hD (hB.add continuous_const)
      (funext fun t => Subtype.ext (by
        change Complex.exp (D t) = Complex.exp (B t + c)
        rw [Complex.exp_add, hc', mul_one, hEB])) 0 (by dsimp [c]; ring)
  have hd : Complex.exp (D 1) = Complex.exp (D 0) := by
    change Complex.exp (G (rim 1) - angle 1) = Complex.exp (G (rim 0) - angle 0)
    rw [Complex.exp_sub, Complex.exp_sub, rim_loop, angle_one, angle_zero,
      Complex.exp_two_pi_mul_I, Complex.exp_zero]
  have hb : B 1 = B 0 := congrArg Complex.log hd
  have hh : D 1 = D 0 := by rw [heq]; exact congrArg (· + c) hb
  change G (rim 1) - angle 1 = G (rim 0) - angle 0 at hh
  rw [rim_loop, angle_one, angle_zero] at hh
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hh' : 2 * (Real.pi : ℂ) * Complex.I = 0 := by linear_combination -hh
  exact hne hh'

private noncomputable def push (δ x : ℝ) : ℝ := min (x + δ) 1

private lemma continuous_push (δ : ℝ) : Continuous (push δ) :=
  (continuous_id.add continuous_const).min continuous_const

private lemma push_bounds {δ x : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ push δ x ∧ push δ x ≤ x + δ ∧ δ ≤ push δ x ∧ push δ x ≤ 1 :=
  ⟨le_min (by linarith) hx.2, min_le_left _ _, le_min (by linarith [hx.1]) hd', min_le_right _ _⟩

private noncomputable def shift (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (x : I) : I :=
  ⟨push δ x, x.2.1.trans (push_bounds hd hd' x.2).1, (push_bounds hd hd' x.2).2.2.2⟩

private lemma continuous_shift {δ : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1} :
    Continuous (shift δ hd hd') :=
  ((continuous_push δ).comp continuous_subtype_val).subtype_mk _

private noncomputable def marker (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (s : K) : I :=
  ⟨push δ (lo s) - c * δ, by
    have h := push_bounds hd hd' (lo_bounds s)
    have hcδ := mul_nonneg hc hd
    have hδ := mul_le_of_le_one_left hd (show c ≤ 1 by linarith)
    exact ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩⟩

private lemma continuous_marker {δ c : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1}
    {hc : 0 ≤ c} {hc' : c ≤ 1 / 2} : Continuous (marker δ hd hd' c hc hc') :=
  (((continuous_push δ).comp continuous_lo).sub continuous_const).subtype_mk _

private noncomputable def perturb (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (s : K) : K :=
  ({marker δ hd hd' (1 / 2) (by norm_num) le_rfl s} : K) ⊔
    ({marker δ hd hd' c hc hc' s} : K) ⊔ s.map (shift δ hd hd') continuous_shift

private lemma perturb_mem {δ c : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1} {hc : 0 ≤ c}
    {hc' : c ≤ 1 / 2} {s : K} {x : I} :
    x ∈ perturb δ hd hd' c hc hc' s ↔
      (x = marker δ hd hd' (1 / 2) (by norm_num) le_rfl s ∨
        x = marker δ hd hd' c hc hc' s) ∨ ∃ a ∈ s, shift δ hd hd' a = x :=
  Iff.rfl

private lemma continuous_perturb {δ c : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1}
    {hc : 0 ≤ c} {hc' : c ≤ 1 / 2} : Continuous (perturb δ hd hd' c hc hc') := by
  have hm : Continuous (fun s : K => s.map (shift δ hd hd') continuous_shift) :=
    continuous_shift.nonemptyCompacts_map
  have hs := NonemptyCompacts.isometry_singleton (α := I)
  have hsup := NonemptyCompacts.lipschitz_sup (α := I)
  exact hsup.continuous.comp ((hsup.continuous.comp
    ((hs.continuous.comp continuous_marker).prodMk (hs.continuous.comp continuous_marker))).prodMk hm)

private lemma marker_dist {δ c : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1} {hc : 0 ≤ c}
    {hc' : c ≤ 1 / 2} {s : K} {a : I} (ha : (a : ℝ) = lo s) :
    dist (marker δ hd hd' c hc hc' s) a ≤ δ := by
  change |push δ (lo s) - c * δ - (a : ℝ)| ≤ δ
  rw [ha, abs_le]
  have h := push_bounds hd hd' (lo_bounds s)
  have h₁ := mul_nonneg hc hd
  have h₂ := mul_le_of_le_one_left hd (show c ≤ 1 by linarith)
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

private lemma shift_dist {δ : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1} (a : I) :
    dist (shift δ hd hd' a) a ≤ δ := by
  change |push δ (a : ℝ) - (a : ℝ)| ≤ δ
  rw [abs_of_nonneg (sub_nonneg.mpr (push_bounds hd hd' a.2).1)]
  linarith [(push_bounds hd hd' a.2).2.1]

private lemma perturb_dist {δ c : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1}
    {hc : 0 ≤ c} {hc' : c ≤ 1 / 2} (s : K) : dist (perturb δ hd hd' c hc hc' s) s ≤ δ := by
  rw [NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist hd ?_ ?_
  · intro x hx
    obtain ⟨a, ha, he⟩ := lo_mem s
    rcases perturb_mem.mp hx with (rfl | rfl) | ⟨b, hb, rfl⟩
    · exact ⟨a, ha, marker_dist he⟩
    · exact ⟨a, ha, marker_dist he⟩
    · exact ⟨b, hb, shift_dist b⟩
  · intro a ha
    exact ⟨shift δ hd hd' a, perturb_mem.mpr (Or.inr ⟨a, ha, rfl⟩),
      (dist_comm _ _).trans_le (shift_dist a)⟩

private lemma lo_perturb {δ c : ℝ} {hd : 0 ≤ δ} {hd' : δ ≤ 1}
    {hc : 0 ≤ c} {hc' : c ≤ 1 / 2} (s : K) :
    lo (perturb δ hd hd' c hc hc' s) = push δ (lo s) - δ / 2 := by
  apply le_antisymm
  · have hm : marker δ hd hd' (1 / 2) (by norm_num) le_rfl s ∈
        perturb δ hd hd' c hc hc' s := perturb_mem.mpr (Or.inl (Or.inl rfl))
    have h := lo_le hm
    change lo (perturb δ hd hd' c hc hc' s) ≤ push δ (lo s) - (1 / 2) * δ at h
    linarith
  · obtain ⟨x, hx, he⟩ := lo_mem (perturb δ hd hd' c hc hc' s)
    rw [← he]
    rcases perturb_mem.mp hx with (rfl | rfl) | ⟨a, ha, rfl⟩
    · change _ ≤ push δ (lo s) - (1 / 2) * δ
      linarith
    · change _ ≤ push δ (lo s) - c * δ
      linarith [mul_le_mul_of_nonneg_right hc' hd]
    · change _ ≤ push δ (a : ℝ)
      have hh : push δ (lo s) ≤ push δ (a : ℝ) :=
        min_le_min (add_le_add_left (lo_le ha) _) le_rfl
      linarith

private lemma perturb_ne {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (s t : K) :
    perturb δ hd.le hd' (1 / 4) (by norm_num) (by norm_num) s ≠
      perturb δ hd.le hd' (1 / 2) (by norm_num) le_rfl t := by
  intro h
  have he := congrArg lo h
  simp only [lo_perturb, sub_left_inj] at he
  let x := marker δ hd.le hd' (1 / 4) (by norm_num) (by norm_num) s
  have hx : x ∈ perturb δ hd.le hd' (1 / 4) (by norm_num) (by norm_num) s :=
    perturb_mem.mpr (Or.inl (Or.inr rfl))
  rw [h] at hx
  rcases perturb_mem.mp hx with (hh | hh) | ⟨a, ha, hh⟩
  · have h' := congrArg (fun z : I => (z : ℝ)) hh
    change push δ (lo s) - (1 / 4) * δ = push δ (lo t) - (1 / 2) * δ at h'
    linarith
  · have h' := congrArg (fun z : I => (z : ℝ)) hh
    change push δ (lo s) - (1 / 4) * δ = push δ (lo t) - (1 / 2) * δ at h'
    linarith
  · have h' := congrArg (fun z : I => (z : ℝ)) hh
    change push δ (a : ℝ) = push δ (lo s) - (1 / 4) * δ at h'
    have hh' : push δ (lo t) ≤ push δ (a : ℝ) :=
      min_le_min (add_le_add_left (lo_le ha) _) le_rfl
    linarith

private lemma disproof : ¬ Nonempty (Y ≃ₜ K) := by
  rintro ⟨h⟩
  have hu : UniformContinuous (chart ∘ h.symm) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_chart.comp h.symm.continuous)
  obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuous_iff.mp hu 1 zero_lt_one
  let δ := min (1 / 2) (ε / 2)
  have hd : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hd' : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hit (P : K → K) (hP : Continuous P) (hnear : ∀ s, dist (P s) s ≤ δ) :
      ∃ s, P s = h seam := by
    let F := fun p => chart (h.symm (P (h (sheet p))))
    have hF : Continuous F :=
      continuous_chart.comp (h.symm.continuous.comp (hP.comp (h.continuous.comp continuous_sheet)))
    obtain ⟨p, hp⟩ := zero_of_close F hF (fun p => by
      have hh := hclose ((hnear (h (sheet p))).trans_lt hδε)
      rw [dist_eq_norm] at hh
      simpa only [F, Function.comp_apply, Homeomorph.symm_apply_apply, chart_sheet] using hh)
    exact ⟨h (sheet p), h.symm.injective (by simpa using chart_zero hp)⟩
  obtain ⟨s, hs⟩ := hit (perturb δ hd.le hd' (1 / 4) (by norm_num) (by norm_num))
    continuous_perturb perturb_dist
  obtain ⟨t, ht⟩ := hit (perturb δ hd.le hd' (1 / 2) (by norm_num) le_rfl)
    continuous_perturb perturb_dist
  exact perturb_ne hd hd' s t (hs.trans ht.symm)

end OMA.Mo157802Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157802.main) :=
  OMA.Mo157802Proof.disproof
