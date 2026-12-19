import OMAStatements.S_mo_235589

namespace Mo235589Proof

open Filter Metric Set Topology Complex MeasureTheory
open scoped Classical

noncomputable section

universe u

private lemma clog_continuousAt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContinuousAt Complex.log w :=
  (Complex.hasDerivAt_log hw).continuousAt

private lemma arg_of_pos_re {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ((u : ℂ) + (v : ℂ) * I).arg = Real.arctan (v / u) := by
  let z : ℂ := (u : ℂ) + (v : ℂ) * I
  have hz_re : z.re = u := by simp [z]
  have hz_im : z.im = v := by simp [z]
  have hne : z ≠ 0 := fun h => hu.ne' (by simpa [h] using hz_re.symm)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hcos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hne, hz_re]; exact div_pos hu hn
  have hlt1 : -(Real.pi / 2) < z.arg := by
    by_contra hle; push Not at hle
    have hge : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x :=
      -z.arg) (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at this; linarith
  have hlt2 : z.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  rw [← Real.arctan_tan hlt1 hlt2, Real.tan_eq_sin_div_cos, Complex.sin_arg,
    Complex.cos_arg hne, hz_im, hz_re, div_div_div_cancel_right₀ hn.ne']

/-! ### Part 1A: Lifting through `Complex.exp` and winding angle `deltaArg` -/

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (h : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
  linarith [(abs_lt.mp (lt_of_le_of_lt h1 h)).1]

private lemma norm_mul_exp_neg_sub_one_lt {c z : ℂ} (h : ‖z - Complex.exp c‖ < ‖Complex.exp c‖) :
    ‖z * Complex.exp (-c) - 1‖ < 1 := by
  have hec : 0 < ‖Complex.exp c‖ := norm_pos_iff.mpr (Complex.exp_ne_zero c)
  have heq : z * Complex.exp (-c) - 1 = (z - Complex.exp c) * (Complex.exp c)⁻¹ := by
    rw [sub_mul, ← Complex.exp_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [heq, norm_mul, norm_inv, ← div_eq_mul_inv]
  exact (div_lt_one hec).mpr h

private lemma exp_add_log_mul_neg {c z : ℂ} (h : ‖z - Complex.exp c‖ < ‖Complex.exp c‖) :
    Complex.exp (c + Complex.log (z * Complex.exp (-c))) = z := by
  have hnorm := norm_mul_exp_neg_sub_one_lt h
  have hne : z * Complex.exp (-c) ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  rw [Complex.exp_add, Complex.exp_log hne, mul_comm (Complex.exp c), mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma eq_of_continuousOn_exp_eq {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {g₁ g₂ : α → ℂ} (hg₁ : ContinuousOn g₁ s) (hg₂ : ContinuousOn g₂ s)
    (hexp : ∀ x ∈ s, Complex.exp (g₁ x) = Complex.exp (g₂ x)) {x₀ : α} (hx₀ : x₀ ∈ s)
    (h0 : g₁ x₀ = g₂ x₀) : EqOn g₁ g₂ s := by
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let k : α → ℂ := fun x => (g₁ x - g₂ x) / (2 * Real.pi * I)
  have hk_cont : ContinuousOn k s := (hg₁.sub hg₂).div_const _
  have hk_int : ∀ x ∈ s, ∃ n : ℤ, k x = n := by
    intro x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp x hx)
    exact ⟨n, (div_eq_iff hpi).mpr (by linear_combination hn)⟩
  have hloc : IsLocallyConstant (s.domRestrict k) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hk_int x hx
    have hev : ∀ᶠ y : s in 𝓝 ⟨x, hx⟩, ‖k y.1 - k x‖ < 1 := by
      have hc := (continuousOn_iff_continuous_domRestrict.mp hk_cont).continuousAt (x := ⟨x, hx⟩)
      filter_upwards [hc (Metric.ball_mem_nhds (k x) one_pos)] with y hy
      simpa [dist_eq_norm] using hy
    filter_upwards [hev] with y hy
    obtain ⟨m, hm⟩ := hk_int y.1 y.2
    simp only [Set.domRestrict_apply, hm, hn] at hy ⊢
    have hmn : ‖((m - n : ℤ) : ℂ)‖ < 1 := by simpa [Int.cast_sub] using hy
    rw [Complex.norm_intCast] at hmn
    have hlt : |(m - n : ℤ)| < (1 : ℤ) := by exact_mod_cast hmn
    have : m = n := by linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
    rw [this]
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  intro x hx
  have hkx : k x = k x₀ := hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
  have hk0 : k x = 0 := by simpa [k, h0] using hkx
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hk0).resolve_right hpi)

/-- Parametric lifting of `F : α × ℝ → ℂ` over `K ×ˢ Icc 0 1` where `K` is compact. -/
private lemma exists_exp_lift_param {α : Type*} [PseudoMetricSpace α] {K : Set α}
    (hK : IsCompact K) {F : α × ℝ → ℂ} (hF : ContinuousOn F (K ×ˢ Icc 0 1))
    (hne : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, F (x, t) ≠ 0)
    {g₀ : α → ℂ} (hg₀ : ContinuousOn g₀ K) (h0 : ∀ x ∈ K, Complex.exp (g₀ x) = F (x, 0)) :
    ∃ G : α × ℝ → ℂ, ContinuousOn G (K ×ˢ Icc 0 1) ∧
      (∀ x ∈ K, G (x, 0) = g₀ x) ∧
      (∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (G (x, t)) = F (x, t)) := by
  by_cases hKne : K.Nonempty
  · have hprod : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
    obtain ⟨p₀, hp₀, hmin⟩ :=
      hprod.exists_isMinOn (hKne.prod (nonempty_Icc.mpr zero_le_one)) hF.norm
    have hδ : 0 < ‖F p₀‖ := norm_pos_iff.mpr (hne p₀.1 hp₀.1 p₀.2 hp₀.2)
    obtain ⟨η, hη, Hη⟩ := Metric.uniformContinuousOn_iff.mp
      (hprod.uniformContinuousOn_of_continuous hF) ‖F p₀‖ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun hz => by
      simp [hz] at hN; linarith [inv_pos.mpr hη]
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hNinv : (N : ℝ)⁻¹ < η := (inv_lt_comm₀ hNp hη).mpr hN
    suffices ∀ m ≤ N, ∃ G : α × ℝ → ℂ, ContinuousOn G (K ×ˢ Icc 0 ((m : ℝ) / N)) ∧
        (∀ x ∈ K, G (x, 0) = g₀ x) ∧
        (∀ x ∈ K, ∀ t ∈ Icc 0 ((m : ℝ) / N), Complex.exp (G (x, t)) = F (x, t)) by
      simpa [div_self hNp.ne'] using this N le_rfl
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun p => g₀ p.1, hg₀.comp continuousOn_fst (fun p hp => hp.1),
        fun _ _ => rfl, fun x hx t ht => ?_⟩
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rw [ht0, h0 x hx]
    | succ k ih =>
      obtain ⟨G, hGc, hG0, hGe⟩ := ih (Nat.le_of_succ_le hm)
      let a : ℝ := (k : ℝ) / N
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNp.le
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNp.le
      have hb1 : b ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast hm)
      have hGa_c : ContinuousOn (fun x => G (x, a)) K :=
        hGc.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ha0, le_rfl⟩)
      let H : α × ℝ → ℂ := fun p =>
        G (p.1, a) + Complex.log (F p * Complex.exp (-G (p.1, a)))
      have hclose : ∀ x ∈ K, ∀ t ∈ Icc a b,
          ‖F (x, t) - Complex.exp (G (x, a))‖ < ‖Complex.exp (G (x, a))‖ := by
        intro x hx t ht
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
        have hba : b - a = (N : ℝ)⁻¹ := by
          simp only [a, b, Nat.cast_succ]; field_simp; ring
        have hd : dist (x, t) (x, a) < η := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
            max_eq_right (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hba, hNinv]
        rw [hGe x hx a ⟨ha0, le_rfl⟩]
        rw [← dist_eq_norm]
        exact (Hη (x, t) (mk_mem_prod hx ht01) (x, a) (mk_mem_prod hx ha01) hd).trans_le
          (hmin (mk_mem_prod hx ha01))
      have hHc : ContinuousOn H (K ×ˢ Icc a b) := by
        have h1 : ContinuousOn (fun p : α × ℝ => G (p.1, a)) (K ×ˢ Icc a b) :=
          hGa_c.comp continuousOn_fst (fun p hp => hp.1)
        refine h1.add fun p hp => ?_
        have hslit : F p * Complex.exp (-G (p.1, a)) ∈ Complex.slitPlane :=
          mem_slitPlane_of_norm_sub_one_lt (norm_mul_exp_neg_sub_one_lt (hclose p.1 hp.1 p.2 hp.2))
        have hsub : K ×ˢ Icc a b ⊆ K ×ˢ Icc 0 1 :=
          prod_mono_right (Icc_subset_Icc ha0 hb1)
        have hinner : ContinuousOn (fun q : α × ℝ => F q * Complex.exp (-G (q.1, a)))
            (K ×ˢ Icc a b) := (hF.mono hsub).mul (Complex.continuous_exp.comp_continuousOn h1.neg)
        exact ContinuousAt.comp_continuousWithinAt (f := fun q : α × ℝ =>
          F q * Complex.exp (-G (q.1, a))) (clog_continuousAt hslit) (hinner p hp)
      have hHa : ∀ x ∈ K, H (x, a) = G (x, a) := fun x hx => by
        simp only [H, ← hGe x hx a ⟨ha0, le_rfl⟩, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, Complex.log_one, add_zero]
      let G' : α × ℝ → ℂ := fun p => if p.2 ≤ a then G p else H p
      refine ⟨G', ?_, fun x hx => by simp [G', ha0, hG0 x hx], fun x hx t ht => ?_⟩
      · intro p hp
        rcases lt_trichotomy p.2 a with hlt | heq | hgt
        · have hev : G' =ᶠ[𝓝[K ×ˢ Icc 0 b] p] G := by
            filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt (gt_mem_nhds hlt))]
              with q hq using if_pos (le_of_lt hq)
          exact (((hGc p ⟨hp.1, hp.2.1, hlt.le⟩).congr_of_eventuallyEq
            (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => if_pos hq.2.2)
            (if_pos hlt.le))).mono_of_mem_nhdsWithin
            (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
              (continuous_snd.continuousAt (gt_mem_nhds hlt))) |> fun hm => by
              filter_upwards [hm] with q ⟨hq1, hq2⟩ using ⟨hq1.1, hq1.2.1, le_of_lt hq2⟩)
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousWithinAt_iff.mp
            (hGc p ⟨hp.1, hp.2.1, heq.le⟩) ε hε
          obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.mp
            (hHc p ⟨hp.1, heq.ge, hp.2.2⟩) ε hε
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hd => ?_⟩
          by_cases hqa : q.2 ≤ a
          · simp only [G', if_pos hqa, if_pos heq.le]
            exact H₁ ⟨hq.1, hq.2.1, hqa⟩ (lt_of_lt_of_le hd (min_le_left _ _))
          · have hpa : H p = G p := by
              rcases p with ⟨px, pt⟩; dsimp at heq; subst heq; exact hHa px hp.1
            simp only [G', if_neg hqa, if_pos heq.le, ← hpa]
            exact H₂ ⟨hq.1, (not_le.mp hqa).le, hq.2.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
        · have hev : G' =ᶠ[𝓝[K ×ˢ Icc 0 b] p] H := by
            filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt (lt_mem_nhds hgt))]
              with q hq using if_neg (not_le.mpr hq)
          exact ((hHc p ⟨hp.1, hgt.le, hp.2.2⟩).congr_of_eventuallyEq
            (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq =>
              by_cases (fun hqa : q.2 = a => by
                rcases q with ⟨qx, qt⟩; dsimp at hqa ⊢; subst hqa; simp [hHa qx hq.1])
                (fun hqa => if_neg fun hle => hqa (le_antisymm hle hq.2.1)))
            (if_neg (not_le.mpr hgt))).mono_of_mem_nhdsWithin (by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (continuous_snd.continuousAt (lt_mem_nhds hgt))]
                with q hq1 hq2 using ⟨hq1.1, le_of_lt hq2, hq1.2.2⟩)
      · by_cases hta : t ≤ a
        · simp only [G', if_pos hta]; exact hGe x hx t ⟨ht.1, hta⟩
        · simp only [G', if_neg hta]
          exact exp_add_log_mul_neg (hclose x hx t ⟨(not_le.mp hta).le, ht.2⟩)
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩

private lemma exists_exp_lift_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc a b) ∧ ∀ t ∈ Icc a b, Complex.exp (g t) = f t := by
  let φ : ℝ → ℝ := fun s => a + s * (b - a)
  have hφ_maps : MapsTo φ (Icc 0 1) (Icc a b) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hF : ContinuousOn (fun p : Unit × ℝ => f (φ p.2)) ({()} ×ˢ Icc 0 1) :=
    hf.comp (continuous_const.add (continuous_snd.mul continuous_const)).continuousOn
      (fun p hp => hφ_maps hp.2)
  have hc₀ : Complex.exp (Complex.log (f a)) = f (φ 0) := by
    simpa [φ] using Complex.exp_log (hne a ⟨le_rfl, hab⟩)
  obtain ⟨G, hGc, _, hGe⟩ := exists_exp_lift_param isCompact_singleton hF
    (fun _ _ s hs => hne (φ s) (hφ_maps hs)) (g₀ := fun _ => Complex.log (f a))
    continuousOn_const (fun _ _ => hc₀)
  by_cases hlt : a < b
  · let ψ : ℝ → ℝ := fun t => (t - a) / (b - a)
    have hψ : MapsTo ψ (Icc a b) (Icc 0 1) := fun t ht =>
      ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
       (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [ht.2])⟩
    have hφψ : ∀ t, φ (ψ t) = t := fun t => by
      simp only [φ, ψ, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', add_sub_cancel]
    refine ⟨fun t => G ((), ψ t),
      hGc.comp (continuousOn_const.prodMk ((continuousOn_id.sub continuousOn_const).div_const _))
        (fun t ht => ⟨mem_singleton (), hψ ht⟩),
      fun t ht => by simpa [hφψ t] using hGe () (mem_singleton ()) (ψ t) (hψ ht)⟩
  · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
    subst heq
    refine ⟨fun _ => Complex.log (f a), continuousOn_const, fun t ht => ?_⟩
    rw [mem_Icc.mp ht |>.1.antisymm (mem_Icc.mp ht).2.ge |>.symm]
    exact Complex.exp_log (hne a ⟨le_rfl, le_rfl⟩)

/-- Difference `g b - g a` for any continuous `exp`-lift `g` of `f` on `[a, b]`. -/
private def logChange (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  if h : a ≤ b ∧ ContinuousOn f (Icc a b) ∧ (∀ t ∈ Icc a b, f t ≠ 0) then
    let g := (exists_exp_lift_Icc h.1 h.2.1 h.2.2).choose
    g b - g a
  else 0

private lemma logChange_eq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (hexp : ∀ t ∈ Icc a b, Complex.exp (g t) = f t) :
    logChange a b f = g b - g a := by
  have hf : ContinuousOn f (Icc a b) :=
    (Complex.continuous_exp.comp_continuousOn hg).congr fun t ht => (hexp t ht).symm
  have hne : ∀ t ∈ Icc a b, f t ≠ 0 := fun t ht => by
    rw [← hexp t ht]; exact Complex.exp_ne_zero _
  have hcond : a ≤ b ∧ ContinuousOn f (Icc a b) ∧ (∀ t ∈ Icc a b, f t ≠ 0) := ⟨hab, hf, hne⟩
  rw [logChange, dif_pos hcond]
  set g₀ := (exists_exp_lift_Icc hcond.1 hcond.2.1 hcond.2.2).choose
  obtain ⟨hg₀c, hg₀e⟩ := (exists_exp_lift_Icc hcond.1 hcond.2.1 hcond.2.2).choose_spec
  let c : ℂ := g a - g₀ a
  have heq : EqOn g (fun t => g₀ t + c) (Icc a b) :=
    eq_of_continuousOn_exp_eq isPreconnected_Icc hg (hg₀c.add continuousOn_const)
      (fun t ht => by
        have hca : Complex.exp c = 1 := by
          rw [Complex.exp_sub, hexp a ⟨le_rfl, hab⟩, hg₀e a ⟨le_rfl, hab⟩,
            div_self (hne a ⟨le_rfl, hab⟩)]
        rw [Complex.exp_add, hca, mul_one, hexp t ht, hg₀e t ht])
      ⟨le_rfl, hab⟩ (by dsimp [c]; ring)
  have hb : g b = g₀ b + (g a - g₀ a) := heq ⟨hab, le_rfl⟩
  dsimp only
  linear_combination -hb

private lemma logChange_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a c)) (hne : ∀ t ∈ Icc a c, f t ≠ 0) :
    logChange a b f + logChange b c f = logChange a c f := by
  obtain ⟨g, hgc, hge⟩ := exists_exp_lift_Icc (hab.trans hbc) hf hne
  rw [logChange_eq hab (hgc.mono (Icc_subset_Icc_right hbc))
        (fun t ht => hge t ⟨ht.1, ht.2.trans hbc⟩),
      logChange_eq hbc (hgc.mono (Icc_subset_Icc_left hab))
        (fun t ht => hge t ⟨hab.trans ht.1, ht.2⟩),
      logChange_eq (hab.trans hbc) hgc hge]
  ring

private lemma logChange_shift {a b d : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (a + d) (b + d))) (hne : ∀ t ∈ Icc (a + d) (b + d), f t ≠ 0) :
    logChange a b (fun t => f (t + d)) = logChange (a + d) (b + d) f := by
  have habd : a + d ≤ b + d := add_le_add_left hab d
  obtain ⟨g, hgc, hge⟩ := exists_exp_lift_Icc habd hf hne
  have h1 := logChange_eq habd hgc hge
  have h2 := logChange_eq hab (f := fun t => f (t + d)) (g := fun t => g (t + d))
    (hgc.comp (continuousOn_id.add continuousOn_const)
      (fun t ht => ⟨add_le_add_left ht.1 d, add_le_add_left ht.2 d⟩))
    (fun t ht => hge (t + d) ⟨add_le_add_left ht.1 d, add_le_add_left ht.2 d⟩)
  exact h2.trans h1.symm

private lemma logChange_rect_eq_zero {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d))
    (hne : ∀ p ∈ Icc a b ×ˢ Icc c d, H p ≠ 0) :
    logChange a b (fun s => H (s, c)) + logChange c d (fun t => H (b, t)) -
      logChange a b (fun s => H (s, d)) - logChange c d (fun t => H (a, t)) = 0 := by
  obtain ⟨g₀, hg₀c, hg₀e⟩ := exists_exp_lift_Icc hab
    (hH.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, le_rfl, hcd⟩))
    (fun s hs => hne (s, c) ⟨hs, le_rfl, hcd⟩)
  let φ : ℝ → ℝ := fun u => c + u * (d - c)
  have hφ : MapsTo φ (Icc 0 1) (Icc c d) := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  obtain ⟨G, hGc, hG0, hGe⟩ := exists_exp_lift_param isCompact_Icc
    (F := fun p : ℝ × ℝ => H (p.1, φ p.2))
    (hH.comp (continuousOn_fst.prodMk
      (continuous_const.add (continuous_snd.mul continuous_const)).continuousOn)
      (fun p hp => ⟨hp.1, hφ hp.2⟩))
    (fun s hs u hu => hne (s, φ u) ⟨hs, hφ hu⟩) hg₀c
    (fun s hs => by simpa [φ] using hg₀e s hs)
  have hbot : logChange a b (fun s => H (s, c)) = G (b, 0) - G (a, 0) := by
    exact (logChange_eq hab (f := fun s => H (s, c)) hg₀c (fun s hs => hg₀e s hs)).trans
      (by rw [hG0 b ⟨hab, le_rfl⟩, hG0 a ⟨le_rfl, hab⟩])
  have htop : logChange a b (fun s => H (s, d)) = G (b, 1) - G (a, 1) :=
    logChange_eq hab
      (hGc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨hs, zero_le_one, le_rfl⟩))
      (fun s hs => by simpa [φ] using hGe s hs 1 ⟨zero_le_one, le_rfl⟩)
  have hside : ∀ s ∈ Icc a b, logChange c d (fun t => H (s, t)) = G (s, 1) - G (s, 0) := by
    intro s hs
    by_cases hlt : c < d
    · let ψ : ℝ → ℝ := fun t => (t - c) / (d - c)
      have hψ : MapsTo ψ (Icc c d) (Icc 0 1) := fun t ht =>
        ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
         (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [ht.2])⟩
      have hφψ : ∀ t, φ (ψ t) = t := fun t => by
        simp only [φ, ψ, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', add_sub_cancel]
      have := logChange_eq hcd (g := fun t => G (s, ψ t))
        (hGc.comp (continuousOn_const.prodMk
          ((continuousOn_id.sub continuousOn_const).div_const _))
          (fun t ht => ⟨hs, hψ ht⟩))
        (fun t ht => by simpa [hφψ t] using hGe s hs (ψ t) (hψ ht))
      simpa [ψ, div_self (sub_pos.mpr hlt).ne'] using this
    · have hceq : c = d := le_antisymm hcd (not_lt.mp hlt)
      subst hceq
      have hGconst : EqOn (fun u => G (s, u)) (fun _ => G (s, 0)) (Icc 0 1) :=
        eq_of_continuousOn_exp_eq isPreconnected_Icc
          (hGc.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hs, hu⟩))
          continuousOn_const
          (fun u hu => by
            rw [hGe s hs u hu, hGe s hs 0 ⟨le_rfl, zero_le_one⟩]; simp [φ])
          ⟨le_rfl, zero_le_one⟩ rfl
      have h10 : G (s, 1) = G (s, 0) := hGconst ⟨zero_le_one, le_rfl⟩
      rw [h10, sub_self, logChange_eq le_rfl continuousOn_const
        (fun t ht => by
          have : t = c := le_antisymm ht.2 ht.1
          rw [this]; exact Complex.exp_log (hne (s, c) ⟨hs, le_rfl, le_rfl⟩)), sub_self]
  rw [hbot, htop, hside b ⟨hab, le_rfl⟩, hside a ⟨le_rfl, hab⟩]
  ring

private def rectWind (a b c d : ℝ) (H : ℝ × ℝ → ℂ) : ℂ :=
  logChange a b (fun s => H (s, c)) + logChange c d (fun t => H (b, t)) -
    logChange a b (fun s => H (s, d)) - logChange c d (fun t => H (a, t))

/-- A 1-biperiodic continuous `H : ℝ × ℝ → ℂ` vanishing on `[s₀, s₀+1) × [t₀, t₀+1)` only at
`(s₀, t₀)` cannot have a nondegenerate linear approximation at `(s₀, t₀)`. -/
private lemma biperiodic_single_zero_false {H : ℝ × ℝ → ℂ} (hHc : Continuous H)
    (hper1 : ∀ s t, H (s + 1, t) = H (s, t)) (hper2 : ∀ s t, H (s, t + 1) = H (s, t))
    {s₀ t₀ : ℝ}
    (hne : ∀ s t, (s, t) ∈ Ico s₀ (s₀ + 1) ×ˢ Ico t₀ (t₀ + 1) → (s, t) ≠ (s₀, t₀) → H (s, t) ≠ 0)
    {α : ℂ} (hα : α ≠ 0) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlin : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
      ‖H (s₀ + u, t₀ + v) - α * ((p * u : ℝ) + (q * v : ℝ) * I)‖ ≤ ε * max |u| |v|) :
    False := by
  let m : ℝ := min |p| |q|
  have hm : 0 < m := lt_min (abs_pos.mpr hp) (abs_pos.mpr hq)
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
  obtain ⟨δ₀, hδ₀, Hδ⟩ := hlin (‖α‖ * m / 2) (by positivity)
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδle : δ ≤ δ₀ := min_le_left _ _
  -- Nonvanishing of H outside the lattice (s₀, t₀) + ℤ²
  have hne_all : ∀ s t, (∀ k l : ℤ, (s, t) ≠ (s₀ + k, t₀ + l)) → H (s, t) ≠ 0 := by
    intro s t hnot
    let k : ℤ := ⌊s - s₀⌋
    let l : ℤ := ⌊t - t₀⌋
    have hs : s - k ∈ Ico s₀ (s₀ + 1) :=
      ⟨by have := Int.floor_le (s - s₀); change (k : ℝ) ≤ s - s₀ at this; linarith,
       by have := Int.lt_floor_add_one (s - s₀); change s - s₀ < (k : ℝ) + 1 at this; linarith⟩
    have ht : t - l ∈ Ico t₀ (t₀ + 1) :=
      ⟨by have := Int.floor_le (t - t₀); change (l : ℝ) ≤ t - t₀ at this; linarith,
       by have := Int.lt_floor_add_one (t - t₀); change t - t₀ < (l : ℝ) + 1 at this; linarith⟩
    have hper : ∀ (i : ℤ) (x y : ℝ), H (x + i, y) = H (x, y) := fun i x y => by
      induction i using Int.induction_on with
      | zero => simp
      | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper1, ih]
      | pred n ih =>
        have := hper1 (x + (-(n : ℤ) - 1 : ℤ)) y
        rw [show x + (-(n : ℤ) - 1 : ℤ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring] at this
        rw [← this, ih]
    have hper' : ∀ (j : ℤ) (x y : ℝ), H (x, y + j) = H (x, y) := fun j x y => by
      induction j using Int.induction_on with
      | zero => simp
      | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper2, ih]
      | pred n ih =>
        have := hper2 x (y + (-(n : ℤ) - 1 : ℤ))
        rw [show y + (-(n : ℤ) - 1 : ℤ) + 1 = y + (-(n : ℤ) : ℤ) by push_cast; ring] at this
        rw [← this, ih]
    have hval : H (s - k, t - l) = H (s, t) := by
      have h1 := hper k (s - k) (t - l)
      have h2 := hper' l s (t - l)
      simp only [sub_add_cancel] at h1 h2
      exact (h2.trans h1).symm
    rw [← hval]
    refine hne (s - k) (t - l) ⟨hs, ht⟩ fun heq => hnot k l ?_
    rw [Prod.mk.injEq] at heq ⊢
    exact ⟨by linarith [heq.1], by linarith [heq.2]⟩
  have hno_lat : ∀ s t, s ∈ Icc (s₀ - δ) (s₀ + 1 - δ) → t ∈ Icc (t₀ - δ) (t₀ + 1 - δ) →
      (s, t) ∉ Ioo (s₀ - δ) (s₀ + δ) ×ˢ Ioo (t₀ - δ) (t₀ + δ) → H (s, t) ≠ 0 := by
    intro s t hs ht hnot
    refine hne_all s t fun k l heq => ?_
    rw [Prod.mk.injEq] at heq
    have hk : k = 0 := by
      have h1 : (-1 : ℝ) < k := by linarith [hs.1, hδ1, heq.1]
      have h2 : (k : ℝ) < 1 := by linarith [hs.2, hδ, heq.1]
      have : (-1 : ℤ) < k := by exact_mod_cast h1
      have : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hl : l = 0 := by
      have h1 : (-1 : ℝ) < l := by linarith [ht.1, hδ1, heq.2]
      have h2 : (l : ℝ) < 1 := by linarith [ht.2, hδ, heq.2]
      have : (-1 : ℤ) < l := by exact_mod_cast h1
      have : l < (1 : ℤ) := by exact_mod_cast h2
      omega
    exact hnot ⟨⟨by subst hk; simp at heq; linarith [heq.1],
                 by subst hk; simp at heq; linarith [heq.1]⟩,
                ⟨by subst hl; simp at heq; linarith [heq.2],
                 by subst hl; simp at heq; linarith [heq.2]⟩⟩
  -- Step 1: rectWind around Q_δ = [s₀ - δ, s₀ + δ] × [t₀ - δ, t₀ + δ] is 0 by 3 complement rects
  let a₁ := s₀ - δ; let a₂ := s₀ + δ; let a₃ := s₀ + 1 - δ
  let b₁ := t₀ - δ; let b₂ := t₀ + δ; let b₃ := t₀ + 1 - δ
  have ha12 : a₁ ≤ a₂ := by linarith
  have ha23 : a₂ ≤ a₃ := by linarith
  have hb12 : b₁ ≤ b₂ := by linarith
  have hb23 : b₂ ≤ b₃ := by linarith
  have hR1 : rectWind a₂ a₃ b₁ b₂ H = 0 := logChange_rect_eq_zero ha23 hb12 hHc.continuousOn
    (fun z hz => hno_lat z.1 z.2 ⟨ha12.trans hz.1.1, hz.1.2⟩ ⟨hz.2.1, hz.2.2.trans hb23⟩
      (fun h => lt_irrefl _ (lt_of_lt_of_le h.1.2 hz.1.1)))
  have hR2 : rectWind a₁ a₂ b₂ b₃ H = 0 := logChange_rect_eq_zero ha12 hb23 hHc.continuousOn
    (fun z hz => hno_lat z.1 z.2 ⟨hz.1.1, hz.1.2.trans ha23⟩ ⟨hb12.trans hz.2.1, hz.2.2⟩
      (fun h => lt_irrefl _ (lt_of_lt_of_le h.2.2 hz.2.1)))
  have hR3 : rectWind a₂ a₃ b₂ b₃ H = 0 := logChange_rect_eq_zero ha23 hb23 hHc.continuousOn
    (fun z hz => hno_lat z.1 z.2 ⟨ha12.trans hz.1.1, hz.1.2⟩ ⟨hb12.trans hz.2.1, hz.2.2⟩
      (fun h => lt_irrefl _ (lt_of_lt_of_le h.1.2 hz.1.1)))
  have hbot_add := logChange_add ha12 ha23 (f := fun s => H (s, b₁))
    (hHc.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s hs => hno_lat s b₁ hs ⟨le_rfl, hb12.trans hb23⟩ (fun h => lt_irrefl _ h.2.1))
  have htop_add := logChange_add ha12 ha23 (f := fun s => H (s, b₃))
    (hHc.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s hs => hno_lat s b₃ hs ⟨hb12.trans hb23, le_rfl⟩
      (fun h => not_lt_of_ge hb23 h.2.2))
  have hleft_add := logChange_add hb12 hb23 (f := fun t => H (a₁, t))
    (hHc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => hno_lat a₁ t ⟨le_rfl, ha12.trans ha23⟩ ht (fun h => lt_irrefl _ h.1.1))
  have hright_add := logChange_add hb12 hb23 (f := fun t => H (a₃, t))
    (hHc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => hno_lat a₃ t ⟨ha12.trans ha23, le_rfl⟩ ht
      (fun h => not_lt_of_ge ha23 h.1.2))
  have hper_h : logChange a₁ a₃ (fun s => H (s, b₃)) = logChange a₁ a₃ (fun s => H (s, b₁)) := by
    have : (fun s => H (s, b₃)) = (fun s => H (s, b₁)) := funext fun s => by
      rw [show b₃ = b₁ + 1 by dsimp [b₃, b₁]; ring]; exact hper2 s b₁
    rw [this]
  have hper_v : logChange b₁ b₃ (fun t => H (a₃, t)) = logChange b₁ b₃ (fun t => H (a₁, t)) := by
    have : (fun t => H (a₃, t)) = (fun t => H (a₁, t)) := funext fun t => by
      rw [show a₃ = a₁ + 1 by dsimp [a₃, a₁]; ring]; exact hper1 a₁ t
    rw [this]
  have hQ0 : rectWind a₁ a₂ b₁ b₂ H = 0 := by
    simp only [rectWind] at hR1 hR2 hR3 ⊢
    linear_combination -hR1 - hR2 - hR3 + hbot_add - htop_add - hper_h + hright_add -
      hleft_add + hper_v
  -- Step 2: By linear homotopy on ∂ Q_δ, rectWind a₁ a₂ b₁ b₂ H = rectWind (-δ) δ (-δ) δ L = ±2πI
  let L : ℝ × ℝ → ℂ := fun z => α * ((p * z.1 : ℝ) + (q * z.2 : ℝ) * I)
  have hL_lb : ∀ u v : ℝ, ‖α‖ * m * max |u| |v| ≤ ‖L (u, v)‖ := by
    intro u v
    simp only [L, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hαp.le
    have hre : |p| * |u| ≤ ‖((p * u : ℝ) : ℂ) + (q * v : ℝ) * I‖ := by
      simpa [abs_mul] using Complex.abs_re_le_norm (((p * u : ℝ) : ℂ) + (q * v : ℝ) * I)
    have him : |q| * |v| ≤ ‖((p * u : ℝ) : ℂ) + (q * v : ℝ) * I‖ := by
      simpa [abs_mul] using Complex.abs_im_le_norm (((p * u : ℝ) : ℂ) + (q * v : ℝ) * I)
    rcases le_total |u| |v| with huv | hvu
    · rw [max_eq_right huv]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg v)).trans him
    · rw [max_eq_left hvu]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg u)).trans hre
  have hhom_ne : ∀ u v τ : ℝ, max |u| |v| = δ → τ ∈ Icc (0 : ℝ) 1 →
      (1 - τ) * L (u, v) + τ * H (s₀ + u, t₀ + v) ≠ 0 := by
    intro u v τ hmax hτ hz
    have hu : |u| ≤ δ₀ := ((le_max_left _ _).trans hmax.le).trans hδle
    have hv : |v| ≤ δ₀ := ((le_max_right _ _).trans hmax.le).trans hδle
    have herr := Hδ u v hu hv
    rw [hmax] at herr
    have heq : L (u, v) = -(τ : ℂ) * (H (s₀ + u, t₀ + v) - L (u, v)) := by
      linear_combination hz
    have h1 : ‖L (u, v)‖ ≤ ‖α‖ * m / 2 * δ := by
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      calc τ * ‖H (s₀ + u, t₀ + v) - L (u, v)‖
          ≤ 1 * (‖α‖ * m / 2 * δ) :=
            mul_le_mul hτ.2 herr (norm_nonneg _) zero_le_one
        _ = ‖α‖ * m / 2 * δ := one_mul _
    have h2 := hL_lb u v
    rw [hmax] at h2
    nlinarith [mul_pos (mul_pos hαp hm) hδ]
  have hhom_edge : ∀ (γ : ℝ → ℝ × ℝ), Continuous γ →
      (∀ x ∈ Icc (-δ) δ, max |(γ x).1| |(γ x).2| = δ) →
      logChange (-δ) δ (fun x => H (s₀ + (γ x).1, t₀ + (γ x).2)) -
        logChange (-δ) δ (fun x => L (γ x)) =
        Complex.log (H (s₀ + (γ δ).1, t₀ + (γ δ).2) / L (γ δ)) -
          Complex.log (H (s₀ + (γ (-δ)).1, t₀ + (γ (-δ)).2) / L (γ (-δ))) := by
    intro γ hγ hγm
    let Φh : ℝ × ℝ → ℂ := fun z =>
      ((1 - z.2 : ℝ) : ℂ) * L (γ z.1) + (z.2 : ℂ) * H (s₀ + (γ z.1).1, t₀ + (γ z.1).2)
    have hΦc : Continuous Φh := by fun_prop
    have h0 := logChange_rect_eq_zero (by linarith : -δ ≤ δ) (zero_le_one : (0 : ℝ) ≤ 1)
      hΦc.continuousOn (fun z hz => by simpa [Φh] using hhom_ne _ _ z.2 (hγm z.1 hz.1) hz.2)
    have hend : ∀ x ∈ Icc (-δ) δ, logChange 0 1 (fun τ => Φh (x, τ)) =
        Complex.log (H (s₀ + (γ x).1, t₀ + (γ x).2) / L (γ x)) := by
      intro x hx
      have hmax := hγm x hx
      have hLne : L (γ x) ≠ 0 := fun hz => by
        have := hL_lb (γ x).1 (γ x).2
        rw [hmax, hz, norm_zero] at this
        nlinarith [mul_pos (mul_pos hαp hm) hδ]
      let c := Complex.log (L (γ x))
      have hc : Complex.exp c = L (γ x) := Complex.exp_log hLne
      have hcl : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Φh (x, τ) - Complex.exp c‖ < ‖Complex.exp c‖ := by
        intro τ hτ
        rw [hc]
        have heq : Φh (x, τ) - L (γ x) =
            (τ : ℂ) * (H (s₀ + (γ x).1, t₀ + (γ x).2) - L (γ x)) := by simp [Φh]; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
        have herr := Hδ (γ x).1 (γ x).2
          (((le_max_left _ _).trans hmax.le).trans hδle)
          (((le_max_right _ _).trans hmax.le).trans hδle)
        have hlb := hL_lb (γ x).1 (γ x).2
        rw [hmax] at herr hlb
        calc τ * ‖H (s₀ + (γ x).1, t₀ + (γ x).2) - L (γ x)‖
            ≤ 1 * (‖α‖ * m / 2 * δ) := mul_le_mul hτ.2 herr (norm_nonneg _) zero_le_one
          _ < ‖α‖ * m * δ := by nlinarith [mul_pos (mul_pos hαp hm) hδ]
          _ ≤ ‖L (γ x)‖ := hlb
      let g : ℝ → ℂ := fun τ => c + Complex.log (Φh (x, τ) * Complex.exp (-c))
      have hgc : ContinuousOn g (Icc 0 1) := continuousOn_const.add fun τ hτ =>
        ContinuousAt.comp_continuousWithinAt
          (f := fun u : ℝ => Φh (x, u) * Complex.exp (-c))
          (clog_continuousAt (mem_slitPlane_of_norm_sub_one_lt
            (norm_mul_exp_neg_sub_one_lt (hcl τ hτ))))
          (((hΦc.comp (continuous_const.prodMk continuous_id)).mul
            continuous_const).continuousWithinAt)
      rw [logChange_eq zero_le_one hgc (fun τ hτ => exp_add_log_mul_neg (hcl τ hτ))]
      simp only [g, Complex.exp_neg, hc, Φh]
      have h0' : (((1 - (0 : ℝ) : ℝ) : ℂ) * L (γ x) + ((0 : ℝ) : ℂ) *
          H (s₀ + (γ x).1, t₀ + (γ x).2)) * (L (γ x))⁻¹ = 1 := by simp [mul_inv_cancel₀ hLne]
      have h1' : (((1 - (1 : ℝ) : ℝ) : ℂ) * L (γ x) + ((1 : ℝ) : ℂ) *
          H (s₀ + (γ x).1, t₀ + (γ x).2)) * (L (γ x))⁻¹ =
          H (s₀ + (γ x).1, t₀ + (γ x).2) / L (γ x) := by simp [div_eq_mul_inv]
      rw [h0', h1', Complex.log_one, add_zero, add_sub_cancel_left]
    have hbot' : (fun x => Φh (x, 0)) = (fun x => L (γ x)) := by ext x; simp [Φh]
    have htop' : (fun x => Φh (x, 1)) = (fun x => H (s₀ + (γ x).1, t₀ + (γ x).2)) := by
      ext x; simp [Φh]
    rw [hbot', htop', hend δ ⟨by linarith, le_rfl⟩, hend (-δ) ⟨le_rfl, by linarith⟩] at h0
    linear_combination -h0
  have hm1 : ∀ x ∈ Icc (-δ) δ, max |x| |-δ| = δ := fun x hx => by
    rw [abs_neg, abs_of_pos hδ, max_eq_right (abs_le.mpr hx)]
  have hm2 : ∀ x ∈ Icc (-δ) δ, max |δ| |x| = δ := fun x hx => by
    rw [abs_of_pos hδ, max_eq_left (abs_le.mpr hx)]
  have e1 := hhom_edge (fun x => (x, -δ)) (by fun_prop) hm1
  have e2 := hhom_edge (fun x => (δ, x)) (by fun_prop) hm2
  have e3 := hhom_edge (fun x => (x, δ)) (by fun_prop)
    (fun x hx => by simpa [abs_neg] using hm1 x hx)
  have e4 := hhom_edge (fun x => (-δ, x)) (by fun_prop)
    (fun x hx => by simpa [abs_neg] using hm2 x hx)
  have hsh1 : logChange (-δ) δ (fun x => H (s₀ + x, t₀ + -δ)) =
      logChange a₁ a₂ (fun s => H (s, b₁)) := by
    have := logChange_shift (a := -δ) (b := δ) (d := s₀) (by linarith)
      (f := fun s => H (s, b₁))
      (hHc.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => hno_lat s b₁
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨le_rfl, hb12.trans hb23⟩
        (fun h => lt_irrefl _ h.2.1))
    simpa [a₁, a₂, b₁, add_comm, sub_eq_add_neg] using this
  have hsh3 : logChange (-δ) δ (fun x => H (s₀ + x, t₀ + δ)) =
      logChange a₁ a₂ (fun s => H (s, b₂)) := by
    have := logChange_shift (a := -δ) (b := δ) (d := s₀) (by linarith)
      (f := fun s => H (s, b₂))
      (hHc.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => hno_lat s b₂
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨hb12, hb23⟩
        (fun h => lt_irrefl _ h.2.2))
    simpa [a₁, a₂, b₂, add_comm, sub_eq_add_neg] using this
  have hsh2 : logChange (-δ) δ (fun x => H (s₀ + δ, t₀ + x)) =
      logChange b₁ b₂ (fun t => H (a₂, t)) := by
    have := logChange_shift (a := -δ) (b := δ) (d := t₀) (by linarith)
      (f := fun t => H (a₂, t))
      (hHc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht => hno_lat a₂ t ⟨ha12, ha23⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (fun h => lt_irrefl _ h.1.2))
    simpa [a₂, b₁, b₂, add_comm, sub_eq_add_neg] using this
  have hsh4 : logChange (-δ) δ (fun x => H (s₀ + -δ, t₀ + x)) =
      logChange b₁ b₂ (fun t => H (a₁, t)) := by
    have := logChange_shift (a := -δ) (b := δ) (d := t₀) (by linarith)
      (f := fun t => H (a₁, t))
      (hHc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht => hno_lat a₁ t ⟨le_rfl, ha12.trans ha23⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (fun h => lt_irrefl _ h.1.1))
    simpa [a₁, b₁, b₂, add_comm, sub_eq_add_neg] using this
  have hLQ : rectWind (-δ) δ (-δ) δ L = 0 := by
    have : rectWind a₁ a₂ b₁ b₂ H - rectWind (-δ) δ (-δ) δ L = 0 := by
      simp only [rectWind]
      rw [← hsh1, ← hsh2, ← hsh3, ← hsh4]
      linear_combination e1 + e2 - e3 - e4
    rw [hQ0, zero_sub, neg_eq_zero] at this
    exact this
  -- Step 3: Direct computation via Complex.log on 4 slit-plane edges shows (rectWind L).im = ±2π
  have hlog_edge : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc (-δ) δ) →
      (∀ x ∈ Icc (-δ) δ, f x ∈ Complex.slitPlane) →
      logChange (-δ) δ (fun x => α * f x) = Complex.log (f δ) - Complex.log (f (-δ)) := by
    intro f hfc hfs
    let g : ℝ → ℂ := fun x => Complex.log α + Complex.log (f x)
    have hgc : ContinuousOn g (Icc (-δ) δ) := continuousOn_const.add fun x hx =>
      (clog_continuousAt (hfs x hx)).comp_continuousWithinAt (hfc x hx)
    rw [logChange_eq (by linarith) hgc fun x hx => by
      rw [Complex.exp_add, Complex.exp_log hα,
        Complex.exp_log (Complex.slitPlane_ne_zero (hfs x hx))]]
    simp [g]
  have hwind_im : |(rectWind (-δ) δ (-δ) δ L).im| = 2 * Real.pi := by
    -- Compute each edge explicitly using arg = im ∘ log (factor out I on edges crossing ℝ≤0)
    have hmulI : ∀ {f : ℝ → ℂ} (ζ : ℂ), ζ ≠ 0 → ContinuousOn f (Icc (-δ) δ) →
        (∀ x ∈ Icc (-δ) δ, f x ∈ Complex.slitPlane) →
        logChange (-δ) δ (fun x => α * ζ * f x) = Complex.log (f δ) - Complex.log (f (-δ)) := by
      intro f ζ hζ hfc hfs
      let g : ℝ → ℂ := fun x => Complex.log (α * ζ) + Complex.log (f x)
      have hgc : ContinuousOn g (Icc (-δ) δ) := continuousOn_const.add fun x hx =>
        (clog_continuousAt (hfs x hx)).comp_continuousWithinAt (hfc x hx)
      rw [logChange_eq (by linarith) hgc fun x hx => by
        rw [Complex.exp_add, Complex.exp_log (mul_ne_zero hα hζ),
          Complex.exp_log (Complex.slitPlane_ne_zero (hfs x hx))]]
      simp [g]
    -- Edge 1: (p*x - q*δ*I) = (-s_q * I) * (|q|*δ + s_q * p * x * I) where s_q = sign(q) ∈ {±1}
    let sp : ℝ := if 0 < p then 1 else -1
    let sq : ℝ := if 0 < q then 1 else -1
    have hsp : sp * p = |p| ∧ sp ^ 2 = 1 ∧ sp ≠ 0 := by
      by_cases h : 0 < p
      · simp [sp, h, abs_of_pos h]
      · have hlt : p < 0 := lt_of_le_of_ne (not_lt.mp h) hp
        simp [sp, h, abs_of_neg hlt]
    have hsq : sq * q = |q| ∧ sq ^ 2 = 1 ∧ sq ≠ 0 := by
      by_cases h : 0 < q
      · simp [sq, h, abs_of_pos h]
      · have hlt : q < 0 := lt_of_le_of_ne (not_lt.mp h) hq
        simp [sq, h, abs_of_neg hlt]
    have hpabs : 0 < |p| * δ := mul_pos (abs_pos.mpr hp) hδ
    have hqabs : 0 < |q| * δ := mul_pos (abs_pos.mpr hq) hδ
    have w1 : logChange (-δ) δ (fun x => L (x, -δ)) =
        Complex.log ((|q| * δ : ℝ) + (sq * p * δ : ℝ) * I) -
          Complex.log ((|q| * δ : ℝ) + (sq * p * (-δ) : ℝ) * I) := by
      have heq : (fun x : ℝ => L (x, -δ)) = fun x : ℝ =>
          α * (-(sq : ℂ) * I) * ((|q| * δ : ℝ) + (sq * p * x : ℝ) * I) := by
        ext x; simp only [L, ← hsq.1]; push_cast
        have hsq2 : (sq : ℂ) * (sq : ℂ) = 1 := by
          have : sq * sq = 1 := by linear_combination hsq.2.1
          exact_mod_cast this
        have hi2 : (I : ℂ) * I = -1 := Complex.I_mul_I
        linear_combination -(α * (p : ℂ) * x - α * (q : ℂ) * δ * I) * hsq2 +
          α * (sq : ℂ) * ((sq : ℂ) * p) * x * hi2
      rw [heq]
      exact hmulI (-(sq : ℂ) * I) (mul_ne_zero (neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr hsq.2.2)) I_ne_zero) (by fun_prop)
        (fun x _ => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hqabs])))
    have w3 : logChange (-δ) δ (fun x => L (x, δ)) =
        Complex.log ((|q| * δ : ℝ) + (-sq * p * δ : ℝ) * I) -
          Complex.log ((|q| * δ : ℝ) + (-sq * p * (-δ) : ℝ) * I) := by
      have heq : (fun x : ℝ => L (x, δ)) = fun x : ℝ =>
          α * ((sq : ℂ) * I) * ((|q| * δ : ℝ) + (-sq * p * x : ℝ) * I) := by
        ext x; simp only [L, ← hsq.1]; push_cast
        have hsq2 : (sq : ℂ) * (sq : ℂ) = 1 := by
          have : sq * sq = 1 := by linear_combination hsq.2.1
          exact_mod_cast this
        have hi2 : (I : ℂ) * I = -1 := Complex.I_mul_I
        linear_combination -(α * (p : ℂ) * x + α * (q : ℂ) * δ * I) * hsq2 +
          α * (sq : ℂ) * ((sq : ℂ) * p) * x * hi2
      rw [heq]
      exact hmulI ((sq : ℂ) * I) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hsq.2.2) I_ne_zero)
        (by fun_prop) (fun x _ => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hqabs])))
    have w2 : logChange (-δ) δ (fun y => L (δ, y)) =
        Complex.log ((|p| * δ : ℝ) + (sp * q * δ : ℝ) * I) -
          Complex.log ((|p| * δ : ℝ) + (sp * q * (-δ) : ℝ) * I) := by
      have heq : (fun y : ℝ => L (δ, y)) = fun y : ℝ =>
          α * (sp : ℂ) * ((|p| * δ : ℝ) + (sp * q * y : ℝ) * I) := by
        ext y; simp only [L, ← hsp.1]; push_cast
        have hsp2 : (sp : ℂ) * (sp : ℂ) = 1 := by
          have : sp * sp = 1 := by linear_combination hsp.2.1
          exact_mod_cast this
        linear_combination -(α * ((p : ℂ) * δ + (q : ℂ) * y * I)) * hsp2
      rw [heq]
      exact hmulI (sp : ℂ) (Complex.ofReal_ne_zero.mpr hsp.2.2) (by fun_prop)
        (fun y _ => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpabs])))
    have w4 : logChange (-δ) δ (fun y => L (-δ, y)) =
        Complex.log ((|p| * δ : ℝ) + (-sp * q * δ : ℝ) * I) -
          Complex.log ((|p| * δ : ℝ) + (-sp * q * (-δ) : ℝ) * I) := by
      have heq : (fun y : ℝ => L (-δ, y)) = fun y : ℝ =>
          α * (-(sp : ℂ)) * ((|p| * δ : ℝ) + (-sp * q * y : ℝ) * I) := by
        ext y; simp only [L, ← hsp.1]; push_cast
        have hsp2 : (sp : ℂ) * (sp : ℂ) = 1 := by
          have : sp * sp = 1 := by linear_combination hsp.2.1
          exact_mod_cast this
        linear_combination -(α * (-(p : ℂ) * δ + (q : ℂ) * y * I)) * hsp2
      rw [heq]
      exact hmulI (-(sp : ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hsp.2.2))
        (by fun_prop) (fun y _ => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpabs])))
    have harg : ∀ {u : ℝ} (hu : 0 < u) (v : ℝ),
        (Complex.log ((u : ℝ) + (v : ℝ) * I)).im = Real.arctan (v / u) := fun hu v => by
      rw [Complex.log_im, arg_of_pos_re hu v]
    simp only [rectWind, w1, w2, w3, w4, Complex.add_im, Complex.sub_im,
      harg hqabs, harg hpabs]
    have hsimp1 : sq * p * δ / (|q| * δ) = sp * sq * (|p| / |q|) := by
      rw [mul_div_mul_right _ _ hδ.ne', ← hsp.1]
      have : sp ^ 2 = 1 := hsp.2.1
      ring_nf; rw [this]; ring
    have hsimp2 : sp * q * δ / (|p| * δ) = sp * sq * (|q| / |p|) := by
      rw [mul_div_mul_right _ _ hδ.ne', ← hsq.1]
      have : sq ^ 2 = 1 := hsq.2.1
      ring_nf; rw [this]; ring
    have h1n : sq * p * -δ / (|q| * δ) = -(sp * sq * (|p| / |q|)) := by
      rw [← hsimp1]; ring
    have h3p : -sq * p * δ / (|q| * δ) = -(sp * sq * (|p| / |q|)) := by
      rw [← hsimp1]; ring
    have h3n : -sq * p * -δ / (|q| * δ) = sp * sq * (|p| / |q|) := by
      rw [← hsimp1]; ring
    have h2n : sp * q * -δ / (|p| * δ) = -(sp * sq * (|q| / |p|)) := by
      rw [← hsimp2]; ring
    have h4p : -sp * q * δ / (|p| * δ) = -(sp * sq * (|q| / |p|)) := by
      rw [← hsimp2]; ring
    have h4n : -sp * q * -δ / (|p| * δ) = sp * sq * (|q| / |p|) := by
      rw [← hsimp2]; ring
    rw [hsimp1, h1n, h3p, h3n, hsimp2, h2n, h4p, h4n, Real.arctan_neg, Real.arctan_neg]
    have hsum : Real.arctan (|p| / |q|) + Real.arctan (|q| / |p|) = Real.pi / 2 := by
      have hrat : |q| / |p| = (|p| / |q|)⁻¹ := (inv_div |p| |q|).symm
      rw [hrat, add_comm, Real.arctan_inv_of_pos (div_pos (abs_pos.mpr hp) (abs_pos.mpr hq))]
      ring
    rcases (sq_eq_one_iff.mp (show (sp * sq) ^ 2 = 1 by rw [mul_pow, hsp.2.1, hsq.2.1, one_mul]))
      with hs1 | hs1
    · rw [hs1, one_mul, one_mul]
      have : 4 * (Real.arctan (|p| / |q|) + Real.arctan (|q| / |p|)) = 2 * Real.pi := by linarith
      rw [show Real.arctan (|p| / |q|) - -Real.arctan (|p| / |q|) +
            (Real.arctan (|q| / |p|) - -Real.arctan (|q| / |p|)) -
            (-Real.arctan (|p| / |q|) - Real.arctan (|p| / |q|)) -
            (-Real.arctan (|q| / |p|) - Real.arctan (|q| / |p|)) =
            4 * (Real.arctan (|p| / |q|) + Real.arctan (|q| / |p|)) by ring, this,
          abs_of_pos Real.two_pi_pos]
    · rw [hs1, neg_one_mul, neg_one_mul, Real.arctan_neg, Real.arctan_neg]
      have : -(4 * (Real.arctan (|p| / |q|) + Real.arctan (|q| / |p|))) = -(2 * Real.pi) := by
        linarith
      simp only [neg_neg]
      rw [show -Real.arctan (|p| / |q|) - Real.arctan (|p| / |q|) +
            (-Real.arctan (|q| / |p|) - Real.arctan (|q| / |p|)) -
            (Real.arctan (|p| / |q|) - -Real.arctan (|p| / |q|)) -
            (Real.arctan (|q| / |p|) - -Real.arctan (|q| / |p|)) =
            -(4 * (Real.arctan (|p| / |q|) + Real.arctan (|q| / |p|))) by ring, this,
          abs_neg, abs_of_pos Real.two_pi_pos]
  rw [hLQ, Complex.zero_im, abs_zero] at hwind_im
  linarith [Real.pi_pos]

/-! ### Part 1B: Holomorphic log on open sets homeomorphic to the unit disc & `Kᶜ` connected -/

private lemma hasDerivAt_of_exp_eq {g f : ℂ → ℂ} {z f' : ℂ} (hg : ContinuousAt g z)
    (hf : HasDerivAt f f' z) (hexp : ∀ᶠ w in 𝓝 z, Complex.exp (g w) = f w) :
    HasDerivAt g (f' / f z) z := by
  have hfz : Complex.exp (g z) = f z := hexp.self_of_nhds
  have hne : f z ≠ 0 := hfz ▸ Complex.exp_ne_zero (g z)
  let L : ℂ → ℂ := fun w => g z + Complex.log (f w * Complex.exp (-g z))
  have heq : g =ᶠ[𝓝 z] L := by
    have hclose : ∀ᶠ w in 𝓝 z, ‖f w - Complex.exp (g z)‖ < ‖Complex.exp (g z)‖ := by
      rw [hfz]
      filter_upwards [hf.continuousAt (Metric.ball_mem_nhds (f z) (norm_pos_iff.mpr hne))]
        with w hw using by simpa [dist_eq_norm] using hw
    have hgclose : ∀ᶠ w in 𝓝 z, ‖g w - g z‖ < 1 := by
      filter_upwards [hg (Metric.ball_mem_nhds (g z) one_pos)]
        with w hw using by simpa [dist_eq_norm] using hw
    have hLclose : ∀ᶠ w in 𝓝 z, ‖L w - g z‖ < 1 := by
      have hLc : ContinuousAt L z := by
        refine continuousAt_const.add ?_
        have hs : f z * Complex.exp (-g z) ∈ Complex.slitPlane := by
          rw [← hfz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          exact Complex.one_mem_slitPlane
        exact ContinuousAt.comp (f := fun w => f w * Complex.exp (-g z))
          (clog_continuousAt hs) (hf.continuousAt.mul continuousAt_const)
      have hLz : L z = g z := by
        simp [L, ← hfz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      filter_upwards [hLc (Metric.ball_mem_nhds (L z) one_pos)]
        with w hw using by simpa [dist_eq_norm, hLz] using hw
    filter_upwards [hexp, hclose, hgclose, hLclose] with w hw hwc hgw hLw
    have hexpw : Complex.exp (g w) = Complex.exp (L w) := by
      rw [hw, exp_add_log_mul_neg hwc]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexpw
    have hdiff : ‖g w - L w‖ < 2 := by
      calc ‖g w - L w‖ = ‖(g w - g z) - (L w - g z)‖ := by ring_nf
        _ ≤ ‖g w - g z‖ + ‖L w - g z‖ := norm_sub_le _ _
        _ < 1 + 1 := add_lt_add hgw hLw
        _ = 2 := by norm_num
    have hsub : g w - L w = (n : ℂ) * (2 * Real.pi * I) := by linear_combination hn
    rw [hsub, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_two,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le] at hdiff
    have hn0 : n = 0 := by
      by_contra hnz
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    simp [hn0] at hsub
    exact sub_eq_zero.mp hsub
  have hLderiv : HasDerivAt L (f' / f z) z := by
    have h1 : HasDerivAt (fun w => f w * Complex.exp (-g z)) (f' * Complex.exp (-g z)) z :=
      hf.mul_const _
    have hs : f z * Complex.exp (-g z) ∈ Complex.slitPlane := by
      rw [← hfz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      exact Complex.one_mem_slitPlane
    have h2' := ((Complex.hasDerivAt_log hs).comp z h1).const_add (g z)
    have hdeq : (f z * Complex.exp (-g z))⁻¹ * (f' * Complex.exp (-g z)) = f' / f z := by
      have he : Complex.exp (-g z) ≠ 0 := Complex.exp_ne_zero (-g z)
      rw [← div_eq_inv_mul, mul_div_mul_right _ _ he]
    rwa [hdeq] at h2'
  exact hLderiv.congr_of_eventuallyEq heq

private lemma exists_prim_sub_inv_of_homeo_ball {U' : Set ℂ} (hU' : IsOpen U')
    (he : Nonempty (U' ≃ₜ Metric.ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∉ U') :
    ∃ g : ℂ → ℂ, ∀ z ∈ U', HasDerivAt g (z - z₀)⁻¹ z := by
  obtain ⟨e⟩ := he
  let e' := e.symm
  let Fb : ℂ → ℂ := fun w =>
    if hw : w ∈ Metric.ball (0 : ℂ) 1 then (e' ⟨w, hw⟩).1 - z₀ else 1
  have hFb_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, Fb w ≠ 0 := fun w hw => by
    simp only [Fb, dif_pos hw]
    exact sub_ne_zero.mpr fun h => hz₀ (h ▸ (e' ⟨w, hw⟩).2)
  have hFb_ca : ∀ w (hw : w ∈ Metric.ball (0 : ℂ) 1), ContinuousAt Fb w := by
    intro w hw
    have hc : Continuous (fun u : Metric.ball (0 : ℂ) 1 => (e' u).1 - z₀) :=
      (continuous_subtype_val.comp e'.continuous).sub continuous_const
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, Hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := ⟨w, hw⟩)) ε hε
    obtain ⟨δ', hδ', Hδ'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw
    refine ⟨min δ δ', lt_min hδ hδ', fun u hu => ?_⟩
    have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := Hδ' (lt_of_lt_of_le hu (min_le_right _ _))
    have hdu := @Hδ ⟨u, hu1⟩ (lt_of_lt_of_le hu (min_le_left _ _))
    dsimp only [Fb]
    rw [dif_pos hu1, dif_pos hw]
    exact hdu
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  let c₀ : ℂ := Complex.log (Fb 0)
  have hc₀ : Complex.exp c₀ = Fb 0 := Complex.exp_log (hFb_ne 0 h0mem)
  have hlift_r : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∃ G : ℂ → ℂ, ContinuousOn G (Metric.closedBall 0 r) ∧ G 0 = c₀ ∧
        ∀ w ∈ Metric.closedBall (0 : ℂ) r, Complex.exp (G w) = Fb w := by
    intro r hr0 hr1
    have hsub : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ∀ t ∈ Icc (0 : ℝ) 1,
        (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun w hw t ht => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hw' : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) (lt_of_le_of_lt hw' hr1)
    have hFc : ContinuousOn (fun p : ℂ × ℝ => Fb ((p.2 : ℂ) * p.1))
        (Metric.closedBall 0 r ×ˢ Icc 0 1) := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (f := fun q : ℂ × ℝ => (q.2 : ℂ) * q.1)
        (hFb_ca _ (hsub p.1 hp.1 p.2 hp.2))
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousWithinAt)
    obtain ⟨G, hGc, hG0, hGe⟩ := exists_exp_lift_param (isCompact_closedBall (0 : ℂ) r) hFc
      (fun w hw t ht => hFb_ne _ (hsub w hw t ht)) (g₀ := fun _ => c₀) continuousOn_const
      (fun w _ => by simpa using hc₀)
    have h0r : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := mem_closedBall_self hr0
    have hG0t : EqOn (fun t : ℝ => G (0, t)) (fun _ => c₀) (Icc 0 1) :=
      eq_of_continuousOn_exp_eq isPreconnected_Icc
        (hGc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨h0r, ht⟩))
        continuousOn_const
        (fun t ht => by simpa [hc₀] using hGe 0 h0r t ht)
        ⟨le_rfl, zero_le_one⟩ (hG0 0 h0r)
    exact ⟨fun w => G (w, 1),
      hGc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun w hw => ⟨hw, zero_le_one, le_rfl⟩),
      hG0t ⟨zero_le_one, le_rfl⟩,
      fun w hw => by simpa using hGe w hw 1 ⟨zero_le_one, le_rfl⟩⟩
  let Gb : ℂ → ℂ := fun w =>
    if hw : w ∈ Metric.ball (0 : ℂ) 1 then
      let r : ℝ := (‖w‖ + 1) / 2
      (hlift_r r (by dsimp [r]; linarith [norm_nonneg w])
        (by dsimp [r]; linarith [mem_ball_zero_iff.mp hw])).choose w
    else 0
  have hGb_eq : ∀ r (hr0 : 0 ≤ r) (hr1 : r < 1),
      EqOn Gb (hlift_r r hr0 hr1).choose (Metric.closedBall 0 r) := by
    intro r hr0 hr1 w hw
    have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hwr hr1)
    simp only [Gb, dif_pos hw1]
    set r' : ℝ := (‖w‖ + 1) / 2
    have hr'0 : 0 ≤ r' := by dsimp [r']; linarith [norm_nonneg w]
    have hr'1 : r' < 1 := by dsimp [r']; linarith [mem_ball_zero_iff.mp hw1]
    obtain ⟨hG1c, hG10, hG1e⟩ := (hlift_r r' hr'0 hr'1).choose_spec
    obtain ⟨hG2c, hG20, hG2e⟩ := (hlift_r r hr0 hr1).choose_spec
    let ρ := min r r'
    have hρ0 : 0 ≤ ρ := le_min hr0 hr'0
    have hwρ : w ∈ Metric.closedBall 0 ρ :=
      mem_closedBall_zero_iff.mpr (le_min hwr (by dsimp [r']; linarith [mem_ball_zero_iff.mp hw1]))
    exact eq_of_continuousOn_exp_eq (convex_closedBall (0 : ℂ) ρ).isPreconnected
      (hG1c.mono (closedBall_subset_closedBall (min_le_right _ _)))
      (hG2c.mono (closedBall_subset_closedBall (min_le_left _ _)))
      (fun u hu => by
        rw [hG1e u (closedBall_subset_closedBall (min_le_right _ _) hu),
            hG2e u (closedBall_subset_closedBall (min_le_left _ _) hu)])
      (mem_closedBall_self hρ0) (hG10.trans hG20.symm) hwρ
  have hGb_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (Gb w) = Fb w := fun w hw => by
    let r := (‖w‖ + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg w]
    have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hw]
    have hwr : w ∈ Metric.closedBall 0 r :=
      mem_closedBall_zero_iff.mpr (by dsimp [r]; linarith [mem_ball_zero_iff.mp hw])
    rw [hGb_eq r hr0 hr1 hwr]
    exact (hlift_r r hr0 hr1).choose_spec.2.2 w hwr
  have hGb_ca : ∀ w ∈ Metric.ball (0 : ℂ) 1, ContinuousAt Gb w := fun w hw => by
    let r := (‖w‖ + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg w]
    have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hw]
    have hwb : w ∈ Metric.ball 0 r :=
      mem_ball_zero_iff.mpr (by dsimp [r]; linarith [mem_ball_zero_iff.mp hw])
    have hGc := (hlift_r r hr0 hr1).choose_spec.1.continuousAt
      (closedBall_mem_nhds_of_mem hwb)
    exact hGc.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwb) (fun u hu =>
        hGb_eq r hr0 hr1 (ball_subset_closedBall hu)))
  let g : ℂ → ℂ := fun z => if hz : z ∈ U' then Gb (e ⟨z, hz⟩).1 else 0
  refine ⟨g, fun z hz => ?_⟩
  have hgc : ContinuousAt g z := by
    have h1 : ContinuousAt Gb (e ⟨z, hz⟩).1 := hGb_ca _ (e ⟨z, hz⟩).2
    rw [Metric.continuousAt_iff] at h1 ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, H₁⟩ := h1 ε hε
    have hec : Continuous (fun u : U' => (e u).1) := continuous_subtype_val.comp e.continuous
    obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousAt_iff.mp (hec.continuousAt (x := ⟨z, hz⟩)) δ₁ hδ₁
    obtain ⟨δ₃, hδ₃, H₃⟩ := Metric.isOpen_iff.mp hU' z hz
    refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun u hu => ?_⟩
    have hu' : u ∈ U' := H₃ (lt_of_lt_of_le hu (min_le_right _ _))
    simpa [g, dif_pos hz, dif_pos hu'] using
      H₁ (@H₂ ⟨u, hu'⟩ (lt_of_lt_of_le hu (min_le_left _ _)))
  have hexp : ∀ᶠ u in 𝓝 z, Complex.exp (g u) = u - z₀ := by
    filter_upwards [hU'.mem_nhds hz] with u hu
    simp only [g, dif_pos hu, hGb_exp _ (e ⟨u, hu⟩).2, Fb, dif_pos (e ⟨u, hu⟩).2, e']
    exact congrArg (fun v : U' => v.1 - z₀) (e.symm_apply_apply ⟨u, hu⟩)
  have hd := hasDerivAt_of_exp_eq hgc ((hasDerivAt_id z).sub_const z₀) hexp
  simpa [one_div] using hd

private def rectBoundaryInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f (x + y₁ * I)) - (∫ x in x₁..x₂, f (x + y₂ * I))) +
    I * (∫ y in y₁..y₂, f (x₂ + y * I)) - I * (∫ y in y₁..y₂, f (x₁ + y * I))

private lemma rectBoundaryInt_center_inv (z₀ : ℂ) {h : ℝ} (hh : 0 < h) :
    rectBoundaryInt (fun z => (z - z₀)⁻¹) (z₀.re - h) (z₀.re + h) (z₀.im - h) (z₀.im + h) =
      2 * Real.pi * I := by
  have hlog_diff : Complex.log ((h : ℂ) + (h : ℂ) * I) -
      Complex.log ((h : ℂ) + ((-h : ℝ) : ℂ) * I) = (Real.pi / 2 : ℝ) * I := by
    apply Complex.ext
    · have hn : ‖(h : ℂ) + (h : ℂ) * I‖ = ‖(h : ℂ) + ((-h : ℝ) : ℂ) * I‖ := by
        rw [← Complex.norm_conj]; simp
      simp [Complex.log_re, hn]
    · rw [Complex.sub_im, Complex.log_im, Complex.log_im, arg_of_pos_re hh h,
        arg_of_pos_re hh (-h), neg_div, div_self hh.ne', Real.arctan_neg, Real.arctan_one]
      simp; ring
  have hcore : (∫ t in (-h)..h, ((h : ℂ) + (t : ℂ) * I)⁻¹) = (Real.pi / 2 : ℝ) := by
    let F : ℝ → ℂ := fun t => -I * Complex.log ((h : ℂ) + (t : ℂ) * I)
    have hne : ∀ t : ℝ, (h : ℂ) + (t : ℂ) * I ∈ Complex.slitPlane := fun t =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hh]))
    have hFd : ∀ t ∈ Set.uIcc (-h) h, HasDerivAt F (((h : ℂ) + (t : ℂ) * I)⁻¹) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => (h : ℂ) + (u : ℂ) * I) I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (h : ℂ)
      have hd := ((Complex.hasDerivAt_log (hne t)).comp t h1).const_mul (-I)
      have he : -I * (((h : ℂ) + (t : ℂ) * I)⁻¹ * I) = ((h : ℂ) + (t : ℂ) * I)⁻¹ := by
        linear_combination -((h : ℂ) + (t : ℂ) * I)⁻¹ * Complex.I_mul_I
      rwa [he] at hd
    have hint : IntervalIntegrable (fun t : ℝ => ((h : ℂ) + (t : ℂ) * I)⁻¹) volume (-h) h :=
      ContinuousOn.intervalIntegrable fun t _ =>
        ((by fun_prop : Continuous fun u : ℝ => (h : ℂ) + (u : ℂ) * I).continuousAt.inv₀
          (Complex.slitPlane_ne_zero (hne t))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint]
    dsimp only [F]
    rw [show -I * Complex.log ((h : ℂ) + (h : ℂ) * I) -
        -I * Complex.log ((h : ℂ) + ((-h : ℝ) : ℂ) * I) =
        -I * (Complex.log ((h : ℂ) + (h : ℂ) * I) -
          Complex.log ((h : ℂ) + ((-h : ℝ) : ℂ) * I)) by ring, hlog_diff]
    linear_combination -((Real.pi / 2 : ℝ) : ℂ) * Complex.I_mul_I
  have hcore_neg : (∫ t in (-h)..h, ((h : ℂ) + ((-t : ℝ) : ℂ) * I)⁻¹) = (Real.pi / 2 : ℝ) := by
    have hn := intervalIntegral.integral_comp_neg
      (fun t : ℝ => ((h : ℂ) + (t : ℂ) * I)⁻¹) (a := -h) (b := h)
    rw [neg_neg] at hn
    simpa using hn.trans hcore
  have hbot : (∫ x in (z₀.re - h)..(z₀.re + h), ((x : ℂ) + (z₀.im - h : ℝ) * I - z₀)⁻¹) =
      (Real.pi / 2 : ℝ) * I := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => I * ((h : ℂ) + (t : ℂ) * I)⁻¹) z₀.re (a := z₀.re - h) (b := z₀.re + h)
    simp only [add_sub_cancel_left, show z₀.re - h - z₀.re = -h by ring,
      intervalIntegral.integral_const_mul, hcore] at hshift
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * I = I * ((Real.pi / 2 : ℝ) : ℂ) by ring,
      ← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : (x : ℂ) + (z₀.im - h : ℝ) * I - z₀ = (-I) * ((h : ℂ) + ((x - z₀.re : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    rw [this, mul_inv_rev, inv_neg, inv_I, neg_neg, mul_comm]
  have htop : (∫ x in (z₀.re - h)..(z₀.re + h), ((x : ℂ) + (z₀.im + h : ℝ) * I - z₀)⁻¹) =
      -((Real.pi / 2 : ℝ) * I) := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => (-I) * ((h : ℂ) + ((-t : ℝ) : ℂ) * I)⁻¹) z₀.re
      (a := z₀.re - h) (b := z₀.re + h)
    simp only [add_sub_cancel_left, show z₀.re - h - z₀.re = -h by ring,
      intervalIntegral.integral_const_mul, hcore_neg] at hshift
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * I) = -I * ((Real.pi / 2 : ℝ) : ℂ) by ring,
      ← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : (x : ℂ) + (z₀.im + h : ℝ) * I - z₀ = I * ((h : ℂ) + ((-(x - z₀.re) : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [sub_eq_add_neg, add_comm, add_assoc]
    rw [this, mul_inv_rev, inv_I, mul_comm]
  have hright : I * (∫ y in (z₀.im - h)..(z₀.im + h), ((z₀.re + h : ℝ) + (y : ℂ) * I - z₀)⁻¹) =
      (Real.pi / 2 : ℝ) * I := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => ((h : ℂ) + (t : ℂ) * I)⁻¹) z₀.im (a := z₀.im - h) (b := z₀.im + h)
    simp only [add_sub_cancel_left, show z₀.im - h - z₀.im = -h by ring, hcore] at hshift
    rw [mul_comm _ I]; congr 1; rw [← hshift]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have : ((z₀.re + h : ℝ) : ℂ) + (y : ℂ) * I - z₀ = (h : ℂ) + ((y - z₀.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [sub_eq_add_neg, add_comm, add_assoc]
    rw [this]
  have hleft : I * (∫ y in (z₀.im - h)..(z₀.im + h), ((z₀.re - h : ℝ) + (y : ℂ) * I - z₀)⁻¹) =
      -((Real.pi / 2 : ℝ) * I) := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => -((h : ℂ) + ((-t : ℝ) : ℂ) * I)⁻¹) z₀.im (a := z₀.im - h) (b := z₀.im + h)
    simp only [add_sub_cancel_left, show z₀.im - h - z₀.im = -h by ring,
      intervalIntegral.integral_neg, hcore_neg] at hshift
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * I) = I * -((Real.pi / 2 : ℝ) : ℂ) by ring, ← hshift,
      ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    have : ((z₀.re - h : ℝ) : ℂ) + (y : ℂ) * I - z₀ =
        -((h : ℂ) + ((-(y - z₀.im) : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm]
    rw [this, inv_neg]
  simp only [rectBoundaryInt, hbot, htop, hright, hleft]
  push_cast; ring

private lemma no_bounded_open_frontier_in_disc {V : Set ℂ} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) {z₀ : ℂ} (hz₀V : z₀ ∈ V) {U' : Set ℂ} (hU'o : IsOpen U')
    (hfr : frontier V ⊆ U') (hz₀U : z₀ ∉ U')
    (hdisc : Nonempty (U' ≃ₜ Metric.ball (0 : ℂ) 1)) : False := by
  obtain ⟨g, hg⟩ := exists_prim_sub_inv_of_homeo_ball hU'o hdisc hz₀U
  have hfr_cp : IsCompact (frontier V) := hVb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hsep : ∃ δ > (0 : ℝ), ∀ w ∈ frontier V, Metric.ball w δ ⊆ U' := by
    by_cases hne : (frontier V).Nonempty
    · have hcont : ContinuousOn (fun w => Metric.infDist w U'ᶜ) (frontier V) :=
        (Metric.continuous_infDist_pt U'ᶜ).continuousOn
      obtain ⟨w₀, hw₀, hmin⟩ := hfr_cp.exists_isMinOn hne hcont
      have hpos : 0 < Metric.infDist w₀ U'ᶜ :=
        (hU'o.isClosed_compl.notMem_iff_infDist_pos ⟨z₀, hz₀U⟩).mp (fun h => h (hfr hw₀))
      refine ⟨Metric.infDist w₀ U'ᶜ, hpos, fun w hw u hu => ?_⟩
      by_contra hu'
      have h1 : Metric.infDist w U'ᶜ ≤ dist u w := by
        rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hu'
      have h2 : Metric.infDist w₀ U'ᶜ ≤ Metric.infDist w U'ᶜ := hmin hw
      linarith [mem_ball.mp hu]
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun _ hw => by simp [hne] at hw⟩
  obtain ⟨δ₁, hδ₁, Hδ₁⟩ := hsep
  obtain ⟨δ₂, hδ₂, Hδ₂⟩ := Metric.isOpen_iff.mp hVo z₀ hz₀V
  let h : ℝ := min δ₁ δ₂ / 10
  have hh : 0 < h := by positivity
  let xc : ℤ → ℝ := fun i => z₀.re + (2 * (i : ℝ) - 1) * h
  let yc : ℤ → ℝ := fun j => z₀.im + (2 * (j : ℝ) - 1) * h
  let cell : ℤ × ℤ → Set ℂ := fun p =>
    Icc (xc p.1) (xc (p.1 + 1)) ×ℂ Icc (yc p.2) (yc (p.2 + 1))
  have hxc_step : ∀ i : ℤ, xc (i + 1) = xc i + 2 * h := fun i => by simp [xc]; ring
  have hyc_step : ∀ j : ℤ, yc (j + 1) = yc j + 2 * h := fun j => by simp [yc]; ring
  obtain ⟨R, hR⟩ := hVb.isCompact_closure.isBounded.subset_ball z₀
  obtain ⟨N, hN⟩ := exists_nat_gt (R / (2 * h) + 2)
  let B : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  let Q : Finset (ℤ × ℤ) := B.filter fun p => (cell p ∩ closure V).Nonempty
  have hmemQ : ∀ p : ℤ × ℤ, p ∈ Q ↔ (cell p ∩ closure V).Nonempty := by
    intro p
    simp only [Q, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨w, hwcell, hwcl⟩
    have hwd : ‖w - z₀‖ < R := mem_ball_iff_norm.mp (hR hwcl)
    have hre : |w.re - z₀.re| < R := lt_of_le_of_lt (by simpa using abs_re_le_norm (w - z₀)) hwd
    have him : |w.im - z₀.im| < R := lt_of_le_of_lt (by simpa using abs_im_le_norm (w - z₀)) hwd
    have hN' : R < (2 * (N : ℝ) - 3) * h := by
      have := (mul_lt_mul_of_pos_right hN (by positivity : 0 < 2 * h))
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at this; linarith
    have hi1 : (-(N : ℤ) : ℝ) ≤ p.1 := by
      have := hwcell.1.2; rw [hxc_step] at this; dsimp [xc] at this; push_cast
      nlinarith [(abs_lt.mp hre).1, hh]
    have hi2 : (p.1 : ℝ) ≤ N := by
      have := hwcell.1.1; dsimp [xc] at this; nlinarith [(abs_lt.mp hre).2, hh]
    have hj1 : (-(N : ℤ) : ℝ) ≤ p.2 := by
      have := hwcell.2.2; rw [hyc_step] at this; dsimp [yc] at this; push_cast
      nlinarith [(abs_lt.mp him).1, hh]
    have hj2 : (p.2 : ℝ) ≤ N := by
      have := hwcell.2.1; dsimp [yc] at this; nlinarith [(abs_lt.mp him).2, hh]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩⟩
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ Q := (hmemQ (0, 0)).mpr ⟨z₀,
    ⟨⟨by simp [xc]; linarith, by simp [xc]; linarith⟩,
     ⟨by simp [yc]; linarith, by simp [yc]; linarith⟩⟩, subset_closure hz₀V⟩
  -- Sum of boundary integrals over Q equals 2πI
  have hsum_2pi : ∑ p ∈ Q,
      rectBoundaryInt (fun z => (z - z₀)⁻¹) (xc p.1) (xc (p.1 + 1)) (yc p.2) (yc (p.2 + 1)) =
      2 * Real.pi * I := by
    rw [Finset.sum_eq_single (0, 0)]
    · have hx0 : xc 0 = z₀.re - h := by simp [xc]; ring
      have hx1 : xc (0 + 1) = z₀.re + h := by simp [xc]; ring
      have hy0 : yc 0 = z₀.im - h := by simp [yc]; ring
      have hy1 : yc (0 + 1) = z₀.im + h := by simp [yc]; ring
      rw [hx0, hx1, hy0, hy1]
      exact rectBoundaryInt_center_inv z₀ hh
    · intro p _ hp0
      have hz₀_not : z₀ ∉ cell p := by
        intro hmem
        have hi : p.1 = 0 := by
          have h1 := hmem.1.1; have h2 := hmem.1.2
          simp only [xc, Int.cast_add, Int.cast_one] at h1 h2
          have ha : (p.1 : ℝ) < 1 := by nlinarith
          have hb : (-1 : ℝ) < p.1 := by nlinarith
          have : p.1 < (1 : ℤ) := by exact_mod_cast ha
          have : (-1 : ℤ) < p.1 := by exact_mod_cast hb
          omega
        have hj : p.2 = 0 := by
          have h1 := hmem.2.1; have h2 := hmem.2.2
          simp only [yc, Int.cast_add, Int.cast_one] at h1 h2
          have ha : (p.2 : ℝ) < 1 := by nlinarith
          have hb : (-1 : ℝ) < p.2 := by nlinarith
          have : p.2 < (1 : ℤ) := by exact_mod_cast ha
          have : (-1 : ℤ) < p.2 := by exact_mod_cast hb
          omega
        exact hp0 (Prod.ext hi hj)
      have hdiff : DifferentiableOn ℂ (fun z => (z - z₀)⁻¹)
          (Set.uIcc (xc p.1) (xc (p.1 + 1)) ×ℂ Set.uIcc (yc p.2) (yc (p.2 + 1))) := by
        rw [Set.uIcc_of_le (by rw [hxc_step]; linarith),
            Set.uIcc_of_le (by rw [hyc_step]; linarith)]
        intro z hz
        exact ((differentiableAt_id.sub (differentiableAt_const z₀)).inv
          (sub_ne_zero.mpr fun heq =>
            hz₀_not (by change z = z₀ at heq; rwa [← heq]))).differentiableWithinAt
      have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun z => (z - z₀)⁻¹)
        ((xc p.1 : ℂ) + (yc p.2 : ℂ) * I) ((xc (p.1 + 1) : ℂ) + (yc (p.2 + 1) : ℂ) * I)
        (by simpa using hdiff)
      simpa [rectBoundaryInt] using this
    · exact fun hc => False.elim (hc h00)
  -- Helper: if cell p ∈ Q and cell q ∉ Q are adjacent (sharing a point), both lie in U'
  have hcell_sub_U' : ∀ p q : ℤ × ℤ, p ∈ Q → q ∉ Q →
      |p.1 - q.1| + |p.2 - q.2| ≤ 1 → cell p ⊆ U' := by
    intro p q hp hq hadj z hz
    obtain ⟨w₁, hw₁c, hw₁v⟩ := (hmemQ p).mp hp
    have hq_empty := mt (hmemQ q).mpr hq
    rw [Set.not_nonempty_iff_eq_empty] at hq_empty
    let w₂ : ℂ := (xc q.1 : ℂ) + (yc q.2 : ℂ) * I
    have hw₂c : w₂ ∈ cell q :=
      ⟨⟨by simp [w₂], by simp [w₂, hxc_step]; linarith⟩,
       ⟨by simp [w₂], by simp [w₂, hyc_step]; linarith⟩⟩
    have hw₂_not : w₂ ∉ closure V := fun hm =>
      Set.eq_empty_iff_forall_notMem.mp hq_empty w₂ ⟨hw₂c, hm⟩
    -- By connectedness of [0, 1], some point w on segment [w₁, w₂] lies in frontier V
    let seg : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | seg t ∈ closure V}
    let ts : ℝ := sSup S
    have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [seg] using hw₁v⟩
    have hSbdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    have ht_mem : ts ∈ Icc (0 : ℝ) 1 :=
      ⟨le_csSup hSbdd hS0, csSup_le ⟨0, hS0⟩ fun _ ht => ht.1.2⟩
    have hseg_cl : seg ts ∈ closure V := by
      have hSc : IsClosed S := isClosed_Icc.inter
        (isClosed_closure.preimage (by fun_prop : Continuous seg))
      exact (hSc.csSup_mem ⟨0, hS0⟩ hSbdd).2
    have hseg_not_V : seg ts ∉ V := by
      intro hV
      have ht1 : ts < 1 :=
        lt_of_le_of_ne ht_mem.2 fun he => hw₂_not (by simpa [seg, he] using hseg_cl)
      obtain ⟨ε, hε, Hε⟩ := Metric.isOpen_iff.mp (hVo.preimage (by fun_prop : Continuous seg)) ts hV
      let t' := min (ts + ε / 2) 1
      have ht'S : t' ∈ S := ⟨⟨le_min (by linarith [ht_mem.1]) zero_le_one, min_le_right _ _⟩,
        subset_closure (Hε (by
          change |min (ts + ε / 2) 1 - ts| < ε
          rw [abs_of_nonneg (sub_nonneg.mpr (le_min (by linarith) ht1.le))]
          exact lt_of_le_of_lt (sub_le_sub_right (min_le_left _ _) _) (by linarith)))⟩
      have := le_csSup hSbdd ht'S
      have : ts < t' := lt_min (by linarith) ht1
      linarith
    have hseg_fr : seg ts ∈ frontier V := ⟨hseg_cl, by rwa [hVo.interior_eq]⟩
    -- Estimate dist z (seg ts) ≤ dist z w₁ + dist w₁ w₂ ≤ 4h + 8h? Careful: ≤ 9h < δ₁!
    have hdp : ∀ u ∈ cell p, ∀ v ∈ cell p, ‖u - v‖ ≤ 4 * h := fun u hu v hv => by
      have h1 : |u.re - v.re| ≤ 2 * h := by
        have := hu.1.1; have := hu.1.2; have := hv.1.1; have := hv.1.2
        rw [hxc_step] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |u.im - v.im| ≤ 2 * h := by
        have := hu.2.1; have := hu.2.2; have := hv.2.1; have := hv.2.2
        rw [hyc_step] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖u - v‖ ≤ |u.re - v.re| + |u.im - v.im| := by
            simpa using Complex.norm_le_abs_re_add_abs_im (u - v)
        _ ≤ 4 * h := by linarith
    have hd12 : ‖w₁ - w₂‖ ≤ 6 * h := by
      have hdx : |(p.1 : ℝ) - q.1| ≤ 1 := by
        exact_mod_cast (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hadj)
      have hdy : |(p.2 : ℝ) - q.2| ≤ 1 := by
        exact_mod_cast (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hadj)
      have h1 : |w₁.re - w₂.re| ≤ 4 * h := by
        have a := hw₁c.1.1; have b := hw₁c.1.2; rw [hxc_step] at b
        have : |xc p.1 - xc q.1| ≤ 2 * h := by
          simp only [xc]; rw [show z₀.re + (2 * (p.1 : ℝ) - 1) * h -
            (z₀.re + (2 * (q.1 : ℝ) - 1) * h) = 2 * ((p.1 : ℝ) - q.1) * h by ring,
            abs_mul, abs_mul, abs_two, abs_of_pos hh]
          nlinarith
        have hw2re : w₂.re = xc q.1 := by simp [w₂]
        rw [hw2re]
        rw [abs_le] at this ⊢; constructor <;> linarith
      have h2 : |w₁.im - w₂.im| ≤ 4 * h := by
        have a := hw₁c.2.1; have b := hw₁c.2.2; rw [hyc_step] at b
        have : |yc p.2 - yc q.2| ≤ 2 * h := by
          simp only [yc]; rw [show z₀.im + (2 * (p.2 : ℝ) - 1) * h -
            (z₀.im + (2 * (q.2 : ℝ) - 1) * h) = 2 * ((p.2 : ℝ) - q.2) * h by ring,
            abs_mul, abs_mul, abs_two, abs_of_pos hh]
          nlinarith
        simp only [w₂, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        rw [abs_le] at this ⊢; constructor <;> linarith
      have hsum : |(p.1 : ℝ) - q.1| + |(p.2 : ℝ) - q.2| ≤ 1 := by exact_mod_cast hadj
      have h12 : |xc p.1 - xc q.1| + |yc p.2 - yc q.2| ≤ 2 * h := by
        have ex : xc p.1 - xc q.1 = 2 * h * ((p.1 : ℝ) - q.1) := by simp [xc]; ring
        have ey : yc p.2 - yc q.2 = 2 * h * ((p.2 : ℝ) - q.2) := by simp [yc]; ring
        rw [ex, ey, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hh]
        nlinarith
      have hr1 : |w₁.re - w₂.re| ≤ |xc p.1 - xc q.1| + 2 * h := by
        have a := hw₁c.1.1; have b := hw₁c.1.2; rw [hxc_step] at b
        have : w₁.re - w₂.re = (w₁.re - xc p.1) + (xc p.1 - xc q.1) := by simp [w₂]
        rw [this]; refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith)]; linarith
      have hr2 : |w₁.im - w₂.im| ≤ |yc p.2 - yc q.2| + 2 * h := by
        have a := hw₁c.2.1; have b := hw₁c.2.2; rw [hyc_step] at b
        have : w₁.im - w₂.im = (w₁.im - yc p.2) + (yc p.2 - yc q.2) := by simp [w₂]
        rw [this]; refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖w₁ - w₂‖ ≤ |w₁.re - w₂.re| + |w₁.im - w₂.im| := by
            simpa using Complex.norm_le_abs_re_add_abs_im (w₁ - w₂)
        _ ≤ 6 * h := by linarith
    -- Make h = min δ₁ δ₂ / 12? Even here: dist z (seg ts) ≤ 4h + 6h = 10h; use < via min / 10:
    -- Refine dist z w₁: |z.re - w₁.re| ≤ 2h, |z.im - w₁.im| ≤ 2h, √(4+4)h = 2√2 h < 3h!
    have hdp_strict : ‖z - w₁‖ < 4 * h := by
      have h1 : |z.re - w₁.re| ≤ 2 * h := by
        have := hz.1.1; have := hz.1.2; have := hw₁c.1.1; have := hw₁c.1.2
        rw [hxc_step] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |z.im - w₁.im| ≤ 2 * h := by
        have := hz.2.1; have := hz.2.2; have := hw₁c.2.1; have := hw₁c.2.2
        rw [hyc_step] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : ‖z - w₁‖ ^ 2 ≤ 8 * h ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have h2hp : 0 < 2 * h := by linarith
        have s1 : (z.re - w₁.re) ^ 2 ≤ (2 * h) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos h2hp])
        have s2 : (z.im - w₁.im) ^ 2 ≤ (2 * h) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos h2hp])
        nlinarith
      nlinarith [norm_nonneg (z - w₁), sq_nonneg h]
    have hdseg : ‖z - seg ts‖ < δ₁ := by
      have heq : z - seg ts = (z - w₁) + (ts : ℂ) * (w₁ - w₂) := by simp [seg]; ring
      rw [heq]
      calc ‖(z - w₁) + (ts : ℂ) * (w₁ - w₂)‖
          ≤ ‖z - w₁‖ + ‖(ts : ℂ) * (w₁ - w₂)‖ := norm_add_le _ _
        _ = ‖z - w₁‖ + ts * ‖w₁ - w₂‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_mem.1]
        _ < 4 * h + 1 * (6 * h) := by
            have : ts * ‖w₁ - w₂‖ ≤ 1 * (6 * h) :=
              mul_le_mul ht_mem.2 hd12 (norm_nonneg _) zero_le_one
            linarith
        _ = min δ₁ δ₂ := by simp [h]; ring
        _ ≤ δ₁ := min_le_left _ _
    exact Hδ₁ (seg ts) hseg_fr (mem_ball_iff_norm.mpr hdseg)
  -- Replace each edge integral by g(end) - g(start) when on boundary, and cancel interior pairs!
  let hInt : ℤ × ℤ → ℂ := fun p =>
    if (p ∈ Q) = ((p.1, p.2 - 1) ∈ Q) then
      g ((xc (p.1 + 1) : ℂ) + (yc p.2 : ℂ) * I) - g ((xc p.1 : ℂ) + (yc p.2 : ℂ) * I)
    else ∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹
  have hhInt_eq_g : ∀ p : ℤ × ℤ,
      hInt p = g ((xc (p.1 + 1) : ℂ) + (yc p.2 : ℂ) * I) -
        g ((xc p.1 : ℂ) + (yc p.2 : ℂ) * I) := by
    intro p
    dsimp only [hInt]
    split_ifs with heq
    · rfl
    · have hUsub : ∀ x ∈ Icc (xc p.1) (xc (p.1 + 1)),
          (x : ℂ) + (yc p.2 : ℂ) * I ∈ U' := by
        intro x hx
        by_cases hp : p ∈ Q
        · have hq : (p.1, p.2 - 1) ∉ Q := fun hq => heq (by simp [hp, hq])
          exact hcell_sub_U' p (p.1, p.2 - 1) hp hq (by simp)
            ⟨by simpa using hx, by simp [hyc_step, hh.le]⟩
        · have hq : (p.1, p.2 - 1) ∈ Q := by
            by_contra hq; exact heq (by simp [hp, hq])
          exact hcell_sub_U' (p.1, p.2 - 1) p hq hp (by simp)
            ⟨by simpa using hx, by
              change ((x : ℂ) + (yc p.2 : ℂ) * I).im ∈ Icc (yc (p.2 - 1)) (yc (p.2 - 1 + 1))
              have him : ((x : ℂ) + (yc p.2 : ℂ) * I).im = yc p.2 := by simp
              have hst := hyc_step (p.2 - 1); rw [sub_add_cancel] at hst
              rw [him, sub_add_cancel]; exact ⟨by linarith, le_rfl⟩⟩
      have hle : xc p.1 ≤ xc (p.1 + 1) := by rw [hxc_step]; linarith
      have hFd : ∀ x ∈ Set.uIcc (xc p.1) (xc (p.1 + 1)),
          HasDerivAt (fun u : ℝ => g ((u : ℂ) + (yc p.2 : ℂ) * I))
            (((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹) x := fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + (yc p.2 : ℂ) * I) 1 x := by
          simpa using (hasDerivAt_id x).ofReal_comp.add_const ((yc p.2 : ℂ) * I)
        have hd := (hg _ (hUsub x hx)).comp x h1
        rw [mul_one] at hd; exact hd
      have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹)
          volume (xc p.1) (xc (p.1 + 1)) :=
        ContinuousOn.intervalIntegrable fun x hx => by
          rw [Set.uIcc_of_le hle] at hx
          exact (by fun_prop : Continuous fun u : ℝ =>
              (u : ℂ) + (yc p.2 : ℂ) * I - z₀).continuousAt.inv₀
            (sub_ne_zero.mpr fun hz => hz₀U (hz ▸ hUsub x hx)) |>.continuousWithinAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint
  have hhoriz_eq : ∑ p ∈ Q,
      ((∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹) -
       (∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc (p.2 + 1) : ℂ) * I - z₀)⁻¹)) =
      ∑ p ∈ Q, (hInt p - hInt (p.1, p.2 + 1)) := by
    let eH : ℤ × ℤ → ℂ := fun p =>
      (∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹) - hInt p
    suffices ∑ p ∈ Q, eH p = ∑ p ∈ Q, eH (p.1, p.2 + 1) by
      have h1 : ∑ p ∈ Q,
          ((∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹) -
           (∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc (p.2 + 1) : ℂ) * I - z₀)⁻¹)) -
          ∑ p ∈ Q, (hInt p - hInt (p.1, p.2 + 1)) =
          (∑ p ∈ Q, eH p) - (∑ p ∈ Q, eH (p.1, p.2 + 1)) := by
        simp only [← Finset.sum_sub_distrib, eH]; congr 1; ext p; ring
      exact sub_eq_zero.mp (h1.trans (sub_eq_zero.mpr this))
    have hzero : ∀ p ∈ Q, (p.1, p.2 - 1) ∉ Q → eH p = 0 := fun p hp hq => by
      simp [eH, hInt, hp, hq]
    have hzero' : ∀ p ∈ Q, (p.1, p.2 + 1) ∉ Q → eH (p.1, p.2 + 1) = 0 := fun p hp hq => by
      simp [eH, hInt, hp, hq]
    have hs1 : ∑ p ∈ Q, eH p = ∑ p ∈ Q with (p.1, p.2 - 1) ∈ Q, eH p :=
      (Finset.sum_filter_of_ne fun p hp hne => by by_contra hq; exact hne (hzero p hp hq)).symm
    have hs2 : ∑ p ∈ Q, eH (p.1, p.2 + 1) = ∑ p ∈ Q with (p.1, p.2 + 1) ∈ Q, eH (p.1, p.2 + 1) :=
      (Finset.sum_filter_of_ne fun p hp hne => by by_contra hq; exact hne (hzero' p hp hq)).symm
    rw [hs1, hs2]
    refine Finset.sum_bij (fun p _ => (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.2, by simpa using hp.1⟩
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (by linarith [heq.2])
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact ⟨(q.1, q.2 + 1), Finset.mem_filter.mpr ⟨hq.2, by simpa using hq.1⟩, by simp⟩
    · intro p _; simp
  -- Symmetrically for vertical edges!
  let vInt : ℤ × ℤ → ℂ := fun p =>
    if (p ∈ Q) = ((p.1 - 1, p.2) ∈ Q) then
      g ((xc p.1 : ℂ) + (yc (p.2 + 1) : ℂ) * I) - g ((xc p.1 : ℂ) + (yc p.2 : ℂ) * I)
    else I * ∫ y in yc p.2..yc (p.2 + 1), ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹
  have hvInt_eq_g : ∀ p : ℤ × ℤ,
      vInt p = g ((xc p.1 : ℂ) + (yc (p.2 + 1) : ℂ) * I) -
        g ((xc p.1 : ℂ) + (yc p.2 : ℂ) * I) := by
    intro p
    dsimp only [vInt]
    split_ifs with heq
    · rfl
    · have hUsub : ∀ y ∈ Icc (yc p.2) (yc (p.2 + 1)),
          (xc p.1 : ℂ) + (y : ℂ) * I ∈ U' := by
        intro y hy
        by_cases hp : p ∈ Q
        · have hq : (p.1 - 1, p.2) ∉ Q := fun hq => heq (by simp [hp, hq])
          exact hcell_sub_U' p (p.1 - 1, p.2) hp hq (by simp)
            ⟨by simp [hxc_step, hh.le], by simpa using hy⟩
        · have hq : (p.1 - 1, p.2) ∈ Q := by
            by_contra hq; exact heq (by simp [hp, hq])
          exact hcell_sub_U' (p.1 - 1, p.2) p hq hp (by simp)
            ⟨by
              change ((xc p.1 : ℂ) + (y : ℂ) * I).re ∈ Icc (xc (p.1 - 1)) (xc (p.1 - 1 + 1))
              have hre : ((xc p.1 : ℂ) + (y : ℂ) * I).re = xc p.1 := by simp
              have hst := hxc_step (p.1 - 1); rw [sub_add_cancel] at hst
              rw [hre, sub_add_cancel]; exact ⟨by linarith, le_rfl⟩,
             by simpa using hy⟩
      have hle : yc p.2 ≤ yc (p.2 + 1) := by rw [hyc_step]; linarith
      have hFd : ∀ y ∈ Set.uIcc (yc p.2) (yc (p.2 + 1)),
          HasDerivAt (fun u : ℝ => (-I) * g ((xc p.1 : ℂ) + (u : ℂ) * I))
            (((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹) y := fun y hy => by
        rw [Set.uIcc_of_le hle] at hy
        have h1 : HasDerivAt (fun u : ℝ => (xc p.1 : ℂ) + (u : ℂ) * I) I y := by
          simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (xc p.1 : ℂ)
        have h2 := ((hg _ (hUsub y hy)).comp y h1).const_mul (-I)
        have he : -I * (((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹ * I) =
            ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹ := by
          linear_combination -((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹ * Complex.I_mul_I
        rwa [he] at h2
      have hint : IntervalIntegrable (fun y : ℝ => ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹)
          volume (yc p.2) (yc (p.2 + 1)) :=
        ContinuousOn.intervalIntegrable fun y hy => by
          rw [Set.uIcc_of_le hle] at hy
          exact (by fun_prop : Continuous fun u : ℝ =>
              (xc p.1 : ℂ) + (u : ℂ) * I - z₀).continuousAt.inv₀
            (sub_ne_zero.mpr fun hz => hz₀U (hz ▸ hUsub y hy)) |>.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint]
      linear_combination -(g ((xc p.1 : ℂ) + (yc (p.2 + 1) : ℂ) * I) -
        g ((xc p.1 : ℂ) + (yc p.2 : ℂ) * I)) * Complex.I_mul_I
  have hvert_eq : ∑ p ∈ Q,
      (I * (∫ y in yc p.2..yc (p.2 + 1), ((xc (p.1 + 1) : ℂ) + (y : ℂ) * I - z₀)⁻¹) -
       I * (∫ y in yc p.2..yc (p.2 + 1), ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹)) =
      ∑ p ∈ Q, (vInt (p.1 + 1, p.2) - vInt p) := by
    let eV : ℤ × ℤ → ℂ := fun p =>
      I * (∫ y in yc p.2..yc (p.2 + 1), ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹) - vInt p
    suffices ∑ p ∈ Q, eV (p.1 + 1, p.2) = ∑ p ∈ Q, eV p by
      have h1 : ∑ p ∈ Q,
          (I * (∫ y in yc p.2..yc (p.2 + 1), ((xc (p.1 + 1) : ℂ) + (y : ℂ) * I - z₀)⁻¹) -
           I * (∫ y in yc p.2..yc (p.2 + 1), ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹)) -
          ∑ p ∈ Q, (vInt (p.1 + 1, p.2) - vInt p) =
          (∑ p ∈ Q, eV (p.1 + 1, p.2)) - (∑ p ∈ Q, eV p) := by
        simp only [← Finset.sum_sub_distrib, eV]; congr 1; ext p; ring
      exact sub_eq_zero.mp (h1.trans (sub_eq_zero.mpr this))
    have hzero : ∀ p ∈ Q, (p.1 - 1, p.2) ∉ Q → eV p = 0 := fun p hp hq => by
      simp [eV, vInt, hp, hq]
    have hzero' : ∀ p ∈ Q, (p.1 + 1, p.2) ∉ Q → eV (p.1 + 1, p.2) = 0 := fun p hp hq => by
      simp [eV, vInt, hp, hq]
    have hs1 : ∑ p ∈ Q, eV (p.1 + 1, p.2) = ∑ p ∈ Q with (p.1 + 1, p.2) ∈ Q, eV (p.1 + 1, p.2) :=
      (Finset.sum_filter_of_ne fun p hp hne => by by_contra hq; exact hne (hzero' p hp hq)).symm
    have hs2 : ∑ p ∈ Q, eV p = ∑ p ∈ Q with (p.1 - 1, p.2) ∈ Q, eV p :=
      (Finset.sum_filter_of_ne fun p hp hne => by by_contra hq; exact hne (hzero p hp hq)).symm
    rw [hs1, hs2]
    refine Finset.sum_bij (fun p _ => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.2, by simpa using hp.1⟩
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext (by linarith [heq.1]) heq.2
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact ⟨(q.1 - 1, q.2), Finset.mem_filter.mpr ⟨hq.2, by simpa using hq.1⟩, by simp⟩
    · intro p _; simp
  have hsum_zero : ∑ p ∈ Q,
      rectBoundaryInt (fun z => (z - z₀)⁻¹) (xc p.1) (xc (p.1 + 1)) (yc p.2) (yc (p.2 + 1)) = 0 :=
        by
    have hsplit : ∑ p ∈ Q,
        rectBoundaryInt (fun z => (z - z₀)⁻¹) (xc p.1) (xc (p.1 + 1)) (yc p.2) (yc (p.2 + 1)) =
        (∑ p ∈ Q, ((∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc p.2 : ℂ) * I - z₀)⁻¹) -
          (∫ x in xc p.1..xc (p.1 + 1), ((x : ℂ) + (yc (p.2 + 1) : ℂ) * I - z₀)⁻¹))) +
        (∑ p ∈ Q, (I * (∫ y in yc p.2..yc (p.2 + 1), ((xc (p.1 + 1) : ℂ) + (y : ℂ) * I - z₀)⁻¹) -
          I * (∫ y in yc p.2..yc (p.2 + 1), ((xc p.1 : ℂ) + (y : ℂ) * I - z₀)⁻¹))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by simp only [rectBoundaryInt]; ring
    rw [hsplit, hhoriz_eq, hvert_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [hhInt_eq_g, hvInt_eq_g]
    ring
  rw [hsum_zero] at hsum_2pi
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    I_ne_zero hsum_2pi.symm

/-! ### Part 2A: Dyadic grid Cauchy theorem and holomorphic square roots on `W` -/

private inductive GridDir : Type
  | right | left | up | down

private def dirStep : GridDir → ℤ × ℤ
  | .right => (1, 0)
  | .left => (-1, 0)
  | .up => (0, 1)
  | .down => (0, -1)

private def dirRev : GridDir → GridDir
  | .right => .left
  | .left => .right
  | .up => .down
  | .down => .up

private def pAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

private def gPt (h : ℝ) (p : ℤ × ℤ) : ℂ := ((p.1 : ℝ) * h : ℝ) + ((p.2 : ℝ) * h : ℝ) * I

private lemma gPt_re (h : ℝ) (p : ℤ × ℤ) : (gPt h p).re = (p.1 : ℝ) * h := by
  rw [gPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

private lemma gPt_im (h : ℝ) (p : ℤ × ℤ) : (gPt h p).im = (p.2 : ℝ) * h := by
  rw [gPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private def cPt (h : ℝ) (p : ℤ × ℤ) : ℂ :=
  (((p.1 : ℝ) + 1 / 2) * h : ℝ) + (((p.2 : ℝ) + 1 / 2) * h : ℝ) * I

private def edgeSet (h : ℝ) (p : ℤ × ℤ) : GridDir → Set ℂ
  | .right => (fun x : ℝ => (x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I) ''
      Icc ((p.1 : ℝ) * h) (((p.1 + 1 : ℤ) : ℝ) * h)
  | .left => (fun x : ℝ => (x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I) ''
      Icc (((p.1 - 1 : ℤ) : ℝ) * h) ((p.1 : ℝ) * h)
  | .up => (fun y : ℝ => ((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I) ''
      Icc ((p.2 : ℝ) * h) (((p.2 + 1 : ℤ) : ℝ) * h)
  | .down => (fun y : ℝ => ((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I) ''
      Icc (((p.2 - 1 : ℤ) : ℝ) * h) ((p.2 : ℝ) * h)

private def stepInt (f : ℂ → ℂ) (h : ℝ) (p : ℤ × ℤ) : GridDir → ℂ
  | .right => ∫ x in ((p.1 : ℝ) * h)..(((p.1 + 1 : ℤ) : ℝ) * h),
      f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I)
  | .left => -∫ x in (((p.1 - 1 : ℤ) : ℝ) * h)..((p.1 : ℝ) * h),
      f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I)
  | .up => I * ∫ y in ((p.2 : ℝ) * h)..(((p.2 + 1 : ℤ) : ℝ) * h),
      f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I)
  | .down => -(I * ∫ y in (((p.2 - 1 : ℤ) : ℝ) * h)..((p.2 : ℝ) * h),
      f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))

private def pathEnd : ℤ × ℤ → List GridDir → ℤ × ℤ
  | p, [] => p
  | p, d :: ds => pathEnd (pAdd p (dirStep d)) ds

private def pathIn (W : Set ℂ) (h : ℝ) : ℤ × ℤ → List GridDir → Prop
  | _, [] => True
  | p, d :: ds => edgeSet h p d ⊆ W ∧ pathIn W h (pAdd p (dirStep d)) ds

private def pathInt (f : ℂ → ℂ) (h : ℝ) : ℤ × ℤ → List GridDir → ℂ
  | _, [] => 0
  | p, d :: ds => stepInt f h p d + pathInt f h (pAdd p (dirStep d)) ds

private def hMult : ℤ × ℤ → List GridDir → ℤ × ℤ → ℤ
  | _, [], _ => 0
  | p, d :: ds, q =>
    let cur : ℤ := match d with
      | .right => if p = q then 1 else 0
      | .left => if (p.1 - 1, p.2) = q then -1 else 0
      | _ => 0
    cur + hMult (pAdd p (dirStep d)) ds q

private def vMult : ℤ × ℤ → List GridDir → ℤ × ℤ → ℤ
  | _, [], _ => 0
  | p, d :: ds, q =>
    let cur : ℤ := match d with
      | .up => if p = q then 1 else 0
      | .down => if (p.1, p.2 - 1) = q then -1 else 0
      | _ => 0
    cur + vMult (pAdd p (dirStep d)) ds q

private def pathRev : List GridDir → List GridDir
  | [] => []
  | d :: ds => pathRev ds ++ [dirRev d]

private def pathDouble : List GridDir → List GridDir
  | [] => []
  | d :: ds => d :: d :: pathDouble ds

private lemma pathEnd_append (p : ℤ × ℤ) (l₁ l₂ : List GridDir) :
    pathEnd p (l₁ ++ l₂) = pathEnd (pathEnd p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons d ds ih => exact ih _

private lemma pathIn_append (W : Set ℂ) (h : ℝ) (p : ℤ × ℤ) (l₁ l₂ : List GridDir) :
    pathIn W h p (l₁ ++ l₂) ↔ pathIn W h p l₁ ∧ pathIn W h (pathEnd p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [pathIn, pathEnd]
  | cons d ds ih => simp only [List.cons_append, pathIn, pathEnd, ih, and_assoc]

private lemma pathInt_append (f : ℂ → ℂ) (h : ℝ) (p : ℤ × ℤ) (l₁ l₂ : List GridDir) :
    pathInt f h p (l₁ ++ l₂) = pathInt f h p l₁ + pathInt f h (pathEnd p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [pathInt, pathEnd]
  | cons d ds ih => simp only [List.cons_append, pathInt, pathEnd, ih, add_assoc]

private lemma pAdd_dirRev (p : ℤ × ℤ) (d : GridDir) :
    pAdd (pAdd p (dirStep d)) (dirStep (dirRev d)) = p := by
  cases d <;> simp [pAdd, dirStep, dirRev]

private lemma edgeSet_dirRev (h : ℝ) (p : ℤ × ℤ) (d : GridDir) :
    edgeSet h (pAdd p (dirStep d)) (dirRev d) = edgeSet h p d := by
  cases d <;> simp [edgeSet, pAdd, dirStep, dirRev, sub_eq_add_neg]

private lemma stepInt_dirRev (f : ℂ → ℂ) (h : ℝ) (p : ℤ × ℤ) (d : GridDir) :
    stepInt f h (pAdd p (dirStep d)) (dirRev d) = -stepInt f h p d := by
  cases d <;> simp [stepInt, pAdd, dirStep, dirRev, sub_eq_add_neg]

private lemma pathEnd_rev (p : ℤ × ℤ) (l : List GridDir) :
    pathEnd (pathEnd p l) (pathRev l) = p := by
  induction l generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathEnd, pathRev, pathEnd_append, ih, pAdd_dirRev]

private lemma pathIn_rev {W : Set ℂ} {h : ℝ} {p : ℤ × ℤ} {l : List GridDir}
    (hl : pathIn W h p l) : pathIn W h (pathEnd p l) (pathRev l) := by
  induction l generalizing p with
  | nil => trivial
  | cons d ds ih =>
    simp only [pathRev, pathEnd, pathIn_append]
    refine ⟨ih hl.2, ?_⟩
    rw [pathEnd_rev]
    exact ⟨(edgeSet_dirRev h p d).symm ▸ hl.1, trivial⟩

private lemma pathInt_rev (f : ℂ → ℂ) (h : ℝ) (p : ℤ × ℤ) (l : List GridDir) :
    pathInt f h (pathEnd p l) (pathRev l) = -pathInt f h p l := by
  induction l generalizing p with
  | nil => simp [pathInt, pathRev]
  | cons d ds ih =>
    simp only [pathRev, pathEnd, pathInt_append, ih, pathEnd_rev, pathInt, stepInt_dirRev]
    ring

private lemma pathEnd_double (p : ℤ × ℤ) (l : List GridDir) :
    pathEnd (2 * p.1, 2 * p.2) (pathDouble l) = (2 * (pathEnd p l).1, 2 * (pathEnd p l).2) := by
  induction l generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathDouble, pathEnd]
    have hstep : pAdd (pAdd (2 * p.1, 2 * p.2) (dirStep d)) (dirStep d) =
        (2 * (pAdd p (dirStep d)).1, 2 * (pAdd p (dirStep d)).2) := by
      cases d <;> (simp [pAdd, dirStep]; try omega)
    rw [hstep, ih]

private lemma pathIn_double {W : Set ℂ} {h : ℝ} (hh : 0 < h) {p : ℤ × ℤ} {l : List GridDir}
    (hl : pathIn W h p l) : pathIn W (h / 2) (2 * p.1, 2 * p.2) (pathDouble l) := by
  induction l generalizing p with
  | nil => trivial
  | cons d ds ih =>
    simp only [pathDouble, pathIn]
    have hstep : pAdd (pAdd (2 * p.1, 2 * p.2) (dirStep d)) (dirStep d) =
        (2 * (pAdd p (dirStep d)).1, 2 * (pAdd p (dirStep d)).2) := by
      cases d <;> (simp [pAdd, dirStep]; try omega)
    refine ⟨?_, ?_, hstep.symm ▸ ih hl.2⟩
    · refine Subset.trans ?_ hl.1
      cases d <;> {
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨t, ?_, by push_cast; ring_nf⟩
        push_cast at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      }
    · refine Subset.trans ?_ hl.1
      cases d <;> {
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨t, ?_, by simp [pAdd, dirStep]; ring_nf⟩
        simp only [pAdd, dirStep] at ht
        push_cast at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      }

private lemma pathInt_double {f : ℂ → ℂ} {W : Set ℂ} (hf : ContinuousOn f W) {h : ℝ} (hh : 0 < h)
    {p : ℤ × ℤ} {l : List GridDir} (hl : pathIn W h p l) :
    pathInt f (h / 2) (2 * p.1, 2 * p.2) (pathDouble l) = pathInt f h p l := by
  induction l generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathDouble, pathInt]
    have hstep : pAdd (pAdd (2 * p.1, 2 * p.2) (dirStep d)) (dirStep d) =
        (2 * (pAdd p (dirStep d)).1, 2 * (pAdd p (dirStep d)).2) := by
      cases d <;> (simp [pAdd, dirStep]; try omega)
    rw [hstep, ih hl.2, ← add_assoc]
    congr 1
    cases d with
    | right =>
      simp only [stepInt, pAdd, dirStep]
      have ha : ((2 * p.1 : ℤ) : ℝ) * (h / 2) = (p.1 : ℝ) * h := by push_cast; ring
      have hb : ((2 * p.1 + 1 : ℤ) : ℝ) * (h / 2) = ((p.1 : ℝ) + 1 / 2) * h := by push_cast; ring
      have hc : ((2 * p.1 + 1 + 1 : ℤ) : ℝ) * (h / 2) = ((p.1 + 1 : ℤ) : ℝ) * h := by
        push_cast; ring
      have hy : ((2 * p.2 : ℤ) : ℝ) * (h / 2) = (p.2 : ℝ) * h := by push_cast; ring
      have hy' : ((2 * p.2 + 0 : ℤ) : ℝ) * (h / 2) = (p.2 : ℝ) * h := by push_cast; ring
      rw [ha, hb, hc, hy, hy']
      have hcont : ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I))
          (Icc ((p.1 : ℝ) * h) (((p.1 + 1 : ℤ) : ℝ) * h)) :=
        hf.comp (by fun_prop) (fun x hx => hl.1 ⟨x, hx, rfl⟩)
      have h1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I))
          volume ((p.1 : ℝ) * h) (((p.1 : ℝ) + 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by push_cast; linarith))).intervalIntegrable
      have h2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I))
          volume (((p.1 : ℝ) + 1 / 2) * h) (((p.1 + 1 : ℤ) : ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    | left =>
      simp only [stepInt, pAdd, dirStep]
      have ha : ((2 * p.1 + -1 - 1 : ℤ) : ℝ) * (h / 2) = ((p.1 - 1 : ℤ) : ℝ) * h := by
        push_cast; ring
      have hb : ((2 * p.1 + -1 : ℤ) : ℝ) * (h / 2) = ((p.1 : ℝ) - 1 / 2) * h := by
        push_cast; ring
      have hb' : ((2 * p.1 - 1 : ℤ) : ℝ) * (h / 2) = ((p.1 : ℝ) - 1 / 2) * h := by
        push_cast; ring
      have hc : ((2 * p.1 : ℤ) : ℝ) * (h / 2) = (p.1 : ℝ) * h := by push_cast; ring
      have hy : ((2 * p.2 : ℤ) : ℝ) * (h / 2) = (p.2 : ℝ) * h := by push_cast; ring
      have hy' : ((2 * p.2 + 0 : ℤ) : ℝ) * (h / 2) = (p.2 : ℝ) * h := by push_cast; ring
      rw [ha, hb, hb', hc, hy, hy']
      have hcont : ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I))
          (Icc (((p.1 - 1 : ℤ) : ℝ) * h) ((p.1 : ℝ) * h)) :=
        hf.comp (by fun_prop) (fun x hx => hl.1 ⟨x, hx, rfl⟩)
      have h1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I))
          volume (((p.1 - 1 : ℤ) : ℝ) * h) (((p.1 : ℝ) - 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have h2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I))
          volume (((p.1 : ℝ) - 1 / 2) * h) ((p.1 : ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_left (by push_cast; linarith))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring
    | up =>
      simp only [stepInt, pAdd, dirStep]
      have ha : ((2 * p.2 : ℤ) : ℝ) * (h / 2) = (p.2 : ℝ) * h := by push_cast; ring
      have hb : ((2 * p.2 + 1 : ℤ) : ℝ) * (h / 2) = ((p.2 : ℝ) + 1 / 2) * h := by push_cast; ring
      have hc : ((2 * p.2 + 1 + 1 : ℤ) : ℝ) * (h / 2) = ((p.2 + 1 : ℤ) : ℝ) * h := by
        push_cast; ring
      have hx : ((2 * p.1 : ℤ) : ℝ) * (h / 2) = (p.1 : ℝ) * h := by push_cast; ring
      have hx' : ((2 * p.1 + 0 : ℤ) : ℝ) * (h / 2) = (p.1 : ℝ) * h := by push_cast; ring
      rw [ha, hb, hc, hx, hx', ← mul_add]
      congr 1
      have hcont : ContinuousOn (fun y : ℝ => f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
          (Icc ((p.2 : ℝ) * h) (((p.2 + 1 : ℤ) : ℝ) * h)) :=
        hf.comp (by fun_prop) (fun y hy => hl.1 ⟨y, hy, rfl⟩)
      have h1 : IntervalIntegrable (fun y : ℝ => f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
          volume ((p.2 : ℝ) * h) (((p.2 : ℝ) + 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by push_cast; linarith))).intervalIntegrable
      have h2 : IntervalIntegrable (fun y : ℝ => f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
          volume (((p.2 : ℝ) + 1 / 2) * h) (((p.2 + 1 : ℤ) : ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    | down =>
      simp only [stepInt, pAdd, dirStep]
      have ha : ((2 * p.2 + -1 - 1 : ℤ) : ℝ) * (h / 2) = ((p.2 - 1 : ℤ) : ℝ) * h := by
        push_cast; ring
      have hb : ((2 * p.2 + -1 : ℤ) : ℝ) * (h / 2) = ((p.2 : ℝ) - 1 / 2) * h := by
        push_cast; ring
      have hb' : ((2 * p.2 - 1 : ℤ) : ℝ) * (h / 2) = ((p.2 : ℝ) - 1 / 2) * h := by
        push_cast; ring
      have hc : ((2 * p.2 : ℤ) : ℝ) * (h / 2) = (p.2 : ℝ) * h := by push_cast; ring
      have hx : ((2 * p.1 : ℤ) : ℝ) * (h / 2) = (p.1 : ℝ) * h := by push_cast; ring
      have hx' : ((2 * p.1 + 0 : ℤ) : ℝ) * (h / 2) = (p.1 : ℝ) * h := by push_cast; ring
      rw [ha, hb, hb', hc, hx, hx']
      have hcont : ContinuousOn (fun y : ℝ => f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
          (Icc (((p.2 - 1 : ℤ) : ℝ) * h) ((p.2 : ℝ) * h)) :=
        hf.comp (by fun_prop) (fun y hy => hl.1 ⟨y, hy, rfl⟩)
      have h1 : IntervalIntegrable (fun y : ℝ => f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
          volume (((p.2 - 1 : ℤ) : ℝ) * h) (((p.2 : ℝ) - 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have h2 : IntervalIntegrable (fun y : ℝ => f (((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
          volume (((p.2 : ℝ) - 1 / 2) * h) ((p.2 : ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_left (by push_cast; linarith))).intervalIntegrable
      have := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linear_combination -I * this

private lemma pathInt_eq_sum_mult (f : ℂ → ℂ) (h : ℝ) (p : ℤ × ℤ) (l : List GridDir)
    (N : ℕ) (hsupp : ∀ q, hMult p l q ≠ 0 ∨ vMult p l q ≠ 0 →
      q ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) :
    pathInt f h p l =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
        ((hMult p l q : ℂ) * (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
            f ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I)) +
         (vMult p l q : ℂ) * (I * ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h),
            f (((q.1 : ℝ) * h : ℝ) + (y : ℂ) * I))) := by
  let B := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  -- Prove by induction using a fixed Finset containing all visited vertices and shifts
  suffices ∀ (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (l : List GridDir),
      (∀ q, q ∉ S → hMult p l q = 0 ∧ vMult p l q = 0) →
      pathInt f h p l = ∑ q ∈ S,
        ((hMult p l q : ℂ) * (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
            f ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I)) +
         (vMult p l q : ℂ) * (I * ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h),
            f (((q.1 : ℝ) * h : ℝ) + (y : ℂ) * I))) by
    refine this B p l fun q hq => ?_
    exact ⟨by by_contra h1; exact hq (hsupp q (Or.inl h1)),
           by by_contra h2; exact hq (hsupp q (Or.inr h2))⟩
  clear hsupp p l
  intro S p l
  induction l generalizing p S with
  | nil => intro _; simp [pathInt, hMult, vMult]
  | cons d ds ih =>
    intro hS
    let q₀ : ℤ × ℤ := match d with
      | .right => p | .left => (p.1 - 1, p.2) | .up => p | .down => (p.1, p.2 - 1)
    let S' := insert q₀ S
    have hsum_eq : ∀ (hm vm : ℤ × ℤ → ℤ), (∀ q, q ∉ S → hm q = 0 ∧ vm q = 0) →
        ∑ q ∈ S, ((hm q : ℂ) * (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
            f ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I)) +
          (vm q : ℂ) * (I * ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h),
            f (((q.1 : ℝ) * h : ℝ) + (y : ℂ) * I))) =
        ∑ q ∈ S', ((hm q : ℂ) * (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
            f ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I)) +
          (vm q : ℂ) * (I * ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h),
            f (((q.1 : ℝ) * h : ℝ) + (y : ℂ) * I))) := by
      intro hm vm h0
      refine Finset.sum_subset (Finset.subset_insert q₀ S) fun q _ hq => ?_
      rw [(h0 q hq).1, (h0 q hq).2]; simp
    rw [hsum_eq _ _ hS, pathInt, ih S' (pAdd p (dirStep d)) fun q hq => by
      have hqS : q ∉ S := fun hm => hq (Finset.mem_insert_of_mem hm)
      have hqq : q ≠ q₀ := fun he => hq (he ▸ Finset.mem_insert_self q₀ S)
      have ⟨hh0, hv0⟩ := hS q hqS
      cases d <;> (simp [q₀, hMult, vMult, Ne.symm hqq] at hh0 hv0 hqq ⊢; exact ⟨hh0, hv0⟩)]
    have hq₀ : q₀ ∈ S' := Finset.mem_insert_self q₀ S
    have hite1 : ∀ (r : ℤ × ℤ) (hr : r ∈ S') (g : ℤ × ℤ → ℂ),
        ∑ q ∈ S', ((if r = q then (1 : ℤ) else 0 : ℤ) : ℂ) * g q = g r := fun r hr g => by
      simp [hr]
    have hiten : ∀ (r : ℤ × ℤ) (hr : r ∈ S') (g : ℤ × ℤ → ℂ),
        ∑ q ∈ S', ((if r = q then (-1 : ℤ) else 0 : ℤ) : ℂ) * g q = -g r := fun r hr g => by
      simp [hr]
    cases d
    · simp only [hMult, vMult, stepInt, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hite1 p hq₀]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]; ring
    · simp only [hMult, vMult, stepInt, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hiten (p.1 - 1, p.2) hq₀]
      dsimp only
      have hsc : ((p.1 - 1 : ℤ) : ℝ) * h + (1 : ℤ) * h = (p.1 : ℝ) * h := by push_cast; ring
      rw [hsc]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]; ring
    · simp only [hMult, vMult, stepInt, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hite1 p hq₀]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]; ring
    · simp only [hMult, vMult, stepInt, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hiten (p.1, p.2 - 1) hq₀]
      dsimp only
      have hsc : ((p.2 - 1 : ℤ) : ℝ) * h + (1 : ℤ) * h = (p.2 : ℝ) * h := by push_cast; ring
      rw [hsc]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]; ring

/-- Difference of `(z - w₁)⁻¹ - (z - w₂)⁻¹` integrated along a step, for `w₁ = cPt h q`,
`w₂ = cPt h (q.1, q.2 - 1)` (vertical cut crossing horizontal edge `q` only). -/
private lemma stepInt_diff_horiz (h : ℝ) (hh : 0 < h) (p q : ℤ × ℤ) (d : GridDir) :
    let w₁ := cPt h q
    let w₂ := cPt h (q.1, q.2 - 1)
    let F : ℂ → ℂ := fun z => Complex.log ((z - w₁) / (z - w₂))
    stepInt (fun z => (z - w₁)⁻¹) h p d - stepInt (fun z => (z - w₂)⁻¹) h p d =
      F (gPt h (pAdd p (dirStep d))) - F (gPt h p) +
        (match d with
          | .right => if p = q then 1 else 0
          | .left => if (p.1 - 1, p.2) = q then -1 else 0
          | _ => (0 : ℤ)) * (2 * Real.pi * I) := by
  intro w₁ w₂ F
  have hw_re : w₁.re = ((q.1 : ℝ) + 1 / 2) * h ∧ w₂.re = ((q.1 : ℝ) + 1 / 2) * h := by
    simp [w₁, w₂, cPt]
  have hw_im : w₁.im = ((q.2 : ℝ) + 1 / 2) * h ∧ w₂.im = ((q.2 : ℝ) - 1 / 2) * h := by
    refine ⟨by simp [w₁, cPt], by simp only [w₂, cPt, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
      add_zero, zero_add, Int.cast_sub, Int.cast_one]; ring⟩
  -- Ratio (z - w₁)/(z - w₂) is in slitPlane whenever z is not on the segment [w₂, w₁]
  -- Cleaner: check div_im and div_re directly
  have hslit' : ∀ z : ℂ, (z.re ≠ ((q.1 : ℝ) + 1 / 2) * h ∨
      z.im < ((q.2 : ℝ) - 1 / 2) * h ∨ ((q.2 : ℝ) + 1 / 2) * h < z.im) →
      (z - w₁) / (z - w₂) ∈ Complex.slitPlane ∧ z - w₁ ≠ 0 ∧ z - w₂ ≠ 0 := by
    intro z hz
    have h1 : z - w₁ ≠ 0 := sub_ne_zero.mpr fun he => by
      subst he; rcases hz with hr | hi | hi
      · exact hr hw_re.1
      · linarith [hw_im.1]
      · linarith [hw_im.1]
    have h2 : z - w₂ ≠ 0 := sub_ne_zero.mpr fun he => by
      subst he; rcases hz with hr | hi | hi
      · exact hr hw_re.2
      · linarith [hw_im.2]
      · linarith [hw_im.2]
    refine ⟨Complex.mem_slitPlane_iff.mpr ?_, h1, h2⟩
    have hns : 0 < Complex.normSq (z - w₂) := Complex.normSq_pos.mpr h2
    rcases hz with hre | him | him
    · right
      rw [Complex.div_im]
      have hnum : (z - w₁).im * (z - w₂).re / Complex.normSq (z - w₂) -
          (z - w₁).re * (z - w₂).im / Complex.normSq (z - w₂) =
          (z.re - ((q.1 : ℝ) + 1 / 2) * h) * (-h) / Complex.normSq (z - w₂) := by
        rw [← sub_div]; congr 1
        simp only [Complex.sub_re, Complex.sub_im, hw_re.1, hw_re.2, hw_im.1, hw_im.2]; ring
      rw [hnum]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hre) (neg_ne_zero.mpr hh.ne')) hns.ne'
    · left
      rw [Complex.div_re, ← add_div]
      refine div_pos ?_ hns
      simp only [Complex.sub_re, Complex.sub_im, hw_re.1, hw_re.2, hw_im.1, hw_im.2]
      have : (z.im - ((q.2 : ℝ) + 1 / 2) * h) * (z.im - ((q.2 : ℝ) - 1 / 2) * h) > 0 :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z.re - ((q.1 : ℝ) + 1 / 2) * h)]
    · left
      rw [Complex.div_re, ← add_div]
      refine div_pos ?_ hns
      simp only [Complex.sub_re, Complex.sub_im, hw_re.1, hw_re.2, hw_im.1, hw_im.2]
      have : (z.im - ((q.2 : ℝ) + 1 / 2) * h) * (z.im - ((q.2 : ℝ) - 1 / 2) * h) > 0 :=
        mul_pos (by linarith) (by linarith)
      nlinarith [sq_nonneg (z.re - ((q.1 : ℝ) + 1 / 2) * h)]
  have hFderiv : ∀ z : ℂ, (z.re ≠ ((q.1 : ℝ) + 1 / 2) * h ∨
      z.im < ((q.2 : ℝ) - 1 / 2) * h ∨ ((q.2 : ℝ) + 1 / 2) * h < z.im) →
      HasDerivAt F ((z - w₁)⁻¹ - (z - w₂)⁻¹) z := by
    intro z hz
    obtain ⟨hs, h1, h2⟩ := hslit' z hz
    have hd : HasDerivAt (fun u : ℂ => (u - w₁) / (u - w₂))
        ((1 * (z - w₂) - (z - w₁) * 1) / (z - w₂) ^ 2) z :=
      ((hasDerivAt_id z).sub_const w₁).div ((hasDerivAt_id z).sub_const w₂) h2
    have hlog := (Complex.hasDerivAt_log hs).comp z hd
    have hdeq : ((z - w₁) / (z - w₂))⁻¹ *
        ((1 * (z - w₂) - (z - w₁) * 1) / (z - w₂) ^ 2) =
        (z - w₁)⁻¹ - (z - w₂)⁻¹ := by field_simp [h1, h2]
    rwa [hdeq] at hlog
  have hint_inv : ∀ (w : ℂ) (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
      (∀ t ∈ Set.uIcc a b, γ t - w ≠ 0) →
      IntervalIntegrable (fun t => (γ t - w)⁻¹) volume a b := fun w γ a b hγ hne =>
    (ContinuousOn.intervalIntegrable fun t ht =>
      ((hγ.sub continuous_const).continuousAt.inv₀ (hne t ht)).continuousWithinAt)
  -- Non-crossing horizontal edge helper
  have hhoriz_nc : ∀ (i j : ℤ), (i, j) ≠ q →
      (∫ x in ((i : ℝ) * h)..(((i + 1 : ℤ) : ℝ) * h),
        (((x : ℂ) + ((j : ℝ) * h : ℝ) * I - w₁)⁻¹)) -
      (∫ x in ((i : ℝ) * h)..(((i + 1 : ℤ) : ℝ) * h),
        (((x : ℂ) + ((j : ℝ) * h : ℝ) * I - w₂)⁻¹)) =
      F (gPt h (i + 1, j)) - F (gPt h (i, j)) := by
    intro i j hne
    have hle : (i : ℝ) * h ≤ ((i + 1 : ℤ) : ℝ) * h := by push_cast; linarith
    have hcond : ∀ x ∈ Icc ((i : ℝ) * h) (((i + 1 : ℤ) : ℝ) * h),
        let z : ℂ := (x : ℂ) + ((j : ℝ) * h : ℝ) * I
        z.re ≠ ((q.1 : ℝ) + 1 / 2) * h ∨ z.im < ((q.2 : ℝ) - 1 / 2) * h ∨
          ((q.2 : ℝ) + 1 / 2) * h < z.im := by
      intro x hx
      by_cases hj : j = q.2
      · have hi : i ≠ q.1 := fun hi => hne (Prod.ext hi hj)
        left
        have hre : ((x : ℂ) + ((j : ℝ) * h : ℝ) * I).re = x := by simp
        rw [hre]
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have : (i : ℝ) + 1 ≤ q.1 := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          push_cast at hx; nlinarith [hx.2]
        · have : (q.1 : ℝ) + 1 ≤ i := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith [hx.1]
      · right
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · left
          have : (j : ℝ) + 1 ≤ q.2 := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          nlinarith
        · right
          have : (q.2 : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith
    have hi1 := hint_inv w₁ (fun x : ℝ => (x : ℂ) + ((j : ℝ) * h : ℝ) * I) _ _ (by fun_prop)
      (fun x hx => (hslit' _ (hcond x (by rwa [Set.uIcc_of_le hle] at hx))).2.1)
    have hi2 := hint_inv w₂ (fun x : ℝ => (x : ℂ) + ((j : ℝ) * h : ℝ) * I) _ _ (by fun_prop)
      (fun x hx => (hslit' _ (hcond x (by rwa [Set.uIcc_of_le hle] at hx))).2.2)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hFd : ∀ x ∈ Set.uIcc ((i : ℝ) * h) (((i + 1 : ℤ) : ℝ) * h),
        HasDerivAt (fun u : ℝ => F ((u : ℂ) + ((j : ℝ) * h : ℝ) * I))
          (((x : ℂ) + ((j : ℝ) * h : ℝ) * I - w₁)⁻¹ -
           ((x : ℂ) + ((j : ℝ) * h : ℝ) * I - w₂)⁻¹) x := fun x hx => by
      rw [Set.uIcc_of_le hle] at hx
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + ((j : ℝ) * h : ℝ) * I) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp.add_const (((j : ℝ) * h : ℝ) * I)
      have h2 := (hFderiv _ (hcond x hx)).comp x h1
      rw [mul_one] at h2; exact h2
    simpa [gPt] using intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hi1.sub hi2)
  -- Crossing horizontal edge (i, j) = q!
  have hhoriz_cr :
      (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
        (((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₁)⁻¹)) -
      (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
        (((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₂)⁻¹)) =
      F (gPt h (q.1 + 1, q.2)) - F (gPt h q) + 2 * Real.pi * I := by
    -- Direct computation: equals 2 * (π/2 * I) - (-2 * (π/2 * I))? Careful: check exact value!
    have hp2 : 0 < h / 2 := half_pos hh
    have hlog_p2 : Complex.log (((h / 2 : ℝ) : ℂ) + ((h / 2 : ℝ) : ℂ) * I) -
        Complex.log (((h / 2 : ℝ) : ℂ) + ((-(h / 2) : ℝ) : ℂ) * I) = (Real.pi / 2 : ℝ) * I := by
      apply Complex.ext
      · have hn : ‖((h / 2 : ℝ) : ℂ) + ((h / 2 : ℝ) : ℂ) * I‖ =
            ‖((h / 2 : ℝ) : ℂ) + ((-(h / 2) : ℝ) : ℂ) * I‖ := by
          have hc : (starRingEnd ℂ) (((h / 2 : ℝ) : ℂ) + ((h / 2 : ℝ) : ℂ) * I) =
              ((h / 2 : ℝ) : ℂ) + ((-(h / 2) : ℝ) : ℂ) * I := by
            rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
            push_cast; ring
          rw [← hc, Complex.norm_conj]
        change (Complex.log (((h / 2 : ℝ) : ℂ) + ((h / 2 : ℝ) : ℂ) * I)).re -
          (Complex.log (((h / 2 : ℝ) : ℂ) + ((-(h / 2) : ℝ) : ℂ) * I)).re =
          (((Real.pi / 2 : ℝ) : ℂ) * I).re
        rw [Complex.log_re, Complex.log_re, hn, sub_self]; simp
      · rw [Complex.sub_im, Complex.log_im, Complex.log_im, arg_of_pos_re hp2 (h / 2),
          arg_of_pos_re hp2 (-(h / 2)), neg_div, div_self hp2.ne', Real.arctan_neg,
          Real.arctan_one]
        simp; ring
    have he1 : (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
        (((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₁)⁻¹)) = (Real.pi / 2 : ℝ) * I := by
      let u : ℝ → ℂ := fun x => ((h / 2 : ℝ) : ℂ) + ((x - ((q.1 : ℝ) + 1 / 2) * h : ℝ) : ℂ) * I
      have hus : ∀ x : ℝ, u x ∈ Complex.slitPlane := fun x =>
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [u, hp2]))
      have hrew : ∀ x : ℝ, ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₁) = (-I) * u x := fun x => by
        apply Complex.ext <;> (simp [u, w₁, cPt]; try ring)
      have hGd : ∀ x ∈ Set.uIcc ((q.1 : ℝ) * h) (((q.1 + 1 : ℤ) : ℝ) * h),
          HasDerivAt (fun s => Complex.log (u s))
            (((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₁)⁻¹) x := fun x _ => by
        have h1 : HasDerivAt u I x := by
          have := (((hasDerivAt_id x).sub_const (((q.1 : ℝ) + 1 / 2) * h)).ofReal_comp.mul_const
            I).const_add ((h / 2 : ℝ) : ℂ)
          simpa [u] using this
        have h2 := (Complex.hasDerivAt_log (hus x)).comp x h1
        rwa [hrew x, mul_inv_rev, inv_neg, inv_I, neg_neg]
      have hne1 : ∀ s ∈ Set.uIcc ((q.1 : ℝ) * h) (((q.1 + 1 : ℤ) : ℝ) * h),
          ((s : ℂ) + ((q.2 : ℝ) * h : ℝ) * I) - w₁ ≠ 0 := fun s _ => by
        rw [hrew s]
        exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.slitPlane_ne_zero (hus s))
      have hint := hint_inv w₁ (fun x : ℝ => (x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I) _ _
        (by fun_prop) hne1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint]
      have ha : ((q.1 + 1 : ℤ) : ℝ) * h - ((q.1 : ℝ) + 1 / 2) * h = h / 2 := by push_cast; ring
      have hb : (q.1 : ℝ) * h - ((q.1 : ℝ) + 1 / 2) * h = -(h / 2) := by ring
      simpa only [u, ha, hb] using hlog_p2
    have he2 : (∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h),
        (((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₂)⁻¹)) = -((Real.pi / 2 : ℝ) * I) := by
      let v : ℝ → ℂ := fun x => ((h / 2 : ℝ) : ℂ) + ((((q.1 : ℝ) + 1 / 2) * h - x : ℝ) : ℂ) * I
      have hvs : ∀ x : ℝ, v x ∈ Complex.slitPlane := fun x =>
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [v, hp2]))
      have hrew : ∀ x : ℝ, ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₂) = I * v x := fun x => by
        apply Complex.ext <;> (simp [v, w₂, cPt]; try ring)
      have hGd : ∀ x ∈ Set.uIcc ((q.1 : ℝ) * h) (((q.1 + 1 : ℤ) : ℝ) * h),
          HasDerivAt (fun s => Complex.log (v s))
            (((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I - w₂)⁻¹) x := fun x _ => by
        have h1 : HasDerivAt v (-I) x := by
          have := (((hasDerivAt_id x).const_sub (((q.1 : ℝ) + 1 / 2) * h)).ofReal_comp.mul_const
            I).const_add ((h / 2 : ℝ) : ℂ)
          simpa [v] using this
        have h2 := (Complex.hasDerivAt_log (hvs x)).comp x h1
        rwa [hrew x, mul_inv_rev, inv_I]
      have hne2 : ∀ s ∈ Set.uIcc ((q.1 : ℝ) * h) (((q.1 + 1 : ℤ) : ℝ) * h),
          ((s : ℂ) + ((q.2 : ℝ) * h : ℝ) * I) - w₂ ≠ 0 := fun s _ => by
        rw [hrew s]
        exact mul_ne_zero I_ne_zero (Complex.slitPlane_ne_zero (hvs s))
      have hint := hint_inv w₂ (fun x : ℝ => (x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I) _ _
        (by fun_prop) hne2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint]
      have ha : ((q.1 : ℝ) + 1 / 2) * h - ((q.1 + 1 : ℤ) : ℝ) * h = -(h / 2) := by push_cast; ring
      have hb : ((q.1 : ℝ) + 1 / 2) * h - (q.1 : ℝ) * h = h / 2 := by ring
      simp only [v, ha, hb]
      linear_combination -hlog_p2
    -- Compute F(gPt h (q.1 + 1, q.2)) = log(-I) = -π/2 * I and F(gPt h q) = log(I) = π/2 * I!
    have hr1 : (gPt h (q.1 + 1, q.2) - w₁) / (gPt h (q.1 + 1, q.2) - w₂) = -I := by
      have hn : gPt h (q.1 + 1, q.2) - w₁ = ((h / 2 : ℝ) : ℂ) * (1 - I) := by
        apply Complex.ext <;> (simp [gPt, w₁, cPt]; try ring)
      have hd : gPt h (q.1 + 1, q.2) - w₂ = ((h / 2 : ℝ) : ℂ) * (1 + I) := by
        apply Complex.ext <;> (simp [gPt, w₂, cPt]; try ring)
      have h1I : (1 + I : ℂ) ≠ 0 := fun hc => by
        have := congrArg Complex.re hc; simp at this
      rw [hn, hd, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (half_pos hh).ne'),
        div_eq_iff h1I]
      linear_combination Complex.I_mul_I
    have hr0 : (gPt h q - w₁) / (gPt h q - w₂) = I := by
      have hn : gPt h q - w₁ = ((h / 2 : ℝ) : ℂ) * (-1 - I) := by
        apply Complex.ext <;> (simp [gPt, w₁, cPt]; try ring)
      have hd : gPt h q - w₂ = ((h / 2 : ℝ) : ℂ) * (-1 + I) := by
        apply Complex.ext <;> (simp [gPt, w₂, cPt]; try ring)
      have h1I : (-1 + I : ℂ) ≠ 0 := fun hc => by
        have := congrArg Complex.im hc; simp at this
      rw [hn, hd, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (half_pos hh).ne'),
        div_eq_iff h1I]
      linear_combination -Complex.I_mul_I
    have hlogI : Complex.log I = (Real.pi / 2 : ℝ) * I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_I]
    have hlognI : Complex.log (-I) = -((Real.pi / 2 : ℝ) * I) := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_neg_I]
    simp only [F, he1, he2, hr1, hr0, hlogI, hlognI]
    push_cast; ring
  -- Vertical edge: never crosses vertical line x = (q.1 + 1/2) h!
  have hvert_nc : ∀ (i j : ℤ),
      I * (∫ y in ((j : ℝ) * h)..(((j + 1 : ℤ) : ℝ) * h),
        ((((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₁)⁻¹)) -
      I * (∫ y in ((j : ℝ) * h)..(((j + 1 : ℤ) : ℝ) * h),
        ((((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₂)⁻¹)) =
      F (gPt h (i, j + 1)) - F (gPt h (i, j)) := by
    intro i j
    have hne_re : (i : ℝ) * h ≠ ((q.1 : ℝ) + 1 / 2) * h := fun he => by
      have : (i : ℝ) = (q.1 : ℝ) + 1 / 2 := mul_right_cancel₀ hh.ne' he
      have : (2 * i : ℤ) = 2 * q.1 + 1 := by
        exact_mod_cast (show (2 : ℝ) * i = 2 * q.1 + 1 by linarith)
      omega
    have hcond : ∀ y : ℝ, (((i : ℝ) * h : ℝ) + (y : ℂ) * I).re ≠ ((q.1 : ℝ) + 1 / 2) * h :=
      fun y => by simpa using hne_re
    have hi1 := hint_inv w₁ (fun y : ℝ => ((i : ℝ) * h : ℝ) + (y : ℂ) * I)
      ((j : ℝ) * h) (((j + 1 : ℤ) : ℝ) * h) (by fun_prop)
      (fun y _ => (hslit' _ (Or.inl (hcond y))).2.1)
    have hi2 := hint_inv w₂ (fun y : ℝ => ((i : ℝ) * h : ℝ) + (y : ℂ) * I)
      ((j : ℝ) * h) (((j + 1 : ℤ) : ℝ) * h) (by fun_prop)
      (fun y _ => (hslit' _ (Or.inl (hcond y))).2.2)
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    have hFd : ∀ y ∈ Set.uIcc ((j : ℝ) * h) (((j + 1 : ℤ) : ℝ) * h),
        HasDerivAt (fun u : ℝ => (-I) * F (((i : ℝ) * h : ℝ) + (u : ℂ) * I))
          ((((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₁)⁻¹ -
           (((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₂)⁻¹) y := fun y _ => by
      have h1 : HasDerivAt (fun u : ℝ => ((i : ℝ) * h : ℝ) + (u : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (((i : ℝ) * h : ℝ) : ℂ)
      have h2 := ((hFderiv _ (Or.inl (hcond y))).comp y h1).const_mul (-I)
      have he : -I * ((((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₁)⁻¹ -
          (((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₂)⁻¹) * I =
          (((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₁)⁻¹ -
          (((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₂)⁻¹ := by
        linear_combination -((((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₁)⁻¹ -
          (((i : ℝ) * h : ℝ) + (y : ℂ) * I - w₂)⁻¹) * Complex.I_mul_I
      rw [← mul_assoc] at h2; rwa [he] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hi1.sub hi2)]
    simp only [gPt]
    linear_combination -(F (((i : ℝ) * h : ℝ) + (((j + 1 : ℤ) : ℝ) * h : ℝ) * I) -
      F (((i : ℝ) * h : ℝ) + ((j : ℝ) * h : ℝ) * I)) * Complex.I_mul_I
  cases d with
  | right =>
    simp only [stepInt, pAdd, dirStep, add_zero]
    by_cases hpq : p = q
    · subst hpq; simpa using hhoriz_cr
    · simpa [hpq] using hhoriz_nc p.1 p.2 hpq
  | left =>
    simp only [stepInt, pAdd, dirStep, add_zero, ← sub_eq_add_neg]
    by_cases hpq : (p.1 - 1, p.2) = q
    · simp only [if_pos hpq]
      have hcr := hhoriz_cr
      rw [← hpq] at hcr
      dsimp only at hcr
      rw [sub_add_cancel, show (p.1, p.2) = p from Prod.mk.eta] at hcr
      linear_combination -hcr
    · simp only [if_neg hpq, zero_mul, add_zero]
      have hnc := hhoriz_nc (p.1 - 1) p.2 hpq
      rw [sub_add_cancel, show (p.1, p.2) = p from Prod.mk.eta] at hnc
      linear_combination -hnc
  | up =>
    simpa only [stepInt, pAdd, dirStep, zero_add, Int.cast_zero, zero_mul,
      add_zero] using hvert_nc p.1 p.2
  | down =>
    dsimp only [stepInt, pAdd, dirStep]
    rw [add_zero, ← sub_eq_add_neg, Int.cast_zero, zero_mul, add_zero]
    have hnc := hvert_nc p.1 (p.2 - 1)
    rw [sub_add_cancel, show (p.1, p.2) = p from Prod.mk.eta] at hnc
    linear_combination -hnc

/-- Rotate by `-I` to deduce the vertical jump `cPt (q.1 - 1, q.2) - cPt q = vMult * 2πI`! -/
private def rotDir : GridDir → GridDir
  | .right => .down | .down => .left | .left => .up | .up => .right

private lemma stepInt_rot (h : ℝ) (p : ℤ × ℤ) (d : GridDir) (w : ℂ) :
    stepInt (fun z => (z - (-I) * w)⁻¹) h (p.2, -p.1) (rotDir d) =
      stepInt (fun z => (z - w)⁻¹) h p d := by
  have hfactor : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I - (-I) * w)⁻¹ =
      I * (((-b : ℝ) : ℂ) + (a : ℂ) * I - w)⁻¹ := fun a b => by
    have : (a : ℂ) + (b : ℂ) * I - (-I) * w = (-I) * (((-b : ℝ) : ℂ) + (a : ℂ) * I - w) := by
      apply Complex.ext <;> (simp; ring)
    rw [this, mul_inv_rev, inv_neg, inv_I, neg_neg, mul_comm]
  cases d with
  | up =>
    simp only [rotDir, stepInt, hfactor, intervalIntegral.integral_const_mul]
    congr 1; push_cast; congr 2; ext y; simp
  | down =>
    simp only [rotDir, stepInt, hfactor, intervalIntegral.integral_const_mul]
    congr 2; push_cast; congr 2; ext y; simp
  | right =>
    simp only [rotDir, stepInt, hfactor, intervalIntegral.integral_const_mul]
    have hmul : ∀ z : ℂ, -(I * (I * z)) = z := fun z => by linear_combination -z * Complex.I_mul_I
    rw [hmul]
    have := intervalIntegral.integral_comp_neg
      (fun x : ℝ => ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I - w)⁻¹)
      (a := ((-p.1 - 1 : ℤ) : ℝ) * h) (b := ((-p.1 : ℤ) : ℝ) * h)
    convert this using 2 <;> (push_cast; try ring)
  | left =>
    simp only [rotDir, stepInt, hfactor, intervalIntegral.integral_const_mul]
    have hmul : ∀ z : ℂ, I * (I * z) = -z := fun z => by linear_combination z * Complex.I_mul_I
    rw [hmul]; congr 1
    have := intervalIntegral.integral_comp_neg
      (fun x : ℝ => ((x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I - w)⁻¹)
      (a := ((-p.1 : ℤ) : ℝ) * h) (b := ((-p.1 + 1 : ℤ) : ℝ) * h)
    convert this using 2 <;> (push_cast; try ring)

private lemma loopWind_jump_horiz (h : ℝ) (hh : 0 < h) (p : ℤ × ℤ) (l : List GridDir)
    (hclosed : pathEnd p l = p) (q : ℤ × ℤ) :
    pathInt (fun z => (z - cPt h q)⁻¹) h p l -
      pathInt (fun z => (z - cPt h (q.1, q.2 - 1))⁻¹) h p l =
      (hMult p l q : ℂ) * (2 * Real.pi * I) := by
  let F : ℂ → ℂ := fun z => Complex.log ((z - cPt h q) / (z - cPt h (q.1, q.2 - 1)))
  suffices ∀ (r : ℤ × ℤ) (m : List GridDir),
      pathInt (fun z => (z - cPt h q)⁻¹) h r m -
        pathInt (fun z => (z - cPt h (q.1, q.2 - 1))⁻¹) h r m =
        F (gPt h (pathEnd r m)) - F (gPt h r) + (hMult r m q : ℂ) * (2 * Real.pi * I) by
    simpa [hclosed] using this p l
  intro r m
  induction m generalizing r with
  | nil => simp [pathInt, pathEnd, hMult]
  | cons d ds ih =>
    simp only [pathInt, pathEnd, hMult, Int.cast_add]
    have hs := stepInt_diff_horiz h hh r q d
    have hi := ih (pAdd r (dirStep d))
    dsimp only at hs
    calc stepInt (fun z => (z - cPt h q)⁻¹) h r d +
            pathInt (fun z => (z - cPt h q)⁻¹) h (pAdd r (dirStep d)) ds -
          (stepInt (fun z => (z - cPt h (q.1, q.2 - 1))⁻¹) h r d +
            pathInt (fun z => (z - cPt h (q.1, q.2 - 1))⁻¹) h (pAdd r (dirStep d)) ds)
        = (stepInt (fun z => (z - cPt h q)⁻¹) h r d -
            stepInt (fun z => (z - cPt h (q.1, q.2 - 1))⁻¹) h r d) +
          (pathInt (fun z => (z - cPt h q)⁻¹) h (pAdd r (dirStep d)) ds -
            pathInt (fun z => (z - cPt h (q.1, q.2 - 1))⁻¹) h (pAdd r (dirStep d)) ds) := by ring
      _ = _ := by
        rw [hs, hi]
        cases d
        · by_cases h0 : r = q <;> (simp [h0]; try ring)
        · by_cases h0 : (r.1 - 1, r.2) = q <;> (simp [h0]; try ring)
        · simp; ring
        · simp; ring

private lemma loopWind_jump_vert (h : ℝ) (hh : 0 < h) (p : ℤ × ℤ) (l : List GridDir)
    (hclosed : pathEnd p l = p) (q : ℤ × ℤ) :
    pathInt (fun z => (z - cPt h (q.1 - 1, q.2))⁻¹) h p l -
      pathInt (fun z => (z - cPt h q)⁻¹) h p l =
      (vMult p l q : ℂ) * (2 * Real.pi * I) := by
  let rotPt : ℤ × ℤ → ℤ × ℤ := fun r => (r.2, -r.1)
  have hrot_step : ∀ r d, pAdd (rotPt r) (dirStep (rotDir d)) = rotPt (pAdd r (dirStep d)) := by
    intro r d; cases d <;> (simp [rotPt, pAdd, dirStep, rotDir]; try omega)
  have hrot_end : ∀ r m, pathEnd (rotPt r) (m.map rotDir) = rotPt (pathEnd r m) := by
    intro r m; induction m generalizing r with
    | nil => rfl
    | cons d ds ih => simp [pathEnd, hrot_step, ih]
  have hrot_int : ∀ r m w, pathInt (fun z => (z - (-I) * w)⁻¹) h (rotPt r) (m.map rotDir) =
      pathInt (fun z => (z - w)⁻¹) h r m := by
    intro r m w; induction m generalizing r with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, pathInt, hrot_step, ih]; rw [stepInt_rot]
  have hrot_mult : ∀ r m, hMult (rotPt r) (m.map rotDir) (q.2, -q.1) = vMult r m q := by
    intro r m; induction m generalizing r with
    | nil => rfl
    | cons d ds ih =>
      have h1 : (rotPt r = (q.2, -q.1)) ↔ (r = q) := by
        simp [rotPt, Prod.ext_iff]; omega
      have h2 : (((rotPt r).1 - 1, (rotPt r).2) = (q.2, -q.1)) ↔ ((r.1, r.2 - 1) = q) := by
        simp [rotPt, Prod.ext_iff]; omega
      cases d
      · change 0 + hMult (pAdd (rotPt r) (dirStep (rotDir .right))) _ _ = 0 + vMult _ _ _
        rw [hrot_step, ih]
      · change 0 + hMult (pAdd (rotPt r) (dirStep (rotDir .left))) _ _ = 0 + vMult _ _ _
        rw [hrot_step, ih]
      · change (if rotPt r = (q.2, -q.1) then 1 else 0) +
          hMult (pAdd (rotPt r) (dirStep (rotDir .up))) _ _ =
          (if r = q then 1 else 0) + vMult _ _ _
        rw [hrot_step, ih]
        by_cases h0 : r = q
        · rw [if_pos (h1.mpr h0), if_pos h0]
        · rw [if_neg (fun hh => h0 (h1.mp hh)), if_neg h0]
      · change (if ((rotPt r).1 - 1, (rotPt r).2) = (q.2, -q.1) then -1 else 0) +
          hMult (pAdd (rotPt r) (dirStep (rotDir .down))) _ _ =
          (if (r.1, r.2 - 1) = q then -1 else 0) + vMult _ _ _
        rw [hrot_step, ih]
        by_cases h0 : (r.1, r.2 - 1) = q
        · rw [if_pos (h2.mpr h0), if_pos h0]
        · rw [if_neg (fun hh => h0 (h2.mp hh)), if_neg h0]
  have hc1 : (-I) * cPt h (q.1 - 1, q.2) = cPt h (q.2, -q.1) := by
    apply Complex.ext <;> (simp [cPt]; try ring)
  have hc2 : (-I) * cPt h q = cPt h (q.2, -q.1 - 1) := by
    apply Complex.ext <;> (simp [cPt]; try ring)
  rw [← hrot_int p l (cPt h (q.1 - 1, q.2)), ← hrot_int p l (cPt h q), hc1, hc2,
    loopWind_jump_horiz h hh (rotPt p) (l.map rotDir) (by rw [hrot_end, hclosed]) (q.2, -q.1),
    hrot_mult]

private def pathSupp (h : ℝ) : ℤ × ℤ → List GridDir → Set ℂ
  | r, [] => {gPt h r}
  | r, d :: ds => edgeSet h r d ∪ pathSupp h (pAdd r (dirStep d)) ds

private lemma edge_start_mem (h : ℝ) (hh : 0 < h) (r : ℤ × ℤ) (d : GridDir) :
    gPt h r ∈ edgeSet h r d := by
  cases d
  · exact ⟨(r.1 : ℝ) * h, ⟨le_rfl, by push_cast; linarith⟩, by simp [gPt]⟩
  · exact ⟨(r.1 : ℝ) * h, ⟨by push_cast; linarith, le_rfl⟩, by simp [gPt]⟩
  · exact ⟨(r.2 : ℝ) * h, ⟨le_rfl, by push_cast; linarith⟩, by simp [gPt]⟩
  · exact ⟨(r.2 : ℝ) * h, ⟨by push_cast; linarith, le_rfl⟩, by simp [gPt]⟩

private lemma edge_end_mem (h : ℝ) (hh : 0 < h) (r : ℤ × ℤ) (d : GridDir) :
    gPt h (pAdd r (dirStep d)) ∈ edgeSet h r d := by
  cases d
  · exact ⟨((r.1 + 1 : ℤ) : ℝ) * h, ⟨by push_cast; linarith, le_rfl⟩,
      by simp [gPt, pAdd, dirStep]⟩
  · exact ⟨((r.1 - 1 : ℤ) : ℝ) * h, ⟨le_rfl, by push_cast; linarith⟩,
      by simp [gPt, pAdd, dirStep, sub_eq_add_neg]⟩
  · exact ⟨((r.2 + 1 : ℤ) : ℝ) * h, ⟨by push_cast; linarith, le_rfl⟩,
      by simp [gPt, pAdd, dirStep]⟩
  · exact ⟨((r.2 - 1 : ℤ) : ℝ) * h, ⟨le_rfl, by push_cast; linarith⟩,
      by simp [gPt, pAdd, dirStep, sub_eq_add_neg]⟩

private lemma pathSupp_isCompact (h : ℝ) (r : ℤ × ℤ) (m : List GridDir) :
    IsCompact (pathSupp h r m) := by
  induction m generalizing r with
  | nil => exact isCompact_singleton
  | cons d ds ih =>
    refine IsCompact.union ?_ (ih _)
    cases d <;> exact isCompact_Icc.image (by fun_prop)

private lemma pathSupp_subset {W : Set ℂ} {h : ℝ} (hh : 0 < h) (r : ℤ × ℤ) (m : List GridDir)
    (hr : gPt h r ∈ W) (hm : pathIn W h r m) : pathSupp h r m ⊆ W := by
  induction m generalizing r with
  | nil => exact singleton_subset_iff.mpr hr
  | cons d ds ih => exact union_subset hm.1 (ih _ (hm.1 (edge_end_mem h hh r d)) hm.2)

private lemma exp_seg_inv_integral {γ : ℝ → ℂ} {γ' w : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t, HasDerivAt γ γ' t) (hne : ∀ t ∈ Icc a b, γ t ≠ w) :
    Complex.exp (γ' * ∫ t in a..b, (γ t - w)⁻¹) = (γ b - w) / (γ a - w) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self (sub_ne_zero.mpr (hne a ⟨le_rfl, le_rfl⟩))]
  let ψ : ℝ → ℂ := fun s =>
    Complex.exp (γ' * ∫ t in a..s, (γ t - w)⁻¹) * (γ a - w) / (γ s - w)
  have hcont : ContinuousOn (fun t => (γ t - w)⁻¹) (Icc a b) := fun t ht =>
    (((hγ t).continuousAt.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (hne t ht))).continuousWithinAt
  have hint_s : ∀ s ∈ Icc a b, IntervalIntegrable (fun t => (γ t - w)⁻¹) volume a s :=
    fun s hs => (hcont.mono (by
      rw [Set.uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hψc : ContinuousOn ψ (Icc a b) := by
    have hic : ContinuousOn (fun s => ∫ t in a..s, (γ t - w)⁻¹) (Icc a b) := by
      obtain ⟨tm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont.norm
      let C := ‖(γ tm - w)⁻¹‖ + 1
      have hCp : 0 < C := by positivity
      intro s hs
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / C, div_pos hε hCp, fun s' hs' hsd => ?_⟩
      have h12 : IntervalIntegrable (fun t => (γ t - w)⁻¹) volume s s' :=
        (hcont.mono (by
          rcases le_total s s' with hle | hle
          · rw [Set.uIcc_of_le hle]; exact fun t ht => ⟨hs.1.trans ht.1, ht.2.trans hs'.2⟩
          · rw [Set.uIcc_of_ge hle]; exact fun t ht =>
            ⟨hs'.1.trans ht.1, ht.2.trans hs.2⟩)).intervalIntegrable
      have hsub : (∫ t in a..s', (γ t - w)⁻¹) - (∫ t in a..s, (γ t - w)⁻¹) =
          ∫ t in s..s', (γ t - w)⁻¹ := by
        linear_combination -(intervalIntegral.integral_add_adjacent_intervals (hint_s s hs) h12)
      rw [dist_eq_norm, hsub]
      calc ‖∫ t in s..s', (γ t - w)⁻¹‖
          ≤ C * |s' - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
            have hti : t ∈ Icc a b := by
              rcases Set.mem_uIoc.mp ht with ⟨g1, g2⟩ | ⟨g1, g2⟩
              · exact ⟨hs.1.trans g1.le, g2.trans hs'.2⟩
              · exact ⟨hs'.1.trans g1.le, g2.trans hs.2⟩
            have : ‖(γ t - w)⁻¹‖ ≤ ‖(γ tm - w)⁻¹‖ := hmax hti
            dsimp [C]; linarith
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (by rwa [← Real.dist_eq]) hCp
        _ = ε := mul_div_cancel₀ ε hCp.ne'
    refine (((hic.const_mul γ').cexp).mul continuousOn_const).div
      ((continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt).sub
        continuous_const).continuousOn
      (fun s hs => sub_ne_zero.mpr (hne s hs))
  have hψd : ∀ s ∈ Ioo a b, HasDerivAt ψ 0 s := fun s hs => by
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hi : HasDerivAt (fun u => ∫ t in a..u, (γ t - w)⁻¹) (γ s - w)⁻¹ s :=
      intervalIntegral.integral_hasDerivAt_right (hint_s s hs')
        ⟨Ioo a b, isOpen_Ioo.mem_nhds hs,
          (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        ((hγ s).continuousAt.sub continuousAt_const |>.inv₀ (sub_ne_zero.mpr (hne s hs')))
    have he := ((hi.const_mul γ').cexp).mul_const (γ a - w)
    have hq := he.div ((hγ s).sub_const w) (sub_ne_zero.mpr (hne s hs'))
    have hsw : γ s - w ≠ 0 := sub_ne_zero.mpr (hne s hs')
    have hzero : (Complex.exp (γ' * ∫ t in a..s, (γ t - w)⁻¹) * (γ' * (γ s - w)⁻¹) * (γ a - w) *
        (γ s - w) - Complex.exp (γ' * ∫ t in a..s, (γ t - w)⁻¹) * (γ a - w) * γ') /
        (γ s - w) ^ 2 = 0 := by field_simp [hsw]; ring
    rwa [hzero] at hq
  have hconst : ∀ s ∈ Icc a b, ψ s = ψ a := fun s hs => by
    have hioo : ∀ u ∈ Ioo a b, ψ u = ψ ((a + b) / 2) := fun u hu =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun v hv => (hψd v hv).differentiableAt.differentiableWithinAt)
        (fun v hv => (hψd v hv).deriv) hu ⟨by linarith, by linarith⟩
    have hcl : ∀ u ∈ Icc a b, ψ u = ψ ((a + b) / 2) := fun u hu => by
      let m := (a + b) / 2
      let un : ℕ → ℝ := fun n => u + (m - u) / ((n : ℝ) + 2)
      have hun_in : ∀ n, un n ∈ Ioo a b := fun n => by
        have hp : 0 < (n : ℝ) + 2 := by positivity
        have h1 : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        constructor
        · have : 0 < (((n : ℝ) + 1) * (u - a) + (m - a)) / ((n : ℝ) + 2) :=
            div_pos (by dsimp [m]; nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) n]) hp
          have he : un n - a = (((n : ℝ) + 1) * (u - a) + (m - a)) / ((n : ℝ) + 2) := by
            dsimp [un]; field_simp [hp.ne']; ring
          linarith
        · have : 0 < (((n : ℝ) + 1) * (b - u) + (b - m)) / ((n : ℝ) + 2) :=
            div_pos (by dsimp [m]; nlinarith [hu.2, Nat.cast_nonneg (α := ℝ) n]) hp
          have he : b - un n = (((n : ℝ) + 1) * (b - u) + (b - m)) / ((n : ℝ) + 2) := by
            dsimp [un]; field_simp [hp.ne']; ring
          linarith
      have hun_t : Tendsto un atTop (𝓝 u) := by
        have h0 : Tendsto (fun n : ℕ => (m - u) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
              ℝ) |>.comp (tendsto_add_atTop_nat 1)
            simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
              one_add_one_eq_two] using this
          simpa [div_eq_mul_inv] using h1.const_mul (m - u)
        simpa [un] using tendsto_const_nhds.add h0
      have hψt : Tendsto (ψ ∘ un) atTop (𝓝 (ψ u)) :=
        (hψc u hu).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within un hun_t
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hun_in n)))
      exact tendsto_nhds_unique hψt
        (tendsto_const_nhds.congr fun n => (hioo (un n) (hun_in n)).symm)
    exact (hcl s hs).trans (hcl a ⟨le_rfl, hab⟩).symm
  have hba : ψ b = 1 := (hconst b ⟨hab, le_rfl⟩).trans
    (by simp [ψ, div_self (sub_ne_zero.mpr (hne a ⟨le_rfl, hab⟩))])
  have hbw : γ b - w ≠ 0 := sub_ne_zero.mpr (hne b ⟨hab, le_rfl⟩)
  have haw : γ a - w ≠ 0 := sub_ne_zero.mpr (hne a ⟨le_rfl, hab⟩)
  have h1 := (div_eq_iff hbw).mp hba
  rw [one_mul] at h1
  exact (eq_div_iff haw).mpr h1

/-- Homological Cauchy theorem on any bounded open `W ⊆ ℂ` with `Wᶜ` connected! -/
private lemma pathInt_closed_eq_zero {W : Set ℂ} (_hWo : IsOpen W) (hWb : Bornology.IsBounded W)
    (hWc : IsPreconnected Wᶜ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W)
    {h : ℝ} (hh : 0 < h) {p : ℤ × ℤ} {l : List GridDir}
    (hin : pathIn W h p l) (hclosed : pathEnd p l = p) :
    pathInt f h p l = 0 := by
  cases l with
  | nil => rfl
  | cons d₀ ds₀ =>
    have hpW : gPt h p ∈ W := hin.1 (edge_start_mem h hh p d₀)
    let L := d₀ :: ds₀
    have hSW : pathSupp h p L ⊆ W := pathSupp_subset hh p L hpW hin
    let wind : ℂ → ℂ := fun w => pathInt (fun z => (z - w)⁻¹) h p L
    have hexp_step : ∀ (r : ℤ × ℤ) (d : GridDir) (w : ℂ), w ∉ edgeSet h r d →
        Complex.exp (stepInt (fun z => (z - w)⁻¹) h r d) =
          (gPt h (pAdd r (dirStep d)) - w) / (gPt h r - w) := by
      intro r d w hw
      cases d with
      | right =>
        have hs := exp_seg_inv_integral (w := w)
          (γ := fun x : ℝ => (x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I) (γ' := 1)
          (a := (r.1 : ℝ) * h) (b := ((r.1 + 1 : ℤ) : ℝ) * h) (by push_cast; linarith)
          (fun x => by simpa using (hasDerivAt_id x).ofReal_comp.add_const (((r.2 : ℝ) * h : ℝ) *
            I))
          (fun x hx he => hw ⟨x, hx, he⟩)
        simpa [stepInt, gPt, pAdd, dirStep] using hs
      | left =>
        have hs := exp_seg_inv_integral (w := w)
          (γ := fun x : ℝ => (x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I) (γ' := 1)
          (a := ((r.1 - 1 : ℤ) : ℝ) * h) (b := (r.1 : ℝ) * h) (by push_cast; linarith)
          (fun x => by simpa using (hasDerivAt_id x).ofReal_comp.add_const (((r.2 : ℝ) * h : ℝ) *
            I))
          (fun x hx he => hw ⟨x, hx, he⟩)
        rw [one_mul] at hs
        simp only [stepInt, Complex.exp_neg, hs, inv_div, gPt, pAdd, dirStep, add_zero,
          ← sub_eq_add_neg]
      | up =>
        have hs := exp_seg_inv_integral (w := w)
          (γ := fun y : ℝ => ((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I) (γ' := I)
          (a := (r.2 : ℝ) * h) (b := ((r.2 + 1 : ℤ) : ℝ) * h) (by push_cast; linarith)
          (fun y => by
            have hd := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (((r.1 : ℝ) * h : ℝ) :
              ℂ)
            simpa only [id_eq, Complex.ofReal_one, one_mul] using hd)
          (fun y hy he => hw ⟨y, hy, he⟩)
        simpa [stepInt, gPt, pAdd, dirStep] using hs
      | down =>
        have hs := exp_seg_inv_integral (w := w)
          (γ := fun y : ℝ => ((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I) (γ' := I)
          (a := ((r.2 - 1 : ℤ) : ℝ) * h) (b := (r.2 : ℝ) * h) (by push_cast; linarith)
          (fun y => by
            have hd := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (((r.1 : ℝ) * h : ℝ) :
              ℂ)
            simpa only [id_eq, Complex.ofReal_one, one_mul] using hd)
          (fun y hy he => hw ⟨y, hy, he⟩)
        simp only [stepInt, Complex.exp_neg, hs, inv_div, gPt, pAdd, dirStep, add_zero,
          ← sub_eq_add_neg]
    have hexp_wind : ∀ w ∉ pathSupp h p L, Complex.exp (wind w) = 1 := by
      intro w hw
      suffices ∀ r m, w ∉ pathSupp h r m →
          Complex.exp (pathInt (fun z => (z - w)⁻¹) h r m) =
            (gPt h (pathEnd r m) - w) / (gPt h r - w) by
        have hpne : gPt h p - w ≠ 0 := sub_ne_zero.mpr fun he =>
          hw (Or.inl (he ▸ edge_start_mem h hh p d₀))
        have h0 := this p L hw; rw [hclosed, div_self hpne] at h0; exact h0
      intro r m; induction m generalizing r with
      | nil =>
        intro hwn
        have hne : gPt h r - w ≠ 0 := sub_ne_zero.mpr fun he => hwn (mem_singleton_iff.mpr he.symm)
        simp [pathInt, pathEnd, div_self hne]
      | cons d ds ih =>
        intro hwn
        have h1 : w ∉ edgeSet h r d := fun hm => hwn (Or.inl hm)
        have h2 : w ∉ pathSupp h (pAdd r (dirStep d)) ds := fun hm => hwn (Or.inr hm)
        have hmid : gPt h (pAdd r (dirStep d)) - w ≠ 0 := sub_ne_zero.mpr fun he =>
          h1 (he ▸ edge_end_mem h hh r d)
        rw [pathInt, Complex.exp_add, hexp_step r d w h1, ih _ h2, pathEnd,
          div_mul_div_cancel₀' hmid]
    have hwind_cont : ContinuousOn wind (pathSupp h p L)ᶜ := by
      have hseg_c : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → Continuous γ →
          ∀ w₀ : ℂ, (∀ t ∈ Icc a b, γ t ≠ w₀) →
            ContinuousAt (fun w => ∫ t in a..b, (γ t - w)⁻¹) w₀ := by
        intro γ a b hab hγ w₀ hne
        obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
          (hγ.sub continuous_const).norm.continuousOn
        let δ := ‖γ t₀ - w₀‖ / 2
        have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne t₀ ht₀)))
        have hlb : ∀ w ∈ Metric.ball w₀ δ, ∀ t ∈ Icc a b, δ ≤ ‖γ t - w‖ := by
          intro w hw t ht
          have h1 : 2 * δ ≤ ‖γ t - w₀‖ := by simpa [δ, two_mul] using hmin ht
          have h2 : ‖w - w₀‖ < δ := mem_ball_iff_norm.mp hw
          have h3 : ‖γ t - w₀‖ ≤ ‖γ t - w‖ + ‖w - w₀‖ := by
            simpa using norm_add_le (γ t - w) (w - w₀)
          linarith
        rw [Metric.continuousAt_iff]
        intro ε hε
        let η := min δ (ε * δ ^ 2 / (b - a + 1))
        refine ⟨η, lt_min hδ (by positivity), fun w hw => ?_⟩
        have hwb : w ∈ Metric.ball w₀ δ := lt_of_lt_of_le hw (min_le_left _ _)
        have hi1 : IntervalIntegrable (fun t => (γ t - w)⁻¹) volume a b :=
          (ContinuousOn.intervalIntegrable fun t ht =>
            ((hγ.sub continuous_const).continuousAt.inv₀ (norm_pos_iff.mp
              (lt_of_lt_of_le hδ (hlb w hwb t
                (by rwa [Set.uIcc_of_le hab] at ht))))).continuousWithinAt)
        have hi0 : IntervalIntegrable (fun t => (γ t - w₀)⁻¹) volume a b :=
          (ContinuousOn.intervalIntegrable fun t ht =>
            ((hγ.sub continuous_const).continuousAt.inv₀ (sub_ne_zero.mpr
              (hne t (by rwa [Set.uIcc_of_le hab] at ht)))).continuousWithinAt)
        rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi0]
        have hbd : ∀ t ∈ Set.uIoc a b,
            ‖(γ t - w)⁻¹ - (γ t - w₀)⁻¹‖ ≤ ‖w - w₀‖ / δ ^ 2 := by
          intro t ht
          have ht' : t ∈ Icc a b := ⟨(Set.uIoc_of_le hab ▸ ht).1.le, (Set.uIoc_of_le hab ▸ ht).2⟩
          have hw1 : δ ≤ ‖γ t - w‖ := hlb w hwb t ht'
          have hw0 : δ ≤ ‖γ t - w₀‖ := hlb w₀ (mem_ball_self hδ) t ht'
          have hn1 : γ t - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hw1)
          have hn0 : γ t - w₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hw0)
          rw [inv_sub_inv' hn1 hn0, norm_mul, norm_mul, norm_inv, norm_inv,
            show (γ t - w₀) - (γ t - w) = w - w₀ by ring, div_eq_mul_inv, sq, mul_inv]
          have : ‖γ t - w‖⁻¹ * ‖γ t - w₀‖⁻¹ ≤ δ⁻¹ * δ⁻¹ :=
            mul_le_mul (inv_anti₀ hδ hw1) (inv_anti₀ hδ hw0)
              (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hδ.le)
          calc ‖γ t - w‖⁻¹ * ‖w - w₀‖ * ‖γ t - w₀‖⁻¹
              = ‖w - w₀‖ * (‖γ t - w‖⁻¹ * ‖γ t - w₀‖⁻¹) := by ring
            _ ≤ ‖w - w₀‖ * (δ⁻¹ * δ⁻¹) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        calc ‖∫ t in a..b, ((γ t - w)⁻¹ - (γ t - w₀)⁻¹)‖
            ≤ (‖w - w₀‖ / δ ^ 2) * |b - a| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ ≤ (‖w - w₀‖ / δ ^ 2) * (b - a + 1) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hab)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ < (ε * δ ^ 2 / (b - a + 1) / δ ^ 2) * (b - a + 1) := by
              refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ?_ (sq_pos_of_pos hδ))
                (by linarith)
              have hwd : ‖w - w₀‖ < η := mem_ball_iff_norm.mp hw
              exact lt_of_lt_of_le hwd (min_le_right _ _)
          _ = ε := by
              have hb1 : (b - a + 1) ≠ 0 := by linarith
              have hd2 : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
              field_simp [hb1, hd2]
      suffices ∀ r m w₀, w₀ ∉ pathSupp h r m →
          ContinuousAt (fun w => pathInt (fun z => (z - w)⁻¹) h r m) w₀ from
        fun w₀ hw₀ => (this p L w₀ hw₀).continuousWithinAt
      intro r m; induction m generalizing r with
      | nil => intro _ _; simpa [pathInt] using continuousAt_const
      | cons d ds ih =>
        intro w₀ hw₀
        have h1 : w₀ ∉ edgeSet h r d := fun hm => hw₀ (Or.inl hm)
        have h2 : w₀ ∉ pathSupp h (pAdd r (dirStep d)) ds := fun hm => hw₀ (Or.inr hm)
        refine ContinuousAt.add ?_ (ih _ w₀ h2)
        cases d with
        | right =>
          exact hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀ fun x hx he => h1 ⟨x, hx, he⟩
        | left =>
          exact (hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀
            fun x hx he => h1 ⟨x, hx, he⟩).neg
        | up =>
          exact continuousAt_const.mul (hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀
            fun y hy he => h1 ⟨y, hy, he⟩)
        | down =>
          exact (continuousAt_const.mul (hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀
            fun y hy he => h1 ⟨y, hy, he⟩)).neg
    -- wind is locally constant on (pathSupp h p L)ᶜ
    have hwind_eq : ∀ {s : Set ℂ}, IsPreconnected s → s ⊆ (pathSupp h p L)ᶜ →
        ∀ a ∈ s, ∀ b ∈ s, wind a = wind b := by
      intro s hsp hss a ha b hb
      have hloc : IsLocallyConstant (s.domRestrict wind) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        rintro ⟨u, hu⟩
        have hc := (continuousOn_iff_continuous_domRestrict.mp
          (hwind_cont.mono hss)).continuousAt (x := ⟨u, hu⟩)
        filter_upwards [hc (Metric.ball_mem_nhds (wind u) one_pos)] with v hv
        have hv' : ‖wind v.1 - wind u‖ < 1 := by simpa [dist_eq_norm] using hv
        have hexp : Complex.exp (wind v.1) = Complex.exp (wind u) := by
          rw [hexp_wind v.1 (hss v.2), hexp_wind u (hss hu)]
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hsub : wind v.1 - wind u = (n : ℂ) * (2 * Real.pi * I) := by linear_combination hn
        rw [hsub, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_two,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le] at hv'
        have hn0 : n = 0 := by
          by_contra hnz
          have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
          nlinarith [Real.pi_gt_three]
        simp only [Set.domRestrict_apply]
        exact sub_eq_zero.mp (by simpa [hn0] using hsub)
      have _ : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hsp
      exact hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
    -- wind vanishes for large ‖w‖, hence on all of Wᶜ!
    obtain ⟨R, hR⟩ := hWb.subset_ball (0 : ℂ)
    let M : ℝ := max R 0 + (L.length : ℝ) * h + 1
    have hM_notW : ∀ w : ℂ, M ≤ ‖w‖ → w ∈ Wᶜ := fun w hw hm => by
      have : ‖w‖ < R := by simpa using mem_ball.mp (hR hm)
      have : R ≤ max R 0 := le_max_left _ _
      linarith [mul_nonneg (Nat.cast_nonneg L.length) hh.le]
    have hwind_far : ∀ w : ℂ, M ≤ ‖w‖ → wind w = 0 := by
      intro w hw
      have hnorm_lt : ‖wind w‖ < 1 := by
        have hstep_bd : ∀ r m, pathSupp h r m ⊆ W →
            ‖pathInt (fun z => (z - w)⁻¹) h r m‖ ≤ (m.length : ℝ) * h / ((L.length : ℝ) * h + 1) :=
              by
          intro r m; induction m generalizing r with
          | nil => intro _; simp [pathInt]
          | cons d ds ih =>
            intro hrm
            have hdW : edgeSet h r d ⊆ W := fun z hz => hrm (Or.inl hz)
            have hlb : ∀ z ∈ edgeSet h r d, (L.length : ℝ) * h + 1 ≤ ‖z - w‖ := fun z hz => by
              have hzR : ‖z‖ < max R 0 :=
                lt_of_lt_of_le (by simpa using mem_ball.mp (hR (hdW hz))) (le_max_left _ _)

              have htri : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
                rw [norm_sub_rev]; exact norm_sub_norm_le w z
              linarith
            have hpos : 0 < (L.length : ℝ) * h + 1 := by positivity
            have hsb : ‖stepInt (fun z => (z - w)⁻¹) h r d‖ ≤ h / ((L.length : ℝ) * h + 1) := by
              cases d <;> {
                dsimp only [stepInt]
                try rw [norm_neg]
                try rw [norm_mul, Complex.norm_I, one_mul]
                refine (intervalIntegral.norm_integral_le_of_norm_le_const
                  (C := ((L.length : ℝ) * h + 1)⁻¹) fun t ht => ?_).trans ?_
                · rw [norm_inv]
                  refine inv_anti₀ hpos (hlb _ ⟨t, ?_, rfl⟩)
                  rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
                  exact ⟨ht.1.le, ht.2⟩
                · rw [abs_of_nonneg (by push_cast; linarith), div_eq_inv_mul]
                  push_cast; ring_nf; rfl
              }
            rw [pathInt, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
            exact (norm_add_le _ _).trans
              (by rw [add_comm ((ds.length : ℝ) * h / _)]; exact add_le_add hsb (ih _ (fun z hz =>
                hrm (Or.inr hz))))
        refine lt_of_le_of_lt (hstep_bd p L hSW) ?_
        exact (div_lt_one (by positivity)).mpr (by linarith)
      have hexp : Complex.exp (wind w) = Complex.exp 0 := by
        rw [Complex.exp_zero]; exact hexp_wind w (fun hm => hM_notW w hw (hSW hm))
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      simp only [zero_add] at hn
      rw [hn, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_two,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le] at hnorm_lt
      have hn0 : n = 0 := by
        by_contra hnz
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
        nlinarith [Real.pi_gt_three]
      simp [hn0] at hn; exact hn
    have hwind_Wc : ∀ w ∈ Wᶜ, wind w = 0 := fun w hw => by
      have hMw : (M : ℂ) ∈ Wᶜ := hM_notW (M : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      rw [hwind_eq hWc (compl_subset_compl.mpr hSW) w hw (M : ℂ) hMw]
      exact hwind_far (M : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    -- 3. Any grid point z ∈ pathSupp h p L has z.re ∈ ℤ*h or z.im ∈ ℤ*h; interior of dual square
    -- misses supp!
    have hsupp_grid : ∀ z ∈ pathSupp h p L, (∃ k : ℤ, z.re = (k : ℝ) * h) ∨
        (∃ k : ℤ, z.im = (k : ℝ) * h) := by
      suffices ∀ r m z, z ∈ pathSupp h r m → (∃ k : ℤ, z.re = (k : ℝ) * h) ∨
          (∃ k : ℤ, z.im = (k : ℝ) * h) from this p L
      intro r m; induction m generalizing r with
      | nil => intro z hz; rw [mem_singleton_iff.mp hz]; exact Or.inl ⟨r.1, by simp [gPt]⟩
      | cons d ds ih =>
        intro z hz; rcases hz with he | hs
        · rcases d with _ | _ | _ | _ <;> obtain ⟨t, _, rfl⟩ := he
          · exact Or.inr ⟨r.2, by simp⟩
          · exact Or.inr ⟨r.2, by simp⟩
          · exact Or.inl ⟨r.1, by simp⟩
          · exact Or.inl ⟨r.1, by simp⟩
        · exact ih _ z hs
    have hcell_in_W : ∀ q : ℤ × ℤ, wind (cPt h q) ≠ 0 →
        Icc ((q.1 : ℝ) * h) (((q.1 + 1 : ℤ) : ℝ) * h) ×ℂ
          Icc ((q.2 : ℝ) * h) (((q.2 + 1 : ℤ) : ℝ) * h) ⊆ W := by
      intro q hne z hz
      by_contra hzW
      let seg : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * cPt h q + (t : ℂ) * z
      have hseg_miss : seg '' Icc 0 1 ⊆ (pathSupp h p L)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hmem
        by_cases ht1 : t = 1
        · subst ht1; simp [seg] at hmem; exact hzW (hSW hmem)
        · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hre_in : (q.1 : ℝ) * h < (seg t).re ∧ (seg t).re < ((q.1 + 1 : ℤ) : ℝ) * h := by
            have hsr : (seg t).re = (1 - t) * (((q.1 : ℝ) + 1 / 2) * h) + t * z.re := by
              simp [seg, cPt]
            rw [hsr]
            have h1 : (q.1 : ℝ) * h ≤ z.re := hz.1.1
            have h2 : z.re ≤ ((q.1 : ℝ) + 1) * h := by push_cast at hz; exact hz.1.2
            push_cast
            constructor <;> nlinarith [mul_pos (sub_pos.mpr htlt) hh, ht.1]
          have him_in : (q.2 : ℝ) * h < (seg t).im ∧ (seg t).im < ((q.2 + 1 : ℤ) : ℝ) * h := by
            have hsi : (seg t).im = (1 - t) * (((q.2 : ℝ) + 1 / 2) * h) + t * z.im := by
              simp [seg, cPt]
            rw [hsi]
            have h1 : (q.2 : ℝ) * h ≤ z.im := hz.2.1
            have h2 : z.im ≤ ((q.2 : ℝ) + 1) * h := by push_cast at hz; exact hz.2.2
            push_cast
            constructor <;> nlinarith [mul_pos (sub_pos.mpr htlt) hh, ht.1]
          rcases hsupp_grid (seg t) hmem with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk] at hre_in; push_cast at hre_in
            have a : (q.1 : ℝ) < k := (mul_lt_mul_iff_left₀ hh).mp hre_in.1
            have b : (k : ℝ) < (q.1 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh).mp hre_in.2
            have : q.1 < k := by exact_mod_cast a
            have : k < q.1 + 1 := by exact_mod_cast b
            omega
          · rw [hk] at him_in; push_cast at him_in
            have a : (q.2 : ℝ) < k := (mul_lt_mul_iff_left₀ hh).mp him_in.1
            have b : (k : ℝ) < (q.2 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh).mp him_in.2
            have : q.2 < k := by exact_mod_cast a
            have : k < q.2 + 1 := by exact_mod_cast b
            omega
      have heq := hwind_eq (isPreconnected_Icc.image seg (by fun_prop)) hseg_miss
        (cPt h q) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
        z ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg]⟩
      exact hne (heq.trans (hwind_Wc z hzW))
    -- 4. Pick N large enough that wind(cPt h q) = 0 outside [-N, N]² and all mults inside [-N, N]²
    obtain ⟨N, hN⟩ := exists_nat_gt (M / h + |p.1| + |p.2| + L.length + 3)
    have hwind_out : ∀ q : ℤ × ℤ, (N : ℤ) < |q.1| ∨ (N : ℤ) < |q.2| → wind (cPt h q) = 0 := by
      intro q hq
      refine hwind_far (cPt h q) ?_
      have hNh : M + h < (N : ℝ) * h := by
        have h1 : M / h + 1 < N := by
          have a1 : (0 : ℝ) ≤ |(p.1 : ℝ)| := abs_nonneg _
          have a2 : (0 : ℝ) ≤ |(p.2 : ℝ)| := abs_nonneg _
          have a3 : (0 : ℝ) ≤ (L.length : ℝ) := Nat.cast_nonneg _
          have hN' : M / h + |(p.1 : ℝ)| + |(p.2 : ℝ)| + (L.length : ℝ) + 3 < (N : ℝ) := by
            simpa using hN
          linarith
        have := mul_lt_mul_of_pos_right h1 hh
        rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
      rcases hq with h1 | h2
      · have hre : ((N : ℝ) + 1 / 2) * h ≤ |(cPt h q).re| := by
          have hcr : |(cPt h q).re| = |(q.1 : ℝ) + 1 / 2| * h := by
            simp [cPt, abs_mul, abs_of_pos hh]
          rw [hcr]
          refine mul_le_mul_of_nonneg_right ?_ hh.le
          have : (N : ℤ) + 1 ≤ |q.1| := Int.add_one_le_iff.mpr h1
          have hr : (N : ℝ) + 1 ≤ |(q.1 : ℝ)| := by exact_mod_cast this
          rcases le_or_gt 0 (q.1 : ℝ) with h0 | h0
          · rw [abs_of_nonneg h0] at hr; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg h0] at hr; rw [abs_of_neg (by linarith)]; linarith
        exact (by linarith : M ≤ ((N : ℝ) + 1 / 2) * h).trans
          (hre.trans (Complex.abs_re_le_norm _))
      · have him : ((N : ℝ) + 1 / 2) * h ≤ |(cPt h q).im| := by
          simp only [cPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, abs_mul,
            abs_of_pos hh]
          refine mul_le_mul_of_nonneg_right ?_ hh.le
          have : (N : ℤ) + 1 ≤ |q.2| := Int.add_one_le_iff.mpr h2
          have hr : (N : ℝ) + 1 ≤ |(q.2 : ℝ)| := by exact_mod_cast this
          rcases le_or_gt 0 (q.2 : ℝ) with h0 | h0
          · rw [abs_of_nonneg h0] at hr; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg h0] at hr; rw [abs_of_neg (by linarith)]; linarith
        exact (by linarith : M ≤ ((N : ℝ) + 1 / 2) * h).trans
          (him.trans (Complex.abs_im_le_norm _))
    -- 5. Abel summation over B = [-N-1, N+1]²!
    let K : ℤ := (N : ℤ) + 1
    let B : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
    have hsupp_mult : ∀ q, hMult p L q ≠ 0 ∨ vMult p L q ≠ 0 →
        q ∈ Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) ×ˢ
            Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) := by
      intro q hq
      have hK : ∀ q', |q'.1| ≤ K ∧ |q'.2| ≤ K →
          q' ∈ Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) ×ˢ
               Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) := fun q' ⟨h1, h2⟩ => by
        rw [abs_le] at h1 h2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩,
           Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩⟩
      refine hK q ⟨?_, ?_⟩
      · by_contra hc; push Not at hc
        have hw1 : wind (cPt h q) = 0 := hwind_out q (Or.inl (by omega))
        have hw2 : wind (cPt h (q.1, q.2 - 1)) = 0 := hwind_out _ (Or.inl (by dsimp; omega))
        have hw3 : wind (cPt h (q.1 - 1, q.2)) = 0 := hwind_out _ (Or.inl (by
          dsimp
          have : (N : ℤ) + 2 ≤ |q.1| := by omega
          rcases le_or_gt 0 q.1 with h0 | h0 <;> [rw [abs_of_nonneg h0] at this; rw [abs_of_neg h0]
            at this]
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega))
        have jh := loopWind_jump_horiz h hh p L hclosed q
        have jv := loopWind_jump_vert h hh p L hclosed q
        change wind (cPt h q) - wind (cPt h (q.1, q.2 - 1)) = _ at jh
        change wind (cPt h (q.1 - 1, q.2)) - wind (cPt h q) = _ at jv
        rw [hw1, hw2, sub_self] at jh
        rw [hw3, hw1, sub_self] at jv
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            I_ne_zero
        have hh0 : hMult p L q = 0 := by
          exact_mod_cast (mul_eq_zero.mp jh.symm).resolve_right hpi
        have hv0 : vMult p L q = 0 := by
          exact_mod_cast (mul_eq_zero.mp jv.symm).resolve_right hpi
        exact hq.elim (fun h => h hh0) (fun h => h hv0)
      · by_contra hc; push Not at hc
        have hw1 : wind (cPt h q) = 0 := hwind_out q (Or.inr (by omega))
        have hw3 : wind (cPt h (q.1 - 1, q.2)) = 0 := hwind_out _ (Or.inr (by dsimp; omega))
        have hw2 : wind (cPt h (q.1, q.2 - 1)) = 0 := hwind_out _ (Or.inr (by
          dsimp
          have : (N : ℤ) + 2 ≤ |q.2| := by omega
          rcases le_or_gt 0 q.2 with h0 | h0 <;> [rw [abs_of_nonneg h0] at this; rw [abs_of_neg h0]
            at this]
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega))
        have jh := loopWind_jump_horiz h hh p L hclosed q
        have jv := loopWind_jump_vert h hh p L hclosed q
        change wind (cPt h q) - wind (cPt h (q.1, q.2 - 1)) = _ at jh
        change wind (cPt h (q.1 - 1, q.2)) - wind (cPt h q) = _ at jv
        rw [hw1, hw2, sub_self] at jh
        rw [hw3, hw1, sub_self] at jv
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            I_ne_zero
        have hh0 : hMult p L q = 0 := by
          exact_mod_cast (mul_eq_zero.mp jh.symm).resolve_right hpi
        have hv0 : vMult p L q = 0 := by
          exact_mod_cast (mul_eq_zero.mp jv.symm).resolve_right hpi
        exact hq.elim (fun h => h hh0) (fun h => h hv0)
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    refine (mul_eq_zero.mp ?_).resolve_left hpi
    rw [pathInt_eq_sum_mult f h p L (N + 1) hsupp_mult, Finset.mul_sum]
    let hi_fn : ℤ × ℤ → ℂ := fun q =>
      ∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h), f ((x : ℂ) + ((q.2 : ℝ) * h : ℝ) * I)
    let vi_fn : ℤ × ℤ → ℂ := fun q =>
      I * ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h), f (((q.1 : ℝ) * h : ℝ) + (y : ℂ) * I)
    have hB_eq : Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) ×ˢ
        Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) = B := by
      simp [B, K]
    rw [hB_eq]
    have hterm : ∀ q ∈ B, (2 * (Real.pi : ℂ) * I) *
        ((hMult p L q : ℂ) * hi_fn q + (vMult p L q : ℂ) * vi_fn q) =
        (wind (cPt h q) - wind (cPt h (q.1, q.2 - 1))) * hi_fn q +
        (wind (cPt h (q.1 - 1, q.2)) - wind (cPt h q)) * vi_fn q := by
      intro q _
      have jh : wind (cPt h q) - wind (cPt h (q.1, q.2 - 1)) =
          (hMult p L q : ℂ) * (2 * Real.pi * I) := loopWind_jump_horiz h hh p L hclosed q
      have jv : wind (cPt h (q.1 - 1, q.2)) - wind (cPt h q) =
          (vMult p L q : ℂ) * (2 * Real.pi * I) := loopWind_jump_vert h hh p L hclosed q
      rw [jh, jv]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift_h : ∑ q ∈ B, wind (cPt h (q.1, q.2 - 1)) * hi_fn q =
        ∑ q ∈ B, wind (cPt h q) * hi_fn (q.1, q.2 + 1) := by
      simp only [B, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∑ j ∈ Finset.Icc (-K) K, wind (cPt h (i, j - 1)) * hi_fn (i, j) =
          ∑ j ∈ Finset.Icc (-K - 1) (K - 1), wind (cPt h (i, j)) * hi_fn (i, j + 1) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ he; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; simp
      rw [h1]
      have hK0 : wind (cPt h (i, -K - 1)) = 0 :=
        hwind_out _ (Or.inr (by dsimp; rw [abs_of_neg (by omega)]; omega))
      have hK1 : wind (cPt h (i, K)) = 0 :=
        hwind_out _ (Or.inr (by dsimp; rw [abs_of_nonneg (by omega)]; omega))
      have hsub1 : ∑ j ∈ Finset.Icc (-K - 1) (K - 1), wind (cPt h (i, j)) * hi_fn (i, j + 1) =
          ∑ j ∈ Finset.Icc (-K) (K - 1), wind (cPt h (i, j)) * hi_fn (i, j + 1) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnj => ?_
        have : j = -K - 1 := by simp only [Finset.mem_Icc] at hj hnj; omega
        rw [this, hK0, zero_mul]
      have hsub2 : ∑ j ∈ Finset.Icc (-K) K, wind (cPt h (i, j)) * hi_fn (i, j + 1) =
          ∑ j ∈ Finset.Icc (-K) (K - 1), wind (cPt h (i, j)) * hi_fn (i, j + 1) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnj => ?_
        have : j = K := by simp only [Finset.mem_Icc] at hj hnj; omega
        rw [this, hK1, zero_mul]
      rw [hsub1, hsub2]
    have hshift_v : ∑ q ∈ B, wind (cPt h (q.1 - 1, q.2)) * vi_fn q =
        ∑ q ∈ B, wind (cPt h q) * vi_fn (q.1 + 1, q.2) := by
      simp only [B, Finset.sum_product]
      rw [Finset.sum_comm (s := Finset.Icc (-K) K),
          Finset.sum_comm (s := Finset.Icc (-K) K) (f :=
            fun i j => wind (cPt h (i, j)) * vi_fn (i + 1, j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∑ i ∈ Finset.Icc (-K) K, wind (cPt h (i - 1, j)) * vi_fn (i, j) =
          ∑ i ∈ Finset.Icc (-K - 1) (K - 1), wind (cPt h (i, j)) * vi_fn (i + 1, j) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ _ i₂ _ he; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; simp
      rw [h1]
      have hK0 : wind (cPt h (-K - 1, j)) = 0 :=
        hwind_out _ (Or.inl (by dsimp; rw [abs_of_neg (by omega)]; omega))
      have hK1 : wind (cPt h (K, j)) = 0 :=
        hwind_out _ (Or.inl (by dsimp; rw [abs_of_nonneg (by omega)]; omega))
      have hsub1 : ∑ i ∈ Finset.Icc (-K - 1) (K - 1), wind (cPt h (i, j)) * vi_fn (i + 1, j) =
          ∑ i ∈ Finset.Icc (-K) (K - 1), wind (cPt h (i, j)) * vi_fn (i + 1, j) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun i hi hni => ?_
        have : i = -K - 1 := by simp only [Finset.mem_Icc] at hi hni; omega
        rw [this, hK0, zero_mul]
      have hsub2 : ∑ i ∈ Finset.Icc (-K) K, wind (cPt h (i, j)) * vi_fn (i + 1, j) =
          ∑ i ∈ Finset.Icc (-K) (K - 1), wind (cPt h (i, j)) * vi_fn (i + 1, j) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hni => ?_
        have : i = K := by simp only [Finset.mem_Icc] at hi hni; omega
        rw [this, hK1, zero_mul]
      rw [hsub1, hsub2]
    simp only [sub_mul, Finset.sum_sub_distrib, hshift_h, hshift_v]
    rw [show (∑ q ∈ B, wind (cPt h q) * hi_fn q - ∑ q ∈ B, wind (cPt h q) * hi_fn (q.1, q.2 + 1)) +
        (∑ q ∈ B, wind (cPt h q) * vi_fn (q.1 + 1, q.2) - ∑ q ∈ B, wind (cPt h q) * vi_fn q) =
        ∑ q ∈ B, wind (cPt h q) * ((hi_fn q - hi_fn (q.1, q.2 + 1)) +
          vi_fn (q.1 + 1, q.2) - vi_fn q) by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; congr 1; ext q; ring]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hw0 : wind (cPt h q) = 0
    · rw [hw0, zero_mul]
    · have hsub := hcell_in_W q hw0
      have cg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        (((q.1 : ℝ) * h : ℝ) + ((q.2 : ℝ) * h : ℝ) * I)
        ((((q.1 + 1 : ℤ) : ℝ) * h : ℝ) + (((q.2 + 1 : ℤ) : ℝ) * h : ℝ) * I)
        (hf.mono fun u hu => hsub ⟨by
          have hr : u.re ∈ Set.uIcc ((q.1 : ℝ) * h) (((q.1 + 1 : ℤ) : ℝ) * h) := by simpa using hu.1
          rwa [Set.uIcc_of_le (by push_cast; linarith)] at hr, by
          have hi : u.im ∈ Set.uIcc ((q.2 : ℝ) * h) (((q.2 + 1 : ℤ) : ℝ) * h) := by simpa using hu.2
          rwa [Set.uIcc_of_le (by push_cast; linarith)] at hi⟩)
      have hcg : (hi_fn q - hi_fn (q.1, q.2 + 1)) + vi_fn (q.1 + 1, q.2) - vi_fn q = 0 := by
        simpa [hi_fn, vi_fn] using cg
      rw [hcg, mul_zero]

/-- Any holomorphic function on a nonempty bounded connected open `W ⊆ ℂ` with `Wᶜ` preconnected
has a holomorphic primitive on `W`! -/
private lemma exists_holo_primitive {W : Set ℂ} (hWo : IsOpen W) (hWb : Bornology.IsBounded W)
    (hWconn : IsConnected W) (hWc : IsPreconnected Wᶜ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) :
    ∃ F : ℂ → ℂ, ∀ z ∈ W, HasDerivAt F (f z) z := by
  have hfc : ContinuousOn f W := hf.continuousOn
  -- Pick a dyadic basepoint gPt (2⁻¹ ^ k₀) p₀ ∈ W
  let dyad (k : ℕ) (p : ℤ × ℤ) : ℂ := gPt ((2 : ℝ)⁻¹ ^ k) p
  have hdyad_near : ∀ z ∈ W, ∀ ε > (0 : ℝ), ∃ (k : ℕ) (p : ℤ × ℤ),
      k ≥ 1 ∧ dyad k p ∈ Metric.ball z ε := by
    intro z _ ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    let k' := k + 1
    have hh : 0 < (2 : ℝ)⁻¹ ^ k' := by positivity
    have hlt : (2 : ℝ)⁻¹ ^ k' < ε / 2 := by
      have h1 : (k' : ℝ) < (2 : ℝ) ^ k' := by
        exact_mod_cast Nat.lt_two_pow_self (n := k')
      have h2 : 2 / ε < (2 : ℝ) ^ k' := lt_trans (lt_trans hk (by simp [k'])) h1
      rw [inv_pow, inv_lt_comm₀ (by positivity) (half_pos hε), inv_div]
      exact h2
    let p : ℤ × ℤ := (⌊z.re / (2 : ℝ)⁻¹ ^ k'⌋, ⌊z.im / (2 : ℝ)⁻¹ ^ k'⌋)
    refine ⟨k', p, Nat.succ_pos k, mem_ball_iff_norm.mpr ?_⟩
    have hr : |(dyad k' p).re - z.re| < (2 : ℝ)⁻¹ ^ k' := by
      have hdr : (dyad k' p).re = (p.1 : ℝ) * (2 : ℝ)⁻¹ ^ k' := gPt_re _ _
      rw [hdr]
      have h1 : (p.1 : ℝ) * (2 : ℝ)⁻¹ ^ k' ≤ z.re :=
        (le_div_iff₀ hh).mp (Int.floor_le (z.re / (2 : ℝ)⁻¹ ^ k'))
      have h2 : z.re < ((p.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k' :=
        (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.re / (2 : ℝ)⁻¹ ^ k'))
      rw [abs_lt]; constructor <;> nlinarith
    have hi : |(dyad k' p).im - z.im| < (2 : ℝ)⁻¹ ^ k' := by
      simp only [dyad, gPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      have h1 : (p.2 : ℝ) * (2 : ℝ)⁻¹ ^ k' ≤ z.im :=
        (le_div_iff₀ hh).mp (Int.floor_le (z.im / (2 : ℝ)⁻¹ ^ k'))
      have h2 : z.im < ((p.2 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k' :=
        (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.im / (2 : ℝ)⁻¹ ^ k'))
      rw [abs_lt]; constructor <;> nlinarith
    calc ‖dyad k' p - z‖ ≤ |(dyad k' p).re - z.re| + |(dyad k' p).im - z.im| := by
          simpa using Complex.norm_le_abs_re_add_abs_im (dyad k' p - z)
      _ < ε / 2 + ε / 2 := add_lt_add (hr.trans hlt) (hi.trans hlt)
      _ = ε := add_halves ε
  -- Iterated doubling scales (k, p, l) to (k + m, 2^m • p, pathDouble^[m] l)
  have hscale : ∀ (m k : ℕ) (p : ℤ × ℤ) (l : List GridDir),
      pathIn W ((2 : ℝ)⁻¹ ^ k) p l →
      pathEnd ((2 ^ m : ℤ) * p.1, (2 ^ m : ℤ) * p.2) (pathDouble^[m] l) =
        ((2 ^ m : ℤ) * (pathEnd p l).1, (2 ^ m : ℤ) * (pathEnd p l).2) ∧
      pathIn W ((2 : ℝ)⁻¹ ^ (k + m)) ((2 ^ m : ℤ) * p.1, (2 ^ m : ℤ) * p.2) (pathDouble^[m] l) ∧
      pathInt f ((2 : ℝ)⁻¹ ^ (k + m)) ((2 ^ m : ℤ) * p.1, (2 ^ m : ℤ) * p.2) (pathDouble^[m] l) =
        pathInt f ((2 : ℝ)⁻¹ ^ k) p l := by
    intro m; induction m with
    | zero =>
      intro k p l hl
      change pathEnd (1 * p.1, 1 * p.2) l = (1 * (pathEnd p l).1, 1 * (pathEnd p l).2) ∧
        pathIn W ((2 : ℝ)⁻¹ ^ k) (1 * p.1, 1 * p.2) l ∧
        pathInt f ((2 : ℝ)⁻¹ ^ k) (1 * p.1, 1 * p.2) l = pathInt f ((2 : ℝ)⁻¹ ^ k) p l
      refine ⟨by simp, ?_, by simp⟩
      simpa only [one_mul, Prod.mk.eta] using hl
    | succ n ih =>
      intro k p l hl
      obtain ⟨he, hi, hint⟩ := ih k p l hl
      have hh : 0 < (2 : ℝ)⁻¹ ^ (k + n) := by positivity
      have hpow : (2 : ℝ)⁻¹ ^ (k + n) / 2 = (2 : ℝ)⁻¹ ^ (k + (n + 1)) := by
        rw [← add_assoc, pow_succ]; ring
      have hmul : ∀ a : ℤ, (2 : ℤ) * ((2 ^ n : ℤ) * a) = (2 ^ (n + 1) : ℤ) * a := fun a => by
        rw [pow_succ']; ring
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, ?_⟩
      · have := pathEnd_double ((2 ^ n : ℤ) * p.1, (2 ^ n : ℤ) * p.2) (pathDouble^[n] l)
        simpa [hmul, he] using this
      · have := pathIn_double hh hi
        rwa [hpow, hmul, hmul] at this
      · have := pathInt_double hfc hh hi
        rwa [hpow, hmul, hmul, hint] at this
  -- 2-leg L-integral from w to z inside a convex ball ⊆ W
  let lInt : ℂ → ℂ → ℂ := fun w z =>
    (∫ x in w.re..z.re, f ((x : ℂ) + (w.im : ℂ) * I)) +
      I * (∫ y in w.im..z.im, f ((z.re : ℂ) + (y : ℂ) * I))
  -- Connecting two dyadic points inside a ball B(z, ε) ⊆ W by a grid path
  -- Explicit horizontal + vertical grid connector from p to q
  let hSteps (dx : ℤ) : List GridDir :=
    if 0 ≤ dx then List.replicate dx.natAbs .right else List.replicate dx.natAbs .left
  let vSteps (dy : ℤ) : List GridDir :=
    if 0 ≤ dy then List.replicate dy.natAbs .up else List.replicate dy.natAbs .down
  let hvPath (p q : ℤ × ℤ) : List GridDir := hSteps (q.1 - p.1) ++ vSteps (q.2 - p.2)
  have hrep_h : ∀ (k : ℕ) (p : ℤ × ℤ) (dx : ℤ) {c : ℂ} {ε : ℝ},
      Metric.ball c ε ⊆ W → dyad k p ∈ Metric.ball c ε →
      dyad k (p.1 + dx, p.2) ∈ Metric.ball c ε →
      pathEnd p (hSteps dx) = (p.1 + dx, p.2) ∧
      pathIn W ((2 : ℝ)⁻¹ ^ k) p (hSteps dx) ∧
      pathInt f ((2 : ℝ)⁻¹ ^ k) p (hSteps dx) =
        ∫ x in ((p.1 : ℝ) * (2 : ℝ)⁻¹ ^ k)..(((p.1 + dx : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k),
          f ((x : ℂ) + ((p.2 : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ) * I) := by
    intro k p dx c ε hcW hp hq
    let h := (2 : ℝ)⁻¹ ^ k
    have hh : 0 < h := by positivity
    have hmem_seg : ∀ x ∈ Set.uIcc ((p.1 : ℝ) * h) (((p.1 + dx : ℤ) : ℝ) * h),
        (x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I ∈ Metric.ball c ε := by
      intro x hx
      have hconv := convex_ball c ε hp hq
      rw [Set.mem_uIcc] at hx
      let a := (p.1 : ℝ) * h; let b := ((p.1 + dx : ℤ) : ℝ) * h
      by_cases hab : a = b
      · have hxa : x = a := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        simpa only [hxa, a, dyad, gPt, h] using hp
      · let t : ℝ := (x - a) / (b - a)
        have ht : 0 ≤ t ∧ t ≤ 1 := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlt : a < b := lt_of_le_of_ne (h1.trans h2) hab
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
          · have hlt : b < a := lt_of_le_of_ne (h1.trans h2) (Ne.symm hab)
            have : t = (a - x) / (a - b) := by simp only [t]; rw [← neg_div_neg_eq]; ring_nf
            rw [this]
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
        have hcomb : (1 - t) • dyad k p + t • dyad k (p.1 + dx, p.2) =
            (x : ℂ) + ((p.2 : ℝ) * h : ℝ) * I := by
          have htx : (1 - t) * a + t * b = x := by
            have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
            simp only [t]; field_simp; ring
          apply Complex.ext
          · simp only [dyad, gPt, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
              sub_self, add_zero, zero_mul]
            rw [sub_zero, sub_zero]; exact htx
          · simp only [dyad, gPt, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
              mul_one, add_zero, zero_add]
            ring
        rw [← hcomb]
        exact hconv (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hpos : ∀ (n : ℕ) (r : ℤ × ℤ),
        (∀ x ∈ Icc ((r.1 : ℝ) * h) (((r.1 + n : ℤ) : ℝ) * h),
          (x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I ∈ W) →
        pathEnd r (List.replicate n .right) = (r.1 + n, r.2) ∧
        pathIn W h r (List.replicate n .right) ∧
        pathInt f h r (List.replicate n .right) =
          ∫ x in ((r.1 : ℝ) * h)..(((r.1 + n : ℤ) : ℝ) * h),
            f ((x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I) := by
      intro n; induction n with
      | zero => intro r _; simp [pathEnd, pathIn, pathInt]
      | succ m ih =>
        intro r hr
        have h1 : ∀ x ∈ Icc ((r.1 : ℝ) * h) (((r.1 + 1 : ℤ) : ℝ) * h),
            (x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I ∈ W := fun x hx =>
          hr x ⟨hx.1, hx.2.trans (by push_cast; nlinarith)⟩
        have h2 : ∀ x ∈ Icc (((r.1 + 1 : ℤ) : ℝ) * h) (((r.1 + 1 + m : ℤ) : ℝ) * h),
            (x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I ∈ W := fun x hx =>
          hr x ⟨(by push_cast at hx ⊢; linarith [hx.1]),
            (by push_cast at hx ⊢; linarith [hx.2])⟩
        obtain ⟨he, hi, hint⟩ := ih (r.1 + 1, r.2) h2
        rw [List.replicate_succ]
        refine ⟨by
          simp only [pathEnd, pAdd, dirStep, add_zero, he]; ext <;> (dsimp; try omega),
          ⟨by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx, by simpa [pAdd, dirStep] using hi⟩, ?_⟩
        simp only [pathInt, stepInt, pAdd, dirStep, add_zero, hint]
        have hi1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I))
            volume ((r.1 : ℝ) * h) (((r.1 + 1 : ℤ) : ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun x hx =>
            h1 x (by rwa [Set.uIcc_of_le (by push_cast; linarith)] at hx))).intervalIntegrable
        have hi2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((r.2 : ℝ) * h : ℝ) * I))
            volume (((r.1 + 1 : ℤ) : ℝ) * h) (((r.1 + 1 + m : ℤ) : ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun x hx =>
            h2 x (by rwa [Set.uIcc_of_le (by push_cast; nlinarith)] at hx))).intervalIntegrable
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        congr 1; push_cast; ring
    by_cases hdx : 0 ≤ dx
    · have hnat : (dx.natAbs : ℤ) = dx := Int.natAbs_of_nonneg hdx
      simp only [hSteps, if_pos hdx]
      have := hpos dx.natAbs p fun x hx => hcW (hmem_seg x (by
        have hd0 : (0 : ℝ) ≤ (dx : ℝ) := by exact_mod_cast hdx
        rw [hnat] at hx; rw [Set.uIcc_of_le (by push_cast; nlinarith)]; exact hx))
      simpa [h, hnat] using this
    · have hdx' : dx < 0 := not_le.mp hdx
      have hnat : (dx.natAbs : ℤ) = -dx := Int.ofNat_natAbs_of_nonpos hdx'.le
      have hrev : pathRev (List.replicate dx.natAbs .right) = List.replicate dx.natAbs .left := by
        induction dx.natAbs with
        | zero => rfl
        | succ m ihm =>
          rw [List.replicate_succ, pathRev, ihm, dirRev, List.replicate_succ']
      obtain ⟨he, hi, hint⟩ := hpos dx.natAbs (p.1 + dx, p.2) fun x hx => hcW (hmem_seg x (by
        have hsub : p.1 + dx + (dx.natAbs : ℤ) = p.1 := by omega
        rw [hsub] at hx
        have hd0 : (dx : ℝ) < 0 := by exact_mod_cast hdx'
        rw [Set.uIcc_of_ge (by push_cast; nlinarith)]; exact hx))
      have hpe : (p.1 + dx + (dx.natAbs : ℤ), p.2) = p := by ext <;> (dsimp; try omega)
      rw [hpe] at he
      dsimp only at hint
      have hpe1 : p.1 + dx + (dx.natAbs : ℤ) = p.1 := by omega
      rw [hpe1] at hint
      simp only [hSteps, if_neg hdx, ← hrev]
      refine ⟨by simpa [he] using pathEnd_rev (p.1 + dx, p.2) (List.replicate dx.natAbs .right),
        by simpa [h, he] using pathIn_rev hi, ?_⟩
      have hpr := pathInt_rev f h (p.1 + dx, p.2) (List.replicate dx.natAbs .right)
      rw [he, hint, ← intervalIntegral.integral_symm] at hpr
      exact hpr
  have hrep_v : ∀ (k : ℕ) (p : ℤ × ℤ) (dy : ℤ) {c : ℂ} {ε : ℝ},
      Metric.ball c ε ⊆ W → dyad k p ∈ Metric.ball c ε →
      dyad k (p.1, p.2 + dy) ∈ Metric.ball c ε →
      pathEnd p (vSteps dy) = (p.1, p.2 + dy) ∧
      pathIn W ((2 : ℝ)⁻¹ ^ k) p (vSteps dy) ∧
      pathInt f ((2 : ℝ)⁻¹ ^ k) p (vSteps dy) =
        I * ∫ y in ((p.2 : ℝ) * (2 : ℝ)⁻¹ ^ k)..(((p.2 + dy : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k),
          f (((p.1 : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ) + (y : ℂ) * I) := by
    intro k p dy c ε hcW hp hq
    let h := (2 : ℝ)⁻¹ ^ k
    have hh : 0 < h := by positivity
    have hmem_seg : ∀ y ∈ Set.uIcc ((p.2 : ℝ) * h) (((p.2 + dy : ℤ) : ℝ) * h),
        ((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I ∈ Metric.ball c ε := by
      intro y hy
      have hconv := convex_ball c ε hp hq
      rw [Set.mem_uIcc] at hy
      let a := (p.2 : ℝ) * h; let b := ((p.2 + dy : ℤ) : ℝ) * h
      by_cases hab : a = b
      · have hya : y = a := by rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        simpa only [hya, a, dyad, gPt, h] using hp
      · let t : ℝ := (y - a) / (b - a)
        have ht : 0 ≤ t ∧ t ≤ 1 := by
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlt : a < b := lt_of_le_of_ne (h1.trans h2) hab
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
          · have hlt : b < a := lt_of_le_of_ne (h1.trans h2) (Ne.symm hab)
            have : t = (a - y) / (a - b) := by simp only [t]; rw [← neg_div_neg_eq]; ring_nf
            rw [this]
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
        have hcomb : (1 - t) • dyad k p + t • dyad k (p.1, p.2 + dy) =
            ((p.1 : ℝ) * h : ℝ) + (y : ℂ) * I := by
          have hty : (1 - t) * a + t * b = y := by
            have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
            simp only [t]; field_simp; ring
          apply Complex.ext
          · simp only [dyad, gPt, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
              sub_self, add_zero, zero_mul]
            ring
          · simp only [dyad, gPt, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
              mul_one, add_zero, zero_add]
            simp only [zero_mul, add_zero]; exact hty
        rw [← hcomb]
        exact hconv (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hpos : ∀ (n : ℕ) (r : ℤ × ℤ),
        (∀ y ∈ Icc ((r.2 : ℝ) * h) (((r.2 + n : ℤ) : ℝ) * h),
          ((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I ∈ W) →
        pathEnd r (List.replicate n .up) = (r.1, r.2 + n) ∧
        pathIn W h r (List.replicate n .up) ∧
        pathInt f h r (List.replicate n .up) =
          I * ∫ y in ((r.2 : ℝ) * h)..(((r.2 + n : ℤ) : ℝ) * h),
            f (((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I) := by
      intro n; induction n with
      | zero => intro r _; simp [pathEnd, pathIn, pathInt]
      | succ m ih =>
        intro r hr
        have h1 : ∀ y ∈ Icc ((r.2 : ℝ) * h) (((r.2 + 1 : ℤ) : ℝ) * h),
            ((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I ∈ W := fun y hy =>
          hr y ⟨hy.1, hy.2.trans (by push_cast; nlinarith)⟩
        have h2 : ∀ y ∈ Icc (((r.2 + 1 : ℤ) : ℝ) * h) (((r.2 + 1 + m : ℤ) : ℝ) * h),
            ((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I ∈ W := fun y hy =>
          hr y ⟨(by push_cast at hy ⊢; linarith [hy.1]),
            (by push_cast at hy ⊢; linarith [hy.2])⟩
        obtain ⟨he, hi, hint⟩ := ih (r.1, r.2 + 1) h2
        rw [List.replicate_succ]
        have hstp : pAdd r (dirStep .up) = (r.1, r.2 + 1) := by simp [pAdd, dirStep]
        refine ⟨by rw [pathEnd, hstp, he]; ext <;> (dsimp; try omega),
          ⟨by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy, by simpa [pAdd, dirStep] using hi⟩, ?_⟩
        simp only [pathInt, stepInt, pAdd, dirStep, add_zero, hint, ← mul_add]
        congr 1
        have hi1 : IntervalIntegrable (fun y : ℝ => f (((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
            volume ((r.2 : ℝ) * h) (((r.2 + 1 : ℤ) : ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun y hy =>
            h1 y (by rwa [Set.uIcc_of_le (by push_cast; linarith)] at hy))).intervalIntegrable
        have hi2 : IntervalIntegrable (fun y : ℝ => f (((r.1 : ℝ) * h : ℝ) + (y : ℂ) * I))
            volume (((r.2 + 1 : ℤ) : ℝ) * h) (((r.2 + 1 + m : ℤ) : ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun y hy =>
            h2 y (by rwa [Set.uIcc_of_le (by push_cast; nlinarith)] at hy))).intervalIntegrable
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        congr 1; push_cast; ring
    by_cases hdy : 0 ≤ dy
    · have hnat : (dy.natAbs : ℤ) = dy := Int.natAbs_of_nonneg hdy
      simp only [vSteps, if_pos hdy]
      have := hpos dy.natAbs p fun y hy => hcW (hmem_seg y (by
        have hd0 : (0 : ℝ) ≤ (dy : ℝ) := by exact_mod_cast hdy
        rw [hnat] at hy; rw [Set.uIcc_of_le (by push_cast; nlinarith)]; exact hy))
      simpa [h, hnat] using this
    · have hdy' : dy < 0 := not_le.mp hdy
      have hrev : pathRev (List.replicate dy.natAbs .up) = List.replicate dy.natAbs .down := by
        induction dy.natAbs with
        | zero => rfl
        | succ m ihm =>
          rw [List.replicate_succ, pathRev, ihm, dirRev, List.replicate_succ']
      obtain ⟨he, hi, hint⟩ := hpos dy.natAbs (p.1, p.2 + dy) fun y hy => hcW (hmem_seg y (by
        have hsub : p.2 + dy + (dy.natAbs : ℤ) = p.2 := by omega
        have hd0 : (dy : ℝ) < 0 := by exact_mod_cast hdy'
        rw [hsub] at hy; rw [Set.uIcc_of_ge (by push_cast; nlinarith)]; exact hy))
      have hpe : (p.1, p.2 + dy + (dy.natAbs : ℤ)) = p := by ext <;> (dsimp; try omega)
      rw [hpe] at he
      dsimp only at hint
      have hpe2 : p.2 + dy + (dy.natAbs : ℤ) = p.2 := by omega
      rw [hpe2] at hint
      simp only [vSteps, if_neg hdy, ← hrev]
      refine ⟨by simpa [he] using pathEnd_rev (p.1, p.2 + dy) (List.replicate dy.natAbs .up),
        by simpa [h, he] using pathIn_rev hi, ?_⟩
      have hpr := pathInt_rev f h (p.1, p.2 + dy) (List.replicate dy.natAbs .up)
      rw [he, hint, ← mul_neg, ← intervalIntegral.integral_symm] at hpr
      exact hpr
  have hpt_in_W : ∀ {c : ℂ} {ε : ℝ}, 0 < ε → Metric.ball c ε ⊆ W →
      ∀ {x y : ℝ}, |x - c.re| < ε / 2 → |y - c.im| < ε / 2 → (x : ℂ) + (y : ℂ) * I ∈ W := by
    intro c ε _ hcW x y hx hy
    refine hcW (mem_ball_iff_norm.mpr ?_)
    calc ‖((x : ℂ) + (y : ℂ) * I) - c‖
        ≤ |(((x : ℂ) + (y : ℂ) * I) - c).re| + |(((x : ℂ) + (y : ℂ) * I) - c).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |x - c.re| + |y - c.im| := by simp
      _ < ε / 2 + ε / 2 := add_lt_add hx hy
      _ = ε := add_halves ε
  have huIcc_re : ∀ {c a b : ℂ} {r : ℝ}, a ∈ Metric.ball c r → b ∈ Metric.ball c r →
      ∀ x ∈ Set.uIcc a.re b.re, |x - c.re| < r := by
    intro c a b r ha hb x hx
    have h1 := (Complex.abs_re_le_norm (a - c)).trans_lt (mem_ball_iff_norm.mp ha)
    have h2 := (Complex.abs_re_le_norm (b - c)).trans_lt (mem_ball_iff_norm.mp hb)
    simp only [Complex.sub_re] at h1 h2
    rcases Set.mem_uIcc.mp hx with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).1],
                        by linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2]⟩
  have huIcc_im : ∀ {c a b : ℂ} {r : ℝ}, a ∈ Metric.ball c r → b ∈ Metric.ball c r →
      ∀ y ∈ Set.uIcc a.im b.im, |y - c.im| < r := by
    intro c a b r ha hb y hy
    have h1 := (Complex.abs_im_le_norm (a - c)).trans_lt (mem_ball_iff_norm.mp ha)
    have h2 := (Complex.abs_im_le_norm (b - c)).trans_lt (mem_ball_iff_norm.mp hb)
    simp only [Complex.sub_im] at h1 h2
    rcases Set.mem_uIcc.mp hy with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).1],
                        by linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2]⟩
  have hlInt_add : ∀ {c : ℂ} {ε : ℝ}, 0 < ε → Metric.ball c ε ⊆ W →
      ∀ {w₁ w₂ z : ℂ}, w₁ ∈ Metric.ball c (ε / 2) → w₂ ∈ Metric.ball c (ε / 2) →
      z ∈ Metric.ball c (ε / 2) → lInt w₁ w₂ + lInt w₂ z = lInt w₁ z := by
    intro c ε hε hcW w₁ w₂ z hw₁ hw₂ hz
    have hhi : ∀ {u a b : ℂ}, u ∈ Metric.ball c (ε / 2) → a ∈ Metric.ball c (ε / 2) →
        b ∈ Metric.ball c (ε / 2) →
        IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (u.im : ℂ) * I)) volume a.re b.re :=
      fun {u a b} hu ha hb => (hfc.comp (by fun_prop) fun x hx =>
        hpt_in_W hε hcW (huIcc_re ha hb x hx) (huIcc_im hu hu u.im (by simp))).intervalIntegrable
    have hvi : ∀ {u a b : ℂ}, u ∈ Metric.ball c (ε / 2) → a ∈ Metric.ball c (ε / 2) →
        b ∈ Metric.ball c (ε / 2) →
        IntervalIntegrable (fun y : ℝ => f ((u.re : ℂ) + (y : ℂ) * I)) volume a.im b.im :=
      fun {u a b} hu ha hb => (hfc.comp (by fun_prop) fun y hy =>
        hpt_in_W hε hcW (huIcc_re hu hu u.re (by simp)) (huIcc_im ha hb y hy)).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hhi hw₁ hw₁ hw₂) (hhi hw₁ hw₂ hz)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hvi hz hw₁ hw₂) (hvi hz hw₂ hz)
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((w₂.re : ℂ) + (w₁.im : ℂ) * I) ((z.re : ℂ) + (w₂.im : ℂ) * I)
      (hf.mono fun u hu => by
        have hre : u.re ∈ Set.uIcc w₂.re z.re := by simpa using hu.1
        have him : u.im ∈ Set.uIcc w₁.im w₂.im := by simpa using hu.2
        have hueq : ((u.re : ℂ) + (u.im : ℂ) * I) = u := Complex.re_add_im u
        rw [← hueq]
        exact hpt_in_W hε hcW (huIcc_re hw₂ hz u.re hre) (huIcc_im hw₁ hw₂ u.im him))
    have hre1 : ((w₂.re : ℂ) + (w₁.im : ℂ) * I).re = w₂.re := by simp
    have him1 : ((w₂.re : ℂ) + (w₁.im : ℂ) * I).im = w₁.im := by simp
    have hre2 : ((z.re : ℂ) + (w₂.im : ℂ) * I).re = z.re := by simp
    have him2 : ((z.re : ℂ) + (w₂.im : ℂ) * I).im = w₂.im := by simp
    rw [hre1, him1, hre2, him2] at hcg
    dsimp only [lInt]
    linear_combination h1 + I * h2 - hcg
  have hlInt_deriv : ∀ {c : ℂ} {ε : ℝ}, 0 < ε → Metric.ball c ε ⊆ W →
      ∀ {w z : ℂ}, w ∈ Metric.ball c (ε / 2) → z ∈ Metric.ball c (ε / 2) →
      HasDerivAt (lInt w) (f z) z := by
    intro c ε hε hcW w z hw hz
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro η hη
    have hzW : z ∈ W := hcW (Metric.ball_subset_ball (by linarith) hz)
    obtain ⟨δ₁, hδ₁, Hδ₁⟩ := Metric.continuousAt_iff.mp (hfc.continuousAt (hWo.mem_nhds hzW))
      (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, Hδ₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    let δ := min (δ₁ / 2) δ₂
    have hδ : 0 < δ := lt_min (half_pos hδ₁) hδ₂
    filter_upwards [Metric.ball_mem_nhds z hδ] with z' hz'
    have hz'b : z' ∈ Metric.ball c (ε / 2) :=
      Hδ₂ (lt_of_lt_of_le (mem_ball.mp hz') (min_le_right _ _))
    have hz'd : ‖z' - z‖ < δ₁ / 2 :=
      lt_of_lt_of_le (mem_ball_iff_norm.mp hz') (min_le_left _ _)
    have hdiff : lInt w z' - lInt w z = lInt z z' := by
      linear_combination -(hlInt_add hε hcW hw hz hz'b)
    have hlin : (z' - z) • f z =
        (∫ _ in z.re..z'.re, f z) + I * (∫ _ in z.im..z'.im, f z) := by
      simp only [smul_eq_mul, intervalIntegral.integral_const, real_smul]
      have hre : ((z'.re - z.re : ℝ) : ℂ) + I * ((z'.im - z.im : ℝ) : ℂ) = z' - z := by
        apply Complex.ext <;> simp
      linear_combination -f z * hre
    have hi1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (z.im : ℂ) * I)) volume z.re z'.re :=
      (hfc.comp (by fun_prop) fun x hx =>
        hpt_in_W hε hcW (huIcc_re hz hz'b x hx) (huIcc_im hz hz z.im (by simp))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y : ℝ => f ((z.re + (z'.re - z.re) : ℝ) + (y : ℂ) * I))
        volume z.im z'.im := by
      simp only [add_sub_cancel]
      exact (hfc.comp (by fun_prop) fun y hy =>
        hpt_in_W hε hcW (huIcc_re hz'b hz'b z'.re (by simp))
          (huIcc_im hz hz'b y hy)).intervalIntegrable
    simp only [add_sub_cancel] at hi2
    rw [hdiff, hlin]
    dsimp only [lInt]
    rw [show ((∫ x in z.re..z'.re, f ((x : ℂ) + (z.im : ℂ) * I)) +
          I * ∫ y in z.im..z'.im, f ((z'.re : ℂ) + (y : ℂ) * I)) -
        ((∫ _ in z.re..z'.re, f z) + I * ∫ _ in z.im..z'.im, f z) =
        (∫ x in z.re..z'.re, (f ((x : ℂ) + (z.im : ℂ) * I) - f z)) +
        I * (∫ y in z.im..z'.im, (f ((z'.re : ℂ) + (y : ℂ) * I) - f z)) by
      rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 intervalIntegrable_const]; ring]
    have hb1 : ‖∫ x in z.re..z'.re, (f ((x : ℂ) + (z.im : ℂ) * I) - f z)‖ ≤
        (η / 2) * |z'.re - z.re| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => le_of_lt ?_
      have hxd : |x - z.re| ≤ |z'.re - z.re| := by
        rcases Set.mem_uIoc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hd : dist ((x : ℂ) + (z.im : ℂ) * I) z < δ₁ := by
        rw [dist_eq_norm]
        have hn : ‖((x : ℂ) + (z.im : ℂ) * I) - z‖ = |x - z.re| := by
          have : ((x : ℂ) + (z.im : ℂ) * I) - z = ((x - z.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        rw [hn]
        have hre_le : |z'.re - z.re| ≤ ‖z' - z‖ := by
          simpa using Complex.abs_re_le_norm (z' - z)
        linarith
      simpa [dist_eq_norm] using Hδ₁ hd
    have hb2 : ‖∫ y in z.im..z'.im, (f ((z'.re : ℂ) + (y : ℂ) * I) - f z)‖ ≤
        (η / 2) * |z'.im - z.im| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => le_of_lt ?_
      have hyd : |y - z.im| ≤ |z'.im - z.im| := by
        rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hd : dist ((z'.re : ℂ) + (y : ℂ) * I) z < δ₁ := by
        rw [dist_eq_norm]
        have h1 : ‖((z'.re : ℂ) + (y : ℂ) * I) - z‖ ≤ |z'.re - z.re| + |y - z.im| := by
          simpa using Complex.norm_le_abs_re_add_abs_im (((z'.re : ℂ) + (y : ℂ) * I) - z)
        have hre_le : |z'.re - z.re| ≤ ‖z' - z‖ := by simpa using Complex.abs_re_le_norm (z' - z)
        have him_le : |z'.im - z.im| ≤ ‖z' - z‖ := by simpa using Complex.abs_im_le_norm (z' - z)
        linarith
      simpa [dist_eq_norm] using Hδ₁ hd
    have hre_le : |z'.re - z.re| ≤ ‖z' - z‖ := by simpa using Complex.abs_re_le_norm (z' - z)
    have him_le : |z'.im - z.im| ≤ ‖z' - z‖ := by simpa using Complex.abs_im_le_norm (z' - z)
    calc ‖(∫ x in z.re..z'.re, (f ((x : ℂ) + (z.im : ℂ) * I) - f z)) +
            I * (∫ y in z.im..z'.im, (f ((z'.re : ℂ) + (y : ℂ) * I) - f z))‖
        ≤ ‖∫ x in z.re..z'.re, (f ((x : ℂ) + (z.im : ℂ) * I) - f z)‖ +
            ‖I * (∫ y in z.im..z'.im, (f ((z'.re : ℂ) + (y : ℂ) * I) - f z))‖ := norm_add_le _ _
      _ ≤ (η / 2) * |z'.re - z.re| + (η / 2) * |z'.im - z.im| := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add hb1 hb2
      _ ≤ (η / 2) * ‖z' - z‖ + (η / 2) * ‖z' - z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hre_le (by positivity))
            (mul_le_mul_of_nonneg_left him_le (by positivity))
      _ = η * ‖z' - z‖ := by ring
  -- Connecting two dyadic points in ball c (ε / 2) via hvPath
  have hhv : ∀ (k : ℕ) (p q : ℤ × ℤ) {c : ℂ} {ε : ℝ}, 0 < ε → Metric.ball c ε ⊆ W →
      dyad k p ∈ Metric.ball c (ε / 2) → dyad k q ∈ Metric.ball c (ε / 2) →
      pathEnd p (hvPath p q) = q ∧
      pathIn W ((2 : ℝ)⁻¹ ^ k) p (hvPath p q) ∧
      pathInt f ((2 : ℝ)⁻¹ ^ k) p (hvPath p q) = lInt (dyad k p) (dyad k q) := by
    intro k p q c ε _ hcW hp hq
    have hmid : dyad k (q.1, p.2) ∈ Metric.ball c ε := by
      rw [mem_ball_iff_norm]
      have hr : |(dyad k q).re - c.re| < ε / 2 :=
        (Complex.abs_re_le_norm (dyad k q - c)).trans_lt (mem_ball_iff_norm.mp hq)
      have hi : |(dyad k p).im - c.im| < ε / 2 :=
        (Complex.abs_im_le_norm (dyad k p - c)).trans_lt (mem_ball_iff_norm.mp hp)
      have h1 : ‖dyad k (q.1, p.2) - c‖ ≤
          |(dyad k (q.1, p.2)).re - c.re| + |(dyad k (q.1, p.2)).im - c.im| := by
        simpa using Complex.norm_le_abs_re_add_abs_im (dyad k (q.1, p.2) - c)
      have h2 : (dyad k (q.1, p.2)).re = (dyad k q).re := by
        have a : (dyad k (q.1, p.2)).re = (q.1 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_re _ _
        have b : (dyad k q).re = (q.1 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_re _ _
        exact a.trans b.symm
      have h3 : (dyad k (q.1, p.2)).im = (dyad k p).im := by
        have a : (dyad k (q.1, p.2)).im = (p.2 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_im _ _
        have b : (dyad k p).im = (p.2 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_im _ _
        exact a.trans b.symm
      rw [h2, h3] at h1
      linarith
    have hsub : Metric.ball c (ε / 2) ⊆ Metric.ball c ε := Metric.ball_subset_ball (by linarith)
    have hpe : (p.1 + (q.1 - p.1), p.2) = (q.1, p.2) := by ext <;> simp
    have hqe : (q.1, p.2 + (q.2 - p.2)) = q := by ext <;> simp
    obtain ⟨he1, hi1, hint1⟩ := hrep_h k p (q.1 - p.1) hcW (hsub hp) (hpe.symm ▸ hmid)
    obtain ⟨he2, hi2, hint2⟩ := hrep_v k (q.1, p.2) (q.2 - p.2) hcW hmid (hqe.symm ▸ hsub hq)
    rw [hpe] at he1
    rw [hqe] at he2
    have h1r : p.1 + (q.1 - p.1) = q.1 := by omega
    have h2r : p.2 + (q.2 - p.2) = q.2 := by omega
    rw [h1r] at hint1; rw [h2r] at hint2
    refine ⟨by dsimp only [hvPath]; rw [pathEnd_append, he1, he2],
      (pathIn_append _ _ _ _ _).mpr ⟨hi1, he1.symm ▸ hi2⟩, ?_⟩
    dsimp only [hvPath]; rw [pathInt_append, he1, hint1, hint2]
    have hpr : (dyad k p).re = (p.1 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_re _ _
    have hpi : (dyad k p).im = (p.2 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_im _ _
    have hqr : (dyad k q).re = (q.1 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_re _ _
    have hqi : (dyad k q).im = (q.2 : ℝ) * (2 : ℝ)⁻¹ ^ k := gPt_im _ _
    dsimp only [lInt]; rw [hpr, hpi, hqr, hqi]
  have hdyad_scale : ∀ (m k : ℕ) (p : ℤ × ℤ),
      dyad (k + m) ((2 ^ m : ℤ) * p.1, (2 ^ m : ℤ) * p.2) = dyad k p := fun m k p => by
    have h1 : ∀ a : ℤ, (((2 ^ m : ℤ) * a : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) =
        (a : ℝ) * (2 : ℝ)⁻¹ ^ k := fun a => by
      push_cast
      have h2m : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ m * (a : ℝ) * (2 : ℝ)⁻¹ ^ (k + m)
          = (a : ℝ) * (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) := by rw [pow_add]; ring
        _ = (a : ℝ) * (2 : ℝ)⁻¹ ^ k := by rw [h2m, mul_one]
    simp only [dyad, gPt, h1]
  -- Pick basepoint (k₀, p₀) in W
  obtain ⟨z₀, hz₀⟩ := hWconn.nonempty
  obtain ⟨ε₀, hε₀, Hε₀⟩ := Metric.isOpen_iff.mp hWo z₀ hz₀
  obtain ⟨k₀, p₀, _, hp₀⟩ := hdyad_near z₀ hz₀ (ε₀ / 2) (half_pos hε₀)
  let sc (m : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := ((2 ^ m : ℤ) * p.1, (2 ^ m : ℤ) * p.2)
  have hsc_comp : ∀ m₁ m₂ p, sc m₁ (sc m₂ p) = sc (m₂ + m₁) p := fun m₁ m₂ p => by
    simp only [sc, pow_add]; ext <;> (dsimp; try ring)
  let Witness (z : ℂ) (ε : ℝ) (m : ℕ) (p : ℤ × ℤ) (l : List GridDir) : Prop :=
    0 < ε ∧ Metric.ball z ε ⊆ W ∧ dyad (k₀ + m) p ∈ Metric.ball z (ε / 2) ∧
      pathIn W ((2 : ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l ∧ pathEnd (sc m p₀) l = p
  have hwit_step : ∀ {z z' : ℂ} {ε ε' : ℝ} {m : ℕ} {p : ℤ × ℤ} {l : List GridDir},
      Witness z ε m p l → 0 < ε' → Metric.ball z' ε' ⊆ W →
      (Metric.ball z (ε / 2) ∩ Metric.ball z' (ε' / 2)).Nonempty →
      ∃ (m' : ℕ) (p' : ℤ × ℤ) (l' : List GridDir), Witness z' ε' m' p' l' ∧
        pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m')) (sc m' p₀) l' + lInt (dyad (k₀ + m') p') z' =
        pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l +
          lInt (dyad (k₀ + m) p) (dyad (k₀ + m') p') + lInt (dyad (k₀ + m') p') z' := by
    rintro z z' ε ε' m p l ⟨hε, hzW, hpb, hli, hle⟩ hε' hz'W ⟨u, hu1, hu2⟩
    have huo : IsOpen (Metric.ball z (ε / 2) ∩ Metric.ball z' (ε' / 2)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨η, hη, Hη⟩ := Metric.isOpen_iff.mp huo u ⟨hu1, hu2⟩
    have huW : u ∈ W := hzW (Metric.ball_subset_ball (by linarith) hu1)
    obtain ⟨k₁, q₁, _, hq₁⟩ := hdyad_near u huW η hη
    obtain ⟨hq1z, hq1z'⟩ := Hη hq₁
    let m' := m + k₁
    let d₁ := k₀ + m
    have hk_eq : k₁ + d₁ = k₀ + m' := by dsimp [d₁, m']; omega
    obtain ⟨hse, hsi, hsint⟩ := hscale k₁ (k₀ + m) (sc m p₀) l hli
    have hsc0 : sc k₁ (sc m p₀) = sc m' p₀ := hsc_comp k₁ m p₀
    have hsc1 : sc k₁ (pathEnd (sc m p₀) l) = sc k₁ p := by rw [hle]
    have hkm : (k₀ + m) + k₁ = k₀ + m' := by dsimp [m']; omega
    rw [hkm] at hsi hsint
    change pathEnd (sc k₁ (sc m p₀)) _ = sc k₁ (pathEnd (sc m p₀) l) at hse
    change pathIn W ((2 : ℝ)⁻¹ ^ (k₀ + m')) (sc k₁ (sc m p₀)) _ at hsi
    change pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m')) (sc k₁ (sc m p₀)) _ = _ at hsint
    rw [hsc0] at hse hsi hsint; rw [hsc1] at hse
    let p' : ℤ × ℤ := sc d₁ q₁
    have hdp : dyad (k₀ + m') (sc k₁ p) = dyad (k₀ + m) p := by
      rw [← hkm]; exact hdyad_scale k₁ (k₀ + m) p
    have hdp' : dyad (k₀ + m') p' = dyad k₁ q₁ := by
      rw [← hk_eq]; exact hdyad_scale d₁ k₁ q₁
    obtain ⟨hce, hci, hcint⟩ := hhv (k₀ + m') (sc k₁ p) p' hε hzW
      (by rwa [hdp]) (by rwa [hdp'])
    refine ⟨m', p', pathDouble^[k₁] l ++ hvPath (sc k₁ p) p',
      ⟨hε', hz'W, by rwa [hdp'],
        (pathIn_append _ _ _ _ _).mpr ⟨hsi, hse.symm ▸ hci⟩,
        by rw [pathEnd_append, hse, hce]⟩, ?_⟩
    rw [pathInt_append, hse, hsint, hcint, hdp]
  -- Reachable set equals W by connectedness!
  let R : Set ℂ := {z | ∃ ε m p l, Witness z ε m p l}
  have hR_sub : R ⊆ W := by
    rintro z ⟨ε, _, _, _, hε, hzW, _⟩; exact hzW (Metric.mem_ball_self hε)
  have hz₀R : z₀ ∈ R :=
    ⟨ε₀, 0, p₀, [], hε₀, Hε₀, by simpa using hp₀, trivial, by simp [sc, pathEnd]⟩
  have hR_open : IsOpen R := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, m, p, l, hw⟩
    refine ⟨ε / 2, half_pos hw.1, fun z' hz' => ?_⟩
    obtain ⟨ε', hε', hz'W⟩ := Metric.isOpen_iff.mp hWo z'
      (hw.2.1 (Metric.ball_subset_ball (by linarith [hw.1]) hz'))
    obtain ⟨m', p', l', hw', _⟩ := hwit_step hw hε' hz'W
      ⟨z', hz', Metric.mem_ball_self (half_pos hε')⟩
    exact ⟨ε', m', p', l', hw'⟩
  have hWR_open : IsOpen (W \ R) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzW, hzR⟩
    obtain ⟨ε, hε, Hε⟩ := Metric.isOpen_iff.mp hWo z hzW
    refine ⟨ε / 2, half_pos hε, fun z' hz' =>
      ⟨Hε (Metric.ball_subset_ball (by linarith) hz'), fun ⟨ε', m', p', l', hw'⟩ => hzR ?_⟩⟩
    obtain ⟨m, p, l, hw, _⟩ := hwit_step hw' hε Hε
      ⟨z', Metric.mem_ball_self (half_pos hw'.1), hz'⟩
    exact ⟨ε, m, p, l, hw⟩
  have hW_sub_R : W ⊆ R := by
    intro z hz
    by_contra hzR
    obtain ⟨u, _, huR, _, huNR⟩ := hWconn.isPreconnected R (W \ R) hR_open hWR_open
      (fun w hw => by_cases Or.inl (fun h => Or.inr ⟨hw, h⟩))
      ⟨z₀, hz₀, hz₀R⟩ ⟨z, hz, hz, hzR⟩
    exact huNR huR
  -- Independence of witness!
  have hwit_uniq : ∀ {z : ℂ} {ε₁ ε₂ : ℝ} {m₁ m₂ : ℕ} {p₁ p₂ : ℤ × ℤ} {l₁ l₂ : List GridDir},
      Witness z ε₁ m₁ p₁ l₁ → Witness z ε₂ m₂ p₂ l₂ →
      pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m₁)) (sc m₁ p₀) l₁ + lInt (dyad (k₀ + m₁) p₁) z =
      pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m₂)) (sc m₂ p₀) l₂ + lInt (dyad (k₀ + m₂) p₂) z := by
    rintro z ε₁ ε₂ m₁ m₂ p₁ p₂ l₁ l₂ hw₁ hw₂
    have hzW : z ∈ W := hw₁.2.1 (Metric.mem_ball_self hw₁.1)
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hw₁.1 hw₂.1
    obtain ⟨k₃, q₃, _, hq₃⟩ := hdyad_near z hzW (ε / 2) (half_pos hε)
    have hq3_1 : dyad k₃ q₃ ∈ Metric.ball z (ε₁ / 2) :=
      Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_left ε₁ ε₂) zero_le_two) hq₃
    have hq3_2 : dyad k₃ q₃ ∈ Metric.ball z (ε₂ / 2) :=
      Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_right ε₁ ε₂) zero_le_two) hq₃
    let M := m₁ + m₂ + k₃
    let a₁ := m₂ + k₃
    let a₂ := m₁ + k₃
    let a₃ := k₀ + m₁ + m₂
    have ha1 : (k₀ + m₁) + a₁ = k₀ + M := by dsimp [a₁, M]; omega
    have ha2 : (k₀ + m₂) + a₂ = k₀ + M := by dsimp [a₂, M]; omega
    have ha3 : k₃ + a₃ = k₀ + M := by dsimp [a₃, M]; omega
    obtain ⟨se1, si1, sint1⟩ := hscale a₁ (k₀ + m₁) (sc m₁ p₀) l₁ hw₁.2.2.2.1
    obtain ⟨se2, si2, sint2⟩ := hscale a₂ (k₀ + m₂) (sc m₂ p₀) l₂ hw₂.2.2.2.1
    change pathEnd (sc a₁ (sc m₁ p₀)) _ = sc a₁ (pathEnd (sc m₁ p₀) l₁) at se1
    change pathIn W _ (sc a₁ (sc m₁ p₀)) _ at si1
    change pathInt f _ (sc a₁ (sc m₁ p₀)) _ = _ at sint1
    change pathEnd (sc a₂ (sc m₂ p₀)) _ = sc a₂ (pathEnd (sc m₂ p₀) l₂) at se2
    change pathIn W _ (sc a₂ (sc m₂ p₀)) _ at si2
    change pathInt f _ (sc a₂ (sc m₂ p₀)) _ = _ at sint2
    rw [hsc_comp, show m₁ + a₁ = M by dsimp [a₁, M]; omega] at se1 si1 sint1
    rw [hw₁.2.2.2.2] at se1; rw [ha1] at si1 sint1
    rw [hsc_comp, show m₂ + a₂ = M by dsimp [a₂, M]; omega] at se2 si2 sint2
    rw [hw₂.2.2.2.2] at se2; rw [ha2] at si2 sint2
    have hd1 : dyad (k₀ + M) (sc a₁ p₁) = dyad (k₀ + m₁) p₁ := by
      rw [← ha1]; exact hdyad_scale a₁ (k₀ + m₁) p₁
    have hd2 : dyad (k₀ + M) (sc a₂ p₂) = dyad (k₀ + m₂) p₂ := by
      rw [← ha2]; exact hdyad_scale a₂ (k₀ + m₂) p₂
    have hd3 : dyad (k₀ + M) (sc a₃ q₃) = dyad k₃ q₃ := by
      rw [← ha3]; exact hdyad_scale a₃ k₃ q₃
    obtain ⟨ce1, ci1, cint1⟩ := hhv (k₀ + M) (sc a₁ p₁) (sc a₃ q₃) hw₁.1 hw₁.2.1
      (by rw [hd1]; exact hw₁.2.2.1) (by rw [hd3]; exact hq3_1)
    obtain ⟨ce2, ci2, cint2⟩ := hhv (k₀ + M) (sc a₂ p₂) (sc a₃ q₃) hw₂.1 hw₂.2.1
      (by rw [hd2]; exact hw₂.2.2.1) (by rw [hd3]; exact hq3_2)
    let L₁ := pathDouble^[a₁] l₁ ++ hvPath (sc a₁ p₁) (sc a₃ q₃)
    let L₂ := pathDouble^[a₂] l₂ ++ hvPath (sc a₂ p₂) (sc a₃ q₃)
    have hL1e : pathEnd (sc M p₀) L₁ = sc a₃ q₃ := by simp [L₁, pathEnd_append, se1, ce1]
    have hL2e : pathEnd (sc M p₀) L₂ = sc a₃ q₃ := by simp [L₂, pathEnd_append, se2, ce2]
    have hL1i : pathIn W ((2 : ℝ)⁻¹ ^ (k₀ + M)) (sc M p₀) L₁ :=
      (pathIn_append _ _ _ _ _).mpr ⟨si1, se1.symm ▸ ci1⟩
    have hL2i : pathIn W ((2 : ℝ)⁻¹ ^ (k₀ + M)) (sc M p₀) L₂ :=
      (pathIn_append _ _ _ _ _).mpr ⟨si2, se2.symm ▸ ci2⟩
    have hloop : pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + M)) (sc M p₀) (L₁ ++ pathRev L₂) = 0 :=
      pathInt_closed_eq_zero hWo hWb hWc hf (by positivity)
        ((pathIn_append _ _ _ _ _).mpr ⟨hL1i, hL1e.symm ▸ hL2e ▸ pathIn_rev hL2i⟩)
        (by rw [pathEnd_append, hL1e, ← hL2e, pathEnd_rev])
    rw [pathInt_append, hL1e, ← hL2e, pathInt_rev] at hloop
    simp only [L₁, L₂, pathInt_append, se1, se2, sint1, sint2, cint1, cint2, hd1, hd2, hd3] at hloop
    have ha_1 := hlInt_add hw₁.1 hw₁.2.1 hw₁.2.2.1 hq3_1 (Metric.mem_ball_self (half_pos hw₁.1))
    have ha_2 := hlInt_add hw₂.1 hw₂.2.1 hw₂.2.2.1 hq3_2 (Metric.mem_ball_self (half_pos hw₂.1))
    linear_combination hloop - ha_1 + ha_2
  -- Define F and prove HasDerivAt F (f z) z for every z ∈ W!
  let F : ℂ → ℂ := fun z =>
    if hz : z ∈ W then
      let ε := (hW_sub_R hz).choose
      let m := (hW_sub_R hz).choose_spec.choose
      let p := (hW_sub_R hz).choose_spec.choose_spec.choose
      let l := (hW_sub_R hz).choose_spec.choose_spec.choose_spec.choose
      pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l + lInt (dyad (k₀ + m) p) z
    else 0
  have hF_eq : ∀ {z : ℂ} (hz : z ∈ W) {ε : ℝ} {m : ℕ} {p : ℤ × ℤ} {l : List GridDir},
      Witness z ε m p l →
      F z = pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l + lInt (dyad (k₀ + m) p) z := by
    intro z hz ε m p l hw
    simp only [F, dif_pos hz]
    exact hwit_uniq (hW_sub_R hz).choose_spec.choose_spec.choose_spec.choose_spec hw
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨ε, m, p, l, hw⟩ := hW_sub_R hz
  have hloc : F =ᶠ[𝓝 z] fun z' =>
      pathInt f ((2 : ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l + lInt (dyad (k₀ + m) p) z' := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hw.1)] with z' hz'
    have hz'W : z' ∈ W := hw.2.1 (Metric.ball_subset_ball (by linarith [hw.1]) hz')
    obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z' hz'
    have hδW : Metric.ball z' δ ⊆ W := fun u hu =>
      hw.2.1 (Metric.ball_subset_ball (by linarith [hw.1]) (hδb hu))
    obtain ⟨m', p', l', hw', hval⟩ := hwit_step hw hδ hδW
      ⟨z', hz', Metric.mem_ball_self (half_pos hδ)⟩
    rw [hF_eq hz'W hw', hval, add_assoc,
      hlInt_add hw.1 hw.2.1 hw.2.2.1 (hδb (Metric.ball_subset_ball (by linarith) hw'.2.2.1)) hz']
  exact ((hlInt_deriv hw.1 hw.2.1 hw.2.2.1
    (Metric.mem_ball_self (half_pos hw.1))).const_add _).congr_of_eventuallyEq hloc

private lemma exists_holo_log {W : Set ℂ} (hWo : IsOpen W) (hWb : Bornology.IsBounded W)
    (hWconn : IsConnected W) (hWc : IsPreconnected Wᶜ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (hne : ∀ z ∈ W, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ ∀ z ∈ W, Complex.exp (g z) = f z := by
  have hfd : DifferentiableOn ℂ (deriv f) W := fun z hz =>
    ((hf.analyticAt (hWo.mem_nhds hz)).deriv.differentiableAt).differentiableWithinAt
  have hquot : DifferentiableOn ℂ (fun z => deriv f z / f z) W :=
    hfd.div hf hne
  obtain ⟨G, hG⟩ := exists_holo_primitive hWo hWb hWconn hWc hquot
  obtain ⟨w₀, hw₀⟩ := hWconn.nonempty
  let g : ℂ → ℂ := fun z => G z + (Complex.log (f w₀) - G w₀)
  have hgd : ∀ z ∈ W, HasDerivAt g (deriv f z / f z) z := fun z hz => by
    exact (hG z hz).add_const (Complex.log (f w₀) - G w₀)
  let H : ℂ → ℂ := fun z => f z * Complex.exp (-g z)
  have hHd : ∀ z ∈ W, HasDerivAt H 0 z := fun z hz => by
    have h1 : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun u => Complex.exp (-g u))
        (Complex.exp (-g z) * -(deriv f z / f z)) z :=
      Complex.hasDerivAt_exp (-g z) |>.comp z (hgd z hz).neg
    have h3 := h1.mul h2
    have hzero : deriv f z * Complex.exp (-g z) +
        f z * (Complex.exp (-g z) * -(deriv f z / f z)) = 0 := by
      have hfne := hne z hz
      field_simp; ring
    rwa [hzero] at h3
  have hHconst : ∀ z ∈ W, H z = H w₀ := fun z hz =>
    hWo.is_const_of_deriv_eq_zero hWconn.isPreconnected
      (fun u hu => (hHd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hHd u hu).deriv) hz hw₀
  have hHw₀ : H w₀ = 1 := by
    simp only [H, g, add_sub_cancel, Complex.exp_neg, Complex.exp_log (hne w₀ hw₀),
      mul_inv_cancel₀ (hne w₀ hw₀)]
  refine ⟨g, fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have h1 : f z * Complex.exp (-g z) = 1 := (hHconst z hz).trans hHw₀
  calc Complex.exp (g z) = (f z * Complex.exp (-g z)) * Complex.exp (g z) := by rw [h1, one_mul]
    _ = f z * Complex.exp (-g z + g z) := by rw [mul_assoc, ← Complex.exp_add]
    _ = f z := by simp

private lemma exists_holo_sqrt {W : Set ℂ} (hWo : IsOpen W) (hWb : Bornology.IsBounded W)
    (hWconn : IsConnected W) (hWc : IsPreconnected Wᶜ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (hne : ∀ z ∈ W, f z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s W ∧ ∀ z ∈ W, s z ^ 2 = f z := by
  obtain ⟨g, hgd, hge⟩ := exists_holo_log hWo hWb hWconn hWc hf hne
  refine ⟨fun z => Complex.exp (g z / 2),
    (hgd.div_const 2).cexp, fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, hge z hz]

/-! ### Part 2B: Riemann Mapping Theorem for bounded open `W` with `Wᶜ` preconnected -/

/-- Open mapping theorem for nonconstant holomorphic functions on a connected open set in `ℂ`,
proved via the minimum-modulus principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`). -/
private lemma holo_open_map {W : Set ℂ} (hWo : IsOpen W) (hWconn : IsConnected W)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hnc : ∃ a ∈ W, ∃ b ∈ W, f a ≠ f b)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) {ε : ℝ} (hε : 0 < ε) (hsub : Metric.ball z₀ ε ⊆ W) :
    f z₀ ∈ interior (f '' Metric.ball z₀ ε) := by
  have han : AnalyticOnNhd ℂ (fun z => f z - f z₀) W :=
    (hf.sub (differentiableOn_const (f z₀))).analyticOnNhd hWo
  have hnot_ev : ¬ ((fun z => f z - f z₀) =ᶠ[𝓝 z₀] 0) := fun hev => by
    have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWconn.isPreconnected hz₀ hev
    obtain ⟨a, ha, b, hb, hab⟩ := hnc
    exact hab ((sub_eq_zero.mp (hzero ha)).trans (sub_eq_zero.mp (hzero hb)).symm)
  have hev_ne : ∀ᶠ z in 𝓝[≠] z₀, f z - f z₀ ≠ 0 :=
    (han z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ, hδ, Hδ⟩ := hev_ne
  let r := min (ε / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hcbW : Metric.closedBall z₀ r ⊆ W :=
    (Metric.closedBall_subset_ball hrε).trans hsub
  have hsph_ne : ∀ z ∈ Metric.sphere z₀ r, f z - f z₀ ≠ 0 := fun z hz =>
    Hδ (by rw [mem_sphere.mp hz]; exact hrδ)
      (fun he => hr.ne' (by rw [← mem_sphere.mp hz, he, dist_self]))
  have hsph_cp : IsCompact (Metric.sphere z₀ r) := isCompact_sphere z₀ r
  have hsph_nonempty : (Metric.sphere z₀ r).Nonempty :=
    ⟨z₀ + r, by simp [abs_of_pos hr]⟩
  obtain ⟨zm, hzm, hmin⟩ := hsph_cp.exists_isMinOn hsph_nonempty
    ((hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcbW)).sub
      continuousOn_const).norm
  let μ := ‖f zm - f z₀‖
  have hμ : 0 < μ := norm_pos_iff.mpr (hsph_ne zm hzm)
  rw [mem_interior]
  refine ⟨Metric.ball (f z₀) (μ / 2), ?_, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hμ)⟩
  intro w hw
  have hwd : ‖w - f z₀‖ < μ / 2 := mem_ball_iff_norm.mp hw
  by_contra hnot
  have hsph_lb : ∀ z ∈ Metric.sphere z₀ r, μ / 2 ≤ ‖f z - w‖ := fun z hz => by
    have h1 : μ ≤ ‖f z - f z₀‖ := hmin hz
    have h2 : ‖f z - f z₀‖ ≤ ‖f z - w‖ + ‖w - f z₀‖ := by
      simpa using norm_add_le (f z - w) (w - f z₀)
    linarith
  have hne_cb : ∀ z ∈ Metric.closedBall z₀ r, f z - w ≠ 0 := fun z hz he => by
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hlt | heq
    · exact hnot ⟨z, Metric.ball_subset_ball hrε.le hlt, sub_eq_zero.mp he⟩
    · have := hsph_lb z (mem_sphere.mpr heq)
      rw [he, norm_zero] at this; linarith
  have hdiff_inv : DiffContOnCl ℂ (fun z => (f z - w)⁻¹) (Metric.ball z₀ r) := by
    refine ⟨(hf.mono (Metric.ball_subset_closedBall.trans hcbW)).sub
        (differentiableOn_const w) |>.inv (fun z hz => hne_cb z (Metric.ball_subset_closedBall hz)),
      ?_⟩
    rw [closure_ball z₀ hr.ne']
    exact ((hf.continuousOn.mono hcbW).sub continuousOn_const).inv₀ hne_cb
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := z₀) (r := r)) hdiff_inv (C := (μ / 2)⁻¹)
    (by
      rw [frontier_ball z₀ hr.ne']
      intro z hz
      rw [norm_inv]
      exact inv_anti₀ (half_pos hμ) (hsph_lb z hz))
    (closure_ball z₀ hr.ne' ▸ Metric.mem_closedBall_self hr.le)
  rw [norm_inv, norm_sub_rev] at hmax
  have hlt_inv : (μ / 2)⁻¹ < ‖w - f z₀‖⁻¹ := by
    by_cases hw0 : w = f z₀
    · exfalso; exact hnot ⟨z₀, Metric.mem_ball_self hε, hw0.symm⟩
    · exact (inv_lt_inv₀ (half_pos hμ) (norm_pos_iff.mpr (sub_ne_zero.mpr hw0))).mpr hwd
  linarith

/-- Hurwitz's theorem for injective holomorphic functions. -/
private lemma hurwitz_injOn {W : Set ℂ} (hWo : IsOpen W) (hWconn : IsConnected W)
    {fn : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hfn : ∀ n, DifferentiableOn ℂ (fn n) W) (hinj : ∀ n, InjOn (fn n) W)
    (htend : TendstoLocallyUniformlyOn fn f atTop W)
    (hf : DifferentiableOn ℂ f W) (hnc : ∃ a ∈ W, ∃ b ∈ W, f a ≠ f b) :
    InjOn f W := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne12
  let g : ℂ → ℂ := fun z => f z - f z₁
  have hgan : AnalyticOnNhd ℂ g W :=
    (hf.sub (differentiableOn_const (f z₁))).analyticOnNhd hWo
  have hg_not0 : ¬ (g =ᶠ[𝓝 z₂] 0) := fun hev => by
    have hzero := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWconn.isPreconnected hz₂ hev
    obtain ⟨a, ha, b, hb, hab⟩ := hnc
    exact hab ((sub_eq_zero.mp (hzero ha)).trans (sub_eq_zero.mp (hzero hb)).symm)
  obtain ⟨m, h, hhan, hhz₂, hfac⟩ :=
    ((hgan z₂ hz₂).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hg_not0
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have hgz₂ : g z₂ = (z₂ - z₂) ^ m • h z₂ := hfac.self_of_nhds
    simp [hm0', g, hfeq] at hgz₂
    exact hhz₂ hgz₂.symm
  have hev_all : ∀ᶠ z in 𝓝 z₂, g z = (z - z₂) ^ m * h z ∧ AnalyticAt ℂ h z ∧
      ‖h z - h z₂‖ < ‖h z₂‖ ∧ z ∈ W := by
    filter_upwards [hfac, hhan.eventually_analyticAt,
      hhan.continuousAt (Metric.ball_mem_nhds (h z₂) (norm_pos_iff.mpr hhz₂)),
      hWo.mem_nhds hz₂] with z h1 h2 h3 h4
    exact ⟨by simpa [smul_eq_mul] using h1, h2, by simpa [dist_eq_norm] using h3, h4⟩
  obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.mp hev_all
  let r : ℝ := min (δ / 3) (‖z₂ - z₁‖ / 3)
  have hr : 0 < r := lt_min (by positivity) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm
    hne12))) three_pos)
  have h2rδ : ∀ {z : ℂ}, z ∈ Metric.closedBall z₂ (2 * r) → dist z z₂ < δ := fun hz =>
    lt_of_le_of_lt (mem_closedBall.mp hz) (by have : r ≤ δ / 3 := min_le_left _ _; linarith)
  have hcb2W : Metric.closedBall z₂ (2 * r) ⊆ W := fun z hz => (Hδ (h2rδ hz)).2.2.2
  have hz₁_out : z₁ ∉ Metric.closedBall z₂ (2 * r) := fun hz => by
    have h1 : ‖z₁ - z₂‖ ≤ 2 * r := mem_closedBall_iff_norm.mp hz
    have h2 : r ≤ ‖z₂ - z₁‖ / 3 := min_le_right _ _
    rw [norm_sub_rev] at h1
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne12))]
  -- 1. Compute ∮_{|z - z₂| = r} (deriv g z / g z) dz = 2πI * m ≠ 0!
  have hh_ne : ∀ z ∈ Metric.ball z₂ δ, h z ≠ 0 := fun z hz he => by
    have := (Hδ hz).2.2.1; rw [he, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hh_diff : DifferentiableOn ℂ (fun z => deriv h z / h z) (Metric.ball z₂ (2 * r)) := by
    intro z hz
    have hzd : dist z z₂ < δ := h2rδ (Metric.ball_subset_closedBall hz)
    have ha : AnalyticAt ℂ h z := (Hδ hzd).2.1
    exact (ha.deriv.differentiableAt.div ha.differentiableAt (hh_ne z hzd)).differentiableWithinAt
  have hint_h : (∮ z in C(z₂, r), deriv h z / h z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      (hh_diff.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
      (fun z hz => (hh_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz.1))))
  have hlogd_g : ∀ z ∈ Metric.sphere z₂ r,
      deriv g z / g z = (m : ℂ) * (z - z₂)⁻¹ + deriv h z / h z := fun z hz => by
    have hzd : dist z z₂ < δ :=
      h2rδ (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hz))
    have hzne : z - z₂ ≠ 0 := sub_ne_zero.mpr fun he =>
      hr.ne' (by simpa [he] using (mem_sphere.mp hz).symm)
    have hhne : h z ≠ 0 := hh_ne z hzd
    have hda : HasDerivAt g
        ((m : ℂ) * (z - z₂) ^ (m - 1) * h z + (z - z₂) ^ m * deriv h z) z := by
      have hp : HasDerivAt (fun u : ℂ => (u - z₂) ^ m) ((m : ℂ) * (z - z₂) ^ (m - 1)) z := by
        have hd := HasDerivAt.pow (f := fun u : ℂ => u - z₂) ((hasDerivAt_id z).sub_const z₂) m
        rw [mul_one] at hd; exact hd
      have hmul := hp.mul (Hδ hzd).2.1.differentiableAt.hasDerivAt
      exact hmul.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzd) fun u hu => (Hδ hu).1)
    rw [hda.deriv, (Hδ hzd).1]
    have hpow : (z - z₂) ^ m = (z - z₂) ^ (m - 1) * (z - z₂) := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ]
    have hpne : (z - z₂) ^ (m - 1) ≠ 0 := pow_ne_zero _ hzne
    rw [hpow]; field_simp [hzne, hhne, hpne]
  have hint_g : (∮ z in C(z₂, r), deriv g z / g z) = (m : ℂ) * (2 * Real.pi * I) := by
    rw [circleIntegral.integral_congr hr.le hlogd_g]
    have hi1 : CircleIntegrable (fun z : ℂ => (m : ℂ) * (z - z₂)⁻¹) z₂ r :=
      ContinuousOn.circleIntegrable hr.le fun z hz =>
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
          (sub_ne_zero.mpr fun he => hr.ne' (by
            have h0 : z = z₂ := he; rw [← mem_sphere.mp hz, h0, dist_self])))).continuousWithinAt
    have hi2 : CircleIntegrable (fun z : ℂ => deriv h z / h z) z₂ r :=
      (hh_diff.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by
          linarith)))).circleIntegrable hr.le
    rw [circleIntegral.integral_add hi1 hi2, hint_h, add_zero,
      circleIntegral.integral_const_mul]
    have hci := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable hr
      Set.countable_empty (f := fun _ : ℂ => (1 : ℂ)) (c := z₂) continuousOn_const
      (fun _ _ => differentiableAt_const (1 : ℂ))
    simp only [smul_eq_mul, mul_one] at hci
    rw [hci]
  have hint_g_pos : 0 < ‖∮ z in C(z₂, r), deriv g z / g z‖ := by
    rw [hint_g]
    exact norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero))
  -- 2. For large n, ∮ (deriv gn / gn) = 0 (since gn ≠ 0 on closedBall z₂ (3r/2)) yet → ∮ (deriv g
  -- / g)!
  let gn : ℕ → ℂ → ℂ := fun n z => fn n z - fn n z₁
  have hg_sph_ne : ∀ z ∈ Metric.sphere z₂ r, g z ≠ 0 := fun z hz => by
    rw [(Hδ (h2rδ (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.sphere_subset_closedBall hz)))).1]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr fun he =>
        hr.ne' (by simpa [he] using (mem_sphere.mp hz).symm)))
      (hh_ne z (h2rδ (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.sphere_subset_closedBall hz))))
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z₂ r).exists_isMinOn
    ⟨z₂ + r, by simp [abs_of_pos hr]⟩
    (((hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2W))).sub
      continuousOn_const).norm)
  let μ := ‖g zm‖
  have hμ : 0 < μ := norm_pos_iff.mpr (hg_sph_ne zm hzm)
  obtain ⟨zM, hzM, hmax_dg⟩ := (isCompact_sphere z₂ r).exists_isMaxOn
    ⟨z₂ + r, by simp [abs_of_pos hr]⟩
    (ContinuousOn.mono (fun z hz =>
      ((hf.analyticAt (hWo.mem_nhds hz)).deriv.continuousAt).continuousWithinAt)
      (Metric.sphere_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2W))).norm
  let Mdg := ‖deriv f zM‖ + 1
  have hMdg : 0 < Mdg := by positivity
  have hunif_cb : TendstoUniformlyOn fn f atTop (Metric.closedBall z₂ (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp htend _ hcb2W
      (isCompact_closedBall z₂ (2 * r))
  have hpt_z₁ : Tendsto (fun n => fn n z₁) atTop (𝓝 (f z₁)) := htend.tendsto_at hz₁
  have hev_unif : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall z₂ (2 * r), ‖fn n z - f z‖ < ε := fun ε hε => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cb ε hε] with n hn z hz
    rw [← dist_eq_norm, dist_comm]; exact hn z hz
  -- Derivative uniform bound on sphere z₂ r via Cauchy estimate of radius r
  have hderiv_unif : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.sphere z₂ r, ‖deriv (gn n) z - deriv g z‖ ≤ ε / r := fun ε hε => by
    filter_upwards [hev_unif ε hε] with n hn z hz
    have hdiff_sub : DiffContOnCl ℂ (fun u => fn n u - f u) (Metric.ball z r) := by
      have hcb_sub : Metric.closedBall z r ⊆ Metric.closedBall z₂ (2 * r) := fun u hu => by
        rw [mem_closedBall] at hu ⊢
        calc dist u z₂ ≤ dist u z + dist z z₂ := dist_triangle u z z₂
          _ ≤ r + r := by linarith [mem_sphere.mp hz]
          _ = 2 * r := by ring
      exact ⟨((hfn n).sub hf).mono (Metric.ball_subset_closedBall.trans (hcb_sub.trans hcb2W)),
        by rw [closure_ball z hr.ne']; exact ((hfn n).sub hf).continuousOn.mono (hcb_sub.trans
          hcb2W)⟩
    have hce := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff_sub (C := ε)
      (fun u hu => (hn u (by
        rw [mem_closedBall]
        calc dist u z₂ ≤ dist u z + dist z z₂ := dist_triangle u z z₂
          _ = 2 * r := by rw [mem_sphere.mp hu, mem_sphere.mp hz]; ring)).le)
    have hd1 : deriv (gn n) z = deriv (fn n) z :=
      deriv_sub_const (f := fn n) (fn n z₁)
    have hd2 : deriv g z = deriv f z := deriv_sub_const (f := f) (f z₁)
    have hd3 : deriv (fun u => fn n u - f u) z = deriv (fn n) z - deriv f z :=
      deriv_sub ((hfn n).differentiableAt (hWo.mem_nhds (hcb2W (Metric.closedBall_subset_closedBall
        (by linarith) (Metric.sphere_subset_closedBall hz)))))
        (hf.differentiableAt (hWo.mem_nhds (hcb2W (Metric.closedBall_subset_closedBall (by
          linarith) (Metric.sphere_subset_closedBall hz)))))
    rwa [hd1, hd2, ← hd3]
  -- Pick η small enough that 2πr * bound < ‖∮ deriv g / g‖
  let K₀ := ‖∮ z in C(z₂, r), deriv g z / g z‖
  let η₁ := min (μ / 4) (K₀ * μ ^ 2 / (16 * Real.pi * r * Mdg))
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  let η₂ := r * (K₀ * μ / (16 * Real.pi * r))
  have hη₂ : 0 < η₂ := by positivity
  have hev_all_n : ∀ᶠ n in atTop,
      (∀ z ∈ Metric.closedBall z₂ (2 * r), ‖fn n z - f z‖ < η₁ / 2) ∧
      fn n z₁ ∈ Metric.ball (f z₁) (η₁ / 2) ∧
      (∀ z ∈ Metric.sphere z₂ r, ‖deriv (gn n) z - deriv g z‖ ≤ η₂ / r) :=
    (hev_unif (η₁ / 2) (half_pos hη₁)).and
      ((hpt_z₁.eventually (Metric.ball_mem_nhds (f z₁) (half_pos hη₁))).and (hderiv_unif η₂ hη₂))
  obtain ⟨n, hn1, hn2, hn3⟩ := hev_all_n.exists
  have hgn_zero : (∮ z in C(z₂, r), deriv (gn n) z / gn n z) = 0 := by
    have hgn_d : DifferentiableOn ℂ (fun z => deriv (gn n) z / gn n z)
        (Metric.ball z₂ (2 * r)) := by
      intro z hz
      have hzW : z ∈ W := hcb2W (Metric.ball_subset_closedBall hz)
      have ha : AnalyticAt ℂ (gn n) z :=
        ((hfn n).sub (differentiableOn_const (fn n z₁))).analyticAt (hWo.mem_nhds hzW)
      have hne0 : gn n z ≠ 0 := sub_ne_zero.mpr fun he =>
        hz₁_out (hinj n hzW hz₁ he ▸ Metric.ball_subset_closedBall hz)
      exact (ha.deriv.differentiableAt.div ha.differentiableAt hne0).differentiableWithinAt
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty
      (hgn_d.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
      (fun z hz => hgn_d.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz.1)))
  have hdiff_bound : ∀ z ∈ Metric.sphere z₂ r,
      ‖deriv (gn n) z / gn n z - deriv g z / g z‖ ≤ K₀ / (4 * Real.pi * r) := by
    intro z hz
    have hgz_lb : μ ≤ ‖g z‖ := hmin hz
    have hgn_close : ‖gn n z - g z‖ < η₁ := by
      have h1 := hn1 z (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.sphere_subset_closedBall hz))
      have h2 : ‖fn n z₁ - f z₁‖ < η₁ / 2 := by simpa [dist_eq_norm] using hn2
      calc ‖gn n z - g z‖ = ‖(fn n z - f z) - (fn n z₁ - f z₁)‖ := by dsimp [gn, g]; ring_nf
        _ ≤ ‖fn n z - f z‖ + ‖fn n z₁ - f z₁‖ := norm_sub_le _ _
        _ < η₁ / 2 + η₁ / 2 := add_lt_add h1 h2
        _ = η₁ := add_halves η₁
    have hgn_lb : μ / 2 ≤ ‖gn n z‖ := by
      have h1 : η₁ ≤ μ / 4 := min_le_left _ _
      have h2 : ‖g z‖ ≤ ‖gn n z‖ + ‖gn n z - g z‖ := by
        simpa using norm_sub_le (gn n z) (gn n z - g z)
      linarith
    have hgn_pos : 0 < ‖gn n z‖ := by linarith
    have hgz_pos : 0 < ‖g z‖ := by linarith
    have hdg_ub : ‖deriv g z‖ ≤ Mdg := by
      rw [show deriv g z = deriv f z from deriv_sub_const (f z₁)]
      have : ‖deriv f z‖ ≤ ‖deriv f zM‖ := hmax_dg hz
      dsimp [Mdg]; linarith
    have hsplit : deriv (gn n) z / gn n z - deriv g z / g z =
        (deriv (gn n) z - deriv g z) / gn n z +
          deriv g z * (g z - gn n z) / (gn n z * g z) := by
      have h1 : gn n z ≠ 0 := norm_ne_zero_iff.mp hgn_pos.ne'
      have h2 : g z ≠ 0 := norm_ne_zero_iff.mp hgz_pos.ne'
      field_simp; ring
    rw [hsplit]
    have ht1 : ‖(deriv (gn n) z - deriv g z) / gn n z‖ ≤ K₀ / (8 * Real.pi * r) := by
      rw [norm_div]
      have hd := hn3 z hz
      have hd' : ‖deriv (gn n) z - deriv g z‖ ≤ K₀ * μ / (16 * Real.pi * r) := by
        rwa [mul_div_cancel_left₀ _ hr.ne'] at hd
      calc ‖deriv (gn n) z - deriv g z‖ / ‖gn n z‖
          ≤ (K₀ * μ / (16 * Real.pi * r)) / (μ / 2) :=
            div_le_div₀ (by positivity) hd' (half_pos hμ) hgn_lb
        _ = K₀ / (8 * Real.pi * r) := by field_simp [hμ.ne']; ring
    have ht2 : ‖deriv g z * (g z - gn n z) / (gn n z * g z)‖ ≤ K₀ / (8 * Real.pi * r) := by
      rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
      have hnum : ‖deriv g z‖ * ‖gn n z - g z‖ ≤ Mdg * (K₀ * μ ^ 2 / (16 * Real.pi * r * Mdg)) :=
        mul_le_mul hdg_ub (hgn_close.le.trans (min_le_right _ _)) (norm_nonneg _) hMdg.le
      have hden : (μ / 2) * μ ≤ ‖gn n z‖ * ‖g z‖ :=
        mul_le_mul hgn_lb hgz_lb hμ.le (by positivity)
      calc ‖deriv g z‖ * ‖gn n z - g z‖ / (‖gn n z‖ * ‖g z‖)
          ≤ (Mdg * (K₀ * μ ^ 2 / (16 * Real.pi * r * Mdg))) / ((μ / 2) * μ) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = K₀ / (8 * Real.pi * r) := by field_simp [hμ.ne', hMdg.ne']; ring
    calc ‖(deriv (gn n) z - deriv g z) / gn n z +
            deriv g z * (g z - gn n z) / (gn n z * g z)‖
        ≤ ‖(deriv (gn n) z - deriv g z) / gn n z‖ +
            ‖deriv g z * (g z - gn n z) / (gn n z * g z)‖ := norm_add_le _ _
      _ ≤ K₀ / (8 * Real.pi * r) + K₀ / (8 * Real.pi * r) := add_le_add ht1 ht2
      _ = K₀ / (4 * Real.pi * r) := by ring
  have hci_gn : CircleIntegrable (fun z => deriv (gn n) z / gn n z) z₂ r :=
    ContinuousOn.circleIntegrable hr.le fun z hz => by
      have hzW : z ∈ W :=
        hcb2W (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall
          hz))
      have ha : AnalyticAt ℂ (gn n) z :=
        ((hfn n).sub (differentiableOn_const (fn n z₁))).analyticAt (hWo.mem_nhds hzW)
      have hne0 : gn n z ≠ 0 := sub_ne_zero.mpr fun he =>
        hz₁_out (hinj n hzW hz₁ he ▸ Metric.closedBall_subset_closedBall (by linarith)
          (Metric.sphere_subset_closedBall hz))
      exact (ha.deriv.continuousAt.div ha.continuousAt hne0).continuousWithinAt
  have hci_g : CircleIntegrable (fun z => deriv g z / g z) z₂ r :=
    ContinuousOn.circleIntegrable hr.le fun z hz => by
      have hzW : z ∈ W :=
        hcb2W (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall
          hz))
      have ha : AnalyticAt ℂ g z := hgan z hzW
      exact (ha.deriv.continuousAt.div ha.continuousAt (hg_sph_ne z hz)).continuousWithinAt
  have hle_half : K₀ ≤ K₀ / 2 := by
    calc K₀ = ‖(∮ z in C(z₂, r), deriv (gn n) z / gn n z) -
                  (∮ z in C(z₂, r), deriv g z / g z)‖ := by
            rw [hgn_zero, zero_sub, norm_neg]
      _ = ‖∮ z in C(z₂, r), (deriv (gn n) z / gn n z - deriv g z / g z)‖ := by
            rw [circleIntegral.integral_sub hci_gn hci_g]
      _ ≤ 2 * Real.pi * r * (K₀ / (4 * Real.pi * r)) :=
            circleIntegral.norm_integral_le_of_norm_le_const hr.le hdiff_bound
      _ = K₀ / 2 := by field_simp [Real.pi_ne_zero, hr.ne']; ring
  linarith [hint_g_pos]

/-- An injective holomorphic function on an open set in `ℂ` has nonvanishing derivative. -/
private lemma deriv_ne_zero_of_injOn {W : Set ℂ} (hWo : IsOpen W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (hinj : InjOn f W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) :
    deriv f z₀ ≠ 0 := by
  intro hd0
  let g : ℂ → ℂ := fun z => f z - f z₀
  have hgan : AnalyticAt ℂ g z₀ :=
    (hf.sub (differentiableOn_const (f z₀))).analyticAt (hWo.mem_nhds hz₀)
  have hg_not0 : ¬ (g =ᶠ[𝓝 z₀] 0) := fun hev => by
    obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.mp (hev.and (hWo.mem_nhds hz₀))
    let z₁ : ℂ := z₀ + ((δ / 2 : ℝ) : ℂ)
    have hz₁d : dist z₁ z₀ < δ := by
      rw [dist_eq_norm, show z₁ - z₀ = ((δ / 2 : ℝ) : ℂ) by simp [z₁], Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hne : z₁ ≠ z₀ := fun he => by
      have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination he
      exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.mp this)
    exact hne (hinj (Hδ hz₁d).2 hz₀ (sub_eq_zero.mp (Hδ hz₁d).1))
  obtain ⟨m, h, hhan, hhz₀, hfac⟩ :=
    (hgan.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hg_not0
  have hm2 : 2 ≤ m := by
    by_contra hlt
    interval_cases m
    · have h0 : g z₀ = h z₀ := by simpa using hfac.self_of_nhds
      simp [g] at h0; exact hhz₀ h0.symm
    · have h1 : HasDerivAt g (1 * h z₀ + 0 * deriv h z₀) z₀ := by
        have := ((hasDerivAt_id z₀).sub_const z₀).mul hhan.differentiableAt.hasDerivAt
        simpa using this.congr_of_eventuallyEq (by
          filter_upwards [hfac] with z hz using by simpa [smul_eq_mul] using hz)
      have hdg : deriv g z₀ = 0 := by rw [show deriv g z₀ = deriv f z₀ from deriv_sub_const _, hd0]
      rw [h1.deriv] at hdg; simp at hdg; exact hhz₀ hdg
  -- Build local m-th root u(z) = (z - z₀) * exp((log(h z₀) + log(h z / h z₀)) / m)
  have hev : ∀ᶠ z in 𝓝 z₀, g z = (z - z₀) ^ m * h z ∧ AnalyticAt ℂ h z ∧
      h z / h z₀ ∈ Complex.slitPlane ∧ z ∈ W := by
    have hclose : ∀ᶠ z in 𝓝 z₀, h z / h z₀ ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun z => h z / h z₀) z₀ :=
        hhan.continuousAt.div_const (h z₀)
      exact hc.tendsto (by
        rw [div_self hhz₀]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    filter_upwards [hfac, hhan.eventually_analyticAt, hclose, hWo.mem_nhds hz₀] with z a b c d
    exact ⟨by simpa [smul_eq_mul] using a, b, c, d⟩
  obtain ⟨r, hr, Hr⟩ := Metric.eventually_nhds_iff.mp hev
  let c₀ := Complex.log (h z₀)
  let u : ℂ → ℂ := fun z =>
    (z - z₀) * Complex.exp ((c₀ + Complex.log (h z / h z₀)) / (m : ℂ))
  have hud : ∀ z ∈ Metric.ball z₀ r, DifferentiableAt ℂ u z := fun z hz => by
    obtain ⟨_, ha, hs, _⟩ := Hr hz
    have hl : DifferentiableAt ℂ (fun w => Complex.log (h w / h z₀)) z :=
      DifferentiableAt.comp (g := Complex.log) (f := fun w => h w / h z₀) z
        (Complex.hasDerivAt_log hs).differentiableAt (ha.differentiableAt.div_const _)
    exact (differentiableAt_id.sub (differentiableAt_const z₀)).mul
      (((differentiableAt_const c₀).add hl).div_const (m : ℂ)).cexp
  have hum : ∀ z ∈ Metric.ball z₀ r, u z ^ m = g z := fun z hz => by
    obtain ⟨hgf, _, hs, _⟩ := Hr hz
    have hne_hz : h z / h z₀ ≠ 0 := Complex.slitPlane_ne_zero hs
    dsimp only [u]
    rw [mul_pow, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_add, Complex.exp_log hhz₀, Complex.exp_log hne_hz,
      mul_div_cancel₀ _ hhz₀, hgf]
  have huz₀ : u z₀ = 0 := by simp [u]
  have hu_nc : ∃ a ∈ Metric.ball z₀ r, ∃ b ∈ Metric.ball z₀ r, u a ≠ u b := by
    let z₁ : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
    have hz₁ : z₁ ∈ Metric.ball z₀ r := by
      rw [mem_ball_iff_norm, show z₁ - z₀ = ((r / 2 : ℝ) : ℂ) by simp [z₁], Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    refine ⟨z₀, Metric.mem_ball_self hr, z₁, hz₁, fun he => ?_⟩
    rw [huz₀] at he
    have : z₁ - z₀ = 0 := (mul_eq_zero.mp he.symm).resolve_right (Complex.exp_ne_zero _)
    have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [z₁] using this
    exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp this)
  have hopen := holo_open_map Metric.isOpen_ball (isConnected_ball hr)
    (fun z hz => (hud z hz).differentiableWithinAt) hu_nc
    (Metric.mem_ball_self hr) hr Subset.rfl
  rw [huz₀, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hopen
  obtain ⟨η, hη, Hη⟩ := hopen
  let w₁ : ℂ := ((η / 2 : ℝ) : ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / (m : ℂ))
  let w₂ : ℂ := w₁ * ζ
  have hζn : ‖ζ‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [show ζ = _ from congrArg Complex.exp this, Complex.norm_exp_ofReal_mul_I]
  have hw₁ : w₁ ∈ Metric.ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  have hw₂ : w₂ ∈ Metric.ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  obtain ⟨z₁, hz₁, h1⟩ := Hη hw₁
  obtain ⟨z₂, hz₂, h2⟩ := Hη hw₂
  have hζne1 : ζ ≠ 1 := by
    intro h1'
    rw [Complex.exp_eq_one_iff] at h1'
    obtain ⟨k, hk⟩ := h1'
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hkm : (1 : ℂ) / (m : ℂ) = (k : ℂ) := by
      refine mul_right_cancel₀ hpi ?_
      simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hk
    have hmk : (k : ℂ) * (m : ℂ) = 1 := by
      rw [← hkm]; field_simp [show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
    have hmki : k * (m : ℤ) = 1 := by exact_mod_cast hmk
    have : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have : m ≤ 1 := by
      have hle := Int.le_of_dvd one_pos this
      omega
    omega
  have hw12 : w₁ ≠ w₂ := fun he => hζne1 <|
    mul_left_cancel₀ (show w₁ ≠ 0 from Complex.ofReal_ne_zero.mpr (half_pos hη).ne')
      (by simpa [w₂] using he.symm)
  have hz12 : z₁ ≠ z₂ := fun he => hw12 (by rw [← h1, ← h2, he])
  have hζm : ζ ^ m = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_two_pi_mul_I]
  have hgeq : g z₁ = g z₂ := by
    rw [← hum z₁ hz₁, ← hum z₂ hz₂, h1, h2, mul_pow, hζm, mul_one]
  exact hz12 (hinj (Hr hz₁).2.2.2 (Hr hz₂).2.2.2 (by dsimp [g] at hgeq; linear_combination hgeq))

/-- Montel's theorem for uniformly bounded holomorphic functions `W → ball 0 1`. -/
private lemma montel_unit_ball {W : Set ℂ} (hWo : IsOpen W) (hWne : W.Nonempty)
    {fn : ℕ → ℂ → ℂ} (hfn : ∀ n, DifferentiableOn ℂ (fn n) W)
    (hbdd : ∀ n, ∀ z ∈ W, ‖fn n z‖ < 1) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ f W ∧
      TendstoLocallyUniformlyOn (fn ∘ φ) f atTop W ∧
      (∀ z ∈ W, ‖f z‖ ≤ 1) ∧
      (∀ z ∈ W, Tendsto (fun n => deriv (fn (φ n)) z) atTop (𝓝 (deriv f z))) := by
  -- 1. Countable dense subset d : ℕ → ℂ of W via ℚ × ℚ
  let qPt : ℚ × ℚ → ℂ := fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I
  let S : Set ℂ := (range qPt) ∩ W
  have hS_cnt : S.Countable := (Set.countable_range qPt).mono inter_subset_left
  obtain ⟨w₀, hw₀⟩ := hWne
  have hS_dense : ∀ z ∈ W, ∀ ε > (0 : ℝ), ∃ u ∈ S, dist u z < ε := by
    intro z hz ε hε
    obtain ⟨δ, hδ, Hδ⟩ := Metric.isOpen_iff.mp hWo z hz
    let η := min ε δ / 2
    have hη : 0 < η := half_pos (lt_min hε hδ)
    obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show z.re - η < z.re + η by linarith)
    obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show z.im - η < z.im + η by linarith)
    have hd : dist (qPt (q₁, q₂)) z < min ε δ := by
      rw [dist_eq_norm]
      calc ‖qPt (q₁, q₂) - z‖
          ≤ |(qPt (q₁, q₂) - z).re| + |(qPt (q₁, q₂) - z).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by simp [qPt]
        _ < η + η := add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
            (abs_lt.mpr ⟨by linarith, by linarith⟩)
        _ = min ε δ := add_halves _
    exact ⟨qPt (q₁, q₂), ⟨⟨(q₁, q₂), rfl⟩, Hδ (lt_of_lt_of_le hd (min_le_right _ _))⟩,
      lt_of_lt_of_le hd (min_le_left _ _)⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu, _⟩ := hS_dense w₀ hw₀ 1 one_pos; exact ⟨u, hu⟩
  obtain ⟨d, hd_range⟩ := hS_cnt.exists_eq_range hS_ne
  have hdW : ∀ k, d k ∈ W := fun k => by
    have : d k ∈ S := hd_range ▸ mem_range_self k; exact this.2
  -- 2. Diagonal subsequence converging at every d k in compact closedBall 0 1
  have hstep : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ k : ℕ,
      ∃ (χ : ℕ → ℕ), StrictMono χ ∧ ∃ L ∈ Metric.closedBall (0 : ℂ) 1,
        Tendsto (fun n => fn (ψ (χ n)) (d k)) atTop (𝓝 L) := by
    intro ψ _ k
    obtain ⟨L, hL, χ, hχ, ht⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      (fun n => mem_closedBall_zero_iff.mpr (hbdd (ψ n) (d k) (hdW k)).le)
    exact ⟨χ, hχ, L, hL, ht⟩
  let stepFn : {ψ : ℕ → ℕ // StrictMono ψ} → ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun ⟨ψ, hψ⟩ k =>
      let χ := (hstep ψ hψ k).choose
      ⟨ψ ∘ χ, hψ.comp (hstep ψ hψ k).choose_spec.1⟩
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ (fun k s => stepFn s k)
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hseq_sub : ∀ k m, k ≤ m → ∃ α : ℕ → ℕ, StrictMono α ∧ (seq m).1 = (seq k).1 ∘ α := by
    intro k m hkm
    induction hkm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨α, hα, heq⟩ := ih
      let χ := (hstep (seq m).1 (seq m).2 m).choose
      have hχ : StrictMono χ := (hstep (seq m).1 (seq m).2 m).choose_spec.1
      exact ⟨α ∘ χ, hα.comp hχ, by change (seq m).1 ∘ χ = _; rw [heq]; rfl⟩
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let χ := (hstep (seq n).1 (seq n).2 n).choose
    have hχ : StrictMono χ := (hstep (seq n).1 (seq n).2 n).choose_spec.1
    change (seq n).1 n < (seq n).1 (χ (n + 1))
    exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hχ.id_le (n + 1)))
  have hφ_conv_d : ∀ k, ∃ L, Tendsto (fun n => fn (φ n) (d k)) atTop (𝓝 L) := by
    intro k
    obtain ⟨L, _, hL⟩ := (hstep (seq k).1 (seq k).2 k).choose_spec.2
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max N (k + 1), fun n hn => ?_⟩
    obtain ⟨α, hα, heq⟩ := hseq_sub (k + 1) n (le_of_max_le_right hn)
    have hval : φ n = (seq (k + 1)).1 (α n) := congrFun heq n
    rw [hval]
    exact hN (α n) (le_trans (le_of_max_le_left hn) (hα.id_le n))
  -- 3. Local equicontinuity + uniform Cauchy on ball z δ whenever closedBall z (2δ) ⊆ W!
  have hlip : ∀ {z : ℂ} {δ : ℝ}, 0 < δ → Metric.closedBall z (2 * δ) ⊆ W →
      ∀ n, ∀ u ∈ Metric.ball z δ, ∀ v ∈ Metric.ball z δ,
        ‖fn n u - fn n v‖ ≤ (1 / δ) * ‖u - v‖ := by
    intro z δ hδ hcb n u hu v hv
    have hd_le : ∀ w ∈ Metric.ball z δ, ‖deriv (fn n) w‖ ≤ 1 / δ := fun w hw => by
      have hw_cb : Metric.closedBall w δ ⊆ W := fun ξ hξ => hcb (mem_closedBall.mpr (by
        calc dist ξ z ≤ dist ξ w + dist w z := dist_triangle ξ w z
          _ ≤ δ + δ := by linarith [mem_closedBall.mp hξ, mem_ball.mp hw]
          _ = 2 * δ := by ring))
      have hdc : DiffContOnCl ℂ (fn n) (Metric.ball w δ) :=
        ⟨(hfn n).mono (Metric.ball_subset_closedBall.trans hw_cb),
          by rw [closure_ball w hδ.ne']; exact (hfn n).continuousOn.mono hw_cb⟩
      simpa [one_div] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc (C := 1)
        (fun ξ hξ => (hbdd n ξ (hw_cb (Metric.sphere_subset_closedBall hξ))).le)
    exact (convex_ball z δ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hfn n).differentiableAt (hWo.mem_nhds (hcb (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hw)))))
      hd_le hv hu
  have huc : ∀ {z : ℂ} {δ : ℝ}, 0 < δ → Metric.closedBall z (2 * δ) ⊆ W →
      UniformCauchySeqOn (fn ∘ φ) atTop (Metric.ball z (δ / 2)) := by
    intro z δ hδ hcb
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η := min (δ / 2) (ε * δ / 6)
    have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
    obtain ⟨t, ht⟩ := (isCompact_closedBall z (δ / 2)).elim_finite_subcover
      (fun k : ℕ => Metric.ball (d k) η) (fun _ => Metric.isOpen_ball)
      (fun w hw => by
        have hwW : w ∈ W := hcb (Metric.closedBall_subset_closedBall (by linarith) hw)
        obtain ⟨u, huS, hud⟩ := hS_dense w hwW η hη
        rw [hd_range] at huS
        obtain ⟨k, rfl⟩ := huS
        exact mem_iUnion.mpr ⟨k, by rwa [dist_comm] at hud⟩)
    have hc_k : ∀ k : ℕ, ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N,
        ‖fn (φ a) (d k) - fn (φ b) (d k)‖ < ε / 3 := fun k => by
      obtain ⟨L, hL⟩ := hφ_conv_d k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 6) (by positivity)
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [← dist_eq_norm]
      calc dist (fn (φ a) (d k)) (fn (φ b) (d k))
          ≤ dist (fn (φ a) (d k)) L + dist (fn (φ b) (d k)) L := dist_triangle_right _ _ _
        _ < ε / 6 + ε / 6 := add_lt_add (hN a ha) (hN b hb)
        _ = ε / 3 := by ring
    choose Nf hNf using hc_k
    refine ⟨t.sup Nf, fun a ha b hb w hw => ?_⟩
    obtain ⟨k, hkt, hwk⟩ := mem_iUnion₂.mp (ht (Metric.ball_subset_closedBall hw))
    have hdk_b : d k ∈ Metric.ball z δ := mem_ball.mpr (by
      calc dist (d k) z ≤ dist w (d k) + dist w z := by
            rw [dist_comm w (d k)]; exact dist_triangle _ _ _
        _ < η + δ / 2 := add_lt_add (mem_ball.mp hwk) (mem_ball.mp hw)
        _ ≤ δ / 2 + δ / 2 := by linarith [min_le_left (δ / 2) (ε * δ / 6)]
        _ = δ := add_halves δ)
    have hwb : w ∈ Metric.ball z δ := Metric.ball_subset_ball (by linarith) hw
    have hl1 := hlip hδ hcb (φ a) w hwb (d k) hdk_b
    have hl2 := hlip hδ hcb (φ b) w hwb (d k) hdk_b
    have hstep_bd : (1 / δ) * ‖w - d k‖ ≤ ε / 6 := by
      have h1 : ‖w - d k‖ ≤ ε * δ / 6 :=
        (mem_ball_iff_norm.mp hwk).le.trans (min_le_right _ _)
      calc (1 / δ) * ‖w - d k‖ ≤ (1 / δ) * (ε * δ / 6) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 6 := by field_simp [hδ.ne']
    have hmid := hNf k a (le_trans (Finset.le_sup hkt) ha) b (le_trans (Finset.le_sup hkt) hb)
    rw [dist_eq_norm]
    change ‖fn (φ a) w - fn (φ b) w‖ < ε
    calc ‖fn (φ a) w - fn (φ b) w‖
        = ‖(fn (φ a) w - fn (φ a) (d k)) + (fn (φ a) (d k) - fn (φ b) (d k)) -
            (fn (φ b) w - fn (φ b) (d k))‖ := by ring_nf
      _ ≤ ‖fn (φ a) w - fn (φ a) (d k)‖ + ‖fn (φ a) (d k) - fn (φ b) (d k)‖ +
            ‖fn (φ b) w - fn (φ b) (d k)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε / 6 + ε / 3 + ε / 6 := by linarith
      _ < ε := by linarith
  -- 4. Extract pointwise limit f and prove TendstoLocallyUniformlyOn + DifferentiableOn + deriv!
  have hpt : ∀ z ∈ W, ∃ L, Tendsto (fun n => fn (φ n) z) atTop (𝓝 L) := fun z hz => by
    obtain ⟨r, hr, Hr⟩ := Metric.isOpen_iff.mp hWo z hz
    have hcb : Metric.closedBall z (2 * (r / 3)) ⊆ W :=
      (Metric.closedBall_subset_ball (by linarith)).trans Hr
    exact cauchySeq_tendsto_of_complete
      ((huc (by positivity) hcb).cauchySeq (Metric.mem_ball_self (by positivity)))
  let f : ℂ → ℂ := fun z => if hz : z ∈ W then (hpt z hz).choose else 0
  have hf_pt : ∀ z ∈ W, Tendsto (fun n => fn (φ n) z) atTop (𝓝 (f z)) := fun z hz => by
    simp only [f, dif_pos hz]; exact (hpt z hz).choose_spec
  have htlu : TendstoLocallyUniformlyOn (fn ∘ φ) f atTop W := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hWo]
    intro K hKW hKcp
    exact (UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (by
      -- Obtain UniformCauchySeqOn on K from finite open cover by balls B(z, δ/2)
      have hcov : ∀ z ∈ K, ∃ δ > (0 : ℝ), Metric.closedBall z (2 * δ) ⊆ W := fun z hz => by
        obtain ⟨r, hr, Hr⟩ := Metric.isOpen_iff.mp hWo z (hKW hz)
        exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans Hr⟩
      choose δf hδf hδW using hcov
      obtain ⟨t, htK⟩ := hKcp.elim_finite_subcover
        (fun z : K => Metric.ball z.1 (δf z.1 z.2 / 2)) (fun _ => Metric.isOpen_ball)
        (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hδf z hz))⟩)
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hN : ∀ x : K, ∃ N, ∀ a ≥ N, ∀ b ≥ N,
          ∀ w ∈ Metric.ball x.1 (δf x.1 x.2 / 2), dist ((fn ∘ φ) a w) ((fn ∘ φ) b w) < ε :=
        fun x => Metric.uniformCauchySeqOn_iff.mp (huc (hδf x.1 x.2) (hδW x.1 x.2)) ε hε
      choose Ng hNg using hN
      exact ⟨t.sup Ng, fun a ha b hb w hw => by
        obtain ⟨x, hxt, hwx⟩ := mem_iUnion₂.mp (htK hw)
        exact hNg x a (le_trans (Finset.le_sup hxt) ha) b (le_trans (Finset.le_sup hxt) hb) w hwx⟩)
      (fun z hz => hf_pt z (hKW hz)))
  -- Wait: rewrite htlu without tendstoUniformlyOn_iff_tendstoLocallyUniformlyOn_of_isCompact:
  have hf_diff : DifferentiableOn ℂ f W :=
    htlu.differentiableOn (Eventually.of_forall fun n => hfn (φ n)) hWo
  have hf_le : ∀ z ∈ W, ‖f z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (hf_pt z hz).norm (Eventually.of_forall fun n => (hbdd (φ n) z hz).le)
  have hf_deriv : ∀ z ∈ W, Tendsto (fun n => deriv (fn (φ n)) z) atTop (𝓝 (deriv f z)) := by
    intro z hz
    obtain ⟨r, hr, Hr⟩ := Metric.isOpen_iff.mp hWo z hz
    let δ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hcb : Metric.closedBall z δ ⊆ W :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans Hr
    have hunif : TendstoUniformlyOn (fn ∘ φ) f atTop (Metric.closedBall z δ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp htlu _ hcb
        (isCompact_closedBall z δ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε * δ / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← deriv_sub ((hfn (φ n)).differentiableAt (hWo.mem_nhds hz))
      (hf_diff.differentiableAt (hWo.mem_nhds hz))]
    have hdc : DiffContOnCl ℂ (fun w => fn (φ n) w - f w) (Metric.ball z δ) :=
      ⟨((hfn (φ n)).sub hf_diff).mono (Metric.ball_subset_closedBall.trans hcb),
        by rw [closure_ball z hδ.ne']; exact ((hfn (φ n)).sub hf_diff).continuousOn.mono hcb⟩
    have hce := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc (C := ε * δ / 2)
      (fun w hw => by
        have := hN n hn w (Metric.sphere_subset_closedBall hw)
        rw [dist_eq_norm, norm_sub_rev] at this
        exact this.le)
    calc ‖deriv (fun w => fn (φ n) w - f w) z‖ ≤ (ε * δ / 2) / δ := hce
      _ = ε / 2 := by field_simp [hδ.ne']
      _ < ε := half_lt_self hε
  exact ⟨φ, f, hφ_mono, hf_diff, htlu, hf_le, hf_deriv⟩

/-- Disk automorphism `φ_α(z) = (z - α) / (1 - conj α * z)` properties for `‖α‖ < 1`. -/
private lemma mobius_props {α : ℂ} (hα : ‖α‖ < 1) :
    let φ : ℂ → ℂ := fun z => (z - α) / (1 - starRingEnd ℂ α * z)
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ α * z ≠ 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ Metric.ball (0 : ℂ) 1) ∧
    InjOn φ (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖α‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ α * z) ^ 2) z) := by
  intro φ
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ α * z ≠ 0 := fun z hz he => by
    have h1 : ‖starRingEnd ℂ α * z‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map]
      calc ‖α‖ * ‖z‖ ≤ ‖α‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg α)
        _ < 1 := by linarith
    have h2 : (1 : ℂ) = starRingEnd ℂ α * z := sub_eq_zero.mp he
    rw [← h2, norm_one] at h1; exact lt_irrefl _ h1
  have hmap : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff]
    dsimp only [φ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden z hz))]
    have hdiff : Complex.normSq (1 - starRingEnd ℂ α * z) - Complex.normSq (z - α) =
        (1 - Complex.normSq α) * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have ha2 : Complex.normSq α < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg α]
    have hz2 : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
    have hlt : ‖z - α‖ ^ 2 < ‖1 - starRingEnd ℂ α * z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]; nlinarith [mul_pos (sub_pos.mpr ha2) (sub_pos.mpr hz2)]
    nlinarith [norm_nonneg (z - α), norm_nonneg (1 - starRingEnd ℂ α * z)]
  have hinj : InjOn φ (Metric.ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq => by
    have hd1 := hden z₁ hz₁; have hd2 := hden z₂ hz₂
    dsimp only [φ] at heq
    rw [div_eq_div_iff hd1 hd2] at heq
    have hfac : (z₁ - z₂) * (1 - (starRingEnd ℂ α) * α) = 0 := by linear_combination heq
    have h1a : 1 - (starRingEnd ℂ α) * α ≠ 0 := by
      rw [mul_comm, Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_ne_zero, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg α]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h1a)
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖α‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ α * z) ^ 2) z := fun z hz => by
    have h1 : HasDerivAt (fun u : ℂ => u - α) 1 z := (hasDerivAt_id z).sub_const α
    have h2 : HasDerivAt (fun u : ℂ => 1 - starRingEnd ℂ α * u) (-starRingEnd ℂ α) z := by
      simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ α)).const_sub 1
    have h3 := h1.div h2 (hden z hz)
    have hnum : (1 : ℂ) * (1 - starRingEnd ℂ α * z) - (z - α) * (-starRingEnd ℂ α) =
        1 - (‖α‖ : ℂ) ^ 2 := by
      have hca : α * starRingEnd ℂ α = (‖α‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      linear_combination -hca
    rwa [hnum] at h3
  exact ⟨hden, hmap, hinj, hder⟩

/-- Riemann Mapping Theorem for any bounded connected open `W ⊆ ℂ` with `Wᶜ` preconnected:
gives a conformal homeomorphism `ψ : ball (0 : ℂ) 1 → W` with `ψ 0 = w₀`. -/
private lemma riemann_mapping_bounded {W : Set ℂ} (hWo : IsOpen W) (hWb : Bornology.IsBounded W)
    (hWconn : IsConnected W) (hWc : IsPreconnected Wᶜ) {w₀ : ℂ} (hw₀ : w₀ ∈ W) :
    ∃ (ψ f : ℂ → ℂ), DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      DifferentiableOn ℂ f W ∧
      MapsTo ψ (Metric.ball 0 1) W ∧
      MapsTo f W (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f (ψ z) = z) ∧
      (∀ w ∈ W, ψ (f w) = w) ∧
      ψ 0 = w₀ ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv ψ z ≠ 0) := by
  -- 1. Extremal family ℱ
  let Fam : Set (ℂ → ℂ) := {f | DifferentiableOn ℂ f W ∧ InjOn f W ∧
    MapsTo f W (Metric.ball 0 1) ∧ f w₀ = 0 ∧ 0 < (deriv f w₀).re}
  obtain ⟨R, hR⟩ := hWb.subset_ball w₀
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  let f₀ : ℂ → ℂ := fun z => (z - w₀) / ((2 * R' : ℝ) : ℂ)
  have hf₀ : f₀ ∈ Fam := by
    have hcne : ((2 * R' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd : ∀ z, HasDerivAt f₀ (((2 * R' : ℝ) : ℂ)⁻¹) z := fun z => by
      simpa [f₀, div_eq_mul_inv] using ((hasDerivAt_id z).sub_const w₀).div_const ((2 * R' : ℝ) : ℂ)
    refine ⟨fun z _ => (hd z).differentiableAt.differentiableWithinAt,
      fun z₁ _ z₂ _ he => sub_eq_zero.mp (by
        have := div_left_inj' hcne |>.mp he; linear_combination this),
      fun z hz => mem_ball_zero_iff.mpr ?_,
      by simp [f₀], ?_⟩
    · simp only [f₀, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * R')]
      rw [div_lt_one (by positivity)]
      have : ‖z - w₀‖ < R := mem_ball_iff_norm.mp (hR hz)
      have : R ≤ R' := le_max_left R 1
      linarith
    · rw [(hd w₀).deriv, ← Complex.ofReal_inv, Complex.ofReal_re]
      positivity
  -- Upper bound on (deriv f w₀).re via Cauchy estimate
  obtain ⟨r₀, hr₀, Hr₀⟩ := Metric.isOpen_iff.mp hWo w₀ hw₀
  let δ₀ := r₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hr₀
  have hcb₀ : Metric.closedBall w₀ δ₀ ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans Hr₀
  let S : Set ℝ := (fun f : ℂ → ℂ => (deriv f w₀).re) '' Fam
  have hS_ne : S.Nonempty := ⟨(deriv f₀ w₀).re, f₀, hf₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1 / δ₀, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hdc : DiffContOnCl ℂ f (Metric.ball w₀ δ₀) :=
      ⟨hf.1.mono (Metric.ball_subset_closedBall.trans hcb₀),
        by rw [closure_ball w₀ hδ₀.ne']; exact hf.1.continuousOn.mono hcb₀⟩
    have hce := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ₀ hdc (C := 1)
      (fun z hz => (mem_ball_zero_iff.mp (hf.2.2.1 (hcb₀ (Metric.sphere_subset_closedBall hz)))).le)
    exact (Complex.re_le_norm _).trans (by simpa [one_div] using hce)
  let M := sSup S
  have hM_pos : 0 < M := lt_of_lt_of_le hf₀.2.2.2.2 (le_csSup hS_bdd ⟨f₀, hf₀, rfl⟩)
  -- Maximizing sequence fn ∈ Fam with (deriv (fn n) w₀).re → M
  have hseq : ∀ n : ℕ, ∃ g ∈ Fam, M - 1 / ((n : ℝ) + 1) < (deriv g w₀).re := fun n => by
    obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne
      (show M - 1 / ((n : ℝ) + 1) < M by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
    exact ⟨g, hg, hy⟩
  choose fn hfn_fam hfn_lt using hseq
  obtain ⟨φ, f, hφ, hf_diff, htlu, hf_le, hf_deriv⟩ := montel_unit_ball hWo ⟨w₀, hw₀⟩
    (fun n => (hfn_fam n).1) (fun n z hz => mem_ball_zero_iff.mp ((hfn_fam n).2.2.1 hz))
  have hfw₀ : f w₀ = 0 := tendsto_nhds_unique (htlu.tendsto_at hw₀)
    (by simp only [Function.comp_def, (hfn_fam _).2.2.2.1]; exact tendsto_const_nhds)
  have hdf_re : (deriv f w₀).re = M := by
    have ht : Tendsto (fun n => (deriv (fn (φ n)) w₀).re) atTop (𝓝 (deriv f w₀).re) :=
      (Complex.continuous_re.tendsto _).comp (hf_deriv w₀ hw₀)
    refine le_antisymm (le_of_tendsto ht (Eventually.of_forall fun n =>
        le_csSup hS_bdd ⟨fn (φ n), hfn_fam (φ n), rfl⟩)) ?_
    have hlb : Tendsto (fun n : ℕ => M - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (M - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [sub_zero] at hlb
    exact le_of_tendsto_of_tendsto hlb ht
      (Eventually.of_forall fun n => (hfn_lt (φ n)).le)
  have hf_nc : ∃ a ∈ W, ∃ b ∈ W, f a ≠ f b := by
    by_contra hconst; push Not at hconst
    have hfeq : EqOn f (fun _ => f w₀) W := fun z hz => hconst z hz w₀ hw₀
    have hd0 : deriv f w₀ = 0 := by
      have : HasDerivAt f 0 w₀ :=
        (hasDerivAt_const w₀ (f w₀)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hWo.mem_nhds hw₀) fun z hz => hfeq hz)
      exact this.deriv
    rw [hd0, Complex.zero_re] at hdf_re; linarith
  have hf_inj : InjOn f W := hurwitz_injOn hWo hWconn (fun n => (hfn_fam (φ n)).1)
    (fun n => (hfn_fam (φ n)).2.1) htlu hf_diff hf_nc
  have hf_map : MapsTo f W (Metric.ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hf_le z hz) fun he1 => ?_
    obtain ⟨ε, hε, Hε⟩ := Metric.isOpen_iff.mp hWo z hz
    have hint := holo_open_map hWo hWconn hf_diff hf_nc hz hε Hε
    obtain ⟨η, hη, Hη⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let w : ℂ := ((1 + η / 2 : ℝ) : ℂ) * f z
    have hwb : w ∈ Metric.ball (f z) η := by
      have hsub : w - f z = ((η / 2 : ℝ) : ℂ) * f z := by dsimp [w]; push_cast; ring
      rw [mem_ball_iff_norm, hsub, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hη)]
      exact half_lt_self hη
    obtain ⟨u, hu, hfu⟩ := Hη hwb
    have h1 : ‖w‖ ≤ 1 := hfu ▸ hf_le u (Hε hu)
    have h2 : ‖w‖ = 1 + η / 2 := by
      dsimp only [w]
      rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 + η / 2)]
    linarith
  -- 2. Koebe square-root trick: SurjOn f W (ball 0 1)!
  have hf_surj : SurjOn f W (Metric.ball 0 1) := by
    intro α hα
    by_contra hnot
    have hα1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
    have hα0 : α ≠ 0 := fun he => hnot ⟨w₀, hw₀, hfw₀.trans he.symm⟩
    obtain ⟨hden_α, hmap_α, hinj_α, hder_α⟩ := mobius_props hα1
    let φα : ℂ → ℂ := fun z => (z - α) / (1 - starRingEnd ℂ α * z)
    let g : ℂ → ℂ := fun z => φα (f z)
    have hgd : DifferentiableOn ℂ g W := fun z hz =>
      ((hder_α (f z) (hf_map hz)).differentiableAt.differentiableWithinAt).comp z (hf_diff z hz)
        hf_map
    have hg_ne : ∀ z ∈ W, g z ≠ 0 := fun z hz he => by
      dsimp only [g, φα] at he
      rcases div_eq_zero_iff.mp he with h1 | h2
      · exact hnot ⟨z, hz, sub_eq_zero.mp h1⟩
      · exact hden_α (f z) (hf_map hz) h2
    obtain ⟨s, hsd, hsq⟩ := exists_holo_sqrt hWo hWb hWconn hWc hgd hg_ne
    have hs_map : MapsTo s W (Metric.ball 0 1) := fun z hz => by
      rw [mem_ball_zero_iff]
      have : ‖s z‖ ^ 2 < 1 := by
        rw [← norm_pow, hsq z hz]; exact mem_ball_zero_iff.mp (hmap_α (f z) (hf_map hz))
      nlinarith [norm_nonneg (s z)]
    have hs_inj : InjOn s W := fun z₁ hz₁ z₂ hz₂ he =>
      hf_inj hz₁ hz₂ (hinj_α (hf_map hz₁) (hf_map hz₂)
        (show g z₁ = g z₂ by rw [← hsq z₁ hz₁, ← hsq z₂ hz₂, he]))
    let β := s w₀
    have hβ_sq : β ^ 2 = -α := by
      have := hsq w₀ hw₀; simp [g, φα, hfw₀] at this; exact this
    have hβ_norm_sq : ‖β‖ ^ 2 = ‖α‖ := by rw [← norm_pow, hβ_sq, norm_neg]
    have hβ1 : ‖β‖ < 1 := mem_ball_zero_iff.mp (hs_map hw₀)
    have hβ0 : β ≠ 0 := fun he => hα0 (by rw [← neg_eq_zero, ← hβ_sq, he]; simp)
    have hβp : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨_, hmap_β, hinj_β, hder_β⟩ := mobius_props hβ1
    let φβ : ℂ → ℂ := fun z => (z - β) / (1 - starRingEnd ℂ β * z)
    let h₁ : ℂ → ℂ := fun z => φβ (s z)
    have hh₁_d : DifferentiableOn ℂ h₁ W := fun z hz =>
      ((hder_β (s z) (hs_map hz)).differentiableAt.differentiableWithinAt).comp z (hsd z hz) hs_map
    -- Compute deriv h₁ w₀!
    have hds_eq : (2 : ℂ) * β * deriv s w₀ = (1 - (‖α‖ : ℂ) ^ 2) * deriv f w₀ := by
      have h1 : HasDerivAt (fun z => s z ^ 2) ((2 : ℂ) * β * deriv s w₀) w₀ := by
        have hd := HasDerivAt.pow (hsd.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt 2
        have hde : ((2 : ℕ) : ℂ) * s w₀ ^ (2 - 1) * deriv s w₀ = (2 : ℂ) * β * deriv s w₀ := by
          simp [β]
        rwa [hde] at hd
      have h2 : HasDerivAt g ((1 - (‖α‖ : ℂ) ^ 2) * deriv f w₀) w₀ := by
        have hda := hder_α (f w₀) (hf_map hw₀)
        have hde : (1 - (‖α‖ : ℂ) ^ 2) / (1 - (starRingEnd ℂ) α * f w₀) ^ 2 =
            1 - (‖α‖ : ℂ) ^ 2 := by simp [hfw₀]
        rw [hde] at hda
        exact HasDerivAt.comp (h₂ := φα) (h := f) w₀ hda
          (hf_diff.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt
      have h3 : HasDerivAt (fun z => s z ^ 2) ((1 - (‖α‖ : ℂ) ^ 2) * deriv f w₀) w₀ :=
        h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hWo.mem_nhds hw₀) fun z hz => hsq z hz)
      exact h1.unique h3
    have hdh₁ : deriv h₁ w₀ =
        ((1 - (‖β‖ : ℂ) ^ 2) / (1 - (‖β‖ : ℂ) ^ 2) ^ 2) * deriv s w₀ := by
      have hdb := hder_β β (hs_map hw₀)
      have hcb : starRingEnd ℂ β * β = (‖β‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [hcb] at hdb
      exact (hdb.comp w₀ (hsd.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt).deriv
    have hdh₁_norm : ‖deriv h₁ w₀‖ = ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * ‖deriv f w₀‖ := by
      have h1b : (1 : ℝ) - ‖β‖ ^ 2 > 0 := by nlinarith
      have h1bc : (1 : ℂ) - (‖β‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1b.ne'
      have hds_n : 2 * ‖β‖ * ‖deriv s w₀‖ = (1 - ‖α‖ ^ 2) * ‖deriv f w₀‖ := by
        have := congrArg norm hds_eq
        have h1a : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
        have h1ac : (1 : ℂ) - (‖α‖ : ℂ) ^ 2 = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_mul, h1ac, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg h1a] at this
        exact this
      have hsimp : (1 - (‖β‖ : ℂ) ^ 2) / (1 - (‖β‖ : ℂ) ^ 2) ^ 2 =
          ((1 - ‖β‖ ^ 2 : ℝ)⁻¹ : ℝ) := by
        have hsq2 : (1 - (‖β‖ : ℂ) ^ 2) ^ 2 = (1 - (‖β‖ : ℂ) ^ 2) * (1 - (‖β‖ : ℂ) ^ 2) := sq _
        rw [hsq2, div_mul_cancel_left₀ h1bc, Complex.ofReal_inv]
        congr 1; push_cast; rfl
      rw [← hβ_norm_sq] at hds_n
      rw [hdh₁, hsimp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h1b)]
      have hds_val : ‖deriv s w₀‖ =
          (1 - ‖β‖ ^ 2) * (1 + ‖β‖ ^ 2) / (2 * ‖β‖) * ‖deriv f w₀‖ := by
        have h2b : 2 * ‖β‖ ≠ 0 := by positivity
        refine mul_left_cancel₀ h2b ?_
        calc 2 * ‖β‖ * ‖deriv s w₀‖ = (1 - (‖β‖ ^ 2) ^ 2) * ‖deriv f w₀‖ := hds_n
          _ = 2 * ‖β‖ * ((1 - ‖β‖ ^ 2) * (1 + ‖β‖ ^ 2) / (2 * ‖β‖) * ‖deriv f w₀‖) := by
              field_simp [h2b]; ring
      rw [hds_val]; field_simp [h1b.ne', hβp.ne']
    have hdh₁_pos : 0 < ‖deriv h₁ w₀‖ := by
      rw [hdh₁_norm]
      have hdf_pos : 0 < ‖deriv f w₀‖ :=
        lt_of_lt_of_le (hdf_re.symm ▸ hM_pos) (Complex.re_le_norm _)
      positivity
    let c : ℂ := starRingEnd ℂ (deriv h₁ w₀) / (‖deriv h₁ w₀‖ : ℂ)
    have hcn : ‖c‖ = 1 := by
      simp [c, div_self hdh₁_pos.ne']
    have hcne : c ≠ 0 := fun he => by rw [he, norm_zero] at hcn; norm_num at hcn
    let h₂ : ℂ → ℂ := fun z => c * h₁ z
    have hdh₂ : deriv h₂ w₀ = (‖deriv h₁ w₀‖ : ℂ) := by
      have hd := ((hh₁_d.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt.const_mul c).deriv
      change deriv h₂ w₀ = c * deriv h₁ w₀ at hd
      rw [hd]
      dsimp only [c]
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hdh₁_pos.ne')]
    have hh₂_fam : h₂ ∈ Fam :=
      ⟨hh₁_d.const_mul c,
        fun z₁ hz₁ z₂ hz₂ he => hs_inj hz₁ hz₂ (hinj_β (hs_map hz₁) (hs_map hz₂)
          (mul_left_cancel₀ hcne he)),
        fun z hz => by
          rw [mem_ball_zero_iff]; dsimp [h₂]; rw [norm_mul, hcn, one_mul]
          exact mem_ball_zero_iff.mp (hmap_β (s z) (hs_map hz)),
        by simp [h₂, h₁, φβ, β],
        by rw [hdh₂, Complex.ofReal_re]; exact hdh₁_pos⟩
    have hle_M : (deriv h₂ w₀).re ≤ M := le_csSup hS_bdd ⟨h₂, hh₂_fam, rfl⟩
    rw [hdh₂, Complex.ofReal_re, hdh₁_norm] at hle_M
    have hgt1 : 1 < (1 + ‖β‖ ^ 2) / (2 * ‖β‖) := by
      rw [one_lt_div (by positivity)]
      have : 0 < (1 - ‖β‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hβ1)
      nlinarith
    have hdf_ge : M ≤ ‖deriv f w₀‖ := hdf_re ▸ Complex.re_le_norm (deriv f w₀)
    have hgt_M : M < ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * ‖deriv f w₀‖ := by
      calc M = 1 * M := (one_mul M).symm
        _ < ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * M := mul_lt_mul_of_pos_right hgt1 hM_pos
        _ ≤ ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * ‖deriv f w₀‖ :=
            mul_le_mul_of_nonneg_left hdf_ge (by positivity)
    linarith
  -- 3. Invert f : W → ball 0 1 to obtain holomorphic ψ : ball 0 1 → W!
  let ψ : ℂ → ℂ := fun z => if hz : z ∈ Metric.ball (0 : ℂ) 1 then (hf_surj hz).choose else w₀
  have hψ_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z ∈ W := fun z hz => by
    simp only [ψ, dif_pos hz]; exact (hf_surj hz).choose_spec.1
  have hfψ : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (ψ z) = z := fun z hz => by
    simp only [ψ, dif_pos hz]; exact (hf_surj hz).choose_spec.2
  have hψf : ∀ w ∈ W, ψ (f w) = w := fun w hw =>
    hf_inj (hψ_mem (f w) (hf_map hw)) hw (hfψ (f w) (hf_map hw))
  have hψ0 : ψ 0 = w₀ := by rw [← hfw₀]; exact hψf w₀ hw₀
  have hψ_cont : ∀ z ∈ Metric.ball (0 : ℂ) 1, ContinuousAt ψ z := fun z hz => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, Hδ⟩ := Metric.isOpen_iff.mp hWo (ψ z) (hψ_mem z hz)
    let r := min ε δ
    have hr : 0 < r := lt_min hε hδ
    have hint := holo_open_map hWo hWconn hf_diff hf_nc (hψ_mem z hz) hr
      ((Metric.ball_subset_ball (min_le_right ε δ)).trans Hδ)
    rw [hfψ z hz, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨η, hη, Hη⟩ := hint
    obtain ⟨η', hη', Hη'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    refine ⟨min η η', lt_min hη hη', fun z' hz' => ?_⟩
    have hz'1 : z' ∈ Metric.ball (0 : ℂ) 1 := Hη' (lt_of_lt_of_le hz' (min_le_right _ _))
    obtain ⟨w, hw, hfw⟩ := Hη (lt_of_lt_of_le hz' (min_le_left _ _))
    have hweq : ψ z' = w := by
      rw [← hfw]; exact hψf w (Hδ (Metric.ball_subset_ball (min_le_right ε δ) hw))
    rw [hweq]
    exact lt_of_lt_of_le (mem_ball.mp hw) (min_le_left ε δ)
  have hψ_der : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt ψ (deriv f (ψ z))⁻¹ z := fun z hz => by
    have hdf_ne : deriv f (ψ z) ≠ 0 := deriv_ne_zero_of_injOn hWo hf_diff hf_inj (hψ_mem z hz)
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_f : Tendsto (slope f (ψ z)) (𝓝[≠] (ψ z)) (𝓝 (deriv f (ψ z))) :=
      hasDerivAt_iff_tendsto_slope.mp
        (hf_diff.differentiableAt (hWo.mem_nhds (hψ_mem z hz))).hasDerivAt
    have hψ_nhds : Tendsto ψ (𝓝[≠] z) (𝓝[≠] (ψ z)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hψ_cont z hz).continuousWithinAt, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz),
        self_mem_nhdsWithin] with z' hz'1 hz'ne
      intro heq
      have heq' : ψ z' = ψ z := heq
      exact hz'ne (show z' = z by rw [← hfψ z' hz'1, ← hfψ z hz, heq'])
    have hcomp := (hslope_f.comp hψ_nhds).inv₀ hdf_ne
    refine hcomp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with z' hz'
    simp only [Function.comp_apply, slope_def_field, hfψ z' hz', hfψ z hz, inv_div]
  have hψ_dne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv ψ z ≠ 0 := fun z hz => by
    rw [(hψ_der z hz).deriv]
    exact inv_ne_zero (deriv_ne_zero_of_injOn hWo hf_diff hf_inj (hψ_mem z hz))
  exact ⟨ψ, f, fun z hz => (hψ_der z hz).differentiableAt.differentiableWithinAt,
    hf_diff, hψ_mem, hf_map, hfψ, hψf, hψ0, hψ_dne⟩

/-! ### Part 3A: Euclidean plane / `ℂ` homeomorphisms -/

private def eucToC (v : EuclideanSpace ℝ (Fin 2)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * I

private def cToEuc (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]

private lemma cToEuc_leftInv : Function.LeftInverse eucToC cToEuc := fun z => by
  apply Complex.ext <;> simp [eucToC, cToEuc]

private lemma cToEuc_rightInv : Function.RightInverse eucToC cToEuc := fun v => by
  ext i; fin_cases i <;> simp [eucToC, cToEuc]

private lemma norm_cToEuc (z : ℂ) : ‖cToEuc z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp [cToEuc, sq]

private lemma isometry_cToEuc : Isometry cToEuc := by
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  rw [dist_eq_norm, dist_eq_norm, ← norm_cToEuc]
  congr 1
  ext i; fin_cases i <;> simp [cToEuc]

private lemma isometry_eucToC : Isometry eucToC := by
  rw [isometry_iff_dist_eq]
  intro v₁ v₂
  rw [← cToEuc_rightInv v₁, ← cToEuc_rightInv v₂, isometry_cToEuc.dist_eq,
    cToEuc_leftInv, cToEuc_leftInv]

private def ballEucToBallC :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun v := ⟨eucToC v.1, by
    rw [mem_ball_zero_iff, ← norm_cToEuc, cToEuc_rightInv]
    exact mem_ball_zero_iff.mp v.2⟩
  invFun z := ⟨cToEuc z.1, by
    rw [mem_ball_zero_iff, norm_cToEuc]; exact mem_ball_zero_iff.mp z.2⟩
  left_inv v := Subtype.ext (cToEuc_rightInv v.1)
  right_inv z := Subtype.ext (cToEuc_leftInv z.1)
  continuous_toFun := (isometry_eucToC.continuous.comp continuous_subtype_val).subtype_mk
    fun v => by
      dsimp only [Function.comp_apply]
      rw [mem_ball_zero_iff, ← norm_cToEuc, cToEuc_rightInv]; exact mem_ball_zero_iff.mp v.2
  continuous_invFun := (isometry_cToEuc.continuous.comp continuous_subtype_val).subtype_mk
    fun z => by
      dsimp only [Function.comp_apply]
      rw [mem_ball_zero_iff, norm_cToEuc]; exact mem_ball_zero_iff.mp z.2

private def closedBallCToEuc :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨cToEuc z.1, by
    rw [mem_closedBall_zero_iff, norm_cToEuc]; exact mem_closedBall_zero_iff.mp z.2⟩
  invFun v := ⟨eucToC v.1, by
    rw [mem_closedBall_zero_iff, ← norm_cToEuc, cToEuc_rightInv]
    exact mem_closedBall_zero_iff.mp v.2⟩
  left_inv z := Subtype.ext (cToEuc_leftInv z.1)
  right_inv v := Subtype.ext (cToEuc_rightInv v.1)
  continuous_toFun := (isometry_cToEuc.continuous.comp continuous_subtype_val).subtype_mk
    fun z => by
      dsimp only [Function.comp_apply]
      rw [mem_closedBall_zero_iff, norm_cToEuc]; exact mem_closedBall_zero_iff.mp z.2
  continuous_invFun := (isometry_eucToC.continuous.comp continuous_subtype_val).subtype_mk
    fun v => by
      dsimp only [Function.comp_apply]
      rw [mem_closedBall_zero_iff, ← norm_cToEuc, cToEuc_rightInv]
      exact mem_closedBall_zero_iff.mp v.2

private def ballCToUniv : Metric.ball (0 : ℂ) 1 ≃ₜ ℂ where
  toFun u := (((1 - ‖u.1‖)⁻¹ : ℝ) : ℂ) * u.1
  invFun z := ⟨(((1 + ‖z‖)⁻¹ : ℝ) : ℂ) * z, by
    have hp : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp]
    linarith⟩
  left_inv u := by
    have hu : 0 < 1 - ‖u.1‖ := sub_pos.mpr (mem_ball_zero_iff.mp u.2)
    apply Subtype.ext
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), ← mul_assoc]
    have h1 : 1 + (1 - ‖u.1‖)⁻¹ * ‖u.1‖ = (1 - ‖u.1‖)⁻¹ := by field_simp [hu.ne']; ring
    rw [h1, inv_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hu.ne', Complex.ofReal_one, one_mul]
  right_inv z := by
    have hp : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← mul_assoc]
    have h1 : 1 - (1 + ‖z‖)⁻¹ * ‖z‖ = (1 + ‖z‖)⁻¹ := by field_simp [hp.ne']; ring
    rw [h1, inv_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one, one_mul]
  continuous_toFun := by
    refine Continuous.mul ?_ continuous_subtype_val
    refine Complex.continuous_ofReal.comp (Continuous.inv₀ ?_ fun u =>
      (sub_pos.mpr (mem_ball_zero_iff.mp u.2)).ne')
    exact continuous_const.sub (continuous_norm.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.mul ?_ continuous_id) _
    exact Complex.continuous_ofReal.comp
      ((continuous_const.add continuous_norm).inv₀ fun z =>
        by change (1 : ℝ) + ‖z‖ ≠ 0; linarith [norm_nonneg z])

/-! ### Part 3B: Wolff length-area short-crosscut lemma -/

private lemma det_polar_holo (w : ℂ) (ρ : ℝ) :
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (w.re * p.1 - w.im * ρ * p.2, w.im * p.1 + w.re * ρ * p.2)
        map_add' := fun p q => by ext <;> (dsimp; try ring)
        map_smul' := fun c p => by ext <;> (dsimp; try ring) }
    LinearMap.det L = ‖w‖ ^ 2 * ρ := by
  intro L
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply]
  have h00 : LinearMap.toMatrix b b L 0 0 = w.re := by simp [LinearMap.toMatrix_apply, b, L]
  have h01 : LinearMap.toMatrix b b L 0 1 = -(w.im * ρ) := by simp [LinearMap.toMatrix_apply, b, L]
  have h10 : LinearMap.toMatrix b b L 1 0 = w.im := by simp [LinearMap.toMatrix_apply, b, L]
  have h11 : LinearMap.toMatrix b b L 1 1 = w.re * ρ := by simp [LinearMap.toMatrix_apply, b, L]
  rw [h00, h01, h10, h11]; ring

private lemma wolff_short_crosscut {W : Set ℂ} (hWo : IsOpen W) {R : ℝ} (hR : 0 < R)
    (hWR : W ⊆ Metric.ball 0 R) {ψ f : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hfd : DifferentiableOn ℂ f W)
    (hψm : MapsTo ψ (Metric.ball 0 1) W)
    (hfm : MapsTo f W (Metric.ball 0 1))
    (hfψ : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (ψ z) = z)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ρ ∈ Ioo (δ ^ 2) δ, ∃ p ∈ closure W \ W,
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z - ζ‖ = ρ →
        ‖ψ z - p‖ ≤ Real.sqrt (5 * Real.pi * R ^ 2 / Real.log (1 / δ)) := by
  have hζne : ζ ≠ 0 := fun he => by rw [he, norm_zero] at hζ; norm_num at hζ
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hδ2_lt : δ ^ 2 < δ := by nlinarith
  have h1δ : 1 < 1 / δ := (one_lt_div hδ0).mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos h1δ
  let a : ℝ → ℝ := fun ρ => Real.arccos (-ρ / 2)
  let b : ℝ → ℝ := fun ρ => 2 * Real.pi - Real.arccos (-ρ / 2)
  let γ : ℝ → ℝ → ℂ := fun ρ t => ζ * (1 + (ρ : ℂ) * Complex.exp ((t : ℂ) * I))
  -- Geometry of circular crosscuts γ ρ on (a ρ, b ρ) for ρ ∈ (0, 1)
  have hab_bounds : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      Real.pi / 2 < a ρ ∧ a ρ < Real.pi ∧ b ρ - a ρ < Real.pi ∧ 0 < b ρ - a ρ := by
    intro ρ hρ0 hρ1
    have ha1 : Real.pi / 2 < a ρ := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) zero_le_one
    have ha2 : a ρ < Real.pi := by
      rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (le_refl (-1)) (by linarith) (by linarith)
    exact ⟨ha1, ha2, by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hγ_norm_sq : ∀ (ρ t : ℝ), ‖γ ρ t‖ ^ 2 = 1 + 2 * ρ * Real.cos t + ρ ^ 2 := fun ρ t => by
    dsimp only [γ]
    rw [norm_mul, hζ, one_mul, Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + (ρ : ℂ) * Complex.exp ((t : ℂ) * I)).re = 1 + ρ * Real.cos t := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (1 + (ρ : ℂ) * Complex.exp ((t : ℂ) * I)).im = ρ * Real.sin t := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq t
  have hγ_in_ball : ∀ {ρ t : ℝ}, 0 < ρ → ρ < 1 → t ∈ Ioo (a ρ) (b ρ) →
      γ ρ t ∈ Metric.ball (0 : ℂ) 1 := by
    intro ρ t hρ0 hρ1 ht
    obtain ⟨_, ha2, _, _⟩ := hab_bounds hρ0 hρ1
    have hcos_a : Real.cos (a ρ) = -ρ / 2 :=
      Real.cos_arccos (by linarith) (by linarith)
    have hcos_lt : Real.cos t < -ρ / 2 := by
      rw [← hcos_a]
      by_cases htp : t ≤ Real.pi
      · exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], ha2.le⟩
          ⟨by linarith [Real.pi_pos, ht.1], htp⟩ ht.1
      · push Not at htp
        have h2 : a ρ < 2 * Real.pi - t := by dsimp [b] at ht; linarith [ht.2]
        have heq : Real.cos (2 * Real.pi - t) = Real.cos t := by
          rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
        rw [← heq]
        exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], ha2.le⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ h2
    rw [mem_ball_zero_iff]
    have hsq : ‖γ ρ t‖ ^ 2 < 1 := by rw [hγ_norm_sq]; nlinarith
    nlinarith [norm_nonneg (γ ρ t)]
  have hγ_a_norm : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → ‖γ ρ (a ρ)‖ = 1 := fun {ρ} hρ0 hρ1 => by
    have hsq : ‖γ ρ (a ρ)‖ ^ 2 = 1 := by
      rw [hγ_norm_sq, Real.cos_arccos (by linarith) (by linarith)]; ring
    nlinarith [norm_nonneg (γ ρ (a ρ))]
  have hγ_param : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z - ζ‖ = ρ →
      ∃ t ∈ Ioo (a ρ) (b ρ), γ ρ t = z := by
    intro ρ hρ0 hρ1 z hz hzd
    let u : ℂ := (z - ζ) / (ζ * (ρ : ℂ))
    have hun : ‖u‖ = 1 := by
      simp [u, hζ, hzd, abs_of_pos hρ0, div_self hρ0.ne']
    have hz_eq : z = ζ * (1 + (ρ : ℂ) * u) := by
      dsimp only [u]; field_simp [hζne, Complex.ofReal_ne_zero.mpr hρ0.ne']; ring
    let t : ℝ := if 0 ≤ u.arg then u.arg else u.arg + 2 * Real.pi
    have hexp_t : Complex.exp ((t : ℂ) * I) = u := by
      have hbase : Complex.exp ((u.arg : ℂ) * I) = u := by
        have := Complex.norm_mul_exp_arg_mul_I u
        rwa [hun, Complex.ofReal_one, one_mul] at this
      by_cases h0 : 0 ≤ u.arg
      · simp [t, if_pos h0, hbase]
      · simp only [t, if_neg h0, Complex.ofReal_add, add_mul, Complex.exp_add, hbase]
        have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I, mul_one]
    have hγt : γ ρ t = z := by simp only [γ, hexp_t, hz_eq]
    have hcos_lt : Real.cos t < -ρ / 2 := by
      have hsq : ‖γ ρ t‖ ^ 2 < 1 := by
        rw [hγt]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      rw [hγ_norm_sq] at hsq; nlinarith
    have hcos_a : Real.cos (a ρ) = -ρ / 2 := Real.cos_arccos (by linarith) (by linarith)
    obtain ⟨ha1, ha2, _, _⟩ := hab_bounds hρ0 hρ1
    refine ⟨t, ?_, hγt⟩
    by_cases h0 : 0 ≤ u.arg
    · have ht_eq : t = u.arg := if_pos h0
      have ht_pi : t ≤ Real.pi := ht_eq ▸ Complex.arg_le_pi u
      refine ⟨?_, by dsimp [b]; linarith⟩
      by_contra hle; push Not at hle
      have := Real.strictAntiOn_cos.antitoneOn ⟨ht_eq ▸ h0, ht_pi⟩
        ⟨by linarith [Real.pi_pos], ha2.le⟩ hle
      linarith
    · push Not at h0
      have ht_eq : t = u.arg + 2 * Real.pi := if_neg h0.not_ge
      have harg_gt : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
      refine ⟨by linarith, ?_⟩
      by_contra hge; push Not at hge
      have hs : 2 * Real.pi - t ≤ a ρ := by dsimp [b] at hge; linarith
      have heq : Real.cos (2 * Real.pi - t) = Real.cos t := by
        rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
      have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [Real.pi_pos], ha2.le⟩ hs
      linarith
  -- Step 1: Area integral over Ω = {(ρ, t) | ρ ∈ (δ², δ), t ∈ (a ρ, b ρ)} is ≤ 4 R²!
  let Ω : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (δ ^ 2) δ ∧ q.2 ∈ Ioo (a q.1) (b q.1)}
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {q : ℝ × ℝ | δ ^ 2 < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × ℝ | q.1 < δ} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {q : ℝ × ℝ | a q.1 < q.2} := isOpen_lt (by fun_prop) continuous_snd
    have h4 : IsOpen {q : ℝ × ℝ | q.2 < b q.1} := isOpen_lt continuous_snd (by fun_prop)
    exact (h1.inter h2).inter (h3.inter h4)
  let P : ℝ × ℝ → ℂ := fun q => γ q.1 q.2
  have hP_ball : ∀ q ∈ Ω, P q ∈ Metric.ball (0 : ℂ) 1 := fun q hq =>
    hγ_in_ball (lt_trans hδ2_pos hq.1.1) (by linarith [hq.1.2]) hq.2
  have hP_inj : InjOn P Ω := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hρ : ∀ q ∈ Ω, ‖P q - ζ‖ = q.1 := fun q hq => by
      have hq0 : 0 < q.1 := lt_trans hδ2_pos hq.1.1
      have : P q - ζ = ζ * ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * I)) := by dsimp [P, γ]; ring
      rw [this, norm_mul, hζ, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hq0, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : q₁.1 = q₂.1 := by rw [← hρ q₁ hq₁, ← hρ q₂ hq₂, heq]
    have hq0 : 0 < q₁.1 := lt_trans hδ2_pos hq₁.1.1
    have hq1 : q₁.1 < 1 := by linarith [hq₁.1.2]
    have hexp : Complex.exp ((q₁.2 : ℂ) * I) = Complex.exp ((q₂.2 : ℂ) * I) := by
      dsimp only [P, γ] at heq
      rw [← h1] at heq
      have h2 := add_left_cancel (mul_left_cancel₀ hζne heq)
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hq0.ne') h2
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hre : q₁.2 = q₂.2 + (k : ℝ) * (2 * Real.pi) := by
      have h2pi : ((k : ℂ) * (2 * (Real.pi : ℂ) * I)).im = (k : ℝ) * (2 * Real.pi) := by
        simp [mul_assoc]
      have him := congrArg Complex.im hk
      rw [Complex.add_im, h2pi] at him
      simpa using him
    obtain ⟨ha1, ha2, _, _⟩ := hab_bounds hq0 hq1
    have h1in : 0 < q₁.2 ∧ q₁.2 < 2 * Real.pi :=
      ⟨by linarith [hq₁.2.1, Real.pi_pos], by
        have hb := hq₁.2.2; dsimp [b] at hb; linarith [Real.pi_pos]⟩
    have h2in : 0 < q₂.2 ∧ q₂.2 < 2 * Real.pi := by
      have h2a : a q₁.1 < q₂.2 := by rw [h1]; exact hq₂.2.1
      have h2b : q₂.2 < b q₁.1 := by rw [h1]; exact hq₂.2.2
      exact ⟨by linarith [Real.pi_pos], by dsimp [b] at h2b; linarith [Real.pi_pos]⟩
    have hk0 : k = 0 := by
      by_contra hkn
      have h1le : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
      have habs : |q₁.2 - q₂.2| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [show q₁.2 - q₂.2 = (k : ℝ) * (2 * Real.pi) by linarith,
          abs_mul, abs_of_pos Real.two_pi_pos]
      have hlt : |q₁.2 - q₂.2| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [Real.two_pi_pos]
    exact Prod.ext h1 (by simp [hk0] at hre; exact hre)
  let eC : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  let G : ℝ × ℝ → ℝ × ℝ := fun q => eC (ψ (P q))
  have hG_inj : InjOn G Ω := fun q₁ hq₁ q₂ hq₂ he => by
    have hψeq : ψ (P q₁) = ψ (P q₂) := Complex.equivRealProdCLM.injective he
    have hPeq : P q₁ = P q₂ := by
      rw [← hfψ (P q₁) (hP_ball q₁ hq₁), ← hfψ (P q₂) (hP_ball q₂ hq₂), hψeq]
    exact hP_inj hq₁ hq₂ hPeq
  have hG_fderiv : ∀ q ∈ Ω, ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt G L q ∧ |LinearMap.det L.toLinearMap| = ‖deriv ψ (P q)‖ ^ 2 * q.1 := by
    intro q hq
    let e := Complex.exp ((q.2 : ℂ) * I)
    let LP : (ℝ × ℝ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ζ * e) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ζ * ((q.1 : ℂ) * (e * I)))
    have hPd : HasFDerivAt P LP q := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
        Complex.ofRealCLM.hasFDerivAt.comp q hasFDerivAt_fst
      have he_d : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (e * I) q.2 := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I q.2 := by
          simpa using (hasDerivAt_id q.2).ofReal_comp.mul_const I
        exact (Complex.hasDerivAt_exp ((q.2 : ℂ) * I)).comp q.2 ht
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * I))
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e * I)) q :=
        he_d.hasFDerivAt.comp q hasFDerivAt_snd
      have h3 := ((h1.mul h2).const_add (1 : ℂ)).const_mul ζ
      refine h3.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp [LP, Complex.real_smul]; ring
    have hψda : HasDerivAt ψ (deriv ψ (P q)) (P q) :=
      (hψd.differentiableAt (Metric.isOpen_ball.mem_nhds (hP_ball q hq))).hasDerivAt
    have hψfd : HasFDerivAt ψ
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv ψ (P q)) |>.restrictScalars ℝ) (P q) :=
      hψda.hasFDerivAt.restrictScalars ℝ
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := eC.comp ((hψfd.fderiv |> fun _ =>
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv ψ (P q))).restrictScalars ℝ).comp LP)
    have hGd : HasFDerivAt G L q := eC.hasFDerivAt.comp q (hψfd.comp q hPd)
    refine ⟨L, hGd, ?_⟩
    let w : ℂ := deriv ψ (P q) * (ζ * e)
    have hwn : ‖w‖ = ‖deriv ψ (P q)‖ := by
      simp [w, e, hζ, Complex.norm_exp_ofReal_mul_I]
    have hLeq : L.toLinearMap =
        { toFun := fun p => (w.re * p.1 - w.im * q.1 * p.2, w.im * p.1 + w.re * q.1 * p.2)
          map_add' := fun p₁ p₂ => by ext <;> (dsimp; try ring)
          map_smul' := fun c p => by ext <;> (dsimp; try ring) } := by
      apply LinearMap.ext; rintro ⟨u, v⟩
      apply Prod.ext <;> (simp [L, LP, eC, w, Complex.real_smul]; try ring)
    have hq0 : 0 < q.1 := lt_trans hδ2_pos hq.1.1
    rw [hLeq, det_polar_holo w q.1, hwn, abs_of_nonneg (by positivity)]
  have harea : ∫⁻ q in Ω, ENNReal.ofReal (‖deriv ψ (P q)‖ ^ 2 * q.1) ≤
      ENNReal.ofReal (4 * R ^ 2) := by
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        hΩ_open.measurableSet (f' := fun q => fderiv ℝ G q)
        (fun q hq => by
          have hd := (hG_fderiv q hq).choose_spec.1
          rw [hd.fderiv]; exact hd.hasFDerivWithinAt) hG_inj
        (fun _ : ℝ × ℝ => (1 : ENNReal))
    simp only [mul_one, MeasureTheory.setLIntegral_one] at hchg
    have hcongr : ∫⁻ q in Ω, ENNReal.ofReal (‖deriv ψ (P q)‖ ^ 2 * q.1) =
        ∫⁻ q in Ω, ENNReal.ofReal |(fderiv ℝ G q).det| := by
      refine MeasureTheory.setLIntegral_congr_fun hΩ_open.measurableSet fun q hq => ?_
      obtain ⟨L, hLd, hLdet⟩ := hG_fderiv q hq
      rw [hLd.fderiv, hLdet]
    have hbox : G '' Ω ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
      rintro _ ⟨q, hq, rfl⟩
      have hψR : ‖ψ (P q)‖ < R := mem_ball_zero_iff.mp (hWR (hψm (hP_ball q hq)))
      have hr : |(ψ (P q)).re| ≤ R := (Complex.abs_re_le_norm _).trans hψR.le
      have hi : |(ψ (P q)).im| ≤ R := (Complex.abs_im_le_norm _).trans hψR.le
      exact ⟨abs_le.mp hr, abs_le.mp hi⟩
    have hvol : volume (Icc (-R) R ×ˢ Icc (-R) R) = ENNReal.ofReal (4 * R ^ 2) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [hcongr, ← hchg, ← hvol]
    exact measure_mono hbox
  -- Rewrite harea as iterated lintegral via Tonelli!
  let A : ℝ → ENNReal := fun ρ =>
    ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal (‖deriv ψ (γ ρ t)‖ ^ 2 * ρ)
  have hF_meas : Measurable (fun q : ℝ × ℝ =>
      Ω.indicator (fun p => ENNReal.ofReal (‖deriv ψ (P p)‖ ^ 2 * p.1)) q) := by
    have hd_cont : ContinuousOn (fun p : ℝ × ℝ => ‖deriv ψ (P p)‖ ^ 2 * p.1) Ω := by
      refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.norm ?_) 2) continuousOn_fst
      have hψ'_cont : ContinuousOn (deriv ψ) (Metric.ball 0 1) := fun z hz =>
        ((hψd.analyticAt (Metric.isOpen_ball.mem_nhds hz)).deriv.continuousAt).continuousWithinAt
      exact hψ'_cont.comp (by fun_prop) hP_ball
    have hc : Continuous (fun p : Ω => ENNReal.ofReal (‖deriv ψ (P p.1)‖ ^ 2 * p.1.1)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (ENNReal.continuous_ofReal.comp_continuousOn hd_cont)
    refine fun s hs => ?_
    have hpre : (Ω.indicator fun p : ℝ × ℝ => ENNReal.ofReal (‖deriv ψ (P p)‖ ^ 2 * p.1)) ⁻¹' s =
        Subtype.val '' ((fun p : Ω => ENNReal.ofReal (‖deriv ψ (P p.1)‖ ^ 2 * p.1.1)) ⁻¹' s) ∪
        (if (0 : ENNReal) ∈ s then Ωᶜ else ∅) := by
      ext q; by_cases hq : q ∈ Ω
      · simp [hq]
      · simp [hq]
    rw [hpre]
    refine MeasurableSet.union (hΩ_open.measurableSet.subtype_image (hc.measurable hs)) ?_
    by_cases h0 : (0 : ENNReal) ∈ s
    · rw [if_pos h0]; exact hΩ_open.measurableSet.compl
    · rw [if_neg h0]; exact MeasurableSet.empty
  have htonelli : ∫⁻ ρ in Ioo (δ ^ 2) δ, A ρ ≤ ENNReal.ofReal (4 * R ^ 2) := by
    have heq : ∫⁻ q in Ω, ENNReal.ofReal (‖deriv ψ (P q)‖ ^ 2 * q.1) =
        ∫⁻ ρ in Ioo (δ ^ 2) δ, A ρ := by
      rw [← MeasureTheory.lintegral_indicator hΩ_open.measurableSet, Measure.volume_eq_prod,
        MeasureTheory.lintegral_prod _ hF_meas.aemeasurable,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
      congr 1; ext ρ
      by_cases hρ : ρ ∈ Ioo (δ ^ 2) δ
      · simp only [Set.indicator_of_mem hρ, A,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        congr 1; ext t
        by_cases ht : t ∈ Ioo (a ρ) (b ρ)
        · have hm : (ρ, t) ∈ Ω := ⟨hρ, ht⟩
          simp [Set.indicator_of_mem hm, Set.indicator_of_mem ht, P]
        · have hm : (ρ, t) ∉ Ω := fun h => ht h.2
          simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
      · simp only [Set.indicator_of_notMem hρ]
        have : ∀ t, (ρ, t) ∉ Ω := fun t h => hρ h.1
        simp [Set.indicator_of_notMem (this _)]
    rwa [← heq]
  -- Step 2: Exists ρ ∈ Ioo (δ², δ) with A ρ ≤ ENNReal.ofReal (5 * R² / (log(1/δ) * ρ))!
  let C₀ : ℝ := 5 * R ^ 2 / Real.log (1 / δ)
  have hC₀ : 0 < C₀ := by positivity
  have hex_ρ : ∃ ρ ∈ Ioo (δ ^ 2) δ, A ρ ≤ ENNReal.ofReal (C₀ / ρ) := by
    by_contra hall; push Not at hall
    have hlb_int : ∫⁻ ρ in Ioo (δ ^ 2) δ, ENNReal.ofReal (C₀ / ρ) ≤
        ∫⁻ ρ in Ioo (δ ^ 2) δ, A ρ :=
      MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun ρ hρ => (hall ρ hρ).le
    have hinv_int : ∫ ρ in Ioo (δ ^ 2) δ, C₀ / ρ = 5 * R ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hδ2_lt.le]
      have hfd_log : ∀ x ∈ Set.uIcc (δ ^ 2) δ, HasDerivAt (fun u => C₀ * Real.log u) (C₀ / x) x :=
        fun x hx => by
          have hxpos : 0 < x := lt_of_lt_of_le hδ2_pos (Set.uIcc_of_le hδ2_lt.le ▸ hx).1
          simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hxpos.ne').const_mul C₀
      have hint : IntervalIntegrable (fun x : ℝ => C₀ / x) volume (δ ^ 2) δ :=
        ContinuousOn.intervalIntegrable fun x hx => by
          have hxpos : 0 < x := lt_of_lt_of_le hδ2_pos (Set.uIcc_of_le hδ2_lt.le ▸ hx).1
          exact (continuousAt_const.div continuousAt_id hxpos.ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfd_log hint, ← mul_sub,
        Real.log_pow, Nat.cast_ofNat, show Real.log δ - 2 * Real.log δ = -Real.log δ by ring,
        ← Real.log_inv, ← one_div]
      dsimp only [C₀]; field_simp [hlog_pos.ne']
    have hint_on : IntegrableOn (fun ρ : ℝ => C₀ / ρ) (Ioo (δ ^ 2) δ) :=
      (ContinuousOn.integrableOn_Icc fun x hx =>
        (continuousAt_const.div continuousAt_id (lt_of_lt_of_le hδ2_pos
          hx.1).ne').continuousWithinAt).mono_set
        Ioo_subset_Icc_self
    have hlint_eq : ∫⁻ ρ in Ioo (δ ^ 2) δ, ENNReal.ofReal (C₀ / ρ) =
        ENNReal.ofReal (5 * R ^ 2) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ =>
          div_nonneg hC₀.le (lt_trans hδ2_pos hρ.1).le), hinv_int]
    rw [hlint_eq] at hlb_int
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlb_int.trans htonelli)
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hle
    nlinarith [sq_pos_of_pos hR]
  obtain ⟨ρ, hρ, hAρ⟩ := hex_ρ
  have hρ0 : 0 < ρ := lt_trans hδ2_pos hρ.1
  have hρ1 : ρ < 1 := by linarith [hρ.2]
  obtain ⟨_, _, hlen_pi, hlen_pos⟩ := hab_bounds hρ0 hρ1
  -- Step 3: AM-GM / Cauchy-Schwarz bound on arc-length integral L(ρ)!
  let η : ℝ := Real.sqrt (5 * Real.pi * R ^ 2 / Real.log (1 / δ))
  let g_arc : ℝ → ℝ := fun t => ‖deriv ψ (γ ρ t)‖ * ρ
  have hg_cont : ContinuousOn g_arc (Ioo (a ρ) (b ρ)) := by
    refine ContinuousOn.mul (ContinuousOn.norm ?_) continuousOn_const
    have hψ'_cont : ContinuousOn (deriv ψ) (Metric.ball 0 1) := fun z hz =>
      ((hψd.analyticAt (Metric.isOpen_ball.mem_nhds hz)).deriv.continuousAt).continuousWithinAt
    exact hψ'_cont.comp (by fun_prop) fun t ht => hγ_in_ball hρ0 hρ1 ht
  have hcs : ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal (g_arc t) ≤ ENNReal.ofReal η := by
    have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
    let lam : ℝ := Real.pi * ρ / η
    have hlam : 0 < lam := by positivity
    have hpt : ∀ t ∈ Ioo (a ρ) (b ρ),
        ENNReal.ofReal (g_arc t) ≤
          ENNReal.ofReal ((lam / 2) * (‖deriv ψ (γ ρ t)‖ ^ 2 * ρ)) +
          ENNReal.ofReal (ρ / (2 * lam)) := fun t _ => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g_arc]
      have hsq : 0 ≤ (lam * ‖deriv ψ (γ ρ t)‖ - 1) ^ 2 := sq_nonneg _
      have h1 : ‖deriv ψ (γ ρ t)‖ ≤ (lam / 2) * ‖deriv ψ (γ ρ t)‖ ^ 2 + 1 / (2 * lam) := by
        have : 2 * lam * ‖deriv ψ (γ ρ t)‖ ≤ lam ^ 2 * ‖deriv ψ (γ ρ t)‖ ^ 2 + 1 := by nlinarith
        have h2l : 0 < 2 * lam := by positivity
        rw [← le_div_iff₀' h2l] at this
        have heq : (lam ^ 2 * ‖deriv ψ (γ ρ t)‖ ^ 2 + 1) / (2 * lam) =
          lam / 2 * ‖deriv ψ (γ ρ t)‖ ^ 2 + 1 / (2 * lam) := by field_simp [hlam.ne']
        rwa [heq] at this
      have := mul_le_mul_of_nonneg_right h1 hρ0.le
      linarith [show ((lam / 2) * ‖deriv ψ (γ ρ t)‖ ^ 2 + 1 / (2 * lam)) * ρ =
        (lam / 2) * (‖deriv ψ (γ ρ t)‖ ^ 2 * ρ) + ρ / (2 * lam) by ring]
    have h1 : ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal (g_arc t) ≤
        ENNReal.ofReal (lam / 2) * A ρ +
        ENNReal.ofReal (ρ / (2 * lam)) * volume (Ioo (a ρ) (b ρ)) := by
      calc ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal (g_arc t)
          ≤ ∫⁻ t in Ioo (a ρ) (b ρ),
              (ENNReal.ofReal ((lam / 2) * (‖deriv ψ (γ ρ t)‖ ^ 2 * ρ)) +
               ENNReal.ofReal (ρ / (2 * lam))) :=
            MeasureTheory.setLIntegral_mono' measurableSet_Ioo hpt
        _ = (∫⁻ t in Ioo (a ρ) (b ρ),
              ENNReal.ofReal (lam / 2) * ENNReal.ofReal (‖deriv ψ (γ ρ t)‖ ^ 2 * ρ)) +
            ∫⁻ _ in Ioo (a ρ) (b ρ), ENNReal.ofReal (ρ / (2 * lam)) := by
            rw [MeasureTheory.lintegral_add_right _ measurable_const]
            congr 2; ext t; rw [ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (lam / 2) * A ρ +
            ENNReal.ofReal (ρ / (2 * lam)) * volume (Ioo (a ρ) (b ρ)) := by
            rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              MeasureTheory.setLIntegral_const]
    have hvol_le : volume (Ioo (a ρ) (b ρ)) ≤ ENNReal.ofReal Real.pi := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal hlen_pi.le
    calc ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal (g_arc t)
        ≤ ENNReal.ofReal (lam / 2) * ENNReal.ofReal (C₀ / ρ) +
            ENNReal.ofReal (ρ / (2 * lam)) * ENNReal.ofReal Real.pi :=
          h1.trans (add_le_add (mul_le_mul_right hAρ _) (mul_le_mul_right hvol_le _))
      _ = ENNReal.ofReal ((lam / 2) * (C₀ / ρ) + (ρ / (2 * lam)) * Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal η := by
          congr 1
          have hη2 : η ^ 2 = Real.pi * C₀ := by
            dsimp only [η, C₀]; rw [Real.sq_sqrt (by positivity)]; ring
          have hl1 : lam / 2 * (C₀ / ρ) = η / 2 := by
            dsimp only [lam]; field_simp [hρ0.ne', Real.pi_ne_zero, hη.ne']
            linear_combination -hη2
          have hl2 : ρ / (2 * lam) * Real.pi = η / 2 := by
            dsimp only [lam]; field_simp [hρ0.ne', Real.pi_ne_zero, hη.ne']
          rw [hl1, hl2, add_halves]
  have hg_int : IntegrableOn g_arc (Ioo (a ρ) (b ρ)) := by
    refine ⟨hg_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have heq : ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal ‖g_arc t‖ =
        ∫⁻ t in Ioo (a ρ) (b ρ), ENNReal.ofReal (g_arc t) :=
      MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t _ => by
        rw [Real.norm_of_nonneg (by dsimp [g_arc]; positivity)]
    rw [heq]
    exact lt_of_le_of_lt hcs ENNReal.ofReal_lt_top
  have hg_tot : ∫ t in Ioo (a ρ) (b ρ), g_arc t ≤ η := by
    have h0 : 0 ≤ η := Real.sqrt_nonneg _
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => by
        dsimp [g_arc]; positivity)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hof.trans_le hcs)
    rwa [ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t _ => by
        dsimp [g_arc]; positivity)] at hle
  -- Step 4: Arc-length inequality and endpoint limit p ∈ closure W \ W!
  have harc_diff : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ioo (a ρ) (b ρ) → t₂ ∈ Ioo (a ρ) (b ρ) → t₁ ≤ t₂ →
      ‖ψ (γ ρ t₂) - ψ (γ ρ t₁)‖ ≤ ∫ t in Ioc t₁ t₂, g_arc t := by
    intro t₁ t₂ ht₁ ht₂ h12
    have hsub : Icc t₁ t₂ ⊆ Ioo (a ρ) (b ρ) := fun t ht =>
      ⟨lt_of_lt_of_le ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩
    let h' : ℝ → ℂ := fun t =>
      deriv ψ (γ ρ t) * (ζ * ((ρ : ℂ) * (Complex.exp ((t : ℂ) * I) * I)))
    have hhd : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun u => ψ (γ ρ u)) (h' t) t := fun t ht => by
      have hti : t ∈ Ioo (a ρ) (b ρ) := hsub (Set.uIcc_of_le h12 ▸ ht)
      have hγd : HasDerivAt (γ ρ) (ζ * ((ρ : ℂ) * (Complex.exp ((t : ℂ) * I) * I))) t := by
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
          simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
        have h2 := (((Complex.hasDerivAt_exp ((t : ℂ) * I)).comp t h1).const_mul
          (ρ : ℂ)).const_add 1 |>.const_mul ζ
        simpa [γ] using h2
      exact (hψd.differentiableAt
        (Metric.isOpen_ball.mem_nhds (hγ_in_ball hρ0 hρ1 hti))).hasDerivAt.comp t hγd
    have hhi : IntervalIntegrable h' volume t₁ t₂ := by
      refine (ContinuousOn.intervalIntegrable fun t ht => ?_)
      have hψ'_c : ContinuousOn (deriv ψ) (Metric.ball 0 1) := fun z hz =>
        ((hψd.analyticAt (Metric.isOpen_ball.mem_nhds hz)).deriv.continuousAt).continuousWithinAt
      have hc : ContinuousOn h' (Icc t₁ t₂) :=
        (hψ'_c.comp (by fun_prop) fun u hu => hγ_in_ball hρ0 hρ1 (hsub hu)).mul (by fun_prop)
      rw [Set.uIcc_of_le h12] at ht; exact (hc t ht).mono (by rw [Set.uIcc_of_le h12])
    have hnorm_h' : ∀ t, ‖h' t‖ = g_arc t := fun t => by
      simp [h', g_arc, hζ, abs_of_pos hρ0, Complex.norm_exp_ofReal_mul_I]
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hhi]
    calc ‖∫ t in t₁..t₂, h' t‖ ≤ ∫ t in t₁..t₂, ‖h' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm h12
      _ = ∫ t in Ioc t₁ t₂, g_arc t := by
          simp only [hnorm_h', intervalIntegral.integral_of_le h12]
  -- Decreasing sequence tn → a ρ inside Ioo (a ρ) (b ρ)
  let tn : ℕ → ℝ := fun n => a ρ + (b ρ - a ρ) / ((n : ℝ) + 2)
  have htn_in : ∀ n, tn n ∈ Ioo (a ρ) (b ρ) := fun n => by
    have hdiv_pos : 0 < (b ρ - a ρ) / ((n : ℝ) + 2) := by positivity
    have hdiv_lt : (b ρ - a ρ) / ((n : ℝ) + 2) < b ρ - a ρ :=
      div_lt_self hlen_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [tn]; linarith, by dsimp [tn]; linarith⟩
  have htn_anti : Antitone tn := fun m n hmn => by
    dsimp only [tn]
    exact add_le_add_right (div_le_div_of_nonneg_left hlen_pos.le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hmn) 2)) (a ρ)
  have htn_tend : Tendsto tn atTop (𝓝 (a ρ)) := by
    have h0 : Tendsto (fun n : ℕ => (b ρ - a ρ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two] using this
      simpa [div_eq_mul_inv] using h1.const_mul (b ρ - a ρ)
    simpa [tn] using tendsto_const_nhds.add h0
  let sn : ℕ → ℝ := fun n => ∫ t in Ioc (a ρ) (tn n), g_arc t
  have hsn_anti : Antitone sn := fun m n hmn =>
    MeasureTheory.setIntegral_mono_set
      (hg_int.mono_set (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (htn_in m).2⟩))
      (MeasureTheory.ae_of_all _ fun t => by dsimp [g_arc]; positivity)
      (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans (htn_anti hmn)⟩)
  have hsn_bdd : BddBelow (range sn) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => by
      dsimp [g_arc]; positivity
  have hsL := tendsto_atTop_ciInf hsn_anti hsn_bdd
  have hsn_diff : ∀ {m n : ℕ}, m ≤ n →
      ∫ t in Ioc (tn n) (tn m), g_arc t = sn m - sn n := fun {m n} hmn => by
    have hunion : Ioc (a ρ) (tn n) ∪ Ioc (tn n) (tn m) = Ioc (a ρ) (tn m) :=
      Ioc_union_Ioc_eq_Ioc (htn_in n).1.le (htn_anti hmn)
    have hdisj : Disjoint (Ioc (a ρ) (tn n)) (Ioc (tn n) (tn m)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hi_sub : ∀ s : Set ℝ, s ⊆ Ioo (a ρ) (b ρ) → IntegrableOn g_arc s :=
      fun s hs => hg_int.mono_set hs
    have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      (hi_sub _ fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (htn_in n).2⟩)
      (hi_sub _ fun t ht => ⟨lt_trans (htn_in n).1 ht.1, lt_of_le_of_lt ht.2 (htn_in m).2⟩)
    dsimp only [sn]
    rw [← hunion, hadd]; ring
  have hcauchy : CauchySeq (fun n => ψ (γ ρ (tn n))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsL.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · calc ‖ψ (γ ρ (tn m)) - ψ (γ ρ (tn n))‖
          ≤ ∫ t in Ioc (tn n) (tn m), g_arc t :=
            harc_diff (htn_in n) (htn_in m) (htn_anti hmn)
        _ = sn m - sn n := hsn_diff hmn
        _ ≤ |sn m - sn n| := le_abs_self _
        _ < ε := by simpa [Real.dist_eq] using hN m hm n hn
    · rw [norm_sub_rev]
      calc ‖ψ (γ ρ (tn n)) - ψ (γ ρ (tn m))‖
          ≤ ∫ t in Ioc (tn m) (tn n), g_arc t :=
            harc_diff (htn_in m) (htn_in n) (htn_anti hnm)
        _ = sn n - sn m := hsn_diff hnm
        _ ≤ |sn n - sn m| := le_abs_self _
        _ < ε := by simpa [Real.dist_eq] using hN n hn m hm
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_cl : p ∈ closure W :=
    mem_closure_of_tendsto hp (Eventually.of_forall fun n => hψm (hγ_in_ball hρ0 hρ1 (htn_in n)))
  have hp_notW : p ∉ W := fun hpW => by
    have hft : Tendsto (fun n => f (ψ (γ ρ (tn n)))) atTop (𝓝 (f p)) :=
      (hfd.continuousOn.continuousAt (hWo.mem_nhds hpW)).tendsto.comp hp
    have hfeq : (fun n => f (ψ (γ ρ (tn n)))) = fun n => γ ρ (tn n) :=
      funext fun n => hfψ _ (hγ_in_ball hρ0 hρ1 (htn_in n))
    rw [hfeq] at hft
    have hγt : Tendsto (fun n => γ ρ (tn n)) atTop (𝓝 (γ ρ (a ρ))) :=
      ((by fun_prop : Continuous (γ ρ)).tendsto (a ρ)).comp htn_tend
    have heq : f p = γ ρ (a ρ) := tendsto_nhds_unique hft hγt
    have h1 : ‖f p‖ < 1 := mem_ball_zero_iff.mp (hfm hpW)
    rw [heq, hγ_a_norm hρ0 hρ1] at h1
    exact lt_irrefl 1 h1
  refine ⟨ρ, hρ, p, ⟨hp_cl, hp_notW⟩, fun z hz hzd => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hγ_param hρ0 hρ1 z hz hzd
  have hle_ev : ∀ᶠ n in atTop, ‖ψ (γ ρ t) - ψ (γ ρ (tn n))‖ ≤ η := by
    filter_upwards [htn_tend.eventually (gt_mem_nhds ht.1)] with n hnt
    calc ‖ψ (γ ρ t) - ψ (γ ρ (tn n))‖
        ≤ ∫ u in Ioc (tn n) t, g_arc u := harc_diff (htn_in n) ht hnt.le
      _ ≤ ∫ u in Ioo (a ρ) (b ρ), g_arc u :=
          MeasureTheory.setIntegral_mono_set hg_int
            (MeasureTheory.ae_of_all _ fun u => by dsimp [g_arc]; positivity)
            (Eventually.of_forall fun u hu =>
              ⟨lt_trans (htn_in n).1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩)
      _ ≤ η := hg_tot
  exact le_of_tendsto ((tendsto_const_nhds.sub hp).norm) hle_ev

/-! ### Part 3C: Riesz–Privalov boundary uniqueness and periodic single-crossing injectivity -/

private lemma riesz_privalov_arc {ψb : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ψb (Metric.ball 0 1))
    (hc : ContinuousOn ψb (Metric.closedBall 0 1))
    {p : ℂ} (h0 : ψb 0 ≠ p) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    ∃ φ ∈ Ioo θ₁ θ₂, ψb (Complex.exp ((φ : ℂ) * I)) ≠ p := by
  by_contra hall; push Not at hall
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / (θ₂ - θ₁))
  let N := n + 1
  have hNp : 0 < (N : ℝ) := by positivity
  have hstep : 2 * Real.pi / (N : ℝ) < θ₂ - θ₁ := by
    rw [div_lt_iff₀ hNp]
    have h1 := (div_lt_iff₀ (sub_pos.mpr hθ)).mp (lt_trans hn (show (n : ℝ) <
      (N : ℝ) by dsimp [N]; push_cast; linarith))
    linarith
  let ω : ℕ → ℂ := fun k => Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * I)
  have hωn : ∀ k, ‖ω k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  let G : ℂ → ℂ := fun z => ∏ k ∈ Finset.range N, (ψb (ω k * z) - p)
  have hG_dc : DiffContOnCl ℂ G (Metric.ball 0 1) := by
    have hfac_d : ∀ k ∈ Finset.range N,
        DifferentiableOn ℂ (fun z => ψb (ω k * z) - p) (Metric.ball 0 1) := fun k _ =>
      (hd.comp (differentiableOn_id.const_mul (ω k)) fun z hz => by
        rw [mem_ball_zero_iff, norm_mul, hωn k, one_mul]; exact mem_ball_zero_iff.mp hz).sub
        (differentiableOn_const p)
    have hfac_c : ∀ k ∈ Finset.range N,
        ContinuousOn (fun z => ψb (ω k * z) - p) (Metric.closedBall 0 1) := fun k _ =>
      (hc.comp (continuousOn_const.mul continuousOn_id) fun z hz => by
        change ω k * z ∈ Metric.closedBall 0 1
        rw [mem_closedBall_zero_iff, norm_mul, hωn k, one_mul]
        exact mem_closedBall_zero_iff.mp hz).sub continuousOn_const
    refine ⟨fun z hz => by
        exact DifferentiableWithinAt.congr
          (DifferentiableWithinAt.finsetProd (u := Finset.range N)
            (f := fun k w => ψb (ω k * w) - p) (fun k hk => hfac_d k hk z hz))
          (fun w _ => by simp [G]) (by simp [G]), ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact continuousOn_finsetProd _ hfac_c
  have hG_sph : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖G z‖ ≤ 0 := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro z hz
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    let θ := z.arg
    have hz_eq : z = Complex.exp ((θ : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hzn, Complex.ofReal_one, one_mul] at this
      exact this.symm
    let s := 2 * Real.pi / (N : ℝ)
    have hs : 0 < s := div_pos Real.two_pi_pos hNp
    let m : ℤ := ⌊(θ₁ - θ) / s⌋ + 1
    let φ : ℝ := θ + (m : ℝ) * s
    have hφ_in : φ ∈ Ioo θ₁ θ₂ := by
      have h1 : (θ₁ - θ) / s < (m : ℝ) := by
        dsimp [m]; push_cast; exact Int.lt_floor_add_one _
      have h2 : (m : ℝ) ≤ (θ₁ - θ) / s + 1 := by
        dsimp [m]; push_cast; linarith [Int.floor_le ((θ₁ - θ) / s)]
      have h1' : θ₁ - θ < (m : ℝ) * s := (div_lt_iff₀ hs).mp h1
      have h2' : (m : ℝ) * s ≤ θ₁ - θ + s := by
        have := mul_le_mul_of_nonneg_right h2 hs.le
        rwa [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at this
      exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith [hstep]⟩
    have hNi : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.succ_pos n
    let r : ℤ := m % (N : ℤ)
    let q : ℤ := m / (N : ℤ)
    have hmr : m = (N : ℤ) * q + r := (Int.mul_ediv_add_emod m (N : ℤ)).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg m hNi.ne'
    have hrN : r < (N : ℤ) := Int.emod_lt_of_pos m hNi
    let k := r.toNat
    have hkr : (k : ℤ) = r := Int.toNat_of_nonneg hr0
    have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hωz : ω k * z = Complex.exp ((φ : ℂ) * I) := by
      rw [hz_eq]
      dsimp only [ω]
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-q, ?_⟩
      have hreal : 2 * Real.pi * (k : ℝ) / (N : ℝ) + θ = φ + (-q : ℤ) * (2 * Real.pi) := by
        have hmr' : (m : ℝ) = (N : ℝ) * (q : ℝ) + (k : ℝ) := by
          rw [← hkr] at hmr; exact_mod_cast hmr
        dsimp only [φ, s]
        rw [hmr']; push_cast; field_simp [hNp.ne']; ring
      have := congrArg (fun u : ℝ => (u : ℂ) * I) hreal
      simp only [Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_ofNat] at this
      rw [this]; ring
    have hzero : G z = 0 := Finset.prod_eq_zero hk_mem (by rw [hωz, hall φ hφ_in, sub_self])
    simp [hzero]
  have hG0 := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hG_dc hG_sph
    (closure_ball (0 : ℂ) one_ne_zero ▸ Metric.mem_closedBall_self zero_le_one)
  have hG0_eq : G 0 = (ψb 0 - p) ^ N := by simp [G]
  rw [hG0_eq, norm_pow] at hG0
  have hpos : 0 < ‖ψb 0 - p‖ ^ N := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h0)) N
  linarith

/-- Build a continuous 1-periodic function `ℝ → ℂ` from a continuous `g : ℝ → ℂ` on `[0, 1]`
with `g 1 = g 0`. -/
private lemma periodic_of_Icc {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 1 = g 0) :
    let F : ℝ → ℂ := fun s => g (s - ⌊s⌋)
    Continuous F ∧ (∀ s, F (s + 1) = F s) ∧ (∀ s ∈ Ico (0 : ℝ) 1, F s = g s) := by
  intro F
  have hper : ∀ s, F (s + 1) = F s := fun s => by
    dsimp only [F]; rw [Int.floor_add_one]; push_cast; ring_nf
  have hIco : ∀ s ∈ Ico (0 : ℝ) 1, F s = g s := fun s hs => by
    change g (s - (⌊s⌋ : ℝ)) = g s
    have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs.1, by norm_num; exact hs.2⟩
    rw [hfl]; simp
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hint : s = (⌊s⌋ : ℝ)
    · let n : ℤ := ⌊s⌋
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousWithinAt_iff.mp (hg 0 ⟨le_rfl, zero_le_one⟩) ε hε
      obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.mp (hg 1 ⟨zero_le_one, le_rfl⟩) ε hε
      let δ := min (1 / 2) (min δ₁ δ₂)
      have hδ : 0 < δ := lt_min (by positivity) (lt_min hδ₁ hδ₂)
      refine ⟨δ, hδ, fun u hu => ?_⟩
      have hud : |u - (n : ℝ)| < δ := by rwa [← hint, ← Real.dist_eq]
      have hFs : F s = g 0 := by change g (s - (⌊s⌋ : ℝ)) = g 0; rw [sub_eq_zero.mpr hint]
      rw [hFs]
      rcases le_or_gt (n : ℝ) u with hge | hlt
      · have hfl : ⌊u⌋ = n := Int.floor_eq_iff.mpr
          ⟨hge, by linarith [(abs_lt.mp hud).2, min_le_left (1 / 2) (min δ₁ δ₂)]⟩
        have hFu : F u = g (u - n) := by change g (u - (⌊u⌋ : ℝ)) = g (u - n); rw [hfl]
        rw [hFu]
        refine H₁ ⟨by linarith, by linarith [(abs_lt.mp hud).2, min_le_left (1 / 2) (min δ₁ δ₂)]⟩ ?_
        rw [Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le hud ((min_le_right _ _).trans (min_le_left _ _))
      · have hfl : ⌊u⌋ = n - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [(abs_lt.mp hud).1, min_le_left (1 / 2) (min δ₁ δ₂)],
           by push_cast; linarith⟩
        have hFu : F u = g (u - n + 1) := by
          change g (u - (⌊u⌋ : ℝ)) = g (u - n + 1); rw [hfl]; push_cast; ring_nf
        rw [hFu, ← h01]
        refine H₂ ⟨by linarith [(abs_lt.mp hud).1, min_le_left (1 / 2) (min δ₁ δ₂)],
          by linarith⟩ ?_
        rw [Real.dist_eq, show u - (n : ℝ) + 1 - 1 = u - (n : ℝ) by ring]
        exact lt_of_lt_of_le hud ((min_le_right _ _).trans (min_le_right _ _))
    · let n : ℤ := ⌊s⌋
      have hgt : (n : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (Ne.symm hint)
      have hlt : s < (n : ℝ) + 1 := Int.lt_floor_add_one s
      have hgc : ContinuousAt (fun u => g (u - n)) s :=
        ContinuousAt.comp (g := g) (f := fun u : ℝ => u - n)
          ((hg (s - n) ⟨by linarith, by linarith⟩).continuousAt
            (Icc_mem_nhds (by linarith) (by linarith)))
          (continuous_id.sub continuous_const).continuousAt
      refine hgc.congr ?_
      filter_upwards [Ioo_mem_nhds hgt hlt] with u hu
      have hfl : ⌊u⌋ = n := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
      change g (u - n) = g (u - (⌊u⌋ : ℝ)); rw [hfl]
  exact ⟨hcont, hper, hIco⟩

/-- Piecewise linear gluing of two continuous curves at a shared point `c`. -/
private lemma continuousOn_ite_le {f₁ f₂ : ℝ → ℂ} {a c b : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a c)) (hf₂ : ContinuousOn f₂ (Icc c b))
    (hmatch : f₁ c = f₂ c) :
    ContinuousOn (fun t => if t ≤ c then f₁ t else f₂ t) (Icc a b) := by
  have heq : EqOn (fun t => if t ≤ c then f₁ t else f₂ t) f₂ (Icc c b) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hmatch]
    · exact if_neg hlt.not_ge
  intro t ht
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · refine ((hf₁ t ⟨ht.1, hlt.le⟩).congr
      (fun u hu => if_pos hu.2) (if_pos hlt.le)).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hlt)] with u hu1 hu2
    exact ⟨hu1.1, hu2.le⟩
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁ t ⟨ht.1, le_rfl⟩) ε hε
    obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂ t ⟨le_rfl, ht.2⟩) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hud => ?_⟩
    by_cases huc : u ≤ t
    · simp only [if_pos huc, if_pos (le_refl t)]
      exact H₁ ⟨hu.1, huc⟩ (lt_of_lt_of_le hud (min_le_left _ _))
    · simp only [if_neg huc, if_pos (le_refl t), hmatch]
      exact H₂ ⟨(not_le.mp huc).le, hu.2⟩ (lt_of_lt_of_le hud (min_le_right _ _))
  · refine ((hf₂ t ⟨hgt.le, ht.2⟩).congr heq (if_neg hgt.not_ge)).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hgt)] with u hu1 hu2
    exact ⟨hu2.le, hu1.2⟩

private lemma boundary_injOn
    (hbiper : ∀ {H : ℝ × ℝ → ℂ}, Continuous H →
      (∀ s t, H (s + 1, t) = H (s, t)) → (∀ s t, H (s, t + 1) = H (s, t)) →
      ∀ {s₀ t₀ : ℝ},
        (∀ s t, (s, t) ∈ Ico s₀ (s₀ + 1) ×ˢ Ico t₀ (t₀ + 1) → (s, t) ≠ (s₀, t₀) → H (s, t) ≠ 0) →
      ∀ {α : ℂ}, α ≠ 0 → ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 →
        (∀ ε > 0, ∃ δ > 0, ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
          ‖H (s₀ + u, t₀ + v) - α * ((p * u : ℝ) + (q * v : ℝ) * I)‖ ≤ ε * max |u| |v|) →
        False)
    {K : Set ℂ} (hKcp : IsCompact K) (hKc_conn : IsConnected Kᶜ)
    {ψb f : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψb (Metric.ball 0 1))
    (hψc : ContinuousOn ψb (Metric.closedBall 0 1))
    (hψ_ball : MapsTo ψb (Metric.ball 0 1) (interior K))
    (hψ_sph : MapsTo ψb (Metric.sphere 0 1) (K \ interior K))
    (hfψ : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (ψb z) = z)
    (hψ_dne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv ψb z ≠ 0) :
    InjOn ψb (Metric.closedBall 0 1) := by
  let W := interior K
  have hψ_inj_ball : InjOn ψb (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ he => by
    rw [← hfψ z₁ hz₁, ← hfψ z₂ hz₂, he]
  have hball_or_sph : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      z ∈ Metric.ball (0 : ℂ) 1 ∨ z ∈ Metric.sphere (0 : ℂ) 1 := fun z hz => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · exact Or.inr (mem_sphere_zero_iff_norm.mpr heq)
  intro z₁ hz₁ z₂ hz₂ hpeq
  rcases hball_or_sph z₁ hz₁ with hb₁ | hs₁ <;> rcases hball_or_sph z₂ hz₂ with hb₂ | hs₂
  · exact hψ_inj_ball hb₁ hb₂ hpeq
  · exfalso; exact (hψ_sph hs₂).2 (hpeq ▸ hψ_ball hb₁)
  · exfalso; exact (hψ_sph hs₁).2 (hpeq.symm ▸ hψ_ball hb₂)
  -- Both z₁ = ζ₁ and z₂ = ζ₂ lie on sphere 0 1!
  by_contra hne12
  let p := ψb z₁
  have hp_bd : p ∈ K \ W := hψ_sph hs₁
  have hw₀_ne_p : ψb 0 ≠ p := fun he =>
    hp_bd.2 (he ▸ hψ_ball (Metric.mem_ball_self one_pos))
  -- Write z₁ = exp(θ₁ I), z₂ = exp(θ₂ I) with θ₁ < θ₂ < θ₁ + 2π
  let θ₁ : ℝ := z₁.arg
  have hz₁_eq : z₁ = Complex.exp ((θ₁ : ℂ) * I) := by
    have := Complex.norm_mul_exp_arg_mul_I z₁
    rw [mem_sphere_zero_iff_norm.mp hs₁, Complex.ofReal_one, one_mul] at this
    exact this.symm
  let θ₂ : ℝ := if θ₁ < z₂.arg then z₂.arg else z₂.arg + 2 * Real.pi
  have hz₂_eq : z₂ = Complex.exp ((θ₂ : ℂ) * I) := by
    have hbase : z₂ = Complex.exp ((z₂.arg : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I z₂
      rw [mem_sphere_zero_iff_norm.mp hs₂, Complex.ofReal_one, one_mul] at this
      exact this.symm
    by_cases hlt : θ₁ < z₂.arg
    · simpa [θ₂, if_pos hlt] using hbase
    · simp only [θ₂, if_neg hlt, Complex.ofReal_add, add_mul, Complex.exp_add, ← hbase]
      have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
  have hθ12 : θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi := by
    have h1a := Complex.neg_pi_lt_arg z₁; have h1b := Complex.arg_le_pi z₁
    have h2a := Complex.neg_pi_lt_arg z₂; have h2b := Complex.arg_le_pi z₂
    by_cases hlt : θ₁ < z₂.arg
    · simp only [θ₂, if_pos hlt]; exact ⟨hlt, by dsimp [θ₁]; linarith⟩
    · have hne_arg : z₂.arg ≠ θ₁ := fun he => hne12 (by
        rw [hz₁_eq]; have := Complex.norm_mul_exp_arg_mul_I z₂
        rw [mem_sphere_zero_iff_norm.mp hs₂, Complex.ofReal_one, one_mul, he] at this
        exact this)
      have hlt' : z₂.arg < θ₁ := lt_of_le_of_ne (not_lt.mp hlt) hne_arg
      simp only [θ₂, if_neg hlt]; exact ⟨by dsimp [θ₁] at *; linarith, by linarith⟩
  -- Pick φ₁ ∈ (θ₁, θ₂) and φ₂ ∈ (θ₂, θ₁ + 2π) with q_i = ψb(exp(φ_i I)) ≠ p
  obtain ⟨φ₁, hφ₁, hq₁_ne⟩ := riesz_privalov_arc hψd hψc hw₀_ne_p hθ12.1
  obtain ⟨φ₂, hφ₂, hq₂_ne⟩ := riesz_privalov_arc hψd hψc hw₀_ne_p hθ12.2
  let ξ₁ := Complex.exp ((φ₁ : ℂ) * I)
  let ξ₂ := Complex.exp ((φ₂ : ℂ) * I)
  have hξ₁s : ξ₁ ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I φ₁)
  have hξ₂s : ξ₂ ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I φ₂)
  let q₁ := ψb ξ₁
  let q₂ := ψb ξ₂
  have hq₁_bd : q₁ ∈ K \ W := hψ_sph hξ₁s
  have hq₂_bd : q₂ ∈ K \ W := hψ_sph hξ₂s
  -- Helper: exp(α I) ≠ exp(β I) when 0 < |α - β| < 2π
  have hexp_ne : ∀ {α β : ℝ}, α < β → β < α + 2 * Real.pi →
      Complex.exp ((α : ℂ) * I) ≠ Complex.exp ((β : ℂ) * I) := by
    intro α β h1 h2 he
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have him := congrArg Complex.im hk
    have h2pi : ((k : ℂ) * (2 * (Real.pi : ℂ) * I)).im = (k : ℝ) * (2 * Real.pi) := by
      simp [mul_assoc]
    rw [Complex.add_im, h2pi] at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      nlinarith [Real.two_pi_pos]
    · simp at him; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hkpos
      nlinarith [Real.two_pi_pos]
  -- Loop 1: σ via radial chord [z₁ → 0 → z₂]
  let γσ : ℝ → ℂ := fun s =>
    if s ≤ 1 / 2 then ((1 - 2 * s : ℝ) : ℂ) * z₁ else ((2 * s - 1 : ℝ) : ℂ) * z₂
  have hγσ_cb : ∀ s ∈ Icc (0 : ℝ) 1, γσ s ∈ Metric.closedBall (0 : ℂ) 1 := fun s hs => by
    rw [mem_closedBall_zero_iff]
    by_cases h : s ≤ 1 / 2
    · simp only [γσ, if_pos h, norm_mul, mem_sphere_zero_iff_norm.mp hs₁, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * s)]
      linarith [hs.1]
    · simp only [γσ, if_neg h, norm_mul, mem_sphere_zero_iff_norm.mp hs₂, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * s - 1)]
      linarith [hs.2]
  have hγσ_ball : ∀ s ∈ Ioo (0 : ℝ) 1, γσ s ∈ Metric.ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff]
    by_cases h : s ≤ 1 / 2
    · simp only [γσ, if_pos h, norm_mul, mem_sphere_zero_iff_norm.mp hs₁, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * s)]
      linarith [hs.1]
    · simp only [γσ, if_neg h, norm_mul, mem_sphere_zero_iff_norm.mp hs₂, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * s - 1)]
      linarith [hs.2]
  have hγσ_cont : ContinuousOn γσ (Icc 0 1) :=
    continuousOn_ite_le (by fun_prop) (by fun_prop) (by norm_num)
  let σ₀ : ℝ → ℂ := fun s => ψb (γσ s)
  have hσ₀_cont : ContinuousOn σ₀ (Icc 0 1) := hψc.comp hγσ_cont hγσ_cb
  have hσ₀_01 : σ₀ 1 = σ₀ 0 := by
    have h0 : γσ 0 = z₁ := by dsimp [γσ]; rw [if_pos (by norm_num)]; norm_num
    have h1 : γσ 1 = z₂ := by dsimp [γσ]; rw [if_neg (by norm_num)]; norm_num
    simp only [σ₀, h0, h1, hpeq.symm]
  let σ : ℝ → ℂ := fun s => σ₀ (s - ⌊s⌋)
  obtain ⟨hσ_cont, hσ_per, hσ_Ico⟩ := periodic_of_Icc hσ₀_cont hσ₀_01
  let Lσ : Set ℂ := σ₀ '' Icc 0 1
  have hLσ_cp : IsCompact Lσ := isCompact_Icc.image_of_continuousOn hσ₀_cont
  have hLσ_sub : Lσ ⊆ K := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hs0 : s = 0
    · subst hs0; have : γσ 0 = z₁ := by dsimp [γσ]; rw [if_pos (by norm_num)]; norm_num
      simpa [σ₀, this] using hp_bd.1
    · by_cases hs1 : s = 1
      · subst hs1; rw [hσ₀_01]; have : γσ 0 = z₁ := by
          dsimp [γσ]; rw [if_pos (by norm_num)]; norm_num
        simpa [σ₀, this] using hp_bd.1
      · exact interior_subset (hψ_ball (hγσ_ball s
          ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩))
  have hq_not_Lσ : ∀ {q : ℂ}, q ∈ K \ W → q ≠ p → q ∉ Lσ := by
    rintro q hqbd hqne ⟨s, hs, hsq⟩
    by_cases hs0 : s = 0
    · subst hs0; have : σ₀ 0 = p := by
        have : γσ 0 = z₁ := by dsimp [γσ]; rw [if_pos (by norm_num)]; norm_num
        simp [σ₀, this, p]
      exact hqne (hsq.symm.trans this)
    · by_cases hs1 : s = 1
      · subst hs1; rw [hσ₀_01] at hsq
        have : σ₀ 0 = p := by have hg0 : γσ 0 = z₁ := by
          { dsimp [γσ]; rw [if_pos (by norm_num)]; norm_num }; simp [σ₀, hg0, p]
        exact hqne (hsq.symm.trans this)
      · exact hqbd.2 (hsq ▸ hψ_ball (hγσ_ball s
          ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩))
  -- Loop 2: exterior arc α_out on [1/2, 1] avoiding Lσ, and interior arc α_in on [0, 1/2]!
  have hex_ball : ∀ {q : ℂ}, q ∉ Lσ → ∃ ε > (0 : ℝ), Disjoint (Metric.ball q ε) Lσ := by
    intro q hq
    obtain ⟨ε, hε, Hε⟩ := Metric.isOpen_iff.mp hLσ_cp.isClosed.isOpen_compl q hq
    exact ⟨ε, hε, Set.disjoint_left.mpr fun u hu hm => Hε hu hm⟩
  obtain ⟨ε₁, hε₁, hdisj₁⟩ := hex_ball (hq_not_Lσ hq₁_bd hq₁_ne)
  obtain ⟨ε₂, hε₂, hdisj₂⟩ := hex_ball (hq_not_Lσ hq₂_bd hq₂_ne)
  have hex_rad : ∀ (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (ε : ℝ), 0 < ε →
      ∃ r ∈ Ioo (3 / 4 : ℝ) 1, ψb ((r : ℂ) * ξ) ∈ Metric.ball (ψb ξ) ε := by
    intro ξ hξ ε hε
    obtain ⟨δ, hδ, Hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hψc ξ (Metric.sphere_subset_closedBall hξ)) ε hε
    let r := max (7 / 8 : ℝ) (1 - δ / 2)
    have hr : r ∈ Ioo (3 / 4 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    refine ⟨r, hr, Hδ ?_ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hξ, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
      exact hr.2.le
    · rw [dist_eq_norm, show (r : ℂ) * ξ - ξ = ((r - 1 : ℝ) : ℂ) * ξ by push_cast; ring,
        norm_mul, mem_sphere_zero_iff_norm.mp hξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [hr.2])]
      linarith [le_max_right (7 / 8 : ℝ) (1 - δ / 2)]
  obtain ⟨r₁, hr₁, hwr₁⟩ := hex_rad ξ₁ hξ₁s ε₁ hε₁
  obtain ⟨r₂, hr₂, hwr₂⟩ := hex_rad ξ₂ hξ₂s ε₂ hε₂
  let w₁ := ψb ((r₁ : ℂ) * ξ₁)
  let w₂ := ψb ((r₂ : ℂ) * ξ₂)
  have hex_out : ∀ {q : ℂ} {ε : ℝ}, q ∉ W → 0 < ε → ∃ z ∈ Metric.ball q ε, z ∈ Kᶜ := by
    intro q ε hqW hε
    by_contra hall; push Not at hall
    exact hqW (mem_interior.mpr
      ⟨Metric.ball q ε, fun z hz => by_contra fun hzK => hall z hz hzK,
       Metric.isOpen_ball, Metric.mem_ball_self hε⟩)
  obtain ⟨u₁, hu₁b, hu₁c⟩ := hex_out hq₁_bd.2 hε₁
  obtain ⟨u₂, hu₂b, hu₂c⟩ := hex_out hq₂_bd.2 hε₂
  have hKc_path : IsPathConnected Kᶜ :=
    hKcp.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hKc_conn
  obtain ⟨β, hβ⟩ := hKc_path.joinedIn u₁ hu₁c u₂ hu₂c
  let clamp01 : ℝ → unitInterval := fun s =>
    ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclamp_c : Continuous clamp01 :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let seg1 : ℝ → ℂ := fun t =>
    ((1 - 6 * (t - 1 / 2) : ℝ) : ℂ) * w₁ + ((6 * (t - 1 / 2) : ℝ) : ℂ) * u₁
  let seg2 : ℝ → ℂ := fun t => β (clamp01 (6 * (t - 2 / 3)))
  let seg3 : ℝ → ℂ := fun t =>
    ((1 - 6 * (t - 5 / 6) : ℝ) : ℂ) * u₂ + ((6 * (t - 5 / 6) : ℝ) : ℂ) * w₂
  let α_out : ℝ → ℂ := fun t =>
    if t ≤ 2 / 3 then seg1 t else if t ≤ 5 / 6 then seg2 t else seg3 t
  have hα_out_c : ContinuousOn α_out (Icc (1 / 2) 1) := by
    have hc23 : ContinuousOn (fun t => if t ≤ 5 / 6 then seg2 t else seg3 t) (Icc (2 / 3) 1) :=
      continuousOn_ite_le (β.continuous.comp (hclamp_c.comp (by fun_prop))).continuousOn
        (by fun_prop) (by
        have h1 : clamp01 (6 * ((5 / 6 : ℝ) - 2 / 3)) = 1 := by
          apply Subtype.ext; dsimp [clamp01]; norm_num
        simp [seg2, seg3, h1, β.target])
    refine continuousOn_ite_le (by fun_prop) hc23 ?_
    have h0 : clamp01 (6 * ((2 / 3 : ℝ) - 2 / 3)) = 0 := by
      apply Subtype.ext; dsimp [clamp01]; norm_num
    dsimp only [seg1, seg2]; rw [h0, β.source]; norm_num
  have hα_out_miss : ∀ t ∈ Icc (1 / 2 : ℝ) 1, α_out t ∉ Lσ := by
    intro t ht
    by_cases h1 : t ≤ 2 / 3
    · simp only [α_out, if_pos h1]
      have hlam : 0 ≤ 6 * (t - 1 / 2) ∧ 6 * (t - 1 / 2) ≤ 1 := ⟨by linarith [ht.1], by linarith⟩
      have hmem : seg1 t ∈ Metric.ball q₁ ε₁ := by
        simpa only [seg1, Complex.real_smul] using
          convex_ball q₁ ε₁ hwr₁ hu₁b (by linarith) hlam.1 (by ring)
      exact Set.disjoint_left.mp hdisj₁ hmem
    · by_cases h2 : t ≤ 5 / 6
      · simp only [α_out, if_neg h1, if_pos h2]
        exact fun hm => hβ (clamp01 (6 * (t - 2 / 3))) (hLσ_sub hm)
      · simp only [α_out, if_neg h1, if_neg h2]
        have hlam : 0 ≤ 6 * (t - 5 / 6) ∧ 6 * (t - 5 / 6) ≤ 1 := ⟨by linarith, by linarith [ht.2]⟩
        have hmem : seg3 t ∈ Metric.ball q₂ ε₂ := by
          simpa only [seg3, Complex.real_smul] using
            convex_ball q₂ ε₂ hu₂b hwr₂ (by linarith) hlam.1 (by ring)
        exact Set.disjoint_left.mp hdisj₂ hmem
  -- Interior path γτ on [0, 1/2]: radial r₂ ξ₂ → (1/2) ξ₂ on [0, 1/8],
  -- arc (1/2) exp(φ(t) I) from φ₂ to φ₁ + 2π on [1/8, 3/8], radial (1/2) ξ₁ → r₁ ξ₁ on [3/8, 1/2]
  let Δ : ℝ := φ₁ + 2 * Real.pi - φ₂
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [hφ₁.1, hφ₂.2]
  let ang : ℝ → ℝ := fun t => φ₂ + 4 * (t - 1 / 8) * Δ
  let γτ : ℝ → ℂ := fun t =>
    if t ≤ 1 / 8 then ((r₂ + 8 * t * (1 / 2 - r₂) : ℝ) : ℂ) * ξ₂
    else if t ≤ 3 / 8 then ((1 / 2 : ℝ) : ℂ) * Complex.exp ((ang t : ℂ) * I)
    else ((1 / 2 + 8 * (t - 3 / 8) * (r₁ - 1 / 2) : ℝ) : ℂ) * ξ₁
  have hγτ_c : ContinuousOn γτ (Icc 0 (1 / 2)) := by
    have h23 : ContinuousOn
        (fun t => if t ≤ 3 / 8 then ((1 / 2 : ℝ) : ℂ) * Complex.exp ((ang t : ℂ) * I)
          else ((1 / 2 + 8 * (t - 3 / 8) * (r₁ - 1 / 2) : ℝ) : ℂ) * ξ₁)
        (Icc (1 / 8) (1 / 2)) :=
      continuousOn_ite_le (by fun_prop) (by fun_prop) (by
        have hang : ang (3 / 8) = φ₁ + 2 * Real.pi := by dsimp [ang, Δ]; ring
        have hexp : Complex.exp (((φ₁ + 2 * Real.pi : ℝ) : ℂ) * I) = ξ₁ := by
          simp only [ξ₁, Complex.ofReal_add, add_mul, Complex.exp_add]
          have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by push_cast; ring
          rw [this, Complex.exp_two_pi_mul_I, mul_one]
        rw [hang, hexp]; push_cast; ring)
    refine continuousOn_ite_le (by fun_prop) h23 ?_
    have hcond : ((1 / 8 : ℝ) ≤ 3 / 8) := by norm_num
    have hang : ang (1 / 8) = φ₂ := by dsimp [ang]; ring
    simp only [if_pos hcond, hang, ξ₂]; push_cast; ring
  have hγτ_ball : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γτ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff]
    by_cases h1 : t ≤ 1 / 8
    · have hrad : 1 / 2 ≤ r₂ + 8 * t * (1 / 2 - r₂) ∧ r₂ + 8 * t * (1 / 2 - r₂) < 1 :=
        ⟨by nlinarith [ht.1, hr₂.1], by nlinarith [ht.1, hr₂.1, hr₂.2]⟩
      simp only [γτ, if_pos h1, norm_mul, mem_sphere_zero_iff_norm.mp hξ₂s, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < r₂ + 8 * t * (1 / 2 - r₂))]
      exact hrad.2
    · by_cases h2 : t ≤ 3 / 8
      · simp only [γτ, if_neg h1, if_pos h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        norm_num
      · have hrad : 1 / 2 ≤ 1 / 2 + 8 * (t - 3 / 8) * (r₁ - 1 / 2) ∧
            1 / 2 + 8 * (t - 3 / 8) * (r₁ - 1 / 2) < 1 :=
          ⟨by nlinarith [hr₁.1], by nlinarith [ht.2, hr₁.1, hr₁.2]⟩
        simp only [γτ, if_neg h1, if_neg h2, norm_mul, mem_sphere_zero_iff_norm.mp hξ₁s, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (show 0 < 1 / 2 + 8 * (t - 3 / 8) * (r₁ - 1 / 2) by linarith [hrad.1])]
        exact hrad.2
  let τ₀ : ℝ → ℂ := fun t => if t ≤ 1 / 2 then ψb (γτ t) else α_out t
  have hτ₀_c : ContinuousOn τ₀ (Icc 0 1) :=
    continuousOn_ite_le
      (hψc.comp hγτ_c fun t ht => Metric.ball_subset_closedBall (hγτ_ball t ht))
      hα_out_c (by
        have hγhalf : γτ (1 / 2) = (r₁ : ℂ) * ξ₁ := by
          simp only [γτ, show ¬ ((1 / 2 : ℝ) ≤ 1 / 8) by norm_num,
            show ¬ ((1 / 2 : ℝ) ≤ 3 / 8) by norm_num, ↓reduceIte]
          congr 1; push_cast; ring
        have hαhalf : α_out (1 / 2) = w₁ := by
          dsimp only [α_out, seg1]; rw [if_pos (by norm_num)]; norm_num
        rw [hγhalf, hαhalf])
  have hτ₀_01 : τ₀ 1 = τ₀ 0 := by
    have h0 : τ₀ 0 = w₂ := by
      simp [τ₀, γτ, w₂]
    have h1 : τ₀ 1 = w₂ := by
      dsimp only [τ₀, α_out, seg3]
      rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]; norm_num
    rw [h1, h0]
  let τ : ℝ → ℂ := fun t => τ₀ (t - ⌊t⌋)
  obtain ⟨hτ_cont, hτ_per, hτ_Ico⟩ := periodic_of_Icc hτ₀_c hτ₀_01
  -- Unique crossing in [0, 1)² is (s₀, t₀)!
  let s₀ : ℝ := 1 / 4
  let t₀ : ℝ := 1 / 8 + (θ₁ + 2 * Real.pi - φ₂) / (4 * Δ)
  have ht₀_arc : t₀ ∈ Ioo (1 / 8 : ℝ) (3 / 8) := by
    have hpos : 0 < (θ₁ + 2 * Real.pi - φ₂) / (4 * Δ) :=
      div_pos (by linarith [hφ₂.2]) (by positivity)
    have hlt : (θ₁ + 2 * Real.pi - φ₂) / (4 * Δ) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      dsimp [Δ]; linarith [hφ₁.1]
    exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have huniq_01 : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      σ s = τ t → s = s₀ ∧ t = t₀ := by
    intro s hs t ht heq
    have h1s : σ s = σ₀ s := hσ_Ico s hs
    have h1t : τ t = τ₀ t := hτ_Ico t ht
    rw [h1s, h1t] at heq
    have ht_half : t ≤ 1 / 2 := by
      by_contra hgt
      have hα : τ₀ t = α_out t := if_neg hgt
      rw [hα] at heq
      exact hα_out_miss t ⟨(not_le.mp hgt).le, ht.2.le⟩ ⟨s, ⟨hs.1, hs.2.le⟩, heq⟩
    have hτ_eq : τ₀ t = ψb (γτ t) := if_pos ht_half
    rw [hτ_eq] at heq
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun hs0 => by
      subst hs0
      have h0 : σ₀ 0 = p := by have hg0 : γσ 0 = z₁ := by
        { dsimp [γσ]; rw [if_pos (by norm_num)]; norm_num }; simp [σ₀, hg0, p]
      rw [h0] at heq
      exact hp_bd.2 (heq.symm ▸ hψ_ball (hγτ_ball t ⟨ht.1, ht_half⟩))
    have hγeq : γσ s = γτ t :=
      hψ_inj_ball (hγσ_ball s ⟨hs_pos, hs.2⟩) (hγτ_ball t ⟨ht.1, ht_half⟩) heq
    -- Helper: if c₁ > 0, c₂ > 0 and c₁ * w = c₂ * w' with ‖w‖ = ‖w'‖ = 1, then w = w'!
    have hunit_eq : ∀ {c₁ c₂ : ℝ} {a b : ℂ}, 0 < c₁ → 0 < c₂ → ‖a‖ = 1 → ‖b‖ = 1 →
        (c₁ : ℂ) * a = (c₂ : ℂ) * b → c₁ = c₂ ∧ a = b := by
      intro c₁ c₂ a b hc₁ hc₂ ha hb he
      have hc : c₁ = c₂ := by
        have := congrArg norm he
        simpa [norm_mul, ha, hb, abs_of_pos hc₁, abs_of_pos hc₂] using this
      subst hc
      exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc₁.ne') he⟩
    have hray_pos : ∀ {c : ℝ} {a : ℂ}, 0 < c → ‖a‖ = 1 → (γσ s = (c : ℂ) * a) →
        (s < 1 / 2 ∧ 1 - 2 * s = c ∧ z₁ = a) ∨ (1 / 2 < s ∧ 2 * s - 1 = c ∧ z₂ = a) := by
      intro c a hc ha he
      rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
      · simp only [γσ, if_pos hlt.le] at he
        obtain ⟨h1, h2⟩ := hunit_eq (by linarith) hc (mem_sphere_zero_iff_norm.mp hs₁) ha he
        exact Or.inl ⟨hlt, h1, h2⟩
      · simp only [γσ, if_pos (le_refl (1 / 2 : ℝ))] at he
        have : (0 : ℝ) = c := by
          have := congrArg norm he; simpa [norm_mul, ha, abs_of_pos hc] using this
        linarith
      · simp only [γσ, if_neg hgt.not_ge] at he
        obtain ⟨h1, h2⟩ := hunit_eq (by linarith) hc (mem_sphere_zero_iff_norm.mp hs₂) ha he
        exact Or.inr ⟨hgt, h1, h2⟩
    by_cases h1 : t ≤ 1 / 8
    · exfalso
      simp only [γτ, if_pos h1] at hγeq
      have hc : 0 < r₂ + 8 * t * (1 / 2 - r₂) := by nlinarith [ht.1, hr₂.1]
      rcases hray_pos hc (mem_sphere_zero_iff_norm.mp hξ₂s) hγeq with ⟨_, _, he⟩ | ⟨_, _, he⟩
      · exact hexp_ne (lt_trans hθ12.1 hφ₂.1) hφ₂.2 (by rwa [← hz₁_eq])
      · exact hexp_ne hφ₂.1 (lt_trans hφ₂.2 (by linarith [hθ12.1])) (by rwa [← hz₂_eq])
    · by_cases h2 : t ≤ 3 / 8
      · simp only [γτ, if_neg h1, if_pos h2] at hγeq
        have hang_bounds : φ₂ < ang t ∧ ang t ≤ φ₁ + 2 * Real.pi :=
          ⟨by dsimp [ang]; nlinarith [hΔ], by dsimp [ang, Δ]; nlinarith [hΔ]⟩
        rcases hray_pos (by norm_num) (Complex.norm_exp_ofReal_mul_I (ang t)) hγeq with
          ⟨_, hsc, he⟩ | ⟨_, _, he⟩
        · have hs_val : s = s₀ := by dsimp [s₀]; linarith
          have ht_val : t = t₀ := by
            by_contra htne
            have h1eq : Complex.exp (((θ₁ + 2 * Real.pi : ℝ) : ℂ) * I) = z₁ := by
              rw [hz₁_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
              have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by push_cast; ring
              rw [this, Complex.exp_two_pi_mul_I, mul_one]
            have hang_t₀ : ang t₀ = θ₁ + 2 * Real.pi := by
              dsimp [ang, t₀]; field_simp [hΔ.ne']; ring
            rcases lt_or_gt_of_ne htne with hlt | hgt
            · have ha_lt : ang t < θ₁ + 2 * Real.pi := by
                rw [← hang_t₀]; dsimp [ang]; nlinarith [hΔ]
              exact hexp_ne (lt_trans hθ12.1 (lt_trans hφ₂.1 hang_bounds.1)) ha_lt
                (by rwa [← hz₁_eq])
            · have ha_gt : θ₁ + 2 * Real.pi < ang t := by
                rw [← hang_t₀]; dsimp [ang]; nlinarith [hΔ]
              exact hexp_ne ha_gt (by linarith [hang_bounds.2, hφ₁.2, hθ12.2])
                (h1eq.trans he)
          exact ⟨hs_val, ht_val⟩
        · exfalso
          exact hexp_ne (lt_trans hφ₂.1 hang_bounds.1)
            (lt_of_le_of_lt hang_bounds.2 (by linarith [hφ₁.2])) (by rwa [← hz₂_eq])
      · exfalso
        simp only [γτ, if_neg h1, if_neg h2] at hγeq
        have hc : 0 < 1 / 2 + 8 * (t - 3 / 8) * (r₁ - 1 / 2) := by nlinarith [hr₁.1]
        rcases hray_pos hc (mem_sphere_zero_iff_norm.mp hξ₁s) hγeq with ⟨_, _, he⟩ | ⟨_, _, he⟩
        · exact hexp_ne hφ₁.1 (lt_trans hφ₁.2 hθ12.2) (by rwa [← hz₁_eq])
        · exact hexp_ne hφ₁.2 (by linarith [hφ₁.1, Real.two_pi_pos]) (he.symm.trans hz₂_eq)
  -- Apply hbiper to H(s, t) = σ s - τ t at (s₀, t₀)!
  let H : ℝ × ℝ → ℂ := fun q => σ q.1 - τ q.2
  have hH_ne : ∀ s t, (s, t) ∈ Ico s₀ (s₀ + 1) ×ˢ Ico t₀ (t₀ + 1) →
      (s, t) ≠ (s₀, t₀) → H (s, t) ≠ 0 := by
    intro s t hst hne he
    have hfrac : ∀ {x x₀ : ℝ}, x₀ ∈ Ioo (0 : ℝ) 1 → x ∈ Ico x₀ (x₀ + 1) →
        x - ⌊x⌋ = x₀ → x = x₀ := by
      intro x x₀ hx₀ hx hfe
      have h1 : (⌊x⌋ : ℝ) = x - x₀ := by linarith
      have h2 : 0 ≤ (⌊x⌋ : ℝ) ∧ (⌊x⌋ : ℝ) < 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h3 : ⌊x⌋ = 0 := by
        have a : (0 : ℤ) ≤ ⌊x⌋ := by exact_mod_cast h2.1
        have b : ⌊x⌋ < (1 : ℤ) := by exact_mod_cast h2.2
        omega
      simp [h3] at h1; linarith
    have hσf : σ (s - ⌊s⌋) = σ s := by
      change σ₀ (s - ⌊s⌋ - ⌊s - (⌊s⌋ : ℝ)⌋) = σ₀ (s - ⌊s⌋)
      have hf0 : ⌊s - (⌊s⌋ : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [Int.floor_le s], by push_cast; linarith [Int.lt_floor_add_one s]⟩
      rw [hf0]; simp
    have hτf : τ (t - ⌊t⌋) = τ t := by
      change τ₀ (t - ⌊t⌋ - ⌊t - (⌊t⌋ : ℝ)⌋) = τ₀ (t - ⌊t⌋)
      have hf0 : ⌊t - (⌊t⌋ : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [Int.floor_le t], by push_cast; linarith [Int.lt_floor_add_one t]⟩
      rw [hf0]; simp
    have heq01 : σ (s - ⌊s⌋) = τ (t - ⌊t⌋) := by
      rw [hσf, hτf]; exact sub_eq_zero.mp he
    obtain ⟨hs_eq, ht_eq⟩ := huniq_01
      (s - ⌊s⌋) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      (t - ⌊t⌋) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ heq01
    exact hne (Prod.ext
      (hfrac ⟨by dsimp [s₀]; norm_num, by dsimp [s₀]; norm_num⟩ hst.1 hs_eq)
      (hfrac ⟨by linarith [ht₀_arc.1], by linarith [ht₀_arc.2]⟩ hst.2 ht_eq))
  -- Linear approximation of H at (s₀, t₀)!
  let zc : ℂ := ((1 / 2 : ℝ) : ℂ) * z₁
  have hzc_ball : zc ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; simp [zc, mem_sphere_zero_iff_norm.mp hs₁]; norm_num
  let α : ℂ := deriv ψb zc * z₁
  have hα_ne : α ≠ 0 := mul_ne_zero (hψ_dne zc hzc_ball)
    (fun he => by simpa [he] using mem_sphere_zero_iff_norm.mp hs₁)
  have hσ_der : HasDerivAt σ (α * ((-2 : ℝ) : ℂ)) s₀ := by
    have h1 : HasDerivAt (fun s : ℝ => ((1 - 2 * s : ℝ) : ℂ) * z₁) (((-2 : ℝ) : ℂ) * z₁) s₀ := by
      have := (((hasDerivAt_id s₀).const_mul (2 : ℝ)).const_sub 1).ofReal_comp.mul_const z₁
      simpa using this
    have hzc_eq : ((1 - 2 * s₀ : ℝ) : ℂ) * z₁ = zc := by dsimp [s₀, zc]; push_cast; ring
    have hψ_at : HasDerivAt ψb (deriv ψb zc) (((1 - 2 * s₀ : ℝ) : ℂ) * z₁) :=
      hzc_eq.symm ▸ (hψd.differentiableAt (Metric.isOpen_ball.mem_nhds hzc_ball)).hasDerivAt
    have h2 := hψ_at.comp s₀ h1
    have hdeq : deriv ψb zc * (((-2 : ℝ) : ℂ) * z₁) = α * ((-2 : ℝ) : ℂ) := by dsimp [α]; ring
    rw [hdeq] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < s₀ by norm_num)
      (show s₀ < 1 / 2 by norm_num)] with s hs
    have h1s : σ s = σ₀ s := hσ_Ico s ⟨hs.1.le, by linarith [hs.2]⟩
    rw [h1s]
    dsimp only [σ₀, γσ]; rw [if_pos hs.2.le]; rfl
  have hτ_der : HasDerivAt τ (α * (((2 * Δ : ℝ) : ℂ) * I)) t₀ := by
    have hang_t₀ : ang t₀ = θ₁ + 2 * Real.pi := by dsimp [ang, t₀]; field_simp [hΔ.ne']; ring
    have hexp_t₀ : Complex.exp ((ang t₀ : ℂ) * I) = z₁ := by
      rw [hang_t₀, hz₁_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
      have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
    have h1 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) : ℂ) * Complex.exp ((ang t : ℂ) * I))
        (((2 * Δ : ℝ) : ℂ) * I * z₁) t₀ := by
      have ha : HasDerivAt (fun t : ℝ => (ang t : ℂ) * I) (((4 * Δ : ℝ) : ℂ) * I) t₀ := by
        have har : HasDerivAt ang (4 * Δ) t₀ := by
          have := (((hasDerivAt_id t₀).sub_const (1 / 8 : ℝ)).const_mul (4 : ℝ)).mul_const Δ
            |>.const_add φ₂
          simpa [ang] using this
        simpa using har.ofReal_comp.mul_const I
      have he := ((Complex.hasDerivAt_exp ((ang t₀ : ℂ) * I)).comp t₀ ha).const_mul
        ((1 / 2 : ℝ) : ℂ)
      rw [hexp_t₀] at he
      have hde : ((1 / 2 : ℝ) : ℂ) * (z₁ * (((4 * Δ : ℝ) : ℂ) * I)) =
          ((2 * Δ : ℝ) : ℂ) * I * z₁ := by push_cast; ring
      rwa [hde] at he
    have hzc_eq : ((1 / 2 : ℝ) : ℂ) * Complex.exp ((ang t₀ : ℂ) * I) = zc := by
      rw [hexp_t₀]
    have hψ_at : HasDerivAt ψb (deriv ψb zc) (((1 / 2 : ℝ) : ℂ) * Complex.exp ((ang t₀ : ℂ) * I)) :=
      hzc_eq.symm ▸ (hψd.differentiableAt (Metric.isOpen_ball.mem_nhds hzc_ball)).hasDerivAt
    have h2 := hψ_at.comp t₀ h1
    have hdeq : deriv ψb zc * (((2 * Δ : ℝ) : ℂ) * I * z₁) = α * (((2 * Δ : ℝ) : ℂ) * I) := by
      dsimp [α]; ring
    rw [hdeq] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht₀_arc.1 ht₀_arc.2] with t ht
    have h1t : τ t = τ₀ t := hτ_Ico t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h1t]
    dsimp only [τ₀, γτ]
    rw [if_pos (by linarith [ht.2]), if_neg (not_le.mpr ht.1), if_pos ht.2.le]; rfl
  have hσ_t₀ : σ s₀ = ψb zc := by
    have h1s : σ s₀ = σ₀ s₀ := hσ_Ico s₀ ⟨by dsimp [s₀]; norm_num, by dsimp [s₀]; norm_num⟩
    rw [h1s]
    simp only [σ₀, γσ, s₀, show ((1 / 4 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, zc]
    congr 1; push_cast; ring
  have hτ_t₀ : τ t₀ = ψb zc := by
    have hang_t₀ : ang t₀ = θ₁ + 2 * Real.pi := by dsimp [ang, t₀]; field_simp [hΔ.ne']; ring
    have hexp_t₀ : Complex.exp ((ang t₀ : ℂ) * I) = z₁ := by
      rw [hang_t₀, hz₁_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
      have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
    have h1t : τ t₀ = τ₀ t₀ := hτ_Ico t₀ ⟨by linarith [ht₀_arc.1], by linarith [ht₀_arc.2]⟩
    rw [h1t]
    dsimp only [τ₀, γτ]
    rw [if_pos (by linarith [ht₀_arc.2]), if_neg (not_le.mpr ht₀_arc.1),
      if_pos ht₀_arc.2.le, hexp_t₀]
  have hlin : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
      ‖H (s₀ + u, t₀ + v) - α * (((-2 : ℝ) * u : ℝ) + ((-(2 * Δ) : ℝ) * v : ℝ) * I)‖ ≤
        ε * max |u| |v| := by
    intro ε hε
    have ho1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hσ_der) (half_pos hε)
    have ho2 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hτ_der) (half_pos hε)
    obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.eventually_nhds_iff.mp ho1
    obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.eventually_nhds_iff.mp ho2
    let δ := min δ₁ δ₂ / 2
    refine ⟨δ, half_pos (lt_min hδ₁ hδ₂), fun u v hu hv => ?_⟩
    have h1 := H₁ (y := s₀ + u) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact lt_of_le_of_lt hu (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)))
    have h2 := H₂ (y := t₀ + v) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact lt_of_le_of_lt hv (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)))
    simp only [add_sub_cancel_left, Complex.real_smul, Real.norm_eq_abs] at h1 h2
    have hsplit : H (s₀ + u, t₀ + v) -
        α * (((-2 : ℝ) * u : ℝ) + ((-(2 * Δ) : ℝ) * v : ℝ) * I) =
        (σ (s₀ + u) - σ s₀ - (u : ℂ) * (α * ((-2 : ℝ) : ℂ))) -
        (τ (t₀ + v) - τ t₀ - (v : ℂ) * (α * (((2 * Δ : ℝ) : ℂ) * I))) := by
      dsimp only [H]; rw [hσ_t₀, hτ_t₀]; push_cast; ring
    rw [hsplit]
    calc ‖(σ (s₀ + u) - σ s₀ - (u : ℂ) * (α * ((-2 : ℝ) : ℂ))) -
            (τ (t₀ + v) - τ t₀ - (v : ℂ) * (α * (((2 * Δ : ℝ) : ℂ) * I)))‖
        ≤ (ε / 2) * |u| + (ε / 2) * |v| := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ ≤ (ε / 2) * max |u| |v| + (ε / 2) * max |u| |v| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = ε * max |u| |v| := by ring
  exact hbiper (hσ_cont.fst'.sub hτ_cont.snd')
    (fun s t => congrArg (· - τ t) (hσ_per s))
    (fun s t => congrArg (σ s - ·) (hτ_per t))
    hH_ne hα_ne (by norm_num) (by linarith) hlin

/-! ### Part 3D: Main theorem assembly (universe-polymorphic in `S : Type u`) -/

private lemma main_of_parts
    (hbiper : ∀ {H : ℝ × ℝ → ℂ}, Continuous H →
      (∀ s t, H (s + 1, t) = H (s, t)) → (∀ s t, H (s, t + 1) = H (s, t)) →
      ∀ {s₀ t₀ : ℝ},
        (∀ s t, (s, t) ∈ Ico s₀ (s₀ + 1) ×ˢ Ico t₀ (t₀ + 1) → (s, t) ≠ (s₀, t₀) → H (s, t) ≠ 0) →
      ∀ {α : ℂ}, α ≠ 0 → ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 →
        (∀ ε > 0, ∃ δ > 0, ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
          ‖H (s₀ + u, t₀ + v) - α * ((p * u : ℝ) + (q * v : ℝ) * I)‖ ≤ ε * max |u| |v|) →
        False)
    (hnobdd : ∀ {V : Set ℂ}, IsOpen V → Bornology.IsBounded V → ∀ {z₀ : ℂ}, z₀ ∈ V →
      ∀ {U' : Set ℂ}, IsOpen U' → frontier V ⊆ U' → z₀ ∉ U' →
        Nonempty (U' ≃ₜ Metric.ball (0 : ℂ) 1) → False)
    (hrmt : ∀ {W : Set ℂ}, IsOpen W → Bornology.IsBounded W → IsConnected W →
      IsPreconnected Wᶜ → ∀ {w₀ : ℂ}, w₀ ∈ W →
      ∃ (ψ f : ℂ → ℂ), DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
        DifferentiableOn ℂ f W ∧ MapsTo ψ (Metric.ball 0 1) W ∧
        MapsTo f W (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, f (ψ z) = z) ∧
        (∀ w ∈ W, ψ (f w) = w) ∧ ψ 0 = w₀ ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv ψ z ≠ 0))
    (S : Type u) [MetricSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (x : S)
    (hgeo : OMA.S_mo_235589.IsGeodesicMetric S)
    (hopen : ∀ r : ℝ, 0 < r → r < 1 →
      Nonempty (Metric.ball x r ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Nonempty (Metric.closedBall x r ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  -- 1. Embed ball x R into ℂ via homeomorphism Φ, with R = (r + 1) / 2 ∈ (r, 1)
  let R₀ : ℝ := (r + 1) / 2
  have hR₀_gt : r < R₀ := by dsimp [R₀]; linarith
  have hR₀_lt : R₀ < 1 := by dsimp [R₀]; linarith
  obtain ⟨eR⟩ := hopen R₀ (lt_trans hr0 hR₀_gt) hR₀_lt
  let Φ : Metric.ball x R₀ ≃ₜ ℂ := (eR.trans ballEucToBallC).trans ballCToUniv
  let subU : Set (Metric.ball x R₀) := {y | dist y.1 x < r}
  let subK : Set (Metric.ball x R₀) := {y | dist y.1 x ≤ r}
  let U : Set ℂ := Φ '' subU
  let K : Set ℂ := Φ '' subK
  let W : Set ℂ := interior K
  let xR : Metric.ball x R₀ := ⟨x, Metric.mem_ball_self (lt_trans hr0 hR₀_gt)⟩
  let w₀ : ℂ := Φ xR
  have hw₀U : w₀ ∈ U := ⟨xR, by simp [subU, xR, hr0], rfl⟩
  have hU_sub_K : U ⊆ K := Set.image_mono fun _ (hy : dist _ x < r) => show dist _ x ≤ r from hy.le
  have hUo : IsOpen U :=
    Φ.isOpenMap _ (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
  have hUW : U ⊆ W := interior_maximal hU_sub_K hUo
  have hw₀W : w₀ ∈ W := hUW hw₀U
  -- Homeomorphism closedBall x r ≃ₜ K and compactness of K
  have hcb_to_subK : Metric.closedBall x r ≃ₜ subK :=
    { toFun := fun y => ⟨⟨y.1, Metric.mem_ball.mpr (lt_of_le_of_lt y.2 hR₀_gt)⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk
        fun y : Metric.closedBall x r => Metric.mem_ball.mpr (lt_of_le_of_lt y.2 hR₀_gt)).subtype_mk
        fun y => y.2
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => y.2 }
  have hcb_to_K : Metric.closedBall x r ≃ₜ K :=
    hcb_to_subK.trans (Φ.image subK)
  have hcb_cp : IsCompact (Metric.closedBall x r) := Metric.isClosed_closedBall.isCompact
  have : CompactSpace (Metric.closedBall x r) := isCompact_iff_compactSpace.mp hcb_cp
  have hKcp : IsCompact K := by
    have : CompactSpace K := Homeomorph.compactSpace hcb_to_K
    simpa only [Subtype.range_coe] using isCompact_range (continuous_subtype_val (p := (· ∈ K)))
  have hWb : Bornology.IsBounded W := hKcp.isBounded.subset interior_subset
  -- Helper: open ball of radius s ∈ (0, R₀) transfers to Φ '' {y | dist y.1 x < s} ≃ₜ ball 0 1
  have hdisc_s : ∀ {s : ℝ}, 0 < s → s < R₀ →
      IsOpen (Φ '' {y : Metric.ball x R₀ | dist y.1 x < s}) ∧
      Nonempty (↥(Φ '' {y : Metric.ball x R₀ | dist y.1 x < s}) ≃ₜ Metric.ball (0 : ℂ) 1) := by
    intro s hs0 hsR
    refine ⟨Φ.isOpenMap _
      (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const), ?_⟩
    obtain ⟨es⟩ := hopen s hs0 (lt_trans hsR hR₀_lt)
    let emb : Metric.ball x s ≃ₜ {y : Metric.ball x R₀ | dist y.1 x < s} :=
      { toFun := fun y => ⟨⟨y.1, Metric.mem_ball.mpr (lt_trans y.2 hsR)⟩, y.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk
          fun y : Metric.ball x s => Metric.mem_ball.mpr (lt_trans y.2 hsR)).subtype_mk
          fun y => y.2
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => y.2 }
    exact ⟨((Φ.image _).symm.trans emb.symm).trans (es.trans ballEucToBallC)⟩
  -- 2. Geodesic density: closure U = K, closure W = K, IsConnected W
  have hclU : closure U = K := by
    refine Subset.antisymm (closure_minimal hU_sub_K hKcp.isClosed) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc0, hcd, hci⟩ := hgeo x y.1
    let d := dist x y.1
    have hd0 : 0 ≤ d := dist_nonneg
    have hdr : d ≤ r := by dsimp [d]; rw [dist_comm]; exact hy
    let sn : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * d
    have hsn_Icc : ∀ n, sn n ∈ Icc 0 d := fun n => by
      have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := sub_le_self _ (by positivity)
      exact ⟨mul_nonneg h1.le hd0, mul_le_of_le_one_left hd0 h2⟩
    have hcn_r : ∀ n, dist (c (sn n)) x < r := fun n => by
      have he := hci (sn n) (hsn_Icc n) 0 ⟨le_rfl, hd0⟩
      rw [hc0, sub_zero, abs_of_nonneg (hsn_Icc n).1] at he
      rw [he]
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · simp [sn, ← hd_eq, hr0]
      · calc sn n < 1 * d := mul_lt_mul_of_pos_right
              (sub_lt_self 1 (by positivity)) hd_pos
          _ = d := one_mul d
          _ ≤ r := hdr
    let yn : ℕ → Metric.ball x R₀ := fun n =>
      ⟨c (sn n), Metric.mem_ball.mpr (lt_trans (hcn_r n) hR₀_gt)⟩
    have hyn_tend : Tendsto yn atTop (𝓝 y) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (d / ε)
      refine ⟨N, fun n hn => ?_⟩
      have he := hci (sn n) (hsn_Icc n) d ⟨hd0, le_rfl⟩
      rw [hcd] at he
      rw [he, show sn n - d = -(d / ((n : ℝ) + 2)) by dsimp [sn]; ring, abs_neg,
        abs_of_nonneg (by positivity)]
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · simp [← hd_eq, hε]
      · rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp (lt_trans hN (show (N : ℝ) < (n : ℝ) + 2 by
          exact_mod_cast (by omega : N < n + 2)))
        nlinarith
    exact mem_closure_of_tendsto (Φ.continuous.tendsto y |>.comp hyn_tend)
      (Eventually.of_forall fun n => ⟨yn n, hcn_r n, rfl⟩)
  have hclW : closure W = K :=
    Subset.antisymm (closure_minimal interior_subset hKcp.isClosed)
      (hclU ▸ closure_mono hUW)
  have hU_conn : IsConnected U := by
    obtain ⟨_, ⟨eU⟩⟩ := hdisc_s hr0 hR₀_gt
    have : ConnectedSpace (Metric.ball (0 : ℂ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_ball one_pos)
    have : ConnectedSpace U := eU.symm.surjective.connectedSpace eU.symm.continuous
    exact isConnected_iff_connectedSpace.mpr this
  have hW_conn : IsConnected W :=
    ⟨⟨w₀, hw₀W⟩, hU_conn.isPreconnected.subset_closure hUW (hclU.symm ▸ interior_subset)⟩
  -- 3. Complement connectedness: IsConnected Kᶜ and IsPreconnected Wᶜ!
  obtain ⟨M₀, hM₀⟩ := hKcp.isBounded.subset_ball (0 : ℂ)
  let M : ℝ := max M₀ 1
  have hMp : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hKM : K ⊆ Metric.ball 0 M :=
    hM₀.trans (Metric.ball_subset_ball (le_max_left M₀ 1))
  have hKc_conn : IsConnected Kᶜ := by
    let pinf : ℂ := (M : ℂ)
    have hExt_sub : {z : ℂ | M ≤ ‖z‖} ⊆ Kᶜ := fun z hz hK =>
      not_lt_of_ge hz (mem_ball_zero_iff.mp (hKM hK))
    have hpinf_ext : pinf ∈ {z : ℂ | M ≤ ‖z‖} := by
      simp [pinf, abs_of_pos hMp]
    let E := connectedComponentIn Kᶜ pinf
    have hKco : IsOpen Kᶜ := hKcp.isClosed.isOpen_compl
    have hEo : IsOpen E := hKco.connectedComponentIn
    have hExt_E : {z : ℂ | M ≤ ‖z‖} ⊆ E := by
      intro z hz
      have hzn : 0 < ‖z‖ := lt_of_lt_of_le hMp hz
      let arc : ℝ → ℂ := fun t => (‖z‖ : ℂ) * Complex.exp (((t * z.arg : ℝ) : ℂ) * I)
      have harc_sub : arc '' Icc 0 1 ⊆ Kᶜ := by
        rintro _ ⟨t, _, rfl⟩
        refine hExt_sub ?_
        change M ≤ _; simp only [ arc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzn]
        exact hz
      let ray : ℝ → ℂ := fun t => (t : ℂ)
      have hray_sub : ray '' Icc M ‖z‖ ⊆ Kᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        refine hExt_sub ?_
        change M ≤ _; simp only [ ray, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hMp ht.1)]
        exact ht.1
      have h1 : ((‖z‖ : ℂ)) ∈ E :=
        IsPreconnected.subset_connectedComponentIn
          (isPreconnected_Icc.image ray (by fun_prop))
          (show pinf ∈ ray '' Icc M ‖z‖ from ⟨M, ⟨le_rfl, hz⟩, rfl⟩) hray_sub
          ⟨‖z‖, ⟨hz, le_rfl⟩, rfl⟩
      have heq_E : connectedComponentIn Kᶜ (‖z‖ : ℂ) = E := (connectedComponentIn_eq h1).symm
      rw [← heq_E]
      exact (isPreconnected_Icc.image arc (by fun_prop)).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [arc]⟩ harc_sub
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [arc, Complex.norm_mul_exp_arg_mul_I]⟩
    let V : Set ℂ := Kᶜ \ E
    have hVo : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzK, hzE⟩
      have hcz_open : IsOpen (connectedComponentIn Kᶜ z) := hKco.connectedComponentIn
      filter_upwards [hcz_open.mem_nhds (mem_connectedComponentIn hzK)] with u hu
      refine ⟨connectedComponentIn_subset Kᶜ z hu, fun huE => hzE ?_⟩
      have he1 : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ u :=
        connectedComponentIn_eq hu
      have he2 : E = connectedComponentIn Kᶜ u := connectedComponentIn_eq huE
      rw [he2, ← he1]
      exact mem_connectedComponentIn hzK
    have hVb : Bornology.IsBounded V :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := M)).subset fun z hz => by
        rw [mem_ball_zero_iff]
        by_contra hge
        exact hz.2 (hExt_E (not_lt.mp hge))
    have hVfr : frontier V ⊆ K := by
      intro z hz
      by_contra hzK
      by_cases hzE : z ∈ E
      · obtain ⟨ε, hε, Hε⟩ := Metric.isOpen_iff.mp hEo z hzE
        obtain ⟨u, huV, hud⟩ := Metric.mem_closure_iff.mp hz.1 ε hε
        exact huV.2 (Hε (Metric.mem_ball'.mpr hud))
      · exact (hVo.frontier_eq ▸ hz).2 ⟨hzK, hzE⟩
    have hV_empty : V = ∅ := by
      by_contra hne
      obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      let y₀ := Φ.symm z₀
      have hr_lt : r < dist y₀.1 x := by
        by_contra hle
        exact hz₀.1 ⟨y₀, not_lt.mp hle, Φ.apply_symm_apply z₀⟩
      have hlt_R : dist y₀.1 x < R₀ := Metric.mem_ball.mp y₀.2
      let r' : ℝ := (r + dist y₀.1 x) / 2
      have hr'0 : 0 < r' := by dsimp [r']; linarith
      have hr'R : r' < R₀ := by dsimp [r']; linarith
      let U' : Set ℂ := Φ '' {y : Metric.ball x R₀ | dist y.1 x < r'}
      obtain ⟨hU'o, hU'd⟩ := hdisc_s hr'0 hr'R
      have hKU' : K ⊆ U' := Set.image_mono fun y (hy : dist y.1 x ≤ r) =>
        show dist y.1 x < r' by dsimp [r']; linarith
      have hz₀_notU' : z₀ ∉ U' := by
        rintro ⟨y, (hy : dist y.1 x < r'), hyz⟩
        have hyeq : y = y₀ := Φ.symm_apply_apply y ▸ congrArg Φ.symm hyz
        subst hyeq; dsimp [r'] at hy; linarith
      exact hnobdd hVo hVb hz₀ hU'o (hVfr.trans hKU') hz₀_notU' hU'd
    have hKc_eq : Kᶜ = E := Subset.antisymm
      (fun z hz => by_contra fun hzE => Set.eq_empty_iff_forall_notMem.mp hV_empty z ⟨hz, hzE⟩)
      (connectedComponentIn_subset Kᶜ pinf)
    rw [hKc_eq]
    exact isConnected_connectedComponentIn_iff.mpr (hExt_sub hpinf_ext)
  have hWc_conn : IsConnected Wᶜ := by
    have heq : Wᶜ = closure Kᶜ := by rw [← closure_compl]
    rw [heq]; exact hKc_conn.closure
  -- 4. Riemann Mapping Theorem on W + Wolff-geodesic continuous extension to closedBall 0 1!
  obtain ⟨ψ, f, hψd, hfd, hψm, hfm, hfψ, hψf, hψ0, hψ_dne⟩ :=
    hrmt isOpen_interior hWb hW_conn hWc_conn.isPreconnected hw₀W
  have hWR : W ⊆ Metric.ball 0 M := interior_subset.trans hKM
  -- Key Wolff + geodesic oscillation lemma at every boundary point ζ ∈ sphere 0 1!
  have hosc : ∀ ε > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      ∃ ρ ∈ Ioo (0 : ℝ) ρ₀, ∃ p ∈ K \ W,
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z - ζ‖ < ρ → ‖ψ z - p‖ ≤ ε := by
    intro ε hε
    -- Uniform continuity of Φ on compact subK
    have hsubK_cp : IsCompact subK := by
      have : subK = Φ.symm '' K := by
        ext y; simp only [K, mem_image]
        exact ⟨fun hy => ⟨Φ y, ⟨y, hy, rfl⟩, Φ.symm_apply_apply y⟩,
          by rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy'⟩
      rw [this]; exact hKcp.image Φ.symm.continuous
    have hΦ_uc := Metric.uniformContinuousOn_iff.mp
      (hsubK_cp.uniformContinuousOn_of_continuous Φ.continuous.continuousOn) ε hε
    obtain ⟨σ₁, hσ₁, Hσ₁⟩ := hΦ_uc
    have hΦs_uc := Metric.uniformContinuousOn_iff.mp
      (hKcp.uniformContinuousOn_of_continuous Φ.symm.continuous.continuousOn)
      (σ₁ / 2) (half_pos hσ₁)
    obtain ⟨σ₂, hσ₂, Hσ₂⟩ := hΦs_uc
    -- Pick δ ∈ (0, 1/2) so √(5π M² / log(1/δ)) < σ₂
    let B : ℝ := 5 * Real.pi * M ^ 2 / (σ₂ / 2) ^ 2 + 2
    have hBp : 0 < B := by positivity
    let δ : ℝ := min (1 / 3) (Real.exp (-B))
    have hδ0 : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_lt : Real.sqrt (5 * Real.pi * M ^ 2 / Real.log (1 / δ)) < σ₂ := by
      have hlog_ge : B ≤ Real.log (1 / δ) := by
        rw [← Real.log_exp B]
        refine Real.log_le_log (Real.exp_pos B) ?_
        rw [le_div_iff₀ hδ0]
        calc Real.exp B * δ ≤ Real.exp B * Real.exp (-B) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos B).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlog_p : 0 < Real.log (1 / δ) := lt_of_lt_of_le hBp hlog_ge
      have hq_le : 5 * Real.pi * M ^ 2 / Real.log (1 / δ) ≤ (σ₂ / 2) ^ 2 := by
        rw [div_le_iff₀ hlog_p]
        have : 5 * Real.pi * M ^ 2 / (σ₂ / 2) ^ 2 < B := by dsimp [B]; linarith
        have := (div_lt_iff₀ (sq_pos_of_pos (half_pos hσ₂))).mp this
        nlinarith [sq_pos_of_pos (half_pos hσ₂)]
      calc Real.sqrt (5 * Real.pi * M ^ 2 / Real.log (1 / δ))
          ≤ Real.sqrt ((σ₂ / 2) ^ 2) := Real.sqrt_le_sqrt hq_le
        _ = σ₂ / 2 := Real.sqrt_sq (half_pos hσ₂).le
        _ < σ₂ := half_lt_self hσ₂
    refine ⟨δ, hδ0, fun ζ hζ => ?_⟩
    obtain ⟨ρ, hρ, p, hp, hcc⟩ := wolff_short_crosscut isOpen_interior hMp hWR
      hψd hfd hψm hfm hfψ (mem_sphere_zero_iff_norm.mp hζ) hδ0 hδ1
    rw [hclW] at hp
    have hρ0 : 0 < ρ := lt_trans (sq_pos_of_pos hδ0) hρ.1
    refine ⟨ρ, ⟨hρ0, hρ.2⟩, p, hp, ?_⟩
    -- First prove for z with ψ z ∈ U via a geodesic from x to (Φ.symm (ψ z)).1!
    let yp := Φ.symm p
    have hyp_K : yp ∈ subK := by
      obtain ⟨y', hy', rfl⟩ := hp.1; simpa [yp] using hy'
    have hyp_dist : dist yp.1 x = r := le_antisymm hyp_K (by
      by_contra hlt
      exact hp.2 (hUW ⟨yp, not_le.mp hlt, Φ.apply_symm_apply p⟩))
    have hfor_U : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z - ζ‖ < ρ → ψ z ∈ U → ‖ψ z - p‖ < ε := by
      intro z hz hzd hψU
      obtain ⟨y, hyU, hyψ⟩ := hψU
      have hyr : dist x y.1 < r := by rw [dist_comm]; exact hyU
      obtain ⟨c, hc0, hcd, hci⟩ := hgeo x y.1
      let d := dist x y.1
      have hd0 : 0 ≤ d := dist_nonneg
      have hc_in : ∀ s ∈ Icc 0 d, dist (c s) x < r := fun s hs => by
        have he := hci s hs 0 ⟨le_rfl, hd0⟩
        rw [hc0, sub_zero, abs_of_nonneg hs.1] at he
        linarith [hs.2]
      let cR : ℝ → Metric.ball x R₀ := fun s =>
        if hs : s ∈ Icc 0 d then ⟨c s, Metric.mem_ball.mpr (lt_trans (hc_in s hs) hR₀_gt)⟩ else xR
      have hcR_cont : ContinuousOn cR (Icc 0 d) := by
        intro s hs
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        refine ⟨η, hη, fun t ht htd => ?_⟩
        simp only [cR, dif_pos hs, dif_pos ht, Subtype.dist_eq, hci t ht s hs]
        simpa [Real.dist_eq] using htd
      let g : ℝ → ℝ := fun s => ‖f (Φ (cR s)) - ζ‖
      have hgc : ContinuousOn g (Icc 0 d) := by
        refine ContinuousOn.norm (ContinuousOn.sub ?_ continuousOn_const)
        exact hfd.continuousOn.comp (Φ.continuous.comp_continuousOn hcR_cont) fun s hs =>
          hUW ⟨cR s, show dist (cR s).1 x < r by dsimp [cR]; rw [dif_pos hs]; exact hc_in s hs, rfl⟩
      have hg0 : g 0 = 1 := by
        have hcR0 : cR 0 = xR := by
          have h0m : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd0⟩
          dsimp only [cR]; rw [dif_pos h0m]; exact Subtype.ext hc0
        have hfw₀ : f w₀ = 0 := by rw [← hψ0, hfψ 0 (Metric.mem_ball_self one_pos)]
        simp [g, hcR0, show Φ xR = w₀ from rfl, hfw₀, mem_sphere_zero_iff_norm.mp hζ]
      have hgd : g d = ‖z - ζ‖ := by
        have hcRd : cR d = y := by
          have hdm : d ∈ Icc 0 d := ⟨hd0, le_rfl⟩
          dsimp only [cR]; rw [dif_pos hdm]; exact Subtype.ext hcd
        have hfy : f (Φ y) = z := by rw [hyψ, hfψ z hz]
        simp [g, hcRd, hfy]
      have hρ_lt1 : ρ < 1 := lt_trans hρ.2 (lt_trans hδ1 (by norm_num))
      have hρ_mem : ρ ∈ Icc (g d) (g 0) := ⟨hgd.symm ▸ hzd.le, hg0.symm ▸ hρ_lt1.le⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hd0 hgc hρ_mem
      let zs : ℂ := f (Φ (cR s))
      have hΦs_W : Φ (cR s) ∈ W :=
        hUW ⟨cR s, show dist (cR s).1 x < r by dsimp [cR]; rw [dif_pos hs]; exact hc_in s hs, rfl⟩
      have hzs_ball : zs ∈ Metric.ball (0 : ℂ) 1 := hfm hΦs_W
      have hψzs : ψ zs = Φ (cR s) := hψf _ hΦs_W
      have hclose_p : ‖Φ (cR s) - p‖ < σ₂ :=
        lt_of_le_of_lt (by rw [← hψzs]; exact hcc zs hzs_ball hgs) hη_lt
      have hcRs_K : cR s ∈ subK := show dist (cR s).1 x ≤ r by
        dsimp [cR]; rw [dif_pos hs]; exact (hc_in s hs).le
      have hd_sp : dist (cR s).1 yp.1 < σ₁ / 2 := by
        have hd := Hσ₂ (Φ (cR s)) ⟨cR s, hcRs_K, rfl⟩ p hp.1 (by rwa [dist_eq_norm])
        rw [Φ.symm_apply_apply] at hd
        exact hd
      have hcs_eq : (cR s).1 = c s := by dsimp only [cR]; rw [dif_pos hs]
      rw [hcs_eq] at hd_sp
      have hds : dist (c s) x = s := by
        simpa [hc0, abs_of_nonneg hs.1] using hci s hs 0 ⟨le_rfl, hd0⟩
      have hdsy : dist (c s) y.1 = d - s := by
        have h := hci s hs d ⟨hd0, le_rfl⟩
        rw [hcd, abs_of_nonpos (by linarith [hs.2])] at h; linarith
      have hr_le : r ≤ s + dist (c s) yp.1 := by
        calc r = dist yp.1 x := hyp_dist.symm
          _ ≤ dist (c s) yp.1 + dist (c s) x := by
              rw [dist_comm (c s) yp.1]; exact dist_triangle _ _ _
          _ = s + dist (c s) yp.1 := by rw [hds]; ring
      have hdy_p : dist y yp < σ₁ := by
        change dist y.1 yp.1 < σ₁
        calc dist y.1 yp.1 ≤ dist (c s) y.1 + dist (c s) yp.1 := by
              rw [dist_comm (c s) y.1]; exact dist_triangle _ _ _
          _ = (d - s) + dist (c s) yp.1 := by rw [hdsy]
          _ < σ₁ / 2 + σ₁ / 2 := by linarith
          _ = σ₁ := add_halves σ₁
      have hΦ_close := Hσ₁ y (show dist y.1 x ≤ r from le_of_lt hyU) yp hyp_K hdy_p
      rw [hyψ, show Φ yp = p from Φ.apply_symm_apply p, dist_eq_norm] at hΦ_close
      exact hΦ_close
    -- Extend from U to all z ∈ ball 0 1 ∩ ball ζ ρ by density of U in W!
    intro z hz hzd
    by_contra hgt; push Not at hgt
    let η := ‖ψ z - p‖ - ε
    have hη : 0 < η := sub_pos.mpr hgt
    have hopen_pre : IsOpen (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ ρ) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hfc_at : ContinuousAt f (ψ z) :=
      hfd.continuousOn.continuousAt (isOpen_interior.mem_nhds (hψm hz))
    have hmem_pre : f (ψ z) ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ ρ :=
      ⟨by rwa [hfψ z hz], by rw [hfψ z hz]; exact mem_ball_iff_norm.mpr hzd⟩
    obtain ⟨τ₁, hτ₁, Hτ₁⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (hfc_at.tendsto (hopen_pre.mem_nhds hmem_pre))
        (isOpen_interior.mem_nhds (hψm hz)))
    have hψz_cl : ψ z ∈ closure U := hclU.symm ▸ interior_subset (hψm hz)
    obtain ⟨u, huU, hud⟩ := Metric.mem_closure_iff.mp hψz_cl (min τ₁ η) (lt_min hτ₁ hη)
    obtain ⟨⟨hfu1, hfuρ⟩, hfuW⟩ :=
      Hτ₁ (by rw [dist_comm]; exact lt_of_lt_of_le hud (min_le_left _ _))
    have hψfu : ψ (f u) = u := hψf u hfuW
    have hup : ‖u - p‖ < ε := by
      rw [← hψfu]
      exact hfor_U (f u) hfu1 (mem_ball_iff_norm.mp hfuρ) (by rwa [hψfu])
    have hzu : ‖ψ z - u‖ < η := by
      have h1 : dist (ψ z) u < η := lt_of_lt_of_le hud (min_le_right _ _)
      rwa [dist_eq_norm] at h1
    have htri : ‖ψ z - p‖ ≤ ‖ψ z - u‖ + ‖u - p‖ := by
      simpa using norm_add_le (ψ z - u) (u - p)
    linarith
  -- 5. Build radial limit extension ψb : closedBall 0 1 → K and prove ContinuousOn + BijOn!
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_in : ∀ n, rn n ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨by rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n],
     sub_lt_self 1 (by positivity)⟩
  have hrn_tend : Tendsto rn atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using this
    simpa [rn] using tendsto_const_nhds.sub h0
  have hrad_conv : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      ∃ q ∈ K \ W, Tendsto (fun n => ψ ((rn n : ℂ) * ζ)) atTop (𝓝 q) := by
    intro ζ hζ
    have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hcau : CauchySeq (fun n => ψ ((rn n : ℂ) * ζ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨_, _, hζosc⟩ := hosc (ε / 3) (by positivity)
      obtain ⟨ρ, hρ, p, _, hp_bd⟩ := hζosc ζ hζ
      have hev : ∀ᶠ n in atTop, ‖((rn n : ℂ) * ζ) - ζ‖ < ρ := by
        filter_upwards [hrn_tend.eventually (Ioo_mem_nhds (by linarith [hρ.1] : 1 - ρ < 1)
          (by linarith [hρ.1] : 1 < 1 + ρ))] with n hn
        rw [show (rn n : ℂ) * ζ - ζ = ((rn n - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
          norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith [(hrn_in n).2])]
        linarith [hn.1]
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨N, fun a ha b hb => ?_⟩
      have hball : ∀ k, (rn k : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := fun k => by
        rw [mem_ball_zero_iff, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hrn_in k).1]
        exact (hrn_in k).2
      have h1 := hp_bd _ (hball a) (hN a ha)
      have h2 := hp_bd _ (hball b) (hN b hb)
      rw [dist_eq_norm]
      calc ‖ψ ((rn a : ℂ) * ζ) - ψ ((rn b : ℂ) * ζ)‖
          ≤ ‖ψ ((rn a : ℂ) * ζ) - p‖ + ‖ψ ((rn b : ℂ) * ζ) - p‖ := by
            simpa using norm_sub_le (ψ ((rn a : ℂ) * ζ) - p) (ψ ((rn b : ℂ) * ζ) - p)
        _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
        _ < ε := by linarith
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcau
    have hball : ∀ k, (rn k : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := fun k => by
      rw [mem_ball_zero_iff, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hrn_in k).1]
      exact (hrn_in k).2
    have hqK : q ∈ K := hKcp.isClosed.mem_of_tendsto hq
      (Eventually.of_forall fun k => interior_subset (hψm (hball k)))
    have hqW : q ∉ W := fun hm => by
      have hft : Tendsto (fun k => f (ψ ((rn k : ℂ) * ζ))) atTop (𝓝 (f q)) :=
        (hfd.continuousOn.continuousAt (isOpen_interior.mem_nhds hm)).tendsto.comp hq
      have hfeq : (fun k => f (ψ ((rn k : ℂ) * ζ))) = fun k => (rn k : ℂ) * ζ :=
        funext fun k => hfψ _ (hball k)
      rw [hfeq] at hft
      have hrt : Tendsto (fun k => (rn k : ℂ) * ζ) atTop (𝓝 ζ) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hrn_tend).mul_const ζ
      have heq : f q = ζ := tendsto_nhds_unique hft hrt
      have hlt : ‖f q‖ < 1 := mem_ball_zero_iff.mp (hfm hm)
      rw [heq, hζn] at hlt; exact lt_irrefl 1 hlt
    exact ⟨q, ⟨hqK, hqW⟩, hq⟩
  let ψb : ℂ → ℂ := fun z =>
    if z ∈ Metric.ball (0 : ℂ) 1 then ψ z
    else if hz : z ∈ Metric.sphere (0 : ℂ) 1 then (hrad_conv z hz).choose
    else w₀
  have hψb_ball_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψb z = ψ z := fun z hz => if_pos hz
  have hψb_sph_spec : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      ψb ζ ∈ K \ W ∧ Tendsto (fun n => ψ ((rn n : ℂ) * ζ)) atTop (𝓝 (ψb ζ)) := fun ζ hζ => by
    have hnb : ζ ∉ Metric.ball (0 : ℂ) 1 := by
      simp [mem_sphere_zero_iff_norm.mp hζ]
    simp only [ψb, if_neg hnb, dif_pos hζ]
    exact (hrad_conv ζ hζ).choose_spec
  have hψb_diff : DifferentiableOn ℂ ψb (Metric.ball 0 1) :=
    hψd.congr hψb_ball_eq
  have hψb_cont : ContinuousOn ψb (Metric.closedBall 0 1) := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      exact ((hψb_diff.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hzb))).continuousWithinAt
    · have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨_, _, hζosc⟩ := hosc (ε / 3) (by positivity)
      obtain ⟨ρ, hρ, p, _, hp_bd⟩ := hζosc z hzs
      have hclose_all : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖u - z‖ < ρ → ‖ψb u - p‖ ≤ ε / 3 := by
        intro u hu hud
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hult | hueq
        · have hub : u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hult
          rw [hψb_ball_eq u hub]; exact hp_bd u hub hud
        · have hus : u ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hueq
          have ht := (hψb_sph_spec u hus).2
          have hrt : Tendsto (fun n => (rn n : ℂ) * u) atTop (𝓝 u) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hrn_tend).mul_const u
          refine le_of_tendsto ((ht.sub tendsto_const_nhds).norm) ?_
          filter_upwards [hrt.eventually (Metric.ball_mem_nhds z hρ.1 |> fun _ =>
            isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hud))] with n hn
          have hnb : (rn n : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, hueq, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hrn_in n).1]
            exact (hrn_in n).2
          exact hp_bd _ hnb (mem_ball_iff_norm.mp hn)
      have hzp := hclose_all z hz (by simp [hρ.1])
      refine ⟨ρ, hρ.1, fun u hu hud => ?_⟩
      have hup := hclose_all u hu (by rwa [← dist_eq_norm])
      rw [dist_eq_norm]
      calc ‖ψb u - ψb z‖ ≤ ‖ψb u - p‖ + ‖ψb z - p‖ := by
            simpa using norm_sub_le (ψb u - p) (ψb z - p)
        _ ≤ ε / 3 + ε / 3 := add_le_add hup hzp
        _ < ε := by linarith
  have hψb_maps : MapsTo ψb (Metric.closedBall 0 1) K := fun z hz => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      rw [hψb_ball_eq z hzb]; exact interior_subset (hψm hzb)
    · exact (hψb_sph_spec z (mem_sphere_zero_iff_norm.mpr heq)).1.1
  have hψb_surj : SurjOn ψb (Metric.closedBall 0 1) K := by
    have himg_closed : IsClosed (ψb '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hψb_cont).isClosed
    have hW_sub : W ⊆ ψb '' Metric.closedBall 0 1 := fun w hw =>
      ⟨f w, Metric.ball_subset_closedBall (hfm hw), by rw [hψb_ball_eq _ (hfm hw), hψf w hw]⟩
    rw [← hclW]
    exact closure_minimal hW_sub himg_closed
  have hψb_inj : InjOn ψb (Metric.closedBall 0 1) :=
    boundary_injOn hbiper hKcp hKc_conn hψb_diff hψb_cont
      (fun z hz => by rw [hψb_ball_eq z hz]; exact hψm hz)
      (fun ζ hζ => (hψb_sph_spec ζ hζ).1)
      (fun z hz => by rw [hψb_ball_eq z hz]; exact hfψ z hz)
      (fun z hz => by
        have hd : deriv ψb z = deriv ψ z := Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hψb_ball_eq)
        rw [hd]; exact hψ_dne z hz)
  -- 6. Continuous bijection from compact closedBall (0 : ℂ) 1 to Hausdorff K is a homeomorphism!
  let g_bij : Metric.closedBall (0 : ℂ) 1 → K := fun z => ⟨ψb z.1, hψb_maps z.2⟩
  have hg_cont : Continuous g_bij :=
    (continuousOn_iff_continuous_domRestrict.mp hψb_cont).subtype_mk fun z => hψb_maps z.2
  have hg_bij : Function.Bijective g_bij :=
    ⟨fun z₁ z₂ he => Subtype.ext (hψb_inj z₁.2 z₂.2 (congrArg Subtype.val he)),
     fun w => by obtain ⟨z, hz, hzw⟩ := hψb_surj w.2; exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let e_cb_K : Metric.closedBall (0 : ℂ) 1 ≃ₜ K :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_bij hg_bij) hg_cont
  exact ⟨(hcb_to_K.trans e_cb_K.symm).trans closedBallCToEuc⟩

end

end Mo235589Proof

/-- Every closed ball of radius `r ∈ (0, 1)` around `x` on a compact geodesic surface whose open
balls of radius `< 1` around `x` are homeomorphic to the open plane disc is homeomorphic to the
closed plane disc. -/
theorem OMA.solution : type_of% @OMA.S_mo_235589.main :=
  fun S _ _ _ x hgeo hopen r hr0 hr1 =>
    Mo235589Proof.main_of_parts
      (@Mo235589Proof.biperiodic_single_zero_false)
      (@Mo235589Proof.no_bounded_open_frontier_in_disc)
      (@Mo235589Proof.riemann_mapping_bounded)
      S x hgeo hopen r hr0 hr1
