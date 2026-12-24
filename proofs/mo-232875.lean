import OMAStatements.S_mo_232875
import Mathlib

open Filter OMA.S_mo_232875

private lemma deriv2_log_quad (σ a x : ℝ) (hpos : 0 < a + σ * x ^ 2) :
    deriv (deriv (fun s => Real.log (a + σ * s ^ 2))) x =
    2 * σ * (a - σ * x ^ 2) / (a + σ * x ^ 2) ^ 2 := by
  have hd1 : ∀ s : ℝ, 0 < a + σ * s ^ 2 →
      deriv (fun u => Real.log (a + σ * u ^ 2)) s = 2 * σ * s / (a + σ * s ^ 2) := by
    intro s hs
    have hq : HasDerivAt (fun u : ℝ => a + σ * u ^ 2) (2 * σ * s) s :=
      ((((hasDerivAt_id' s).pow 2).const_mul σ).const_add a).congr_deriv (by ring)
    exact (hq.log hs.ne').deriv
  have hopen : IsOpen {s : ℝ | 0 < a + σ * s ^ 2} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_pow 2)))
  have hev : deriv (fun u => Real.log (a + σ * u ^ 2)) =ᶠ[nhds x]
      fun s => 2 * σ * s / (a + σ * s ^ 2) :=
    Filter.eventually_of_mem (hopen.mem_nhds hpos) fun s hs => hd1 s hs
  have hnum : HasDerivAt (fun s : ℝ => 2 * σ * s) (2 * σ) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * σ)
  have hden : HasDerivAt (fun s : ℝ => a + σ * s ^ 2) (2 * σ * x) x :=
    ((((hasDerivAt_id' x).pow 2).const_mul σ).const_add a).congr_deriv (by ring)
  rw [(hnum.div hden hpos.ne' |>.congr_of_eventuallyEq hev).deriv]
  field_simp [hpos.ne']; ring

private lemma lap2_log_one_add (σ : ℝ) (p : ℝ × ℝ) (hpos : 0 < 1 + σ * (p.1 ^ 2 + p.2 ^ 2)) :
    lap2 (fun q => Real.log (1 + σ * (q.1 ^ 2 + q.2 ^ 2))) p =
    4 * σ / (1 + σ * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
  have hx : deriv (deriv (fun x => Real.log ((1 + σ * p.2 ^ 2) + σ * x ^ 2))) p.1 =
      2 * σ * ((1 + σ * p.2 ^ 2) - σ * p.1 ^ 2) / (1 + σ * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
    have hp : 0 < (1 + σ * p.2 ^ 2) + σ * p.1 ^ 2 := by linarith
    simpa [show (1 + σ * p.2 ^ 2) + σ * p.1 ^ 2 = 1 + σ * (p.1 ^ 2 + p.2 ^ 2) by ring] using
      deriv2_log_quad σ (1 + σ * p.2 ^ 2) p.1 hp
  have hy : deriv (deriv (fun y => Real.log ((1 + σ * p.1 ^ 2) + σ * y ^ 2))) p.2 =
      2 * σ * ((1 + σ * p.1 ^ 2) - σ * p.2 ^ 2) / (1 + σ * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
    have hp : 0 < (1 + σ * p.1 ^ 2) + σ * p.2 ^ 2 := by linarith
    simpa [show (1 + σ * p.1 ^ 2) + σ * p.2 ^ 2 = 1 + σ * (p.1 ^ 2 + p.2 ^ 2) by ring] using
      deriv2_log_quad σ (1 + σ * p.1 ^ 2) p.2 hp
  rw [lap2,
    show (fun x => Real.log (1 + σ * (x ^ 2 + p.2 ^ 2))) = fun x => Real.log ((1 + σ * p.2 ^ 2) + σ * x ^ 2) by
      ext x; ring_nf,
    show (fun y => Real.log (1 + σ * (p.1 ^ 2 + y ^ 2))) = fun y => Real.log ((1 + σ * p.1 ^ 2) + σ * y ^ 2) by
      ext y; ring_nf,
    hx, hy]
  field_simp [hpos.ne']; ring

private lemma lap2_const (c : ℝ) (p : ℝ × ℝ) : lap2 (fun _ => c) p = 0 := by
  simp [lap2, deriv_const]

private lemma lap2_add_const (f : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    lap2 (fun q => c + f q) p = lap2 f p := by
  simp only [lap2]
  have hx : deriv (fun x => c + f (x, p.2)) = deriv (fun x => f (x, p.2)) := by
    ext x; exact deriv_const_add c
  have hy : deriv (fun y => c + f (p.1, y)) = deriv (fun y => f (p.1, y)) := by
    ext y; exact deriv_const_add c
  rw [hx, hy]

private lemma lap2_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lap2 (fun q => c * f q) p = c * lap2 f p := by
  simp only [lap2]
  have hx : deriv (fun x => c * f (x, p.2)) = fun x => c * deriv (fun u => f (u, p.2)) x := by
    ext x; exact deriv_const_mul_field c
  have hy : deriv (fun y => c * f (p.1, y)) = fun y => c * deriv (fun u => f (p.1, u)) y := by
    ext y; exact deriv_const_mul_field c
  rw [hx, hy, deriv_const_mul_field c, deriv_const_mul_field c]; ring

private lemma ric1D_scale {a : ℝ} {g : ℝ × ℝ → ℝ} (p : ℝ × ℝ)
    (ha : 0 < a) (hg : ∀ q, 0 < g q) :
    ric1D (fun q => a * g q) p = ric1D g p := by
  simp only [ric1D]
  have hfun : (fun q => Real.log (a * g q)) = fun q => Real.log a + Real.log (g q) := by
    ext q; exact Real.log_mul ha.ne' (hg q).ne'
  rw [hfun, lap2_add_const]

theorem OMA.solution : type_of% @OMA.S_mo_232875.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Cohomology class evolution ODE
    intro V _ _ α β α0 K hα hα0
    refine ⟨?_, ?_⟩
    · intro t
      let φ : ℝ → V := fun u => Real.exp u • (α u - K)
      have hφ : ∀ u : ℝ, HasDerivAt φ 0 u := by
        intro u
        have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp u) u := Real.hasDerivAt_exp u
        have h2 : HasDerivAt (fun s => α s - K) (K - α u) u := (hα u).sub_const K
        have hm := h1.smul h2
        exact hm.congr_deriv (by simp only [sub_eq_add_neg, smul_add, smul_neg]; abel)
      have heq : φ t = φ 0 := is_const_of_deriv_eq_zero (fun u => (hφ u).differentiableAt)
        (fun u => (hφ u).deriv) t 0
      simp only [φ, Real.exp_zero, one_smul, hα0] at heq
      have hmul := congrArg (fun v : V => Real.exp (-t) • v) heq
      simp only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hmul
      calc α t = (α t - K) + K := by abel
        _ = Real.exp (-t) • (α0 - K) + K := by rw [hmul]
        _ = Real.exp (-t) • α0 + (1 - Real.exp (-t)) • K := by
          rw [smul_sub, sub_smul, one_smul]; abel
    · intro hβ t
      have he1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have he2 : HasDerivAt (fun u : ℝ => Real.exp u - 1) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).sub_const 1
      have hcomp : HasDerivAt (fun u => β (Real.exp u - 1)) (Real.exp t • K) t :=
        (hβ (Real.exp t - 1)).scomp t he2
      exact (he1.smul hcomp).congr_deriv (by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, neg_smul, ← sub_eq_add_neg])
  · -- (2) Kähler-Einstein constant-curvature flow
    intro μ f0 t
    have hkd : HasDerivAt (keScale μ f0) (-μ - keScale μ f0 t) t := by
      simp only [keScale]
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      exact ((he.mul_const f0).sub (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul μ)).congr_deriv (by ring)
    refine ⟨hkd, by simp [keScale], ?_, ?_, by simp [keScale], ?_, ?_⟩
    · intro hf0 ht
      have hpos : 0 < keScale (-1) f0 t := by
        simp only [keScale]
        have he1 : 0 < Real.exp (-t) := Real.exp_pos _
        have he2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      have hdiff : |keScale (-1) f0 t - 1| = Real.exp (-t) * |f0 - 1| := by
        rw [show keScale (-1) f0 t - 1 = Real.exp (-t) * (f0 - 1) by simp [keScale]; ring,
          abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ⟨hpos, hdiff⟩
    · have ht : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hfun : keScale (-1) f0 = fun s => Real.exp (-s) * f0 + (1 - Real.exp (-s)) := by
        ext s; simp only [keScale]; ring
      rw [hfun]; simpa using (ht.mul_const f0).add (tendsto_const_nhds.sub ht)
    · have ht : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hfun : keScale 0 f0 = fun s => Real.exp (-s) * f0 := by ext s; simp [keScale]
      rw [hfun]; simpa using ht.mul_const f0
    · intro hf0
      have hp1 : 0 < 1 + f0 := by linarith
      refine ⟨by simp [keScale, Real.exp_neg, Real.exp_log hp1]; field_simp [hp1.ne']; ring, ?_⟩
      intro _ hlt
      simp only [keScale]
      have : Real.exp t < 1 + f0 := by rwa [← Real.exp_log hp1, Real.exp_lt_exp]
      have he : (1 + f0)⁻¹ < Real.exp (-t) := by
        rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos t) this
      have : 1 < Real.exp (-t) * (1 + f0) := by
        have := mul_lt_mul_of_pos_right he hp1
        rwa [inv_mul_cancel₀ hp1.ne'] at this
      linarith
  · -- (3) Exact 1D Kähler-Ricci flow solutions
    intro a c t g p
    have hric_H : p.1 ^ 2 + p.2 ^ 2 < 1 → ric1D poincareG p = -poincareG p := by
      intro hd
      have hpos : 0 < 1 - (p.1 ^ 2 + p.2 ^ 2) := by linarith
      have hev : (fun q : ℝ × ℝ => Real.log (poincareG q)) =ᶠ[nhds p]
          fun q => Real.log 2 + (-2 : ℝ) * Real.log (1 + (-1 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
        have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} :=
          isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        exact Filter.eventually_of_mem (hopen.mem_nhds hd) fun q hq => by
          have hpq : 0 < 1 - (q.1 ^ 2 + q.2 ^ 2) := by change q.1 ^ 2 + q.2 ^ 2 < 1 at hq; linarith
          simp only [poincareG]
          rw [Real.log_div (by norm_num) (pow_ne_zero 2 hpq.ne'), Real.log_pow]
          ring_nf
      have hlx : deriv (deriv (fun x => Real.log (poincareG (x, p.2)))) p.1 =
          deriv (deriv (fun x => Real.log 2 + (-2 : ℝ) * Real.log (1 + (-1 : ℝ) * (x ^ 2 + p.2 ^ 2)))) p.1 := by
        have hopen : IsOpen {x : ℝ | x ^ 2 + p.2 ^ 2 < 1} :=
          isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const
        have hev2 : deriv (fun x => Real.log (poincareG (x, p.2))) =ᶠ[nhds p.1]
            deriv (fun x => Real.log 2 + (-2 : ℝ) * Real.log (1 + (-1 : ℝ) * (x ^ 2 + p.2 ^ 2))) :=
          Filter.eventually_of_mem (hopen.mem_nhds hd) fun x hx =>
            Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hopen.mem_nhds hx) fun u hu => by
              have hpu : 0 < 1 - (u ^ 2 + p.2 ^ 2) := by change u ^ 2 + p.2 ^ 2 < 1 at hu; linarith
              simp only [poincareG]
              rw [Real.log_div (by norm_num) (pow_ne_zero 2 hpu.ne'), Real.log_pow]; ring_nf)
        exact hev2.deriv_eq
      have hly : deriv (deriv (fun y => Real.log (poincareG (p.1, y)))) p.2 =
          deriv (deriv (fun y => Real.log 2 + (-2 : ℝ) * Real.log (1 + (-1 : ℝ) * (p.1 ^ 2 + y ^ 2)))) p.2 := by
        have hopen : IsOpen {y : ℝ | p.1 ^ 2 + y ^ 2 < 1} :=
          isOpen_lt (continuous_const.add (continuous_pow 2)) continuous_const
        have hev2 : deriv (fun y => Real.log (poincareG (p.1, y))) =ᶠ[nhds p.2]
            deriv (fun y => Real.log 2 + (-2 : ℝ) * Real.log (1 + (-1 : ℝ) * (p.1 ^ 2 + y ^ 2))) :=
          Filter.eventually_of_mem (hopen.mem_nhds hd) fun y hy =>
            Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hopen.mem_nhds hy) fun u hu => by
              have hpu : 0 < 1 - (p.1 ^ 2 + u ^ 2) := by change p.1 ^ 2 + u ^ 2 < 1 at hu; linarith
              simp only [poincareG]
              rw [Real.log_div (by norm_num) (pow_ne_zero 2 hpu.ne'), Real.log_pow]; ring_nf)
        exact hev2.deriv_eq
      rw [ric1D, lap2, hlx, hly]
      change -(1 / 4 : ℝ) * lap2 (fun q => Real.log 2 + (-2 : ℝ) * Real.log (1 + (-1 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))) p = _
      rw [lap2_add_const, lap2_const_mul, lap2_log_one_add (-1) p (by linarith)]
      have hpos2 : 0 < (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := sq_pos_of_pos hpos
      rw [show 1 + -1 * (p.1 ^ 2 + p.2 ^ 2) = 1 - (p.1 ^ 2 + p.2 ^ 2) by ring, poincareG]
      field_simp [hpos.ne']
    have hric_FS : ric1D fsG1 p = fsG1 p := by
      have hpos : 0 < 1 + (p.1 ^ 2 + p.2 ^ 2) := by positivity
      have hfun : (fun q : ℝ × ℝ => Real.log (fsG1 q)) =
          fun q => Real.log 2 + (-2 : ℝ) * Real.log (1 + (1 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
        ext q; simp only [fsG1]
        have hpq : 0 < 1 + (q.1 ^ 2 + q.2 ^ 2) := by positivity
        rw [Real.log_div (by norm_num) (pow_ne_zero 2 hpq.ne'), Real.log_pow]; ring_nf
      rw [ric1D, hfun, lap2_add_const, lap2_const_mul, lap2_log_one_add 1 p (by linarith)]
      simp only [fsG1, one_mul]; field_simp [hpos.ne']
    refine ⟨fun ha _ hg => ric1D_scale p ha hg, fun hd => ⟨hric_H hd, by rw [hric_H hd]; ring⟩,
      hric_FS, ?_, ?_⟩
    · intro hc hlt
      have hfpos : 0 < keScale 1 c t := by
        simp only [keScale]
        have hp1 : 0 < 1 + c := by linarith
        have : Real.exp t < 1 + c := by rwa [← Real.exp_log hp1, Real.exp_lt_exp]
        have he : (1 + c)⁻¹ < Real.exp (-t) := by
          rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos t) this
        have := mul_lt_mul_of_pos_right he hp1
        rw [inv_mul_cancel₀ hp1.ne'] at this; linarith
      have hd : HasDerivAt (keScale 1 c) (-1 - keScale 1 c t) t := by
        simp only [keScale]
        have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id' t).neg.exp
        exact ((he.mul_const c).sub (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul 1)).congr_deriv (by ring)
      rw [(hd.mul_const (fsG1 p)).deriv, ric1D_scale p hfpos (fun q => by unfold fsG1; positivity), hric_FS]
      ring
    · intro hc
      have he : HasDerivAt (fun s : ℝ => c * Real.exp (-s)) (-(c * Real.exp (-t))) t :=
        (((hasDerivAt_id' t).neg.exp).const_mul c).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
      rw [he.deriv, ric1D, lap2_const]; ring
  · -- (4) 1D parabolic Monge-Ampère reduction
    intro ghat phi Ω t p hΩ hg hgC2 hΩC2 hpC2 hdghat hdlap hghat hphi hcomm
    have hderiv2_sub : ∀ (f₁ f₂ : ℝ → ℝ) (x : ℝ), ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
        deriv (deriv (fun s => f₁ s - f₂ s)) x = deriv (deriv f₁) x - deriv (deriv f₂) x := by
      intro f₁ f₂ x h1 h2
      have hd1 : deriv (fun s => f₁ s - f₂ s) = fun s => deriv f₁ s - deriv f₂ s := by
        ext s; exact deriv_sub ((h1.differentiable (by norm_num)).differentiableAt)
          ((h2.differentiable (by norm_num)).differentiableAt)
      rw [hd1]
      exact deriv_sub
        (h1.differentiable_deriv_two.differentiableAt)
        (h2.differentiable_deriv_two.differentiableAt)
    have hlap_sub : ∀ (f₁ f₂ : ℝ × ℝ → ℝ), ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
        lap2 (fun q => f₁ q - f₂ q) p = lap2 f₁ p - lap2 f₂ p := by
      intro f₁ f₂ h1 h2
      have h1x : ContDiff ℝ 2 (fun x : ℝ => f₁ (x, p.2)) := h1.comp (contDiff_id.prodMk contDiff_const)
      have h2x : ContDiff ℝ 2 (fun x : ℝ => f₂ (x, p.2)) := h2.comp (contDiff_id.prodMk contDiff_const)
      have h1y : ContDiff ℝ 2 (fun y : ℝ => f₁ (p.1, y)) := h1.comp (contDiff_const.prodMk contDiff_id)
      have h2y : ContDiff ℝ 2 (fun y : ℝ => f₂ (p.1, y)) := h2.comp (contDiff_const.prodMk contDiff_id)
      simp only [lap2, hderiv2_sub _ _ p.1 h1x h2x, hderiv2_sub _ _ p.2 h1y h2y]; ring
    have hloggC2 : ContDiff ℝ 2 (fun q => Real.log (ghat t q + (1 / 4 : ℝ) * lap2 (phi t) q)) :=
      hgC2.log fun q => (hg q).ne'
    have hlogΩC2 : ContDiff ℝ 2 (fun q => Real.log (Ω q)) :=
      hΩC2.log fun q => (hΩ q).ne'
    have hdt_add : deriv (fun u => ghat u p + (1 / 4 : ℝ) * lap2 (phi u) p) t =
        deriv (fun u => ghat u p) t + (1 / 4 : ℝ) * deriv (fun u => lap2 (phi u) p) t := by
      exact (hdghat.hasDerivAt.add (hdlap.hasDerivAt.const_mul (1 / 4 : ℝ))).deriv
    have hphi_eq : (fun q => deriv (fun u => phi u q) t) =
        fun q => (Real.log (ghat t q + (1 / 4 : ℝ) * lap2 (phi t) q) - Real.log (Ω q)) - phi t q := by
      ext q; rw [(hphi q).deriv, Real.log_div (hg q).ne' (hΩ q).ne']
    rw [hdt_add, hghat, hcomm, hphi_eq, hlap_sub _ _ (hloggC2.sub hlogΩC2) hpC2,
      hlap_sub _ _ hloggC2 hlogΩC2, ric1D, ric1D]
    ring
  · -- (5) Parabolic maximum principle barrier
    intro u a b T ν c M u0 hab hT hν hc hreg hcont hu0 hbd t ht x hx
    set B : ℝ → ℝ := fun s => Real.exp (-c * s) * u0 + (1 - Real.exp (-c * s)) * (M / c)
    have hB_ode : ∀ s : ℝ, HasDerivAt B (M - c * B s) s := by
      intro s
      have he : HasDerivAt (fun r : ℝ => Real.exp (-c * r)) (-c * Real.exp (-c * s)) s :=
        (((hasDerivAt_id' s).const_mul (-c)).exp).congr_deriv (by ring)
      exact ((he.mul_const u0).add (((hasDerivAt_const s (1 : ℝ)).sub he).mul_const (M / c))).congr_deriv (by
        simp only [B]; field_simp [hc.ne']; ring)
    have hstep : ∀ ε : ℝ, 0 < ε → u t x - B t - ε * (1 + t) ≤ 0 := by
      intro ε hε
      by_contra hpos; push Not at hpos
      let v : ℝ × ℝ → ℝ := fun q => u q.1 q.2 - B q.1 - ε * (1 + q.1)
      have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) T ×ˢ Set.Icc a b) := by
        refine (hcont.sub ?_).sub ?_
        · exact (continuous_iff_continuousAt.mpr fun q : ℝ × ℝ =>
            ((hB_ode q.1).continuousAt.comp continuous_fst.continuousAt)).continuousOn
        · exact (by fun_prop : Continuous fun q : ℝ × ℝ => ε * (1 + q.1)).continuousOn
      have hK_ne : (Set.Icc (0 : ℝ) T ×ˢ Set.Icc a b).Nonempty := ⟨(t, x), ht, hx⟩
      obtain ⟨⟨t0, x0⟩, ⟨ht0, hx0⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hv_cont
      have hv_pos : 0 < v (t0, x0) := lt_of_lt_of_le hpos (hmax (a := (t, x)) ⟨ht, hx⟩)
      have ht0_pos : 0 < t0 := by
        by_contra h0; have heq : t0 = 0 := le_antisymm (le_of_not_gt h0) ht0.1
        subst heq; simp only [v, B, mul_zero, Real.exp_zero, one_mul, sub_self, zero_mul, add_zero] at hv_pos
        linarith [hu0 x0 hx0]
      have hx0_a : a < x0 := by
        by_contra h0; have heq : x0 = a := le_antisymm (le_of_not_gt h0) hx0.1
        subst heq; simp only [v] at hv_pos
        linarith [(hbd t0 ht0).1, mul_pos hε (by linarith : 0 < 1 + t0)]
      have hx0_b : x0 < b := by
        by_contra h0; have heq : x0 = b := le_antisymm hx0.2 (le_of_not_gt h0)
        subst heq; simp only [v] at hv_pos
        linarith [(hbd t0 ht0).2, mul_pos hε (by linarith : 0 < 1 + t0)]
      have hdt_ge : 0 ≤ deriv (fun s => v (s, x0)) t0 := by
        by_cases hlt : t0 < T
        · have hloc : IsLocalMax (fun s => v (s, x0)) t0 := by
            filter_upwards [Icc_mem_nhds ht0_pos hlt] with s hs
            exact hmax ⟨hs, hx0⟩
          exact le_of_eq hloc.deriv_eq_zero.symm
        · have heq : t0 = T := le_antisymm ht0.2 (le_of_not_gt hlt)
          subst heq
          have hd_v : HasDerivAt (fun s => v (s, x0))
              (deriv (fun s => u s x0) t0 - (M - c * B t0) - ε) t0 := by
            have hu_d := (hreg t0 ht0 x0 hx0).1.hasDerivAt
            exact (hu_d.sub (hB_ode t0)).sub (((hasDerivAt_id' t0).const_add 1).const_mul ε |>.congr_deriv (by ring))
          have hslope : Tendsto (fun s : ℝ => (v (s, x0) - v (t0, x0)) / (s - t0))
              (nhdsWithin t0 (Set.Iio t0)) (nhds (deriv (fun s => v (s, x0)) t0)) := by
            have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hd_v.hasDerivWithinAt (s := Set.Iio t0))
            rw [show Set.Iio t0 \ {t0} = Set.Iio t0 by ext s; simp [ne_of_lt]] at h1
            rw [hd_v.deriv]
            exact h1.congr fun s => slope_def_field (fun r => v (r, x0)) t0 s
          refine ge_of_tendsto hslope ?_
          filter_upwards [Ioo_mem_nhdsLT ht0_pos] with s hs
          have hle : v (s, x0) ≤ v (t0, x0) := hmax (a := (s, x0)) ⟨⟨hs.1.le, hs.2.le⟩, hx0⟩
          exact div_nonneg_of_nonpos (by linarith) (by linarith [hs.2])
      have hdt_eq : deriv (fun s => v (s, x0)) t0 =
          deriv (fun s => u s x0) t0 - (M - c * B t0) - ε := by
        have hd_v : HasDerivAt (fun s => v (s, x0))
            (deriv (fun s => u s x0) t0 - (M - c * B t0) - ε) t0 :=
          ((hreg t0 ht0 x0 hx0).1.hasDerivAt.sub (hB_ode t0)).sub
            (((hasDerivAt_id' t0).const_add 1).const_mul ε |>.congr_deriv (by ring))
        exact hd_v.deriv
      have hdxx_le : deriv (deriv (fun y => u t0 y)) x0 ≤ 0 := by
        have hloc : IsLocalMax (fun y => u t0 y) x0 := by
          filter_upwards [Icc_mem_nhds hx0_a hx0_b] with y hy
          have hmy := hmax (a := (t0, y)) ⟨ht0, hy⟩
          change v (t0, y) ≤ v (t0, x0) at hmy
          simp only [v] at hmy; linarith
        have hC2 := (hreg t0 ht0 x0 hx0).2.1
        by_contra hgt; push Not at hgt
        have hdx0 : deriv (fun y => u t0 y) x0 = 0 := hloc.deriv_eq_zero
        have hd1 : ∀ y, DifferentiableAt ℝ (fun z => u t0 z) y :=
          fun y => (hC2.differentiable (by norm_num)).differentiableAt
        have hd2 : HasDerivAt (deriv (fun z => u t0 z)) (deriv (deriv (fun z => u t0 z)) x0) x0 :=
          hC2.differentiable_deriv_two.differentiableAt.hasDerivAt
        have hpos_slope : ∀ᶠ y in nhdsWithin x0 (Set.Ioi x0), 0 < deriv (fun z => u t0 z) y := by
          have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hd2.hasDerivWithinAt (s := Set.Ioi x0))
          rw [show Set.Ioi x0 \ {x0} = Set.Ioi x0 by ext s; simp [ne_of_gt]] at hsl
          have hmem : ∀ᶠ y in nhdsWithin x0 (Set.Ioi x0), 0 < slope (deriv (fun z => u t0 z)) x0 y :=
            hsl.eventually (Ioi_mem_nhds hgt)
          filter_upwards [hmem, self_mem_nhdsWithin] with y hy hygt
          rw [slope_def_field, hdx0, sub_zero, div_pos_iff_of_pos_right (by linarith [Set.mem_Ioi.mp hygt])] at hy
          exact hy
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hpos_slope
        set y1 := x0 + min (δ / 2) ((b - x0) / 2)
        have hy1_gt : x0 < y1 := by
          simp only [y1]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx0_b))]
        have hy1_le : y1 ≤ b := by
          simp only [y1]; linarith [min_le_right (δ / 2) ((b - x0) / 2)]
        have hstrict : StrictMonoOn (fun y => u t0 y) (Set.Icc x0 y1) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc x0 y1)
            hC2.continuous.continuousOn fun y hy => ?_
          rw [interior_Icc] at hy
          have hdist : dist y x0 < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
            have : y1 - x0 ≤ δ / 2 := by simp only [y1]; linarith [min_le_left (δ / 2) ((b - x0) / 2)]
            linarith [hy.2]
          exact hsub ⟨hdist, hy.1⟩
        have hlt_u := hstrict ⟨le_rfl, hy1_gt.le⟩ ⟨hy1_gt.le, le_rfl⟩ hy1_gt
        have hmax_y1 := hmax (a := (t0, y1)) ⟨ht0, ⟨by linarith, hy1_le⟩⟩
        change v (t0, y1) ≤ v (t0, x0) at hmax_y1
        simp only [v] at hmax_y1; linarith
      have hpde := (hreg t0 ht0 x0 hx0).2.2
      change 0 < u t0 x0 - B t0 - ε * (1 + t0) at hv_pos
      have hνd : ν * deriv (deriv (fun y => u t0 y)) x0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν hdxx_le
      have hcu : c * B t0 < c * u t0 x0 := mul_lt_mul_of_pos_left (by linarith [mul_pos hε (by linarith : 0 < 1 + t0)]) hc
      linarith
    have hlim : Tendsto (fun ε : ℝ => u t x - B t - ε * (1 + t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (u t x - B t)) := by
      have hc : Continuous (fun ε : ℝ => u t x - B t - ε * (1 + t)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε)
    linarith
  · -- (6) Scalar curvature Cauchy-Schwarz & ODE barriers
    intro n lam R T
    have hcs : (∑ i : Fin (n + 1), lam i) ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ ∑ i : Fin (n + 1), lam i ^ 2 := by
      have hnn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hnn]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at this
      linarith
    refine ⟨hcs, ?_⟩
    intro hT hC1 hode
    have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · intro hR0 t ht
      have hcomp : ∀ ε : ℝ, 0 < ε → -(n + 1 : ℝ) - ε ≤ R t := by
        intro ε hε
        by_contra hlt; push Not at hlt
        let A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) T | R s ≤ -(n + 1 : ℝ) - ε}
        have hA_ne : A.Nonempty := ⟨t, ht, hlt.le⟩
        have hA_closed : IsClosed A :=
          isClosed_Icc.inter (isClosed_le hC1.continuous continuous_const)
        have hA_bdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
        set s0 := sInf A
        have hs0_mem : s0 ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
        have hs0_pos : 0 < s0 := by
          by_contra h0; have : s0 = 0 := le_antisymm (le_of_not_gt h0) hs0_mem.1.1
          rw [this] at hs0_mem; linarith [hs0_mem.2]
        have hRs0_eq : R s0 = -(n + 1 : ℝ) - ε := by
          refine le_antisymm hs0_mem.2 ?_
          by_contra hstrict; push Not at hstrict
          have hev : ∀ᶠ s in nhds s0, R s < -(n + 1 : ℝ) - ε :=
            (isOpen_lt hC1.continuous continuous_const).mem_nhds hstrict
          obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev
          set s1 := s0 - min (δ / 2) (s0 / 2)
          have hs1_lt : s1 < s0 := by simp only [s1]; linarith [lt_min (half_pos hδ) (half_pos hs0_pos)]
          have hs1_nn : 0 ≤ s1 := by simp only [s1]; linarith [min_le_right (δ / 2) (s0 / 2)]
          have hs1_mem : s1 ∈ A := ⟨⟨hs1_nn, le_trans hs1_lt.le hs0_mem.1.2⟩,
            (hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; simp only [s1]; linarith [min_le_left (δ / 2) (s0 / 2)])).le⟩
          exact not_lt_of_ge (csInf_le hA_bdd hs1_mem) hs1_lt
        have hd_pos : 0 < deriv R s0 := by
          have ho := hode s0 hs0_mem.1
          have hval : R s0 ^ 2 / ((n + 1 : ℕ) : ℝ) + R s0 =
              ε * ((n + 1 : ℝ) + ε) / ((n + 1 : ℝ)) := by
            rw [hRs0_eq, Nat.cast_add, Nat.cast_one]; field_simp [hden_pos.ne']; ring
          have hvp : 0 < ε * ((n + 1 : ℝ) + ε) / (n + 1 : ℝ) := by positivity
          linarith
        have hhd : HasDerivAt R (deriv R s0) s0 :=
          (hC1.differentiable (by norm_num)).differentiableAt.hasDerivAt
        have hsl : Tendsto (fun s : ℝ => (R s - R s0) / (s - s0))
            (nhdsWithin s0 (Set.Iio s0)) (nhds (deriv R s0)) := by
          have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hhd.hasDerivWithinAt (s := Set.Iio s0))
          have hset : Set.Iio s0 \ {s0} = Set.Iio s0 := by ext s; simp [ne_of_lt]
          rw [hset] at h1
          exact h1.congr fun s => slope_def_field R s0 s
        have hev_p : ∀ᶠ s in nhdsWithin s0 (Set.Iio s0), 0 < (R s - R s0) / (s - s0) :=
          hsl.eventually (Ioi_mem_nhds hd_pos)
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev_p
        set s1 := s0 - min (δ / 2) (s0 / 2)
        have hs1_lt : s1 < s0 := by simp only [s1]; linarith [lt_min (half_pos hδ) (half_pos hs0_pos)]
        have hs1_nn : 0 ≤ s1 := by simp only [s1]; linarith [min_le_right (δ / 2) (s0 / 2)]
        have hq_pos := hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; simp only [s1]; linarith [min_le_left (δ / 2) (s0 / 2)], hs1_lt⟩
        have hR_lt : R s1 < R s0 := by
          have := mul_neg_of_pos_of_neg hq_pos (sub_neg.mpr hs1_lt)
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs1_lt.ne)] at this; linarith
        have hs1_mem : s1 ∈ A := ⟨⟨hs1_nn, le_trans hs1_lt.le hs0_mem.1.2⟩, by linarith [hs0_mem.2]⟩
        exact not_lt_of_ge (csInf_le hA_bdd hs1_mem) hs1_lt
      have hlim : Tendsto (fun ε : ℝ => -(n + 1 : ℝ) - ε) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-(n + 1 : ℝ))) := by
        have hc : Continuous (fun ε : ℝ => -(n + 1 : ℝ) - ε) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hcomp ε hε)
    · intro hR0 t ht
      let g : ℝ → ℝ := fun s => R s * Real.exp (-s)
      have hgd : ∀ s : ℝ, HasDerivAt g ((deriv R s - R s) * Real.exp (-s)) s := fun s => by
        have h1 : HasDerivAt R (deriv R s) s :=
          (hC1.differentiable (by norm_num)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_id' s).neg.exp
        exact (h1.mul h2).congr_deriv (by ring)
      have hgn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ deriv g s := by
        intro s hs; rw [(hgd s).deriv]
        refine mul_nonneg ?_ (Real.exp_pos _).le
        have := hode s hs
        have hsq : 0 ≤ R s ^ 2 / ((n + 1 : ℕ) : ℝ) := div_nonneg (sq_nonneg _) hden_pos.le
        linarith
      have hle : g 0 ≤ g t :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
          (continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt).continuousOn
          (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
          (fun s hs => hgn s (interior_subset hs))
          ⟨le_rfl, hT⟩ ht ht.1
      simp only [g, neg_zero, Real.exp_zero, mul_one] at hle
      have := mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
