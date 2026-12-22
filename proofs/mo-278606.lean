import OMAStatements.S_mo_278606

namespace OMA.Aux_mo278606
open Complex Filter Topology Set

noncomputable def z (u v : ℝ) : ℂ := (u:ℂ) + (v:ℂ) * I

lemma z_re (u v : ℝ) : (z u v).re = u := by simp [z]
lemma z_im (u v : ℝ) : (z u v).im = v := by simp [z]

lemma hasDerivAt_u {G : ℂ → ℂ} {u v : ℝ} (hG : DifferentiableAt ℂ G (z u v)) :
    HasDerivAt (fun t : ℝ => G (z t v)) (deriv G (z u v)) u := by
  have h2 : HasDerivAt (fun w : ℂ => w + (v:ℂ) * I) 1 (u:ℂ) := (hasDerivAt_id _).add_const _
  have h4 : HasDerivAt G (deriv G (z u v)) ((fun w : ℂ => w + (v:ℂ) * I) (u:ℂ)) := hG.hasDerivAt
  have h5 : HasDerivAt (fun w : ℂ => G (w + (v:ℂ) * I)) (deriv G (z u v) * 1) (u:ℂ) := h4.comp (u:ℂ) h2
  have h6 := h5.comp_ofReal
  simpa [z] using h6

lemma hasDerivAt_v {G : ℂ → ℂ} {u v : ℝ} (hG : DifferentiableAt ℂ G (z u v)) :
    HasDerivAt (fun t : ℝ => G (z u t)) (deriv G (z u v) * I) v := by
  have h2 : HasDerivAt (fun w : ℂ => (u:ℂ) + w * I) I (v:ℂ) := by
    simpa using ((hasDerivAt_id (v:ℂ)).mul_const I).const_add (u:ℂ)
  have h4 : HasDerivAt G (deriv G (z u v)) ((fun w : ℂ => (u:ℂ) + w * I) (v:ℂ)) := hG.hasDerivAt
  have h5 : HasDerivAt (fun w : ℂ => G ((u:ℂ) + w * I)) (deriv G (z u v) * I) (v:ℂ) := h4.comp (v:ℂ) h2
  have h6 := h5.comp_ofReal
  simpa [z] using h6

lemma hre {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x := by
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  first | exact h2 | (convert h2 using 1) | simpa [Function.comp_def] using h2

lemma him {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x := by
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  first | exact h2 | (convert h2 using 1) | simpa [Function.comp_def] using h2

lemma Lzero {g g1 : ℝ → ℝ} {c x0 : ℝ} (hg0 : ∀ᶠ t in 𝓝 x0, g t = 0)
    (hg : ∀ᶠ t in 𝓝 x0, HasDerivAt g (g1 t) t) (hg1 : HasDerivAt g1 c x0) :
    g1 x0 = 0 ∧ c = 0 := by
  have h1 : ∀ᶠ t in 𝓝 x0, g1 t = 0 := by
    filter_upwards [hg, hg0.eventually_nhds] with t ht h0
    have : HasDerivAt g 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h0
    exact ht.unique this
  have h2 : g1 x0 = 0 := h1.self_of_nhds
  refine ⟨h2, ?_⟩
  have : HasDerivAt g1 0 x0 := (hasDerivAt_const x0 (0:ℝ)).congr_of_eventuallyEq h1
  exact hg1.unique this

lemma alg (β0 b2 s c a b d1 d2 e1 e2 : ℝ) (hs : 0 < s)
    (hb : b ≠ 0) 
    (h1 : β0 * a = s * b) (h2 : β0 * d1 = s * d2)
    (h3 : β0 * (-d2) - (c * b + s * d1) = 0)
    (h5 : β0 * (-e1) - ((-s * b + c * d1) + (c * d1 + s * (-e2))) = 0)
    (h6 : b2 * a + (0 * d1 + (0 * d1 + β0 * e1)) - s * e2 = 0) :
    (b2 + β0) * (s ^ 2 + β0 ^ 2) + 2 * β0 * c ^ 2 = 0 := by
  have hd1 : (s ^ 2 + β0 ^ 2) * d1 = - s * c * b := by
    linear_combination (-s) * h3 + β0 * h2
  have hsum : b2 * a + s * b - 2 * c * d1 = 0 := by linear_combination h5 + h6
  have hX : (s * b) * ((b2 + β0) * (s ^ 2 + β0 ^ 2) + 2 * β0 * c ^ 2) = 0 := by
    linear_combination (β0 * (s ^ 2 + β0 ^ 2)) * hsum - ((s ^ 2 + β0 ^ 2) * b2) * h1 + (2 * β0 * c) * hd1
  rcases mul_eq_zero.1 hX with h | h
  · exact absurd h (mul_ne_zero hs.ne' hb)
  · exact h

lemma key (F : ℂ → ℂ) (β : ℝ → ℝ) (u0 v0 : ℝ) (hv0 : 0 < v0) (hv1 : v0 < Real.pi / 2)
    (hF : AnalyticAt ℂ F (z u0 v0)) (hnz : F (z u0 v0) ≠ 0)
    (hR : ∀ᶠ q in 𝓝 (z u0 v0), β q.re * (F q).re = Real.sin q.im * (F q).im)
    (hβ : β u0 ≠ 0) (hmax : ∀ᶠ u in 𝓝 u0, β u ^ 2 ≤ β u0 ^ 2) : False := by
  have hs0 : 0 < Real.sin v0 := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hp1 := hR.self_of_nhds
  simp only [z_re, z_im] at hp1
  have hA0 : (F (z u0 v0)).re ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp1
    have him0 : (F (z u0 v0)).im = 0 := by
      rcases mul_eq_zero.1 hp1.symm with h | h
      · exact absurd h hs0.ne'
      · exact h
    exact hnz (Complex.ext h0 him0)
  have e1 : ∀ᶠ w in 𝓝 (z u0 v0), AnalyticAt ℂ F w := hF.eventually_analyticAt
  have e2 : ∀ᶠ w in 𝓝 (z u0 v0), AnalyticAt ℂ (deriv F) w := hF.deriv.eventually_analyticAt
  have e4 : ∀ᶠ w in 𝓝 (z u0 v0), (F w).re ≠ 0 :=
    (Complex.continuous_re.continuousAt.comp hF.continuousAt).eventually_ne hA0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e4.and hR)))
  have hd : ∀ u v : ℝ, |u - u0| < ε / 2 → |v - v0| < ε / 2 → dist (z u v) (z u0 v0) < ε := by
    intro u v hu hv
    rw [Complex.dist_eq]
    have : z u v - z u0 v0 = ⟨u - u0, v - v0⟩ := by apply Complex.ext <;> simp [z]
    rw [this]
    calc ‖(⟨u - u0, v - v0⟩ : ℂ)‖ ≤ |u - u0| + |v - v0| := Complex.norm_le_abs_re_add_abs_im _
      _ < ε := by linarith
  have hρpos : 0 < ε / 2 := by positivity
  have G : ∀ u v : ℝ, |u - u0| < ε / 2 → |v - v0| < ε / 2 →
      AnalyticAt ℂ F (z u v) ∧ AnalyticAt ℂ (deriv F) (z u v) ∧ (F (z u v)).re ≠ 0 ∧
      β u * (F (z u v)).re = Real.sin v * (F (z u v)).im := by
    intro u v hu hv
    obtain ⟨a1, a2, a4, a5⟩ := hball (hd u v hu hv)
    exact ⟨a1, a2, a4, by simpa [z_re, z_im] using a5⟩
  have h0ρ : ∀ x : ℝ, |x - x| < ε / 2 := fun x => by simpa using hρpos
  have hFd : ∀ u v : ℝ, |u - u0| < ε / 2 → |v - v0| < ε / 2 → DifferentiableAt ℂ F (z u v) :=
    fun u v hu hv => (G u v hu hv).1.differentiableAt
  have hDd : ∀ u v : ℝ, |u - u0| < ε / 2 → |v - v0| < ε / 2 →
      DifferentiableAt ℂ (deriv F) (z u v) :=
    fun u v hu hv => (G u v hu hv).2.1.differentiableAt
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ → ℝ,
      K = fun u => Real.sin v0 * (F (z u v0)).im / (F (z u v0)).re := ⟨_, rfl⟩
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ → ℝ,
      K1 = fun u => Real.sin v0 * ((deriv F (z u v0)).im * (F (z u v0)).re
        - (F (z u v0)).im * (deriv F (z u v0)).re) / (F (z u v0)).re ^ 2 := ⟨_, rfl⟩
  have hKd : ∀ u : ℝ, |u - u0| < ε / 2 → HasDerivAt K (K1 u) u := by
    intro u hu
    have hA := hre (hasDerivAt_u (hFd u v0 hu (h0ρ v0)))
    have hB := him (hasDerivAt_u (hFd u v0 hu (h0ρ v0)))
    have hne := (G u v0 hu (h0ρ v0)).2.2.1
    have := (hB.const_mul (Real.sin v0)).div hA hne
    rw [hKdef, hK1def]
    refine this.congr_deriv ?_
    first | (beta_reduce; ring) | ring
  have hKβ : ∀ u : ℝ, |u - u0| < ε / 2 → β u = K u := by
    intro u hu
    obtain ⟨-, -, hne, hrel⟩ := G u v0 hu (h0ρ v0)
    rw [hKdef]
    show β u = Real.sin v0 * (F (z u v0)).im / (F (z u v0)).re
    rw [eq_div_iff hne]; exact hrel
  have hnb : ∀ᶠ u in 𝓝 u0, |u - u0| < ε / 2 := by
    have : Metric.ball u0 (ε / 2) ∈ 𝓝 u0 := Metric.ball_mem_nhds _ hρpos
    filter_upwards [this] with u hu
    simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hKu0 : K u0 = β u0 := (hKβ u0 (h0ρ u0)).symm
  have hlm : IsLocalMax (fun u => K u * K u) u0 := by
    filter_upwards [hmax, hnb] with u h1 h2
    show K u * K u ≤ K u0 * K u0
    rw [← hKβ u h2, hKu0]; nlinarith [h1]
  have hK10 : K1 u0 = 0 := by
    have hd2 := (hKd u0 (h0ρ u0)).mul (hKd u0 (h0ρ u0))
    have h3 := hlm.hasDerivAt_eq_zero hd2
    have hKne : K u0 ≠ 0 := by rw [hKu0]; exact hβ
    exact (mul_eq_zero.1 (by linarith : K u0 * K1 u0 = 0)).resolve_left hKne
  have hK1diff : DifferentiableAt ℝ K1 u0 := by
    have hFu := hFd u0 v0 (h0ρ u0) (h0ρ v0)
    have hDu := hDd u0 v0 (h0ρ u0) (h0ρ v0)
    have hA := hre (hasDerivAt_u hFu)
    have hB := him (hasDerivAt_u hFu)
    have hC := hre (hasDerivAt_u hDu)
    have hD := him (hasDerivAt_u hDu)
    have hne := (G u0 v0 (h0ρ u0) (h0ρ v0)).2.2.1
    have hP := (hD.mul hA).sub (hB.mul hC)
    have hQ := (hP.const_mul (Real.sin v0)).div (hA.pow 2) (pow_ne_zero 2 hne)
    rw [hK1def]
    exact hQ.differentiableAt
  obtain ⟨b2, hb2⟩ : ∃ b2, HasDerivAt K1 b2 u0 := ⟨_, hK1diff.hasDerivAt⟩
  have Eq : ∀ v : ℝ, |v - v0| < ε / 2 →
      (β u0 * (F (z u0 v)).re = Real.sin v * (F (z u0 v)).im) ∧
      (β u0 * (deriv F (z u0 v)).re = Real.sin v * (deriv F (z u0 v)).im) ∧
      (β u0 * (-(deriv F (z u0 v)).im)
        - (Real.cos v * (F (z u0 v)).im + Real.sin v * (deriv F (z u0 v)).re) = 0) ∧
      (β u0 * (-(deriv (deriv F) (z u0 v)).re)
        - ((-Real.sin v * (F (z u0 v)).im + Real.cos v * (deriv F (z u0 v)).re)
          + (Real.cos v * (deriv F (z u0 v)).re + Real.sin v * (-(deriv (deriv F) (z u0 v)).im))) = 0) ∧
      (b2 * (F (z u0 v)).re + (0 * (deriv F (z u0 v)).re
        + (0 * (deriv F (z u0 v)).re + β u0 * (deriv (deriv F) (z u0 v)).re))
        - Real.sin v * (deriv (deriv F) (z u0 v)).im = 0) := by
    intro v hv
    have hu0 := h0ρ u0
    have hFv : DifferentiableAt ℂ F (z u0 v) := hFd u0 v hu0 hv
    have hDv : DifferentiableAt ℂ (deriv F) (z u0 v) := hDd u0 v hu0 hv
    have h1 := (G u0 v hu0 hv).2.2.2
    -- u-direction
    have hg0 : ∀ᶠ u in 𝓝 u0, K u * (F (z u v)).re - Real.sin v * (F (z u v)).im = 0 := by
      filter_upwards [hnb] with u hu
      rw [← hKβ u hu]
      have := (G u v hu hv).2.2.2
      linarith
    have hg : ∀ᶠ u in 𝓝 u0, HasDerivAt (fun u => K u * (F (z u v)).re - Real.sin v * (F (z u v)).im)
        (K1 u * (F (z u v)).re + K u * (deriv F (z u v)).re - Real.sin v * (deriv F (z u v)).im) u := by
      filter_upwards [hnb] with u hu
      have hFr := hre (hasDerivAt_u (hFd u v hu hv))
      have hFi := him (hasDerivAt_u (hFd u v hu hv))
      exact ((hKd u hu).mul hFr).sub (hFi.const_mul (Real.sin v))
    have hg1 := ((hb2.mul (hre (hasDerivAt_u hFv))).add
      ((hKd u0 hu0).mul (hre (hasDerivAt_u hDv)))).sub
      ((him (hasDerivAt_u hDv)).const_mul (Real.sin v))
    have hu := Lzero (g := fun u => K u * (F (z u v)).re - Real.sin v * (F (z u v)).im)
      (g1 := fun u => K1 u * (F (z u v)).re + K u * (deriv F (z u v)).re - Real.sin v * (deriv F (z u v)).im)
      hg0 hg hg1
    have hu1 : K1 u0 * (F (z u0 v)).re + K u0 * (deriv F (z u0 v)).re - Real.sin v * (deriv F (z u0 v)).im = 0 := hu.1
    rw [hK10, hKu0] at hu1
    have hu2 := hu.2
    rw [hK10, hKu0] at hu2
    -- v-direction
    have hnv : ∀ᶠ v' in 𝓝 v, |v' - v0| < ε / 2 := by
      have hopen : IsOpen {x : ℝ | |x - v0| < ε / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      exact hopen.mem_nhds hv
    have hg0' : ∀ᶠ v' in 𝓝 v, β u0 * (F (z u0 v')).re - Real.sin v' * (F (z u0 v')).im = 0 := by
      filter_upwards [hnv] with v' hv'
      have := (G u0 v' hu0 hv').2.2.2
      linarith
    have hg' : ∀ᶠ v' in 𝓝 v, HasDerivAt
        (fun v' => β u0 * (F (z u0 v')).re - Real.sin v' * (F (z u0 v')).im)
        (β u0 * (deriv F (z u0 v') * I).re
          - (Real.cos v' * (F (z u0 v')).im + Real.sin v' * (deriv F (z u0 v') * I).im)) v' := by
      filter_upwards [hnv] with v' hv'
      have hFr := hre (hasDerivAt_v (hFd u0 v' hu0 hv'))
      have hFi := him (hasDerivAt_v (hFd u0 v' hu0 hv'))
      exact (hFr.const_mul (β u0)).sub ((Real.hasDerivAt_sin v').mul hFi)
    have hg1' := ((hre ((hasDerivAt_v hDv).mul_const I)).const_mul (β u0)).sub
      (((Real.hasDerivAt_cos v).mul (him (hasDerivAt_v hFv))).add
        ((Real.hasDerivAt_sin v).mul (him ((hasDerivAt_v hDv).mul_const I))))
    have hv2 := Lzero (g := fun v' => β u0 * (F (z u0 v')).re - Real.sin v' * (F (z u0 v')).im)
      (g1 := fun v' => β u0 * (deriv F (z u0 v') * I).re
          - (Real.cos v' * (F (z u0 v')).im + Real.sin v' * (deriv F (z u0 v') * I).im))
      hg0' hg' hg1'
    have hv3 := hv2.1
    have hv4 := hv2.2
    simp only [Complex.mul_I_re, Complex.mul_I_im, neg_neg] at hv3 hv4
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
  have hnezb : ∀ v : ℝ, |v - v0| < ε / 2 → (F (z u0 v)).im ≠ 0 := by
    intro v hv hb
    have h1 := (Eq v hv).1
    have hne := (G u0 v (h0ρ u0) hv).2.2.1
    rw [hb, mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hβ h
    · exact hne h
  have hX : ∀ v : ℝ, |v - v0| < ε / 2 → 0 < Real.sin v →
      (b2 + β u0) * (Real.sin v ^ 2 + β u0 ^ 2) + 2 * β u0 * (1 - Real.sin v ^ 2) = 0 := by
    intro v hv hs
    obtain ⟨e1', e2', e3', e5', e6'⟩ := Eq v hv
    have := alg (β u0) b2 (Real.sin v) (Real.cos v) _ _ _ _ _ _ hs (hnezb v hv) e1' e2' e3' e5' e6'
    rw [Real.cos_sq'] at this
    exact this
  have hδpos : 0 < min (ε / 4) ((Real.pi / 2 - v0) / 2) := lt_min (by positivity) (by linarith)
  have hδ1 : min (ε / 4) ((Real.pi / 2 - v0) / 2) ≤ ε / 4 := min_le_left _ _
  have hδ2 : min (ε / 4) ((Real.pi / 2 - v0) / 2) ≤ (Real.pi / 2 - v0) / 2 := min_le_right _ _
  set δ := min (ε / 4) ((Real.pi / 2 - v0) / 2)
  have hs1 : Real.sin v0 < Real.sin (v0 + δ) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (v0 + δ) := by linarith
  have E1 := hX v0 (h0ρ v0) hs0
  have E2 := hX (v0 + δ) (by rw [add_sub_cancel_left, abs_of_pos hδpos]; linarith) hs2
  have hsq : Real.sin v0 ^ 2 - Real.sin (v0 + δ) ^ 2 ≠ 0 := by
    have := pow_lt_pow_left₀ hs1 hs0.le (two_ne_zero)
    linarith
  have hbb : b2 = β u0 := by
    have : (b2 - β u0) * (Real.sin v0 ^ 2 - Real.sin (v0 + δ) ^ 2) = 0 := by
      linear_combination E1 - E2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hsq
  rw [hbb] at E1
  have : β u0 * (β u0 ^ 2 + 1) = 0 := by nlinarith [E1]
  rcases mul_eq_zero.1 this with h | h
  · exact hβ h
  · nlinarith [sq_nonneg (β u0)]

open OMA.S_mo_278606 in
lemma geom (T : Profile) (S : SphereMap T) (hM : MatchesSections T S) : False := by
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ → ℝ, β = fun u => T.height u / T.radius u := ⟨_, rfl⟩
  have hβc : Continuous β := by
    rw [hβdef]
    exact T.height_continuous.div T.radius_continuous (fun u => (T.radius_pos u).ne')
  have hβp : Function.Periodic β T.period := by
    intro x
    rw [hβdef]
    show T.height (x + T.period) / T.radius (x + T.period) = T.height x / T.radius x
    rw [T.height_periodic x, T.radius_periodic x]
  obtain ⟨u1, -, hu1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 T.period_pos.le)
    (hβc.pow 2).continuousOn
  have hmax : ∀ u, β u ^ 2 ≤ β u1 ^ 2 := by
    intro u
    obtain ⟨y, hy, hyu⟩ := hβp.exists_mem_Ico₀ T.period_pos u
    rw [hyu]
    exact isMaxOn_iff.1 hu1 y (Ico_subset_Icc_self hy)
  have hβ1 : β u1 ≠ 0 := by
    obtain ⟨u2, hu2⟩ := T.height_nonzero
    intro h0
    have h2 := hmax u2
    rw [h0] at h2
    have h4 : β u2 ^ 2 ≤ 0 := by nlinarith [h2]
    have h5 : β u2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
    rw [hβdef] at h5
    exact hu2 ((div_eq_zero_iff.1 h5).resolve_right (T.radius_pos u2).ne')
  obtain ⟨v0, hv0, hoff⟩ : ∃ v ∈ Ioo 0 (Real.pi / 2), ¬ onAxis (S.map (position u1 v)) := by
    by_contra hcon
    push_neg at hcon
    have hsub : Ioo 0 (Real.pi / 2) ⊆
        {v | v ∈ Ioo 0 (Real.pi / 2) ∧ onAxis (S.map (position u1 v))} :=
      fun v hv => ⟨hv, hcon v hv⟩
    exact (Set.Ioo_infinite (by linarith [Real.pi_pos] : (0:ℝ) < Real.pi / 2))
      ((S.axis_finite u1).subset hsub)
  have hpz : position u1 v0 = z u1 v0 :=
    Complex.ext (by simp [position, z]) (by simp [position, z])
  have hmem := S.mem_sphere (position u1 v0)
  simp only [unitSphere, Set.mem_setOf_eq] at hmem
  have hx : (S.map (position u1 v0)).1 ≠ -1 := by
    intro hx
    apply hoff
    rw [hx] at hmem
    have hy2 : (S.map (position u1 v0)).2.1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (S.map (position u1 v0)).2.1, sq_nonneg (S.map (position u1 v0)).2.2]
    have hz2 : (S.map (position u1 v0)).2.2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (S.map (position u1 v0)).2.1, sq_nonneg (S.map (position u1 v0)).2.2]
    exact ⟨(pow_eq_zero_iff two_ne_zero).1 hy2, (pow_eq_zero_iff two_ne_zero).1 hz2⟩
  have hF := S.conformal (position u1 v0) hx
  rw [hpz] at hF
  have hnz : (fun q => stereo (S.map q)) (z u1 v0) ≠ 0 := by
    rw [← hpz]
    intro h0
    apply hoff
    have h1 : (1 + (S.map (position u1 v0)).1) ≠ 0 := by
      intro h
      apply hx
      linarith
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [stereo, Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨(div_eq_zero_iff.1 hre).resolve_right h1, (div_eq_zero_iff.1 him).resolve_right h1⟩
  have hsin : ∀ᶠ q in 𝓝 (z u1 v0), 0 < Real.sin q.im := by
    have hc : ContinuousAt (fun q : ℂ => Real.sin q.im) (z u1 v0) :=
      (Real.continuous_sin.comp Complex.continuous_im).continuousAt
    have hpos : 0 < Real.sin (z u1 v0).im := by
      rw [z_im]
      exact Real.sin_pos_of_pos_of_lt_pi hv0.1 (by linarith [Real.pi_pos, hv0.2])
    exact continuousAt_const.eventually_lt hc hpos
  have hR : ∀ᶠ q in 𝓝 (z u1 v0), β q.re * ((fun q => stereo (S.map q)) q).re
      = Real.sin q.im * ((fun q => stereo (S.map q)) q).im := by
    filter_upwards [hsin] with q hq
    have hr := T.radius_pos q.re
    have hq' : q ∈ T.surface ⁻¹' axisPlane (T.height q.re) (-(T.radius q.re * Real.sin q.im)) := by
      simp only [Set.mem_preimage, axisPlane, Set.mem_setOf_eq, Profile.surface]
      ring
    have hne : T.height q.re ≠ 0 ∨ -(T.radius q.re * Real.sin q.im) ≠ 0 :=
      Or.inr (neg_ne_zero.2 (mul_pos hr hq).ne')
    have hmq : S.map q ∈ S.map '' (T.surface ⁻¹' axisPlane (T.height q.re)
        (-(T.radius q.re * Real.sin q.im))) := Set.mem_image_of_mem _ hq'
    rw [hM _ _ hne] at hmq
    have hmq2 := hmq.2
    simp only [axisPlane, Set.mem_setOf_eq] at hmq2
    have k2 : T.height q.re / T.radius q.re * (S.map q).2.1
        = Real.sin q.im * (S.map q).2.2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hr.ne']
      linarith
    show β q.re * ((S.map q).2.1 / (1 + (S.map q).1)) = Real.sin q.im * ((S.map q).2.2 / (1 + (S.map q).1))
    rw [hβdef]
    show T.height q.re / T.radius q.re * ((S.map q).2.1 / (1 + (S.map q).1))
      = Real.sin q.im * ((S.map q).2.2 / (1 + (S.map q).1))
    rw [← mul_div_assoc, ← mul_div_assoc, k2]
  exact key (fun q => stereo (S.map q)) β u1 v0 hv0.1 hv0.2 hF hnz hR hβ1
    (Filter.Eventually.of_forall hmax)

end OMA.Aux_mo278606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278606.main) := by
  intro h
  obtain ⟨T, S, hM⟩ := h
  exact OMA.Aux_mo278606.geom T S hM

