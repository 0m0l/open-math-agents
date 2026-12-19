import OMAStatements.S_mo_320911
import Mathlib

namespace OMA.W237

theorem g_scale (H : ℝ) (hH : 0 < H) (u : ℝ) :
    u * Real.log u = H * ((u / H) * Real.log (u / H)) + u * Real.log H := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.log_div hu hH.ne']
    field_simp
    ring

theorem g_bdd (t : ℝ) (h : |t| ≤ 1) : |t * Real.log t| ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · have := Real.abs_log_mul_self_lt |t| (abs_pos.2 ht) h
    rw [Real.log_abs, abs_mul, abs_abs, ← abs_mul, mul_comm] at this
    exact this.le

theorem caseS (a b H : ℝ) (hH : 0 < H) (ha : |a| ≤ H) (hb : |b| ≤ H) :
    |a * Real.log a + b * Real.log b - 2 * ((a + b) / 2 * Real.log ((a + b) / 2))| ≤ 4 * H := by
  rw [g_scale H hH a, g_scale H hH b, g_scale H hH ((a + b) / 2)]
  have hA : |a / H| ≤ 1 := by rw [abs_div, abs_of_pos hH]; exact (div_le_one hH).2 ha
  have hB : |b / H| ≤ 1 := by rw [abs_div, abs_of_pos hH]; exact (div_le_one hH).2 hb
  have hM : |(a + b) / 2 / H| ≤ 1 := by
    rw [abs_div, abs_of_pos hH]
    apply (div_le_one hH).2
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h1 := abs_le.1 (g_bdd _ hA)
  have h2 := abs_le.1 (g_bdd _ hB)
  have h3 := abs_le.1 (g_bdd _ hM)
  have e : H * (a / H * Real.log (a / H)) + a * Real.log H
      + (H * (b / H * Real.log (b / H)) + b * Real.log H)
      - 2 * (H * ((a + b) / 2 / H * Real.log ((a + b) / 2 / H)) + (a + b) / 2 * Real.log H)
      = H * (a / H * Real.log (a / H) + b / H * Real.log (b / H)
        - 2 * ((a + b) / 2 / H * Real.log ((a + b) / 2 / H))) := by ring
  rw [e, abs_mul, abs_of_pos hH, mul_comm 4 H]
  apply mul_le_mul_of_nonneg_left _ hH.le
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem casePos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |a * Real.log a + b * Real.log b - 2 * ((a + b) / 2 * Real.log ((a + b) / 2))| ≤ |a - b| := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + b) / 2 := ⟨_, rfl⟩
  rw [← hm]
  have hmp : 0 < m := by rw [hm]; linarith
  have h2 : a + b = 2 * m := by rw [hm]; ring
  have la : Real.log a - Real.log m ≤ a / m - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos ha hmp)
    rwa [Real.log_div ha.ne' hmp.ne'] at this
  have la' : Real.log m - Real.log a ≤ m / a - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hmp ha)
    rwa [Real.log_div hmp.ne' ha.ne'] at this
  have lb : Real.log b - Real.log m ≤ b / m - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hb hmp)
    rwa [Real.log_div hb.ne' hmp.ne'] at this
  have lb' : Real.log m - Real.log b ≤ m / b - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hmp hb)
    rwa [Real.log_div hmp.ne' hb.ne'] at this
  have e : a * Real.log a + b * Real.log b - 2 * (m * Real.log m)
      = a * (Real.log a - Real.log m) + b * (Real.log b - Real.log m) := by
    have : 2 * (m * Real.log m) = (a + b) * Real.log m := by rw [h2]; ring
    rw [this]; ring
  rw [e]
  have u1 : a * (Real.log a - Real.log m) ≤ a * (a / m - 1) := mul_le_mul_of_nonneg_left la ha.le
  have u2 : b * (Real.log b - Real.log m) ≤ b * (b / m - 1) := mul_le_mul_of_nonneg_left lb hb.le
  have l1 : a - m ≤ a * (Real.log a - Real.log m) := by
    have := mul_le_mul_of_nonneg_left la' ha.le
    have e1 : a * (m / a - 1) = m - a := by field_simp
    rw [e1] at this
    linarith
  have l2 : b - m ≤ b * (Real.log b - Real.log m) := by
    have := mul_le_mul_of_nonneg_left lb' hb.le
    have e1 : b * (m / b - 1) = m - b := by field_simp
    rw [e1] at this
    linarith
  have key : a * (a / m - 1) + b * (b / m - 1) = ((a - b) ^ 2 / 2) / m := by
    rw [hm]; field_simp; ring
  have habs : |a - b| ≤ 2 * m := by
    rw [abs_le]; constructor <;> linarith
  have up : ((a - b) ^ 2 / 2) / m ≤ |a - b| := by
    rw [div_le_iff₀ hmp]
    nlinarith [abs_nonneg (a - b), sq_abs (a - b)]
  rw [abs_le]
  constructor
  · linarith [abs_nonneg (a - b)]
  · linarith

theorem zyg (a b : ℝ) :
    |a * Real.log a + b * Real.log b - 2 * ((a + b) / 2 * Real.log ((a + b) / 2))|
      ≤ 4 * |a - b| := by
  by_cases hab : 0 < a * b
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · linarith [casePos a b ha hb, abs_nonneg (a - b)]
    · have h := casePos (-a) (-b) (neg_pos.2 ha) (neg_pos.2 hb)
      have e : (-a + -b) / 2 = -((a + b) / 2) := by ring
      rw [e, Real.log_neg_eq_log, Real.log_neg_eq_log, Real.log_neg_eq_log] at h
      have e2 : -a * Real.log a + -b * Real.log b - 2 * (-((a + b) / 2) * Real.log ((a + b) / 2))
          = -(a * Real.log a + b * Real.log b - 2 * ((a + b) / 2 * Real.log ((a + b) / 2))) := by
        ring
      have e3 : -a - -b = -(a - b) := by ring
      rw [e2, e3, abs_neg, abs_neg] at h
      linarith [abs_nonneg (a - b)]
  · have hab' : a * b ≤ 0 := not_lt.1 hab
    have h3 : |a| * |b| = -(a * b) := by rw [← abs_mul, abs_of_nonpos hab']
    have hle : |a| + |b| ≤ |a - b| := by
      have : (|a| + |b|) ^ 2 ≤ |a - b| ^ 2 := by
        rw [sq_abs]; nlinarith [sq_abs a, sq_abs b]
      exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).1 this
    by_cases hH : |a| + |b| = 0
    · have ha : a = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
      have hb : b = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
      simp [ha, hb]
    · have hpos : 0 < |a| + |b| :=
        lt_of_le_of_ne (by positivity) (Ne.symm hH)
      have := caseS a b (|a| + |b|) hpos (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a])
      linarith

theorem zyg' (x h : ℝ) :
    |(x + h) * Real.log (x + h) + (x - h) * Real.log (x - h) - 2 * (x * Real.log x)|
      ≤ 8 * |h| := by
  have := zyg (x + h) (x - h)
  rw [show (x + h + (x - h)) / 2 = x by ring, show x + h - (x - h) = 2 * h by ring, abs_mul,
    abs_two] at this
  linarith

theorem uniq (χ : ℝ → ℝ) (T c : ℝ)
    (hd : ∀ r ∈ Set.Icc 0 T, HasDerivAt χ (-(χ r * Real.log (χ r))) r)
    (h0 : χ 0 = Real.exp c) :
    ∀ r ∈ Set.Icc 0 T, χ r = Real.exp (c * Real.exp (-r)) := by
  have hcont : ContinuousOn χ (Set.Icc 0 T) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have hsub : Set.Icc 0 T ⊆ {r | χ r = Real.exp (c * Real.exp (-r))} := by
    apply IsClosed.Icc_subset_of_forall_exists_gt
    · have hc2 : ContinuousOn (fun r => χ r - Real.exp (c * Real.exp (-r))) (Set.Icc 0 T) :=
        hcont.sub (by fun_prop)
      have := hc2.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
      convert this using 1
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        sub_eq_zero]
      tauto
    · simp [h0]
    · rintro x ⟨hxs, hx0, hxT⟩ y hy
      have hxs' : χ x = Real.exp (c * Real.exp (-x)) := hxs
      have hpos : 0 < χ x := by rw [hxs']; exact Real.exp_pos _
      have hev := (hd x ⟨hx0, hxT.le⟩).continuousAt.eventually (lt_mem_nhds hpos)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hy' : x < y := hy
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (x + δ / 2) (min y T) := ⟨_, rfl⟩
      have hb1 : x < b := by rw [hb]; exact lt_min (by linarith) (lt_min hy' hxT)
      have hb2 : b ≤ x + δ / 2 := by rw [hb]; exact min_le_left _ _
      have hb3 : b ≤ y := by rw [hb]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hb4 : b ≤ T := by rw [hb]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hposr : ∀ r ∈ Set.Icc x b, 0 < χ r := by
        intro r hr
        apply hball
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.1, hr.2]
      have hder : ∀ r ∈ Set.Icc x b,
          HasDerivAt (fun r => Real.log (χ r) * Real.exp r) 0 r := by
        intro r hr
        have hp := hposr r hr
        have h1 := (hd r ⟨by linarith [hr.1], by linarith [hr.2]⟩).log hp.ne'
        have h2 := h1.mul (Real.hasDerivAt_exp r)
        have e0 : -(χ r * Real.log (χ r)) / χ r * Real.exp r + Real.log (χ r) * Real.exp r
            = 0 := by
          rw [neg_div, mul_div_cancel_left₀ _ hp.ne']; ring
        rw [e0] at h2
        exact h2
      have hconst := constant_of_has_deriv_right_zero
        (f := fun r => Real.log (χ r) * Real.exp r) (a := x) (b := b)
        (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hder r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) b ⟨hb1.le, le_refl b⟩
      have hconst : Real.log (χ b) * Real.exp b = Real.log (χ x) * Real.exp x := hconst
      rw [hxs', Real.log_exp] at hconst
      have hpb := hposr b ⟨hb1.le, le_refl b⟩
      refine ⟨b, ?_, hb1, hb3⟩
      show χ b = Real.exp (c * Real.exp (-b))
      have hl : Real.log (χ b) = c * Real.exp (-b) := by
        have e1 : c * Real.exp (-x) * Real.exp x = c := by
          rw [mul_assoc, ← Real.exp_add]; simp
        rw [e1] at hconst
        rw [← hconst, mul_assoc, ← Real.exp_add]; simp
      rw [← hl, Real.exp_log hpb]
  exact fun r hr => hsub hr

theorem mem_ball' (ε a b : ℝ) (ha : |a| < ε) (hb : |b| < ε) :
    ((a, b) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)

end OMA.W237

theorem OMA.solution : type_of% @OMA.S_mo_320911.main := by
  refine ⟨fun p => p.1 * Real.log p.1, ⟨?_, 8, ?_⟩, ?_⟩
  · exact (Real.continuous_mul_log.comp continuous_fst).continuousOn
  · intro x h _ _ _
    have := OMA.W237.zyg' x.1 h.1
    have hn : |h.1| ≤ ‖h‖ := by
      have := norm_fst_le h
      rwa [Real.norm_eq_abs] at this
    simp only [Prod.fst_add, Prod.fst_sub]
    linarith
  · intro ε hε φ hflow hZ
    obtain ⟨hfl, hinit⟩ := hflow
    obtain ⟨_, C, hC⟩ := hZ
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ε / 2 := ⟨_, rfl⟩
    have hT0 : 0 < T := by rw [hT]; linarith
    have hTε : T < ε := by rw [hT]; linarith
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.exp (-T) := ⟨_, rfl⟩
    have hα0 : 0 < α := by rw [hα]; exact Real.exp_pos _
    have hα1 : α < 1 := by rw [hα]; exact Real.exp_lt_one_iff.2 (by linarith)
    -- the flow at time -T
    have hval : ∀ σ : ℝ, 0 < σ → σ < ε → φ (-T, σ) = σ ^ α := by
      intro σ hσ hσε
      have hσabs : |σ| < ε := by rwa [abs_of_pos hσ]
      have := OMA.W237.uniq (fun r => φ (-r, σ)) T (Real.log σ)
        (by
          intro r hr
          have hmem : ((-r, σ) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
            OMA.W237.mem_ball' ε (-r) σ
              (by rw [abs_neg, abs_of_nonneg hr.1]; linarith [hr.2]) hσabs
          have h1 : HasDerivAt (fun t => φ (t, σ))
              (φ (-r, σ) * Real.log (φ (-r, σ))) (-r) := hfl (-r, σ) hmem
          have h2 := HasDerivAt.comp r h1 (hasDerivAt_neg r)
          have h3 : HasDerivAt (fun r => φ (-r, σ))
              (φ (-r, σ) * Real.log (φ (-r, σ)) * -1) r := h2
          convert h3 using 1
          ring)
        (by
          show φ (-0, σ) = _
          rw [neg_zero, hinit σ (OMA.W237.mem_ball' ε 0 σ (by simpa using hε) hσabs), Real.exp_log hσ])
        T ⟨hT0.le, le_refl T⟩
      have this : φ (-T, σ) = Real.exp (Real.log σ * Real.exp (-T)) := this
      rw [this, Real.rpow_def_of_pos hσ, hα]
    -- the constant
    have hκ : 0 < 2 * (2 : ℝ) ^ α - (3 : ℝ) ^ α - 1 := by
      have hsc := Real.strictConcaveOn_rpow hα0 hα1
      have := hsc.2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (3 : ℝ) ∈ Set.Ici 0 by norm_num)
        (by norm_num : (1 : ℝ) ≠ 3) (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul, Real.one_rpow] at this
      rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * 3 = 2 by norm_num] at this
      linarith
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 2 * (2 : ℝ) ^ α - (3 : ℝ) ^ α - 1 := ⟨_, rfl⟩
    rw [← hκdef] at hκ
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (min (ε / 6) (κ / (2 * (|C| + 1)))) := ⟨_, rfl⟩
    have hC1 : 0 < |C| + 1 := by positivity
    have hδ0 : 0 < δ := by
      rw [hδ]; exact lt_min one_pos (lt_min (by linarith) (by positivity))
    have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ ≤ ε / 6 := by rw [hδ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ3 : δ ≤ κ / (2 * (|C| + 1)) := by
      rw [hδ]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h1α : 0 < 1 - α := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = δ ^ (1 / (1 - α)) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hδ0 _
    have hsδ : s ≤ δ := by
      rw [hs]
      have : (1 : ℝ) ≤ 1 / (1 - α) := by rw [le_div_iff₀ h1α]; linarith
      calc δ ^ (1 / (1 - α)) ≤ δ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 this
        _ = δ := Real.rpow_one δ
    have hsp : s ^ (1 - α) = δ := by
      rw [hs, ← Real.rpow_mul hδ0.le, one_div, inv_mul_cancel₀ h1α.ne', Real.rpow_one]
    have hsplit : s = s ^ α * δ := by
      rw [← hsp, ← Real.rpow_add hs0]; simp
    have m1 : ((-T, 2 * s) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      OMA.W237.mem_ball' ε _ _ (by rw [abs_neg, abs_of_pos hT0]; exact hTε)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have m2 : ((-T, 2 * s) : ℝ × ℝ) + (0, s) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
      rw [Prod.mk_add_mk]
      exact OMA.W237.mem_ball' ε _ _ (by rw [add_zero, abs_neg, abs_of_pos hT0]; exact hTε)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have m3 : ((-T, 2 * s) : ℝ × ℝ) - (0, s) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
      rw [Prod.mk_sub_mk]
      exact OMA.W237.mem_ball' ε _ _ (by rw [sub_zero, abs_neg, abs_of_pos hT0]; exact hTε)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hb := hC (-T, 2 * s) (0, s) m1 m2 m3
    rw [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero,
      show 2 * s + s = 3 * s by ring, show 2 * s - s = s by ring,
      hval (3 * s) (by linarith) (by linarith), hval s hs0 (by linarith),
      hval (2 * s) (by linarith) (by linarith),
      Real.mul_rpow (by norm_num) hs0.le, Real.mul_rpow (by norm_num) hs0.le] at hb
    have hnorm : ‖((0, s) : ℝ × ℝ)‖ = s := by
      rw [Prod.norm_def]; simp [abs_of_pos hs0, hs0.le]
    rw [hnorm] at hb
    have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs0 _
    have e : (3 : ℝ) ^ α * s ^ α + s ^ α - 2 * ((2 : ℝ) ^ α * s ^ α) = -(κ * s ^ α) := by
      rw [hκdef]; ring
    rw [e, abs_neg, abs_of_pos (mul_pos hκ hsα)] at hb
    have h5 : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs0.le
    have h6 : (|C| + 1) * δ ≤ κ / 2 := by
      have := mul_le_mul_of_nonneg_left hδ3 hC1.le
      have e2 : (|C| + 1) * (κ / (2 * (|C| + 1))) = κ / 2 := by field_simp
      rw [e2] at this
      exact this
    have h7 : κ * s ^ α ≤ |C| * (s ^ α * δ) := by
      calc κ * s ^ α ≤ C * s := hb
        _ ≤ |C| * s := h5
        _ = |C| * (s ^ α * δ) := by rw [← hsplit]
    have h8 : |C| * (s ^ α * δ) ≤ (κ / 2) * s ^ α := by
      have : |C| * δ ≤ κ / 2 := by nlinarith [abs_nonneg C]
      nlinarith
    nlinarith
