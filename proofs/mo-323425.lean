import OMAStatements.S_mo_323425
import Mathlib

open Real MeasureTheory Matrix OMA.S_mo_323425

private lemma periodic_shift_Icc (K h : ℝ → ℝ) (hper : ∀ x, K (x + 2 * Real.pi) = K x)
    (hhper : ∀ x, h (x + 2 * Real.pi) = h x)
    (x x0 : ℝ) : ∃ r ∈ Set.Icc (x0 - Real.pi) (x0 + Real.pi), K x = K r ∧ h x = h r := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊(x - (x0 - Real.pi)) / (2 * Real.pi)⌋
  have hstep : ∀ (k : ℤ) (s : ℝ), K (s + (k : ℝ) * (2 * Real.pi)) = K s := by
    intro k s
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (s + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hper, ih]
    | pred n ih =>
      have h1 : (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          s + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, h1, ih]
  refine ⟨x - (m : ℝ) * (2 * Real.pi), ?_, ?_⟩
  · constructor
    · nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x - (x0 - Real.pi)) / (2 * Real.pi)))]
    · nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x - (x0 - Real.pi)) / (2 * Real.pi)))]
  · refine ⟨?_, ?_⟩
    · simpa [sub_add_cancel] using hstep m (x - (m : ℝ) * (2 * Real.pi))
    · have hsteph : ∀ (k : ℤ) (s : ℝ), h (s + (k : ℝ) * (2 * Real.pi)) = h s := by
        intro k s
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (s + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [h1, hhper, ih]
        | pred n ih =>
          have h1 : (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
              s + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [← hhper, h1, ih]
      simpa [sub_add_cancel] using hsteph m (x - (m : ℝ) * (2 * Real.pi))

private lemma periodic_antideriv (g : ℝ → ℝ) (hg : Continuous g)
    (hper : ∀ x, g (x + 2 * Real.pi) = g x)
    (hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0) :
    let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
    (∀ x, HasDerivAt G (g x) x) ∧ (∀ x, G (x + 2 * Real.pi) = G x) := by
  intro G
  have hG_d : ∀ x, HasDerivAt G (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 x) (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt
  refine ⟨hG_d, fun x => ?_⟩
  have hdiff : ∀ y, HasDerivAt (fun s => G (s + 2 * Real.pi) - G s) 0 y := by
    intro y
    have h1 : HasDerivAt (fun s => G (s + 2 * Real.pi)) (g (y + 2 * Real.pi)) y := by
      simpa [Function.comp_def] using (hG_d (y + 2 * Real.pi)).comp y
        ((hasDerivAt_id y).add_const (2 * Real.pi))
    rw [hper y] at h1
    simpa using h1.fun_sub (hG_d y)
  have hconst := is_const_of_deriv_eq_zero (fun y => (hdiff y).differentiableAt)
    (fun y => (hdiff y).deriv) x 0
  have h0 : G (0 + 2 * Real.pi) - G 0 = 0 := by simp [G, hint0]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_323425.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Convex combinations preserve positive-definite symmetric matrices
    intro n A B t hA hB ht0 ht1
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hA hB ⊢
    refine ⟨?_, ?_⟩
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        star_trivial, hA.1.eq, hB.1.eq]
    · intro x hx
      have hAx : 0 < dotProduct x (A.mulVec x) := by simpa [star_trivial] using hA.2 hx
      have hBx : 0 < dotProduct x (B.mulVec x) := by simpa [star_trivial] using hB.2 hx
      have heq : dotProduct (star x) (((1 - t) • A + t • B).mulVec x) =
          (1 - t) * dotProduct x (A.mulVec x) + t * dotProduct x (B.mulVec x) := by
        simp [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      rw [heq]
      by_cases h0 : t = 0
      · subst h0; linarith
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        nlinarith
  · -- (2) Explicit counterexample to partition-of-unity blending
    refine ⟨fun x => -(x ^ 2), fun x => -((x - 10) ^ 2), fun x => (1 + Real.sin x) / 2, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · fun_prop
    · intro x
      have hs := Real.neg_one_le_sin x
      have hs' := Real.sin_le_one x
      constructor <;> linarith
    · intro x
      have hd1 : deriv (fun s : ℝ => -(s ^ 2)) = fun t => -(2 * t) := by
        ext t; exact (((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)).deriv
      have hd2 : deriv (fun t : ℝ => -(2 * t)) x = -2 :=
        ((((hasDerivAt_id x).const_mul 2).neg).congr_deriv (by ring)).deriv
      rw [hd1, hd2]
      linarith [Real.exp_pos (-(2 * -(x ^ 2)))]
    · intro x
      have hd1 : deriv (fun s : ℝ => -((s - 10) ^ 2)) = fun t => -(2 * (t - 10)) := by
        ext t
        exact (((((hasDerivAt_id t).sub_const 10).pow 2).neg).congr_deriv (by simp only [id_eq]; ring)).deriv
      have hd2 : deriv (fun t : ℝ => -(2 * (t - 10))) x = -2 :=
        (((((hasDerivAt_id x).sub_const 10).const_mul 2).neg).congr_deriv (by norm_num)).deriv
      rw [hd1, hd2]
      linarith [Real.exp_pos (-(2 * -((x - 10) ^ 2)))]
    · dsimp only
      let u : ℝ → ℝ := fun x => (1 - (1 + Real.sin x) / 2) * -(x ^ 2) +
          (1 + Real.sin x) / 2 * -((x - 10) ^ 2)
      have hu_eq : u = fun x => -(x ^ 2) + (1 + Real.sin x) * (10 * x - 50) := by
        ext x; dsimp only [u]; ring
      have hd1 : ∀ t : ℝ, HasDerivAt u
          (-2 * t + Real.cos t * (10 * t - 50) + (1 + Real.sin t) * 10) t := by
        intro t; rw [hu_eq]
        have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-2 * t) t :=
          ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)
        have h2 : HasDerivAt (fun s : ℝ => 1 + Real.sin s) (Real.cos t) t :=
          (Real.hasDerivAt_sin t).const_add 1
        have h3 : HasDerivAt (fun s : ℝ => 10 * s - 50) 10 t :=
          (((hasDerivAt_id t).const_mul 10).sub_const 50).congr_deriv (by ring)
        exact (h1.fun_add (h2.fun_mul h3)).congr_deriv (by ring)
      have hd1_eq : deriv u = fun t => -2 * t + Real.cos t * (10 * t - 50) + (1 + Real.sin t) * 10 :=
        funext fun t => (hd1 t).deriv
      have hd2 : HasDerivAt (deriv u) 18 0 := by
        rw [hd1_eq]
        have h1 : HasDerivAt (fun t : ℝ => -2 * t) (-2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
        have h2 : HasDerivAt (fun t : ℝ => Real.cos t * (10 * t - 50)) 10 0 := by
          have ha : HasDerivAt Real.cos 0 0 := (Real.hasDerivAt_cos 0).congr_deriv (by norm_num)
          have hb : HasDerivAt (fun t : ℝ => 10 * t - 50) 10 0 :=
            (((hasDerivAt_id (0 : ℝ)).const_mul 10).sub_const 50).congr_deriv (by ring)
          exact (ha.fun_mul hb).congr_deriv (by norm_num)
        have h3 : HasDerivAt (fun t : ℝ => (1 + Real.sin t) * 10) 10 0 := by
          have ha : HasDerivAt (fun t : ℝ => 1 + Real.sin t) 1 0 :=
            ((Real.hasDerivAt_sin 0).const_add 1).congr_deriv (by norm_num)
          exact (ha.mul_const 10).congr_deriv (by norm_num)
        exact ((h1.fun_add h2).fun_add h3).congr_deriv (by norm_num)
      change -(Real.exp (-(2 * u 0))) * deriv (deriv u) 0 < 0
      rw [hd2.deriv]
      nlinarith [Real.exp_pos (-(2 * u 0))]
  · -- (3) Dimension-2 Gauss–Bonnet positivity lemma
    intro K x0 hK hpos
    have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K x := by
      have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Icc (0 : ℝ) 1 \ {x0}) := by
        intro x hx
        by_cases hxe : x = x0
        · rw [hxe]
          refine Metric.mem_closure_iff.mpr fun ε hε => ?_
          by_cases hlt : x0 < 1
          · refine ⟨min 1 (x0 + ε / 2), ⟨⟨le_min zero_le_one (by linarith [hx.1]), min_le_left _ _⟩, ?_⟩, ?_⟩
            · simp only [Set.mem_singleton_iff]
              exact (lt_min hlt (by linarith)).ne'
            · rw [Real.dist_eq, abs_lt]
              have h1 : x0 < min 1 (x0 + ε / 2) := lt_min hlt (by linarith)
              have h2 : min 1 (x0 + ε / 2) ≤ x0 + ε / 2 := min_le_right _ _
              constructor <;> linarith
          · push Not at hlt
            have hx1 : x0 = 1 := le_antisymm (hxe ▸ hx.2) hlt
            refine ⟨max 0 (x0 - ε / 2), ⟨⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩, ?_⟩, ?_⟩
            · simp only [Set.mem_singleton_iff]
              exact (max_lt (by linarith) (by linarith)).ne
            · rw [Real.dist_eq, abs_lt]
              have h1 : max 0 (x0 - ε / 2) < x0 := max_lt (by linarith) (by linarith)
              have h2 : x0 - ε / 2 ≤ max 0 (x0 - ε / 2) := le_max_right _ _
              constructor <;> linarith
        · exact subset_closure ⟨hx, hxe⟩
      intro x hx
      exact (isClosed_le continuous_const hK).closure_subset_iff.mpr
        (fun y hy => (hpos y hy.1 hy.2).le) (hcl hx)
    have ⟨y0, hy0_mem, hy0_ne⟩ : ∃ y0 ∈ Set.Icc (0 : ℝ) 1, y0 ≠ x0 := by
      by_cases h : (1 / 2 : ℝ) = x0
      · exact ⟨1 / 4, by norm_num, by linarith⟩
      · exact ⟨1 / 2, by norm_num, h⟩
    have hy0_pos : 0 < K y0 := hpos y0 hy0_mem hy0_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hK.continuousAt.eventually (lt_mem_nhds (by linarith : K y0 / 2 < K y0)))
    let a := max 0 (y0 - δ / 2)
    let b := min 1 (y0 + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]; simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨one_pos, by linarith [hy0_mem.2]⟩, ⟨by linarith [hy0_mem.1], by linarith⟩⟩
    have hge : (b - a) * (K y0 / 2) ≤ ∫ x in a..b, K x := by
      have := intervalIntegral.integral_mono_on (μ := volume) hab.le
        (continuous_const.intervalIntegrable a b) (hK.intervalIntegrable a b)
        (fun x hx => by
          have hd : dist x y0 < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [le_trans (le_max_right 0 (y0 - δ / 2)) hx.1,
                                       le_trans hx.2 (min_le_right 1 (y0 + δ / 2))]
          exact (hball hd).le)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using this
    have hsp : ∫ x in (0 : ℝ)..1, K x =
        (∫ x in (0 : ℝ)..a, K x) + (∫ x in a..b, K x) + (∫ x in b..1, K x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hK.intervalIntegrable 0 a) (hK.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals
        (hK.intervalIntegrable 0 b) (hK.intervalIntegrable b 1)]
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..a, K x :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun x hx =>
        hnn x ⟨hx.1, le_trans hx.2 (le_trans hab.le (min_le_left _ _))⟩
    have h3 : 0 ≤ ∫ x in b..1, K x :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun x hx =>
        hnn x ⟨le_trans (le_max_left _ _) (le_trans hab.le hx.1), hx.2⟩
    linarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < K y0 / 2)]
  · -- (4) Product S² × ℝ Ricci tensor diag(K, K, 0)
    intro K hK
    dsimp only
    refine ⟨?_, ?_, ![0, 0, 1], ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply], fun x => ?_⟩
      simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; linarith
    · intro h0; have := congr_fun h0 2; simp at this
    · simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  · -- (5) Smooth periodic 1D Ehrlich deformation via ((1 + cos(x - x0)) / 2)^k
    intro K x0 hK hKper hKnn hKpos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (hK.continuousAt.eventually (lt_mem_nhds (by linarith : K x0 / 2 < K x0)))
    set d : ℝ := min δ (Real.pi / 2)
    have hd_pos : 0 < d := lt_min hδ_pos (by positivity)
    have hd_le_pi : d ≤ Real.pi / 2 := min_le_right _ _
    set a : ℝ := (1 + Real.cos (d / 2)) / 2
    set b : ℝ := (1 + Real.cos d) / 2
    have hb_pos : 0 < b := by
      have : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hd_le_pi⟩
      dsimp only [b]; linarith
    have hba : b < a := by
      have : Real.cos d < Real.cos (d / 2) :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
      dsimp only [a, b]; linarith
    have hratio : b / a < 1 := (div_lt_one (by linarith)).mpr hba
    have hratio_nn : 0 ≤ b / a := div_nonneg hb_pos.le (by linarith)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < d / (2 * Real.pi)) hratio
    let p : ℝ → ℝ := fun x => ((1 + Real.cos (x - x0)) / 2) ^ k
    have hp_cont : Continuous p := by fun_prop
    have hp_per : ∀ x, p (x + 2 * Real.pi) = p x := fun x => by
      dsimp only [p]
      rw [show x + 2 * Real.pi - x0 = (x - x0) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hp_nn : ∀ x, 0 ≤ p x := fun x => pow_nonneg (by linarith [Real.neg_one_le_cos (x - x0)]) k
    have hp_le_one : ∀ x, p x ≤ 1 := fun x =>
      pow_le_one₀ (by linarith [Real.neg_one_le_cos (x - x0)]) (by linarith [Real.cos_le_one (x - x0)])
    set I : ℝ := (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), p t
    have hI_eq_shift : I = (1 / (2 * Real.pi)) * ∫ t in (x0 - Real.pi)..(x0 + Real.pi), p t := by
      dsimp only [I]; congr 1
      have hper_int := (show Function.Periodic p (2 * Real.pi) from hp_per).intervalIntegral_add_eq
        (x0 - Real.pi) 0
      simpa [show x0 - Real.pi + 2 * Real.pi = x0 + Real.pi by ring, zero_add] using hper_int.symm
    have hI_lb : (d / (2 * Real.pi)) * a ^ k ≤ I := by
      rw [hI_eq_shift]
      have hsub : d * a ^ k ≤ ∫ t in (x0 - d / 2)..(x0 + d / 2), p t := by
        have hm := intervalIntegral.integral_mono_on (μ := volume)
          (a := x0 - d / 2) (b := x0 + d / 2) (f := fun _ => a ^ k) (g := p)
          (by linarith)
          (continuous_const.intervalIntegrable _ _) (hp_cont.intervalIntegrable _ _)
          (fun t ht => by
            have hcos_ge : Real.cos (d / 2) ≤ Real.cos (t - x0) := by
              rw [show Real.cos (t - x0) = Real.cos |t - x0| by exact (Real.cos_abs _).symm]
              refine Real.strictAntiOn_cos.antitoneOn
                ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, Real.pi_pos]⟩
                ⟨by linarith, by linarith [Real.pi_pos]⟩
                (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            exact pow_le_pow_left₀ (by dsimp only [a]; linarith [Real.neg_one_le_cos (d / 2)])
              (by dsimp only [a]; linarith [hcos_ge]) k)
        simpa [intervalIntegral.integral_const, smul_eq_mul,
          show x0 + d / 2 - (x0 - d / 2) = d by ring] using hm
      have hsp : ∫ t in (x0 - Real.pi)..(x0 + Real.pi), p t =
          (∫ t in (x0 - Real.pi)..(x0 - d / 2), p t) +
          (∫ t in (x0 - d / 2)..(x0 + d / 2), p t) +
          (∫ t in (x0 + d / 2)..(x0 + Real.pi), p t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hp_cont.intervalIntegrable _ _) (hp_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
          (hp_cont.intervalIntegrable _ _) (hp_cont.intervalIntegrable _ _)]
      have h1 : 0 ≤ ∫ t in (x0 - Real.pi)..(x0 - d / 2), p t :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => hp_nn t
      have h3 : 0 ≤ ∫ t in (x0 + d / 2)..(x0 + Real.pi), p t :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => hp_nn t
      have hmul := mul_le_mul_of_nonneg_left (show d * a ^ k ≤ ∫ t in (x0 - Real.pi)..(x0 + Real.pi), p t by linarith)
        (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have heq_l : (1 / (2 * Real.pi)) * (d * a ^ k) = (d / (2 * Real.pi)) * a ^ k := by ring
      linarith
    have hb_lt_I : b ^ k < I := by
      have ha_pos : 0 < a ^ k := pow_pos (by linarith) k
      have h1 : (b / a) ^ k * a ^ k < (d / (2 * Real.pi)) * a ^ k :=
        mul_lt_mul_of_pos_right hk ha_pos
      rw [div_pow, div_mul_cancel₀ _ ha_pos.ne'] at h1
      linarith
    let h : ℝ → ℝ := fun x => p x - I
    have hh_cont : Continuous h := hp_cont.sub continuous_const
    have hh_per : ∀ x, h (x + 2 * Real.pi) = h x := fun x => by simp [h, hp_per x]
    have hh_int0 : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := by
      dsimp only [h]
      rw [intervalIntegral.integral_sub (hp_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [I]
      field_simp [(by positivity : (0 : ℝ) < 2 * Real.pi).ne']; ring
    obtain ⟨hg_d, hg_per⟩ := periodic_antideriv h hh_cont hh_per hh_int0
    let g : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, h t
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg_d x).continuousAt
    set g0 : ℝ := (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), g t
    have hgm_int0 : ∫ t in (0 : ℝ)..(2 * Real.pi), (g t - g0) = 0 := by
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [g0]
      field_simp [(by positivity : (0 : ℝ) < 2 * Real.pi).ne']; ring
    obtain ⟨hf_d, hf_per⟩ := periodic_antideriv (fun x => g x - g0)
      (hg_cont.sub continuous_const) (fun x => congr_arg (· - g0) (hg_per x)) hgm_int0
    let f : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (g t - g0)
    have hf_df : ∀ x, deriv f x = g x - g0 := fun x => (hf_d x).deriv
    have hf_d2 : ∀ x, HasDerivAt (deriv f) (h x) x := fun x => by
      rw [funext hf_df]; simpa using (hg_d x).sub_const g0
    have hf_c2 : ContDiff ℝ 2 f := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hf_d x).differentiableAt, by simp, ?_⟩
      rw [funext hf_df, show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨fun x => ((hg_d x).sub_const g0).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun x => g x - g0) = h from funext fun x =>
        ((hg_d x).sub_const g0).deriv]
      exact contDiff_zero.mpr hh_cont
    refine ⟨f, K x0 / 2, hf_c2, hf_per, by linarith, fun ε hε0 hε1 x => ?_⟩
    rw [(hf_d2 x).deriv]
    obtain ⟨r, hr, hKr, hhr⟩ := periodic_shift_Icc K h hKper hh_per x x0
    by_cases hnear : |r - x0| < d
    · have hdist : dist r x0 < δ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hnear (min_le_left _ _)
      have hK_ge : K x0 / 2 ≤ K r := (hball hdist).le
      have hh_le : h r ≤ 1 := by dsimp only [h]; linarith [hp_le_one r, pow_pos hb_pos k, hb_lt_I]
      rw [hKr, hhr]; nlinarith
    · push Not at hnear
      have hcos_le : Real.cos (r - x0) ≤ Real.cos d := by
        rw [show Real.cos (r - x0) = Real.cos |r - x0| by exact (Real.cos_abs _).symm]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩ hnear
      have hp_le : p r ≤ b ^ k :=
        pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos (r - x0)]) (by dsimp only [b]; linarith) k
      have hh_neg : h r < 0 := by dsimp only [h]; linarith
      rw [hKr, hhr]; nlinarith [hKnn r]
