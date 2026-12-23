import OMAStatements.S_mo_264952
import Mathlib

open Filter Topology

theorem OMA.exD (g : ℕ → ℂ) :
    ∃ w : ℂ, Tendsto (fun n => g n / (‖g n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w) := by
  have hc : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds
    ((hyperfilter ℕ).map (fun n => g n / (‖g n‖ : ℂ))) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      apply Filter.mem_map.mpr
      apply Filter.Eventually.of_forall
      intro n
      simp only [Metric.mem_closedBall, dist_zero_right, norm_div,
        Complex.norm_real, norm_norm]
      exact div_self_le_one _)
  exact ⟨x, hx⟩

theorem OMA.normRe (c : ℂ) : (c * (starRingEnd ℂ) (c / (‖c‖ : ℂ))).re = ‖c‖ := by
  rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj, ← Complex.ofReal_div,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  by_cases h : ‖c‖ = 0
  · simp [h]
  · field_simp

theorem OMA.reLt (w1 w : ℂ) (h1 : ‖w1‖ ≤ 1) (h : ‖w‖ ≤ 1) (hne : w1 ≠ w) :
    (w1 * (starRingEnd ℂ) w).re < 1 := by
  have hpos : 0 < Complex.normSq (w1 - w) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg w1, norm_nonneg w]

theorem OMA.keyK (a c : ℕ → ℂ) (w1 w : ℂ) (t1 t : ℝ)
    (h1 : Tendsto (fun n => a n / (‖a n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w1))
    (h : Tendsto (fun n => c n / (‖c n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w))
    (ht : w1 = w → t1 = t) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (a n * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))).re * Real.exp (t / (n + 1))
        ≤ ‖a n‖ * Real.exp (t1 / (n + 1)) := by
  have hb : ∀ g : ℕ → ℂ, ∀ n, ‖g n / (‖g n‖ : ℂ)‖ ≤ 1 := by
    intro g n
    simp only [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  by_cases hw : w1 = w
  · rw [ht hw]
    apply Filter.Eventually.of_forall
    intro n
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc (a n * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))).re
        ≤ ‖a n * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))‖ := Complex.re_le_norm _
      _ = ‖a n‖ * ‖c n / (‖c n‖ : ℂ)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (hb c n) (norm_nonneg _)
      _ = ‖a n‖ := mul_one _
  · have hw1 : ‖w1‖ ≤ 1 := le_of_tendsto' ((continuous_norm.tendsto w1).comp h1) (hb a)
    have hw2 : ‖w‖ ≤ 1 := le_of_tendsto' ((continuous_norm.tendsto w).comp h) (hb c)
    have hq := OMA.reLt w1 w hw1 hw2 hw
    have hlim : Tendsto (fun n : ℕ => (a n / (‖a n‖ : ℂ) * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))).re
        * Real.exp ((t - t1) / (n + 1))) (hyperfilter ℕ : Filter ℕ)
        (𝓝 ((w1 * (starRingEnd ℂ) w).re * 1)) := by
      apply Filter.Tendsto.mul
      · exact (Complex.continuous_re.tendsto _).comp
          (h1.mul ((Complex.continuous_conj.tendsto w).comp h))
      · have h0 : Tendsto (fun n : ℕ => (t - t1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        have := (Real.continuous_exp.tendsto 0).comp (h0.mono_left Nat.hyperfilter_le_atTop)
        rw [Real.exp_zero] at this
        exact this
    rw [mul_one] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hq)] with n hn
    have e : a n = (‖a n‖ : ℂ) * (a n / (‖a n‖ : ℂ)) := by
      by_cases h0 : a n = 0
      · simp [h0]
      · have : (‖a n‖ : ℂ) ≠ 0 := by simpa using h0
        field_simp
    have hexp : Real.exp (t / (n + 1)) = Real.exp ((t - t1) / (n + 1)) * Real.exp (t1 / (n + 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : (a n * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))).re
        = ‖a n‖ * (a n / (‖a n‖ : ℂ) * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))).re := by
      conv_lhs => rw [e]
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [e2, hexp]
    have hp := (Real.exp_pos (t1 / (n + 1))).le
    have hna := norm_nonneg (a n)
    calc ‖a n‖ * _ * (Real.exp ((t - t1) / (n + 1)) * Real.exp (t1 / (n + 1)))
        = ‖a n‖ * Real.exp (t1 / (n + 1)) * ((a n / (‖a n‖ : ℂ) * (starRingEnd ℂ) (c n / (‖c n‖ : ℂ))).re * Real.exp ((t - t1) / (n + 1))) := by ring
      _ ≤ ‖a n‖ * Real.exp (t1 / (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hn.le (mul_nonneg hna hp)
      _ = _ := mul_one _

theorem OMA.tri (a b : ℕ → ℂ) (w1 w2 w : ℂ) (t1 t2 t : ℝ)
    (h1 : Tendsto (fun n => a n / (‖a n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w1))
    (h2 : Tendsto (fun n => b n / (‖b n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w2))
    (h : Tendsto (fun n => (a n + b n) / (‖a n + b n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w))
    (ht1 : w1 = w → t1 = t) (ht2 : w2 = w → t2 = t) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ‖a n + b n‖ * Real.exp (t / (n + 1))
        ≤ ‖a n‖ * Real.exp (t1 / (n + 1)) + ‖b n‖ * Real.exp (t2 / (n + 1)) := by
  filter_upwards [OMA.keyK a (fun n => a n + b n) w1 w t1 t h1 h ht1,
    OMA.keyK b (fun n => a n + b n) w2 w t2 t h2 h ht2] with n ha hb
  have e := OMA.normRe (a n + b n)
  rw [add_mul, Complex.add_re] at e
  rw [← e, add_mul]
  exact add_le_add ha hb

abbrev OMA.FF : Type := (hyperfilter ℕ : Filter ℕ).Germ ℂ

theorem OMA.chooseD : ∃ D : OMA.FF → ℂ, ∀ g : ℕ → ℂ,
    Tendsto (fun n => g n / (‖g n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 (D (Germ.ofFun g))) := by
  have key : ∀ z : OMA.FF, ∃ w : ℂ, ∀ g : ℕ → ℂ, (Germ.ofFun g : OMA.FF) = z →
      Tendsto (fun n => g n / (‖g n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 w) := by
    intro z
    refine Germ.inductionOn z (fun g0 => ?_)
    obtain ⟨w, hw⟩ := OMA.exD g0
    refine ⟨w, fun g hg => ?_⟩
    have he : g =ᶠ[(hyperfilter ℕ : Filter ℕ)] g0 := Germ.coe_eq.mp hg
    refine hw.congr' ?_
    filter_upwards [he] with n hn
    rw [hn]
  choose D hD using key
  exact ⟨D, fun g => hD _ g rfl⟩

theorem OMA.exF : ∃ f : ℝ →ₗ[ℚ] ℚ, f Real.pi = 0 ∧ f 1 ≠ 0 := by
  have hx : (1 : ℝ) ∉ Submodule.span ℚ {Real.pi} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    rw [Rat.smul_def] at hq
    have hq0 : (q : ℝ) ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at hq
      exact zero_ne_one hq
    apply irrational_pi
    refine ⟨1 / q, ?_⟩
    push_cast
    field_simp
    linarith
  obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, ?_, hf⟩
  have : f Real.pi ∈ (Submodule.span ℚ {Real.pi}).map f :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  rw [hp] at this
  simpa using this

theorem OMA.phiMul (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 0) (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    f (Complex.arg (x * y)) = f (Complex.arg x) + f (Complex.arg y) := by
  have h := Complex.arg_mul_coe_angle hx hy
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have e : Complex.arg (x * y) = Complex.arg x + Complex.arg y + ((2 * k : ℚ)) • Real.pi := by
    rw [Rat.smul_def]
    push_cast
    linarith
  rw [e, map_add, map_add, map_smul, hf, smul_zero, add_zero]

theorem OMA.dirMul (a b : ℂ) :
    (a * b) / (‖a * b‖ : ℂ) = a / (‖a‖ : ℂ) * (b / (‖b‖ : ℂ)) := by
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

theorem OMA.dirZero (a : ℕ → ℂ)
    (h : Tendsto (fun n => a n / (‖a n‖ : ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 0)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n = 0 := by
  have h2 := (continuous_norm.tendsto (0 : ℂ)).comp h
  rw [norm_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (zero_lt_one))] with n hn
  by_contra h0
  have : ‖a n / (‖a n‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr h0)
  simp only [Function.comp_apply] at hn
  linarith

def OMA.EE : Subring OMA.FF where
  carrier := {z | ∃ r : ℕ → ℝ, z = Germ.ofFun (fun n => (r n : ℂ))}
  mul_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨fun n => r n * s n, Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)⟩
  one_mem' := ⟨fun _ => 1, Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨fun n => r n + s n, Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)⟩
  zero_mem' := ⟨fun _ => 0, Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)⟩
  neg_mem' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨fun n => - r n, Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)⟩

theorem OMA.rho_inj : Function.Injective (fun x : OMA.EE =>
    (Germ.map Complex.re x.1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ)) := by
  rintro ⟨_, r, rfl⟩ ⟨_, s, rfl⟩ h
  change (Germ.ofFun r : (hyperfilter ℕ : Filter ℕ).Germ ℝ) = Germ.ofFun s at h
  apply Subtype.ext
  have he : r =ᶠ[(hyperfilter ℕ : Filter ℕ)] s := Germ.coe_eq.mp h
  apply Germ.coe_eq.mpr
  filter_upwards [he] with n hn
  rw [hn]

theorem OMA.rho_add (x y : OMA.EE) :
    (Germ.map Complex.re (x + y).1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ)
      = Germ.map Complex.re x.1 + Germ.map Complex.re y.1 := by
  obtain ⟨_, r, rfl⟩ := x
  obtain ⟨_, s, rfl⟩ := y
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)

theorem OMA.rho_mul (x y : OMA.EE) :
    (Germ.map Complex.re (x * y).1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ)
      = Germ.map Complex.re x.1 * Germ.map Complex.re y.1 := by
  obtain ⟨_, r, rfl⟩ := x
  obtain ⟨_, s, rfl⟩ := y
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)

theorem OMA.rho_zero :
    (Germ.map Complex.re (0 : OMA.EE).1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ) = 0 :=
  Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)

theorem OMA.rho_one :
    (Germ.map Complex.re (1 : OMA.EE).1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ) = 1 :=
  Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)

theorem OMA.absMem (z : OMA.FF) (t : ℝ) :
    Germ.map (fun c : ℂ => ((‖c‖ : ℝ) : ℂ)) z
      * Germ.ofFun (fun n : ℕ => ((Real.exp (t / (n + 1)) : ℝ) : ℂ)) ∈ OMA.EE := by
  refine Germ.inductionOn z (fun g => ?_)
  exact ⟨fun n => ‖g n‖ * Real.exp (t / (n + 1)),
    Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)⟩

theorem OMA.absVal (g : ℕ → ℂ) (t : ℝ) :
    (Germ.map (fun c : ℂ => ((‖c‖ : ℝ) : ℂ)) (Germ.ofFun g : OMA.FF)
      * Germ.ofFun (fun n : ℕ => ((Real.exp (t / (n + 1)) : ℝ) : ℂ)) : OMA.FF)
      = Germ.ofFun (fun n : ℕ => ((‖g n‖ * Real.exp (t / (n + 1)) : ℝ) : ℂ)) :=
  Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by simp)

theorem OMA.mulSeq (a b : ℕ → ℂ) (t t1 t2 : ℝ)
    (H : (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n = 0) ∨
      (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = 0) ∨ t = t1 + t2) :
    (Germ.ofFun (fun n : ℕ => ((‖(a * b) n‖ * Real.exp (t / (n + 1)) : ℝ) : ℂ)) : OMA.FF)
      = Germ.ofFun (fun n : ℕ => ((‖a n‖ * Real.exp (t1 / (n + 1)) : ℝ) : ℂ))
        * Germ.ofFun (fun n : ℕ => ((‖b n‖ * Real.exp (t2 / (n + 1)) : ℝ) : ℂ)) := by
  rw [← Germ.coe_mul]
  apply Germ.coe_eq.mpr
  rcases H with h | h | h
  · filter_upwards [h] with n hn
    simp [hn]
  · filter_upwards [h] with n hn
    simp [hn]
  · apply Filter.Eventually.of_forall
    intro n
    simp only [Pi.mul_apply]
    rw [h, add_div, Real.exp_add, norm_mul]
    push_cast
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264952.main) := by
  intro h
  obtain ⟨D, hD⟩ := OMA.chooseD
  obtain ⟨f, hfπ, hf1⟩ := OMA.exF
  let ord : LinearOrder OMA.EE := LinearOrder.lift' (fun x : OMA.EE =>
    (Germ.map Complex.re x.1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ)) OMA.rho_inj
  have ordR : IsOrderedRing OMA.EE := Function.Injective.isOrderedRing (fun x : OMA.EE =>
    (Germ.map Complex.re x.1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ))
    OMA.rho_zero OMA.rho_one OMA.rho_add OMA.rho_mul Iff.rfl
  have hDmul : ∀ a b : ℕ → ℂ, D (Germ.ofFun a * Germ.ofFun b)
      = D (Germ.ofFun a) * D (Germ.ofFun b) := by
    intro a b
    refine tendsto_nhds_unique (hD (a * b)) (((hD a).mul (hD b)).congr ?_)
    intro n
    exact (OMA.dirMul (a n) (b n)).symm
  refine absurd (h OMA.FF OMA.EE
    (fun z => ⟨_, OMA.absMem z ((f (Complex.arg (D z)) : ℚ) : ℝ)⟩) ?_ ?_ ?_ ?_ ?_) ?_
  · intro htop
    have hm : (Germ.ofFun (fun _ : ℕ => Complex.I) : OMA.FF) ∈ OMA.EE := by
      rw [htop]
      exact Subring.mem_top _
    obtain ⟨r, hr⟩ := hm
    obtain ⟨n, hn⟩ := (Germ.coe_eq.mp hr).exists
    have := congrArg Complex.im hn
    simp at this
  · rintro ⟨_, r, rfl⟩ hx
    have hx' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 ≤ r n :=
      Germ.coe_le.mp (show (Germ.ofFun (fun _ => (0 : ℝ)) : (hyperfilter ℕ : Filter ℕ).Germ ℝ)
        ≤ Germ.ofFun r from hx)
    have hw : D (Germ.ofFun (fun n => (r n : ℂ))) ∈ ({0, 1} : Set ℂ) := by
      refine IsClosed.mem_of_tendsto (Set.toFinite _).isClosed (hD (fun n => (r n : ℂ))) ?_
      filter_upwards [hx'] with n hn
      by_cases h0 : r n = 0
      · simp [h0]
      · right
        rw [Complex.norm_real, Real.norm_of_nonneg hn]
        exact div_self (by exact_mod_cast h0)
    have ht : ((f (Complex.arg (D (Germ.ofFun (fun n => (r n : ℂ))))) : ℚ) : ℝ) = 0 := by
      rcases hw with hw | hw
      · rw [hw]; simp
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]; simp
    apply Subtype.ext
    change Germ.map _ (Germ.ofFun _) * Germ.ofFun _ = Germ.ofFun _
    rw [OMA.absVal, ht]
    apply Germ.coe_eq.mpr
    filter_upwards [hx'] with n hn
    simp [abs_of_nonneg hn]
  · intro z
    refine Germ.inductionOn z (fun g => ?_)
    change (Germ.map Complex.re (0 : OMA.EE).1 : (hyperfilter ℕ : Filter ℕ).Germ ℝ)
      ≤ Germ.map Complex.re (Germ.map _ (Germ.ofFun g) * Germ.ofFun _)
    rw [OMA.rho_zero, OMA.absVal, Germ.map_coe]
    apply Germ.coe_nonneg.mpr
    apply Filter.Eventually.of_forall
    intro n
    simp only [Function.comp_apply, Complex.ofReal_re]
    positivity
  · intro y z
    refine Germ.inductionOn₂ y z (fun a b => ?_)
    apply Subtype.ext
    change Germ.map _ (Germ.ofFun (a * b)) * Germ.ofFun _
      = (Germ.map _ (Germ.ofFun a) * Germ.ofFun _) * (Germ.map _ (Germ.ofFun b) * Germ.ofFun _)
    rw [OMA.absVal, OMA.absVal, OMA.absVal]
    apply OMA.mulSeq
    by_cases h0a : D (Germ.ofFun a) = 0
    · left
      exact OMA.dirZero a (h0a ▸ hD a)
    by_cases h0b : D (Germ.ofFun b) = 0
    · right; left
      exact OMA.dirZero b (h0b ▸ hD b)
    right; right
    rw [hDmul, OMA.phiMul f hfπ _ _ h0a h0b]
    push_cast
    rfl
  · intro y z
    refine Germ.inductionOn₂ y z (fun a b => ?_)
    change (Germ.map Complex.re (Germ.map _ (Germ.ofFun (a + b)) * Germ.ofFun _) :
        (hyperfilter ℕ : Filter ℕ).Germ ℝ)
      ≤ Germ.map Complex.re ((Germ.map _ (Germ.ofFun a) * Germ.ofFun _)
        + (Germ.map _ (Germ.ofFun b) * Germ.ofFun _))
    rw [OMA.absVal, OMA.absVal, OMA.absVal]
    simp only [← Germ.coe_add]
    rw [Germ.map_coe, Germ.map_coe]
    apply Germ.coe_le.mpr
    filter_upwards [OMA.tri a b _ _ _
      ((f (Complex.arg (D (Germ.ofFun a))) : ℚ) : ℝ)
      ((f (Complex.arg (D (Germ.ofFun b))) : ℚ) : ℝ)
      ((f (Complex.arg (D (Germ.ofFun (a + b)))) : ℚ) : ℝ)
      (hD a) (hD b) (hD (a + b)) (fun e => by rw [e]) (fun e => by rw [e])] with n hn
    simp only [Function.comp_apply, Pi.add_apply, ← Complex.ofReal_add, Complex.ofReal_re]
    exact hn
  · rintro ⟨i, hi, hall⟩
    obtain ⟨ι, rfl⟩ : ∃ ι : ℕ → ℂ, i = Germ.ofFun ι := Germ.inductionOn i (fun ι => ⟨ι, rfl⟩)
    have hw0n : ‖Complex.cos (1 : ℝ) + Complex.sin (1 : ℝ) * Complex.I‖ = 1 :=
      Complex.norm_cos_add_sin_mul_I 1
    have harg : Complex.arg (Complex.cos (1 : ℝ) + Complex.sin (1 : ℝ) * Complex.I) = 1 :=
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    generalize Complex.cos (1 : ℝ) + Complex.sin (1 : ℝ) * Complex.I = w0 at hw0n harg
    obtain ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, hz, habs⟩ := hall (Germ.ofFun (fun _ => w0))
    have hDw : D (Germ.ofFun (fun _ : ℕ => w0)) = w0 := by
      have := hD (fun _ => w0)
      simp only [hw0n, Complex.ofReal_one, div_one] at this
      exact tendsto_nhds_unique this tendsto_const_nhds
    simp only [pow_two] at hi habs
    change Germ.map _ (Germ.ofFun _) * Germ.ofFun _ * (Germ.map _ (Germ.ofFun _) * Germ.ofFun _)
      = Germ.ofFun _ * Germ.ofFun _ + Germ.ofFun _ * Germ.ofFun _ at habs
    rw [OMA.absVal, hDw, harg, hw0n] at habs
    simp only [← Germ.coe_mul, ← Germ.coe_add] at habs
    change Germ.ofFun ι * Germ.ofFun ι = Germ.ofFun (fun _ => (-1 : ℂ)) at hi
    rw [← Germ.coe_mul] at hi
    change Germ.ofFun (fun _ => w0) = Germ.ofFun _ + Germ.ofFun _ * Germ.ofFun ι at hz
    rw [← Germ.coe_mul, ← Germ.coe_add] at hz
    obtain ⟨n, h1, h2, h3⟩ :=
      ((Germ.coe_eq.mp hi).and ((Germ.coe_eq.mp hz).and (Germ.coe_eq.mp habs))).exists
    simp only [Pi.mul_apply, Pi.add_apply] at h1 h2 h3
    have hι : ι n = Complex.I ∨ ι n = -Complex.I := by
      have : (ι n - Complex.I) * (ι n + Complex.I) = 0 := by
        have hI := Complex.I_mul_I
        linear_combination h1 - hI
      rcases mul_eq_zero.mp this with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    have hns : w0.re * w0.re + w0.im * w0.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw0n]
      norm_num
    have hsq : r n * r n + s n * s n = 1 := by
      have hre := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      rcases hι with h | h
      · rw [h] at hre him
        simp at hre him
        rw [hre, him] at hns
        exact hns
      · rw [h] at hre him
        simp at hre him
        rw [hre, him] at hns
        linarith
    have h3' : (1 * Real.exp (((f 1 : ℚ) : ℝ) / (n + 1))) * (1 * Real.exp (((f 1 : ℚ) : ℝ) / (n + 1)))
        = r n * r n + s n * s n := by exact_mod_cast h3
    rw [hsq, one_mul] at h3'
    have hpos := Real.exp_pos (((f 1 : ℚ) : ℝ) / (n + 1))
    have hE : Real.exp (((f 1 : ℚ) : ℝ) / (n + 1)) = 1 := by nlinarith
    rw [Real.exp_eq_one_iff, div_eq_zero_iff] at hE
    rcases hE with hE | hE
    · exact hf1 (by exact_mod_cast hE)
    · have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
