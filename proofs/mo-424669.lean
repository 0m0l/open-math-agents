import OMAStatements.S_mo_424669

open OMA.S_mo_424669 MeasureTheory

namespace MO424669

lemma icos (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0:ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk', integral_cos]
  simp [Real.sin_int_mul_pi]

lemma isin (a b : ℕ) :
    ∫ θ in (0:ℝ)..Real.pi, Real.sin ((a : ℝ) * θ) * Real.sin ((b : ℝ) * θ)
      = if a = b then (if a = 0 then 0 else Real.pi / 2) else 0 := by
  have key : ∀ θ : ℝ, Real.sin ((a : ℝ) * θ) * Real.sin ((b : ℝ) * θ)
      = (Real.cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ) - Real.cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [show ((a : ℝ) - b) * θ = a * θ - b * θ by ring, show ((a : ℝ) + b) * θ = a * θ + b * θ by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [key]
  have hc1 : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) MeasureTheory.volume 0 Real.pi :=
    fun k => (by fun_prop : Continuous fun θ : ℝ => Real.cos ((k : ℝ) * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hc1 _) (hc1 _)]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha; simp
    · have h2 : ((a : ℤ) + (a : ℤ)) ≠ 0 := by omega
      rw [icos _ h2]
      simp [ha]
  · have h1 : ((a : ℤ) - (b : ℤ)) ≠ 0 := by omega
    rw [icos _ h1]
    by_cases hs : ((a : ℤ) + (b : ℤ)) = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      exact absurd (ha.trans hb.symm) hab
    · rw [icos _ hs]; simp [hab]

noncomputable def D (l θ : ℝ) : ℝ := 1 + l ^ 2 + 2 * l * Real.cos θ

noncomputable def s (l : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (((n : ℝ) + 1) * θ) + l * Real.sin ((n : ℝ) * θ)

lemma D_ge {l : ℝ} (h0 : 0 < l) (θ : ℝ) : (1 - l) ^ 2 ≤ D l θ := by
  unfold D
  nlinarith [Real.neg_one_le_cos θ]

lemma D_pos {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (θ : ℝ) : 0 < D l θ := by
  have := D_ge h0 θ
  have : 0 < (1 - l) ^ 2 := by nlinarith
  linarith

lemma s_rec (l : ℝ) (n : ℕ) (θ : ℝ) :
    s l n θ + l * s l (n + 1) θ = Real.sin (((n : ℝ) + 1) * θ) * D l θ := by
  unfold s D
  push_cast
  have e1 : ((n : ℝ) + 1 + 1) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have e2 : ((n : ℝ) + 1) * θ = (n : ℝ) * θ + θ := by ring
  have e3 : ((n : ℝ) + 1 + 1) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have h1 : Real.sin ((n : ℝ) * θ) = Real.sin (((n : ℝ) + 1) * θ - θ) := by ring_nf
  have h2 : Real.sin (((n : ℝ) + 1 + 1) * θ) = Real.sin (((n : ℝ) + 1) * θ + θ) := by rw [e3]
  have h3 : Real.sin (((n : ℝ) + 1) * θ - θ) + Real.sin (((n : ℝ) + 1) * θ + θ)
      = 2 * Real.sin (((n : ℝ) + 1) * θ) * Real.cos θ := by
    rw [Real.sin_sub, Real.sin_add]; ring
  rw [h1, h2]
  linear_combination l * h3

lemma s_bound (l : ℝ) (h0 : 0 < l) (n : ℕ) (θ : ℝ) : |s l n θ| ≤ 1 + l := by
  unfold s
  have a1 := Real.abs_sin_le_one (((n : ℝ) + 1) * θ)
  have a2 := Real.abs_sin_le_one ((n : ℝ) * θ)
  calc |Real.sin (((n : ℝ) + 1) * θ) + l * Real.sin ((n : ℝ) * θ)|
      ≤ |Real.sin (((n : ℝ) + 1) * θ)| + |l * Real.sin ((n : ℝ) * θ)| := abs_add_le _ _
    _ ≤ 1 + l := by
      rw [abs_mul, abs_of_pos h0]
      nlinarith [abs_nonneg (Real.sin ((n : ℝ) * θ))]

lemma s_cont (l : ℝ) (n : ℕ) : Continuous (s l n) := by
  unfold s; fun_prop

lemma D_cont (l : ℝ) : Continuous (D l) := by
  unfold D; fun_prop

noncomputable def A (l : ℝ) (n m : ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, s l m θ * (s l n θ / D l θ)

noncomputable def J (l : ℝ) (n m : ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, s l m θ * Real.sin (((n : ℝ) + 1) * θ)

lemma A_rec {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (n m : ℕ) :
    A l n m = J l n m - l * A l (n + 1) m := by
  unfold A J
  have hc : ∀ k : ℕ, Continuous (fun θ => s l m θ * (s l k θ / D l θ)) := by
    intro k
    exact (s_cont l m).mul ((s_cont l k).div (D_cont l) (fun θ => (D_pos h0 h1 θ).ne'))
  have i1 : IntervalIntegrable (fun θ : ℝ => s l m θ * Real.sin (((n : ℝ) + 1) * θ)) volume 0 Real.pi :=
    ((s_cont l m).mul (by fun_prop : Continuous fun θ : ℝ => Real.sin (((n : ℝ) + 1) * θ))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => l * (s l m θ * (s l (n + 1) θ / D l θ))) volume 0 Real.pi :=
    ((hc (n + 1)).const_mul l).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hD := (D_pos h0 h1 θ).ne'
  have := s_rec l n θ
  field_simp
  linear_combination s l m θ * this

lemma J_eq (l : ℝ) (n m : ℕ) :
    J l n m = (if m = n then Real.pi / 2 else 0) + l * (if m = n + 1 then Real.pi / 2 else 0) := by
  unfold J s
  have e : ∀ θ : ℝ, (Real.sin (((m : ℝ) + 1) * θ) + l * Real.sin ((m : ℝ) * θ)) * Real.sin (((n : ℝ) + 1) * θ)
      = Real.sin ((((m + 1 : ℕ)) : ℝ) * θ) * Real.sin ((((n + 1 : ℕ)) : ℝ) * θ)
        + l * (Real.sin ((m : ℝ) * θ) * Real.sin ((((n + 1 : ℕ)) : ℝ) * θ)) := by
    intro θ; push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin ((((m + 1 : ℕ)) : ℝ) * θ) * Real.sin ((((n + 1 : ℕ)) : ℝ) * θ)) |>.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => l * (Real.sin ((m : ℝ) * θ) * Real.sin ((((n + 1 : ℕ)) : ℝ) * θ))) |>.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, isin, isin]
  simp only [Nat.add_right_cancel_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  by_cases h1 : m = n <;> by_cases h2 : m = n + 1 <;> simp [h1, h2] 

lemma A_bound {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (n m : ℕ) :
    |A l n m| ≤ Real.pi * ((1 + l) * ((1 + l) / (1 - l) ^ 2)) := by
  unfold A
  have hb : ∀ θ ∈ Set.uIoc (0:ℝ) Real.pi, ‖s l m θ * (s l n θ / D l θ)‖ ≤ (1 + l) * ((1 + l) / (1 - l) ^ 2) := by
    intro θ _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (D_pos h0 h1 θ)]
    have hp : 0 < (1 - l) ^ 2 := by nlinarith
    have h2 : |s l n θ| / D l θ ≤ (1 + l) / (1 - l) ^ 2 := by
      calc |s l n θ| / D l θ ≤ (1 + l) / D l θ :=
            div_le_div_of_nonneg_right (s_bound l h0 n θ) (D_pos h0 h1 θ).le
        _ ≤ (1 + l) / (1 - l) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) hp (D_ge h0 θ)
    exact mul_le_mul (s_bound l h0 m θ) h2 (div_nonneg (abs_nonneg _) (D_pos h0 h1 θ).le) (by linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = _ := by rw [sub_zero, abs_of_pos Real.pi_pos]; ring

lemma A_zero {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    ∀ k, m < k → A l k m = 0 := by
  have key : ∀ N k, m < k → |A l k m| ≤ Real.pi * ((1 + l) * ((1 + l) / (1 - l) ^ 2)) * l ^ N := by
    intro N
    induction N with
    | zero => intro k _; simpa using A_bound h0 h1 k m
    | succ N ih =>
      intro k hk
      have hJ : J l k m = 0 := by
        rw [J_eq]
        simp [show m ≠ k by omega, show m ≠ k + 1 by omega]
      have := A_rec h0 h1 k m
      rw [hJ, zero_sub] at this
      rw [this, abs_neg, abs_mul, abs_of_pos h0, pow_succ l N]
      have := mul_le_mul_of_nonneg_left (ih (k + 1) (by omega)) h0.le
      nlinarith
  intro k hk
  have ht : Filter.Tendsto (fun N : ℕ => Real.pi * ((1 + l) * ((1 + l) / (1 - l) ^ 2)) * l ^ N)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul
      (Real.pi * ((1 + l) * ((1 + l) / (1 - l) ^ 2)))
  have := ge_of_tendsto' ht (fun N => key N k hk)
  exact abs_nonpos_iff.mp this

lemma A_eq {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (n m : ℕ) :
    A l n m = if n = m then Real.pi / 2 else 0 := by
  rcases lt_trichotomy n m with h | h | h
  · rw [if_neg h.ne]
    have hmm : A l m m = Real.pi / 2 := by
      have := A_rec h0 h1 m m
      rw [A_zero h0 h1 m (m + 1) (by omega), J_eq] at this
      simpa using this
    have key : ∀ d k, k + d + 1 = m → A l k m = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have := A_rec h0 h1 k m
        have hk' : k + 1 = m := by omega
        rw [hk', J_eq, hmm] at this
        subst hk'
        simp at this
        linarith
      | succ d ih =>
        intro k hk
        have := A_rec h0 h1 k m
        rw [ih (k + 1) (by omega), J_eq] at this
        simp [show m ≠ k by omega, show m ≠ k + 1 by omega] at this
        exact this
    exact key (m - n - 1) n (by omega)
  · subst h
    have := A_rec h0 h1 n n
    rw [A_zero h0 h1 n (n + 1) (by omega), J_eq] at this
    simpa using this
  · rw [if_neg h.ne', A_zero h0 h1 m n h]

noncomputable def dens (l x : ℝ) : ℝ :=
  Real.sqrt (4 - (x - l) ^ 2) / (2 * Real.pi * (1 + l * x))

lemma denom_pos {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {x : ℝ} (hx : l - 2 ≤ x) : 0 < 1 + l * x := by
  have := mul_le_mul_of_nonneg_left hx h0.le
  nlinarith [sq_pos_of_pos (sub_pos.2 h1)]

lemma dens_outside {l x : ℝ} (hx : x ∉ Set.Icc (l - 2) (l + 2)) : dens l x = 0 := by
  unfold dens
  have : 4 - (x - l) ^ 2 ≤ 0 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h <;> nlinarith
  rw [Real.sqrt_eq_zero_of_nonpos this, zero_div]

lemma dens_nonneg {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (x : ℝ) : 0 ≤ dens l x := by
  by_cases hx : x ∈ Set.Icc (l - 2) (l + 2)
  · unfold dens
    have := denom_pos h0 h1 hx.1
    positivity
  · rw [dens_outside hx]

lemma dens_cont {l : ℝ} (h0 : 0 < l) (h1 : l < 1) : ContinuousOn (dens l) (Set.Icc (l - 2) (l + 2)) := by
  unfold dens
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
  intro x hx
  have := denom_pos h0 h1 hx.1
  positivity

lemma dens_meas (l : ℝ) : Measurable (dens l) := by
  unfold dens; fun_prop

lemma cov {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (G : ℝ → ℝ) (hG : Continuous G) :
    ∫ x, dens l x * G x
      = ∫ θ in (0:ℝ)..Real.pi, G (l + 2 * Real.cos θ) * (2 / Real.pi * Real.sin θ ^ 2 / D l θ) := by
  have hle : l - 2 ≤ l + 2 := by linarith
  have step1 : ∫ x, dens l x * G x = ∫ x in (l - 2)..(l + 2), dens l x * G x := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [dens_outside hx, zero_mul])).symm
  have hcont : ContinuousOn (fun x => dens l x * G x) (Set.Icc (l - 2) (l + 2)) :=
    (dens_cont h0 h1).mul hG.continuousOn
  have himg : (fun θ : ℝ => l + 2 * Real.cos θ) '' Set.uIcc 0 Real.pi ⊆ Set.Icc (l - 2) (l + 2) := by
    rintro _ ⟨θ, _, rfl⟩
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have hcv := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.pi)
    (f := fun θ : ℝ => l + 2 * Real.cos θ) (f' := fun θ : ℝ => -(2 * Real.sin θ))
    (g := fun x => dens l x * G x)
    (fun θ _ => by
      have := ((Real.hasDerivAt_cos θ).const_mul 2).const_add l
      have e : -(2 * Real.sin θ) = 2 * -Real.sin θ := by ring
      rw [e]; exact this)
    (Continuous.continuousOn (by fun_prop)) (hcont.mono himg)
  have e0 : l + 2 * Real.cos 0 = l + 2 := by simp
  have e1 : l + 2 * Real.cos Real.pi = l - 2 := by simp; ring
  simp only [e0, e1] at hcv
  have hs' : ∫ x in (l - 2)..(l + 2), dens l x * G x = -∫ x in (l + 2)..(l - 2), dens l x * G x := by
    rw [intervalIntegral.integral_symm (l - 2) (l + 2), neg_neg]
  rw [step1, hs', ← hcv, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun θ hθ => ?_)
  have hs : 0 ≤ Real.sin θ := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsq : 4 - (l + 2 * Real.cos θ - l) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hDD : 1 + l * (l + 2 * Real.cos θ) = D l θ := by unfold D; ring
  have hDp := D_pos h0 h1 θ
  simp only [Function.comp, dens]
  rw [hsq, Real.sqrt_sq (by linarith), hDD]
  field_simp

lemma sin_pm (x θ : ℝ) : Real.sin (x + θ) + Real.sin (x - θ) = 2 * Real.sin x * Real.cos θ := by
  rw [Real.sin_add, Real.sin_sub]; ring

lemma s_two (l : ℝ) (n : ℕ) (θ : ℝ) :
    s l (n + 2) θ + s l n θ = 2 * Real.cos θ * s l (n + 1) θ := by
  unfold s
  push_cast
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  have a1 := sin_pm (((n : ℝ) + 2) * θ) θ
  have a2 := sin_pm (((n : ℝ) + 1) * θ) θ
  rw [show ((n : ℝ) + 2) * θ + θ = ((n : ℝ) + 2 + 1) * θ by ring,
    show ((n : ℝ) + 2) * θ - θ = ((n : ℝ) + 1) * θ by ring] at a1
  rw [show ((n : ℝ) + 1) * θ + θ = ((n : ℝ) + 2) * θ by ring,
    show ((n : ℝ) + 1) * θ - θ = (n : ℝ) * θ by ring] at a2
  linear_combination a1 + l * a2

lemma p_s {l : ℝ} (p : ℕ → ℝ → ℝ) (hp0 : ∀ x, p 0 x = 1) (hp1 : ∀ x, p 1 x = x)
    (hrec : ∀ n x, x * p (n + 1) x = p (n + 2) x + l * p (n + 1) x + p n x) (θ : ℝ) :
    ∀ n, p n (l + 2 * Real.cos θ) * Real.sin θ = s l n θ ∧
      p (n + 1) (l + 2 * Real.cos θ) * Real.sin θ = s l (n + 1) θ := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [hp0, s]
    · rw [hp1]
      norm_num [s, Real.sin_two_mul]
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := hrec n (l + 2 * Real.cos θ)
    have h2 := s_two l n θ
    have : p (n + 2) (l + 2 * Real.cos θ) = 2 * Real.cos θ * p (n + 1) (l + 2 * Real.cos θ)
        - p n (l + 2 * Real.cos θ) := by linarith
    show p (n + 2) (l + 2 * Real.cos θ) * Real.sin θ = s l (n + 2) θ
    rw [this]
    linear_combination (2 * Real.cos θ) * ih.2 - ih.1 - h2

lemma p_cont {l : ℝ} (p : ℕ → ℝ → ℝ) (hp0 : ∀ x, p 0 x = 1) (hp1 : ∀ x, p 1 x = x)
    (hrec : ∀ n x, x * p (n + 1) x = p (n + 2) x + l * p (n + 1) x + p n x) :
    ∀ n, Continuous (p n) ∧ Continuous (p (n + 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · have : p 0 = fun _ => 1 := funext hp0
      rw [this]; exact continuous_const
    · have : p (0 + 1) = fun x => x := funext hp1
      rw [this]; exact continuous_id
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have : p (n + 2) = fun x => (x - l) * p (n + 1) x - p n x := by
      funext x; have := hrec n x; linarith
    show Continuous (p (n + 2))
    rw [this]
    exact ((continuous_id.sub continuous_const).mul ih.2).sub ih.1

end MO424669

theorem OMA.solution : type_of% @OMA.S_mo_424669.main := by
  intro l h0 h1 p hp0 hp1 hrec
  have pc : ∀ n, Continuous (p n) := fun n => (MO424669.p_cont p hp0 hp1 hrec n).1
  have hmeas : Measurable (fun x => ENNReal.ofReal (MO424669.dens l x)) :=
    ENNReal.measurable_ofReal.comp (MO424669.dens_meas l)
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (MO424669.dens l x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have e : ∀ x, (ENNReal.ofReal (MO424669.dens l x)).toReal = MO424669.dens l x :=
    fun x => ENNReal.toReal_ofReal (MO424669.dens_nonneg h0 h1 x)
  have hμ : ∀ G : ℝ → ℝ, ∫ x, G x ∂(volume.withDensity (fun x => ENNReal.ofReal (MO424669.dens l x)))
      = ∫ x, MO424669.dens l x * G x := by
    intro G
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    congr 1
    funext x
    rw [e, smul_eq_mul]
  have hG : ∀ n m, ∫ x, MO424669.dens l x * (p n x * p m x) = if n = m then 1 else 0 := by
    intro n m
    rw [MO424669.cov h0 h1 (fun x => p n x * p m x) ((pc n).mul (pc m))]
    have hpt : ∀ θ : ℝ, p n (l + 2 * Real.cos θ) * p m (l + 2 * Real.cos θ)
        * (2 / Real.pi * Real.sin θ ^ 2 / MO424669.D l θ)
        = 2 / Real.pi * (MO424669.s l m θ * (MO424669.s l n θ / MO424669.D l θ)) := by
      intro θ
      have a := (MO424669.p_s p hp0 hp1 hrec θ n).1
      have b := (MO424669.p_s p hp0 hp1 hrec θ m).1
      rw [← a, ← b]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    have := MO424669.A_eq h0 h1 n m
    unfold MO424669.A at this
    rw [this]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    split_ifs
    · field_simp
    · simp
  have hone : ∫ x, MO424669.dens l x = 1 := by
    have := hG 0 0
    simpa [hp0] using this
  have hprob : (volume.withDensity (fun x => ENNReal.ofReal (MO424669.dens l x))) Set.univ = 1 := by
    have h := hμ (fun _ => 1)
    simp only [mul_one, hone, integral_const, smul_eq_mul, measureReal_def] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h
  refine ⟨volume.withDensity (fun x => ENNReal.ofReal (MO424669.dens l x)), ⟨hprob⟩, rfl, ?_, ?_, ?_⟩
  · intro x
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  · intro n m
    rw [integrable_withDensity_iff hmeas hlt]
    simp_rw [e]
    have hc : ContinuousOn (fun x => p n x * p m x * MO424669.dens l x) (Set.Icc (l - 2) (l + 2)) :=
      ((pc n).mul (pc m)).continuousOn.mul (MO424669.dens_cont h0 h1)
    exact hc.integrableOn_Icc.integrable_of_forall_notMem_eq_zero
      (fun x hx => by simp [MO424669.dens_outside hx])
  · intro n m
    rw [hμ]
    exact hG n m
