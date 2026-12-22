import OMAStatements.S_mo_238796

open OMA.S_mo_238796 Filter

lemma toL (a : ℕ → ℂ) (σ : ℝ) (F : ℝ → ℂ)
    (h : ∀ x : ℝ, σ < x →
        HasSum (fun n : ℕ => a n / (((n + 1 : ℕ) : ℂ)) ^ (x : ℂ)) (F x)) :
    ∃ f : ℕ → ℂ, LSeries.abscissaOfAbsConv f < ⊤ ∧ (∀ x : ℝ, σ < x → LSeries f x = F x)
      ∧ (∀ n, f (n + 1) = a n) ∧ f 0 = 0 := by
  refine ⟨fun n => if n = 0 then 0 else a (n - 1), ?_, ?_, ?_, ?_⟩
  · have hs : LSeriesSummable (fun n => if n = 0 then 0 else a (n - 1)) ((σ + 1 : ℝ) : ℂ) := by
      have h1 := (h (σ + 1) (by linarith)).summable
      unfold LSeriesSummable
      rw [← summable_nat_add_iff 1]
      refine h1.congr fun n => ?_
      simp [LSeries.term]
    exact lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le hs) (EReal.coe_lt_top _)
  · intro x hx
    have h1 := h x hx
    unfold LSeries
    have h2 : HasSum (fun n => LSeries.term (fun n => if n = 0 then 0 else a (n - 1)) (x : ℂ) n)
        (F x) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [LSeries.term] using h1
    exact h2.tsum_eq
  · intro n
    simp
  · simp

lemma exp_pos_case (f : ℕ → ℂ) (σ : ℝ) (hf : LSeries.abscissaOfAbsConv f < ⊤)
    (h : ∀ x : ℝ, σ < x → LSeries f x = Complex.exp (x : ℂ)) : False := by
  have ht := LSeries.tendsto_atTop hf
  have hb : Tendsto (fun x : ℝ => ‖LSeries f x‖) atTop (nhds ‖f 1‖) := ht.norm
  have hev : (fun x : ℝ => ‖LSeries f x‖) =ᶠ[atTop] fun x => Real.exp x := by
    filter_upwards [eventually_gt_atTop σ] with x hx
    rw [h x hx, Complex.norm_exp]
    simp
  have h2 : Tendsto (fun x : ℝ => Real.exp x) atTop (nhds ‖f 1‖) := hb.congr' hev
  exact not_tendsto_atTop_of_tendsto_nhds h2 Real.tendsto_exp_atTop

lemma norm_term (n : ℕ) (x : ℝ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (x : ℂ) * Complex.exp (-(x : ℂ))‖
      = (((n : ℝ) + 1) * Real.exp (-1)) ^ x := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
  simp

lemma exp_neg_case (f : ℕ → ℂ) (σ : ℝ) (hf : LSeries.abscissaOfAbsConv f < ⊤) (hf0 : f 0 = 0)
    (h : ∀ x : ℝ, σ < x → LSeries f x = Complex.exp (-(x : ℂ))) : False := by
  have key : ∀ n : ℕ, (∀ m ≤ n, f m = 0) →
      Tendsto (fun x : ℝ => ((n + 1 : ℕ) : ℂ) ^ (x : ℂ) * Complex.exp (-(x : ℂ))) atTop
        (nhds (f (n + 1))) := by
    intro n hn
    have := LSeries.tendsto_cpow_mul_atTop hn hf
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop σ] with x hx
    rw [h x hx]
    push_cast
    rfl
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hexp : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hm : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have small : ∀ n : ℕ, (∀ m ≤ n, f m = 0) → ((n : ℝ) + 1) * Real.exp (-1) < 1 →
      f (n + 1) = 0 := by
    intro n hn hc
    have k := (key n hn).norm
    have k2 : Tendsto (fun x : ℝ => ‖((n + 1 : ℕ) : ℂ) ^ (x : ℂ) * Complex.exp (-(x : ℂ))‖)
        atTop (nhds 0) := by
      simp_rw [norm_term]
      have hp : 0 < ((n : ℝ) + 1) * Real.exp (-1) := by positivity
      exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hc
    have := tendsto_nhds_unique k k2
    simpa using this
  have f1 : f 1 = 0 := small 0 (fun m hm => by
      have : m = 0 := by omega
      subst this
      exact hf0) (by
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [hexp]
    exact inv_lt_one_of_one_lt₀ (by linarith))
  have f2 : f 2 = 0 := small 1 (fun m hm => by
      interval_cases m
      · exact hf0
      · exact f1) (by
    push_cast
    nlinarith [hm, Real.exp_pos (-1)])
  have k := (key 2 (fun m hm => by
      interval_cases m
      · exact hf0
      · exact f1
      · exact f2)).norm
  have k2 : Tendsto (fun x : ℝ => ‖((2 + 1 : ℕ) : ℂ) ^ (x : ℂ) * Complex.exp (-(x : ℂ))‖)
      atTop atTop := by
    simp_rw [norm_term]
    refine tendsto_rpow_atTop_of_base_gt_one _ ?_
    push_cast
    nlinarith [hm, Real.exp_pos (-1)]
  exact not_tendsto_atTop_of_tendsto_nhds k k2

theorem OMA.solution : type_of% @OMA.S_mo_238796.main := by
  intro a σ
  constructor
  · intro h
    obtain ⟨f, hf, hL, -, -⟩ := toL a σ (fun x => Complex.exp (x : ℂ)) h
    exact exp_pos_case f σ hf hL
  · intro h
    obtain ⟨f, hf, hL, -, hf0⟩ := toL a σ (fun x => Complex.exp (-(x : ℂ))) h
    exact exp_neg_case f σ hf hf0 hL
