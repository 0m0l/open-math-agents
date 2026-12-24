import OMAStatements.S_mo_382980

open OMA.S_mo_382980 Filter MeasureTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_382980.main := by
  rintro ⟨Φ, H, hU, _⟩
  let v : ℝ → ℂ := fun x => (1 / 2 : ℂ) * (1 + u x)
  have hv (x : ℝ) : ‖v x‖ = |Real.cos x| := by
    have e : v x = Complex.exp (x * Complex.I) * Real.cos x := by
      simp only [v, u, Complex.ofReal_cos, Complex.cos, Complex.exp_neg, neg_mul]
      field_simp [Complex.exp_ne_zero]; ring
    rw [e, norm_mul, Complex.norm_real]; simp [Complex.norm_exp]
  have h1 (n : ℕ) (x : ℝ) : ‖v x ^ n‖ ≤ 1 := by
    rw [norm_pow, hv]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x)
  have hB {f : ℝ → ℂ} {C : ℝ} (hc : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) : B f :=
    ⟨hc.aestronglyMeasurable, C, .of_forall hb⟩
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have bu : B u := hB cu (C := 1) fun x => by simp [u, Complex.norm_exp]
  have bv : B v := hB cv (C := 1) fun x => by simpa using h1 1 x
  have bpow (n : ℕ) : B (fun x => v x ^ n) := hB (cv.pow n) (h1 n)
  have hV : Φ (fun _ => v) = 1 := by
    let w : A := (fun _ _ => (1 : ℂ)) + fun _ => u
    have bc (a : ℂ) : ∀ _ : Bool, B (fun _ => a) := fun _ => hB continuous_const fun _ => le_rfl
    have bw : ∀ b : Bool, B (w b) := fun _ =>
      hB (continuous_const.add cu) (C := 2) fun x => by
        show ‖(1 : ℂ) + u x‖ ≤ 2
        exact (norm_add_le _ _).trans (by simp [u, Complex.norm_exp]; norm_num)
    rw [show (fun _ : Bool => v) = (fun _ _ => (1 / 2 : ℂ)) * w from rfl,
      H.mul_eq _ _ (bc _) bw, H.add_eq _ _ (bc _) (fun _ => bu), H.const_eq, H.const_eq, hU]
    ext b; simp; norm_num
  have hp (n : ℕ) : Φ (fun _ x => v x ^ n) = 1 := by
    induction n with
    | zero => simp only [pow_zero]; exact H.const_eq 1
    | succ n ih =>
      have e : (fun (_ : Bool) x => v x ^ (n + 1)) = (fun _ x => v x ^ n) * fun _ => v := by
        ext _ x; exact pow_succ _ _
      rw [e, H.mul_eq _ _ (fun _ => bpow n) (fun _ => bv), ih, hV, one_mul]
  have lim := H.normal (fun n _ x => v x ^ n) (fun n _ => bpow n)
    ⟨1, fun n _ => .of_forall (h1 n)⟩ (fun _ => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      rw [hv]
      nlinarith [Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2, Real.sin_sq_add_cos_sq x,
        sq_abs (Real.cos x), abs_nonneg (Real.cos x)]) false
  simp [hp] at lim
