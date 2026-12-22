import OMAStatements.S_mo_345205

-- Problem: A holomorphic map into a Hilbert space with prescribed orthogonality
-- Upstream: formal-conjectures statements/mo-345205.lean:0 (declaration OMA.S_mo_345205.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345205.main) := by
  intro h
  let X : Set (Fin 2 → ℂ) := {p | ¬ (‖p 0‖ = 1 ∧ p 1 = 0)}
  let L : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ :=
    fun p q => (1 - p 0 * star (q 0)) ^ 2 + p 1 * star (q 1)
  have hX_open : IsOpen X := by
    rw [show X = ({p : Fin 2 → ℂ | ‖p 0‖ = 1} ∩ {p : Fin 2 → ℂ | p 1 = 0})ᶜ by
      ext p; simp [X, not_and]]
    exact ((isClosed_eq (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      (isClosed_eq (continuous_apply 1) continuous_const)).isOpen_compl
  have h_seg : ∀ (a0 b0 a1 b1 : ℂ)
      (hmid : ∀ t : unitInterval,
        (fun i : Fin 2 => if i = 0 then (1 - (t : ℂ)) * a0 + (t : ℂ) * b0
          else (1 - (t : ℂ)) * a1 + (t : ℂ) * b1) ∈ X),
      JoinedIn X (fun i : Fin 2 => if i = 0 then a0 else a1)
        (fun i : Fin 2 => if i = 0 then b0 else b1) := by
    intro a0 b0 a1 b1 hmid
    refine ⟨{
      toFun := fun t i => if i = 0 then (1 - (t : ℂ)) * a0 + (t : ℂ) * b0
        else (1 - (t : ℂ)) * a1 + (t : ℂ) * b1
      continuous_toFun := continuous_pi fun i => by
        by_cases hi : i = 0
        · simp only [if_pos hi]; fun_prop
        · simp only [if_neg hi]; fun_prop
      source' := by ext i; fin_cases i <;> simp
      target' := by ext i; fin_cases i <;> simp }, hmid⟩
  have hX_conn : IsConnected X := by
    refine IsPathConnected.isConnected ⟨![0, 1], by simp [X], fun p hp => ?_⟩
    have hp_eq : p = fun i : Fin 2 => if i = 0 then p 0 else p 1 := by
      ext i; fin_cases i <;> rfl
    have h01_eq : (![0, 1] : Fin 2 → ℂ) = fun i : Fin 2 => if i = 0 then 0 else 1 := by
      ext i; fin_cases i <;> rfl
    rw [hp_eq, h01_eq]
    apply JoinedIn.symm
    by_cases hp1 : p 1 = 0
    · have hp0 : ‖p 0‖ ≠ 1 := fun h1 => hp ⟨h1, hp1⟩
      have h1 : JoinedIn X (fun i : Fin 2 => if i = 0 then p 0 else p 1)
          (fun i : Fin 2 => if i = 0 then p 0 else 1) := by
        refine h_seg _ _ _ _ fun t ⟨hnorm, _⟩ => ?_
        simp only [Fin.isValue, ↓reduceIte] at hnorm
        apply hp0
        rwa [show (1 - (t : ℂ)) * p 0 + (t : ℂ) * p 0 = p 0 by ring] at hnorm
      have h2 : JoinedIn X (fun i : Fin 2 => if i = 0 then p 0 else 1)
          (fun i : Fin 2 => if i = 0 then 0 else 1) := by
        refine h_seg _ _ _ _ fun t ⟨_, hzero⟩ => ?_
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hzero
        have : (1 - (t : ℂ)) * 1 + (t : ℂ) * 1 = 1 := by ring
        rw [this] at hzero
        exact one_ne_zero hzero
      exact h1.trans h2
    · have h1 : JoinedIn X (fun i : Fin 2 => if i = 0 then p 0 else p 1)
          (fun i : Fin 2 => if i = 0 then 0 else p 1) := by
        refine h_seg _ _ _ _ fun t ⟨_, hzero⟩ => ?_
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hzero
        apply hp1
        calc p 1 = (1 - (t : ℂ)) * p 1 + (t : ℂ) * p 1 := by ring
          _ = 0 := hzero
      have h2 : JoinedIn X (fun i : Fin 2 => if i = 0 then 0 else p 1)
          (fun i : Fin 2 => if i = 0 then 0 else 1) := by
        refine h_seg _ _ _ _ fun t ⟨hnorm, _⟩ => ?_
        simp only [Fin.isValue, ↓reduceIte] at hnorm
        have : (1 - (t : ℂ)) * 0 + (t : ℂ) * 0 = 0 := by ring
        rw [this, norm_zero] at hnorm
        norm_num at hnorm
      exact h1.trans h2
  have hL_pos : ∀ x ∈ X, 0 < (L x x).re := by
    intro x hx
    have hre : (L x x).re = (1 - ‖x 0‖ ^ 2) ^ 2 + ‖x 1‖ ^ 2 := by
      have h0 : x 0 * starRingEnd ℂ (x 0) = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : x 1 * starRingEnd ℂ (x 1) = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hL : L x x = (((1 - ‖x 0‖ ^ 2) ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
        change (1 - x 0 * starRingEnd ℂ (x 0)) ^ 2 + x 1 * starRingEnd ℂ (x 1) = _
        rw [h0, h1]
        push_cast
        ring
      rw [hL, Complex.ofReal_re]
    rw [hre]
    by_contra hle
    have hle' : (1 - ‖x 0‖ ^ 2) ^ 2 + ‖x 1‖ ^ 2 ≤ 0 := le_of_not_gt hle
    have ha : (1 - ‖x 0‖ ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - ‖x 0‖ ^ 2), sq_nonneg ‖x 1‖]
    have hb : ‖x 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg (1 - ‖x 0‖ ^ 2), sq_nonneg ‖x 1‖]
    have ha' : 1 - ‖x 0‖ ^ 2 = 0 := sq_eq_zero_iff.mp ha
    have hx0 : ‖x 0‖ = 1 := by nlinarith [norm_nonneg (x 0)]
    have hx1 : x 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hb)
    exact hx ⟨hx0, hx1⟩
  have hL_symm : ∀ x ∈ X, ∀ y ∈ X, L y x = star (L x y) := by
    intro x _ y _
    dsimp [L]
    simp [mul_comm]
  have hL_diff : ∀ y ∈ X, DifferentiableOn ℂ (fun x => L x y) X := by
    intro y _
    refine Differentiable.differentiableOn ?_
    dsimp [L]
    fun_prop
  obtain ⟨H, _, _, hComplete, f, hf_diff, hf_ne, hf_ortho⟩ :=
    h 2 X L hX_open hX_conn hL_pos hL_symm hL_diff
  let g : ℂ → H := fun z => Real.circleAverage (fun w => f ![z, w]) 0 1
  have hg_cont : Continuous g := by
    dsimp [g]
    simp_rw [Real.circleAverage_def]
    refine Continuous.smul continuous_const ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
    have hcomp : Continuous (fun p : ℂ × ℝ => f ![p.1, circleMap 0 1 p.2]) := by
      have hvec : Continuous (fun p : ℂ × ℝ => ![p.1, circleMap 0 1 p.2]) := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact continuous_fst
        · exact (continuous_circleMap 0 1).comp continuous_snd
      exact continuousOn_univ.mp (hf_diff.continuousOn.comp hvec.continuousOn fun p _ => by simp [X])
    exact hcomp
  have hg_eq : ∀ z : ℂ, ‖z‖ ≠ 1 → g z = f ![z, 0] := by
    intro z hz
    have hdiff : Differentiable ℂ (fun w => f ![z, w]) := by
      intro w
      have hmem : ![z, w] ∈ X := by simp [X, hz]
      have hfd : DifferentiableAt ℂ f ![z, w] :=
        hf_diff.differentiableAt (hX_open.mem_nhds hmem)
      refine hfd.comp w ?_
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · exact differentiableAt_const z
      · exact differentiableAt_id
    have hdco : DiffContOnCl ℂ (fun w => f ![z, w]) (Metric.ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact hdiff.diffContOnCl
    exact hdco.circleAverage
  have hg_sphere : ∀ u : ℂ, ‖u‖ = 1 → g u = 0 := by
    intro u hu
    let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hr_pos : ∀ k, 0 < r k := fun k => by
      dsimp [r]; have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
        gcongr; linarith
      linarith
    have hr_lt : ∀ k, r k < 1 := fun k => by
      dsimp [r]; have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have h_inner_k : ∀ k : ℕ, inner ℂ (g ((r k : ℂ) * u)) (g (((r k)⁻¹ : ℂ) * u)) = 0 := by
      intro k
      have hk1 : ‖(r k : ℂ) * u‖ ≠ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le, hu, mul_one]
        exact (hr_lt k).ne
      have hk2 : ‖((r k)⁻¹ : ℂ) * u‖ ≠ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le, hu, mul_one]
        exact (one_lt_inv₀ (hr_pos k)).mpr (hr_lt k) |>.ne'
      rw [hg_eq _ hk1, hg_eq _ hk2]
      rw [hf_ortho _ (by simpa [X] using hk1) _ (by simpa [X] using hk2)]
      dsimp [L]
      have hprod : ((r k : ℂ) * u) * star (((r k)⁻¹ : ℂ) * u) = 1 := by
        have hur : u * star u = 1 := by
          change u * starRingEnd ℂ u = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
          norm_num
        calc ((r k : ℂ) * u) * star (((r k)⁻¹ : ℂ) * u)
            = ((r k : ℂ) * ((r k)⁻¹ : ℂ)) * (u * star u) := by
              simp [star_mul]; ring
          _ = 1 * 1 := by
              rw [hur]
              congr 1
              norm_cast
              exact mul_inv_cancel₀ (hr_pos k).ne'
          _ = 1 := one_mul 1
      change ((r k : ℂ) * u) * starRingEnd ℂ (((r k)⁻¹ : ℂ) * u) = 1 at hprod
      rw [hprod]
      ring
    have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)) using 2
      · simp [r]; ring
      · norm_num
    have hz1 : Filter.Tendsto (fun k => (r k : ℂ) * u) Filter.atTop (nhds u) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).mul tendsto_const_nhds
    have hz2 : Filter.Tendsto (fun k => ((r k)⁻¹ : ℂ) * u) Filter.atTop (nhds u) := by
      have hinv : Filter.Tendsto (fun k => (r k)⁻¹) Filter.atTop (nhds 1) := by
        simpa using hr_tendsto.inv₀ one_ne_zero
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul tendsto_const_nhds
    have h_inner_tendsto : Filter.Tendsto
        (fun k => inner ℂ (g ((r k : ℂ) * u)) (g (((r k)⁻¹ : ℂ) * u)))
        Filter.atTop (nhds (inner ℂ (g u) (g u))) :=
      ((hg_cont.continuousAt.tendsto.comp hz1).inner (hg_cont.continuousAt.tendsto.comp hz2))
    have h_eq0 : inner ℂ (g u) (g u) = (0 : ℂ) :=
      tendsto_nhds_unique h_inner_tendsto (by simp [h_inner_k])
    exact inner_self_eq_zero.mp h_eq0
  have hg_diff_ball : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hf0 : DifferentiableOn ℂ (fun z : ℂ => f ![z, 0]) (Metric.ball 0 1) := by
      intro z hz
      have hz1 : ‖z‖ ≠ 1 := (mem_ball_zero_iff.mp hz).ne
      have hmem : ![z, 0] ∈ X := by simp [X, hz1]
      have hfd : DifferentiableAt ℂ f ![z, 0] := hf_diff.differentiableAt (hX_open.mem_nhds hmem)
      refine (hfd.comp z ?_).differentiableWithinAt
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · exact differentiableAt_id
      · exact differentiableAt_const 0
    refine hf0.congr fun z hz => ?_
    have hz1 : ‖z‖ ≠ 1 := (mem_ball_zero_iff.mp hz).ne
    exact hg_eq z hz1
  have hg_dco : DiffContOnCl ℂ g (Metric.ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact ⟨hg_diff_ball, hg_cont.continuousOn⟩
  have hg0_eq : g 0 = 0 := by
    have h0_fn : ∀ θ : ℝ, g (circleMap 0 1 θ) = 0 :=
      fun θ => hg_sphere _ (by simp)
    rw [← hg_dco.circleAverage, Real.circleAverage_def]
    simp [h0_fn]
  have h0_mem : ![0, 0] ∈ X := by simp [X]
  apply hf_ne ![0, 0] h0_mem
  rw [← hg_eq 0 (by simp)]
  exact hg0_eq
