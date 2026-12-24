import OMAStatements.S_mo_309385
import Mathlib.Analysis.Calculus.Deriv.Inv
namespace OMA.S_mo_309385
open Filter Topology

/-- A function with a limit at `+∞` whose derivative has a limit there:
  the derivative's limit is 0. -/
theorem lim_deriv_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {M L : E} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : Tendsto g atTop (𝓝 M)) (h1 : Tendsto g' atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hε : 0 < ‖L‖ / 2 := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (h1.eventually (Metric.closedBall_mem_nhds L hε))
  have step : ∀ x, X ≤ x → ‖g (x+1) - g x - L‖ ≤ ‖L‖ / 2 := by
    intro x hx
    let φ := fun t : ℝ => g t - t • L
    have hφ : ∀ t ∈ Set.Icc x (x+1), HasDerivWithinAt φ (g' t - L) (Set.Icc x (x+1)) t := by
      intro t _
      have h2 : HasDerivAt φ (g' t - L) t := by
        have := (hg t).sub ((hasDerivAt_id t).smul_const L)
        simp only [one_smul] at this
        exact this
      exact h2.hasDerivWithinAt
    have hb : ∀ t ∈ Set.Ico x (x+1), ‖g' t - L‖ ≤ ‖L‖ / 2 := by
      intro t ht
      have := hX t (hx.trans ht.1)
      rwa [dist_eq_norm] at this
    have key := norm_image_sub_le_of_norm_deriv_le_segment' hφ hb (x+1)
      ⟨by linarith, le_rfl⟩
    have e : φ (x+1) - φ x = g (x+1) - g x - L := by
      simp only [φ, add_smul, one_smul]; abel
    rw [e] at key
    linarith
  have lim : Tendsto (fun x => ‖g (x+1) - g x - L‖) atTop (𝓝 ‖M - M - L‖) :=
    (((h0.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub h0).sub
      tendsto_const_nhds).norm
  have := le_of_tendsto lim (eventually_atTop.mpr ⟨X, step⟩)
  rw [sub_self, zero_sub, norm_neg] at this
  have : ‖L‖ ≤ 0 := by linarith
  exact hL (norm_le_zero_iff.mp this)

theorem lim_deriv_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {M L : E} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : Tendsto g atBot (𝓝 M)) (h1 : Tendsto g' atBot (𝓝 L)) : L = 0 := by
  have hd : ∀ x, HasDerivAt (fun t => g (-t)) (-g' (-x)) x := by
    intro x
    have := (hg (-x)).scomp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using this
  have := lim_deriv_top hd (h0.comp tendsto_neg_atTop_atBot)
    ((h1.comp tendsto_neg_atTop_atBot).neg)
  simpa using this

theorem system_rest {n : ℕ} {C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {R : (Fin n → ℝ) → Fin n → ℝ} {c : ℝ} {uL uR : Fin n → ℝ}
    {u v w : ℝ → Fin n → ℝ} (hC : Continuous C) (hD : Continuous D)
    (hR : Continuous R) (h : SystemFront n C D R c uL uR u v w) :
    R uL = 0 ∧ R uR = 0 := by
  obtain ⟨_, hw, he, ul, ur, vl, vr⟩ := h
  have mv : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      Matrix.mulVec p.1 p.2) := continuous_fst.matrix_mulVec continuous_snd
  have wform : w = fun θ => -(c • v θ + Matrix.mulVec (C (u θ)) (v θ) + R (u θ)) := by
    funext θ
    have := he θ
    rw [eq_neg_iff_add_eq_zero]
    rw [← this]; abel
  have lims : ∀ {F : Filter ℝ} {u0 : Fin n → ℝ}, Tendsto u F (𝓝 u0) →
      Tendsto v F (𝓝 0) →
      Tendsto (fun s => Matrix.mulVec (D (u s)) (v s)) F (𝓝 0) ∧
      Tendsto w F (𝓝 (-R u0)) := by
    intro F u0 hu hv
    constructor
    · have := (mv.tendsto (D u0, 0)).comp (((hD.tendsto u0).comp hu).prodMk_nhds hv)
      simpa [Function.comp_def] using this
    · rw [wform]
      have t1 := (mv.tendsto (C u0, 0)).comp (((hC.tendsto u0).comp hu).prodMk_nhds hv)
      have t2 := (hR.tendsto u0).comp hu
      have t3 := (hv.const_smul c).add (t1.add t2)
      have t4 := t3.neg
      simp only [Function.comp_def, Matrix.mulVec_zero, smul_zero, zero_add] at t4
      refine t4.congr (fun θ => ?_)
      abel
  obtain ⟨a1, a2⟩ := lims ul vl
  obtain ⟨b1, b2⟩ := lims ur vr
  exact ⟨neg_eq_zero.mp (lim_deriv_bot hw a1 a2), neg_eq_zero.mp (lim_deriv_top hw b1 b2)⟩

theorem scalar_rest {κ d c : ℝ} {f : ℝ → ℝ} {uL uR : ℝ} {U V W : ℝ → ℝ}
    (hd : 0 < d) (hf : Continuous f) (h : Front κ d c f uL uR U V W) :
    f uL = 0 ∧ f uR = 0 := by
  obtain ⟨_, hV, he, ul, ur, vl, vr⟩ := h
  have wform : W = fun θ => ((c + κ) * V θ - f (U θ)) / d := by
    funext θ
    have := he θ
    field_simp
    linarith
  have lims : ∀ {F : Filter ℝ} {u0 : ℝ}, Tendsto U F (𝓝 u0) → Tendsto V F (𝓝 0) →
      Tendsto W F (𝓝 (((c + κ) * 0 - f u0) / d)) := by
    intro F u0 hu hv
    rw [wform]
    exact ((hv.const_mul (c + κ)).sub ((hf.tendsto u0).comp hu)).div_const d
  have a := lim_deriv_bot hV vl (lims ul vl)
  have b := lim_deriv_top hV vr (lims ur vr)
  rw [mul_zero, zero_sub, neg_div, neg_eq_zero, div_eq_zero_iff] at a b
  exact ⟨a.resolve_right hd.ne', b.resolve_right hd.ne'⟩

/-- Energy `E = d V^2/2 + ∫_{uL}^{U} f` grows at rate `(c+κ) V^2`. -/
theorem speed_sign {κ d c : ℝ} {f : ℝ → ℝ} {uL uR : ℝ} {U V W : ℝ → ℝ}
    (hf : Continuous f) (hne : uL ≠ uR) (h : Front κ d c f uL uR U V W) :
    (0 < c + κ → 0 < ∫ s in uL..uR, f s) ∧ (c + κ = 0 → ∫ s in uL..uR, f s = 0) ∧
    (c + κ < 0 → ∫ s in uL..uR, f s < 0) := by
  obtain ⟨hU, hV, he, ul, ur, vl, vr⟩ := h
  set F : ℝ → ℝ := fun u => ∫ s in uL..u, f s with hFdef
  have hF : ∀ u, HasDerivAt F (f u) u := fun u => (hf.integral_hasStrictDerivAt uL u).hasDerivAt
  have Fc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  set E : ℝ → ℝ := fun θ => d * V θ ^ 2 / 2 + F (U θ) with hEdef
  have hE : ∀ θ, HasDerivAt E ((c + κ) * V θ ^ 2) θ := by
    intro θ
    have h1 := (((hV θ).pow 2).const_mul d).div_const 2
    have h2 := (hF (U θ)).comp θ (hU θ)
    refine (h1.add h2).congr_deriv ?_
    have := he θ
    simp only [Nat.cast_ofNat]
    linear_combination (-(V θ)) * this
  have El : Tendsto E atBot (𝓝 0) := by
    have := (((vl.pow 2).const_mul d).div_const 2).add ((Fc.tendsto uL).comp ul)
    simpa [hEdef, hFdef, Function.comp_def] using this
  have Er : Tendsto E atTop (𝓝 (F uR)) := by
    have := (((vr.pow 2).const_mul d).div_const 2).add ((Fc.tendsto uR).comp ur)
    simpa [hEdef, Function.comp_def] using this
  have Ediff : Differentiable ℝ E := fun θ => (hE θ).differentiableAt
  -- if E is constant then V = 0 and U is constant, contradicting uL ≠ uR
  have nonconst : ∀ k : ℝ, c + κ ≠ 0 → (∀ θ, E θ = k) → False := by
    intro k hs hk
    have hV0 : ∀ θ, V θ = 0 := by
      intro θ
      have h0 : HasDerivAt E 0 θ := by
        have : E = fun _ => k := funext hk
        rw [this]; exact hasDerivAt_const θ k
      have := (hE θ).unique h0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hs
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
    have Uc : ∀ θ, U θ = U 0 := fun θ =>
      is_const_of_deriv_eq_zero (fun t => (hU t).differentiableAt)
        (fun t => (hU t).deriv.trans (hV0 t)) θ 0
    have e : U = fun _ => U 0 := funext Uc
    rw [e] at ul ur
    exact hne ((tendsto_nhds_unique ul tendsto_const_nhds).trans
      (tendsto_nhds_unique ur tendsto_const_nhds).symm)
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · have mono : Monotone E := monotone_of_deriv_nonneg Ediff (fun θ => by
      rw [(hE θ).deriv]; positivity)
    have lo : ∀ θ, 0 ≤ E θ := fun θ => mono.le_of_tendsto El θ
    have hi : ∀ θ, E θ ≤ F uR := fun θ => mono.ge_of_tendsto Er θ
    rcases (le_trans (lo 0) (hi 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      refine nonconst 0 hs.ne' (fun θ => le_antisymm ?_ (lo θ))
      rw [h]; exact hi θ
  · have h0 : ∀ θ, E θ = E 0 := fun θ =>
      is_const_of_deriv_eq_zero Ediff (fun t => by rw [(hE t).deriv, hs, zero_mul]) θ 0
    have e : E = fun _ => E 0 := funext h0
    rw [e] at El Er
    exact (tendsto_nhds_unique Er tendsto_const_nhds).trans
      (tendsto_nhds_unique tendsto_const_nhds El)
  · have anti : Antitone E := antitone_of_deriv_nonpos Ediff (fun θ => by
      rw [(hE θ).deriv]; nlinarith [sq_nonneg (V θ)])
    have lo : ∀ θ, E θ ≤ 0 := fun θ => anti.ge_of_tendsto El θ
    have hi : ∀ θ, F uR ≤ E θ := fun θ => anti.le_of_tendsto Er θ
    rcases (le_trans (hi 0) (lo 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      refine nonconst 0 hs.ne (fun θ => le_antisymm (lo θ) ?_)
      rw [← h]; exact hi θ

noncomputable def wave (x : ℝ) := Real.exp x / (1 + Real.exp x)

theorem waveD (x : ℝ) : HasDerivAt wave (wave x * (1 - wave x)) x := by
  have hx := Real.exp_pos x
  have h := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1)
    (by change 1 + Real.exp x ≠ 0; positivity)
  refine h.congr_deriv ?_
  unfold wave
  field_simp

theorem wave_bot : Tendsto wave atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot
  unfold wave
  simpa [Pi.div_def, Pi.add_def] using h.div
    ((tendsto_const_nhds (x := (1:ℝ))).add h) (by norm_num)

theorem wave_top : Tendsto wave atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop Real.tendsto_exp_atTop
  have e : wave = fun x => 1 / (1 + 1 / Real.exp x) := by
    funext x
    have hx := Real.exp_pos x
    unfold wave
    field_simp
    ring
  rw [e]
  simpa [Pi.div_def, Pi.add_def] using (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add h) (by norm_num)

/-- The explicit ignition front `U θ = 1 / (1 + exp (-θ/√2))`. -/
theorem cubic_front (a κ : ℝ) :
    ∃ U V W, Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ) (cubic a) 0 1 U V W := by
  set k : ℝ := Real.sqrt 2 / 2 with hk
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have kpos : 0 < k := by rw [hk]; positivity
  let U := fun θ : ℝ => wave (k * θ)
  let V := fun θ : ℝ => k * (U θ * (1 - U θ))
  let W := fun θ : ℝ => k * (k * (U θ * (1 - U θ))) * (1 - 2 * U θ)
  have hU : ∀ θ, HasDerivAt U (V θ) θ := by
    intro θ
    have := (waveD (k * θ)).comp θ ((hasDerivAt_id θ).const_mul k)
    refine this.congr_deriv ?_
    simp only [V, U, mul_one]
    ring
  have hV : ∀ θ, HasDerivAt V (W θ) θ := by
    intro θ
    have := ((hU θ).mul ((hU θ).const_sub 1)).const_mul k
    refine this.congr_deriv ?_
    simp only [W, V]
    ring
  have Ub : Tendsto U atBot (𝓝 0) := wave_bot.comp (tendsto_id.const_mul_atBot kpos)
  have Ut : Tendsto U atTop (𝓝 1) := wave_top.comp (tendsto_id.const_mul_atTop kpos)
  refine ⟨U, V, W, hU, hV, fun θ => ?_, Ub, Ut, ?_, ?_⟩
  · simp only [V, W, cubic, hk]
    linear_combination ((1/2 - a) * U θ * (1 - U θ) / 2
      - U θ * (1 - U θ) * (1 - 2 * U θ) / 4) * s2
  · have := ((Ub.mul ((tendsto_const_nhds (x := (1:ℝ))).sub Ub)).const_mul k)
    simpa using this
  · have := ((Ut.mul ((tendsto_const_nhds (x := (1:ℝ))).sub Ut)).const_mul k)
    simpa using this

theorem cubic_integral (a : ℝ) : ∫ s in (0:ℝ)..1, cubic a s = (1 - 2 * a) / 12 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => -(x ^ 4 / 4) + (1 + a) / 3 * x ^ 3 - a / 2 * x ^ 2) (cubic a x) x := by
    intro x _
    have := ((((hasDerivAt_id x).pow 4).div_const 4).neg.add
      (((hasDerivAt_id x).pow 3).const_mul ((1 + a) / 3))).sub
      (((hasDerivAt_id x).pow 2).const_mul (a / 2))
    refine this.congr_deriv ?_
    simp only [cubic, id]
    push_cast
    ring
  have hc : Continuous (cubic a) := by unfold cubic; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

end OMA.S_mo_309385
open OMA.S_mo_309385
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_309385.main := by
  refine ⟨fun n C D R c uL uR u v w hC hD hR h => system_rest hC hD hR h, ?_, cubic_front, ?_⟩
  · intro κ d c f uL uR U V W hd hf hne h
    obtain ⟨r1, r2⟩ := scalar_rest hd hf h
    obtain ⟨p, z, m⟩ := speed_sign hf hne h
    refine ⟨r1, r2, ⟨p, fun hI => ?_⟩, ⟨z, fun hI => ?_⟩, ⟨m, fun hI => ?_⟩⟩
    · rcases lt_trichotomy (c + κ) 0 with h' | h' | h'
      · linarith [m h']
      · linarith [z h']
      · exact h'
    · rcases lt_trichotomy (c + κ) 0 with h' | h' | h'
      · linarith [m h']
      · exact h'
      · linarith [p h']
    · rcases lt_trichotomy (c + κ) 0 with h' | h' | h'
      · exact h'
      · linarith [z h']
      · linarith [p h']
  · intro a κ
    constructor
    · rintro ⟨c, U, V, W, hs, h⟩
      have hc : Continuous (cubic a) := by unfold cubic; fun_prop
      have := (speed_sign hc (by norm_num) h).1 hs
      rw [cubic_integral] at this
      linarith
    · intro ha
      obtain ⟨U, V, W, h⟩ := cubic_front a κ
      refine ⟨_, U, V, W, ?_, h⟩
      have : 0 < Real.sqrt 2 := by positivity
      have : 0 < 1/2 - a := by linarith
      simp only [sub_add_cancel]
      positivity
