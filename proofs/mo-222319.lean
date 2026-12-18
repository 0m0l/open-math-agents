import OMAStatements.S_mo_222319

open OMA.S_mo_222319

private theorem extend_scale (a b c z o k : ℝ) (m : ℕ) :
    extend a b c (k * z) (k * o) m = k * extend a b c z o m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ n =>
        rw [show n + 1 + 1 = n + 2 by omega, extend, extend,
          ih (n + 1) (by omega), ih n (by omega)]
        ring

private theorem phase_succ (j : ℕ) :
    phase (j + 2) = -phase j := by
  unfold phase
  rw [show (j + 2) / 2 = j / 2 + 1 by omega, pow_succ]
  ring

private theorem phase_residue (j : ℕ) :
    phase j = if j % 4 < 2 then 1 else -1 := by
  unfold phase
  rw [show j / 2 = (j / 4) * 2 + (j % 4) / 2 by omega, pow_add, pow_mul]
  have hq : ((-1 : ℝ) ^ (j / 4)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (j / 4) 2, pow_mul]
    norm_num
  rw [hq, one_mul]
  by_cases h : j % 4 < 2
  · rw [if_pos h, show (j % 4) / 2 = 0 by omega]
    norm_num
  · rw [if_neg h, show (j % 4) / 2 = 1 by omega]
    norm_num

private theorem reflection_residue (j : ℕ) :
    (-1 : ℝ) ^ j = if (j % 4) % 2 = 1 then -1 else 1 := by
  conv_lhs =>
    rw [show j = (j / 2) * 2 + j % 2 by omega, pow_add, pow_mul]
  have hq : ((-1 : ℝ) ^ (j / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (j / 2) 2, pow_mul]
    norm_num
  rw [hq, one_mul]
  by_cases h : (j % 4) % 2 = 1
  · rw [if_pos h, show j % 2 = 1 by omega]
    norm_num
  · rw [if_neg h, show j % 2 = 0 by omega]
    norm_num

private theorem phase_profile (a b c m : ℕ) (ht : triangle a b c) :
    wigner a b c m =
      phase (a + b + c) * profile (decide ((a + b + c) % 2 = 1)) a b c m := by
  by_cases he : (a + b + c) % 2 = 0
  · have ho : (a + b + c) % 2 ≠ 1 := by omega
    simp only [wigner, zeroMagnetic, if_pos he, profile, decide_eq_false ho, Bool.false_eq_true,
      if_false]
    rw [show firstMagnetic a b c (phase (a + b + c) * amplitude a b c) =
      phase (a + b + c) * firstMagnetic a b c (amplitude a b c) by
        unfold firstMagnetic
        ring]
    exact extend_scale _ _ _ _ _ _ _
  · have ha : 1 ≤ a := by
      by_contra! h
      have hzero : a = 0 := by omega
      subst a
      obtain ⟨_, hb, hc⟩ := ht
      have hbc : b = c := by
        simp only [Nat.cast_zero, zero_add] at hb hc
        exact_mod_cast le_antisymm hb hc
      omega
    have ho : (a + b + c) % 2 = 1 := by omega
    have hl : ((a - 1) + b + c) % 2 = 0 := by omega
    have hr : ((a + 1) + b + c) % 2 = 0 := by omega
    have hpl : phase ((a - 1) + b + c) = phase (a + b + c) := by
      unfold phase
      rw [show ((a - 1) + b + c) / 2 = (a + b + c) / 2 by omega]
    have hpr : phase ((a + 1) + b + c) = -phase (a + b + c) := by
      rw [show (a + 1) + b + c = ((a - 1) + b + c) + 2 by omega, phase_succ, hpl]
    simp only [wigner, zeroMagnetic, if_neg he, if_pos hl, if_pos hr]
    simp only [profile, ho, decide_true, if_true, hpl, hpr, Nat.cast_sub ha, Nat.cast_one,
      Nat.cast_add]
    rw [show firstAngular a b c
      (firstMagnetic ((a : ℝ) - 1) b c (phase (a + b + c) * amplitude ((a : ℝ) - 1) b c))
      (firstMagnetic ((a : ℝ) + 1) b c (-phase (a + b + c) * amplitude ((a : ℝ) + 1) b c)) =
      phase (a + b + c) * firstAngular a b c
        (firstMagnetic ((a : ℝ) - 1) b c (amplitude ((a : ℝ) - 1) b c))
        (-firstMagnetic ((a : ℝ) + 1) b c (amplitude ((a : ℝ) + 1) b c)) by
        unfold firstAngular firstMagnetic
        ring]
    have hs := extend_scale (a : ℝ) (b : ℝ) (c : ℝ) 0
      (firstAngular (a : ℝ) (b : ℝ) (c : ℝ)
        (firstMagnetic ((a : ℝ) - 1) (b : ℝ) (c : ℝ) (amplitude ((a : ℝ) - 1) (b : ℝ) (c : ℝ)))
        (-firstMagnetic ((a : ℝ) + 1) (b : ℝ) (c : ℝ)
          (amplitude ((a : ℝ) + 1) (b : ℝ) (c : ℝ))))
      (phase (a + b + c)) m
    simpa using hs

private theorem gamma_cont {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma (fun n hn ↦ by
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)).continuousAt

private theorem amplitude_cont (a b x : ℝ) (h : triangle a b x) :
    ContinuousAt (fun y ↦ amplitude a b y) x := by
  obtain ⟨ha, hb, hc⟩ := h
  have hj : 0 ≤ a + b + x := by linarith
  have hf₁ : ContinuousAt (fun y : ℝ ↦ a + b + y - 2 * a + 1) x := by fun_prop
  have hf₂ : ContinuousAt (fun y : ℝ ↦ a + b + y - 2 * b + 1) x := by fun_prop
  have hf₃ : ContinuousAt (fun y : ℝ ↦ a + b + y - 2 * y + 1) x := by fun_prop
  have hf₄ : ContinuousAt (fun y : ℝ ↦ a + b + y + 2) x := by fun_prop
  have hf₅ : ContinuousAt (fun y : ℝ ↦ (a + b + y) / 2 + 1) x := by fun_prop
  have hf₆ : ContinuousAt (fun y : ℝ ↦ (a + b + y) / 2 - a + 1) x := by fun_prop
  have hf₇ : ContinuousAt (fun y : ℝ ↦ (a + b + y) / 2 - b + 1) x := by fun_prop
  have hf₈ : ContinuousAt (fun y : ℝ ↦ (a + b + y) / 2 - y + 1) x := by fun_prop
  have h₁ : ContinuousAt (fun y : ℝ ↦ Real.Gamma (a + b + y - 2 * a + 1)) x :=
    (gamma_cont (show 0 < a + b + x - 2 * a + 1 by linarith)).comp_of_eq hf₁ rfl
  have h₂ : ContinuousAt (fun y : ℝ ↦ Real.Gamma (a + b + y - 2 * b + 1)) x :=
    (gamma_cont (show 0 < a + b + x - 2 * b + 1 by linarith)).comp_of_eq hf₂ rfl
  have h₃ : ContinuousAt (fun y : ℝ ↦ Real.Gamma (a + b + y - 2 * y + 1)) x :=
    (gamma_cont (show 0 < a + b + x - 2 * x + 1 by linarith)).comp_of_eq hf₃ rfl
  have h₄ : ContinuousAt (fun y : ℝ ↦ Real.Gamma (a + b + y + 2)) x :=
    (gamma_cont (show 0 < a + b + x + 2 by linarith)).comp_of_eq hf₄ rfl
  have h₅ : ContinuousAt (fun y : ℝ ↦ Real.Gamma ((a + b + y) / 2 + 1)) x :=
    (gamma_cont (show 0 < (a + b + x) / 2 + 1 by linarith)).comp_of_eq hf₅ rfl
  have h₆ : ContinuousAt (fun y : ℝ ↦ Real.Gamma ((a + b + y) / 2 - a + 1)) x :=
    (gamma_cont (show 0 < (a + b + x) / 2 - a + 1 by linarith)).comp_of_eq hf₆ rfl
  have h₇ : ContinuousAt (fun y : ℝ ↦ Real.Gamma ((a + b + y) / 2 - b + 1)) x :=
    (gamma_cont (show 0 < (a + b + x) / 2 - b + 1 by linarith)).comp_of_eq hf₇ rfl
  have h₈ : ContinuousAt (fun y : ℝ ↦ Real.Gamma ((a + b + y) / 2 - y + 1)) x :=
    (gamma_cont (show 0 < (a + b + x) / 2 - x + 1 by linarith)).comp_of_eq hf₈ rfl
  have hden₁ : Real.Gamma (a + b + x + 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hden₂ : Real.Gamma ((a + b + x) / 2 - a + 1) *
      Real.Gamma ((a + b + x) / 2 - b + 1) *
      Real.Gamma ((a + b + x) / 2 - x + 1) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
  exact (((h₁.mul h₂).mul h₃).div h₄ hden₁).sqrt.mul
    (h₅.div ((h₆.mul h₇).mul h₈) hden₂)

private theorem weight_pos (b c k : ℝ) (hk : 0 ≤ k) (hb : k < b) (hc : k < c) :
    0 < magneticWeight b c k := by
  unfold magneticWeight
  exact Real.sqrt_pos_of_pos
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))

private theorem magnetic_cont (a b x : ℝ) (hb : 0 < b) (hx : 0 < x)
    {z : ℝ → ℝ} (hz : ContinuousAt z x) :
    ContinuousAt (fun y ↦ firstMagnetic a b y (z y)) x := by
  unfold firstMagnetic
  apply ContinuousAt.div
  · exact (by unfold diagonal; fun_prop : ContinuousAt (fun y ↦ diagonal a b y 0) x).mul hz
  · unfold magneticWeight
    fun_prop
  · exact ne_of_gt (mul_pos (by norm_num) (weight_pos _ _ _ le_rfl hb hx))

private theorem angular_cont (a b x : ℝ) (_ha : 0 ≤ a)
    {l r : ℝ → ℝ} (hl : ContinuousAt l x) (hr : ContinuousAt r x) :
    ContinuousAt (fun y ↦ firstAngular a b y (l y) (r y)) x := by
  unfold firstAngular
  have h (u : ℝ) : ContinuousAt (fun y ↦ angularWeight b y u) x := by
    unfold angularWeight
    fun_prop
  exact (((h a).mul hl).add ((h (a + 1)).mul hr)).div_const _

private theorem extend_cont (a b x : ℝ) {z o : ℝ → ℝ}
    (hz : ContinuousAt z x) (ho : 1 ≤ b → 1 ≤ x → ContinuousAt o x)
    (m : ℕ) (hb : (m : ℝ) ≤ b) (hx : (m : ℝ) ≤ x) :
    ContinuousAt (fun y ↦ extend a b y (z y) (o y) m) x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact hz
    | succ m =>
      cases m with
      | zero => exact ho (by simpa using hb) (by simpa using hx)
      | succ n =>
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simp only [Nat.cast_succ] at hb hx
        have h₁ := ih (n + 1) (by omega) (by push_cast; linarith)
          (by push_cast; linarith)
        have h₀ := ih n (by omega) (by linarith) (by linarith)
        change ContinuousAt (fun y ↦
          (diagonal a b y (n + 1) * extend a b y (z y) (o y) (n + 1) -
            magneticWeight b y n * extend a b y (z y) (o y) n) /
              magneticWeight b y (n + 1)) x
        have hd : ContinuousAt (fun y ↦ diagonal a b y (n + 1)) x := by
          unfold diagonal
          fun_prop
        have hw (k : ℝ) : ContinuousAt (fun y ↦ magneticWeight b y k) x := by
          unfold magneticWeight
          fun_prop
        exact ((hd.mul h₁).sub ((hw n).mul h₀)).div (hw (n + 1))
          (ne_of_gt (weight_pos _ _ _ (by linarith) (by linarith) (by linarith)))

theorem OMA.solution : type_of% @OMA.S_mo_222319.main := by
  constructor
  · intro a b c m ht _ _
    dsimp only [branch]
    rw [signedWigner, phase_profile a b c _ ht, phase_residue, reflection_residue]
    rw [show (a + b + c) % 2 = ((a + b + c) % 4) % 2 by omega]
    by_cases hm : m < 0 <;> by_cases hr : (a + b + c) % 4 % 2 = 1 <;>
      simp [hm, hr]
  · intro a b m odd x ha hb hx ht hs
    cases odd
    · simp only [profile, Bool.false_eq_true, if_false]
      have h := amplitude_cont a b x ht
      exact extend_cont a b x h (fun hb' hx' ↦ magnetic_cont a b x
        (by linarith) (by linarith) h) m hb hx
    · simp only [profile, if_true]
      have ⟨hl, hr⟩ := hs rfl
      apply extend_cont a b x continuousAt_const _ m hb hx
      intro hb' hx'
      exact angular_cont a b x ha
        (magnetic_cont (a - 1) b x (by linarith) (by linarith) (amplitude_cont _ _ _ hl))
        (magnetic_cont (a + 1) b x (by linarith) (by linarith) (amplitude_cont _ _ _ hr)).neg
