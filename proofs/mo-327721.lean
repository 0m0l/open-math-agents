import OMAStatements.S_mo_327721
import Mathlib

open OMA.S_mo_327721 Complex

lemma OMA.chart_deriv_327721 (w : ℂ) (hw : 1 - w ≠ 0) :
    HasDerivAt chart (I * 2 / (1 - w) ^ 2) w := by
  have h1 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
  have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) w := (hasDerivAt_id w).const_sub 1
  have h3 := (h1.div h2 hw).const_mul I
  unfold chart
  refine (h3.congr_deriv ?_)
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_327721.main := by
  intro V L c
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [V]
  · ext ⟨a, b⟩
    simp only [Set.mem_range, Prod.mk.injEq, L, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, rfl, rfl⟩; exact ⟨rfl, exp_ne_zero s⟩
    · rintro ⟨rfl, hb⟩; exact ⟨log b, rfl, exp_log hb⟩
  · intro s
    refine ⟨?_, ?_⟩
    · simp only [V, I_sq]; norm_num; exact hasDerivAt_const s I
    · exact hasDerivAt_exp s
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only at ha hb
    subst ha
    refine ⟨?_, ?_⟩
    · intro h; exact hb (congrArg Prod.snd h)
    · simp
  · simp [chart]
  · have := OMA.chart_deriv_327721 0 (by simp)
    convert this using 1; simp [mul_comm]
  · set k : ℂ := exp (-(4 * Real.pi : ℝ)) with hk
    have hk1 : ‖k‖ < 1 := by
      rw [hk, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.exp_lt_one_iff]; linarith
    refine ⟨fun u t => chart (u * exp (-(4 * Real.pi : ℂ) * t)), fun u t => exp (c * t), k,
      hk1, exp_ne_zero _, ?_⟩
    intro u hu
    have hden : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 1 - u * exp (-(4 * Real.pi : ℂ) * t) ≠ 0 := by
      intro t ht h0
      have : ‖u * exp (-(4 * Real.pi : ℂ) * t)‖ < 1 := by
        rw [norm_mul, norm_exp]
        have : (-(4 * Real.pi : ℂ) * (t : ℂ)).re = -(4 * Real.pi * t) := by simp
        rw [this]
        have : Real.exp (-(4 * Real.pi * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [ht.1]
        calc ‖u‖ * Real.exp (-(4 * Real.pi * t)) ≤ ‖u‖ * 1 :=
              mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact hu
      have h1 : u * exp (-(4 * Real.pi : ℂ) * t) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1] at this; simp at this
    refine ⟨by simp, by simp, ?_, by simp [c, Complex.exp_two_pi_mul_I], ?_, ?_⟩
    · simp only [hk]; congr 1; push_cast; ring
    · intro hu0 heq
      simp only [mul_zero, Complex.exp_zero, mul_one] at heq
      have h0 : 1 - u ≠ 0 := by
        intro h; have : u = 1 := (sub_eq_zero.mp h).symm; rw [this] at hu; simp at hu
      have h1 : 1 - u * exp (-(4 * Real.pi : ℂ) * 1) ≠ 0 := hden 1 ⟨by norm_num, le_rfl⟩
      unfold chart at heq
      simp only [mul_one] at h1
      field_simp at heq
      have : u * (exp (-(4 * Real.pi : ℂ)) - 1) = 0 := by linear_combination heq / 2
      rcases mul_eq_zero.mp this with h | h
      · exact hu0 h
      · have : exp (-(4 * Real.pi : ℂ)) = 1 := sub_eq_zero.mp h
        have h2 := congrArg (‖·‖) this
        simp only [norm_exp, norm_one] at h2
        simp at h2 <;> linarith
    · intro t ht
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro hu0; subst hu0; simp [chart]
      · have hg : HasDerivAt (fun s : ℂ => u * exp (-(4 * Real.pi : ℂ) * s))
            (u * (exp (-(4 * Real.pi : ℂ) * t) * (-(4 * Real.pi : ℂ)))) (t : ℂ) := by
          have := ((hasDerivAt_id (t : ℂ)).const_mul (-(4 * Real.pi : ℂ))).cexp.const_mul u
          simpa using this
        have := (OMA.chart_deriv_327721 _ (hden t ht)).comp (t : ℂ) hg
        refine this.congr_deriv ?_
        simp only [V, c, chart]
        have hd := hden t ht
        field_simp
        rw [I_sq]
        have hd' : 1 - u * cexp (-(4 * (Real.pi : ℂ) * (t : ℂ))) ≠ 0 := by
          convert hd using 3; ring
        field_simp
        ring
      · have := ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
        refine this.congr_deriv ?_
        simp only [V, id]; ring
