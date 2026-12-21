import OMAStatements.S_mo_510146

open OMA.S_mo_510146

private lemma mo510146_phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  push_cast
  rw [add_mul, Complex.exp_add]

private lemma mo510146_phase_ne (a : ℝ) : phase a ≠ 0 := by
  exact Complex.exp_ne_zero _

private lemma mo510146_phase_one (t : ℝ) :
    phase t = 1 ↔ ∃ k : ℤ, t = k * (2 * Real.pi) := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im] using him
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma mo510146_euler_add (θ φ ψ t : ℝ) :
    euler θ φ (ψ + t) =
      ((euler θ φ ψ).1 * phase (t / 2), (euler θ φ ψ).2 * phase (t / 2)) := by
  unfold euler
  rw [show (ψ + t + φ) / 2 = (ψ + φ) / 2 + t / 2 by ring,
      show (ψ + t - φ) / 2 = (ψ - φ) / 2 + t / 2 by ring,
      mo510146_phase_add, mo510146_phase_add]
  simp only [mul_assoc]

private lemma mo510146_square {a b : ℂ} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have hh : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hh with h' | h'
  · exact Or.inl (sub_eq_zero.mp h')
  · exact Or.inr (eq_neg_of_add_eq_zero_left h')

private lemma mo510146_inv (p q : ℂ × ℂ) :
    invMap p = invMap q ↔ p = q ∨ p = -q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  constructor
  · intro h
    have ha : a ^ 2 = c ^ 2 := congrArg Prod.fst h
    have hb : b ^ 2 = d ^ 2 := congrArg (fun x => x.2.2) h
    have hab : a * b = c * d := congrArg (fun x => x.2.1) h
    by_cases hc : c = 0
    · subst c
      have ha0 : a = 0 := by simpa using ha
      subst a
      rcases mo510146_square hb with rfl | hbd
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext (by simp) hbd)
    · rcases mo510146_square ha with rfl | hac
      · exact Or.inl (Prod.ext rfl (mul_left_cancel₀ hc hab))
      · apply Or.inr
        refine Prod.ext hac (mul_left_cancel₀ hc ?_)
        change c * b = c * (-d)
        rw [hac, neg_mul] at hab
        linear_combination -hab
  · rintro (h | h)
    · exact congrArg invMap h
    · rw [h]
      simp [invMap]

theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  refine ⟨?_, ?_, ?_, mo510146_inv⟩
  · intro θ φ ψ t
    constructor
    · rw [mo510146_euler_add]
      have hfactor :
          ((euler θ φ ψ).1 * phase (t / 2), (euler θ φ ψ).2 * phase (t / 2)) =
            euler θ φ ψ ↔ phase (t / 2) = 1 := by
        constructor
        · intro h
          by_cases hcos : Real.cos (θ / 2) = 0
          · have hsin : Real.sin (θ / 2) ≠ 0 := by
              intro hs
              have hh := Real.sin_sq_add_cos_sq (θ / 2)
              simp [hs, hcos] at hh
            have hn : (euler θ φ ψ).2 ≠ 0 :=
              mul_ne_zero (by exact_mod_cast hsin) (mo510146_phase_ne _)
            apply mul_left_cancel₀ hn
            simpa only [mul_one] using congrArg Prod.snd h
          · have hn : (euler θ φ ψ).1 ≠ 0 :=
              mul_ne_zero (by exact_mod_cast hcos) (mo510146_phase_ne _)
            apply mul_left_cancel₀ hn
            simpa only [mul_one] using congrArg Prod.fst h
        · intro h
          simp [h]
      rw [hfactor, mo510146_phase_one]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩
    · rw [mo510146_euler_add, show 2 * Real.pi / 2 = Real.pi by ring]
      have hp : phase Real.pi = -1 := Complex.exp_pi_mul_I
      simp [hp]
      rfl
  · intro u ψ t hu
    have hn : ((↑(u / 2) : ℂ) * phase ψ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (ne_of_gt (show 0 < u / 2 by positivity))) (mo510146_phase_ne _)
    rw [mo510146_phase_add, ← mul_assoc, ← mo510146_phase_one]
    constructor
    · intro h
      apply mul_left_cancel₀ hn
      simpa only [mul_one] using h
    · intro h
      rw [h, mul_one]
  · intro u ψ du dψ
    calc
      _ = (du ^ 2 + u ^ 2 * dψ ^ 2) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) / 4 := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
