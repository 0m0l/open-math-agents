import OMAStatements.S_mo_372338
import Mathlib

open OMA.S_mo_372338 Complex

theorem mo372338_unit (z : S3) : Complex.normSq z.1.1 + Complex.normSq z.1.2 = 1 := z.2

theorem mo372338_fib (s t : S3) (h : hopf t = hopf s) :
    ∃ θ : ℝ, t.1 = (exp (θ * I) * s.1.1, exp (θ * I) * s.1.2) := by
  obtain ⟨⟨a, b⟩, hs⟩ := s
  obtain ⟨⟨c, d⟩, ht⟩ := t
  simp only [hopf, Prod.mk.injEq] at h hs ht ⊢
  obtain ⟨h1, h2⟩ := h
  have hc : normSq c = normSq a := by linarith
  have hd : normSq d = normSq b := by linarith
  have h2' : c * (starRingEnd ℂ) d = a * (starRingEnd ℂ) b := by
    have : (2 : ℂ) ≠ 0 := two_ne_zero
    have h2'' : 2 * (c * star d) = 2 * (a * star b) := by rw [← mul_assoc, h2, mul_assoc]
    exact mul_left_cancel₀ this h2''
  suffices hμ : ∃ μ : ℂ, normSq μ = 1 ∧ c = μ * a ∧ d = μ * b by
    obtain ⟨μ, hμ1, hca, hdb⟩ := hμ
    have hn : ‖μ‖ = 1 := by
      have : ‖μ‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hμ1]
      nlinarith [norm_nonneg μ]
    have he : exp ((arg μ : ℂ) * I) = μ := by
      have := Complex.norm_mul_exp_arg_mul_I μ
      rw [hn] at this; simpa using this
    exact ⟨arg μ, by rw [he]; exact ⟨hca, hdb⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hc0 : c = 0 := by
      rw [map_zero] at hc; exact Complex.normSq_eq_zero.mp hc
    have hb : normSq b = 1 := by rw [map_zero, zero_add] at hs; exact hs
    have hb0 : b ≠ 0 := by intro hb0; rw [hb0, map_zero] at hb; exact zero_ne_one hb
    refine ⟨d / b, ?_, by rw [hc0, mul_zero], by field_simp⟩
    rw [Complex.normSq_div, hd, hb, div_one]
  · refine ⟨c / a, ?_, by field_simp, ?_⟩
    · rw [Complex.normSq_div, hc, div_self]
      exact (Complex.normSq_pos.mpr ha).ne'
    · set μ := c / a with hμdef
      have hca : c = μ * a := by rw [hμdef]; field_simp
      have hnμ : normSq μ = 1 := by
        rw [hμdef, Complex.normSq_div, hc, div_self]
        exact (Complex.normSq_pos.mpr ha).ne'
      have h3 : μ * (starRingEnd ℂ) d = (starRingEnd ℂ) b := by
        apply mul_left_cancel₀ ha
        rw [← h2', hca]; ring
      have h4 := congrArg (starRingEnd ℂ) h3
      rw [map_mul, Complex.conj_conj, Complex.conj_conj] at h4
      rw [← h4, ← mul_assoc, Complex.mul_conj, hnμ]
      simp

noncomputable def mo372338_r (v : ℂ × ℂ) : ℝ := Real.sqrt (normSq v.1 + normSq v.2)

theorem mo372338_rpos (v : ℂ × ℂ) (hv : v ≠ 0) : 0 < mo372338_r v := by
  apply Real.sqrt_pos.mpr
  by_contra h
  apply hv
  have h1 := Complex.normSq_nonneg v.1
  have h2 := Complex.normSq_nonneg v.2
  have e1 : normSq v.1 = 0 := by linarith
  have e2 : normSq v.2 = 0 := by linarith
  exact Prod.ext (Complex.normSq_eq_zero.mp e1) (Complex.normSq_eq_zero.mp e2)

noncomputable def mo372338_N (v : {v : ℂ × ℂ // v ≠ 0}) : S3 :=
  ⟨(((mo372338_r v.1)⁻¹ : ℝ) * v.1.1, ((mo372338_r v.1)⁻¹ : ℝ) * v.1.2), by
    have hr := mo372338_rpos v.1 v.2
    have hsq : mo372338_r v.1 ^ 2 = normSq v.1.1 + normSq v.1.2 :=
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← mul_add, ← hsq]
    field_simp⟩

noncomputable def mo372338_rot (θ : ℝ) (s : S3) : S3 :=
  ⟨(exp (θ * I) * s.1.1, exp (θ * I) * s.1.2), by
    have : normSq (exp (θ * I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [Complex.normSq_mul, this, one_mul]
    exact s.2⟩

theorem mo372338_hopf_rot (θ : ℝ) (s : S3) : hopf (mo372338_rot θ s) = hopf s := by
  have h1 : normSq (exp (θ * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have h2 : exp (θ * I) * (starRingEnd ℂ) (exp (θ * I)) = 1 := by
    rw [Complex.mul_conj, h1]; simp
  simp only [hopf, mo372338_rot, Complex.normSq_mul, h1, one_mul, Prod.mk.injEq, true_and]
  show 2 * (exp (θ * I) * s.1.1) * (starRingEnd ℂ) (exp (θ * I) * s.1.2) = 2 * s.1.1 * star s.1.2
  rw [map_mul]
  show _ = 2 * s.1.1 * (starRingEnd ℂ) s.1.2
  linear_combination (2 * s.1.1 * (starRingEnd ℂ) s.1.2) * h2

noncomputable def mo372338_F (n : ℕ) (p : {v : ℂ × ℂ // v ≠ 0} × (Fin (n + 1) → ℝ)) : Cech n :=
  ⟨fun i => mo372338_rot (p.2 i) (mo372338_N p.1), fun i => by
    rw [mo372338_hopf_rot, mo372338_hopf_rot]⟩

theorem mo372338_F_cont (n : ℕ) : Continuous (mo372338_F n) := by
  have hr : Continuous fun v : {v : ℂ × ℂ // v ≠ 0} => ((mo372338_r v.1)⁻¹ : ℝ) := by
    apply Continuous.inv₀
    · unfold mo372338_r
      fun_prop
    · intro v; exact (mo372338_rpos v.1 v.2).ne'
  have hi : ∀ i, Continuous fun p : {v : ℂ × ℂ // v ≠ 0} × (Fin (n + 1) → ℝ) =>
      mo372338_rot (p.2 i) (mo372338_N p.1) := by
    intro i
    have h3 := hr.comp (continuous_fst (X := {v : ℂ × ℂ // v ≠ 0}) (Y := Fin (n + 1) → ℝ))
    have ha : Continuous fun p : {v : ℂ × ℂ // v ≠ 0} × (Fin (n + 1) → ℝ) =>
        exp ((p.2 i : ℂ) * I) * (((mo372338_r p.1.1)⁻¹ : ℝ) * p.1.1.1) := by fun_prop
    have hb : Continuous fun p : {v : ℂ × ℂ // v ≠ 0} × (Fin (n + 1) → ℝ) =>
        exp ((p.2 i : ℂ) * I) * (((mo372338_r p.1.1)⁻¹ : ℝ) * p.1.1.2) := by fun_prop
    exact Continuous.subtype_mk (ha.prodMk hb) _
  exact Continuous.subtype_mk (continuous_pi hi) _

theorem mo372338_F_surj (n : ℕ) : Function.Surjective (mo372338_F n) := by
  intro z
  have hz0 : (z.1 0).1 ≠ 0 := by
    intro h
    have := (z.1 0).2
    rw [h] at this
    simp at this
  have hr1 : mo372338_r (z.1 0).1 = 1 := by
    unfold mo372338_r; rw [(z.1 0).2, Real.sqrt_one]
  have hN : mo372338_N ⟨(z.1 0).1, hz0⟩ = z.1 0 := by
    apply Subtype.ext
    simp only [mo372338_N, hr1, inv_one, Complex.ofReal_one, one_mul]
  choose θ hθ using fun i => mo372338_fib (z.1 0) (z.1 i) (z.2 i)
  refine ⟨(⟨(z.1 0).1, hz0⟩, θ), ?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  simp only [mo372338_F, mo372338_rot, hN]
  exact (hθ i).symm

theorem mo372338_rank : 1 < Module.rank ℝ (ℂ × ℂ) := by
  rw [rank_prod', Complex.rank_real_complex]
  norm_num

theorem mo372338_pc (n : ℕ) : PathConnectedSpace (Cech n) := by
  have h1 : PathConnectedSpace {v : ℂ × ℂ // v ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank mo372338_rank 0)
  exact (mo372338_F_surj n).pathConnectedSpace (mo372338_F_cont n)

theorem OMA.solution : type_of% @OMA.S_mo_372338.main := by
  intro n
  have hpc := mo372338_pc n
  obtain ⟨x⟩ := hpc.nonempty
  refine ⟨⟨Quotient.mk _ x⟩, ⟨fun a b => ?_⟩⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound (PathConnectedSpace.joined _ _)
