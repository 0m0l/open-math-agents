import OMAStatements.S_mo_451266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451266.main := by
  intro A _ _ _ _ _ _ V B hsa h
  have hinj : Function.Injective (algebraMap ℂ A) := (algebraMap ℂ A).injective
  have hsq : ∀ a ∈ V, a * a = algebraMap ℂ A ((B a a : ℝ) : ℂ) := by
    intro a ha
    have h1 := h a ha a ha
    have h2 : a * a = (1 / 2 : ℂ) • (a * a + a * a) := by
      rw [← two_smul ℂ (a * a), smul_smul]
      norm_num
    rw [h2, h1, smul_smul, Algebra.algebraMap_eq_smul_one]
    congr 1
    push_cast
    ring
  have hnorm : ∀ a ∈ V, ‖a‖ ^ 2 = |B a a| := by
    intro a ha
    have h1 := CStarRing.norm_star_mul_self (x := a)
    rw [hsa a ha, hsq a ha, Algebra.algebraMap_eq_smul_one, norm_smul, CStarRing.norm_one,
      mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [pow_two, ← h1]
  have hnn : ∀ a ∈ V, 0 ≤ B a a := by
    intro a ha
    by_contra hneg
    push_neg at hneg
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (-(B a a)) := ⟨_, rfl⟩
    have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 (by linarith)
    have hss : s * s = -(B a a) := by rw [hsdef]; exact Real.mul_self_sqrt (by linarith)
    have hTT : algebraMap ℂ A ((s : ℂ) * Complex.I) * algebraMap ℂ A ((s : ℂ) * Complex.I) =
        a * a := by
      rw [hsq a ha, ← map_mul]
      congr 1
      have e : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -(((s * s : ℝ)) : ℂ) := by
        push_cast
        linear_combination ((s : ℂ) * (s : ℂ)) * Complex.I_sq
      rw [e, hss]
      push_cast
      ring
    have hstarT : star (algebraMap ℂ A ((s : ℂ) * Complex.I)) =
        -algebraMap ℂ A ((s : ℂ) * Complex.I) := by
      rw [← algebraMap_star_comm, ← map_neg]
      congr 1
      simp
    have hcomm := Algebra.commutes ((s : ℂ) * Complex.I) a
    have hx : star (a - algebraMap ℂ A ((s : ℂ) * Complex.I)) *
        (a - algebraMap ℂ A ((s : ℂ) * Complex.I)) = 0 := by
      rw [star_sub, hsa a ha, hstarT, sub_neg_eq_add, add_mul, mul_sub, mul_sub, hTT, hcomm]
      abel
    have hx0 := (CStarRing.star_mul_self_eq_zero_iff _).1 hx
    have haT : a = algebraMap ℂ A ((s : ℂ) * Complex.I) := sub_eq_zero.1 hx0
    have h3 := hsa a ha
    rw [haT, hstarT] at h3
    have h4 : (2 : ℂ) • algebraMap ℂ A ((s : ℂ) * Complex.I) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h3]
      exact neg_add_cancel _
    have h5 : algebraMap ℂ A ((s : ℂ) * Complex.I) = 0 :=
      (smul_eq_zero.1 h4).resolve_left two_ne_zero
    have h6 : (s : ℂ) * Complex.I = 0 := hinj (by rw [h5, map_zero])
    simp at h6
    rw [h6] at hs
    exact lt_irrefl _ hs
  refine ⟨fun a ha => by rw [hsq a ha, Algebra.algebraMap_eq_smul_one],
    fun a ha => ⟨hnn a ha, by rw [hnorm a ha, abs_of_nonneg (hnn a ha)], ?_⟩, ?_⟩
  · constructor
    · intro h0
      have h1 := hnorm a ha
      rw [h0, abs_zero] at h1
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    · intro h0
      subst h0
      have h1 := hnorm 0 ha
      rw [norm_zero] at h1
      have h2 : |B 0 0| = 0 := by rw [← h1]; norm_num
      exact abs_eq_zero.1 h2
  · intro a ha b hb
    have hab := V.add_mem ha hb
    have hab' := V.sub_mem ha hb
    rw [hnorm _ hab, hnorm _ hab', hnorm a ha, hnorm b hb, abs_of_nonneg (hnn _ hab),
      abs_of_nonneg (hnn _ hab'), abs_of_nonneg (hnn a ha), abs_of_nonneg (hnn b hb)]
    have e : (a + b) * (a + b) + (a - b) * (a - b) = (a * a + a * a) + (b * b + b * b) := by
      noncomm_ring
    rw [hsq _ hab, hsq _ hab', hsq a ha, hsq b hb, ← map_add, ← map_add, ← map_add,
      ← map_add] at e
    have e2 := hinj e
    have e3 : B (a + b) (a + b) + B (a - b) (a - b) = B a a + B a a + (B b b + B b b) := by
      exact_mod_cast e2
    linarith
