import OMAStatements.S_mo_295032
import Mathlib

open Complex Real OMA.S_mo_295032

theorem OMA.notMem (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (t : ℂ) (h1 : cexp t * a = a)
    (h2 : cexp ((Real.sqrt 2 : ℂ) * t) * b = -b) : False := by
  have e1 : cexp t = 1 := mul_right_cancel₀ ha (h1.trans (one_mul a).symm)
  have e2 : cexp ((Real.sqrt 2 : ℂ) * t) = -1 := by
    have : cexp ((Real.sqrt 2 : ℂ) * t) * b = (-1) * b := by rw [h2]; ring
    exact mul_right_cancel₀ hb this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e1
  have e3 : cexp (2 * ((Real.sqrt 2 : ℂ) * t)) = 1 := by
    rw [two_mul, Complex.exp_add, e2]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp e3
  rw [hn] at hk
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hk' : ((2 * Real.sqrt 2 * n : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ hpi
    linear_combination hk
  have hk'' : (2 * Real.sqrt 2 * n : ℝ) = k := Complex.ofReal_injective hk'
  by_cases hn0 : n = 0
  · subst hn0
    simp at hn
    rw [hn] at e2
    norm_num at e2
  · have hn1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have : Real.sqrt 2 = (k : ℝ) / (2 * n) := by
      field_simp; linarith
    exact irrational_sqrt_two ⟨(k : ℚ) / (2 * n), by push_cast; rw [this]⟩

theorem OMA.memCl (a b : ℂ) :
    (a, -b) ∈ closure (Set.range fun t : ℂ => (cexp t * a, cexp ((Real.sqrt 2 : ℂ) * t) * b)) := by
  set S : Set ℝ := (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ) with hS
  have hd : Dense S := dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  let f : ℝ → ℂ × ℂ := fun r => (a, cexp (2 * π * I * r) * b)
  have hf : Continuous f := by fun_prop
  have h1 : f (1/2) = (a, -b) := by
    simp only [f]
    have : (2 * π * I * ((1/2 : ℝ) : ℂ)) = π * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]; simp
  have h2 : f '' S ⊆ Set.range fun t : ℂ => (cexp t * a, cexp ((Real.sqrt 2 : ℂ) * t) * b) := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.mp hr
    refine ⟨m * (2 * π * I), ?_⟩
    simp only [f]
    rw [Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have : 2 * π * I * (((m • Real.sqrt 2 + n • (1:ℝ)) : ℝ) : ℂ)
        = (Real.sqrt 2 : ℂ) * (m * (2 * π * I)) + n * (2 * π * I) := by
      push_cast [zsmul_eq_mul]; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← h1]
  have : f (1/2) ∈ f '' closure S := ⟨_, by rw [hd.closure_eq]; trivial, rfl⟩
  exact closure_mono h2 (image_closure_subset_closure_image hf this)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295032.main) := by
  intro h
  obtain ⟨y, hyU, -, hy⟩ := h {p | p.1 ≠ 0 ∧ p.2 ≠ 0}
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
    (fun t p => (cexp t * p.1, cexp ((Real.sqrt 2 : ℂ) * t) * p.2))
    ⟨fun x _ => by simp, fun s t x _ => by
        simp only [Prod.mk.injEq]
        constructor
        · rw [Complex.exp_add]; ring
        · rw [mul_add, Complex.exp_add]; ring,
      fun t x hx => ⟨mul_ne_zero (Complex.exp_ne_zero _) hx.1,
        mul_ne_zero (Complex.exp_ne_zero _) hx.2⟩,
      by
        apply Differentiable.differentiableOn
        fun_prop⟩
    (1, 1) ⟨one_ne_zero, one_ne_zero⟩
  obtain ⟨a, b⟩ := y
  obtain ⟨ha, hb⟩ := hyU
  obtain ⟨t, ht⟩ := hy ⟨OMA.memCl a b, ha, neg_ne_zero.mpr hb⟩
  simp only [Prod.mk.injEq] at ht
  exact OMA.notMem a b ha hb t ht.1 ht.2
