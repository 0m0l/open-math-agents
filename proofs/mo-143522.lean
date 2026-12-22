import OMAStatements.S_mo_143522
import Mathlib

open OMA.S_mo_143522 in
theorem OMA.solution : type_of% @OMA.S_mo_143522.main := by
  refine ⟨?_, ?_⟩
  · intro n q hq
    set d : ℕ := ∏ i, (q i).den with hd
    have hdpos : 0 < d := Finset.prod_pos (fun i _ => (q i).pos)
    have hdvd : ∀ i, (q i).den ∣ d := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    let a : Fin n → ℤ := fun i => (q i).num * ((d / (q i).den : ℕ) : ℤ)
    have haq : ∀ i, ((a i : ℤ) : ℚ) = (d : ℚ) * q i := by
      intro i
      obtain ⟨k, hk⟩ := hdvd i
      have hden : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_nz
      have hk' : d / (q i).den = k := by
        rw [hk]; exact Nat.mul_div_cancel_left k (q i).pos
      simp only [a, hk']
      push_cast
      rw [hk]
      push_cast
      rw [← Rat.mul_den_eq_num (q i)]
      ring
    have haC : ∀ i, ((a i : ℤ) : ℂ) = (d : ℂ) * ((q i : ℝ) : ℂ) := by
      intro i
      have : ((a i : ℚ) : ℂ) = (((d : ℚ) * q i : ℚ) : ℂ) := by rw [haq]
      push_cast at this
      simpa using this
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have ha0 : ∀ i, a i ≠ 0 := by
      intro i h
      have := haq i
      rw [h] at this
      simp at this
      rcases this with h1 | h1
      · omega
      · exact hq i h1
    refine ⟨d, a, hdpos, fun i => ⟨?_, ha0 i⟩, ?_, ?_, ?_⟩
    · have := haq i
      have : (((a i : ℚ)) : ℝ) = (((d : ℚ) * q i : ℚ) : ℝ) := by rw [this]
      push_cast at this
      exact this
    · intro x y
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨Complex.exp (t / d), Complex.exp_ne_zero _, fun i => ?_⟩
        rw [ht i, ← Complex.exp_int_mul, haC i]
        congr 2
        field_simp
      · rintro ⟨z, hz, hzy⟩
        refine ⟨d * Complex.log z, fun i => ?_⟩
        rw [hzy i, ← Complex.exp_log hz, ← Complex.exp_int_mul, haC i, Complex.exp_log hz]
        congr 2
        ring
    · intro j x hx
      have hw : (x j)⁻¹ ≠ 0 := inv_ne_zero hx
      have haj : ((a j : ℤ) : ℂ) ≠ 0 := by exact_mod_cast ha0 j
      let z := Complex.exp (Complex.log (x j)⁻¹ / (a j))
      have hz : z ^ (a j) = (x j)⁻¹ := by
        simp only [z]
        rw [← Complex.exp_int_mul, mul_div_cancel₀ _ haj, Complex.exp_log hw]
      refine ⟨⟨fun i => z ^ (a i) * x i, ?_⟩, z, Complex.exp_ne_zero _, fun i => rfl⟩
      show z ^ (a j) * x j = 1
      rw [hz, inv_mul_cancel₀ hx]
    · intro j x y
      have hxj : x.val j = 1 := x.property
      have hyj : y.val j = 1 := y.property
      have hpos : 0 < (a j).natAbs := Int.natAbs_pos.mpr (ha0 j)
      constructor
      · rintro ⟨z, hz, hzy⟩
        refine ⟨z, ?_, hzy⟩
        have h1 : z ^ (a j) = 1 := by
          have := hzy j
          rw [hxj, hyj, mul_one] at this
          exact this.symm
        rcases Int.natAbs_eq (a j) with h | h
        · rw [h, zpow_natCast] at h1; exact h1
        · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at h1; exact h1
      · rintro ⟨z, hz, hzy⟩
        refine ⟨z, ?_, hzy⟩
        rintro rfl
        rw [zero_pow hpos.ne'] at hz
        exact zero_ne_one hz
  · intro n w
    constructor
    · intro h
      have : ∀ i, ∃ m : ℤ, w i = m := by
        intro i
        have h2 := h (2 * Real.pi * Complex.I) 0 (by simp) i
        rw [mul_zero, Complex.exp_zero, Complex.exp_eq_one_iff] at h2
        obtain ⟨m, hm⟩ := h2
        refine ⟨m, ?_⟩
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have : ((w i : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
          have := mul_right_cancel₀ hpi hm
          rw [this]; push_cast; rfl
        exact_mod_cast this
      choose a ha using this
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩ s t hst i
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hst
      rw [hk, ha i, mul_add, Complex.exp_add]
      have : ((a i : ℝ) : ℂ) * (k * (2 * Real.pi * Complex.I)) = ((a i * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]
