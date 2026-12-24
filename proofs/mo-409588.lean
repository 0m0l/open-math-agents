import OMAStatements.S_mo_409588
import Mathlib

open OMA.S_mo_409588 in
theorem OMA.notmem_aux : ((1 : ℂ), (-1 : ℂ)) ∉ Set.range (fun t : ℝ => irrFlow t (1, 1)) := by
  rintro ⟨t, ht⟩
  simp only [irrFlow, Prod.mk.injEq, mul_one] at ht
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have h3 : Complex.exp (Complex.I * ((Real.sqrt 2 * t : ℝ) : ℂ) + Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_add, h2, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h3
  have e1 := congrArg Complex.im hn
  have e2 := congrArg Complex.im hm
  simp at e1 e2
  have hpi := Real.pi_pos
  have key : Real.sqrt 2 * ((2 * n : ℤ) : ℝ) = ((2 * m - 1 : ℤ) : ℝ) := by
    push_cast
    rw [e1] at e2
    have : Real.pi * (Real.sqrt 2 * (2 * n) - (2 * m - 1)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  by_cases hn0 : n = 0
  · subst hn0
    simp at key
    have : ((2 * m - 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega
  · have hirr : Irrational (Real.sqrt 2 * ((2 * n : ℤ) : ℝ)) :=
      irrational_sqrt_two.mul_intCast (by omega)
    exact hirr.ne_int _ key

open OMA.S_mo_409588 in
theorem OMA.mem_closure_aux :
    ((1 : ℂ), (-1 : ℂ)) ∈ closure (Set.range (fun t : ℝ => irrFlow t (1, 1))) := by
  let ψ : ℝ → ℂ × ℂ := fun u => ((1 : ℂ), Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))
  have hψ : Continuous ψ := by fun_prop
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    simpa using irrational_sqrt_two
  have hsub : ψ '' (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) ⊆
      Set.range (fun t : ℝ => irrFlow t (1, 1)) := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp hg
    refine ⟨2 * Real.pi * k, ?_⟩
    simp only [irrFlow, ψ, mul_one, Prod.mk.injEq]
    constructor
    · rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    · have : (2 * Real.pi * Complex.I * (((k • Real.sqrt 2 + m • (1:ℝ)) : ℝ) : ℂ)) =
          Complex.I * ((Real.sqrt 2 * (2 * Real.pi * k) : ℝ) : ℂ) + m * (2 * Real.pi * Complex.I) := by
        simp only [zsmul_eq_mul, mul_one]
        push_cast; ring
      rw [this, Complex.exp_add]
      have hm1 : Complex.exp (m * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩
      rw [hm1, mul_one]
  have h1 := hψ.range_subset_closure_image_dense hd ⟨1/2, rfl⟩
  have h2 : ψ (1/2) = ((1 : ℂ), (-1 : ℂ)) := by
    simp only [ψ, Prod.mk.injEq, true_and]
    have : (2 * Real.pi * Complex.I * (((1/2 : ℝ)) : ℂ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [h2] at h1
  exact closure_mono hsub h1

open OMA.S_mo_409588 in
theorem OMA.solution : type_of% @OMA.S_mo_409588.main := by
  refine ⟨?_, ?_, OMA.notmem_aux, OMA.mem_closure_aux, ?_⟩
  · intro p
    simp [irrFlow]
  · intro s t p
    simp only [irrFlow]
    ext <;> simp only [← mul_assoc, ← Complex.exp_add] <;> congr 2 <;> push_cast <;> ring
  · intro hc
    exact OMA.notmem_aux (hc.closure_eq ▸ OMA.mem_closure_aux)
