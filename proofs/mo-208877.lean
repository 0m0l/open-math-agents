import OMAStatements.S_mo_208877
import Mathlib

open Complex
theorem OMA.orth_aux (n : ℕ) (hn : 0 < n) (t t' : Fin n) : ∑ s : Fin n, OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) *
          (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ))) = if t = t' then (n : ℂ) else 0 := by
  set ζ := cexp (2 * ↑Real.pi * I / ↑n) with hζ
  have hp : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hω : OMA.S_mo_208877.ω n = ζ⁻¹ := by
    rw [OMA.S_mo_208877.ω, hζ, ← Complex.exp_neg]; congr 1; ring
  have hc : (starRingEnd ℂ) (OMA.S_mo_208877.ω n) = ζ := by
    rw [OMA.S_mo_208877.ω, ← Complex.exp_conj, hζ]; congr 1
    simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hz : ζ ≠ 0 := hp.ne_zero hn.ne'
  set u := ζ⁻¹ ^ (t:ℕ) * ζ ^ (t':ℕ) with hu
  have hsum : ∀ s : Fin n, OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) *
          (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ))) = u ^ (s:ℕ) := by
    intro s
    rw [map_pow, hc, hω, hu, mul_pow, ← pow_mul, ← pow_mul]
  simp_rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun s => u ^ s) n]
  split_ifs with h
  · subst h
    have : u = 1 := by rw [hu, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz)]
    simp [this]
  · have hu1 : u ≠ 1 := by
      intro h1
      apply h
      have : ζ ^ (t':ℕ) = ζ ^ (t:ℕ) := by
        rw [hu, inv_pow] at h1
        have := congrArg (fun y => ζ ^ (t:ℕ) * y) h1
        simp only [mul_one] at this
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul] at this
        exact this
      exact Fin.ext (hp.pow_inj t.isLt t'.isLt this.symm)
    rw [geom_sum_eq hu1]
    have : u ^ n = 1 := by
      rw [hu, mul_pow, ← pow_mul, ← pow_mul, mul_comm (t:ℕ) n, mul_comm (t':ℕ) n,
        pow_mul, pow_mul, inv_pow, hp.pow_eq_one]
      simp
    rw [this]; simp

theorem OMA.pars_aux (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    (∑ s, ‖OMA.S_mo_208877.dft n x s‖ ^ 2 : ℝ) = n * ∑ t, ‖x t‖ ^ 2 := by
  have key : (((∑ s, ‖OMA.S_mo_208877.dft n x s‖ ^ 2 : ℝ)) : ℂ) = ((n * ∑ t, ‖x t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj']
    unfold OMA.S_mo_208877.dft
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc ∑ s : Fin n, ∑ t : Fin n, ∑ t' : Fin n, OMA.S_mo_208877.ω n ^ ((s:ℕ) * (t:ℕ)) * x t *
          ((starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((s:ℕ) * (t':ℕ))) * (starRingEnd ℂ) (x t'))
        = ∑ t : Fin n, ∑ t' : Fin n, x t * (starRingEnd ℂ) (x t') * ∑ s : Fin n,
          OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun t' _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [mul_comm (s:ℕ) (t:ℕ), mul_comm (s:ℕ) (t':ℕ)]
          ring
      _ = ∑ t : Fin n, x t * (starRingEnd ℂ) (x t) * n := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp_rw [OMA.orth_aux n hn]
          simp
      _ = _ := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          ring
  exact_mod_cast key

theorem OMA.solution : type_of% @OMA.S_mo_208877.main := by
  intro n hn
  refine ⟨OMA.orth_aux n hn, ?_, ?_⟩
  · intro x
    have hP := OMA.pars_aux n hn x
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le hne
      (f := fun _ => ∑ t, ‖x t‖ ^ 2) (g := fun s => ‖OMA.S_mo_208877.dft n x s‖ ^ 2)
      (by rw [hP]; simp)
    refine ⟨s, ?_⟩
    calc Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ Real.sqrt (‖OMA.S_mo_208877.dft n x s‖ ^ 2) :=
          Real.sqrt_le_sqrt hs
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  · intro x hx
    have hP := OMA.pars_aux n hn x
    have h1 : ∀ t, ‖x t‖ ^ 2 = 1 := by
      intro t; rcases hx t with h | h <;> simp [h]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hP
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le hne
      (f := fun _ => (n:ℝ)) (g := fun s => ‖OMA.S_mo_208877.dft n x s‖ ^ 2)
      (by rw [hP]; simp)
    refine ⟨s, ?_⟩
    calc Real.sqrt n ≤ Real.sqrt (‖OMA.S_mo_208877.dft n x s‖ ^ 2) := Real.sqrt_le_sqrt hs
      _ = _ := Real.sqrt_sq (norm_nonneg _)
