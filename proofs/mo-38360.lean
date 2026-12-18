import OMAStatements.S_mo_38360

open Matrix OMA.S_mo_38360

namespace OMA.Mo38360Proof

theorem inv_mul_base (k : Fin 3) : inverse k * base k = 1 := by
  fin_cases k <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [base, inverse, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem tensorPower_mul (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tensorPower d A * tensorPower d B = tensorPower d (A * B) := by
  ext x z
  simp only [Matrix.mul_apply, tensorPower]
  rw [Fintype.prod_sum (fun i b => A (x i) b * B b (z i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorPower_one (d : ℕ) : tensorPower d (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  ext x z
  simp only [tensorPower]
  by_cases h : x = z
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem left_inv (d : ℕ) (k : Fin 3) :
    tensorPower d (inverse k) * tensorPower d (base k) = 1 := by
  rw [tensorPower_mul, inv_mul_base, tensorPower_one]

theorem rationalCounts_injective {d : ℕ} :
    Function.Injective (rationalCounts : (Word d → ℕ) → Word d → ℚ) := by
  intro v w h
  funext x
  have := congrFun h x
  simp only [rationalCounts] at this
  exact_mod_cast this

end OMA.Mo38360Proof

open OMA.Mo38360Proof

theorem OMA.solution : type_of% @OMA.S_mo_38360.main := by
  classical
  intro d n k y
  have hl := left_inv d k
  have hr : tensorPower d (base k) * tensorPower d (inverse k) = 1 := mul_eq_one_comm.1 hl
  unfold transformedMass originalMass
  by_cases hex : ∃ v ∈ histograms d n, tensorPower d (base k) *ᵥ rationalCounts v = y
  · obtain ⟨v0, hv0, hTv0⟩ := hex
    have hSy : tensorPower d (inverse k) *ᵥ y = rationalCounts v0 := by
      rw [← hTv0, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
    have hex' : ∃ v ∈ histograms d n, rationalCounts v = tensorPower d (inverse k) *ᵥ y := ⟨v0, hv0, hSy.symm⟩
    rw [dif_pos hex']
    have hch : hex'.choose = v0 := by
      apply rationalCounts_injective
      rw [hex'.choose_spec.2, hSy]
    rw [hch, Finset.sum_eq_single v0]
    · rw [if_pos hTv0]
    · intro v _ hv
      rw [if_neg]
      intro hTv
      apply hv
      apply rationalCounts_injective
      have := congrArg (fun t => tensorPower d (inverse k) *ᵥ t) (hTv.trans hTv0.symm)
      simpa only [Matrix.mulVec_mulVec, left_inv d k, Matrix.one_mulVec] using this
    · intro h; exact absurd hv0 h
  · rw [Finset.sum_eq_zero]
    · rw [dif_neg]
      rintro ⟨v, hv, hSv⟩
      apply hex
      refine ⟨v, hv, ?_⟩
      rw [hSv, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
    · intro v hv
      rw [if_neg]
      intro h
      exact hex ⟨v, hv, h⟩
