import OMAStatements.S_mo_280054

open OMA.S_mo_280054

namespace OMA.P_mo_280054

def A : Matrix (Fin 1) (Fin 3) ℤ := !![1,-5,0]

lemma ker (v : Fin 3 → ℤ) (h : KernelVec A v) : v 0 = 5 * v 1 := by
  have hh := h 0
  simp [A, Fin.sum_univ_three] at hh
  linarith

lemma small (v : Fin 3 → ℤ) (h : KernelVec A v) (b : ℕ)
    (hb : b < 5) (hv : ∀ j, |v j| ≤ (b : ℤ)) : v 0 = 0 ∧ v 1 = 0 := by
  have h0 := abs_le.mp (hv 0)
  have h1 := ker v h
  omega

lemma w1 : (1 : ℕ) ∈ {b : ℕ | ∃ V : Matrix (Fin 1) (Fin 3) ℤ,
    IndependentRows V ∧ (∀ r, KernelVec A (V r)) ∧
    (∀ r j, |V r j| ≤ (b : ℤ))} := by
  refine ⟨!![0,0,1], ⟨fun _ => 2, ?_, ?_⟩, ?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim i j
  · norm_num [Matrix.det_fin_one, Matrix.submatrix] <;> decide
  · intro r i
    fin_cases r
    fin_cases i
    norm_num [A, Fin.sum_univ_three] <;> decide
  · intro r j
    fin_cases r
    fin_cases j <;> decide

lemma w2 : (5 : ℕ) ∈ {b : ℕ | ∃ V : Matrix (Fin 2) (Fin 3) ℤ,
    IndependentRows V ∧ (∀ r, KernelVec A (V r)) ∧
    (∀ r j, |V r j| ≤ (b : ℤ))} := by
  refine ⟨!![0,0,1;5,1,0], ⟨![2,1], ?_, ?_⟩, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · norm_num [Matrix.det_fin_two, Matrix.submatrix] <;> decide
  · intro r i
    fin_cases r <;> fin_cases i <;> norm_num [A, Fin.sum_univ_three] <;> decide
  · intro r j
    fin_cases r <;> fin_cases j <;> decide

lemma m1 : successiveMin A 1 = 1 := by
  unfold successiveMin
  refine le_antisymm (csInf_le' w1) (le_csInf ⟨1,w1⟩ ?_)
  intro b hb
  obtain ⟨V, ⟨f, _, hf⟩, _, hv⟩ := hb
  by_contra! hh
  have h := abs_le.mp (hv 0 (f 0))
  apply hf
  simp [Matrix.det_fin_one, Matrix.submatrix]
  omega

lemma m2 : successiveMin A 2 = 5 := by
  unfold successiveMin
  refine le_antisymm (csInf_le' w2) (le_csInf ⟨5,w2⟩ ?_)
  intro b hb
  obtain ⟨V, ⟨f, hi, hf⟩, hk, hv⟩ := hb
  by_contra! hh
  have h0 := small (V 0) (hk 0) b hh (hv 0)
  have h1 := small (V 1) (hk 1) b hh (hv 1)
  apply hf
  simp [Matrix.det_fin_two, Matrix.submatrix]
  have hn : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hi h)
  generalize e0 : f 0 = x at *
  generalize e1 : f 1 = y at *
  fin_cases x <;> fin_cases y <;> simp_all

end OMA.P_mo_280054

open OMA.P_mo_280054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280054.main) := by
  intro h
  have hr : IsFullRowRank A := by
    refine ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j, ?_⟩
    norm_num [A, Matrix.det_fin_one, Matrix.submatrix]
  have hg : IsMinorGCD A 1 := by
    refine ⟨by simp, ?_⟩
    intro e he
    have hh := he (fun _ => 0) (fun i j _ => Subsingleton.elim i j)
    norm_num [A, Matrix.det_fin_one, Matrix.submatrix] at hh
    exact_mod_cast hh
  have hp : minimaProduct A = 5 := by
    change (∏ i : Fin 2, (successiveMin A (i.val+1) : ℝ)) = 5
    norm_num [Fin.prod_univ_two, m1, m2]
  have hc : covolume A 1 = Real.sqrt 26 := by
    let Ar : Matrix (Fin 1) (Fin 3) ℝ := fun i j => (A i j : ℝ)
    change Real.sqrt (Ar * Ar.transpose).det / ((1 : ℕ) : ℝ) = Real.sqrt 26
    have he : Ar = !![1,-5,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Ar, A, Matrix.cons_val]
    rw [he]
    rw [Matrix.det_fin_one, Matrix.mul_apply]
    norm_num [Fin.sum_univ_three, Matrix.transpose_apply, Matrix.cons_val]
    have hz : (![1,-5,0] : Fin 3 → ℝ) 2 = 0 := rfl
    rw [hz]
    norm_num
  have hs : shortest A ≤ 1 := by
    apply csInf_le'
    refine ⟨![0,0,1], ?_, ⟨2, by decide⟩, ?_⟩
    · intro i
      fin_cases i
      norm_num [A, Fin.sum_univ_three] <;> decide
    · intro j
      fin_cases j <;> decide
  have hc2 := Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)
  have hc3 := Real.sqrt_nonneg (26:ℝ)
  have hc4 : 5 < Real.sqrt 26 := by nlinarith
  have ht := h 1 3 (by decide) (by decide) A hr 1 (by decide) hg (3/4) (by norm_num) (by norm_num)
  have concl := ht ⟨5, by rw [hp]; norm_num, by rw [hp]; norm_num, by
    rw [hc]
    norm_num
    linarith⟩
  have hb : BVBound A 1 = Real.sqrt (Real.sqrt 26) := by
    simp [BVBound, hc, Real.sqrt_eq_rpow]
  have hsq := Real.sq_sqrt hc3
  have hnn := Real.sqrt_nonneg (Real.sqrt 26)
  have hh := concl.1
  rw [hb] at hh
  have hsr : (shortest A : ℝ) ≤ 1 := by exact_mod_cast hs
  nlinarith
