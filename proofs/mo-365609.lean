import OMAStatements.S_mo_365609
/-! Counterexample: three collinear points 0, 1/4, 1 in dimension 1; compare the two conditional means. -/
open OMA.S_mo_365609

noncomputable def P : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun i => WithLp.toLp 2 ![![0, 1 / 4, 1] i]

lemma D (i j : Fin 3) : dist (P i) (P j) = |![(0 : ℝ), 1 / 4, 1] i - ![0, 1 / 4, 1] j| := by
  rw [EuclideanSpace.dist_eq]
  simp [P, Real.dist_eq, Real.sqrt_sq_eq_abs]

def f (p : Equiv.Perm (Fin 3)) :=
  if (p 0 < p 1 ∧ p 1 < p 2) ∨ (p 1 < p 0 ∧ p 0 < p 2) then 3
  else if (p 1 < p 2 ∧ p 2 < p 0) ∨ (p 2 < p 1 ∧ p 1 < p 0) then 1
  else 0

lemma S (p : Equiv.Perm (Fin 3)) : score P p = f p / 4 := by
  unfold score tripleScore f
  simp only [Fin.sum_univ_three, D]
  have h01 : p 0 ≠ p 1 := fun h => by have := p.injective h; omega
  have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
  have h12 : p 1 ≠ p 2 := fun h => by have := p.injective h; omega
  generalize p 0 = a at h01 h02 ⊢
  generalize p 1 = b at h01 h12 ⊢
  generalize p 2 = c at h02 h12 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> norm_num

lemma M (i j) : meanBefore (score P) i j = (∑ p ∈ preceding i j, f p : ℕ) / 4 / (preceding i j).card := by
  simp [meanBefore, S, Finset.sum_div]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609.main) := fun h => by
  have := h 1 3 P (fun i j h => by
    have h0 : dist (P i) (P j) = 0 := by rw [h, dist_self]
    fin_cases i <;> fin_cases j <;> simp [D] at h0 ⊢ <;> norm_num at h0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [D] <;> norm_num) ⟨0, 2, by simp [D]⟩ 1 (fun q => by
    rw [S, S]; gcongr; revert q; decide) 0 1 (by decide)
  rw [M, M, show ∑ p ∈ preceding (1 : Fin 3) 0, f p = 5 from by decide, show ∑ p ∈ preceding (0 : Fin 3) 1, f p = 3 from by decide, show (preceding (1 : Fin 3) 0).card = 3 from by decide, show (preceding (0 : Fin 3) 1).card = 3 from by decide] at this
  norm_num at this
