import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1.H2 := by
  intro s c hc
  let m : Fin s × Fin s → (Fin 2 →₀ ℕ) := fun j =>
    Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val
  have hm_inj : Function.Injective m := by
    intro a b hab
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h0 : (m a) 0 = (m b) 0 := congrArg (fun f => f 0) hab
    have h1 : (m a) 1 = (m b) 1 := congrArg (fun f => f 1) hab
    simp only [m, Finsupp.add_apply, Finsupp.single_apply, h01, h01.symm, ↓reduceIte,
      add_zero, zero_add] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  let F : MvPolynomial (Fin 2) ℝ := ∑ j : Fin s × Fin s, monomial (m j) (c j)
  refine ⟨F, ?_, ?_, ?_⟩
  · obtain ⟨j0, hj0⟩ : ∃ j0, c j0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    intro hF
    have hcoeff : coeff (m j0) F = 0 := by simp [hF]
    have hsum : coeff (m j0) F = c j0 := by
      simp only [F, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hne
        simp [hm_inj.ne hne]
      · intro hmem
        exact absurd (Finset.mem_univ j0) hmem
    exact hj0 (hsum ▸ hcoeff)
  · suffices hdeg : ∀ S : Finset (Fin s × Fin s),
        (∑ j ∈ S, monomial (m j) (c j)).totalDegree ≤ 2 * s from hdeg Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      refine (totalDegree_add _ _).trans (max_le ?_ ih)
      refine (totalDegree_monomial_le _ _).trans ?_
      have hsum : (m j).sum (fun _ => id) = j.1.val + j.2.val := by
        rw [Finsupp.sum_fintype]
        · simp [m, Fin.sum_univ_two, Finsupp.single_apply]
        · intro; rfl
      rw [hsum]
      omega
  · intro x
    simp only [F, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [m, Finsupp.prod_fintype, Fin.prod_univ_two, Finsupp.single_apply]
