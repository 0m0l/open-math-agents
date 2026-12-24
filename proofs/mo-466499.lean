import OMAStatements.S_mo_466499
import Mathlib

-- Problem: mo-466499
-- Upstream: https://mathoverflow.net/questions/466499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_466499.main := by
  intro m l _ _
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, fun a => hx _⟩
  · rintro ⟨p, hp, hx⟩
    refine ⟨p, hp, ?_⟩
    let P : MvPolynomial (Fin (m+1)) ℝ :=
      (∑ j, (p j)^2) - (∑ i, (MvPolynomial.X i)^2)^l
    have hH : P.IsHomogeneous (2*l) := by
      apply MvPolynomial.IsHomogeneous.sub
      · apply MvPolynomial.IsHomogeneous.sum
        intro j _
        have := (hp j).1.pow 2
        rwa [mul_comm] at this
      · have : (∑ i, (MvPolynomial.X i : MvPolynomial (Fin (m+1)) ℝ)^2).IsHomogeneous 2 := by
          apply MvPolynomial.IsHomogeneous.sum
          intro i _
          exact (MvPolynomial.isHomogeneous_X ℝ i).pow 2
        have := this.pow l
        convert this using 1
    have hP : P = 0 := by
      apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
        (fun _ => (Finset.range (2*l+1)).image (fun n : ℕ => (n : ℝ)))
      · intro i
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact lt_of_le_of_lt ((MvPolynomial.degreeOf_le_totalDegree P i).trans hH.totalDegree_le)
          (Nat.lt_succ_self _)
      · intro x hxS
        choose a ha hax using fun i => Finset.mem_image.mp (hxS i)
        have := hx (fun i => ⟨a i, Finset.mem_range.mp (ha i)⟩)
        unfold OMA.S_mo_466499.preservesRadius at this
        have hxe : (fun i => ((a i : ℕ) : ℝ)) = x := funext hax
        simp only at this
        rw [hxe] at this
        simp [P, this, hax]
    intro x
    have := congrArg (MvPolynomial.eval x) hP
    unfold OMA.S_mo_466499.preservesRadius
    simp [P, sub_eq_zero] at this
    exact this
