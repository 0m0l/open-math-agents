import OMAStatements.S_mo_457140
import Mathlib

open OMA.S_mo_457140

theorem OMA.solution : type_of% @OMA.S_mo_457140.main := by
  intro P hP hc
  refine ⟨?_, ?_, ?_⟩
  · unfold level
    exact differentiable_fst.add (((hP.comp differentiable_fst).pow 2).mul differentiable_snd)
  · intro x y
    by_cases h : P x = 0
    · left
      have : HasDerivAt (fun t => level P (t,y)) (1 + (2 * P x ^ 1 * deriv P x) * y) x := by
        unfold level
        exact (hasDerivAt_id x).add (((hP x).hasDerivAt.pow 2).mul_const y)
      rw [this.deriv, h]
      simp
    · right
      have : HasDerivAt (fun t => level P (x,t)) (P x ^ 2 * 1) y := by
        unfold level
        exact ((hasDerivAt_id y).const_mul (P x ^ 2)).const_add x
      rw [this.deriv, mul_one]
      exact pow_ne_zero _ h
  · intro c hcc
    have hd : DifferentiableOn ℂ (fun x => (c-x) / P x ^ 2) {x | P x ≠ 0} := by
      intro x hx
      exact (((differentiableAt_const c).sub differentiableAt_id).div ((hP x).pow 2)
        (pow_ne_zero _ hx)).differentiableWithinAt
    have heq : {z | level P z = c} = (fun x => (x, (c-x) / P x ^ 2)) '' {x | P x ≠ 0} := by
      ext ⟨x, y⟩
      simp only [level, Set.mem_setOf_eq, Set.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        have hx : P x ≠ 0 := by
          intro h0
          rw [h0] at h
          simp at h
          rw [h] at h0
          exact hcc h0
        refine ⟨x, hx, rfl, ?_⟩
        rw [div_eq_iff (pow_ne_zero _ hx), ← h]
        ring
      · rintro ⟨a, ha, rfl, rfl⟩
        rw [mul_div_cancel₀ _ (pow_ne_zero _ ha)]
        ring
    refine ⟨hd, heq, ?_⟩
    rw [heq]
    have h1 : IsPathConnected {x | P x ≠ 0} := by
      have := Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hc
      simpa [Set.compl_setOf] using this
    exact h1.image' (continuousOn_id.prodMk hd.continuousOn)
