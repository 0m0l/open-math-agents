import OMAStatements.S_mo_115634

open OMA.S_mo_115634

private theorem fixedCircle (x : AddCircle (1 : ℝ)) :
    -x = x ↔ x = 0 ∨ x = (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  refine Quotient.inductionOn x ?_
  intro r
  change -(↑r : AddCircle (1 : ℝ)) = ↑r ↔
    (↑r : AddCircle (1 : ℝ)) = 0 ∨ (↑r : AddCircle (1 : ℝ)) = ↑(1 / 2 : ℝ)
  constructor
  · intro h
    have hz : (↑(r + r) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_add]
      exact (congrArg (fun z => z + (↑r : AddCircle (1 : ℝ))) h.symm).trans
        (neg_add_cancel _)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rcases Int.emod_two_eq_zero_or_one n with he | ho
    · left
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      refine ⟨n / 2, ?_⟩
      have hd : 2 * (n / 2) = n := by omega
      simp only [zsmul_eq_mul, mul_one] at hn ⊢
      have hd' : (↑((2 : ℤ) * (n / 2)) : ℝ) = ↑n := by exact_mod_cast hd
      push_cast at hd'
      linarith
    · right
      apply sub_eq_zero.mp
      rw [← AddCircle.coe_sub]
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      refine ⟨n / 2, ?_⟩
      have hd : 1 + 2 * (n / 2) = n := by omega
      simp only [zsmul_eq_mul, mul_one] at hn ⊢
      have hd' : (↑((1 : ℤ) + 2 * (n / 2)) : ℝ) = ↑n := by exact_mod_cast hd
      push_cast at hd'
      linarith
  · rintro (h | h)
    · simp [h]
    · rw [h]
      apply eq_of_sub_eq_zero
      rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨-1, by norm_num⟩

private theorem half_ne_zero :
    (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  simp only [zsmul_eq_mul, mul_one] at hn
  have hlo : (0 : ℝ) < n := by linarith
  have hhi : (n : ℝ) < 1 := by linarith
  exact (by omega : ¬ (0 < n ∧ n < 1)) ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private noncomputable def circleEquiv :
    {x : AddCircle (1 : ℝ) // -x = x} ≃ Bool :=
  Equiv.ofBijective (fun x => if x.val = 0 then false else true) (by
    constructor
    · intro x y h
      apply Subtype.ext
      change (if x.val = 0 then false else true) =
        (if y.val = 0 then false else true) at h
      rcases (fixedCircle x.val).mp x.property with hx | hx <;>
        rcases (fixedCircle y.val).mp y.property with hy | hy
      · exact hx.trans hy.symm
      · simp only [hx, hy, half_ne_zero, if_true, if_false] at h
        contradiction
      · simp only [hx, hy, half_ne_zero, if_true, if_false] at h
        contradiction
      · exact hx.trans hy.symm
    · intro b
      cases b
      · exact ⟨⟨0, by simp⟩, by simp⟩
      · exact ⟨⟨_, (fixedCircle _).mpr (Or.inr rfl)⟩, by
          change (if (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 then false else true) = true
          rw [if_neg half_ne_zero]⟩)

theorem OMA.solution : type_of% @OMA.S_mo_115634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · decide
  · intro S
    exact neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)
  · let pointwise : {x : Fin 4 → AddCircle (1 : ℝ) // -x = x} ≃
        {x : Fin 4 → AddCircle (1 : ℝ) // ∀ i, -(x i) = x i} :=
      Equiv.subtypeEquivRight fun x => ⟨fun h => congrFun h, fun h => funext h⟩
    let e := pointwise.trans (Equiv.subtypePiEquivPi.trans
      (Equiv.piCongrRight fun _ => circleEquiv))
    rw [Nat.card_congr e, Nat.card_pi]
    simp [Nat.card_eq_fintype_card]
  · decide
  · constructor
    · decide
    · rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three,
        Matrix.submatrix_apply]
      decide
  · intro x
    simp [Fin.sum_univ_succ, h11Gram]
    ring
