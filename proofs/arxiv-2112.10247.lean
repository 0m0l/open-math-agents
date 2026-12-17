import OMAStatements.S_arxiv_2112_10247

open OMA.S_arxiv_2112_10247 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_10247.main) := by
  intro hmain
  letI : StarRing (ZMod 2) :=
    { star := id
      star_involutive := fun _ => rfl
      star_mul := fun x y => mul_comm x y
      star_add := fun _ _ => rfl }
  have hstar : ∀ x : ZMod 2, star x = x := fun _ => rfl
  obtain ⟨hHerm, _⟩ := hmain (ZMod 2)
  obtain ⟨G, label, _, hRel, hAdd⟩ := hHerm
  let A_mat : Rect (ZMod 2) 3 3 := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let B_mat : Rect (ZMod 2) 3 3 := fun _ _ => 1
  let C_mat : Rect (ZMod 2) 1 1 := fun _ _ => 0
  have hA : A_mat.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : B_mat.IsHermitian := by
    ext i j
    rfl
  have hC : C_mat.IsHermitian := by
    ext i j
    rfl
  let A : Herm (ZMod 2) := ⟨3, A_mat, hA⟩
  let B : Herm (ZMod 2) := ⟨3, B_mat, hB⟩
  let C : Herm (ZMod 2) := ⟨1, C_mat, hC⟩
  let swap03 : Fin 4 → Fin 4 := fun i => if i = 0 then 3 else if i = 3 then 0 else i
  let V : Rect (ZMod 2) 4 4 := fun i j => if swap03 i = j then 0 else 1
  have hV_unit : OrthogonalUnit V := by
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, swap03, mul_apply, conjTranspose_apply, hstar, Fin.sum_univ_four] <;>
        decide
  have hBC_AC : HermEquivalent (hermSum B C) (hermSum A C) := by
    refine ⟨rfl, V, hV_unit, ?_⟩
    ext i j
    dsimp [hermSum, blockSum, A, B, C]
    fin_cases i <;> fin_cases j <;> rfl
  have hEq : label B = label A := by
    have h1 := (hRel (hermSum B C) (hermSum A C)).mpr hBC_AC
    rw [hAdd, hAdd] at h1
    exact add_right_cancel h1
  have hBA : HermEquivalent B A := (hRel B A).mp hEq
  obtain ⟨_, U, hU, hMat⟩ := hBA
  dsimp only [A, B] at U hU hMat
  have hUAU : ∀ i : Fin 3, (U * A_mat * Uᴴ) i i = U i 0 * U i 0 := by
    intro i
    rw [mul_apply, Finset.sum_eq_single 0]
    · rw [mul_apply, Finset.sum_eq_single 0]
      · have h00 : A_mat 0 0 = 1 := rfl
        rw [h00, mul_one, conjTranspose_apply, hstar]
      · intro y _ hy
        have hy0 : A_mat y 0 = 0 := if_neg (fun h => hy h.1)
        rw [hy0, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ 0))
    · intro x _ hx
      have hz : (U * A_mat) i x = 0 := by
        rw [mul_apply]
        apply Finset.sum_eq_zero
        intro y _
        have hyx : A_mat y x = 0 := if_neg (fun h => hx h.2)
        rw [hyx, mul_zero]
      rw [hz, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ 0))
  have hCol0 : ∀ i : Fin 3, U i 0 = 1 := by
    intro i
    have hi := congrFun (congrFun hMat i) i
    have h1 : B_mat i i = 1 := rfl
    rw [h1, hUAU i] at hi
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 (U i 0) with hUi | hUi
    · rw [hUi, zero_mul] at hi
      exact absurd hi one_ne_zero
    · exact hUi
  have h01 : (Uᴴ * U) 0 1 = 0 := by
    rw [hU.2]
    simp
  have h11 : (Uᴴ * U) 1 1 = 1 := by
    rw [hU.2]
    simp
  simp only [mul_apply, conjTranspose_apply, hstar, Fin.sum_univ_three, hCol0, one_mul] at h01
  simp only [mul_apply, conjTranspose_apply, hstar, Fin.sum_univ_three] at h11
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  rw [hsq, hsq, hsq] at h11
  rw [h01] at h11
  exact zero_ne_one h11
