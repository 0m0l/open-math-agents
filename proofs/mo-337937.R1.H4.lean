import OMAReductions.R_mo_337937_R1

-- Normal form for elements of tetrahedralGroup via A4 presentation relations.

open OMA.S_mo_337937

namespace OMA.P_mo_337937_R1_H4

private def flip2 : Coordinates 3 ≃ₗ[ℝ] Coordinates 3 :=
  tetraCycle * tetraFlip * tetraCycle⁻¹

private lemma tetraFlip_sq : tetraFlip * tetraFlip = 1 := by
  ext x i
  fin_cases i <;> simp [tetraFlip]

private lemma tetraCycle_cube : tetraCycle * tetraCycle * tetraCycle = 1 := by
  ext x i
  fin_cases i <;> rfl

private lemma flip2_sq : flip2 * flip2 = 1 := by
  ext x i
  fin_cases i <;> simp [flip2, tetraCycle, tetraFlip]

private lemma flip_comm : tetraFlip * flip2 = flip2 * tetraFlip := by
  ext x i
  fin_cases i <;> simp [flip2, tetraCycle, tetraFlip]

private lemma cycle_flip : tetraCycle * tetraFlip = flip2 * tetraCycle := by
  ext x i
  fin_cases i <;> simp [flip2, tetraCycle, tetraFlip]

private lemma cycle_flip2 : tetraCycle * flip2 = tetraFlip * flip2 * tetraCycle := by
  ext x i
  fin_cases i <;> simp [flip2, tetraCycle, tetraFlip]

private lemma tetraFlip_inv_eq : tetraFlip⁻¹ = tetraFlip :=
  inv_eq_of_mul_eq_one_left tetraFlip_sq

private lemma flip2_inv_eq : flip2⁻¹ = flip2 :=
  inv_eq_of_mul_eq_one_left flip2_sq

private lemma tetraCycle_inv_eq : tetraCycle⁻¹ = tetraCycle * tetraCycle :=
  inv_eq_of_mul_eq_one_left tetraCycle_cube

private def inNormalForm (x : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) : Prop :=
  ∃ (a b : Fin 2) (c : Fin 3),
    x = tetraFlip ^ a.val * flip2 ^ b.val * tetraCycle ^ c.val

private lemma one_inNormalForm : inNormalForm 1 :=
  ⟨0, 0, 0, by simp⟩

private lemma mul_tetraFlip_left {x : Coordinates 3 ≃ₗ[ℝ] Coordinates 3}
    (hx : inNormalForm x) : inNormalForm (tetraFlip * x) := by
  rcases hx with ⟨a, b, c, rfl⟩
  fin_cases a
  · exact ⟨1, b, c, by simp [mul_assoc]⟩
  · exact ⟨0, b, c, by simp [← mul_assoc, tetraFlip_sq]⟩

private lemma mul_flip2_left {x : Coordinates 3 ≃ₗ[ℝ] Coordinates 3}
    (hx : inNormalForm x) : inNormalForm (flip2 * x) := by
  rcases hx with ⟨a, b, c, rfl⟩
  fin_cases a <;> fin_cases b
  · exact ⟨0, 1, c, by simp⟩
  · exact ⟨0, 0, c, by simp [← mul_assoc, flip2_sq]⟩
  · refine ⟨1, 1, c, ?_⟩
    simp [← mul_assoc, flip_comm]
  · refine ⟨1, 0, c, ?_⟩
    simp only [Fin.val_one, pow_one, Fin.val_zero, pow_zero, mul_one]
    calc
      flip2 * (tetraFlip * flip2 * tetraCycle ^ c.val)
          = (flip2 * tetraFlip) * flip2 * tetraCycle ^ c.val := by simp only [mul_assoc]
      _ = (tetraFlip * flip2) * flip2 * tetraCycle ^ c.val := by rw [flip_comm]
      _ = tetraFlip * (flip2 * flip2) * tetraCycle ^ c.val := by simp only [mul_assoc]
      _ = tetraFlip * tetraCycle ^ c.val := by rw [flip2_sq, mul_one]

private lemma mul_tetraCycle_left {x : Coordinates 3 ≃ₗ[ℝ] Coordinates 3}
    (hx : inNormalForm x) : inNormalForm (tetraCycle * x) := by
  rcases hx with ⟨a, b, c, rfl⟩
  have hc : ∃ c' : Fin 3, tetraCycle * tetraCycle ^ c.val = tetraCycle ^ c'.val := by
    fin_cases c
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp [pow_two]⟩
    · refine ⟨0, ?_⟩
      simp only [Fin.val_zero, pow_zero, pow_two, ← mul_assoc]
      exact tetraCycle_cube
  rcases hc with ⟨c', hc'⟩
  fin_cases a <;> fin_cases b
  · exact ⟨0, 0, c', by simpa only [Fin.val_zero, pow_zero, one_mul] using hc'⟩
  · refine ⟨1, 1, c', ?_⟩
    calc
      tetraCycle * (1 * flip2 ^ 1 * tetraCycle ^ c.val)
          = (tetraCycle * flip2) * tetraCycle ^ c.val := by simp [mul_assoc]
      _ = (tetraFlip * flip2 * tetraCycle) * tetraCycle ^ c.val := by rw [cycle_flip2]
      _ = tetraFlip ^ 1 * flip2 ^ 1 * (tetraCycle * tetraCycle ^ c.val) := by
            simp only [pow_one, mul_assoc]
      _ = tetraFlip ^ 1 * flip2 ^ 1 * tetraCycle ^ c'.val := by rw [hc']
  · refine ⟨0, 1, c', ?_⟩
    calc
      tetraCycle * (tetraFlip ^ 1 * 1 * tetraCycle ^ c.val)
          = (tetraCycle * tetraFlip) * tetraCycle ^ c.val := by simp [mul_assoc]
      _ = (flip2 * tetraCycle) * tetraCycle ^ c.val := by rw [cycle_flip]
      _ = 1 * flip2 ^ 1 * (tetraCycle * tetraCycle ^ c.val) := by
            simp only [pow_one, one_mul, mul_assoc]
      _ = tetraFlip ^ 0 * flip2 ^ 1 * tetraCycle ^ c'.val := by rw [hc']; simp
  · refine ⟨1, 0, c', ?_⟩
    have hconj : tetraCycle * (tetraFlip * flip2) = tetraFlip * tetraCycle := by
      calc
        tetraCycle * (tetraFlip * flip2)
            = (tetraCycle * tetraFlip) * flip2 := by rw [mul_assoc]
        _ = flip2 * (tetraCycle * flip2) := by rw [cycle_flip, mul_assoc]
        _ = flip2 * (tetraFlip * flip2 * tetraCycle) := by rw [cycle_flip2]
        _ = (flip2 * tetraFlip) * flip2 * tetraCycle := by simp only [mul_assoc]
        _ = (tetraFlip * flip2) * flip2 * tetraCycle := by rw [flip_comm]
        _ = tetraFlip * (flip2 * flip2) * tetraCycle := by simp only [mul_assoc]
        _ = tetraFlip * tetraCycle := by rw [flip2_sq, mul_one]
    calc
      tetraCycle * (tetraFlip ^ 1 * flip2 ^ 1 * tetraCycle ^ c.val)
          = (tetraCycle * (tetraFlip * flip2)) * tetraCycle ^ c.val := by
              simp only [pow_one, mul_assoc]
      _ = (tetraFlip * tetraCycle) * tetraCycle ^ c.val := by rw [hconj]
      _ = tetraFlip ^ 1 * flip2 ^ 0 * (tetraCycle * tetraCycle ^ c.val) := by
            simp only [pow_one, pow_zero, mul_one, mul_assoc]
      _ = tetraFlip ^ 1 * flip2 ^ 0 * tetraCycle ^ c'.val := by rw [hc']

private lemma mul_inNormalForm {x y : Coordinates 3 ≃ₗ[ℝ] Coordinates 3}
    (hx : inNormalForm x) (hy : inNormalForm y) : inNormalForm (x * y) := by
  rcases hx with ⟨a, b, c, rfl⟩
  have h1 : inNormalForm (tetraCycle ^ c.val * y) := by
    fin_cases c
    · simpa using hy
    · simpa only [pow_one] using mul_tetraCycle_left hy
    · simpa only [pow_two, mul_assoc] using mul_tetraCycle_left (mul_tetraCycle_left hy)
  have h2 : inNormalForm (flip2 ^ b.val * (tetraCycle ^ c.val * y)) := by
    fin_cases b
    · simpa using h1
    · simpa only [pow_one] using mul_flip2_left h1
  have h3 : inNormalForm (tetraFlip ^ a.val * (flip2 ^ b.val * (tetraCycle ^ c.val * y))) := by
    fin_cases a
    · simpa using h2
    · simpa only [pow_one] using mul_tetraFlip_left h2
  simpa only [mul_assoc] using h3

private lemma inv_inNormalForm {x : Coordinates 3 ≃ₗ[ℝ] Coordinates 3}
    (hx : inNormalForm x) : inNormalForm x⁻¹ := by
  rcases hx with ⟨a, b, c, rfl⟩
  have hfa : inNormalForm (tetraFlip ^ a.val)⁻¹ := by
    fin_cases a
    · simp [one_inNormalForm]
    · simp only [pow_one, tetraFlip_inv_eq]
      exact mul_tetraFlip_left one_inNormalForm
  have hgb : inNormalForm (flip2 ^ b.val)⁻¹ := by
    fin_cases b
    · simp [one_inNormalForm]
    · simp only [pow_one, flip2_inv_eq]
      exact mul_flip2_left one_inNormalForm
  have hcc : inNormalForm (tetraCycle ^ c.val)⁻¹ := by
    fin_cases c
    · simp [one_inNormalForm]
    · simp only [pow_one, tetraCycle_inv_eq]
      exact mul_tetraCycle_left (mul_tetraCycle_left one_inNormalForm)
    · have h2inv : (tetraCycle ^ 2)⁻¹ = tetraCycle := by
        apply inv_eq_of_mul_eq_one_left
        simpa only [pow_two, mul_assoc] using tetraCycle_cube
      rw [show (⟨2, by decide⟩ : Fin 3).val = 2 from rfl, h2inv]
      exact mul_tetraCycle_left one_inNormalForm
  simpa only [mul_inv_rev, mul_assoc] using mul_inNormalForm hcc (mul_inNormalForm hgb hfa)

private def normalFormSubgroup : Subgroup (Coordinates 3 ≃ₗ[ℝ] Coordinates 3) where
  carrier := inNormalForm
  one_mem' := one_inNormalForm
  mul_mem' := mul_inNormalForm
  inv_mem' := inv_inNormalForm

end OMA.P_mo_337937_R1_H4

theorem OMA.solution : OMA.R_mo_337937_R1.H4 := by
  intro g
  have hsub : tetrahedralGroup ≤ OMA.P_mo_337937_R1_H4.normalFormSubgroup := by
    rw [tetrahedralGroup, Subgroup.closure_le]
    intro x hx
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
        x = OMA.S_mo_337937.tetraCycle ∨ x = OMA.S_mo_337937.tetraFlip) with rfl | rfl
    · exact OMA.P_mo_337937_R1_H4.mul_tetraCycle_left OMA.P_mo_337937_R1_H4.one_inNormalForm
    · exact OMA.P_mo_337937_R1_H4.mul_tetraFlip_left OMA.P_mo_337937_R1_H4.one_inNormalForm
  exact hsub g.prop
