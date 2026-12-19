import OMAStatements.S_mo_134188

open OMA.S_mo_134188

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  constructor
  · rintro ⟨h_ne, hΦ, hΩ⟩
    refine ⟨fun j => Ω 0 / Ω j, (Ω 0)⁻¹, inv_ne_zero (h_ne 0).2, div_self (h_ne 0).2, ?_, ?_, ?_⟩
    · refine ⟨fun j => div_ne_zero (h_ne 0).2 (h_ne j).2, ?_, ?_⟩
      · intro i
        have h_eq : rowForm φ X (fun j => Ω 0 / Ω j) i = Ω 0 * Φ i := by
          simp only [rowForm, hΦ i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hΩj : Ω j ≠ 0 := (h_ne j).2
          field_simp
        rw [h_eq]
        exact mul_ne_zero (h_ne 0).2 (h_ne i).1
      · intro j
        have hr_ne : ∀ i, rowForm φ X (fun k => Ω 0 / Ω k) i ≠ 0 := by
          intro i
          have h_eq : rowForm φ X (fun k => Ω 0 / Ω k) i = Ω 0 * Φ i := by
            simp only [rowForm, hΦ i, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hΩk : Ω k ≠ 0 := (h_ne k).2
            field_simp
          rw [h_eq]
          exact mul_ne_zero (h_ne 0).2 (h_ne i).1
        have hP_ne : (∏ i, rowForm φ X (fun k => Ω 0 / Ω k) i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => hr_ne i
        have h_erase : ∀ i, ∏ h ∈ Finset.univ.erase i, rowForm φ X (fun k => Ω 0 / Ω k) h =
            (∏ h, rowForm φ X (fun k => Ω 0 / Ω k) h) / rowForm φ X (fun k => Ω 0 / Ω k) i := by
          intro i
          rw [eq_div_iff (hr_ne i), mul_comm]
          exact Finset.mul_prod_erase Finset.univ (fun h => rowForm φ X (fun k => Ω 0 / Ω k) h) (Finset.mem_univ i)
        simp_rw [h_erase]
        have h_row : ∀ i, rowForm φ X (fun k => Ω 0 / Ω k) i = Ω 0 * Φ i := by
          intro i
          simp only [rowForm, hΦ i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hΩk : Ω k ≠ 0 := (h_ne k).2
          field_simp
        have h_sum : (∑ i, φ i j * X i * ((∏ h, rowForm φ X (fun k => Ω 0 / Ω k) h) / rowForm φ X (fun k => Ω 0 / Ω k) i)) =
            (∏ h, rowForm φ X (fun k => Ω 0 / Ω k) h) * (Ω 0)⁻¹ * (∑ i, φ i j * X i / Φ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h_row i]
          have h0 : Ω 0 ≠ 0 := (h_ne 0).2
          have hΦi : Φ i ≠ 0 := (h_ne i).1
          field_simp
        rw [h_sum, ← hΩ j]
        have h0 : Ω 0 ≠ 0 := (h_ne 0).2
        have hΩj : Ω j ≠ 0 := (h_ne j).2
        field_simp
    · intro i
      simp only [rowForm, hΦ i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : Ω 0 ≠ 0 := (h_ne 0).2
      have hΩj : Ω j ≠ 0 := (h_ne j).2
      field_simp
    · intro j
      have h0 : Ω 0 ≠ 0 := (h_ne 0).2
      have hΩj : Ω j ≠ 0 := (h_ne j).2
      field_simp
  · rintro ⟨y, c, hc, _, ⟨hy_ne, hr_ne, hpoly⟩, hΦ, hΩ⟩
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hΦ i]
      exact mul_ne_zero hc (hr_ne i)
    · rw [hΩ i]
      exact inv_ne_zero (mul_ne_zero hc (hy_ne i))
    · intro i
      rw [hΦ i, rowForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΩ j, div_inv_eq_mul]
      ring
    · intro j
      have hP_ne : (∏ i, rowForm φ X y i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hr_ne i
      have h_erase : ∀ i, ∏ h ∈ Finset.univ.erase i, rowForm φ X y h =
          (∏ h, rowForm φ X y h) / rowForm φ X y i := by
        intro i
        rw [eq_div_iff (hr_ne i), mul_comm]
        exact Finset.mul_prod_erase Finset.univ (fun h => rowForm φ X y h) (Finset.mem_univ i)
      have h_poly_j := hpoly j
      simp_rw [h_erase] at h_poly_j
      have h_factor : y j * ∑ i, φ i j * X i * ((∏ h, rowForm φ X y h) / rowForm φ X y i) =
          (y j * ∑ i, φ i j * X i / rowForm φ X y i) * (∏ h, rowForm φ X y h) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hri : rowForm φ X y i ≠ 0 := hr_ne i
        field_simp
      rw [h_factor] at h_poly_j
      have h_one : y j * ∑ i, φ i j * X i / rowForm φ X y i = 1 :=
        mul_right_cancel₀ hP_ne (by rw [one_mul]; exact h_poly_j)
      rw [hΩ j]
      have hyj : y j ≠ 0 := hy_ne j
      have h_sum_eq : (∑ i, φ i j * X i / Φ i) = c⁻¹ * ∑ i, φ i j * X i / rowForm φ X y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hΦ i]
        have hri : rowForm φ X y i ≠ 0 := hr_ne i
        field_simp
      rw [h_sum_eq]
      have h_inv : (∑ i, φ i j * X i / rowForm φ X y i) = (y j)⁻¹ := by
        rw [← one_div, eq_div_iff hyj, mul_comm]
        exact h_one
      rw [h_inv]
      field_simp
