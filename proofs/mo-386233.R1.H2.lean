import OMAReductions.R_mo_386233_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_386233_R1.H2 := by
  intro F _ _
  classical
  let : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F with hq
  rw [Nat.card_eq_fintype_card (α := F), ← hq]
  have hZpos : 0 < Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) :=
    Nat.card_pos
  have hLag : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) *
      Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
    simpa [Subgroup.index_eq_card] using
      Subgroup.index_mul_card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  have hSL : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1) := by
    let eSL : Matrix.SpecialLinearGroup (Fin 2) F ≃ {v : F × F // v ≠ (0, 0)} × F :=
      { toFun := fun M =>
          (⟨(M.1 0 0, M.1 1 0), by
            intro h
            have h0 : M.1 0 0 = 0 := congrArg Prod.fst h
            have h1 : M.1 1 0 = 0 := congrArg Prod.snd h
            have hdet := M.2
            rw [Matrix.det_fin_two, h0, h1] at hdet
            simp at hdet⟩,
          if M.1 0 0 ≠ 0 then M.1 0 1 else M.1 1 1)
        invFun := fun p =>
          if ha : p.1.1.1 ≠ 0 then
            ⟨!![p.1.1.1, p.2; p.1.1.2, p.1.1.1⁻¹ * (1 + p.2 * p.1.1.2)], by
              rw [Matrix.det_fin_two_of, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
                add_sub_cancel_right]⟩
          else
            have hc : p.1.1.2 ≠ 0 := by
              intro hc
              apply p.1.2
              ext
              · exact not_not.mp ha
              · exact hc
            ⟨!![0, -p.1.1.2⁻¹; p.1.1.2, p.2], by
              rw [Matrix.det_fin_two_of]
              simp [inv_mul_cancel₀ hc]⟩
        left_inv := fun M => by
          have hdet := M.2
          rw [Matrix.det_fin_two] at hdet
          by_cases ha : M.1 0 0 ≠ 0
          · apply Subtype.ext
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ha]
            have h1 : 1 + M.1 0 1 * M.1 1 0 = M.1 0 0 * M.1 1 1 := by
              linear_combination -hdet
            rw [h1, inv_mul_cancel_left₀ ha]
          · have ha0 : M.1 0 0 = 0 := not_not.mp ha
            have hc : M.1 1 0 ≠ 0 := by
              intro hc
              rw [ha0, hc] at hdet
              simp at hdet
            apply Subtype.ext
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ha0]
            have hbc : M.1 0 1 * M.1 1 0 = -1 := by
              rw [ha0] at hdet
              linear_combination -hdet
            calc
              -(M.1 1 0)⁻¹ = -1 * (M.1 1 0)⁻¹ := by simp
              _ = (M.1 0 1 * M.1 1 0) * (M.1 1 0)⁻¹ := by rw [hbc]
              _ = M.1 0 1 := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
        right_inv := fun ⟨⟨⟨a, c⟩, hne⟩, t⟩ => by
          by_cases ha : a ≠ 0
          · simp [ha]
          · have ha0 : a = 0 := not_not.mp ha
            subst ha0
            simp }
    rw [Nat.card_congr eSL, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, ← hq, ← sq, mul_comm]
  have hZ : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      Nat.gcd 2 (q - 1) := by
    let E12 : Matrix.SpecialLinearGroup (Fin 2) F :=
      ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; simp⟩
    let E21 : Matrix.SpecialLinearGroup (Fin 2) F :=
      ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two_of]; simp⟩
    have hZ_entries : ∀ M : Matrix.SpecialLinearGroup (Fin 2) F,
        M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) →
        M.1 1 0 = 0 ∧ M.1 0 1 = 0 ∧ M.1 1 1 = M.1 0 0 ∧ M.1 0 0 ^ 2 = 1 := by
      intro M hM
      rw [Subgroup.mem_center_iff] at hM
      have h12 : (E12 : Matrix (Fin 2) (Fin 2) F) * M = M * E12 := by
        simpa [Matrix.SpecialLinearGroup.coe_mul] using
          congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F =>
            (X : Matrix (Fin 2) (Fin 2) F)) (hM E12)
      have h21 : (E21 : Matrix (Fin 2) (Fin 2) F) * M = M * E21 := by
        simpa [Matrix.SpecialLinearGroup.coe_mul] using
          congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F =>
            (X : Matrix (Fin 2) (Fin 2) F)) (hM E21)
      have hc00 := congrFun (congrFun h12 0) 0
      have hc01 := congrFun (congrFun h12 0) 1
      have hc11 := congrFun (congrFun h21 1) 1
      simp [E12, E21, Matrix.mul_apply, Fin.sum_univ_two] at hc00 hc01 hc11
      have h10 : M.1 1 0 = 0 := by linear_combination hc00
      have h01 : M.1 0 1 = 0 := by linear_combination hc11
      have h11 : M.1 1 1 = M.1 0 0 := by linear_combination hc01
      have hsq : M.1 0 0 ^ 2 = 1 := by
        have hdet := M.2
        rw [Matrix.det_fin_two, h10, h01, h11] at hdet
        simpa [sq] using hdet
      exact ⟨h10, h01, h11, hsq⟩
    let eZ : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ≃ {u : F // u ^ 2 = 1} :=
      { toFun := fun M => ⟨M.1.1 0 0, (hZ_entries M.1 M.2).2.2.2⟩
        invFun := fun u =>
          let S : Matrix.SpecialLinearGroup (Fin 2) F :=
            ⟨!![u.1, 0; 0, u.1], by rw [Matrix.det_fin_two_of]; simpa [sq] using u.2⟩
          ⟨S, by
            rw [Subgroup.mem_center_iff]
            intro g
            apply Subtype.ext
            change (g : Matrix (Fin 2) (Fin 2) F) * S = S * g
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [S, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]⟩
        left_inv := fun M => by
          obtain ⟨h10, h01, h11, _⟩ := hZ_entries M.1 M.2
          apply Subtype.ext
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h10, h01, h11]
        right_inv := fun u => by
          apply Subtype.ext
          simp }
    rw [Nat.card_congr eZ, Nat.card_eq_fintype_card]
    by_cases h2 : (2 : F) = 0
    · have hneg1 : (-1 : F) = 1 := by
        have h11 : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
        exact (eq_neg_of_add_eq_zero_left h11).symm
      have hsub : ∀ x : {u : F // u ^ 2 = 1}, x = ⟨1, one_pow 2⟩ := by
        intro ⟨u, hu⟩
        apply Subtype.ext
        rcases sq_eq_one_iff.mp hu with rfl | rfl
        · rfl
        · exact hneg1
      have hcard1 : Fintype.card {u : F // u ^ 2 = 1} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_pow 2⟩, hsub⟩
      have h2q : 2 ∣ q := by
        have ho : addOrderOf (1 : F) = 2 := by
          apply addOrderOf_eq_prime (p := 2)
          · simpa [nsmul_eq_mul] using h2
          · exact one_ne_zero
        rw [← ho, hq]
        exact addOrderOf_dvd_card
      have hqpos : 1 ≤ q := Fintype.card_pos
      have hmod : (q - 1) % 2 = 1 := by
        obtain ⟨k, hk⟩ := h2q
        omega
      rw [hcard1, Nat.gcd_rec, hmod]
      rfl
    · have h1ne : (1 : F) ≠ -1 := by
        intro h
        apply h2
        have h11 : (1 : F) + 1 = 0 := by
          calc
            (1 : F) + 1 = 1 + (-1) := by rw [← h]
            _ = 0 := add_neg_cancel 1
        simpa [one_add_one_eq_two] using h11
      have hcard2 : Fintype.card {u : F // u ^ 2 = 1} = 2 := by
        rw [Fintype.card_subtype]
        have hset : Finset.univ.filter (fun u : F => u ^ 2 = 1) = {1, -1} := by
          ext u
          simp [sq_eq_one_iff]
        rw [hset, Finset.card_pair h1ne]
      have h2qm1 : 2 ∣ q - 1 := by
        have ho : orderOf (-1 : Fˣ) = 2 := by
          apply orderOf_eq_prime (p := 2)
          · ext
            simp
          · intro h
            exact h1ne (congrArg Units.val h).symm
        rw [← ho, hq, ← Fintype.card_units]
        exact orderOf_dvd_card
      rw [hcard2, Nat.gcd_eq_left h2qm1]
  rw [← Nat.mul_div_cancel (Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) hZpos,
    hLag, hSL, hZ]
