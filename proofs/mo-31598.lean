import OMAStatements.S_mo_31598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_31598.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. finrank so_{2d+1} = d(2d+1)
    intro K _ d h2 so
    let idx := {p : Fin (2 * d + 1) × Fin (2 * d + 1) // p.1 < p.2}
    let e : so ≃ₗ[K] (idx → K) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦
          ⟨Matrix.of fun i j ↦
              if h1 : i < j then f ⟨(i, j), h1⟩
              else if h2' : j < i then -f ⟨(j, i), h2'⟩
              else 0,
           by
            ext i j
            simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
            by_cases h1 : i < j
            · have h2' : ¬ j < i := not_lt.mpr (le_of_lt h1)
              simp [h1, h2']
            · by_cases h2' : j < i
              · simp [h1, h2']
              · simp [h1, h2']⟩
        left_inv := fun ⟨M, hM⟩ ↦ by
          ext i j
          simp only [Matrix.of_apply]
          by_cases h1 : i < j
          · simp [h1]
          · by_cases h2' : j < i
            · simp only [h1, h2', ↓reduceDIte]
              have h := congrFun (congrFun hM i) j
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
              linear_combination -h
            · have heq : i = j := le_antisymm (le_of_not_gt h2') (le_of_not_gt h1)
              subst heq
              simp only [lt_irrefl, ↓reduceDIte]
              have h := congrFun (congrFun hM i) i
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
              have h2M : (2 : K) * M i i = 0 := by linear_combination h
              exact ((mul_eq_zero.mp h2M).resolve_left h2).symm
        right_inv := fun f ↦ by
          funext ⟨⟨i, j⟩, hij⟩
          simp [hij] }
    rw [e.finrank_eq, Module.finrank_pi]
    have hcard : Fintype.card idx = d * (2 * d + 1) := by
      have hsum : Fintype.card idx = ∑ j : Fin (2 * d + 1), j.1 := by
        let e2 : idx ≃ Σ j : Fin (2 * d + 1), Fin j.1 :=
          { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.1, hij⟩⟩
            invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, by omega⟩, j), i.2⟩
            left_inv := fun ⟨⟨i, j⟩, _⟩ ↦ rfl
            right_inv := fun ⟨j, i⟩ ↦ rfl }
        rw [Fintype.card_congr e2, Fintype.card_sigma]
        simp
      rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]
      simp only [Nat.add_sub_cancel]
      rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring,
        Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact hcard
  · -- 2. sp_{2d} block count d^2 + 2 * d(d+1)/2 = d(2d+1)
    intro d
    have hev : 2 ∣ d * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rw [Nat.mul_div_cancel' hev]; ring
  · -- 3. sp_2 = sl_2
    intro K _ M J
    constructor
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp [J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01
      rw [Matrix.trace_fin_two]
      exact h01
    · intro htr
      rw [Matrix.trace_fin_two] at htr
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> first | exact htr | linear_combination htr | linear_combination -htr | ring
  · -- 4. Explicit parameterization of so(2, 1)
    intro K _ h2 Q φ
    refine ⟨?_, ?_⟩
    · intro u v huv
      funext i
      fin_cases i
      · have := congrFun (congrFun huv 1) 0; simpa [φ] using this
      · have := congrFun (congrFun huv 0) 2; simpa [φ] using this
      · have := congrFun (congrFun huv 1) 2; simpa [φ] using this
    · intro M
      constructor
      · intro hM
        have hent : ∀ i j : Fin 3, (M.transpose * Q + Q * M) i j = 0 :=
          fun i j ↦ congrFun (congrFun hM i) j
        have h00 := hent 0 0; have h11 := hent 1 1; have h22 := hent 2 2
        have h01 := hent 0 1; have h02 := hent 0 2; have h12 := hent 1 2
        simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h00 h11 h22 h01 h02 h12
        have hd0 : M 0 0 = 0 := (mul_eq_zero.mp (show (2 : K) * M 0 0 = 0 by linear_combination h00)).resolve_left h2
        have hd1 : M 1 1 = 0 := (mul_eq_zero.mp (show (2 : K) * M 1 1 = 0 by linear_combination h11)).resolve_left h2
        have hd2 : M 2 2 = 0 := (mul_eq_zero.mp (show (2 : K) * M 2 2 = 0 by linear_combination -h22)).resolve_left h2
        refine ⟨![M 1 0, M 0 2, M 1 2], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [φ, hd0, hd1, hd2]
        · linear_combination -h01
        · linear_combination h02
        · linear_combination h12
      · rintro ⟨v, rfl⟩
        ext i j
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [φ, Q] <;> ring
