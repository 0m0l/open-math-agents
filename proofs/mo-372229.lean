import OMAStatements.S_mo_372229

open OMA.S_mo_372229

universe u

private theorem mo372229_shift (R : Type u) [CommRing R] (L M Q : Fin 3 → R) :
    ∑ i : Fin 3, L i * koszulShift L M Q i = ∑ i : Fin 3, L i * Q i := by
  simp [Fin.sum_univ_three, koszulShift]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_372229.main := by
  classical
  have degrees (σ : Equiv.Perm (Fin 4)) : ∑ i : Fin 4, fibEntryDeg (σ i) i = 6 := by
    have profile (i j : Fin 4) :
        fibEntryDeg i j = 1 + (if i.val < 3 then 0 else 1) +
          (if j.val < 3 then 0 else 1) := by
      unfold fibEntryDeg
      split <;> split <;> rfl
    simp only [profile, Finset.sum_add_distrib]
    rw [Equiv.sum_comp σ (fun i : Fin 4 => if i.val < 3 then (0 : ℕ) else 1)]
    decide
  refine ⟨?_, ?_, mo372229_shift, ?_, ?_, ⟨degrees, ?_⟩, ?_⟩
  · intro R _ L Q h
    simp [h]
  · intro R _ L Q h
    simp [h]
  · intro R _ g L Q
    change (g.val.mulVec L) ⬝ᵥ ((g⁻¹).val.transpose.mulVec Q) = L ⬝ᵥ Q
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec]
    change ((g⁻¹ * g).val.mulVec L) ⬝ᵥ Q = L ⬝ᵥ Q
    simp
  · let L : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p => ![p 0, p 1, p 2] i
    let Q : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p => ![p 3 ^ 2, p 4 ^ 2, p 5 ^ 2] i
    let Q' : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p =>
      koszulShift (fun j => L j p) ![p 2, 0, 0] (fun j => Q j p) i
    have h p : ∑ i : Fin 3, L i p * Q i p =
        p 0 * p 3 ^ 2 + p 1 * p 4 ^ 2 + p 2 * p 5 ^ 2 := by
      simp [Fin.sum_univ_three, L, Q]
    refine ⟨L, Q, Q', h, ?_, ![0, 0, 1, 0, 0, 0], ?_, ?_⟩
    · intro p
      exact (mo372229_shift ℚ (fun i => L i p) ![p 2, 0, 0] (fun i => Q i p)).trans (h p)
    · intro i
      fin_cases i <;> change (0 : ℚ) ^ 2 = 0 <;> norm_num
    · intro hz
      have hh := hz 1
      change (0 : ℚ) ^ 2 + 0 * 0 - 1 * 1 = 0 at hh
      norm_num at hh
  · intro R _ M h c t
    simp only [Matrix.det_apply', h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      degrees, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  · refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    intro d _ hd
    omega
