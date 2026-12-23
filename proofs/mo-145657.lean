import OMAStatements.S_mo_145657

open OMA.S_mo_145657

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_145657.main := by
  rintro ⟨F, hperp, hind⟩
  have li : ∀ u v w : Fin 3 → ℝ, LinearIndependent ℝ ![u, v, w] ↔ det ![u, v, w] ≠ 0 := by
    intro u v w
    rw [← isUnit_iff_ne_zero]
    exact linearIndependent_rows_iff_isUnit.trans (isUnit_iff_isUnit_det (of ![u, v, w]))
  let c : (Fin 3 → ℝ) → ℝ := fun v => (Real.sqrt (v ⬝ᵥ v))⁻¹
  have hc : ∀ v : Fin 3 → ℝ, v ≠ 0 → c v ≠ 0 ∧ (c v • v) ⬝ᵥ (c v • v) = 1 := by
    intro v hv
    have hpos : 0 < v ⬝ᵥ v := (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)).lt_of_ne'
      (mt dotProduct_self_eq_zero.1 hv)
    have hs := Real.sqrt_pos.2 hpos
    refine ⟨inv_ne_zero hs.ne', ?_⟩
    simp only [c, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  classical
  let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v =>
    if h : v = 0 then 0 else (F ⟨c v • v, (hc v h).2⟩).1
  have h1 : ∀ v, G v ⬝ᵥ v = 0 := by
    intro v
    by_cases h : v = 0
    · simp [h]
    · have := hperp ⟨c v • v, (hc v h).2⟩
      simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, (hc v h).1, false_or] at this
      simpa [G, h] using this
  have h3 : ∀ u v w : Fin 3 → ℝ, det ![u, v, w] ≠ 0 → det ![G u, G v, G w] ≠ 0 := by
    intro u v w H
    have hu : u ≠ 0 := fun h => H (det_eq_zero_of_row_eq_zero 0 (by simp [h]))
    have hv : v ≠ 0 := fun h => H (det_eq_zero_of_row_eq_zero 1 (by simp [h]))
    have hw : w ≠ 0 := fun h => H (det_eq_zero_of_row_eq_zero 2 (by simp [h]))
    simp only [G, dif_neg hu, dif_neg hv, dif_neg hw, ← li]
    apply hind
    have e : ![c u • u, c v • v, c w • w] =
        of fun i j => ![c u, c v, c w] i * ![u, v, w] i j := by
      ext i j
      fin_cases i <;> rfl
    rw [li, e]
    erw [det_mul_column]
    simp [Fin.prod_univ_three, H, (hc u hu).1, (hc v hv).1, (hc w hw).1]
  have L : ∀ a b, G a ⬝ᵥ b ≠ 0 → G b ⬝ᵥ a = 0 := by
    intro a b hab
    by_contra hba
    refine h3 (G a ⨯₃ G b) a b ?_ ?_
    · rw [← triple_product_eq_det, cross_dot_cross, h1, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hab hba
    · rw [← triple_product_eq_det, h1]
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have hee : e ⬝ᵥ e = 1 := by simp [e, vec3_dotProduct]
  let y := G e
  have hye : y ⬝ᵥ e = 0 := h1 e
  have hyy : y ⬝ᵥ y = 1 := by
    simp only [y, G, dif_neg he]
    exact (F _).2
  let z := e ⨯₃ y
  have hzz : z ⬝ᵥ z = 1 := by
    rw [cross_dot_cross, hee, hyy, dotProduct_comm e, hye]; ring
  have key : ∀ x, y ⬝ᵥ x = 1 → G x ⬝ᵥ e = 0 := fun x hx => L e x (by
    change y ⬝ᵥ x ≠ 0
    simp [hx])
  have hx : G (e + y) ⬝ᵥ e = 0 := key _ (by rw [dotProduct_add, hye, hyy, zero_add])
  have hw : G (e + y + z) ⬝ᵥ e = 0 := key _ (by
    rw [dotProduct_add, dotProduct_add, hye, hyy, dot_cross_self]; ring)
  apply h3 e (e + y) (e + y + z)
  · rw [← triple_product_eq_det, map_add _ (e + y), cross_self, zero_add, map_add,
      LinearMap.add_apply, dotProduct_add, dot_self_cross, zero_add,
      triple_product_permutation, triple_product_permutation, hzz]
    exact one_ne_zero
  · refine exists_mulVec_eq_zero_iff.1 ⟨e, he, ?_⟩
    ext i
    fin_cases i
    exacts [hye, hx, hw]
