import OMAStatements.S_mo_42806
import Mathlib

open Matrix

theorem cramer_aux {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) (y : Fin d → ℝ) :
    ∃ c : Fin d → ℝ, y = c ᵥ* M ∧ ∀ i, (M.updateRow i y).det = c i * M.det := by
  refine ⟨y ᵥ* M⁻¹, ?_, ?_⟩
  · rw [vecMul_vecMul, nonsing_inv_mul _ hM, vecMul_one]
  · intro i
    have hy : y = (y ᵥ* M⁻¹) ᵥ* M := by
      rw [vecMul_vecMul, nonsing_inv_mul _ hM, vecMul_one]
    conv_lhs => rw [hy, vecMul_eq_sum]
    have := det_updateRow_sum M i (y ᵥ* M⁻¹)
    simpa using this

theorem core_aux {ι : Type} [Finite ι] {d : ℕ} (ψ : ι → (Fin d → ℝ))
    (h : ∃ u : Fin d → ι, (Matrix.of fun i => ψ (u i)).det ≠ 0) :
    ∃ v : Fin d → ι, ∀ y : ι, ∃ c : Fin d → ℝ, (∀ i, |c i| ≤ 1) ∧ ψ y = ∑ i, c i • ψ (v i) := by
  obtain ⟨u, hu⟩ := h
  haveI : Nonempty (Fin d → ι) := ⟨u⟩
  obtain ⟨v, hv⟩ := Finite.exists_max (fun w : Fin d → ι => |(Matrix.of fun i => ψ (w i)).det|)
  have hpos : 0 < |(Matrix.of fun i => ψ (v i)).det| :=
    lt_of_lt_of_le (abs_pos.mpr hu) (hv u)
  refine ⟨v, fun y => ?_⟩
  have hunit : IsUnit (Matrix.of fun i => ψ (v i)).det := (abs_pos.mp hpos).isUnit
  obtain ⟨c, hc, hc2⟩ := cramer_aux (Matrix.of fun i => ψ (v i)) hunit (ψ y)
  refine ⟨c, fun i => ?_, ?_⟩
  · have e : (Matrix.of fun i => ψ (v i)).updateRow i (ψ y)
        = Matrix.of fun k => ψ (Function.update v i y k) := by
      ext k j
      by_cases hk : k = i
      · subst hk; simp
      · simp [Matrix.updateRow_ne hk, Function.update_of_ne hk]
    have h1 := hv (Function.update v i y)
    rw [← e, hc2 i, abs_mul] at h1
    by_contra hlt
    push_neg at hlt
    nlinarith
  · rw [hc, vecMul_eq_sum]
    rfl

theorem OMA.S_mo_42806.main_thm : ∀ (n : ℕ) (C : Finset (Fin n → ℝ)),
    ∃ I ⊆ C, I.card ≤ Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ))) ∧
      ∀ (x x' : Fin n → ℝ) (α : ℝ), 0 ≤ α →
        (∀ y ∈ I, |y ⬝ᵥ x - y ⬝ᵥ x'| ≤ α) →
        ∀ y ∈ C, |y ⬝ᵥ x - y ⬝ᵥ x'| ≤
          (Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ))) : ℝ) * α := by
  intro n C
  set W := Submodule.span ℝ (C : Set (Fin n → ℝ)) with hW
  set d := Module.finrank ℝ W with hd
  let B : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let ψ : C → (Fin d → ℝ) := fun y => B.equivFun ⟨y.1, Submodule.subset_span y.2⟩
  have hex : ∃ u : Fin d → C, (Matrix.of fun i => ψ (u i)).det ≠ 0 := by
    obtain ⟨b, hbC, hspan, hli⟩ := exists_linearIndependent ℝ (C : Set (Fin n → ℝ))
    have hfin : b.Finite := (C.finite_toSet).subset hbC
    haveI : Fintype b := hfin.fintype
    have hcard : Fintype.card b = d := by
      rw [hd, hW, ← hspan]
      have := finrank_span_set_eq_card hli
      rw [Set.toFinset_card] at this
      exact this.symm
    let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
    let u : Fin d → C := fun i => ⟨(e i).1, hbC (e i).2⟩
    refine ⟨u, ?_⟩
    have h1 : LinearIndependent ℝ (fun i => (⟨(u i).1, Submodule.subset_span (u i).2⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      exact hli.comp e e.injective
    have h2 : LinearIndependent ℝ (fun i => ψ (u i)) :=
      h1.map' (B.equivFun : W →ₗ[ℝ] (Fin d → ℝ)) (LinearEquiv.ker _)
    have h3 := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun i => ψ (u i))).mp h2
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h3).ne_zero
  obtain ⟨v, hv⟩ := core_aux ψ hex
  refine ⟨Finset.univ.image (fun i => (v i).1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact (v i).2
  · exact (Finset.card_image_le).trans (by simp)
  · intro x x' α hα hI y hy
    obtain ⟨c, hc1, hc2⟩ := hv ⟨y, hy⟩
    have hy' : y = ∑ i, c i • (v i).1 := by
      have : B.equivFun (⟨y, Submodule.subset_span hy⟩ : W)
          = B.equivFun (∑ i, c i • (⟨(v i).1, Submodule.subset_span (v i).2⟩ : W)) := by
        rw [map_sum]; simp only [map_smul]; exact hc2
      have h5 := B.equivFun.injective this
      have h6 := congrArg Subtype.val h5
      simpa using h6
    rw [← dotProduct_sub]
    have hdot : y ⬝ᵥ (x - x') = ∑ i, c i * ((v i).1 ⬝ᵥ (x - x')) := by
      rw [hy']
      simp [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hdot]
    calc |∑ i, c i * ((v i).1 ⬝ᵥ (x - x'))| ≤ ∑ i, |c i * ((v i).1 ⬝ᵥ (x - x'))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, α := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          have := hI (v i).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rw [← dotProduct_sub] at this
          calc |c i| * |(v i).1 ⬝ᵥ (x - x')| ≤ 1 * α :=
                mul_le_mul (hc1 i) this (abs_nonneg _) zero_le_one
            _ = α := one_mul _
      _ = d * α := by simp

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := OMA.S_mo_42806.main_thm
