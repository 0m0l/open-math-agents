import OMAStatements.S_mo_436975
import Mathlib

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  let ev : Fin n → ℂ := Complex.ofReal ∘ hA.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal ev
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * star U := by
    have hs := hA.spectral_theorem
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hs
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, star U, hU_mul, hstar_U⟩, rfl⟩
  have hchar : A.charpoly = ∏ i : Fin n, (X - C (ev i)) := by
    have hsim : A.charpoly = D.charpoly := by
      rw [hspec]
      have hinv : star U = U⁻¹ := by
        have h1 : star U * U = 1 := hstar_U
        have h2 : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_isUnit_det U |>.mp hU_unit)
        calc
          star U = star U * (U * U⁻¹) := by rw [h2, Matrix.mul_one]
          _ = (star U * U) * U⁻¹ := by rw [Matrix.mul_assoc]
          _ = U⁻¹ := by rw [h1, Matrix.one_mul]
      rw [hinv]
      exact Matrix.charpoly_mul_comm _ _ |>.trans (by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U (isUnit_iff_isUnit_det U |>.mp hU_unit), Matrix.one_mul])
    rw [hsim, Matrix.charpoly_diagonal]
  have hrank : A.rank = (Finset.univ.filter fun i : Fin n => ev i ≠ 0).card := by
    have h1 : A.rank = D.rank := by
      rw [hspec]
      have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
      have hS_det : IsUnit (star U).det := by
        refine (Matrix.isUnit_iff_isUnit_det (star U)).mp ?_
        exact ⟨⟨star U, U, hstar_U, hU_mul⟩, rfl⟩
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hS_det,
          Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_det]
    rw [h1]
    -- Rank of diagonal matrix over a field = number of nonzero diagonal entries
    have hker : D.rank = (Finset.univ.filter fun i : Fin n => ev i ≠ 0).card := by
      classical
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ev i ≠ 0
      have hrange : LinearMap.range D.mulVecLin =
          Submodule.span ℂ ((fun i : Fin n => Pi.single (M := fun _ : Fin n => ℂ) i (1 : ℂ)) '' (S : Set (Fin n))) := by
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          have hv : D.mulVecLin v = ∑ i ∈ S, (ev i * v i) • Pi.single i (1 : ℂ) := by
            ext j
            simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq]
            by_cases hj : j ∈ S
            · simp [hj]
            · have h0 : ev j = 0 := by simpa [S] using hj
              simp [hj, h0]
          rw [hv]
          exact Submodule.sum_mem _ fun i hi =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          have hne : ev i ≠ 0 := (Finset.mem_filter.mp hi).2
          refine ⟨Pi.single i (ev i)⁻¹, ?_⟩
          ext j
          simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Pi.single_apply]
          by_cases hji : j = i
          · subst hji; simp [hne]
          · simp [hji]
      rw [Matrix.rank, hrange]
      have hli : LinearIndependent ℂ (fun i : S => Pi.single (M := fun _ : Fin n => ℂ) i.1 (1 : ℂ)) := by
        have hfun : (fun i : S => Pi.single (M := fun _ : Fin n => ℂ) i.1 (1 : ℂ)) =
            (⇑(Pi.basisFun ℂ (Fin n)) ∘ Subtype.val) := by
          funext i
          simp [Pi.basisFun_apply]
        rw [hfun]
        exact (Pi.basisFun ℂ (Fin n)).linearIndependent.comp Subtype.val Subtype.val_injective
      have hspan_eq : Submodule.span ℂ ((fun i : Fin n => Pi.single (M := fun _ : Fin n => ℂ) i (1 : ℂ)) '' (S : Set (Fin n))) =
          Submodule.span ℂ (Set.range fun i : S => Pi.single (M := fun _ : Fin n => ℂ) i.1 (1 : ℂ)) := by
        congr 1; ext x; simp
      rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_coe]
    exact hker
  -- Factor charpoly = X ^ Z.card * q with q.coeff 0 ≠ 0
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ev i ≠ 0
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ev i = 0
  have hSZ_disj : Disjoint S Z := by
    rw [Finset.disjoint_left]
    intro i hiS hiZ
    exact (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hiZ).2
  have hSZ_union : S ∪ Z = Finset.univ := by
    ext i
    simp only [S, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ne_or_eq (ev i) 0
  have hSZ_card : S.card + Z.card = n := by
    have h := congrArg Finset.card hSZ_union
    rw [Finset.card_union_of_disjoint hSZ_disj, Finset.card_univ, Fintype.card_fin] at h
    exact h
  let q : ℂ[X] := ∏ i ∈ S, (X - C (ev i))
  have hchar_fac : A.charpoly = X ^ Z.card * q := by
    rw [hchar, ← hSZ_union, Finset.prod_union hSZ_disj, mul_comm]
    congr 1
    calc
      ∏ i ∈ Z, (X - C (ev i)) = ∏ _i ∈ Z, (X : ℂ[X]) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      _ = X ^ Z.card := Finset.prod_const _
  have hq0 : q.coeff 0 ≠ 0 := by
    have : q.coeff 0 = ∏ i ∈ S, (-ev i) := by
      dsimp only [q]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [this, Finset.prod_ne_zero_iff]
    intro i hi
    exact neg_ne_zero.mpr (Finset.mem_filter.mp hi).2
  have hS_eq : (Finset.univ.filter fun i : Fin n => ev i ≠ 0).card = S.card := by
    congr 1
  rw [hrank, hS_eq, hchar_fac]
  constructor
  · intro hle j hj
    have hjZ : j < Z.card := by omega
    rw [Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hjZ]
  · intro hzero
    by_contra hgt
    have hZ_lt : Z.card < n - r := by omega
    have h0 := hzero Z.card hZ_lt
    rw [Polynomial.coeff_X_pow_mul'] at h0
    simp at h0
    exact hq0 h0
