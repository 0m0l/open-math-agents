import OMAStatements.S_mo_333773
import Mathlib

namespace Mo333773Proof

private local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private lemma exists_eigenvalue : ∃ lam : ℤ_[11], lam ^ 2 - 3 * lam + 1 = 0 := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  have hF : F.aeval (-2 : ℤ_[11]) = ((11 : ℤ) : ℤ_[11]) := by
    simp [F, map_ofNat]
    norm_num
  have hdF : F.derivative.aeval (-2 : ℤ_[11]) = ((-7 : ℤ) : ℤ_[11]) := by
    simp [F, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one, map_ofNat]
    norm_num
  have h11 : ‖((11 : ℤ) : ℤ_[11])‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd 11).mpr dvd_rfl
  have h7 : ‖((-7 : ℤ) : ℤ_[11])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
    have hd := (PadicInt.norm_int_lt_one_iff_dvd (-7)).mp h
    norm_num at hd
  have hnorm : ‖F.aeval (-2 : ℤ_[11])‖ < ‖F.derivative.aeval (-2 : ℤ_[11])‖ ^ 2 := by
    rw [hF, hdF, h7]
    simpa using h11
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  simpa [F, map_ofNat] using hz

private def gInt : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![(2 : ℤ), 1; 1, 1], by norm_num [Matrix.det_fin_two]⟩

private noncomputable def gAway :
    Matrix.SpecialLinearGroup (Fin 2) (Localization.Away (11 : ℤ)) :=
  Matrix.SpecialLinearGroup.map (algebraMap ℤ (Localization.Away (11 : ℤ))) gInt

private noncomputable def gPadic : Matrix.SpecialLinearGroup (Fin 2) ℚ_[11] :=
  Matrix.SpecialLinearGroup.map (OMA.S_mo_333773.awayToPadic 11) gAway

private lemma gPadic_val : gPadic.1 = !![(2 : ℚ_[11]), 1; 1, 1] := by
  change (gInt.1.map (algebraMap ℤ (Localization.Away (11 : ℤ)))).map
    (OMA.S_mo_333773.awayToPadic 11) = !![(2 : ℚ_[11]), 1; 1, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gInt, map_ofNat]

private lemma gInt_pow_bounds (k : ℕ) :
    1 ≤ (gInt ^ k).1 0 0 ∧ 0 ≤ (gInt ^ k).1 1 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmul : (gInt ^ (k + 1)).1 = gInt.1 * (gInt ^ k).1 := by
      rw [pow_succ']
      rfl
    have h00 : (gInt ^ (k + 1)).1 0 0 = 2 * (gInt ^ k).1 0 0 + (gInt ^ k).1 1 0 := by
      rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [gInt]
    have h10 : (gInt ^ (k + 1)).1 1 0 = (gInt ^ k).1 0 0 + (gInt ^ k).1 1 0 := by
      rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [gInt]
    omega

private lemma gInt_pow_strictMono : StrictMono (fun k : ℕ => (gInt ^ k).1 0 0) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hmul : (gInt ^ (k + 1)).1 = gInt.1 * (gInt ^ k).1 := by
    rw [pow_succ']
    rfl
  have h00 : (gInt ^ (k + 1)).1 0 0 = 2 * (gInt ^ k).1 0 0 + (gInt ^ k).1 1 0 := by
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [gInt]
  have hb := gInt_pow_bounds k
  omega

private noncomputable def awayToRat : Localization.Away (11 : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (11 : ℤ) (g := Int.castRingHom ℚ)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma awayToRat_gAway_pow (k : ℕ) :
    awayToRat ((gAway ^ k).1 0 0) = ((gInt ^ k).1 0 0 : ℚ) := by
  have h1 : Matrix.SpecialLinearGroup.map awayToRat gAway =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) gInt := by
    ext i j
    change awayToRat (algebraMap ℤ (Localization.Away (11 : ℤ)) (gInt.1 i j)) =
      (Int.castRingHom ℚ) (gInt.1 i j)
    simp [awayToRat]
  have h2 : Matrix.SpecialLinearGroup.map awayToRat (gAway ^ k) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) (gInt ^ k) := by
    rw [map_pow, h1, ← map_pow]
  exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℚ => M.1 0 0) h2

private lemma gAway_pow_injective : Function.Injective (fun k : ℕ => gAway ^ k) := by
  intro k₁ k₂ hk
  dsimp only at hk
  have h1 : awayToRat ((gAway ^ k₁).1 0 0) = awayToRat ((gAway ^ k₂).1 0 0) :=
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (Localization.Away (11 : ℤ)) =>
      awayToRat (M.1 0 0)) hk
  rw [awayToRat_gAway_pow, awayToRat_gAway_pow] at h1
  exact gInt_pow_strictMono.injective (Int.cast_injective h1)

private lemma submodule_map_gPadic_pow {L : Submodule ℤ_[11] (Fin 2 → ℚ_[11])}
    (hL : L.map ((Matrix.toLin' gPadic.1).restrictScalars ℤ_[11]) = L) (k : ℕ) :
    L.map ((Matrix.toLin' (gPadic ^ k).1).restrictScalars ℤ_[11]) = L := by
  induction k with
  | zero =>
    have h1 : (Matrix.toLin' (gPadic ^ 0).1).restrictScalars ℤ_[11] = LinearMap.id := by
      ext x i
      simp
    rw [h1, Submodule.map_id]
  | succ k ih =>
    have hcomp :
        (Matrix.toLin' (gPadic ^ (k + 1)).1).restrictScalars ℤ_[11] =
          ((Matrix.toLin' (gPadic ^ k).1).restrictScalars ℤ_[11]).comp
            ((Matrix.toLin' gPadic.1).restrictScalars ℤ_[11]) := by
      ext x i
      have hpow : (gPadic ^ (k + 1)).1 = (gPadic ^ k).1 * gPadic.1 := by
        rw [pow_succ]
        rfl
      simp [hpow, Matrix.toLin'_apply]
    rw [hcomp, Submodule.map_comp, hL, ih]

private lemma exists_counterexample :
    ∃ v : Module.Basis (Fin 2) ℚ_[11] (Fin 2 → ℚ_[11]),
      ¬ (OMA.S_mo_333773.apartmentStabilizer 11 2 v).Finite := by
  obtain ⟨lam₁, hlam₁⟩ := exists_eigenvalue
  let lam₂ : ℤ_[11] := 3 - lam₁
  have hmul₁₂ : lam₁ * lam₂ = 1 := by
    dsimp [lam₂]
    linear_combination -hlam₁
  have hmul₂₁ : lam₂ * lam₁ = 1 := by
    rw [mul_comm]
    exact hmul₁₂
  have hlam₂ : lam₂ ^ 2 - 3 * lam₂ + 1 = 0 := by
    dsimp [lam₂]
    linear_combination hlam₁
  have h3coe : ((3 : ℤ_[11]) : ℚ_[11]) = 3 := by
    change (algebraMap ℤ_[11] ℚ_[11]) 3 = 3
    exact map_ofNat (algebraMap ℤ_[11] ℚ_[11]) 3
  have hlam₁_coe : (lam₁ : ℚ_[11]) ^ 2 - 3 * (lam₁ : ℚ_[11]) + 1 = 0 := by
    simpa [h3coe] using congrArg (algebraMap ℤ_[11] ℚ_[11]) hlam₁
  have hlam₂_coe : (lam₂ : ℚ_[11]) ^ 2 - 3 * (lam₂ : ℚ_[11]) + 1 = 0 := by
    simpa [h3coe] using congrArg (algebraMap ℤ_[11] ℚ_[11]) hlam₂
  have hneq : (lam₂ : ℚ_[11]) - (lam₁ : ℚ_[11]) ≠ 0 := by
    intro hsub
    have hcoe : (lam₂ : ℚ_[11]) = (lam₁ : ℚ_[11]) := sub_eq_zero.mp hsub
    have heq : lam₂ = lam₁ := Subtype.ext hcoe
    have h2 : 2 * lam₁ = 3 := by
      dsimp [lam₂] at heq
      linear_combination -heq
    have h5 : (5 : ℤ_[11]) = 0 := by
      linear_combination (2 * lam₁ - 3) * h2 - 4 * hlam₁
    exact (by norm_num : (5 : ℤ_[11]) ≠ 0) h5
  let M : Matrix (Fin 2) (Fin 2) ℚ_[11] :=
    !![1, 1; (lam₁ : ℚ_[11]) - 2, (lam₂ : ℚ_[11]) - 2]
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    have hMd : M.det = (lam₂ : ℚ_[11]) - (lam₁ : ℚ_[11]) := by
      simp [M, Matrix.det_fin_two]
    rw [hMd]
    exact hneq
  let e : (Fin 2 → ℚ_[11]) ≃ₗ[ℚ_[11]] (Fin 2 → ℚ_[11]) :=
    Matrix.toLinearEquiv (Pi.basisFun ℚ_[11] (Fin 2)) M hdet
  let v : Module.Basis (Fin 2) ℚ_[11] (Fin 2 → ℚ_[11]) :=
    (Pi.basisFun ℚ_[11] (Fin 2)).map e
  have hv0 : v 0 = ![1, (lam₁ : ℚ_[11]) - 2] := by
    ext i
    rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
    fin_cases i <;> simp [M, Fin.sum_univ_two]
  have hv1 : v 1 = ![1, (lam₂ : ℚ_[11]) - 2] := by
    ext i
    rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
    fin_cases i <;> simp [M, Fin.sum_univ_two]
  have heig0 : Matrix.toLin' gPadic.1 (v 0) = (lam₁ : ℚ_[11]) • v 0 := by
    ext i
    fin_cases i
    · simp [Matrix.toLin'_apply, gPadic_val, hv0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.toLin'_apply, gPadic_val, hv0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hlam₁_coe
  have heig1 : Matrix.toLin' gPadic.1 (v 1) = (lam₂ : ℚ_[11]) • v 1 := by
    ext i
    fin_cases i
    · simp [Matrix.toLin'_apply, gPadic_val, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.toLin'_apply, gPadic_val, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hlam₂_coe
  have hfix1 : ∀ a : Fin 2 → ℤ,
      (OMA.S_mo_333773.apartmentLattice v a).map
        ((Matrix.toLin' gPadic.1).restrictScalars ℤ_[11]) =
      OMA.S_mo_333773.apartmentLattice v a := by
    intro a
    let f : (Fin 2 → ℚ_[11]) →ₗ[ℤ_[11]] (Fin 2 → ℚ_[11]) :=
      (Matrix.toLin' gPadic.1).restrictScalars ℤ_[11]
    let w : Fin 2 → (Fin 2 → ℚ_[11]) := fun i => ((11 : ℚ_[11]) ^ (a i)) • v i
    have hfw0 : f (w 0) = lam₁ • w 0 := by
      change Matrix.toLin' gPadic.1 (((11 : ℚ_[11]) ^ (a 0)) • v 0) = lam₁ • w 0
      rw [LinearMap.map_smul, heig0]
      ext j
      simp [w, Algebra.smul_def]
      ring
    have hfw1 : f (w 1) = lam₂ • w 1 := by
      change Matrix.toLin' gPadic.1 (((11 : ℚ_[11]) ^ (a 1)) • v 1) = lam₂ • w 1
      rw [LinearMap.map_smul, heig1]
      ext j
      simp [w, Algebra.smul_def]
      ring
    change (Submodule.span ℤ_[11] (Set.range w)).map f = Submodule.span ℤ_[11] (Set.range w)
    rw [Submodule.map_span]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      match i with
      | 0 =>
        rw [hfw0]
        exact Submodule.smul_mem _ lam₁ (Submodule.subset_span ⟨0, rfl⟩)
      | 1 =>
        rw [hfw1]
        exact Submodule.smul_mem _ lam₂ (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      match i with
      | 0 =>
        have h0 : lam₂ • f (w 0) = w 0 := by
          rw [hfw0, smul_smul, hmul₂₁, one_smul]
        rw [← h0]
        exact Submodule.smul_mem _ lam₂
          (Submodule.subset_span ⟨w 0, ⟨0, rfl⟩, rfl⟩)
      | 1 =>
        have h1 : lam₁ • f (w 1) = w 1 := by
          rw [hfw1, smul_smul, hmul₁₂, one_smul]
        rw [← h1]
        exact Submodule.smul_mem _ lam₁
          (Submodule.subset_span ⟨w 1, ⟨1, rfl⟩, rfl⟩)
  refine ⟨v, ?_⟩
  have hmem : ∀ k : ℕ, gAway ^ k ∈ OMA.S_mo_333773.apartmentStabilizer 11 2 v := by
    intro k a
    refine ⟨1, ?_⟩
    have hmap : Matrix.SpecialLinearGroup.map (OMA.S_mo_333773.awayToPadic 11) (gAway ^ k) =
        gPadic ^ k := by
      rw [map_pow]
      rfl
    rw [hmap, submodule_map_gPadic_pow (hfix1 a) k]
    have hid :
        (((1 : ℚ_[11]ˣ) : ℚ_[11]) •
          (LinearMap.id : (Fin 2 → ℚ_[11]) →ₗ[ℚ_[11]] (Fin 2 → ℚ_[11]))).restrictScalars ℤ_[11] =
        LinearMap.id := by
      ext x i
      simp
    rw [hid, Submodule.map_id]
  exact Set.infinite_of_injective_forall_mem gAway_pow_injective hmem

end Mo333773Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333773.main) := by
  intro h
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨v, hv⟩ := Mo333773Proof.exists_counterexample
  exact hv (h 11 2 (by omega) v)
