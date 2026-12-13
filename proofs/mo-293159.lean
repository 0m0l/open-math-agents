import OMAStatements.S_mo_293159
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Perm.Sign

/-!
Use the Cauchy determinant for principal minors and logarithmic derivatives for traces.
-/

open Real Matrix Finset in
open scoped BigOperators Matrix.Norms.L2Operator in
open OMA.S_mo_293159 in
theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  have anglePos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < angle m i := by
    unfold angle
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have angleLt {m : ℕ} (hm : 0 < m) (i : Fin m) :
      angle m i < π / 2 := by
    unfold angle
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hi : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hpi : 0 < π := Real.pi_pos
    nlinarith
  have angleMono {m : ℕ} (hm : 0 < m) :
      StrictMono (angle m) := by
    intro i j hij
    unfold angle
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    gcongr
  have cosPos {m : ℕ} (hm : 0 < m) (i : Fin m) :
      0 < cos (angle m i) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [anglePos hm i, Real.pi_pos], angleLt hm i⟩
  have sinPos {m : ℕ} (hm : 0 < m) (i : Fin m) :
      0 < sin (angle m i) :=
    Real.sin_pos_of_pos_of_lt_pi (anglePos hm i)
      (by linarith [angleLt hm i, Real.pi_pos])
  have tanPos {m : ℕ} (hm : 0 < m) (i : Fin m) :
      0 < tan (angle m i) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (sinPos hm i) (cosPos hm i)
  have sinAdd {a b : ℝ} (ha : cos a ≠ 0) (hb : cos b ≠ 0) :
      sin (a + b) = cos a * cos b * (tan a + tan b) := by
    rw [Real.sin_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp
  have sinSub {a b : ℝ} (ha : cos a ≠ 0) (hb : cos b ≠ 0) :
      sin (b - a) = cos a * cos b * (tan b - tan a) := by
    rw [Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp
  have tanInj {m : ℕ} (hm : 0 < m) :
      Function.Injective (fun i : Fin m => tan (angle m i)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : 0 < angle m j - angle m i :=
        sub_pos.mpr (angleMono hm hlt)
      have hltpi : angle m j - angle m i < π := by
        linarith [anglePos hm i, angleLt hm j]
      have hsin : 0 < sin (angle m j - angle m i) :=
        Real.sin_pos_of_pos_of_lt_pi hsub hltpi
      rw [sinSub (cosPos hm i).ne' (cosPos hm j).ne', hij, sub_self,
        mul_zero] at hsin
      exact lt_irrefl 0 hsin
    · have hsub : 0 < angle m i - angle m j :=
        sub_pos.mpr (angleMono hm hlt)
      have hltpi : angle m i - angle m j < π := by
        linarith [anglePos hm j, angleLt hm i]
      have hsin : 0 < sin (angle m i - angle m j) :=
        Real.sin_pos_of_pos_of_lt_pi hsub hltpi
      rw [sinSub (cosPos hm j).ne' (cosPos hm i).ne', hij, sub_self,
        mul_zero] at hsin
      exact lt_irrefl 0 hsin
  let cauchy {k : ℕ} (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => 1 / (x i + x j)
  let schurMat {k : ℕ} (x : Fin (k + 1) → ℝ) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j =>
      if i = j then 1
      else if j = Fin.last k then -(2 * x (Fin.last k)) / (x i + x (Fin.last k))
      else 0
  have triangular {k : ℕ} (x : Fin (k + 1) → ℝ) :
      (schurMat x).BlockTriangular id := by
    intro i j hij
    simp only [id_eq] at hij
    have hne : i ≠ j := ne_of_gt hij
    have hlast : j ≠ Fin.last k := by
      intro h
      subst h
      exact not_lt.mpr (Fin.le_last i) hij
    simp [schurMat, hne, hlast]
  have schurDet {k : ℕ} (x : Fin (k + 1) → ℝ) : (schurMat x).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (triangular x)]
    simp [schurMat]
  have schurMul {k : ℕ} (x : Fin (k + 1) → ℝ)
      (i r : Fin (k + 1)) :
      (schurMat x * cauchy x) i r =
        if i = Fin.last k then 1 / (x (Fin.last k) + x r)
        else 1 / (x i + x r) - (2 * x (Fin.last k)) / (x i + x (Fin.last k)) *
          (1 / (x (Fin.last k) + x r)) := by
    rw [Matrix.mul_apply]
    by_cases hi : i = Fin.last k
    · subst hi
      rw [if_pos rfl, Finset.sum_eq_single (Fin.last k)]
      · simp [schurMat, cauchy]
      · intro b _ hb
        simp [schurMat, hb, hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi]
      have hsum : ∀ b : Fin (k + 1), b ∉ ({i, Fin.last k} : Finset (Fin (k + 1))) →
          schurMat x i b * cauchy x b r = 0 := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [schurMat, Ne.symm hb.1, hb.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, Fin.last k} : Finset (Fin (k + 1))))
        (fun b _ hb => hsum b hb)]
      rw [Finset.sum_pair hi]
      simp only [schurMat, cauchy, Matrix.of_apply, ↓reduceIte, hi, one_mul]
      ring
  have congruence {k : ℕ} (x : Fin (k + 1) → ℝ)
      (hx : ∀ i j, x i + x j ≠ 0) (i j : Fin (k + 1)) :
      (schurMat x * cauchy x * (schurMat x)ᵀ) i j =
        if i = Fin.last k ∧ j = Fin.last k then 1 / (2 * x (Fin.last k))
        else if i = Fin.last k ∨ j = Fin.last k then 0
        else ((x (Fin.last k) - x i) / (x i + x (Fin.last k))) * (1 / (x i + x j)) *
          ((x (Fin.last k) - x j) / (x j + x (Fin.last k))) := by
    have hlast_ne : x (Fin.last k) ≠ 0 := by
      intro h0
      apply hx (Fin.last k) (Fin.last k)
      rw [h0, add_zero]
    have hcol_last : ∀ a : Fin (k + 1), a ≠ Fin.last k →
        (schurMat x * cauchy x) a (Fin.last k) = 0 := by
      intro a ha
      rw [schurMul x, if_neg ha]
      have h1 := hx a (Fin.last k)
      have h2 := hx (Fin.last k) (Fin.last k)
      field_simp
      ring
    rw [Matrix.mul_apply]
    by_cases hj : j = Fin.last k
    · subst hj
      rw [Finset.sum_eq_single (Fin.last k)]
      · by_cases hi : i = Fin.last k
        · subst hi
          simp only [and_self, ↓reduceIte, Matrix.transpose_apply]
          rw [schurMul x, if_pos rfl]
          simp only [schurMat, Matrix.of_apply, ↓reduceIte, mul_one]
          ring
        · simp only [hi, false_and, ↓reduceIte, or_true, Matrix.transpose_apply]
          rw [hcol_last i hi, zero_mul]
      · intro b _ hb
        simp [schurMat, hb, hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum : ∀ b : Fin (k + 1), b ∉ ({j, Fin.last k} : Finset (Fin (k + 1))) →
          (schurMat x * cauchy x) i b * (schurMat x)ᵀ b j = 0 := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [schurMat, Ne.symm hb.1, hb.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({j, Fin.last k} : Finset (Fin (k + 1))))
        (fun b _ hb => hsum b hb), Finset.sum_pair hj]
      by_cases hi : i = Fin.last k
      · subst hi
        simp only [hj, and_false, ↓reduceIte, true_or, Matrix.transpose_apply]
        rw [schurMul x, if_pos rfl, schurMul x, if_pos rfl]
        simp only [schurMat, Matrix.of_apply, ↓reduceIte, hj]
        have h1 := hx (Fin.last k) j
        have h2 := hx j (Fin.last k)
        have h3 := hx (Fin.last k) (Fin.last k)
        field_simp
        ring
      · simp only [hi, hj, and_false, or_self, ↓reduceIte, Matrix.transpose_apply]
        rw [hcol_last i hi, zero_mul, add_zero]
        rw [schurMul x, if_neg hi]
        simp only [schurMat, Matrix.of_apply, ↓reduceIte, mul_one]
        have h1 := hx i j
        have h2 := hx i (Fin.last k)
        have h3 := hx (Fin.last k) j
        have h4 := hx j (Fin.last k)
        field_simp
        ring
  have blocks {k : ℕ} (x : Fin (k + 1) → ℝ)
      (hx : ∀ i j, x i + x j ≠ 0) :
      (schurMat x * cauchy x * (schurMat x)ᵀ).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks
          (Matrix.diagonal (fun i : Fin k => (x (Fin.last k) - x i.castSucc) /
            (x i.castSucc + x (Fin.last k))) *
            cauchy (fun i : Fin k => x i.castSucc) *
            Matrix.diagonal (fun i : Fin k => (x (Fin.last k) - x i.castSucc) /
              (x i.castSucc + x (Fin.last k))))
          0 0 (Matrix.of fun (_ _ : Fin 1) => 1 / (2 * x (Fin.last k))) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
        rw [congruence x hx]
        have hi : (Fin.castAdd 1 i) ≠ Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
          omega
        have hj : (Fin.castAdd 1 j) ≠ Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
          omega
        simp only [hi, hj, and_false, or_self, ↓reduceIte, cauchy, Matrix.of_apply]
        rfl
      | inr j =>
        fin_cases j
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [congruence x hx]
        have hi : (Fin.castAdd 1 i) ≠ Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
          omega
        have hj : Fin.natAdd k (0 : Fin 1) = Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
        simp [hi, hj]
    | inr i =>
      fin_cases i
      cases b with
      | inl j =>
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [congruence x hx]
        have hi : Fin.natAdd k (0 : Fin 1) = Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
        have hj : (Fin.castAdd 1 j) ≠ Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
          omega
        simp [hi, hj]
      | inr j =>
        fin_cases j
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply]
        rw [congruence x hx]
        have hi : Fin.natAdd k (0 : Fin 1) = Fin.last k := by
          simp [Fin.ext_iff, Fin.last]
        simp [hi]
  let rec cauchyDet : ∀ (k : ℕ) (x : Fin k → ℝ), (∀ i j, x i + x j ≠ 0) →
      (cauchy x).det =
        (∏ i : Fin k, 1 / (2 * x i)) *
          ∏ i : Fin k, ∏ j : Fin k, if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1
    | 0, x, _ => by simp [cauchy]
    | k + 1, x, hx => by
      have hx' : ∀ i j : Fin k, x i.castSucc + x j.castSucc ≠ 0 :=
        fun i j => hx i.castSucc j.castSucc
      have ih := cauchyDet k (fun i : Fin k => x i.castSucc) hx'
      have hdet_eq : (cauchy x).det =
          ((schurMat x * cauchy x * (schurMat x)ᵀ).submatrix
            finSumFinEquiv finSumFinEquiv).det := by
        rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          schurDet]
        ring
      rw [hdet_eq, blocks x hx, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ih]
      have h1x1 : (Matrix.of fun (_ _ : Fin 1) => 1 / (2 * x (Fin.last k))).det =
          1 / (2 * x (Fin.last k)) := by
        simp [Matrix.det_unique]
      rw [h1x1]
      have hprod1 : (∏ i : Fin (k + 1), 1 / (2 * x i)) =
          (∏ i : Fin k, 1 / (2 * x i.castSucc)) * (1 / (2 * x (Fin.last k))) :=
        Fin.prod_univ_castSucc (fun i => 1 / (2 * x i))
      have hprod2 : (∏ i : Fin (k + 1), ∏ j : Fin (k + 1),
            if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1) =
          (∏ i : Fin k, ∏ j : Fin k,
            if i < j then ((x j.castSucc - x i.castSucc) / (x i.castSucc + x j.castSucc)) ^ 2
            else 1) *
          ∏ i : Fin k, ((x (Fin.last k) - x i.castSucc) / (x i.castSucc + x (Fin.last k))) ^ 2 := by
        rw [Fin.prod_univ_castSucc]
        have hlast : (∏ j : Fin (k + 1),
            if Fin.last k < j then ((x j - x (Fin.last k)) / (x (Fin.last k) + x j)) ^ 2 else 1) =
            1 := by
          apply Finset.prod_eq_one
          intro j _
          rw [if_neg (not_lt.mpr (Fin.le_last j))]
        rw [hlast, mul_one]
        have hinner : ∀ i : Fin k, (∏ j : Fin (k + 1),
            if i.castSucc < j then ((x j - x i.castSucc) / (x i.castSucc + x j)) ^ 2 else 1) =
            (∏ j : Fin k,
              if i < j then ((x j.castSucc - x i.castSucc) / (x i.castSucc + x j.castSucc)) ^ 2
              else 1) *
            ((x (Fin.last k) - x i.castSucc) / (x i.castSucc + x (Fin.last k))) ^ 2 := by
          intro i
          rw [Fin.prod_univ_castSucc, if_pos (Fin.castSucc_lt_last i)]
          congr 1
        simp_rw [hinner, Finset.prod_mul_distrib]
      rw [hprod1, hprod2]
      have hsq : (∏ i : Fin k, ((x (Fin.last k) - x i.castSucc) / (x i.castSucc + x (Fin.last k)))) *
          (∏ i : Fin k, ((x (Fin.last k) - x i.castSucc) / (x i.castSucc + x (Fin.last k)))) =
          ∏ i : Fin k, ((x (Fin.last k) - x i.castSucc) / (x i.castSucc + x (Fin.last k))) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        congr 1; ext i; ring
      rw [← hsq]
      ring
  let rec cauchyPos : ∀ (k : ℕ) (x : Fin k → ℝ),
      (∀ i, 0 < x i) → Function.Injective x → (cauchy x).PosDef
    | 0, x, _, _ => by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · ext i; exact Fin.elim0 i
      · intro v hv
        exfalso
        apply hv
        ext i
        exact Fin.elim0 i
    | k + 1, x, hpos, hinj => by
      have hx : ∀ i j, x i + x j ≠ 0 := fun i j => (add_pos (hpos i) (hpos j)).ne'
      have hpos' : ∀ i : Fin k, 0 < x i.castSucc := fun i => hpos i.castSucc
      have hinj' : Function.Injective (fun i : Fin k => x i.castSucc) :=
        hinj.comp (Fin.castSucc_injective k)
      have ih : (cauchy (fun i : Fin k => x i.castSucc)).PosDef :=
        cauchyPos k (fun i => x i.castSucc) hpos' hinj'
      let d : Fin k → ℝ := fun i => (x (Fin.last k) - x i.castSucc) / (x i.castSucc + x (Fin.last k))
      have hd_ne : ∀ i : Fin k, d i ≠ 0 := by
        intro i
        apply div_ne_zero
        · intro h
          have heq := hinj (sub_eq_zero.mp h)
          exact (Fin.castSucc_lt_last i).ne' heq
        · exact hx i.castSucc (Fin.last k)
      let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal d
      have hD_inj : Function.Injective D.vecMul := by
        intro u v huv
        ext i
        have hi := congr_fun huv i
        simp only [D, Matrix.vecMul_diagonal] at hi
        exact mul_right_cancel₀ (hd_ne i) hi
      have htop : (D * cauchy (fun i : Fin k => x i.castSucc) * Dᴴ).PosDef :=
        ih.mul_mul_conjTranspose_same hD_inj
      have htop' : (D * cauchy (fun i : Fin k => x i.castSucc) * D).PosDef := by
        simpa [D, Matrix.diagonal_conjTranspose] using htop
      have hB_sub : ((schurMat x * cauchy x * (schurMat x)ᵀ).submatrix
          finSumFinEquiv finSumFinEquiv).PosDef := by
        rw [blocks x hx]
        refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
        · ext a b
          cases a <;> cases b <;>
            simp [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
          · simp only [cauchy, Matrix.of_apply]
            ring
        · intro v hv
          let v₁ : Fin k → ℝ := fun i => v (Sum.inl i)
          let v₂ : ℝ := v (Sum.inr 0)
          have hquad : star v ⬝ᵥ
              (Matrix.fromBlocks (D * cauchy (fun i : Fin k => x i.castSucc) * D) 0 0
                (Matrix.of fun (_ _ : Fin 1) => 1 / (2 * x (Fin.last k))) *ᵥ v) =
              star v₁ ⬝ᵥ ((D * cauchy (fun i : Fin k => x i.castSucc) * D) *ᵥ v₁) +
                (1 / (2 * x (Fin.last k))) * v₂ ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
              add_zero, zero_add, Matrix.of_apply, Pi.star_apply, star_trivial, v₁, v₂]
            ring
          rw [hquad]
          have h1 : 0 ≤ star v₁ ⬝ᵥ ((D * cauchy (fun i : Fin k => x i.castSucc) * D) *ᵥ v₁) :=
            htop'.posSemidef.dotProduct_mulVec_nonneg v₁
          have hlast_pos : 0 < 1 / (2 * x (Fin.last k)) := by
            have := hpos (Fin.last k); positivity
          have h2 : 0 ≤ (1 / (2 * x (Fin.last k))) * v₂ ^ 2 := by positivity
          by_cases hv₁ : v₁ = 0
          · have hv₂ : v₂ ≠ 0 := by
              intro h0
              apply hv
              ext a
              cases a with
              | inl i => exact congr_fun hv₁ i
              | inr j => fin_cases j; exact h0
            have h2pos : 0 < (1 / (2 * x (Fin.last k))) * v₂ ^ 2 :=
              mul_pos hlast_pos (sq_pos_of_ne_zero hv₂)
            linarith
          · have h1pos : 0 < star v₁ ⬝ᵥ ((D * cauchy (fun i : Fin k => x i.castSucc) * D) *ᵥ v₁) :=
              htop'.dotProduct_mulVec_pos hv₁
            linarith
      have hB : (schurMat x * cauchy x * (schurMat x)ᵀ).PosDef := by
        have h := hB_sub.submatrix finSumFinEquiv.symm.injective
        convert h using 1
        ext i j
        simp
      have hS_unit : IsUnit (schurMat x).det := by rw [schurDet]; exact isUnit_one
      have hSinv_mul : (schurMat x)⁻¹ * schurMat x = 1 :=
        Matrix.nonsing_inv_mul (schurMat x) hS_unit
      have hSinv_inj : Function.Injective (schurMat x)⁻¹.vecMul := by
        intro u v huv
        have h := congr_arg (fun w => Matrix.vecMul w (schurMat x)) huv
        simpa [Matrix.vecMul_vecMul, hSinv_mul] using h
      have hC := hB.mul_mul_conjTranspose_same hSinv_inj
      convert hC using 1
      have hT : ((schurMat x)⁻¹)ᴴ = ((schurMat x)⁻¹)ᵀ := by ext i j; simp
      rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSinv_mul, one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hSinv_mul, Matrix.transpose_one, mul_one]
  have factor {m : ℕ} (hm : 0 < m) :
      G m =
        Matrix.diagonal (fun i : Fin m => 1 / cos (angle m i)) *
        cauchy (fun i : Fin m => tan (angle m i)) *
        Matrix.diagonal (fun i : Fin m => 1 / cos (angle m i)) := by
    ext i j
    simp only [G, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      cauchy]
    have hci := (cosPos hm i).ne'
    have hcj := (cosPos hm j).ne'
    rw [sinAdd hci hcj]
    have htan : tan (angle m i) + tan (angle m j) ≠ 0 :=
      (add_pos (tanPos hm i) (tanPos hm j)).ne'
    field_simp
  have G_posDef {m : ℕ} (hm : 0 < m) : (G m).PosDef := by
    rw [factor hm]
    have hC : (cauchy (fun i : Fin m => tan (angle m i))).PosDef :=
      cauchyPos m _ (tanPos hm) (tanInj hm)
    let D := Matrix.diagonal (fun i : Fin m => 1 / cos (angle m i))
    have hD_inj : Function.Injective D.vecMul := by
      intro u v huv
      ext i
      have hi := congr_fun huv i
      simp only [D, Matrix.vecMul_diagonal] at hi
      exact mul_right_cancel₀ (one_div_ne_zero (cosPos hm i).ne') hi
    have h := hC.mul_mul_conjTranspose_same hD_inj
    simpa [D, Matrix.diagonal_conjTranspose] using h
  have minorDet {m : ℕ} (hm : 0 < m) (s : Finset (Fin m)) :
      ((G m).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).det =
        weight s := by
    let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
    let α : Fin s.card → ℝ := fun a => angle m (e a).val
    let x : Fin s.card → ℝ := fun a => tan (α a)
    have hcos : ∀ a, cos (α a) ≠ 0 := fun a => (cosPos hm (e a).val).ne'
    have htan_pos : ∀ a, 0 < x a := fun a => tanPos hm (e a).val
    have hx : ∀ a b, x a + x b ≠ 0 := fun a b => (add_pos (htan_pos a) (htan_pos b)).ne'
    have hsub : ((G m).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).submatrix
        e e = Matrix.diagonal (fun a => 1 / cos (α a)) * cauchy x *
          Matrix.diagonal (fun a => 1 / cos (α a)) := by
      ext a b
      simp only [Matrix.submatrix_apply, G, Matrix.of_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, cauchy]
      change 1 / sin (α a + α b) = 1 / cos (α a) * (1 / (x a + x b)) * (1 / cos (α b))
      rw [sinAdd (hcos a) (hcos b)]
      have hab : tan (α a) + tan (α b) ≠ 0 := hx a b
      have ha := hcos a
      have hb := hcos b
      dsimp only [x]
      field_simp
    have hdet : ((G m).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).det =
        (((G m).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e.toEquiv _).symm
    rw [hdet, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      cauchyDet s.card x hx]
    have hdiag : (∏ a : Fin s.card, 1 / cos (α a)) *
        (∏ a : Fin s.card, 1 / (2 * x a)) * (∏ a : Fin s.card, 1 / cos (α a)) =
        ∏ a : Fin s.card, 1 / sin (2 * α a) := by
      rw [mul_right_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _
      rw [Real.sin_two_mul, show x a = sin (α a) / cos (α a) from Real.tan_eq_sin_div_cos (α a)]
      have hc := hcos a
      have hs := (sinPos hm (e a).val).ne'
      field_simp
    have hrearr : (∏ a : Fin s.card, 1 / cos (α a)) *
        ((∏ a : Fin s.card, 1 / (2 * x a)) *
          ∏ a : Fin s.card, ∏ b : Fin s.card, if a < b then ((x b - x a) / (x a + x b)) ^ 2 else 1) *
        (∏ a : Fin s.card, 1 / cos (α a)) =
        ((∏ a : Fin s.card, 1 / cos (α a)) * (∏ a : Fin s.card, 1 / (2 * x a)) *
          (∏ a : Fin s.card, 1 / cos (α a))) *
        ∏ a : Fin s.card, ∏ b : Fin s.card, if a < b then ((x b - x a) / (x a + x b)) ^ 2 else 1 := by
      ring
    rw [hrearr, hdiag]
    unfold weight
    congr 1
    · exact Fintype.prod_equiv e.toEquiv _ _ (fun a => rfl)
    · refine Fintype.prod_equiv e.toEquiv _ _ (fun a => ?_)
      refine Fintype.prod_equiv e.toEquiv _ _ (fun b => ?_)
      simp only [OrderIso.coe_toEquiv, e.lt_iff_lt]
      split_ifs with h
      · congr 1
        change (x b - x a) / (x a + x b) = sin (α b - α a) / sin (α a + α b)
        rw [sinSub (hcos a) (hcos b), sinAdd (hcos a) (hcos b)]
        have ha := hcos a
        have hb := hcos b
        have hab : tan (α a) + tan (α b) ≠ 0 := hx a b
        dsimp only [x]
        field_simp
      · rfl
  have detAdd {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
      (M : Matrix n n R) :
      (1 + M).det = ∑ s : Finset n, (M.submatrix ((↑) : s → n) ((↑) : s → n)).det := by
    rw [Matrix.det_apply]
    have hexp : ∀ σ : Equiv.Perm n,
        (∏ i : n, (1 + M) (σ i) i) =
          ∑ s : Finset n, (∏ i ∈ s, M (σ i) i) * ∏ i ∈ sᶜ, (1 : Matrix n n R) (σ i) i := by
      intro σ
      simpa [Matrix.add_apply, add_comm] using
        Fintype.prod_add (fun i => M (σ i) i) (fun i => (1 : Matrix n n R) (σ i) i)
    simp_rw [hexp, smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have hfilt : (∑ σ : Equiv.Perm n,
        Equiv.Perm.sign σ • ((∏ i ∈ s, M (σ i) i) * ∏ i ∈ sᶜ, (1 : Matrix n n R) (σ i) i)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n => ∀ i, i ∉ s → σ i = i),
          Equiv.Perm.sign σ • ((∏ i ∈ s, M (σ i) i) * ∏ i ∈ sᶜ, (1 : Matrix n n R) (σ i) i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs with h
      · rfl
      · push Not at h
        obtain ⟨i, hi, hne⟩ := h
        have hzero : (∏ j ∈ sᶜ, (1 : Matrix n n R) (σ j) j) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_compl.mpr hi)
          simp [hne]
        simp [hzero]
    rw [hfilt, Matrix.det_apply]
    symm
    refine Finset.sum_bij (fun (τ : Equiv.Perm s) _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
    · intro τ₁ _ τ₂ _ h
      ext ⟨i, hi⟩
      have := congr_fun (congr_arg DFunLike.coe h) i
      simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hi] using this
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨{
        toFun := fun x => ⟨σ x.val, by
          by_contra hns
          have hfix := hσ (σ x.val) hns
          rw [σ.injective hfix] at hns
          exact hns x.prop⟩
        invFun := fun x => ⟨σ.symm x.val, by
          by_contra hns
          have hfix := hσ (σ.symm x.val) hns
          rw [Equiv.apply_symm_apply] at hfix
          rw [← hfix] at hns
          exact hns x.prop⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val) }, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi : i ∈ s
      · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hσ i hi]
    · intro τ _
      have hprod1 : (∏ i ∈ sᶜ, (1 : Matrix n n R) (Equiv.Perm.ofSubtype τ i) i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (Finset.mem_compl.mp hi), Matrix.one_apply_eq]
      rw [hprod1, mul_one, Equiv.Perm.sign_ofSubtype]
      congr 1
      rw [← Finset.prod_attach s]
      apply Finset.prod_congr rfl
      intro x _
      simp [Equiv.Perm.ofSubtype_apply_of_mem τ x.prop]
  have Q_eq_det {m : ℕ} (hm : 0 < m) :
      Q m =
        ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
          (PowerSeries.X : PowerSeries ℝ) •
            (G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).det := by
    let A := G m
    have hsub : ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
        (PowerSeries.X : PowerSeries ℝ) • A.map (PowerSeries.C : ℝ →+* PowerSeries ℝ)) =
        (1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) +
          (-PowerSeries.X : PowerSeries ℝ) • A.map (PowerSeries.C : ℝ →+* PowerSeries ℝ) := by
      ext i j
      simp [sub_eq_add_neg]
    rw [hsub, detAdd]
    ext j
    rw [Q, PowerSeries.coeff_mk, map_sum]
    have hterm : ∀ s : Finset (Fin m),
        PowerSeries.coeff j
          (((-PowerSeries.X : PowerSeries ℝ) • A.map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).submatrix
            ((↑) : s → Fin m) ((↑) : s → Fin m)).det =
          if s.card = j then (-1 : ℝ) ^ j * weight s else 0 := by
      intro s
      have hsm : ((-PowerSeries.X : PowerSeries ℝ) •
            A.map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).submatrix
          ((↑) : s → Fin m) ((↑) : s → Fin m) =
          (-PowerSeries.X : PowerSeries ℝ) • (A.submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).map
            (PowerSeries.C : ℝ →+* PowerSeries ℝ) := by
        ext a b; rfl
      rw [hsm, Matrix.det_smul, Fintype.card_coe]
      have hmap : ((A.submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).map
          (PowerSeries.C : ℝ →+* PowerSeries ℝ)).det =
          PowerSeries.C (A.submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).det := by
        simpa using (RingHom.map_det (PowerSeries.C : ℝ →+* PowerSeries ℝ)
          (A.submatrix ((↑) : s → Fin m) ((↑) : s → Fin m))).symm
      rw [hmap, minorDet hm s]
      have hpow : (-PowerSeries.X : PowerSeries ℝ) ^ s.card *
          PowerSeries.C (weight s) =
          PowerSeries.C ((-1 : ℝ) ^ s.card * weight s) *
            (PowerSeries.X : PowerSeries ℝ) ^ s.card := by
        rw [neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one]
        ring
      rw [hpow, PowerSeries.coeff_C_mul_X_pow]
      by_cases h : s.card = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun s : Finset (Fin m) => s.card = j) =
        (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [hfilt]
  have detProd {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
      (hA : A.IsHermitian) :
      ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
        (PowerSeries.X : PowerSeries ℝ) • A.map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).det =
        ∏ i : Fin m, (1 - PowerSeries.C (hA.eigenvalues i) * PowerSeries.X) := by
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    let f : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) (PowerSeries ℝ) :=
      (PowerSeries.C : ℝ →+* PowerSeries ℝ).mapMatrix
    have hmat : (1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
        (PowerSeries.X : PowerSeries ℝ) • A.map (PowerSeries.C : ℝ →+* PowerSeries ℝ) =
        f U * Matrix.diagonal (fun i => 1 - PowerSeries.C (hA.eigenvalues i) * PowerSeries.X) *
          f (star U) := by
      have hdiag : Matrix.diagonal (fun i : Fin m =>
            1 - PowerSeries.C (hA.eigenvalues i) * (PowerSeries.X : PowerSeries ℝ)) =
          (1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
            (PowerSeries.X : PowerSeries ℝ) • f (Matrix.diagonal hA.eigenvalues) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [f, mul_comm]
        · simp [f, hij]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← map_mul f, hUU, map_one f]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      rw [← map_mul f, ← map_mul f, ← hspec]
      rfl
    rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← map_mul f, hUU,
      map_one f, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have inverse (a : ℝ) :
      (1 - PowerSeries.C a * PowerSeries.X)⁻¹ = PowerSeries.mk (fun k => a ^ k) := by
    have hne : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X) ≠ 0 := by simp
    rw [PowerSeries.inv_eq_iff_mul_eq_one hne]
    ext k
    cases k with
    | zero =>
      simp [mul_sub, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k),
        PowerSeries.coeff_mk]
      have hmul : PowerSeries.mk (fun k => a ^ k) * (PowerSeries.C a * PowerSeries.X) =
          PowerSeries.C a * (PowerSeries.X * PowerSeries.mk (fun k => a ^ k)) := by ring
      rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      simp [pow_succ']
  have logDeriv {ι : Type} (s : Finset ι) (f : ι → PowerSeries ℝ)
      (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
      PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ =
        ∑ i ∈ s, PowerSeries.derivative ℝ (f i) * (f i)⁻¹ := by
    classical
    induction s using Finset.induction with
    | empty =>
      simp
    | @insert a s ha ih =>
      have hfa : PowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0 :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hprod_ne : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr hfs
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
        PowerSeries.mul_inv_rev, smul_eq_mul, smul_eq_mul, add_mul]
      have h1 : (f a * PowerSeries.derivative ℝ (∏ i ∈ s, f i)) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹) =
          (f a * (f a)⁻¹) * (PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) := by ring
      have h2 : ((∏ i ∈ s, f i) * PowerSeries.derivative ℝ (f a)) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹) =
          ((∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) * (PowerSeries.derivative ℝ (f a) * (f a)⁻¹) := by ring
      rw [h1, h2, PowerSeries.mul_inv_cancel _ hfa, PowerSeries.mul_inv_cancel _ hprod_ne,
        one_mul, one_mul, ih hfs, add_comm]
  have tracePow {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
      (hA : A.IsHermitian) (n : ℕ) :
      (A ^ n).trace = ∑ i : Fin m, (hA.eigenvalues i) ^ n := by
    have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal hA.eigenvalues) := by
      simpa [RCLike.ofReal_real_eq_id] using hA.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
  have traceLog {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
      (hA : A.PosDef) :
      (CFC.log A).trace = Real.log A.det := by
    rw [CFC.log, hA.isHermitian.cfc_eq Real.log, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [← Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne'),
      hA.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  intro m hm
  have hG_pos : (G m).PosDef := G_posDef hm
  have hG_herm : (G m).IsHermitian := hG_pos.isHermitian
  refine ⟨hG_pos, ?_, ?_, ?_⟩
  · simp
  · intro k
    have hQ : Q m =
        ∏ i : Fin m, (1 - PowerSeries.C (hG_herm.eigenvalues i) * PowerSeries.X) := by
      rw [Q_eq_det hm,
        detProd hG_herm]
    have hlogD : PowerSeries.derivative ℝ (Q m) * (Q m)⁻¹ =
        ∑ i : Fin m,
          PowerSeries.derivative ℝ (1 - PowerSeries.C (hG_herm.eigenvalues i) * PowerSeries.X) *
            (1 - PowerSeries.C (hG_herm.eigenvalues i) * PowerSeries.X)⁻¹ := by
      rw [hQ]
      exact logDeriv Finset.univ _ (fun i _ => by simp)
    rw [hlogD, map_sum, ← Finset.sum_neg_distrib,
      tracePow hG_herm (k + 1)]
    apply Finset.sum_congr rfl
    intro i _
    have hder : PowerSeries.derivative ℝ
        (1 - PowerSeries.C (hG_herm.eigenvalues i) * PowerSeries.X) =
        -PowerSeries.C (hG_herm.eigenvalues i) := by
      rw [map_sub, PowerSeries.derivative_one, Derivation.leibniz, PowerSeries.derivative_C,
        PowerSeries.derivative_X]
      simp
    rw [hder, inverse, neg_mul, map_neg, neg_neg,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ']
  · rw [traceLog hG_pos]
    congr 1
    let e : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
      Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
    have hdet : (G m).det =
        ((G m).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    rw [hdet]
    exact minorDet hm Finset.univ
