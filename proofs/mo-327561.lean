import OMAStatements.S_mo_327561
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Zorn

namespace OMA.P_mo_327561

open OMA.S_mo_327561
open scoped TensorProduct

/-!
## Part 1: Joint Continuity vs. Bornological Boundedness of Bilinear Maps (Q1)
-/

private lemma jointlyContinuous_imp_bounded
    {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    (LE : LCSeminormFamily E) (LF : LCSeminormFamily F) (LG : LCSeminormFamily G)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : IsJointlyContinuousBilinear LE LF LG B) :
    IsBoundedBilinear (vonNeumannBornology LE) (vonNeumannBornology LF)
      (vonNeumannBornology LG) B := by
  intro S hS T hT k
  rcases hB k with ⟨n, m, i, j, C, hC, hbound⟩
  choose MS hMS using fun a : Fin n => hS (i a)
  choose MT hMT using fun b : Fin m => hT (j b)
  refine ⟨C * (∑ a : Fin n, max (MS a) 0) * (∑ b : Fin m, max (MT b) 0), ?_⟩
  rintro z ⟨x, hx, y, hy, rfl⟩
  have h1 : ∑ a : Fin n, LE.seminorm (i a) x ≤ ∑ a : Fin n, max (MS a) 0 :=
    Finset.sum_le_sum fun a _ => le_trans (hMS a x hx) (le_max_left _ _)
  have h2 : ∑ b : Fin m, LF.seminorm (j b) y ≤ ∑ b : Fin m, max (MT b) 0 :=
    Finset.sum_le_sum fun b _ => le_trans (hMT b y hy) (le_max_left _ _)
  have h1_nonneg : 0 ≤ ∑ a : Fin n, LE.seminorm (i a) x :=
    Finset.sum_nonneg fun a _ => LE.nonneg _ _
  have h2_nonneg : 0 ≤ ∑ b : Fin m, LF.seminorm (j b) y :=
    Finset.sum_nonneg fun b _ => LF.nonneg _ _
  have hM1_nonneg : 0 ≤ ∑ a : Fin n, max (MS a) 0 :=
    Finset.sum_nonneg fun a _ => le_max_right _ _
  calc LG.seminorm k (B x y)
      ≤ C * (∑ a : Fin n, LE.seminorm (i a) x) * (∑ b : Fin m, LF.seminorm (j b) y) :=
        hbound x y
    _ ≤ C * (∑ a : Fin n, max (MS a) 0) * (∑ b : Fin m, LF.seminorm (j b) y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) h2_nonneg
    _ ≤ C * (∑ a : Fin n, max (MS a) 0) * (∑ b : Fin m, max (MT b) 0) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hM1_nonneg)

private lemma normed_bounded_imp_jointlyContinuous
    {E F G : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : IsBoundedBilinear (vonNeumannBornology (normedLC E))
      (vonNeumannBornology (normedLC F)) (vonNeumannBornology (normedLC G)) B) :
    IsJointlyContinuousBilinear (normedLC E) (normedLC F) (normedLC G) B := by
  intro _
  let S : Set E := {x : E | ‖x‖ ≤ 1}
  let T : Set F := {y : F | ‖y‖ ≤ 1}
  have hS : (vonNeumannBornology (normedLC E)).IsBounded S := fun _ => ⟨1, fun _ hx => hx⟩
  have hT : (vonNeumannBornology (normedLC F)).IsBounded T := fun _ => ⟨1, fun _ hy => hy⟩
  rcases hB S hS T hT () with ⟨M, hM⟩
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hunit : ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 1 → ‖B x y‖ ≤ C := fun x hx y hy =>
    le_trans (hM (B x y) ⟨x, hx, y, hy, rfl⟩) (le_max_left M 0)
  refine ⟨1, 1, fun _ => (), fun _ => (), C, hC, fun x y => ?_⟩
  change ‖B x y‖ ≤ C * (∑ _ : Fin 1, ‖x‖) * (∑ _ : Fin 1, ‖y‖)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  by_cases hx0 : ‖x‖ = 0
  · have hzero : ‖B x y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖B x y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      by_cases hy0 : ‖y‖ = 0
      · let n : ℕ := Nat.floor (C / ‖B x y‖) + 1
        have hnx : ‖((n : ℂ) • x)‖ ≤ 1 := by
          rw [norm_smul, hx0, mul_zero]; exact zero_le_one
        have hy1 : ‖y‖ ≤ 1 := by rw [hy0]; exact zero_le_one
        have hle := hunit ((n : ℂ) • x) hnx y hy1
        rw [map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_natCast] at hle
        have hlt : C / ‖B x y‖ < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (C / ‖B x y‖)
        have hlt2 : C < (n : ℝ) * ‖B x y‖ := (div_lt_iff₀ hpos).mp hlt
        linarith
      · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
        let y' : F := ((‖y‖ : ℂ)⁻¹) • y
        have hy' : ‖y'‖ ≤ 1 := by
          change ‖((‖y‖ : ℂ)⁻¹) • y‖ ≤ 1
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hypos.le,
            inv_mul_cancel₀ hypos.ne']
        let n : ℕ := Nat.floor (C * ‖y‖ / ‖B x y‖) + 1
        have hnx : ‖((n : ℂ) • x)‖ ≤ 1 := by
          rw [norm_smul, hx0, mul_zero]; exact zero_le_one
        have hle := hunit ((n : ℂ) • x) hnx y' hy'
        have hBxy : B ((n : ℂ) • x) y' = (n : ℂ) • ((‖y‖ : ℂ)⁻¹ • B x y) := by simp only [y', map_smul, LinearMap.smul_apply]; rw [smul_comm]
        rw [hBxy, norm_smul, norm_smul,
          Complex.norm_natCast, norm_inv, Complex.norm_real, Real.norm_of_nonneg hypos.le] at hle
        have hlt : C * ‖y‖ / ‖B x y‖ < (n : ℝ) := by
          simpa [n] using Nat.lt_floor_add_one (C * ‖y‖ / ‖B x y‖)
        have hlt2 : C * ‖y‖ < (n : ℝ) * ‖B x y‖ := (div_lt_iff₀ hpos).mp hlt
        have hle2 : (n : ℝ) * ‖B x y‖ ≤ C * ‖y‖ := by
          have := mul_le_mul_of_nonneg_right hle hypos.le
          have hrw : (n : ℝ) * (‖y‖⁻¹ * ‖B x y‖) * ‖y‖ = (n : ℝ) * ‖B x y‖ := by
            field_simp [hypos.ne']
          linarith
        linarith
    rw [hzero, hx0, mul_zero, zero_mul]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    by_cases hy0 : ‖y‖ = 0
    · have hzero : ‖B x y‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖B x y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        let x' : E := ((‖x‖ : ℂ)⁻¹) • x
        have hx' : ‖x'‖ ≤ 1 := by
          change ‖((‖x‖ : ℂ)⁻¹) • x‖ ≤ 1
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
            inv_mul_cancel₀ hxpos.ne']
        let n : ℕ := Nat.floor (C * ‖x‖ / ‖B x y‖) + 1
        have hny : ‖((n : ℂ) • y)‖ ≤ 1 := by
          rw [norm_smul, hy0, mul_zero]; exact zero_le_one
        have hle := hunit x' hx' ((n : ℂ) • y) hny
        have hBxy : B x' ((n : ℂ) • y) = (‖x‖ : ℂ)⁻¹ • ((n : ℂ) • B x y) := by simp only [x', map_smul, LinearMap.smul_apply]; rw [smul_comm]
        rw [hBxy, norm_smul, norm_smul,
          Complex.norm_natCast, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le] at hle
        have hlt : C * ‖x‖ / ‖B x y‖ < (n : ℝ) := by
          simpa [n] using Nat.lt_floor_add_one (C * ‖x‖ / ‖B x y‖)
        have hlt2 : C * ‖x‖ < (n : ℝ) * ‖B x y‖ := (div_lt_iff₀ hpos).mp hlt
        have hle2 : (n : ℝ) * ‖B x y‖ ≤ C * ‖x‖ := by
          have := mul_le_mul_of_nonneg_right hle hxpos.le
          have hrw : ‖x‖⁻¹ * ((n : ℝ) * ‖B x y‖) * ‖x‖ = (n : ℝ) * ‖B x y‖ := by
            field_simp [hxpos.ne']
          linarith
        linarith
      rw [hzero, hy0, mul_zero]
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      let x' : E := ((‖x‖ : ℂ)⁻¹) • x
      let y' : F := ((‖y‖ : ℂ)⁻¹) • y
      have hx' : ‖x'‖ ≤ 1 := by
        change ‖((‖x‖ : ℂ)⁻¹) • x‖ ≤ 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
          inv_mul_cancel₀ hxpos.ne']
      have hy' : ‖y'‖ ≤ 1 := by
        change ‖((‖y‖ : ℂ)⁻¹) • y‖ ≤ 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hypos.le,
          inv_mul_cancel₀ hypos.ne']
      have hle := hunit x' hx' y' hy'
      have hBxy : B x' y' = (‖x‖ : ℂ)⁻¹ • ((‖y‖ : ℂ)⁻¹ • B x y) := by simp only [x', y', map_smul, LinearMap.smul_apply]; rw [smul_comm]
      rw [hBxy, norm_smul, norm_smul,
        norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hxpos.le, Real.norm_of_nonneg hypos.le] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hxpos.le hypos.le)
      have hrw : ‖x‖⁻¹ * (‖y‖⁻¹ * ‖B x y‖) * (‖x‖ * ‖y‖) = ‖B x y‖ := by
        field_simp [hxpos.ne', hypos.ne']
      linarith

private lemma fineBornology_all_bounded
    {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] (B : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    IsBoundedBilinear (fineBornology E) (fineBornology F) (fineBornology G) B := by
  intro S hS T hT
  rcases hS with ⟨k1, v1, R1, hR1, hcov1⟩
  rcases hT with ⟨k2, v2, R2, hR2, hcov2⟩
  let e : Fin k1 × Fin k2 ≃ Fin (k1 * k2) := finProdFinEquiv
  refine ⟨k1 * k2, fun m => B (v1 (e.symm m).1) (v2 (e.symm m).2),
    R1 * R2, mul_nonneg hR1 hR2, ?_⟩
  rintro z ⟨x, hx, y, hy, rfl⟩
  rcases hcov1 x hx with ⟨c1, hc1, rfl⟩
  rcases hcov2 y hy with ⟨c2, hc2, rfl⟩
  refine ⟨fun m => c1 (e.symm m).1 * c2 (e.symm m).2, fun m => ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hc1 _) (hc2 _) (norm_nonneg _) hR1
  · calc B (∑ i : Fin k1, c1 i • v1 i) (∑ j : Fin k2, c2 j • v2 j)
        = ∑ i : Fin k1, c1 i • B (v1 i) (∑ j : Fin k2, c2 j • v2 j) := by
          rw [map_sum B, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul B, LinearMap.smul_apply]
      _ = ∑ i : Fin k1, ∑ j : Fin k2, (c1 i * c2 j) • B (v1 i) (v2 j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, mul_smul]
      _ = ∑ p : Fin k1 × Fin k2, (c1 p.1 * c2 p.2) • B (v1 p.1) (v2 p.2) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ m : Fin (k1 * k2), (c1 (e.symm m).1 * c2 (e.symm m).2) •
            B (v1 (e.symm m).1) (v2 (e.symm m).2) :=
          (Equiv.sum_comp e.symm (fun p : Fin k1 × Fin k2 =>
            (c1 p.1 * c2 p.2) • B (v1 p.1) (v2 p.2))).symm

/-!
## Part 2: Hochschild Chain Complex `b₁ ∘ b₂ = 0` and Exact HKR for `ℂ[x]` (Q2a)
-/

private lemma hochschildB1_tmul {A : Type} [Ring A] [Algebra ℂ A] (a b : A) :
    hochschildB1 A (a ⊗ₜ[ℂ] b) = a * b - b * a := by
  simp [hochschildB1]

private lemma hochschildB2_tmul {A : Type} [Ring A] [Algebra ℂ A] (a b c : A) :
    hochschildB2 A ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) =
      (a * b) ⊗ₜ[ℂ] c - a ⊗ₜ[ℂ] (b * c) + (c * a) ⊗ₜ[ℂ] b := by
  simp [hochschildB2]

private lemma hochschild_b1_comp_b2 (A : Type) [Ring A] [Algebra ℂ A] :
    (hochschildB1 A).comp (hochschildB2 A) = 0 := by
  apply TensorProduct.ext'
  intro t c
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hochschildB2_tmul,
      map_add, map_sub, hochschildB1_tmul]
    noncomm_ring
  | add x y ihx ihy =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.zero_apply] at ihx ihy ⊢
    rw [ihx, ihy, add_zero]

private lemma polyHKR_tmul (f g : Polynomial ℂ) :
    polyHKR (f ⊗ₜ[ℂ] g) = f * Polynomial.derivative g := by
  simp [polyHKR]

private lemma polyHKR_surjective : Function.Surjective polyHKR := fun p =>
  ⟨p ⊗ₜ[ℂ] Polynomial.X, by simp [polyHKR_tmul]⟩

private lemma poly_tmul_X_pow_sub_mem_range_b2 :
    ∀ (n : ℕ) (f : Polynomial ℂ),
      f ⊗ₜ[ℂ] (Polynomial.X ^ n) -
        (f * Polynomial.derivative (Polynomial.X ^ n)) ⊗ₜ[ℂ] Polynomial.X ∈
        LinearMap.range (hochschildB2 (Polynomial ℂ))
  | 0, f => by
    refine ⟨(f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1, ?_⟩
    rw [hochschildB2_tmul]
    simp
  | n + 1, f => by
    have ih := poly_tmul_X_pow_sub_mem_range_b2 n (Polynomial.X * f)
    have hb2 : hochschildB2 (Polynomial ℂ) ((f ⊗ₜ[ℂ] (Polynomial.X ^ n)) ⊗ₜ[ℂ] Polynomial.X) =
        (f * Polynomial.X ^ n) ⊗ₜ[ℂ] Polynomial.X - f ⊗ₜ[ℂ] (Polynomial.X ^ (n + 1)) +
        (Polynomial.X * f) ⊗ₜ[ℂ] (Polynomial.X ^ n) := by
      rw [hochschildB2_tmul, pow_succ]
    have hmem_b2 : (f * Polynomial.X ^ n) ⊗ₜ[ℂ] Polynomial.X - f ⊗ₜ[ℂ] (Polynomial.X ^ (n + 1)) +
        (Polynomial.X * f) ⊗ₜ[ℂ] (Polynomial.X ^ n) ∈
        LinearMap.range (hochschildB2 (Polynomial ℂ)) :=
      ⟨(f ⊗ₜ[ℂ] (Polynomial.X ^ n)) ⊗ₜ[ℂ] Polynomial.X, hb2⟩
    have hdiff := Submodule.sub_mem _ ih hmem_b2
    have hderiv : f * Polynomial.derivative (Polynomial.X ^ (n + 1)) =
        f * Polynomial.X ^ n + Polynomial.X * f * Polynomial.derivative (Polynomial.X ^ n) := by
      rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      ring
    have heq : f ⊗ₜ[ℂ] ((Polynomial.X : Polynomial ℂ) ^ (n + 1)) -
        (f * Polynomial.derivative ((Polynomial.X : Polynomial ℂ) ^ (n + 1))) ⊗ₜ[ℂ] Polynomial.X =
        ((Polynomial.X * f) ⊗ₜ[ℂ] (Polynomial.X ^ n) -
          (Polynomial.X * f * Polynomial.derivative (Polynomial.X ^ n)) ⊗ₜ[ℂ] Polynomial.X) -
        ((f * Polynomial.X ^ n) ⊗ₜ[ℂ] Polynomial.X - f ⊗ₜ[ℂ] (Polynomial.X ^ (n + 1)) +
          (Polynomial.X * f) ⊗ₜ[ℂ] (Polynomial.X ^ n)) := by
      rw [hderiv, TensorProduct.add_tmul]
      abel
    rw [heq]
    exact hdiff

private lemma poly_tmul_sub_mem_range_b2 (f g : Polynomial ℂ) :
    f ⊗ₜ[ℂ] g - (f * Polynomial.derivative g) ⊗ₜ[ℂ] Polynomial.X ∈
      LinearMap.range (hochschildB2 (Polynomial ℂ)) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hadd := Submodule.add_mem _ ihp ihq
    have heq : f ⊗ₜ[ℂ] (p + q) - (f * Polynomial.derivative (p + q)) ⊗ₜ[ℂ] Polynomial.X =
        (f ⊗ₜ[ℂ] p - (f * Polynomial.derivative p) ⊗ₜ[ℂ] Polynomial.X) +
        (f ⊗ₜ[ℂ] q - (f * Polynomial.derivative q) ⊗ₜ[ℂ] Polynomial.X) := by
      rw [map_add, mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
    rw [heq]
    exact hadd
  | monomial n a =>
    have hbase := poly_tmul_X_pow_sub_mem_range_b2 n f
    have hsmul := Submodule.smul_mem _ a hbase
    have hmon : Polynomial.monomial n a = a • (Polynomial.X ^ n) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have heq : f ⊗ₜ[ℂ] (Polynomial.monomial n a) -
        (f * Polynomial.derivative (Polynomial.monomial n a)) ⊗ₜ[ℂ] Polynomial.X =
        a • (f ⊗ₜ[ℂ] (Polynomial.X ^ n) -
          (f * Polynomial.derivative (Polynomial.X ^ n)) ⊗ₜ[ℂ] Polynomial.X) := by
      rw [hmon, map_smul, mul_smul_comm, smul_sub]
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [heq]
    exact hsmul

private lemma polyHKR_ker_eq_range_b2 :
    LinearMap.ker polyHKR = LinearMap.range (hochschildB2 (Polynomial ℂ)) := by
  apply le_antisymm
  · intro t ht
    rw [LinearMap.mem_ker] at ht
    have hmain : ∀ u : Polynomial ℂ ⊗[ℂ] Polynomial ℂ,
        u - (polyHKR u) ⊗ₜ[ℂ] Polynomial.X ∈
          LinearMap.range (hochschildB2 (Polynomial ℂ)) := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [polyHKR_tmul]
        exact poly_tmul_sub_mem_range_b2 f g
      | add x y ihx ihy =>
        have hadd := Submodule.add_mem _ ihx ihy
        have heq : (x + y) - polyHKR (x + y) ⊗ₜ[ℂ] Polynomial.X =
            (x - polyHKR x ⊗ₜ[ℂ] Polynomial.X) + (y - polyHKR y ⊗ₜ[ℂ] Polynomial.X) := by
          rw [map_add, TensorProduct.add_tmul]
          abel
        rw [heq]
        exact hadd
    have h := hmain t
    rw [ht, TensorProduct.zero_tmul, sub_zero] at h
    exact h
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul t h =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [hochschildB2_tmul, map_add, map_sub, polyHKR_tmul, polyHKR_tmul, polyHKR_tmul,
          Polynomial.derivative_mul]
        ring
      | add x y ihx ihy =>
        simp only [TensorProduct.add_tmul, map_add] at ihx ihy ⊢
        rw [ihx, ihy, add_zero]
    | add x y ihx ihy =>
      simp only [map_add] at ihx ihy ⊢
      rw [ihx, ihy, add_zero]

/-!
## Part 3: Chain-Level Separation for `PowerSeries ℂ` (Q2b, Chain Level)
-/

private lemma tensor_eq_fin_sum {R M N : Type} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (t : M ⊗[R] N) :
    ∃ (k : ℕ) (f : Fin k → M) (g : Fin k → N), t = ∑ i : Fin k, f i ⊗ₜ[R] g i := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul m n => exact ⟨1, fun _ => m, fun _ => n, by simp⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨k1, f1, g1, rfl⟩
    rcases ihy with ⟨k2, f2, g2, rfl⟩
    refine ⟨k1 + k2, Fin.append f1 f2, Fin.append g1 g2, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

private lemma diagonal_not_mem_range_powerSeriesTensor :
    ∃ D : ℕ → ℕ → ℂ, (∀ m n : ℕ, D m n = if m = n then 1 else 0) ∧
      D ∉ LinearMap.range powerSeriesTensorToBivariate := by
  let D : ℕ → ℕ → ℂ := fun m n => if m = n then 1 else 0
  refine ⟨D, fun _ _ => rfl, ?_⟩
  rintro ⟨t, ht⟩
  rcases tensor_eq_fin_sum t with ⟨k, f, g, rfl⟩
  have hD : ∀ m n : ℕ, D m n = ∑ i : Fin k, PowerSeries.coeff m (f i) * PowerSeries.coeff n (g i) := by
    intro m n
    have h1 := congrFun (congrFun ht m) n
    rw [map_sum] at h1
    simp only [Finset.sum_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [powerSeriesTensorToBivariate]
  let L : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun v i => ∑ m : Fin (k + 1), v m * PowerSeries.coeff (m : ℕ) (f i)
      map_add' := fun v w => by
        funext i
        change ∑ m : Fin (k + 1), (v m + w m) * PowerSeries.coeff (m : ℕ) (f i) =
          (∑ m : Fin (k + 1), v m * PowerSeries.coeff (m : ℕ) (f i)) +
          (∑ m : Fin (k + 1), w m * PowerSeries.coeff (m : ℕ) (f i))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => add_mul _ _ _
      map_smul' := fun c v => by
        funext i
        change ∑ m : Fin (k + 1), (c * v m) * PowerSeries.coeff (m : ℕ) (f i) =
          c * ∑ m : Fin (k + 1), v m * PowerSeries.coeff (m : ℕ) (f i)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => mul_assoc _ _ _ }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨v, hvL, hvne⟩
  have hex : ∃ n : Fin (k + 1), v n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (funext hall)
  rcases hex with ⟨n, hvn⟩
  have hsum1 : ∑ m : Fin (k + 1), v m * D (m : ℕ) (n : ℕ) = v n := by
    calc ∑ m : Fin (k + 1), v m * D (m : ℕ) (n : ℕ)
        = ∑ m : Fin (k + 1), if m = n then v m else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hmn : m = n
          · subst hmn; simp [D]
          · have hmn' : (m : ℕ) ≠ (n : ℕ) := fun h => hmn (Fin.ext h)
            simp [D, hmn, hmn']
      _ = v n := by simp
  have hsum2 : ∑ m : Fin (k + 1), v m * D (m : ℕ) (n : ℕ) = 0 := by
    calc ∑ m : Fin (k + 1), v m * D (m : ℕ) (n : ℕ)
        = ∑ m : Fin (k + 1), v m *
            (∑ i : Fin k, PowerSeries.coeff (m : ℕ) (f i) * PowerSeries.coeff (n : ℕ) (g i)) := by
          refine Finset.sum_congr rfl fun m _ => by rw [hD]
      _ = ∑ m : Fin (k + 1), ∑ i : Fin k,
            (v m * PowerSeries.coeff (m : ℕ) (f i)) * PowerSeries.coeff (n : ℕ) (g i) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      _ = ∑ i : Fin k, ∑ m : Fin (k + 1),
            (v m * PowerSeries.coeff (m : ℕ) (f i)) * PowerSeries.coeff (n : ℕ) (g i) :=
          Finset.sum_comm
      _ = ∑ i : Fin k, (L v i) * PowerSeries.coeff (n : ℕ) (g i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul]
          rfl
      _ = 0 := by
          simp [hvL]
  exact hvn (hsum1.symm.trans hsum2)

/-!
## Part 4: Homology-Level Separation for `PowerSeries ℂ` (Q2b, `HH₁` Level)
-/

private lemma powerSeriesHKR_tmul (f g : PowerSeries ℂ) :
    powerSeriesHKR (f ⊗ₜ[ℂ] g) = f * PowerSeries.derivative ℂ g := by
  simp [powerSeriesHKR]

private lemma powerSeriesHKR_range_b2_le_ker :
    LinearMap.range (hochschildB2 (PowerSeries ℂ)) ≤ LinearMap.ker powerSeriesHKR := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul t h =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [hochschildB2_tmul, map_add, map_sub, powerSeriesHKR_tmul, powerSeriesHKR_tmul,
        powerSeriesHKR_tmul, (PowerSeries.derivative ℂ).leibniz g h, smul_eq_mul, smul_eq_mul]
      ring
    | add x y ihx ihy =>
      simp only [TensorProduct.add_tmul, map_add] at ihx ihy ⊢
      rw [ihx, ihy, add_zero]
  | add x y ihx ihy =>
    simp only [map_add] at ihx ihy ⊢
    rw [ihx, ihy, add_zero]

private lemma powerSeriesHKR_exp_cycle_eq_zero :
    powerSeriesHKR ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] PowerSeries.exp ℂ -
      PowerSeries.exp ℂ ⊗ₜ[ℂ] PowerSeries.X) = 0 := by
  rw [map_sub, powerSeriesHKR_tmul, powerSeriesHKR_tmul, PowerSeries.derivative_exp,
    PowerSeries.derivative_X, one_mul, mul_one, sub_self]

/-- Polynomial embedding `ℂ[X] →+* ℂ[[X]]` commutes with formal differentiation. -/
private lemma derivative_coe_poly (p : Polynomial ℂ) :
    PowerSeries.derivative ℂ (p : PowerSeries ℂ) = (Polynomial.derivative p : PowerSeries ℂ) := by
  ext n
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]

private lemma coe_poly_injective : Function.Injective (fun p : Polynomial ℂ => (p : PowerSeries ℂ)) :=
  Polynomial.coe_injective ℂ

private lemma poly_deriv_natDegree_lt (p : Polynomial ℂ) :
    Polynomial.derivative p = 0 ∨ (Polynomial.derivative p).natDegree < p.natDegree := by
  by_cases h0 : p.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
  · right
    have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h0
    have hle := Polynomial.natDegree_derivative_le p
    omega

/-- Transcendence of `PowerSeries.exp ℂ` over `Polynomial ℂ` inside `PowerSeries ℂ`. -/
private lemma exp_transcendental_over_poly :
    ∀ (d : ℕ) (P : Polynomial (Polynomial ℂ)),
      P.natDegree ≤ d →
      (∑ j ∈ Finset.range (d + 1), (P.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 →
      P = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hdeg hsum
    by_contra hPne
    by_cases h0 : P.coeff 0 = 0
    · let Q : Polynomial (Polynomial ℂ) := Polynomial.divX P
      have hPQ : P = Polynomial.X * Q := by
        ext j
        cases j with
        | zero => simp [h0]
        | succ k => simp [Q, Polynomial.coeff_divX]
      have hQne : Q ≠ 0 := fun hQ0 => hPne (by rw [hPQ, hQ0, mul_zero])
      have hPdeg_pos : 0 < P.natDegree := by
        by_contra hle0
        have hdeg0 : P.natDegree = 0 := by omega
        have hP0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have : P.coeff 0 = P.leadingCoeff := by rw [hP0]; simp
        exact Polynomial.leadingCoeff_ne_zero.mpr hPne (this ▸ h0)
      have hQdeg : Q.natDegree ≤ d - 1 := by
        have h1 : P.natDegree = Q.natDegree + 1 := by
          rw [hPQ, Polynomial.natDegree_X_mul hQne]
        omega
      have hQsum : (∑ j ∈ Finset.range ((d - 1) + 1),
          (Q.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 := by
        have hd_pos : 1 ≤ d := by omega
        have hfac : (∑ j ∈ Finset.range (d + 1),
            (P.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) =
            PowerSeries.exp ℂ * (∑ j ∈ Finset.range ((d - 1) + 1),
              (Q.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd_eq, Finset.sum_range_succ']
          simp only [h0, Polynomial.coe_zero, zero_mul, add_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcj : P.coeff (j + 1) = Q.coeff j := by
            rw [hPQ]; simp [Polynomial.coeff_X_mul]
          rw [hcj, pow_succ]
          ring
        rw [hfac] at hsum
        have hexp_ne : PowerSeries.exp ℂ ≠ 0 := (PowerSeries.isUnit_exp ℂ).ne_zero
        exact (mul_eq_zero.mp hsum).resolve_left hexp_ne
      exact hQne (ih (d - 1) (by omega) Q hQdeg hQsum)
    · let m : ℕ := P.natDegree
      by_cases hm0 : m = 0
      · have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
        have hsum' : (P.coeff 0 : PowerSeries ℂ) = 0 := by
          have hsplit : ∑ j ∈ Finset.range (d + 1),
              (P.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j =
              (P.coeff 0 : PowerSeries ℂ) := by
            rw [Finset.sum_range_succ']
            have hrest : ∑ j ∈ Finset.range d,
                (P.coeff (j + 1) : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ (j + 1) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hj : P.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hj, Polynomial.coe_zero, zero_mul]
            rw [hrest, zero_add, pow_zero, mul_one]
          rw [← hsplit, hsum]
        exact h0 (coe_poly_injective (by simpa using hsum'))
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hsum_m : (∑ j ∈ Finset.range (m + 1),
            (P.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 := by
          rw [← hsum]
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j _ hj => ?_
          simp only [Finset.mem_range, not_lt] at hj
          have hcj : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hcj, Polynomial.coe_zero, zero_mul]
        have hderiv_sum : (∑ j ∈ Finset.range (m + 1),
            ((Polynomial.derivative (P.coeff j) + (j : ℂ) • P.coeff j : Polynomial ℂ) : PowerSeries ℂ) *
              (PowerSeries.exp ℂ) ^ j) = 0 := by
          have hd0 : PowerSeries.derivative ℂ
              (∑ j ∈ Finset.range (m + 1),
                (P.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 := by
            rw [hsum_m, map_zero]
          rw [map_sum] at hd0
          rw [← hd0]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(PowerSeries.derivative ℂ).leibniz, derivative_coe_poly,
            Derivation.leibniz_pow, PowerSeries.derivative_exp]
          have hpow : ∀ k : ℕ, (k : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ (k - 1) * PowerSeries.exp ℂ =
              (k : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ k := fun k => by
            cases k with
            | zero => simp
            | succ r => simp [pow_succ, mul_assoc]
          simp only [smul_eq_mul, Polynomial.coe_add, Polynomial.coe_smul]
          cases j with
          | zero => simp
          | succ r =>
            simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ, nsmul_eq_mul,
              Algebra.smul_def, map_add, map_natCast, map_one]
            ring
        let a_m : Polynomial ℂ := P.coeff m
        have ham_ne : a_m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
        let b_m : Polynomial ℂ := Polynomial.derivative a_m + (m : ℂ) • a_m
        let Q : Polynomial (Polynomial ℂ) :=
          ∑ j ∈ Finset.range m,
            Polynomial.monomial j
              (a_m * (Polynomial.derivative (P.coeff j) + (j : ℂ) • P.coeff j) - b_m * P.coeff j)
        have hQdeg : Q.natDegree ≤ m - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          simp only [Finset.mem_range] at hj
          exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
        have hQcoeff : ∀ j : ℕ, j < m →
            Q.coeff j = a_m * (Polynomial.derivative (P.coeff j) + (j : ℂ) • P.coeff j) -
              b_m * P.coeff j := fun j hj => by
          simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_ite_eq' (Finset.range m) j]
          simp [hj]
        have hQsum : (∑ j ∈ Finset.range ((m - 1) + 1),
            (Q.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 := by
          have hm1 : (m - 1) + 1 = m := by omega
          rw [hm1]
          have hcomb : (a_m : PowerSeries ℂ) *
              (∑ j ∈ Finset.range (m + 1),
                ((Polynomial.derivative (P.coeff j) + (j : ℂ) • P.coeff j : Polynomial ℂ) : PowerSeries ℂ) *
                  (PowerSeries.exp ℂ) ^ j) -
              (b_m : PowerSeries ℂ) *
              (∑ j ∈ Finset.range (m + 1),
                (P.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 := by
            rw [hderiv_sum, hsum_m, mul_zero, mul_zero, sub_self]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ] at hcomb
          have htop : (a_m : PowerSeries ℂ) *
              (((Polynomial.derivative (P.coeff m) + (m : ℂ) • P.coeff m : Polynomial ℂ) : PowerSeries ℂ) *
                (PowerSeries.exp ℂ) ^ m) -
              (b_m : PowerSeries ℂ) * ((P.coeff m : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ m) = 0 := by
            change (a_m : PowerSeries ℂ) * ((b_m : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ m) -
              (b_m : PowerSeries ℂ) * ((a_m : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ m) = 0
            ring
          rw [htop, add_zero] at hcomb
          rw [← hcomb]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          rw [hQcoeff j hj, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
          ring
        have hQzero : Q = 0 := ih (m - 1) (by omega) Q hQdeg hQsum
        have hQ0 : Q.coeff 0 = 0 := by rw [hQzero, Polynomial.coeff_zero]
        rw [hQcoeff 0 hm_pos] at hQ0
        simp only [Nat.cast_zero, zero_smul, add_zero] at hQ0
        have hrel : (m : ℂ) • (a_m * P.coeff 0) =
            a_m * Polynomial.derivative (P.coeff 0) - Polynomial.derivative a_m * P.coeff 0 := by
          have h1 : a_m * Polynomial.derivative (P.coeff 0) -
              (Polynomial.derivative a_m + (m : ℂ) • a_m) * P.coeff 0 = 0 := hQ0
          rw [add_mul, smul_mul_assoc] at h1
          exact (sub_eq_zero.mp (by rw [← h1]; abel)).symm
        have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have hprod_ne : a_m * P.coeff 0 ≠ 0 := mul_ne_zero ham_ne h0
        have hlhs_deg : ((m : ℂ) • (a_m * P.coeff 0)).natDegree =
            a_m.natDegree + (P.coeff 0).natDegree := by
          rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hmC_ne,
            Polynomial.natDegree_mul ham_ne h0]
        have hrhs_lt : (a_m * Polynomial.derivative (P.coeff 0) -
            Polynomial.derivative a_m * P.coeff 0).natDegree <
            a_m.natDegree + (P.coeff 0).natDegree ∨
            a_m * Polynomial.derivative (P.coeff 0) - Polynomial.derivative a_m * P.coeff 0 = 0 := by
          by_cases hr0 : a_m * Polynomial.derivative (P.coeff 0) -
              Polynomial.derivative a_m * P.coeff 0 = 0
          · exact Or.inr hr0
          · left
            have h1 : (a_m * Polynomial.derivative (P.coeff 0)).natDegree <
                a_m.natDegree + (P.coeff 0).natDegree ∨
                a_m * Polynomial.derivative (P.coeff 0) = 0 := by
              rcases poly_deriv_natDegree_lt (P.coeff 0) with hd0 | hdlt
              · right; rw [hd0, mul_zero]
              · left
                exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
            have h2 : (Polynomial.derivative a_m * P.coeff 0).natDegree <
                a_m.natDegree + (P.coeff 0).natDegree ∨
                Polynomial.derivative a_m * P.coeff 0 = 0 := by
              rcases poly_deriv_natDegree_lt a_m with hd0 | hdlt
              · right; rw [hd0, zero_mul]
              · left
                exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
            rcases h1 with h1lt | h1z <;> rcases h2 with h2lt | h2z
            · exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1lt h2lt)
            · rw [h2z, sub_zero]; exact h1lt
            · rw [h1z, zero_sub, Polynomial.natDegree_neg]; exact h2lt
            · exfalso; exact hr0 (by rw [h1z, h2z, sub_zero])
        rcases hrhs_lt with hlt | hr0
        · rw [← hrel, hlhs_deg] at hlt
          exact lt_irrefl _ hlt
        · rw [hr0] at hrel
          have : (m : ℂ) • (a_m * P.coeff 0) ≠ 0 := by
            intro hz
            have := congrArg ((m : ℂ)⁻¹ • ·) hz
            rw [smul_smul, inv_mul_cancel₀ hmC_ne, one_smul, smul_zero] at this
            exact hprod_ne this
          exact this hrel

/-- Partial `ℂ`-derivations on subfields of `L = FractionRing (PowerSeries ℂ)` used in Zorn's lemma. -/
private abbrev PSFrac : Type := FractionRing (PowerSeries ℂ)

private noncomputable def psToFrac : PowerSeries ℂ →+* PSFrac :=
  algebraMap (PowerSeries ℂ) PSFrac

private lemma psToFrac_injective : Function.Injective psToFrac :=
  IsFractionRing.injective (PowerSeries ℂ) PSFrac

private structure PartialDeriv where
  K : Subfield PSFrac
  D : K → PSFrac
  map_add : ∀ a b : K, D (a + b) = D a + D b
  map_mul : ∀ a b : K, D (a * b) = (a : PSFrac) * D b + (b : PSFrac) * D a
  has_C : ∀ c : ℂ, algebraMap ℂ PSFrac c ∈ K
  map_C : ∀ c : ℂ, D ⟨algebraMap ℂ PSFrac c, has_C c⟩ = 0

private lemma PartialDeriv.map_zero (P : PartialDeriv) : P.D 0 = 0 := by
  have h := P.map_add 0 0
  rw [add_zero] at h
  exact (add_left_cancel (a := P.D 0) (by rw [add_zero]; exact h)).symm

private lemma PartialDeriv.map_one (P : PartialDeriv) : P.D 1 = 0 := by
  have h := P.map_mul 1 1
  simp only [mul_one, OneMemClass.coe_one, one_mul] at h
  exact (add_left_cancel (a := P.D 1) (by rw [add_zero]; exact h)).symm

private def pdLE (P Q : PartialDeriv) : Prop :=
  ∃ h : P.K ≤ Q.K, ∀ a : P.K, Q.D ⟨a.1, h a.2⟩ = P.D a

private instance instPartialOrderPartialDeriv : PartialOrder PartialDeriv where
  le := pdLE
  le_refl P := ⟨le_refl _, fun _ => rfl⟩
  le_trans P Q R hPQ hQR := by
    rcases hPQ with ⟨h1, e1⟩
    rcases hQR with ⟨h2, e2⟩
    exact ⟨le_trans h1 h2, fun a => by rw [e2 ⟨a.1, h1 a.2⟩, e1 a]⟩
  le_antisymm P Q hPQ hQP := by
    rcases hPQ with ⟨h1, e1⟩
    rcases hQP with ⟨h2, _⟩
    have hK : P.K = Q.K := le_antisymm h1 h2
    cases P; cases Q
    dsimp only at hK
    subst hK
    congr
    funext a
    exact (e1 a).symm

/-- Polynomial evaluation from `Polynomial K` into `PSFrac` at `α : PSFrac`. -/
private noncomputable def evalK {K : Subfield PSFrac} (p : Polynomial K) (α : PSFrac) : PSFrac :=
  Polynomial.eval₂ (K.subtype : K →+* PSFrac) α p

private lemma evalK_add {K : Subfield PSFrac} (p q : Polynomial K) (α : PSFrac) :
    evalK (p + q) α = evalK p α + evalK q α :=
  Polynomial.eval₂_add _ _

private lemma evalK_mul {K : Subfield PSFrac} (p q : Polynomial K) (α : PSFrac) :
    evalK (p * q) α = evalK p α * evalK q α :=
  Polynomial.eval₂_mul _ _

private lemma evalK_C {K : Subfield PSFrac} (a : K) (α : PSFrac) :
    evalK (Polynomial.C a) α = (a : PSFrac) :=
  Polynomial.eval₂_C _ _

private lemma evalK_neg {K : Subfield PSFrac} (p : Polynomial K) (α : PSFrac) :
    evalK (-p) α = -evalK p α :=
  Polynomial.eval₂_neg _

private lemma evalK_sub {K : Subfield PSFrac} (p q : Polynomial K) (α : PSFrac) :
    evalK (p - q) α = evalK p α - evalK q α :=
  Polynomial.eval₂_sub _

private lemma evalK_X {K : Subfield PSFrac} (α : PSFrac) :
    evalK (Polynomial.X : Polynomial K) α = α :=
  Polynomial.eval₂_X _ _

private lemma evalK_zero {K : Subfield PSFrac} (α : PSFrac) :
    evalK (0 : Polynomial K) α = 0 :=
  Polynomial.eval₂_zero _ _

/-- Coefficient-wise application of `P.D` to a polynomial `p : Polynomial P.K`, evaluated at `α`. -/
private noncomputable def evalKD (P : PartialDeriv) (p : Polynomial P.K) (α : PSFrac) : PSFrac :=
  p.sum fun n a => P.D a * α ^ n

private lemma evalKD_add (P : PartialDeriv) (p q : Polynomial P.K) (α : PSFrac) :
    evalKD P (p + q) α = evalKD P p α + evalKD P q α := by
  unfold evalKD
  rw [Polynomial.sum_add_index]
  · intro _; rw [P.map_zero, zero_mul]
  · intro _ a b; rw [P.map_add, add_mul]

private lemma evalKD_C (P : PartialDeriv) (a : P.K) (α : PSFrac) :
    evalKD P (Polynomial.C a) α = P.D a := by
  unfold evalKD
  by_cases ha : a = 0
  · subst ha; simp [P.map_zero]
  · rw [Polynomial.sum_C_index (by rw [P.map_zero, zero_mul]), pow_zero, mul_one]

private lemma evalKD_monomial (P : PartialDeriv) (n : ℕ) (a : P.K) (α : PSFrac) :
    evalKD P (Polynomial.monomial n a) α = P.D a * α ^ n := by
  unfold evalKD
  exact Polynomial.sum_monomial_index (a := a) (f := fun k b => P.D b * α ^ k) (by rw [P.map_zero, zero_mul])

private lemma evalKD_mul (P : PartialDeriv) (p q : Polynomial P.K) (α : PSFrac) :
    evalKD P (p * q) α = evalK p α * evalKD P q α + evalK q α * evalKD P p α := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih1 ih2 =>
    rw [add_mul, evalKD_add, evalK_add, evalKD_add, ih1, ih2]
    ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih1 ih2 =>
      rw [mul_add, evalKD_add, evalK_add, evalKD_add, ih1, ih2]
      ring
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, evalKD_monomial, evalKD_monomial, evalKD_monomial]
      have h1 : evalK (Polynomial.monomial n a) α = (a : PSFrac) * α ^ n := by
        simp [evalK, Polynomial.eval₂_monomial]
      have h2 : evalK (Polynomial.monomial m b) α = (b : PSFrac) * α ^ m := by
        simp [evalK, Polynomial.eval₂_monomial]
      rw [h1, h2, P.map_mul, pow_add]
      ring

private lemma evalK_deriv_add {K : Subfield PSFrac} (p q : Polynomial K) (α : PSFrac) :
    evalK (Polynomial.derivative (p + q)) α =
      evalK (Polynomial.derivative p) α + evalK (Polynomial.derivative q) α := by
  rw [map_add, evalK_add]

private lemma evalK_deriv_mul {K : Subfield PSFrac} (p q : Polynomial K) (α : PSFrac) :
    evalK (Polynomial.derivative (p * q)) α =
      evalK p α * evalK (Polynomial.derivative q) α +
      evalK q α * evalK (Polynomial.derivative p) α := by
  rw [Polynomial.derivative_mul, evalK_add, evalK_mul, evalK_mul]
  ring

/-- Extension of `P : PartialDeriv` to `P.K(α)` when `α` is transcendental over `P.K`. -/
private lemma extendTranscendental (P : PartialDeriv) (α : PSFrac)
    (htrans : ∀ p : Polynomial P.K, evalK p α = 0 → p = 0) :
    ∃ Q : PartialDeriv, P ≤ Q ∧ α ∈ Q.K := by
  let S : Set PSFrac := {x : PSFrac | ∃ p q : Polynomial P.K, q ≠ 0 ∧ x = evalK p α / evalK q α}
  have hqne : ∀ q : Polynomial P.K, q ≠ 0 → evalK q α ≠ 0 := fun q hq h0 => hq (htrans q h0)
  let K' : Subfield PSFrac :=
    { carrier := S
      zero_mem' := ⟨0, 1, one_ne_zero, by simp [evalK]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp [evalK]⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [evalK_add, evalK_mul, evalK_mul, evalK_mul]
        field_simp [hqne q1 hq1, hqne q2 hq2]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        refine ⟨-p, q, hq, ?_⟩
        rw [evalK_neg]
        exact (neg_div _ _).symm
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [evalK_mul, evalK_mul]
        ring
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; refine ⟨0, 1, one_ne_zero, by simp [evalK]⟩
        · refine ⟨q, p, hp, inv_div _ _⟩ }
  have hwd : ∀ p1 q1 p2 q2 : Polynomial P.K, q1 ≠ 0 → q2 ≠ 0 →
      evalK p1 α / evalK q1 α = evalK p2 α / evalK q2 α →
      (evalKD P p1 α * evalK q1 α - evalK p1 α * evalKD P q1 α) / (evalK q1 α) ^ 2 =
      (evalKD P p2 α * evalK q2 α - evalK p2 α * evalKD P q2 α) / (evalK q2 α) ^ 2 := by
    intro p1 q1 p2 q2 hq1 hq2 heq
    have h1 : evalK q1 α ≠ 0 := hqne q1 hq1
    have h2 : evalK q2 α ≠ 0 := hqne q2 hq2
    have hcross : evalK (p1 * q2 - p2 * q1) α = 0 := by
      rw [evalK_sub, evalK_mul, evalK_mul]
      exact sub_eq_zero.mpr ((div_eq_div_iff h1 h2).mp heq)
    have hpeq : p1 * q2 = p2 * q1 := sub_eq_zero.mp (htrans _ hcross)
    have hd := congrArg (fun r => evalKD P r α) hpeq
    rw [evalKD_mul, evalKD_mul] at hd
    have hcross2 : evalK p1 α * evalK q2 α = evalK p2 α * evalK q1 α :=
      (div_eq_div_iff h1 h2).mp heq
    field_simp [h1, h2]
    linear_combination (evalK q1 α * evalK q2 α) * hd -
      (evalKD P q1 α * evalK q2 α + evalK q1 α * evalKD P q2 α) * hcross2
  let D' : K' → PSFrac := fun x =>
    let p := Classical.choose x.2
    let q := Classical.choose (Classical.choose_spec x.2)
    (evalKD P p α * evalK q α - evalK p α * evalKD P q α) / (evalK q α) ^ 2
  have hD'_eq : ∀ (x : K') (p q : Polynomial P.K) (hq : q ≠ 0),
      (x : PSFrac) = evalK p α / evalK q α →
      D' x = (evalKD P p α * evalK q α - evalK p α * evalKD P q α) / (evalK q α) ^ 2 := by
    intro x p q hq hx
    let p0 := Classical.choose x.2
    let q0 := Classical.choose (Classical.choose_spec x.2)
    have h0 := Classical.choose_spec (Classical.choose_spec x.2)
    exact hwd p0 q0 p q h0.1 hq (h0.2.symm.trans hx)
  have hle : P.K ≤ K' := fun a ha => ⟨Polynomial.C ⟨a, ha⟩, 1, one_ne_zero, by simp [evalK]⟩
  have hα : α ∈ K' := ⟨Polynomial.X, 1, one_ne_zero, by simp [evalK]⟩
  let Q : PartialDeriv :=
    { K := K'
      D := D'
      map_add := fun x y => by
        rcases x.2 with ⟨p1, q1, hq1, hx⟩
        rcases y.2 with ⟨p2, q2, hq2, hy⟩
        have h1 : evalK q1 α ≠ 0 := hqne q1 hq1
        have h2 : evalK q2 α ≠ 0 := hqne q2 hq2
        have hsum : ((x + y : K') : PSFrac) = evalK (p1 * q2 + p2 * q1) α / evalK (q1 * q2) α := by
          change (x : PSFrac) + (y : PSFrac) = _
          rw [hx, hy, evalK_add, evalK_mul, evalK_mul, evalK_mul]
          field_simp [h1, h2]
        rw [hD'_eq (x + y) (p1 * q2 + p2 * q1) (q1 * q2) (mul_ne_zero hq1 hq2) hsum,
          hD'_eq x p1 q1 hq1 hx, hD'_eq y p2 q2 hq2 hy]
        rw [evalKD_add, evalKD_mul, evalKD_mul, evalKD_mul, evalK_add, evalK_mul, evalK_mul, evalK_mul]
        field_simp [h1, h2]
        ring
      map_mul := fun x y => by
        rcases x.2 with ⟨p1, q1, hq1, hx⟩
        rcases y.2 with ⟨p2, q2, hq2, hy⟩
        have h1 : evalK q1 α ≠ 0 := hqne q1 hq1
        have h2 : evalK q2 α ≠ 0 := hqne q2 hq2
        have hprod : ((x * y : K') : PSFrac) = evalK (p1 * p2) α / evalK (q1 * q2) α := by
          change (x : PSFrac) * (y : PSFrac) = _
          rw [hx, hy, evalK_mul, evalK_mul]
          ring
        rw [hD'_eq (x * y) (p1 * p2) (q1 * q2) (mul_ne_zero hq1 hq2) hprod,
          hD'_eq x p1 q1 hq1 hx, hD'_eq y p2 q2 hq2 hy, hx, hy]
        rw [evalKD_mul, evalKD_mul, evalK_mul, evalK_mul]
        field_simp [h1, h2]
        ring
      has_C := fun c => hle (P.has_C c)
      map_C := fun c => by
        have h1 : ((⟨algebraMap ℂ PSFrac c, hle (P.has_C c)⟩ : K') : PSFrac) =
            evalK (Polynomial.C ⟨algebraMap ℂ PSFrac c, P.has_C c⟩) α / evalK (1 : Polynomial P.K) α := by
          simp [evalK]
        rw [hD'_eq ⟨algebraMap ℂ PSFrac c, hle (P.has_C c)⟩
          (Polynomial.C ⟨algebraMap ℂ PSFrac c, P.has_C c⟩) 1 one_ne_zero h1]
        have hd1 : evalKD P 1 α = 0 := by
          have : (1 : Polynomial P.K) = Polynomial.C 1 := rfl
          rw [this, evalKD_C, P.map_one]
        rw [evalKD_C, hd1, P.map_C]
        simp [evalK] }
  refine ⟨Q, ⟨hle, fun a => ?_⟩, hα⟩
  have h1 : (⟨a.1, hle a.2⟩ : K').1 = evalK (Polynomial.C a) α / evalK (1 : Polynomial P.K) α := by
    simp [evalK]
  change D' ⟨a.1, hle a.2⟩ = P.D a
  rw [hD'_eq _ (Polynomial.C a) 1 one_ne_zero h1]
  have hd1 : evalKD P 1 α = 0 := by
    have : (1 : Polynomial P.K) = Polynomial.C 1 := rfl
    rw [this, evalKD_C, P.map_one]
  rw [evalKD_C, hd1]
  simp [evalK]

/-- Extension of `P : PartialDeriv` to `P.K[α]` when `α` is algebraic over `P.K`. -/
private lemma extendAlgebraic (P : PartialDeriv) (α : PSFrac)
    (halg : ∃ p : Polynomial P.K, p ≠ 0 ∧ evalK p α = 0) :
    ∃ Q : PartialDeriv, P ≤ Q ∧ α ∈ Q.K := by
  classical
  have hex_deg : ∃ d : ℕ, ∃ m : Polynomial P.K, m ≠ 0 ∧ m.natDegree = d ∧ evalK m α = 0 := by
    rcases halg with ⟨p, hp, hpe⟩
    exact ⟨p.natDegree, p, hp, rfl, hpe⟩
  let d : ℕ := Nat.find hex_deg
  have hd_spec := Nat.find_spec hex_deg
  rcases hd_spec with ⟨m, hm_ne, hm_deg, hm_eval⟩
  have hmin : ∀ q : Polynomial P.K, q.natDegree < m.natDegree → evalK q α = 0 → q = 0 := by
    intro q hqdeg hqeval
    by_contra hqne
    have hlt : q.natDegree < d := by omega
    exact Nat.find_min hex_deg hlt ⟨q, hqne, rfl, hqeval⟩
  have hm_deg_pos : 0 < m.natDegree := by
    by_contra h0
    have hdeg0 : m.natDegree = 0 := by omega
    have hmC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hmC, evalK_C] at hm_eval
    have hlc : m.coeff 0 = 0 := Subtype.ext hm_eval
    rw [hmC, hlc, map_zero] at hm_ne
    exact hm_ne rfl
  have hm_deriv_ne : Polynomial.derivative m ≠ 0 := by
    intro hd0
    have hcoeff : (Polynomial.derivative m).coeff (m.natDegree - 1) = 0 := by
      rw [hd0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative] at hcoeff
    have hidx : m.natDegree - 1 + 1 = m.natDegree := by omega
    rw [hidx] at hcoeff
    have hlc_ne : m.coeff m.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hm_ne
    have hnat_ne : ((m.natDegree : ℕ) : P.K) ≠ 0 := by
      intro hz
      have h1 : ((m.natDegree : ℕ) : PSFrac) = 0 := congrArg Subtype.val hz
      have h2 : algebraMap ℂ PSFrac (m.natDegree : ℂ) = 0 := by
        simpa [map_natCast] using h1
      have h3 : (m.natDegree : ℂ) = 0 := (RingHom.injective (algebraMap ℂ PSFrac)) (by simpa using h2)
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_deg_pos) h3
    have hcast : ((m.natDegree - 1 : ℕ) : P.K) + 1 = (m.natDegree : P.K) := by
      rw [← Nat.cast_succ]; exact congrArg Nat.cast hidx
    rw [hcast] at hcoeff
    exact mul_ne_zero hlc_ne hnat_ne hcoeff
  have hm_deriv_eval_ne : evalK (Polynomial.derivative m) α ≠ 0 := by
    intro hz
    have hlt : (Polynomial.derivative m).natDegree < m.natDegree :=
      lt_of_le_of_lt (Polynomial.natDegree_derivative_le m) (by omega)
    exact hm_deriv_ne (hmin _ hlt hz)
  have hm_dvd : ∀ p : Polynomial P.K, evalK p α = 0 → m ∣ p := by
    intro p hp
    have hrem_eval : evalK (p % m) α = 0 := by
      have hdiv := EuclideanDomain.div_add_mod p m
      have hev := congrArg (fun r => evalK r α) hdiv
      rw [evalK_add, evalK_mul, hm_eval, zero_mul, zero_add] at hev
      rw [hev, hp]
    by_cases hrem0 : p % m = 0
    · exact EuclideanDomain.mod_eq_zero.mp hrem0
    · exfalso
      have hdeg_lt : (p % m).natDegree < m.natDegree :=
        Polynomial.natDegree_mod_lt p (by
          intro h1
          have : m.natDegree = 0 := by rw [h1]
          omega)
      exact hrem0 (hmin (p % m) hdeg_lt hrem_eval)
  let c : PSFrac := -evalKD P m α / evalK (Polynomial.derivative m) α
  have hm_cancel : evalKD P m α + evalK (Polynomial.derivative m) α * c = 0 := by
    dsimp only [c]
    field_simp [hm_deriv_eval_ne]
    ring
  let S : Set PSFrac := {x : PSFrac | ∃ p : Polynomial P.K, x = evalK p α}
  let K' : Subfield PSFrac :=
    { carrier := S
      zero_mem' := ⟨0, by simp [evalK]⟩
      one_mem' := ⟨1, by simp [evalK]⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, (evalK_add p q α).symm⟩
      neg_mem' := by
        rintro _ ⟨p, rfl⟩
        exact ⟨-p, (evalK_neg p α).symm⟩
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p * q, (evalK_mul p q α).symm⟩
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        by_cases hp : evalK p α = 0
        · rw [hp, inv_zero]; exact ⟨0, by simp [evalK]⟩
        · let g := EuclideanDomain.gcd p m
          have hgm : g ∣ m := EuclideanDomain.gcd_dvd_right p m
          have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left p m
          have hg_eval_ne : evalK g α ≠ 0 := by
            intro hg0
            rcases hgp with ⟨r, hr⟩
            rw [hr, evalK_mul, hg0, zero_mul] at hp
            exact hp rfl
          have hg_ne : g ≠ 0 := fun h => hg_eval_ne (by rw [h, evalK_zero])
          have hg_deg0 : g.natDegree = 0 := by
            rcases hgm with ⟨q, hmq⟩
            have hq_ne : q ≠ 0 := fun hq0 => hm_ne (by rw [hmq, hq0, mul_zero])
            have hq_eval : evalK q α = 0 := by
              rw [hmq, evalK_mul] at hm_eval
              exact (mul_eq_zero.mp hm_eval).resolve_left hg_eval_ne
            have hq_ge : m.natDegree ≤ q.natDegree := by
              by_contra hlt
              exact hq_ne (hmin q (not_le.mp hlt) hq_eval)
            have hdeg_add : m.natDegree = g.natDegree + q.natDegree := by
              rw [hmq, Polynomial.natDegree_mul hg_ne hq_ne]
            omega
          have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
          have hg0_ne : g.coeff 0 ≠ 0 := fun h => hg_ne (by rw [hgC, h, map_zero])
          have hbez := EuclideanDomain.gcd_eq_gcd_ab p m
          have hev := congrArg (fun r => evalK r α) hbez
          change evalK g α = _ at hev
          rw [hgC, evalK_C, evalK_add, evalK_mul, evalK_mul, hm_eval, zero_mul, add_zero] at hev
          refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p m, ?_⟩
          rw [evalK_mul, evalK_C]
          have hg0_ne' : ((g.coeff 0 : P.K) : PSFrac) ≠ 0 := fun h => hg0_ne (Subtype.ext h)
          have hinv_coe : (((g.coeff 0)⁻¹ : P.K) : PSFrac) = ((g.coeff 0 : P.K) : PSFrac)⁻¹ := rfl
          rw [hinv_coe]
          have hpa : evalK p α * evalK (EuclideanDomain.gcdA p m) α = (g.coeff 0 : PSFrac) := hev.symm
          field_simp [hp, hg0_ne']
          rw [← hpa] }
  have hwd : ∀ p q : Polynomial P.K, evalK p α = evalK q α →
      evalKD P p α + evalK (Polynomial.derivative p) α * c =
      evalKD P q α + evalK (Polynomial.derivative q) α * c := by
    intro p q heq
    have hdiff0 : evalK (p - q) α = 0 := by
      rw [evalK_sub, heq, sub_self]
    rcases hm_dvd (p - q) hdiff0 with ⟨r, hr⟩
    have hsub : evalKD P (p - q) α + evalK (Polynomial.derivative (p - q)) α * c = 0 := by
      rw [hr, evalKD_mul, evalK_deriv_mul, hm_eval]
      linear_combination evalK r α * hm_cancel
    have hlin : evalKD P (p - q) α = evalKD P p α - evalKD P q α := by
      have h1 := evalKD_add P (p - q) q α
      rw [sub_add_cancel] at h1
      linear_combination h1.symm
    have hlin2 : evalK (Polynomial.derivative (p - q)) α =
        evalK (Polynomial.derivative p) α - evalK (Polynomial.derivative q) α := by
      rw [map_sub, evalK_sub]
    rw [hlin, hlin2] at hsub
    linear_combination hsub
  let D' : K' → PSFrac := fun x =>
    let p := Classical.choose x.2
    evalKD P p α + evalK (Polynomial.derivative p) α * c
  have hD'_eq : ∀ (x : K') (p : Polynomial P.K), (x : PSFrac) = evalK p α →
      D' x = evalKD P p α + evalK (Polynomial.derivative p) α * c := fun x p hx =>
    hwd (Classical.choose x.2) p ((Classical.choose_spec x.2).symm.trans hx)
  have hle : P.K ≤ K' := fun a ha => ⟨Polynomial.C ⟨a, ha⟩, (evalK_C ⟨a, ha⟩ α).symm⟩
  have hα : α ∈ K' := ⟨Polynomial.X, (evalK_X (K := P.K) α).symm⟩
  let Q : PartialDeriv :=
    { K := K'
      D := D'
      map_add := fun x y => by
        rcases x.2 with ⟨p, hx⟩
        rcases y.2 with ⟨q, hy⟩
        have hsum : ((x + y : K') : PSFrac) = evalK (p + q) α := by
          change (x : PSFrac) + (y : PSFrac) = _
          rw [hx, hy, evalK_add]
        rw [hD'_eq (x + y) (p + q) hsum, hD'_eq x p hx, hD'_eq y q hy,
          evalKD_add, evalK_deriv_add]
        ring
      map_mul := fun x y => by
        rcases x.2 with ⟨p, hx⟩
        rcases y.2 with ⟨q, hy⟩
        have hprod : ((x * y : K') : PSFrac) = evalK (p * q) α := by
          change (x : PSFrac) * (y : PSFrac) = _
          rw [hx, hy, evalK_mul]
        rw [hD'_eq (x * y) (p * q) hprod, hD'_eq x p hx, hD'_eq y q hy, hx, hy,
          evalKD_mul, evalK_deriv_mul]
        ring
      has_C := fun c0 => hle (P.has_C c0)
      map_C := fun c0 => by
        have h1 : (⟨algebraMap ℂ PSFrac c0, hle (P.has_C c0)⟩ : K').1 =
            evalK (Polynomial.C ⟨algebraMap ℂ PSFrac c0, P.has_C c0⟩) α :=
          (evalK_C ⟨algebraMap ℂ PSFrac c0, P.has_C c0⟩ α).symm
        rw [hD'_eq _ (Polynomial.C ⟨algebraMap ℂ PSFrac c0, P.has_C c0⟩) h1,
          evalKD_C, P.map_C, Polynomial.derivative_C, evalK_zero]
        ring }
  refine ⟨Q, ⟨hle, fun a => ?_⟩, hα⟩
  have h1 : (⟨a.1, hle a.2⟩ : K').1 = evalK (Polynomial.C a) α := (evalK_C a α).symm
  change D' ⟨a.1, hle a.2⟩ = P.D a
  rw [hD'_eq _ (Polynomial.C a) h1, evalKD_C, Polynomial.derivative_C, evalK_zero]
  ring

/-- Base partial derivation on `ℂ(X, exp X) ⊆ PSFrac` with `D(X) = 0` and `D(exp X) = 1`. -/
private lemma basePartialDeriv :
    ∃ (P : PartialDeriv) (hX : psToFrac PowerSeries.X ∈ P.K)
      (hE : psToFrac (PowerSeries.exp ℂ) ∈ P.K),
        P.D ⟨psToFrac PowerSeries.X, hX⟩ = 0 ∧
        P.D ⟨psToFrac (PowerSeries.exp ℂ), hE⟩ = 1 := by
  let K0 : Subfield PSFrac :=
    { carrier := {x : PSFrac | ∃ p q : Polynomial ℂ, q ≠ 0 ∧
        x = psToFrac (p : PowerSeries ℂ) / psToFrac (q : PowerSeries ℂ)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        have h1 : psToFrac (q1 : PowerSeries ℂ) ≠ 0 := fun h =>
          hq1 (coe_poly_injective (psToFrac_injective (by simpa using h)))
        have h2 : psToFrac (q2 : PowerSeries ℂ) ≠ 0 := fun h =>
          hq2 (coe_poly_injective (psToFrac_injective (by simpa using h)))
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        simp only [Polynomial.coe_add, Polynomial.coe_mul, map_add, map_mul]
        field_simp [h1, h2]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        refine ⟨-p, q, hq, ?_⟩
        simp only [Polynomial.coe_neg, map_neg]
        exact (neg_div _ _).symm
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        simp only [Polynomial.coe_mul, map_mul]
        ring
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; refine ⟨0, 1, one_ne_zero, by simp⟩
        · refine ⟨q, p, hp, inv_div _ _⟩ }
  let P0 : PartialDeriv :=
    { K := K0
      D := fun _ => 0
      map_add := fun _ _ => by simp
      map_mul := fun _ _ => by simp
      has_C := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by
        simp only [Polynomial.coe_C, Polynomial.coe_one, map_one, div_one]
        rfl⟩
      map_C := fun _ => rfl }
  have hX0 : psToFrac PowerSeries.X ∈ P0.K := ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  let E : PSFrac := psToFrac (PowerSeries.exp ℂ)
  have htrans : ∀ p : Polynomial P0.K, evalK p E = 0 → p = 0 := by
    intro p hp
    by_contra hpne
    -- Clear denominators of coefficients of `p` in `K0`
    have hcoeff_frac : ∀ j ∈ Finset.range (p.natDegree + 1),
        ∃ a b : Polynomial ℂ, b ≠ 0 ∧
          (p.coeff j : PSFrac) = psToFrac (a : PowerSeries ℂ) / psToFrac (b : PowerSeries ℂ) :=
      fun j _ => (p.coeff j).2
    choose a b hb_ne hab using fun j : Fin (p.natDegree + 1) => hcoeff_frac j.1 (Finset.mem_range.mpr j.2)
    let B : Polynomial ℂ := ∏ j : Fin (p.natDegree + 1), b j
    have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb_ne j
    let Q : Polynomial (Polynomial ℂ) :=
      ∑ j : Fin (p.natDegree + 1),
        Polynomial.monomial j.1 (a j * ∏ i ∈ Finset.univ.erase j, b i)
    have hQdeg : Q.natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
    have hQcoeff : ∀ j : Fin (p.natDegree + 1),
        Q.coeff j.1 = a j * ∏ i ∈ Finset.univ.erase j, b i := fun j => by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hQsum_frac : psToFrac (∑ j ∈ Finset.range (p.natDegree + 1),
        (Q.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 := by
      have hmul : psToFrac (B : PowerSeries ℂ) * evalK p E = 0 := by rw [hp, mul_zero]
      rw [← hmul]
      have heval : evalK p E = ∑ j ∈ Finset.range (p.natDegree + 1), (p.coeff j : PSFrac) * E ^ j := by
        unfold evalK
        rw [Polynomial.eval₂_eq_sum_range]
        rfl
      rw [heval, Finset.mul_sum, map_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hQcoeff j, hab j]
      have hbj_ne : psToFrac (b j : PowerSeries ℂ) ≠ 0 := fun h =>
        hb_ne j (coe_poly_injective (psToFrac_injective (by simpa using h)))
      have hB_split : (B : PowerSeries ℂ) =
          (b j : PowerSeries ℂ) * ((∏ i ∈ Finset.univ.erase j, b i : Polynomial ℂ) : PowerSeries ℂ) := by
        have h1 : B = b j * ∏ i ∈ Finset.univ.erase j, b i :=
          (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
        rw [h1, Polynomial.coe_mul]
      rw [hB_split, map_mul, Polynomial.coe_mul, map_mul]
      change psToFrac (a j : PowerSeries ℂ) *
          psToFrac ((∏ i ∈ Finset.univ.erase j, b i : Polynomial ℂ) : PowerSeries ℂ) * E ^ j.1 =
        psToFrac (b j : PowerSeries ℂ) *
          psToFrac ((∏ i ∈ Finset.univ.erase j, b i : Polynomial ℂ) : PowerSeries ℂ) *
          (psToFrac (a j : PowerSeries ℂ) / psToFrac (b j : PowerSeries ℂ) * E ^ j.1)
      field_simp [hbj_ne]
    have hQsum : (∑ j ∈ Finset.range (p.natDegree + 1),
        (Q.coeff j : PowerSeries ℂ) * (PowerSeries.exp ℂ) ^ j) = 0 :=
      psToFrac_injective (by simpa using hQsum_frac)
    have hQ0 : Q = 0 := exp_transcendental_over_poly p.natDegree Q hQdeg hQsum
    apply hpne
    ext j
    by_cases hj : j < p.natDegree + 1
    · let jf : Fin (p.natDegree + 1) := ⟨j, hj⟩
      have hqj : Q.coeff jf.1 = 0 := by rw [hQ0, Polynomial.coeff_zero]
      rw [hQcoeff jf] at hqj
      have hprod_ne : (∏ i ∈ Finset.univ.erase jf, b i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hb_ne i
      have haj : a jf = 0 := (mul_eq_zero.mp hqj).resolve_right hprod_ne
      rw [Polynomial.coeff_zero, ZeroMemClass.coe_zero]
      change (p.coeff jf.1 : PSFrac) = 0
      rw [hab jf, haj, Polynomial.coe_zero, map_zero, zero_div]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
  -- Now construct the transcendental extension `K0(E)` with `D(E) = 1` instead of `0`!
  let S1 : Set PSFrac := {x : PSFrac | ∃ p q : Polynomial P0.K, q ≠ 0 ∧ x = evalK p E / evalK q E}
  have hqne : ∀ q : Polynomial P0.K, q ≠ 0 → evalK q E ≠ 0 := fun q hq h0 => hq (htrans q h0)
  let K1 : Subfield PSFrac :=
    { carrier := S1
      zero_mem' := ⟨0, 1, one_ne_zero, by simp [evalK]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp [evalK]⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [evalK_add, evalK_mul, evalK_mul, evalK_mul]
        field_simp [hqne q1 hq1, hqne q2 hq2]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        refine ⟨-p, q, hq, ?_⟩
        rw [evalK_neg]
        exact (neg_div _ _).symm
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [evalK_mul, evalK_mul]
        ring
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; refine ⟨0, 1, one_ne_zero, by simp [evalK]⟩
        · refine ⟨q, p, hp, inv_div _ _⟩ }
  have hwd : ∀ p1 q1 p2 q2 : Polynomial P0.K, q1 ≠ 0 → q2 ≠ 0 →
      evalK p1 E / evalK q1 E = evalK p2 E / evalK q2 E →
      (evalK (Polynomial.derivative p1) E * evalK q1 E -
        evalK p1 E * evalK (Polynomial.derivative q1) E) / (evalK q1 E) ^ 2 =
      (evalK (Polynomial.derivative p2) E * evalK q2 E -
        evalK p2 E * evalK (Polynomial.derivative q2) E) / (evalK q2 E) ^ 2 := by
    intro p1 q1 p2 q2 hq1 hq2 heq
    have h1 : evalK q1 E ≠ 0 := hqne q1 hq1
    have h2 : evalK q2 E ≠ 0 := hqne q2 hq2
    have hcross : evalK (p1 * q2 - p2 * q1) E = 0 := by
      rw [evalK_sub, evalK_mul, evalK_mul]
      exact sub_eq_zero.mpr ((div_eq_div_iff h1 h2).mp heq)
    have hpeq : p1 * q2 = p2 * q1 := sub_eq_zero.mp (htrans _ hcross)
    have hd := congrArg (fun r => evalK (Polynomial.derivative r) E) hpeq
    rw [evalK_deriv_mul, evalK_deriv_mul] at hd
    have hcross2 : evalK p1 E * evalK q2 E = evalK p2 E * evalK q1 E :=
      (div_eq_div_iff h1 h2).mp heq
    field_simp [h1, h2]
    linear_combination (evalK q1 E * evalK q2 E) * hd -
      (evalK (Polynomial.derivative q1) E * evalK q2 E +
        evalK q1 E * evalK (Polynomial.derivative q2) E) * hcross2
  let D1 : K1 → PSFrac := fun x =>
    let p := Classical.choose x.2
    let q := Classical.choose (Classical.choose_spec x.2)
    (evalK (Polynomial.derivative p) E * evalK q E -
      evalK p E * evalK (Polynomial.derivative q) E) / (evalK q E) ^ 2
  have hD1_eq : ∀ (x : K1) (p q : Polynomial P0.K) (hq : q ≠ 0),
      (x : PSFrac) = evalK p E / evalK q E →
      D1 x = (evalK (Polynomial.derivative p) E * evalK q E -
        evalK p E * evalK (Polynomial.derivative q) E) / (evalK q E) ^ 2 := by
    intro x p q hq hx
    let p0 := Classical.choose x.2
    let q0 := Classical.choose (Classical.choose_spec x.2)
    have h0 := Classical.choose_spec (Classical.choose_spec x.2)
    exact hwd p0 q0 p q h0.1 hq (h0.2.symm.trans hx)
  have hle : P0.K ≤ K1 := fun a ha => ⟨Polynomial.C ⟨a, ha⟩, 1, one_ne_zero, by simp [evalK]⟩
  have hX1 : psToFrac PowerSeries.X ∈ K1 := hle hX0
  have hE1 : E ∈ K1 := ⟨Polynomial.X, 1, one_ne_zero, by simp [evalK]⟩
  let P1 : PartialDeriv :=
    { K := K1
      D := D1
      map_add := fun x y => by
        rcases x.2 with ⟨p1, q1, hq1, hx⟩
        rcases y.2 with ⟨p2, q2, hq2, hy⟩
        have h1 : evalK q1 E ≠ 0 := hqne q1 hq1
        have h2 : evalK q2 E ≠ 0 := hqne q2 hq2
        have hsum : ((x + y : K1) : PSFrac) = evalK (p1 * q2 + p2 * q1) E / evalK (q1 * q2) E := by
          change (x : PSFrac) + (y : PSFrac) = _
          rw [hx, hy, evalK_add, evalK_mul, evalK_mul, evalK_mul]
          field_simp [h1, h2]
        rw [hD1_eq (x + y) (p1 * q2 + p2 * q1) (q1 * q2) (mul_ne_zero hq1 hq2) hsum,
          hD1_eq x p1 q1 hq1 hx, hD1_eq y p2 q2 hq2 hy]
        rw [evalK_deriv_add, evalK_deriv_mul, evalK_deriv_mul, evalK_deriv_mul,
          evalK_add, evalK_mul, evalK_mul, evalK_mul]
        field_simp [h1, h2]
        ring
      map_mul := fun x y => by
        rcases x.2 with ⟨p1, q1, hq1, hx⟩
        rcases y.2 with ⟨p2, q2, hq2, hy⟩
        have h1 : evalK q1 E ≠ 0 := hqne q1 hq1
        have h2 : evalK q2 E ≠ 0 := hqne q2 hq2
        have hprod : ((x * y : K1) : PSFrac) = evalK (p1 * p2) E / evalK (q1 * q2) E := by
          change (x : PSFrac) * (y : PSFrac) = _
          rw [hx, hy, evalK_mul, evalK_mul]
          ring
        rw [hD1_eq (x * y) (p1 * p2) (q1 * q2) (mul_ne_zero hq1 hq2) hprod,
          hD1_eq x p1 q1 hq1 hx, hD1_eq y p2 q2 hq2 hy, hx, hy]
        rw [evalK_deriv_mul, evalK_deriv_mul, evalK_mul, evalK_mul]
        field_simp [h1, h2]
        ring
      has_C := fun c => hle (P0.has_C c)
      map_C := fun c => by
        have h1 : ((⟨algebraMap ℂ PSFrac c, hle (P0.has_C c)⟩ : K1) : PSFrac) =
            evalK (Polynomial.C ⟨algebraMap ℂ PSFrac c, P0.has_C c⟩) E / evalK (1 : Polynomial P0.K) E := by
          simp [evalK]
        rw [hD1_eq ⟨algebraMap ℂ PSFrac c, hle (P0.has_C c)⟩
          (Polynomial.C ⟨algebraMap ℂ PSFrac c, P0.has_C c⟩) 1 one_ne_zero h1]
        simp [evalK] }
  refine ⟨P1, hX1, hE1, ?_, ?_⟩
  · have h1 : (⟨psToFrac PowerSeries.X, hX1⟩ : K1).1 =
        evalK (Polynomial.C ⟨psToFrac PowerSeries.X, hX0⟩) E / evalK (1 : Polynomial P0.K) E := by
      simp [evalK]
    change D1 ⟨psToFrac PowerSeries.X, hX1⟩ = 0
    rw [hD1_eq _ (Polynomial.C ⟨psToFrac PowerSeries.X, hX0⟩) 1 one_ne_zero h1]
    simp [evalK]
  · have h1 : (⟨E, hE1⟩ : K1).1 = evalK (Polynomial.X : Polynomial P0.K) E / evalK (1 : Polynomial P0.K) E := by
      simp [evalK]
    change D1 ⟨E, hE1⟩ = 1
    rw [hD1_eq _ Polynomial.X 1 one_ne_zero h1]
    simp [evalK]

/-- Existence of a global `ℂ`-derivation `D : PowerSeries ℂ → PSFrac` with `D(X) = 0` and
`D(exp X) = 1`, constructed by Zorn's lemma on `PartialDeriv`. -/
private lemma exists_discontinuous_derivation :
    ∃ D : PowerSeries ℂ → PSFrac,
      (∀ f g, D (f + g) = D f + D g) ∧
      (∀ f g, D (f * g) = psToFrac f * D g + psToFrac g * D f) ∧
      (∀ (c : ℂ) (f : PowerSeries ℂ), D (c • f) = algebraMap ℂ PSFrac c * D f) ∧
      D PowerSeries.X = 0 ∧ D (PowerSeries.exp ℂ) = 1 := by
  rcases basePartialDeriv with ⟨Pbase, hXb, hEb, hDXb, hDEb⟩
  have hzorn0 : ∃ M : PartialDeriv, Pbase ≤ M ∧ IsMax M := by
    refine zorn_le_nonempty_Ici₀ Pbase (fun c hc hchain y hy => ?_) Pbase (le_refl Pbase)
    -- Upper bound of a nonempty chain `c ⊆ Set.Ici Pbase`
    have hdir : ∀ P1 ∈ c, ∀ P2 ∈ c, P1 ≤ P2 ∨ P2 ≤ P1 := fun P1 h1 P2 h2 => by
      by_cases hne : P1 = P2
      · left; subst hne; exact le_refl _
      · exact hchain h1 h2 hne
    let Ku : Subfield PSFrac :=
      { carrier := {x : PSFrac | ∃ P ∈ c, x ∈ P.K}
        zero_mem' := ⟨y, hy, y.K.zero_mem⟩
        one_mem' := ⟨y, hy, y.K.one_mem⟩
        add_mem' := by
          rintro x1 x2 ⟨P1, h1, hx1⟩ ⟨P2, h2, hx2⟩
          rcases hdir P1 h1 P2 h2 with ⟨hle, _⟩ | ⟨hle, _⟩
          · exact ⟨P2, h2, P2.K.add_mem (hle hx1) hx2⟩
          · exact ⟨P1, h1, P1.K.add_mem hx1 (hle hx2)⟩
        neg_mem' := by
          rintro x ⟨P, hP, hx⟩
          exact ⟨P, hP, P.K.neg_mem hx⟩
        mul_mem' := by
          rintro x1 x2 ⟨P1, h1, hx1⟩ ⟨P2, h2, hx2⟩
          rcases hdir P1 h1 P2 h2 with ⟨hle, _⟩ | ⟨hle, _⟩
          · exact ⟨P2, h2, P2.K.mul_mem (hle hx1) hx2⟩
          · exact ⟨P1, h1, P1.K.mul_mem hx1 (hle hx2)⟩
        inv_mem' := by
          rintro x ⟨P, hP, hx⟩
          exact ⟨P, hP, P.K.inv_mem hx⟩ }
    let Du : Ku → PSFrac := fun x =>
      let P := Classical.choose x.2
      let hP := Classical.choose_spec x.2
      P.D ⟨x.1, hP.2⟩
    have hDu_eq : ∀ (x : Ku) (P : PartialDeriv), P ∈ c → (hx : x.1 ∈ P.K) →
        Du x = P.D ⟨x.1, hx⟩ := by
      intro x P hP hx
      let P0 := Classical.choose x.2
      have h0 := Classical.choose_spec x.2
      change P0.D ⟨x.1, h0.2⟩ = P.D ⟨x.1, hx⟩
      rcases hdir P0 h0.1 P hP with ⟨hle, heq⟩ | ⟨hle, heq⟩
      · exact (heq ⟨x.1, h0.2⟩).symm
      · exact heq ⟨x.1, hx⟩
    let U : PartialDeriv :=
      { K := Ku
        D := Du
        map_add := fun x1 x2 => by
          rcases x1.2 with ⟨P1, h1, hx1⟩
          rcases x2.2 with ⟨P2, h2, hx2⟩
          rcases hdir P1 h1 P2 h2 with ⟨hle, _⟩ | ⟨hle, _⟩
          · have h1' : x1.1 ∈ P2.K := hle hx1
            rw [hDu_eq (x1 + x2) P2 h2 (P2.K.add_mem h1' hx2),
              hDu_eq x1 P2 h2 h1', hDu_eq x2 P2 h2 hx2]
            exact P2.map_add ⟨x1.1, h1'⟩ ⟨x2.1, hx2⟩
          · have h2' : x2.1 ∈ P1.K := hle hx2
            rw [hDu_eq (x1 + x2) P1 h1 (P1.K.add_mem hx1 h2'),
              hDu_eq x1 P1 h1 hx1, hDu_eq x2 P1 h1 h2']
            exact P1.map_add ⟨x1.1, hx1⟩ ⟨x2.1, h2'⟩
        map_mul := fun x1 x2 => by
          rcases x1.2 with ⟨P1, h1, hx1⟩
          rcases x2.2 with ⟨P2, h2, hx2⟩
          rcases hdir P1 h1 P2 h2 with ⟨hle, _⟩ | ⟨hle, _⟩
          · have h1' : x1.1 ∈ P2.K := hle hx1
            rw [hDu_eq (x1 * x2) P2 h2 (P2.K.mul_mem h1' hx2),
              hDu_eq x1 P2 h2 h1', hDu_eq x2 P2 h2 hx2]
            exact P2.map_mul ⟨x1.1, h1'⟩ ⟨x2.1, hx2⟩
          · have h2' : x2.1 ∈ P1.K := hle hx2
            rw [hDu_eq (x1 * x2) P1 h1 (P1.K.mul_mem hx1 h2'),
              hDu_eq x1 P1 h1 hx1, hDu_eq x2 P1 h1 h2']
            exact P1.map_mul ⟨x1.1, hx1⟩ ⟨x2.1, h2'⟩
        has_C := fun c0 => ⟨y, hy, y.has_C c0⟩
        map_C := fun c0 => by
          rw [hDu_eq ⟨algebraMap ℂ PSFrac c0, ⟨y, hy, y.has_C c0⟩⟩ y hy (y.has_C c0)]
          exact y.map_C c0 }
    refine ⟨U, fun P hP => ⟨fun a ha => ⟨P, hP, ha⟩, fun a => hDu_eq ⟨a.1, ⟨P, hP, a.2⟩⟩ P hP a.2⟩⟩
  rcases hzorn0 with ⟨M, hPbaseM, hIsMax⟩
  have hmax : ∀ Q : PartialDeriv, M ≤ Q → Q = M := fun Q hMQ => le_antisymm (hIsMax hMQ) hMQ
  have hM_top : ∀ x : PSFrac, x ∈ M.K := by
    intro α
    by_contra hα
    have hext : ∃ Q : PartialDeriv, M ≤ Q ∧ α ∈ Q.K := by
      by_cases halg : ∃ p : Polynomial M.K, p ≠ 0 ∧ evalK p α = 0
      · rcases extendAlgebraic M α halg with ⟨Q, hMQ, hαQ⟩
        exact ⟨Q, hMQ, hαQ⟩
      · push Not at halg
        rcases extendTranscendental M α (fun p hp => by
          by_contra hne; exact halg p hne hp) with ⟨Q, hMQ, hαQ⟩
        exact ⟨Q, hMQ, hαQ⟩
    rcases hext with ⟨Q, hMQ, hαQ⟩
    have hQM := hmax Q hMQ
    subst hQM
    exact hα hαQ
  let D : PowerSeries ℂ → PSFrac := fun f => M.D ⟨psToFrac f, hM_top (psToFrac f)⟩
  rcases hPbaseM with ⟨hleM, heqM⟩
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    have h := M.map_add ⟨psToFrac f, hM_top _⟩ ⟨psToFrac g, hM_top _⟩
    have hadd : (⟨psToFrac (f + g), hM_top _⟩ : M.K) =
        ⟨psToFrac f, hM_top _⟩ + ⟨psToFrac g, hM_top _⟩ := by
      apply Subtype.ext; exact map_add psToFrac f g
    rw [show D (f + g) = M.D ⟨psToFrac (f + g), hM_top _⟩ from rfl, hadd, h]
  · intro f g
    have h := M.map_mul ⟨psToFrac f, hM_top _⟩ ⟨psToFrac g, hM_top _⟩
    have hmul : (⟨psToFrac (f * g), hM_top _⟩ : M.K) =
        ⟨psToFrac f, hM_top _⟩ * ⟨psToFrac g, hM_top _⟩ := by
      apply Subtype.ext; exact map_mul psToFrac f g
    rw [show D (f * g) = M.D ⟨psToFrac (f * g), hM_top _⟩ from rfl, hmul, h]
  · intro c f
    have hsm : psToFrac (c • f) = algebraMap ℂ PSFrac c * psToFrac f := by
      rw [Algebra.smul_def, map_mul]
      rfl
    have hmul : (⟨psToFrac (c • f), hM_top _⟩ : M.K) =
        ⟨algebraMap ℂ PSFrac c, M.has_C c⟩ * ⟨psToFrac f, hM_top _⟩ := by
      apply Subtype.ext; exact hsm
    have h := M.map_mul ⟨algebraMap ℂ PSFrac c, M.has_C c⟩ ⟨psToFrac f, hM_top _⟩
    rw [M.map_C, mul_zero, add_zero] at h
    rw [show D (c • f) = M.D ⟨psToFrac (c • f), hM_top _⟩ from rfl, hmul, h]
  · calc D PowerSeries.X = M.D ⟨psToFrac PowerSeries.X, hleM hXb⟩ := rfl
      _ = Pbase.D ⟨psToFrac PowerSeries.X, hXb⟩ := heqM ⟨psToFrac PowerSeries.X, hXb⟩
      _ = 0 := hDXb
  · calc D (PowerSeries.exp ℂ) = M.D ⟨psToFrac (PowerSeries.exp ℂ), hleM hEb⟩ := rfl
      _ = Pbase.D ⟨psToFrac (PowerSeries.exp ℂ), hEb⟩ := heqM ⟨psToFrac (PowerSeries.exp ℂ), hEb⟩
      _ = 1 := hDEb

private lemma exp_cycle_not_mem_range_b2 :
    ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] PowerSeries.exp ℂ -
      PowerSeries.exp ℂ ⊗ₜ[ℂ] PowerSeries.X) ∉
      LinearMap.range (hochschildB2 (PowerSeries ℂ)) := by
  rcases exists_discontinuous_derivation with ⟨D, hDadd, hDmul, hDsmul, hDX, hDE⟩
  let ψ : (PowerSeries ℂ ⊗[ℂ] PowerSeries ℂ) →ₗ[ℂ] PSFrac :=
    TensorProduct.lift
      { toFun := fun f =>
          { toFun := fun g => psToFrac f * D g
            map_add' := fun g1 g2 => by rw [hDadd, mul_add]
            map_smul' := fun c g => by
              simp only [RingHom.id_apply]
              rw [hDsmul, Algebra.smul_def]
              ring }
        map_add' := fun f1 f2 => by
          apply LinearMap.ext; intro g
          change psToFrac (f1 + f2) * D g = psToFrac f1 * D g + psToFrac f2 * D g
          rw [map_add, add_mul]
        map_smul' := fun c f => by
          apply LinearMap.ext; intro g
          change psToFrac (c • f) * D g = c • (psToFrac f * D g)
          rw [Algebra.smul_def, map_mul, Algebra.smul_def]
          have hc : psToFrac (algebraMap ℂ (PowerSeries ℂ) c) = algebraMap ℂ PSFrac c := rfl
          rw [hc]
          ring }
  have hψ_tmul : ∀ f g : PowerSeries ℂ, ψ (f ⊗ₜ[ℂ] g) = psToFrac f * D g := fun _ _ => rfl
  have hψ_b2 : ∀ w : (PowerSeries ℂ ⊗[ℂ] PowerSeries ℂ) ⊗[ℂ] PowerSeries ℂ,
      ψ (hochschildB2 (PowerSeries ℂ) w) = 0 := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul t h =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [hochschildB2_tmul, map_add, map_sub, hψ_tmul, hψ_tmul, hψ_tmul,
          map_mul, map_mul, hDmul]
        ring
      | add x y ihx ihy =>
        simp only [TensorProduct.add_tmul, map_add] at ihx ihy ⊢
        rw [ihx, ihy, add_zero]
    | add x y ihx ihy =>
      simp only [map_add] at ihx ihy ⊢
      rw [ihx, ihy, add_zero]
  rintro ⟨w, hw⟩
  have h0 : ψ ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] PowerSeries.exp ℂ -
      PowerSeries.exp ℂ ⊗ₜ[ℂ] PowerSeries.X) = 0 := by
    rw [← hw]
    exact hψ_b2 w
  rw [map_sub, hψ_tmul, hψ_tmul, map_one, hDE, hDX, one_mul, mul_zero, sub_zero] at h0
  exact one_ne_zero h0

end OMA.P_mo_327561

open OMA.S_mo_327561 OMA.P_mo_327561 in
theorem OMA.solution : type_of% @OMA.S_mo_327561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E F G _ _ _ _ _ _ LE LF LG B hB
    exact jointlyContinuous_imp_bounded LE LF LG B hB
  · intro E F G _ _ _ _ _ _ B
    exact ⟨jointlyContinuous_imp_bounded _ _ _ B, normed_bounded_imp_jointlyContinuous B⟩
  · intro E F G _ _ _ _ _ _ B
    exact fineBornology_all_bounded B
  · intro A _ _
    exact hochschild_b1_comp_b2 A
  · exact ⟨polyHKR_ker_eq_range_b2, polyHKR_surjective⟩
  · exact ⟨diagonal_not_mem_range_powerSeriesTensor,
      powerSeriesHKR_range_b2_le_ker,
      ⟨powerSeriesHKR_exp_cycle_eq_zero, exp_cycle_not_mem_range_b2⟩⟩
