/-
Copyright 2026 The Open Math Agents Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAStatements.S_mo_163375
import Mathlib.Analysis.Analytic.Constructions

/-!
# Proof of `mo-163375`

We construct an explicit analytic family of irreducible representations `σ : ℂ → (TrefoilGroup →* SL₂(ℂ))`
of the trefoil knot group `Γ = ⟨a, b | a² = b³⟩`:
- `σ t a = diag(i, -i)`,
- `σ t b = !![1/2 + (i/2) t, 1; (t² - 3)/4, 1/2 - (i/2) t]`.

For `ρ := σ 0` and radius `r = 1`:
1. `ρ` is non-abelian, `σ 0 = ρ`, every `σ t` (`‖t‖ < 1`) is irreducible, every character
   coordinate `t ↦ tr(σ t g)` is entire analytic on `ℂ`, and `tr(σ t (ab)) = -t` is non-constant.
2. Suppose `u : ℕ → Γ → M₂(ℂ)` is a sequence of 1-cocycles `u n ∈ Z¹(Γ, Ad_ρ)` such that
   `ρ_t(g) = exp(∑' n, t^(n+1) • u n g) * ρ(g)` converges on `B(0, ε)`, defines a homomorphism,
   and lifts `χ_t = charOf (σ t)`.
3. Using the `O(‖t‖³)` Taylor expansion of `exp(∑' n, t^(n+1) • u n g)` under the `ℓ∞` operator
   norm on `M₂(ℂ)`:
   - Comparing the `t¹` term of `tr(ρ_t(ab)) = -t` gives `tr(u 0 (ab) * ρ(ab)) = -1`.
   - Comparing the `t²` term of `ρ_t(g₁ g₂) = ρ_t(g₁) ρ_t(g₂)` and cancelling `u 1 ∈ Z¹(Γ, Ad_ρ)`
     gives the commutator identity `[u 0 g₁, Ad_{ρ(g₁)}(u 0 g₂)] = 0` for all `g₁, g₂ ∈ Γ`.
4. Evaluating `u 0 (a²) = u 0 (b³)` and the commutator identity on `(b, b)`, `(a, b)`, `(a, ba)`,
   and `(b, ab)` forces `tr(u 0 (ab) * ρ(ab)) = 0`, contradicting `-1 = 0`.
-/

namespace OMA.P_mo_163375

open OMA.S_mo_163375

/-! ### Section 1: Explicit analytic family of irreducible representations of `TrefoilGroup` -/

private def genA : TrefoilGroup := PresentedGroup.of true
private def genB : TrefoilGroup := PresentedGroup.of false

private lemma genA_sq_eq_genB_cube : genA ^ (2 : ℕ) = genB ^ (3 : ℕ) := by
  have hrel : PresentedGroup.mk ({trefoilRel} : Set (FreeGroup Bool)) trefoilRel = 1 :=
    (QuotientGroup.eq_one_iff trefoilRel).2
      (Subgroup.subset_normalClosure (Set.mem_singleton trefoilRel))
  have h : genA ^ (2 : ℕ) * (genB ^ (3 : ℕ))⁻¹ = 1 := by
    change PresentedGroup.mk ({trefoilRel} : Set (FreeGroup Bool)) (FreeGroup.of true) ^ (2 : ℕ) *
      (PresentedGroup.mk ({trefoilRel} : Set (FreeGroup Bool)) (FreeGroup.of false) ^ (3 : ℕ))⁻¹ = 1
    rw [← map_pow, ← map_pow, ← map_inv, ← map_mul]
    exact hrel
  exact mul_inv_eq_one.mp h

private noncomputable def matA : SL2C :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    simp [Matrix.det_fin_two]⟩

private noncomputable def matB (t : ℂ) : SL2C :=
  ⟨!![(1 : ℂ) / 2 + Complex.I / 2 * t, 1; (t ^ 2 - 3) / 4, (1 : ℂ) / 2 - Complex.I / 2 * t], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(t ^ 2 / 4) * hI⟩

private lemma matA_sq_mul_matB_cube_inv (t : ℂ) :
    matA ^ (2 : ℕ) * (matB t ^ (3 : ℕ))⁻¹ = 1 := by
  rw [mul_inv_eq_one]
  apply Subtype.ext
  have h2 : (matA ^ (2 : ℕ)).1 = matA.1 * matA.1 := by
    rw [sq]
    exact Matrix.SpecialLinearGroup.coe_mul matA matA
  have h3 : (matB t ^ (3 : ℕ)).1 = (matB t).1 * (matB t).1 * (matB t).1 := by
    rw [pow_succ, pow_succ, pow_one]
    calc ((matB t * matB t) * matB t).1 = (matB t * matB t).1 * (matB t).1 :=
          Matrix.SpecialLinearGroup.coe_mul _ _
      _ = (matB t).1 * (matB t).1 * (matB t).1 := by
          rw [Matrix.SpecialLinearGroup.coe_mul]
  rw [h2, h3]
  ext i j
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI]; ring
  dsimp only [matA, matB]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -((3 / 8 : ℂ) * t ^ 2) * hI - (t ^ 3 / 8) * hI3 +
      (t ^ 3 / 8 + 3 * t / 8) * (hI * Complex.I - hI3)
  · linear_combination -(t ^ 2 / 4 : ℂ) * hI
  · linear_combination -((t ^ 4 - 3 * t ^ 2) / 16 : ℂ) * hI
  · linear_combination -((3 / 8 : ℂ) * t ^ 2) * hI + (t ^ 3 / 8) * hI3 -
      (t ^ 3 / 8 + 3 * t / 8) * (hI * Complex.I - hI3)

private noncomputable def sigma (t : ℂ) : TrefoilGroup →* SL2C :=
  PresentedGroup.toGroup (f := fun b : Bool => if b then matA else matB t) <| by
    intro r hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    simpa [trefoilRel] using matA_sq_mul_matB_cube_inv t

private lemma sigma_genA (t : ℂ) : sigma t genA = matA := by
  simp [sigma, genA]

private lemma sigma_genB (t : ℂ) : sigma t genB = matB t := by
  simp [sigma, genB]

private noncomputable def rho : TrefoilGroup →* SL2C := sigma 0

private lemma rho_isNonAbelian : IsNonAbelian rho := by
  refine ⟨genA, genB, ?_⟩
  intro h
  have hmat : ((rho genA * rho genB : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((rho genB * rho genA : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) := congrArg Subtype.val h
  simp only [Matrix.SpecialLinearGroup.coe_mul, rho, sigma_genA, sigma_genB] at hmat
  have h01 := congr_fun (congr_fun hmat 0) 1
  simp only [matA, matB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h01
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
  rcases mul_eq_zero.mp h2I with h2 | hI
  · norm_num at h2
  · exact Complex.I_ne_zero hI

private lemma sigma_isIrreducible {t : ℂ} (ht : ‖t‖ < 1) : IsIrreducible (sigma t) := by
  intro v hv
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact h1
    refine ⟨genB, fun c hc => ?_⟩
    have h0 := congr_fun hc 0
    simp only [sigma_genB, matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, hv0, mul_zero, zero_add, one_mul, Fin.isValue] at h0
    exact hv1 h0
  · by_cases hv1 : v 1 = 0
    · refine ⟨genB, fun c hc => ?_⟩
      have h1 := congr_fun hc 1
      simp only [sigma_genB, matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero, Fin.isValue] at h1
      have hfac : (t ^ 2 - 3) / 4 = 0 := by
        rcases mul_eq_zero.mp h1 with hf | hv0'
        · exact hf
        · exact (hv0 hv0').elim
      have ht2 : t ^ 2 = 3 := by
        have h' : t ^ 2 - 3 = 0 := by linear_combination 4 * hfac
        linear_combination h'
      have hn : ‖t‖ ^ 2 = 3 := by
        calc ‖t‖ ^ 2 = ‖t ^ 2‖ := (norm_pow t 2).symm
          _ = ‖(3 : ℂ)‖ := by rw [ht2]
          _ = 3 := by norm_num
      have hlt : ‖t‖ ^ 2 < 1 := by nlinarith only [ht, norm_nonneg t]
      linarith only [hn, hlt]
    · refine ⟨genA, fun c hc => ?_⟩
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      simp only [sigma_genA, matA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, zero_add, Fin.isValue] at h0 h1
      have hc0 : c = Complex.I := by
        have : (Complex.I - c) * v 0 = 0 := by linear_combination h0
        rcases mul_eq_zero.mp this with h | h
        · linear_combination -h
        · exact (hv0 h).elim
      have hc1 : c = -Complex.I := by
        have : (-Complex.I - c) * v 1 = 0 := by linear_combination h1
        rcases mul_eq_zero.mp this with h | h
        · linear_combination -h
        · exact (hv1 h).elim
      have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hc1 - hc0
      rcases mul_eq_zero.mp h2I with h2 | hI
      · norm_num at h2
      · exact Complex.I_ne_zero hI

private lemma charOf_sigma_genAB (t : ℂ) : charOf (sigma t) (genA * genB) = -t := by
  have hmul : ((sigma t (genA * genB) : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) =
      (matA : Matrix (Fin 2) (Fin 2) ℂ) * (matB t : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [map_mul, sigma_genA, sigma_genB, Matrix.SpecialLinearGroup.coe_mul]
  change ((sigma t (genA * genB) : SL2C) : Matrix (Fin 2) (Fin 2) ℂ).trace = -t
  rw [hmul]
  simp only [matA, matB, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination t * hI

private lemma sl2c_inv_apply (M : SL2C) (i j : Fin 2) :
    (M⁻¹).1 i j =
      if i = 0 then (if j = 0 then M.1 1 1 else -M.1 0 1)
      else (if j = 0 then -M.1 1 0 else M.1 0 0) := by
  have hinv : (M⁻¹).1 = Matrix.adjugate M.1 := Matrix.SpecialLinearGroup.coe_inv M
  rw [hinv]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private lemma sigma_gen_analyticOnNhd (b : Bool) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun t : ℂ => (sigma t (PresentedGroup.of b)).1 i j) Set.univ := by
  cases b
  · change AnalyticOnNhd ℂ (fun t : ℂ => (sigma t genB).1 i j) Set.univ
    simp only [sigma_genB, matB]
    fin_cases i <;> fin_cases j
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact analyticOnNhd_const
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact ((analyticOnNhd_id.pow 2).sub analyticOnNhd_const).div analyticOnNhd_const
        (fun _ _ => by norm_num)
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  · change AnalyticOnNhd ℂ (fun t : ℂ => (sigma t genA).1 i j) Set.univ
    simp only [sigma_genA, matA]
    exact analyticOnNhd_const

private lemma sigma_entry_analyticOnNhd (g : TrefoilGroup) :
    ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun t : ℂ => (sigma t g).1 i j) Set.univ := by
  refine QuotientGroup.induction_on g fun w => ?_
  change ∀ i j : Fin 2,
    AnalyticOnNhd ℂ (fun t : ℂ => (sigma t (PresentedGroup.mk _ w)).1 i j) Set.univ
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro i j
    simp only [map_one]
    exact analyticOnNhd_const
  | of b =>
    intro i j
    exact sigma_gen_analyticOnNhd b i j
  | inv_of b =>
    intro i j
    have hEq : (fun t : ℂ => (sigma t (PresentedGroup.mk _ (FreeGroup.of b)⁻¹)).1 i j) =
        fun t : ℂ => ((sigma t (PresentedGroup.of b))⁻¹).1 i j := by
      ext t
      rw [map_inv, map_inv]
      rfl
    rw [hEq]
    simp_rw [sl2c_inv_apply]
    fin_cases i <;> fin_cases j
    · exact sigma_gen_analyticOnNhd b 1 1
    · exact (sigma_gen_analyticOnNhd b 0 1).neg
    · exact (sigma_gen_analyticOnNhd b 1 0).neg
    · exact sigma_gen_analyticOnNhd b 0 0
  | mul w₁ w₂ ih₁ ih₂ =>
    intro i j
    have hEq : (fun t : ℂ => (sigma t (PresentedGroup.mk _ (w₁ * w₂))).1 i j) =
        fun t : ℂ => ∑ k : Fin 2,
          (sigma t (PresentedGroup.mk _ w₁)).1 i k *
            (sigma t (PresentedGroup.mk _ w₂)).1 k j := by
      ext t
      rw [map_mul, map_mul]
      exact congr_fun (congr_fun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j
    rw [hEq]
    simp only [Fin.sum_univ_two]
    exact ((ih₁ i 0).mul (ih₂ 0 j)).add ((ih₁ i 1).mul (ih₂ 1 j))

private lemma charOf_sigma_analyticOnNhd (g : TrefoilGroup) :
    AnalyticOnNhd ℂ (fun t : ℂ => charOf (sigma t) g) (Metric.ball 0 1) := by
  have huniv : AnalyticOnNhd ℂ (fun t : ℂ => charOf (sigma t) g) Set.univ := by
    have hEq : (fun t : ℂ => charOf (sigma t) g) =
        fun t : ℂ => (sigma t g).1 0 0 + (sigma t g).1 1 1 := by
      ext t
      simp [charOf, Matrix.trace, Fin.sum_univ_two]
    rw [hEq]
    exact (sigma_entry_analyticOnNhd g 0 0).add (sigma_entry_analyticOnNhd g 1 1)
  exact huniv.mono (Set.subset_univ _)

/-! ### Section 2: `O(‖t‖³)` Taylor expansion of `exp(∑' n, t^(n+1) • u n g)` -/

section TaylorBounds

noncomputable local instance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra

private abbrev M2C : Type := Matrix (Fin 2) (Fin 2) ℂ

private lemma norm_exp_sub_quad_le (X : M2C) (hX : ‖X‖ ≤ (1 : ℝ) / 2) :
    ‖NormedSpace.exp X - (1 + X + ((2 : ℂ)⁻¹ • X ^ 2))‖ ≤ 2 * ‖X‖ ^ 3 := by
  have hexp : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • X ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • X ^ n)) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) X
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have hhead : (∑ i ∈ Finset.range 3, ((i.factorial : ℂ)⁻¹ • X ^ i)) =
      1 + X + ((2 : ℂ)⁻¹ • X ^ 2) := by
    simp [Finset.sum_range_succ, Nat.factorial, add_assoc]
  rw [hexp, ← hsplit, hhead, add_sub_cancel_left]
  have hbound : ∀ n : ℕ, ‖(((n + 3).factorial : ℂ)⁻¹ • X ^ (n + 3))‖ ≤
      ‖X‖ ^ 3 * ((1 : ℝ) / 2) ^ n := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac1 : (1 : ℝ) ≤ ((n + 3).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + 3))
    have hinv_le : (((n + 3).factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hfac1
    have hpow : ‖X ^ (n + 3)‖ ≤ ‖X‖ ^ (n + 3) := norm_pow_le' X (by omega)
    calc (((n + 3).factorial : ℝ)⁻¹) * ‖X ^ (n + 3)‖
        ≤ 1 * ‖X‖ ^ (n + 3) := mul_le_mul hinv_le hpow (norm_nonneg _) zero_le_one
      _ = ‖X‖ ^ 3 * ‖X‖ ^ n := by rw [one_mul, pow_add, mul_comm]
      _ ≤ ‖X‖ ^ 3 * ((1 : ℝ) / 2) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hX n) (by positivity)
  have hgeom : HasSum (fun n : ℕ => ‖X‖ ^ 3 * ((1 : ℝ) / 2) ^ n) (2 * ‖X‖ ^ 3) := by
    have hg : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := by
      simpa [one_div] using hasSum_geometric_two
    simpa [mul_comm] using hg.mul_left (‖X‖ ^ 3)
  have hnorm_sum : Summable (fun n : ℕ => ‖(((n + 3).factorial : ℂ)⁻¹ • X ^ (n + 3))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom.summable
  calc ‖∑' n : ℕ, (((n + 3).factorial : ℂ)⁻¹ • X ^ (n + 3))‖
      ≤ ∑' n : ℕ, ‖(((n + 3).factorial : ℂ)⁻¹ • X ^ (n + 3))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (‖X‖ ^ 3 * ((1 : ℝ) / 2) ^ n) :=
        Summable.tsum_le_tsum hbound hnorm_sum hgeom.summable
    _ = 2 * ‖X‖ ^ 3 := hgeom.tsum_eq

private lemma power_series_tail_bound (a : ℕ → M2C) {ε : ℝ} (hε : 0 < ε)
    (hsumm : ∀ t : ℂ, ‖t‖ < ε → Summable (fun n : ℕ => (t ^ (n + 1)) • a n)) :
    ∃ (C : ℝ) (δ : ℝ), 0 ≤ C ∧ 0 < δ ∧ δ ≤ ε ∧
      ∀ t : ℂ, ‖t‖ < δ →
        ‖(∑' n : ℕ, (t ^ (n + 1)) • a n) - (t • a 0 + t ^ 2 • a 1)‖ ≤ C * ‖t‖ ^ 3 := by
  have hr₀ : 0 < ε / 2 := half_pos hε
  have hr₀_lt : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₀.le]
    linarith only [hε]
  have hs0 : Summable (fun n : ℕ => (((ε / 2 : ℝ) : ℂ) ^ (n + 1)) • a n) := hsumm _ hr₀_lt
  have htend : Filter.Tendsto (fun n : ℕ => ‖(((ε / 2 : ℝ) : ℂ) ^ (n + 1)) • a n‖)
      Filter.atTop (nhds 0) := by
    simpa [norm_zero] using hs0.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  have hb_bound : ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n) → (∀ n ≥ N, b n < 1) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, b n ≤ M := by
    intro b hb_nn hb_lt
    refine ⟨1 + ∑ i ∈ Finset.range N, b i,
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hb_nn i), fun n => ?_⟩
    by_cases hn : n < N
    · have hle : b n ≤ ∑ i ∈ Finset.range N, b i :=
        Finset.single_le_sum (fun i _ => hb_nn i) (Finset.mem_range.mpr hn)
      linarith only [hle]
    · have hlt : b n < 1 := hb_lt n (Nat.le_of_not_lt hn)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, b i := Finset.sum_nonneg fun i _ => hb_nn i
      linarith only [hlt, hsum_nn]
  obtain ⟨M, hM_nonneg, hM⟩ := hb_bound (fun n => (ε / 2) ^ (n + 1) * ‖a n‖)
    (fun n => by positivity) (fun n hn => by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      have hnorm_eq : (ε / 2) ^ (n + 1) * ‖a n‖ = ‖(((ε / 2 : ℝ) : ℂ) ^ (n + 1)) • a n‖ := by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      rwa [hnorm_eq])
  refine ⟨2 * M / (ε / 2) ^ 3, (ε / 2) / 2, by positivity, by positivity, by linarith only [hε],
    fun t ht => ?_⟩
  have ht_lt_ε : ‖t‖ < ε := by linarith only [ht, hε]
  have hst : Summable (fun n : ℕ => (t ^ (n + 1)) • a n) := hsumm t ht_lt_ε
  have hsplit := hst.sum_add_tsum_nat_add 2
  have hhead : (∑ i ∈ Finset.range 2, (t ^ (i + 1)) • a i) = t • a 0 + t ^ 2 • a 1 := by
    simp [Finset.sum_range_succ]
  rw [← hsplit, hhead, add_sub_cancel_left]
  have hratio : ‖t‖ / (ε / 2) ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ hr₀]
    linarith only [ht]
  have hterm : ∀ n : ℕ, ‖(t ^ (n + 2 + 1)) • a (n + 2)‖ ≤
      (M / (ε / 2) ^ 3 * ‖t‖ ^ 3) * ((1 : ℝ) / 2) ^ n := by
    intro n
    rw [norm_smul, norm_pow]
    have hMn := hM (n + 2)
    have hrpow : 0 < (ε / 2) ^ (n + 2 + 1) := pow_pos hr₀ (n + 2 + 1)
    have han : ‖a (n + 2)‖ ≤ M / (ε / 2) ^ (n + 2 + 1) := (le_div_iff₀' hrpow).mpr hMn
    calc ‖t‖ ^ (n + 2 + 1) * ‖a (n + 2)‖
        ≤ ‖t‖ ^ (n + 2 + 1) * (M / (ε / 2) ^ (n + 2 + 1)) :=
          mul_le_mul_of_nonneg_left han (by positivity)
      _ = (M / (ε / 2) ^ 3 * ‖t‖ ^ 3) * (‖t‖ / (ε / 2)) ^ n := by
          have hpow1 : ‖t‖ ^ (n + 2 + 1) = ‖t‖ ^ 3 * ‖t‖ ^ n := by ring
          have hpow2 : (ε / 2) ^ (n + 2 + 1) = (ε / 2) ^ 3 * (ε / 2) ^ n := by ring
          rw [hpow1, hpow2, div_pow, div_mul_eq_div_div]
          have h12 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
          ring_nf
          rw [h12]
      _ ≤ (M / (ε / 2) ^ 3 * ‖t‖ ^ 3) * ((1 : ℝ) / 2) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio n) (by positivity)
  have hgeom : HasSum (fun n : ℕ => (M / (ε / 2) ^ 3 * ‖t‖ ^ 3) * ((1 : ℝ) / 2) ^ n)
      (2 * M / (ε / 2) ^ 3 * ‖t‖ ^ 3) := by
    have hg : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := by
      simpa [one_div] using hasSum_geometric_two
    have hmul := hg.mul_left (M / (ε / 2) ^ 3 * ‖t‖ ^ 3)
    have hval : M / (ε / 2) ^ 3 * ‖t‖ ^ 3 * 2 = 2 * M / (ε / 2) ^ 3 * ‖t‖ ^ 3 := by ring
    rwa [hval] at hmul
  have hnorm_sum : Summable (fun n : ℕ => ‖(t ^ (n + 2 + 1)) • a (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
  calc ‖∑' n : ℕ, (t ^ (n + 2 + 1)) • a (n + 2)‖
      ≤ ∑' n : ℕ, ‖(t ^ (n + 2 + 1)) • a (n + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (M / (ε / 2) ^ 3 * ‖t‖ ^ 3) * ((1 : ℝ) / 2) ^ n :=
        Summable.tsum_le_tsum hterm hnorm_sum hgeom.summable
    _ = 2 * M / (ε / 2) ^ 3 * ‖t‖ ^ 3 := hgeom.tsum_eq

private lemma exp_power_series_taylor (a : ℕ → M2C) {ε : ℝ} (hε : 0 < ε)
    (hsumm : ∀ t : ℂ, ‖t‖ < ε → Summable (fun n : ℕ => (t ^ (n + 1)) • a n)) :
    ∃ (C : ℝ) (δ : ℝ), 0 ≤ C ∧ 0 < δ ∧ δ ≤ ε ∧
      ∀ t : ℂ, ‖t‖ < δ →
        ‖NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • a n) -
          (1 + t • a 0 + t ^ 2 • (a 1 + (2 : ℂ)⁻¹ • a 0 ^ 2))‖ ≤ C * ‖t‖ ^ 3 := by
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hδ₀ε, htail⟩ := power_series_tail_bound a hε hsumm
  have hB : 0 ≤ ‖a 0‖ + ‖a 1‖ + C₀ := by positivity
  let B : ℝ := ‖a 0‖ + ‖a 1‖ + C₀
  have hBdef : B = ‖a 0‖ + ‖a 1‖ + C₀ := rfl
  let δ : ℝ := min (min δ₀ 1) (1 / (2 * (B + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ zero_lt_one) (by positivity)
  have hδε : δ ≤ ε := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hδ₀ε
  let K : ℝ := 2 * B ^ 3 + C₀ + (‖a 0‖ * (‖a 1‖ + C₀) + (‖a 1‖ + C₀) ^ 2 / 2)
  refine ⟨K, δ, by positivity, hδ, hδε, fun t ht => ?_⟩
  have htδ₀ : ‖t‖ < δ₀ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht1 : ‖t‖ ≤ 1 := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _)))
  have htB : ‖t‖ ≤ 1 / (2 * (B + 1)) := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
  have htnn : 0 ≤ ‖t‖ := norm_nonneg t
  have ht21 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith only [htnn, ht1]
  have ht32 : ‖t‖ ^ 3 ≤ ‖t‖ ^ 2 := by nlinarith only [htnn, ht1]
  have ht43 : ‖t‖ ^ 4 ≤ ‖t‖ ^ 3 := by nlinarith only [htnn, ht1, ht21]
  have hR : ‖(∑' n : ℕ, (t ^ (n + 1)) • a n) - (t • a 0 + t ^ 2 • a 1)‖ ≤ C₀ * ‖t‖ ^ 3 :=
    htail t htδ₀
  generalize hS_def : (∑' n : ℕ, (t ^ (n + 1)) • a n) = S at hR ⊢
  let R : M2C := S - (t • a 0 + t ^ 2 • a 1)
  have hS_eq : S = t • a 0 + (t ^ 2 • a 1 + R) := by simp only [R]; abel
  let W : M2C := t ^ 2 • a 1 + R
  have hW : ‖W‖ ≤ (‖a 1‖ + C₀) * ‖t‖ ^ 2 := by
    have htri : ‖W‖ ≤ ‖t ^ 2 • a 1‖ + ‖R‖ := norm_add_le _ _
    have hsm : ‖t ^ 2 • a 1‖ = ‖t‖ ^ 2 * ‖a 1‖ := by rw [norm_smul, norm_pow]
    nlinarith only [htri, hsm, hR, ht32, hC₀]
  have hS_le : ‖S‖ ≤ B * ‖t‖ := by
    have htri : ‖S‖ ≤ ‖t • a 0‖ + ‖W‖ := by
      rw [hS_eq]; exact norm_add_le _ _
    have hsm : ‖t • a 0‖ = ‖t‖ * ‖a 0‖ := norm_smul _ _
    have hna1 : 0 ≤ ‖a 1‖ := norm_nonneg _
    nlinarith only [htri, hsm, hW, ht21, hBdef, hna1, hC₀]
  have hS_half : ‖S‖ ≤ (1 : ℝ) / 2 := by
    have hmul : B * ‖t‖ ≤ B * (1 / (2 * (B + 1))) := mul_le_mul_of_nonneg_left htB hB
    have hfrac : B * (1 / (2 * (B + 1))) ≤ (1 : ℝ) / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith only [hB]) (by norm_num)]
      linarith only [hB]
    linarith only [hS_le, hmul, hfrac]
  have hexp_b := norm_exp_sub_quad_le S hS_half
  have hS2 : S ^ 2 - (t ^ 2 • a 0 ^ 2) =
      (t • a 0) * W + W * (t • a 0) + W ^ 2 := by
    have hsq : (t • a 0) ^ 2 = t ^ 2 • a 0 ^ 2 := by
      rw [sq, smul_mul_smul_comm, ← sq, ← sq]
    have hS_eq' : S = t • a 0 + W := hS_eq
    have hexpand : ∀ X Y : M2C, (X + Y) ^ 2 = X ^ 2 + X * Y + Y * X + Y ^ 2 := fun X Y => by
      rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq]
      abel
    rw [hS_eq', hexpand (t • a 0) W, hsq]
    abel
  have hS2_norm : ‖(2 : ℂ)⁻¹ • (S ^ 2 - t ^ 2 • a 0 ^ 2)‖ ≤
      (‖a 0‖ * (‖a 1‖ + C₀) + (‖a 1‖ + C₀) ^ 2 / 2) * ‖t‖ ^ 3 := by
    rw [hS2, norm_smul, norm_inv, Complex.norm_ofNat]
    have h1 : ‖(t • a 0) * W‖ ≤ ‖a 0‖ * (‖a 1‖ + C₀) * ‖t‖ ^ 3 := by
      calc ‖(t • a 0) * W‖ ≤ ‖t • a 0‖ * ‖W‖ := norm_mul_le _ _
        _ = (‖t‖ * ‖a 0‖) * ‖W‖ := by rw [norm_smul]
        _ ≤ (‖t‖ * ‖a 0‖) * ((‖a 1‖ + C₀) * ‖t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hW (by positivity)
        _ = ‖a 0‖ * (‖a 1‖ + C₀) * ‖t‖ ^ 3 := by ring
    have h2 : ‖W * (t • a 0)‖ ≤ ‖a 0‖ * (‖a 1‖ + C₀) * ‖t‖ ^ 3 := by
      calc ‖W * (t • a 0)‖ ≤ ‖W‖ * ‖t • a 0‖ := norm_mul_le _ _
        _ = ‖W‖ * (‖t‖ * ‖a 0‖) := by rw [norm_smul]
        _ ≤ ((‖a 1‖ + C₀) * ‖t‖ ^ 2) * (‖t‖ * ‖a 0‖) :=
            mul_le_mul_of_nonneg_right hW (by positivity)
        _ = ‖a 0‖ * (‖a 1‖ + C₀) * ‖t‖ ^ 3 := by ring
    have h3 : ‖W ^ 2‖ ≤ (‖a 1‖ + C₀) ^ 2 * ‖t‖ ^ 3 := by
      have hsqnn : 0 ≤ (‖a 1‖ + C₀) ^ 2 := sq_nonneg _
      calc ‖W ^ 2‖ ≤ ‖W‖ ^ 2 := norm_pow_le' W (by norm_num)
        _ ≤ ((‖a 1‖ + C₀) * ‖t‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
        _ = (‖a 1‖ + C₀) ^ 2 * ‖t‖ ^ 4 := by ring
        _ ≤ (‖a 1‖ + C₀) ^ 2 * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_left ht43 hsqnn
    have htri : ‖(t • a 0) * W + W * (t • a 0) + W ^ 2‖ ≤
        (2 * (‖a 0‖ * (‖a 1‖ + C₀)) + (‖a 1‖ + C₀) ^ 2) * ‖t‖ ^ 3 := by
      have ht12 := norm_add_le ((t • a 0) * W + W * (t • a 0)) (W ^ 2)
      have ht1' := norm_add_le ((t • a 0) * W) (W * (t • a 0))
      linarith only [ht12, ht1', h1, h2, h3]
    have hmul : (2 : ℝ)⁻¹ * ‖(t • a 0) * W + W * (t • a 0) + W ^ 2‖ ≤
        (2 : ℝ)⁻¹ * ((2 * (‖a 0‖ * (‖a 1‖ + C₀)) + (‖a 1‖ + C₀) ^ 2) * ‖t‖ ^ 3) :=
      mul_le_mul_of_nonneg_left htri (by norm_num)
    linarith only [hmul]
  have hdecomp : NormedSpace.exp S - (1 + t • a 0 + t ^ 2 • (a 1 + (2 : ℂ)⁻¹ • a 0 ^ 2)) =
      (NormedSpace.exp S - (1 + S + (2 : ℂ)⁻¹ • S ^ 2)) +
      R + (2 : ℂ)⁻¹ • (S ^ 2 - t ^ 2 • a 0 ^ 2) := by
    simp only [R, smul_add, smul_sub, smul_smul, mul_comm (t ^ 2) (2 : ℂ)⁻¹]
    abel
  rw [hdecomp]
  have htri1 := norm_add_le
    ((NormedSpace.exp S - (1 + S + (2 : ℂ)⁻¹ • S ^ 2)) + R)
    ((2 : ℂ)⁻¹ • (S ^ 2 - t ^ 2 • a 0 ^ 2))
  have htri2 := norm_add_le (NormedSpace.exp S - (1 + S + (2 : ℂ)⁻¹ • S ^ 2)) R
  have hexp_t : 2 * ‖S‖ ^ 3 ≤ 2 * B ^ 3 * ‖t‖ ^ 3 := by
    have : ‖S‖ ^ 3 ≤ (B * ‖t‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg S) hS_le 3
    have hmul3 : (B * ‖t‖) ^ 3 = B ^ 3 * ‖t‖ ^ 3 := by ring
    linarith only [this, hmul3]
  have hKdef : K = 2 * B ^ 3 + C₀ + (‖a 0‖ * (‖a 1‖ + C₀) + (‖a 1‖ + C₀) ^ 2 / 2) := rfl
  have hKmul : K * ‖t‖ ^ 3 = 2 * B ^ 3 * ‖t‖ ^ 3 + C₀ * ‖t‖ ^ 3 +
      (‖a 0‖ * (‖a 1‖ + C₀) + (‖a 1‖ + C₀) ^ 2 / 2) * ‖t‖ ^ 3 := by rw [hKdef]; ring
  linarith only [htri1, htri2, hexp_b, hexp_t, hR, hS2_norm, hKmul]

private lemma eq_zero_of_norm_mul_le_sq {E : Type*} [NormedAddCommGroup E] {v : E} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ s : ℝ, 0 < s → s < δ → ‖v‖ * s ≤ C * s ^ 2) : v = 0 := by
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let s : ℝ := min (δ / 2) (‖v‖ / (2 * (C + 1)))
  have hs_pos : 0 < s := lt_min (by linarith only [hδ]) (by positivity)
  have hs_lt : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ])
  have hle := h s hs_pos hs_lt
  have hle' : ‖v‖ ≤ C * s := by nlinarith only [hle, hs_pos]
  have hs_le : s ≤ ‖v‖ / (2 * (C + 1)) := min_le_right _ _
  have hCs : C * s ≤ C * (‖v‖ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs_le hC
  have hlt : C * (‖v‖ / (2 * (C + 1))) < ‖v‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hC])]
    nlinarith only [hC, hvpos]
  linarith only [hle', hCs, hlt]

private lemma eq_zero_of_norm_mul_sq_le_cube {E : Type*} [NormedAddCommGroup E] {v : E} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ s : ℝ, 0 < s → s < δ → ‖v‖ * s ^ 2 ≤ C * s ^ 3) : v = 0 := by
  refine eq_zero_of_norm_mul_le_sq hC hδ fun s hs_pos hs_lt => ?_
  have hle := h s hs_pos hs_lt
  nlinarith only [hle, hs_pos]

private lemma trace_lin_coeff_eq_neg_one
    (u : ℕ → TrefoilGroup → M2C) {ε : ℝ} (hε : 0 < ε)
    (hsumm : ∀ g : TrefoilGroup, ∀ t : ℂ, ‖t‖ < ε →
      Summable (fun n : ℕ => (t ^ (n + 1)) • u n g))
    (htr : ∀ t : ℂ, ‖t‖ < ε → ∀ g : TrefoilGroup,
      (expLift u rho t g).trace = charOf (sigma t) g) :
    (u 0 (genA * genB) * (rho (genA * genB)).1).trace = -1 := by
  let g : TrefoilGroup := genA * genB
  let R : M2C := (rho g).1
  obtain ⟨C, δ, hC, hδ, hδε, htay⟩ := exp_power_series_taylor (fun n => u n g) hε (hsumm g)
  let A₀ : M2C := u 0 g
  let A₁ : M2C := u 1 g + (2 : ℂ)⁻¹ • A₀ ^ 2
  have htr0 : R.trace = 0 := by
    have h0 := charOf_sigma_genAB 0
    simpa [g, R, rho, charOf] using h0
  let v : ℂ := (A₀ * R).trace + 1
  have hv0 : v = 0 := by
    refine eq_zero_of_norm_mul_le_sq
      (C := (2 : ℝ) * (‖A₁‖ + C) * ‖R‖) (δ := min δ 1) (by positivity)
      (lt_min hδ zero_lt_one) fun s hs_pos hs_lt => ?_
    have hsδ : ‖(s : ℂ)‖ < δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact lt_of_lt_of_le hs_lt (min_le_left _ _)
    have hs1 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hs_lt (min_le_right _ _))
    have hsε : ‖(s : ℂ)‖ < ε := lt_of_lt_of_le hsδ hδε
    have heq : (expLift u rho (s : ℂ) g).trace = -(s : ℂ) := by
      rw [htr (s : ℂ) hsε g, charOf_sigma_genAB]
    let E : M2C := NormedSpace.exp (∑' n : ℕ, ((s : ℂ) ^ (n + 1)) • u n g) -
      (1 + (s : ℂ) • A₀ + (s : ℂ) ^ 2 • A₁)
    have hE : ‖E‖ ≤ C * s ^ 3 := by
      have h := htay (s : ℂ) hsδ
      simpa [E, A₀, A₁, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using h
    have hexp_eq : NormedSpace.exp (∑' n : ℕ, ((s : ℂ) ^ (n + 1)) • u n g) =
        (1 + (s : ℂ) • A₀) + ((s : ℂ) ^ 2 • A₁ + E) := by
      simp only [E]; abel
    have htr_id : v * (s : ℂ) = -(((s : ℂ) ^ 2 • A₁ + E) * R).trace := by
      have h1 : (expLift u rho (s : ℂ) g).trace =
          R.trace + (s : ℂ) * (A₀ * R).trace + (((s : ℂ) ^ 2 • A₁ + E) * R).trace := by
        show (NormedSpace.exp (∑' n : ℕ, ((s : ℂ) ^ (n + 1)) • u n g) * R).trace = _
        rw [hexp_eq, add_mul, add_mul, one_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul]
      rw [heq, htr0, zero_add] at h1
      show ((A₀ * R).trace + 1) * (s : ℂ) = _
      linear_combination -h1
    have hentry : ∀ (X : M2C) (i j : Fin 2), ‖X i j‖ ≤ ‖X‖ := by
      intro X i j
      rw [Matrix.linfty_opNorm_def]
      have h1 : ‖X i j‖₊ ≤ ∑ k : Fin 2, ‖X i k‖₊ :=
        Finset.single_le_sum (f := fun k : Fin 2 => ‖X i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
      have h2 : (∑ k : Fin 2, ‖X i k‖₊) ≤
          (Finset.univ : Finset (Fin 2)).sup (fun r => ∑ k : Fin 2, ‖X r k‖₊) :=
        Finset.le_sup (f := fun r => ∑ k : Fin 2, ‖X r k‖₊) (Finset.mem_univ i)
      exact_mod_cast le_trans h1 h2
    have htr_norm : ∀ X : M2C, ‖X.trace‖ ≤ 2 * ‖X‖ := by
      intro X
      have h00 := hentry X 0 0
      have h11 := hentry X 1 1
      calc ‖X.trace‖ = ‖X 0 0 + X 1 1‖ := by simp [Matrix.trace, Fin.sum_univ_two]
        _ ≤ ‖X 0 0‖ + ‖X 1 1‖ := norm_add_le _ _
        _ ≤ 2 * ‖X‖ := by linarith only [h00, h11]
    have hvs : ‖v‖ * s = ‖v * (s : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    rw [hvs, htr_id, norm_neg]
    have hsm : ‖(s : ℂ) ^ 2 • A₁‖ = s ^ 2 * ‖A₁‖ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have h1 := htr_norm (((s : ℂ) ^ 2 • A₁ + E) * R)
    have h2 := norm_mul_le ((s : ℂ) ^ 2 • A₁ + E) R
    have h3 := norm_add_le ((s : ℂ) ^ 2 • A₁) E
    have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith only [hs_pos, hs1]
    have h4 : ‖(s : ℂ) ^ 2 • A₁ + E‖ ≤ (‖A₁‖ + C) * s ^ 2 := by
      nlinarith only [h3, hsm, hE, hs3, hC]
    have h5 : ‖(s : ℂ) ^ 2 • A₁ + E‖ * ‖R‖ ≤ (‖A₁‖ + C) * s ^ 2 * ‖R‖ :=
      mul_le_mul_of_nonneg_right h4 (norm_nonneg R)
    have h6 : 2 * ((‖A₁‖ + C) * s ^ 2 * ‖R‖) = 2 * (‖A₁‖ + C) * ‖R‖ * s ^ 2 := by ring
    linarith only [h1, h2, h5, h6]
  linear_combination hv0

private lemma commutator_eq_zero_of_hom
    (u : ℕ → TrefoilGroup → M2C)
    (hcoc0 : IsAdCocycle rho (u 0)) (hcoc1 : IsAdCocycle rho (u 1))
    {ε : ℝ} (hε : 0 < ε)
    (hsumm : ∀ g : TrefoilGroup, ∀ t : ℂ, ‖t‖ < ε →
      Summable (fun n : ℕ => (t ^ (n + 1)) • u n g))
    (hhom : ∀ t : ℂ, ‖t‖ < ε → ∀ g₁ g₂ : TrefoilGroup,
      expLift u rho t (g₁ * g₂) = expLift u rho t g₁ * expLift u rho t g₂)
    (g₁ g₂ : TrefoilGroup) :
    u 0 g₁ * ((rho g₁).1 * u 0 g₂ * (rho g₁)⁻¹.1) =
      ((rho g₁).1 * u 0 g₂ * (rho g₁)⁻¹.1) * u 0 g₁ := by
  obtain ⟨C₁₂, δ₁₂, hC₁₂, hδ₁₂, hδ₁₂ε, ht₁₂⟩ :=
    exp_power_series_taylor (fun n => u n (g₁ * g₂)) hε (hsumm (g₁ * g₂))
  obtain ⟨C₁, δ₁, hC₁, hδ₁, _, ht₁⟩ :=
    exp_power_series_taylor (fun n => u n g₁) hε (hsumm g₁)
  obtain ⟨C₂, δ₂, hC₂, hδ₂, _, ht₂⟩ :=
    exp_power_series_taylor (fun n => u n g₂) hε (hsumm g₂)
  let P : M2C := (rho g₁).1
  let Pi : M2C := (rho g₁)⁻¹.1
  have hPPi : P * Pi = 1 := by
    have h : ((rho g₁ * (rho g₁)⁻¹ : SL2C) : M2C) = ((1 : SL2C) : M2C) :=
      congrArg Subtype.val (mul_inv_cancel (rho g₁))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
    exact h
  have hPiP : Pi * P = 1 := by
    have h : (((rho g₁)⁻¹ * rho g₁ : SL2C) : M2C) = ((1 : SL2C) : M2C) :=
      congrArg Subtype.val (inv_mul_cancel (rho g₁))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
    exact h
  let A : M2C := u 0 g₁
  let B : M2C := u 1 g₁
  let C_ : M2C := P * u 0 g₂ * Pi
  let D_ : M2C := P * u 1 g₂ * Pi
  have hA12 : u 0 (g₁ * g₂) = A + C_ := hcoc0.2 g₁ g₂
  have hB12 : u 1 (g₁ * g₂) = B + D_ := hcoc1.2 g₁ g₂
  have hC_sq : P * (u 0 g₂ ^ 2) * Pi = C_ ^ 2 := by
    calc P * (u 0 g₂ ^ 2) * Pi
        = P * u 0 g₂ * (1 * u 0 g₂) * Pi := by rw [sq, one_mul]; noncomm_ring
      _ = P * u 0 g₂ * (Pi * P * u 0 g₂) * Pi := by rw [hPiP]
      _ = C_ ^ 2 := by rw [sq]; simp only [C_]; noncomm_ring
  let Q₁₂ : M2C := u 1 (g₁ * g₂) + (2 : ℂ)⁻¹ • u 0 (g₁ * g₂) ^ 2
  let Q₁ : M2C := B + (2 : ℂ)⁻¹ • A ^ 2
  let Q₂ : M2C := D_ + (2 : ℂ)⁻¹ • C_ ^ 2
  let V : M2C := Q₁₂ - (Q₁ + Q₂ + A * C_)
  have hV_eq : V = (2 : ℂ)⁻¹ • (C_ * A - A * C_) := by
    have hsq : (A + C_) ^ 2 = A ^ 2 + A * C_ + C_ * A + C_ ^ 2 := by
      rw [sq]; noncomm_ring
    simp only [V, Q₁₂, Q₁, Q₂, hA12, hB12, hsq, smul_add, smul_sub]
    have h2 : (2 : ℂ)⁻¹ • (A * C_) - A * C_ = -((2 : ℂ)⁻¹ • (A * C_)) := by
      have h : (2 : ℂ)⁻¹ • (A * C_) - A * C_ = ((2 : ℂ)⁻¹ - 1) • (A * C_) := by
        rw [sub_smul, one_smul]
      rw [h]
      have hnum : ((2 : ℂ)⁻¹ - 1) = -(2 : ℂ)⁻¹ := by norm_num
      rw [hnum, neg_smul]
    calc B + D_ + ((2 : ℂ)⁻¹ • A ^ 2 + (2 : ℂ)⁻¹ • (A * C_) + (2 : ℂ)⁻¹ • (C_ * A) +
            (2 : ℂ)⁻¹ • C_ ^ 2) - (B + (2 : ℂ)⁻¹ • A ^ 2 + (D_ + (2 : ℂ)⁻¹ • C_ ^ 2) + A * C_)
        = (2 : ℂ)⁻¹ • (C_ * A) + ((2 : ℂ)⁻¹ • (A * C_) - A * C_) := by abel
      _ = (2 : ℂ)⁻¹ • (C_ * A) - (2 : ℂ)⁻¹ • (A * C_) := by rw [h2]; abel
  let δ : ℝ := min (min δ₁₂ δ₁) (min δ₂ 1)
  have hδ : 0 < δ := lt_min (lt_min hδ₁₂ hδ₁) (lt_min hδ₂ zero_lt_one)
  let K : ℝ := C₁₂ + (C₁ + ‖A‖ * ‖Q₂‖ + ‖Q₁‖ * ‖C_‖ + ‖Q₁‖ * ‖Q₂‖) +
    C₁ * (‖C_‖ + ‖Q₂‖) + (‖(1 : M2C)‖ + ‖A‖ + ‖Q₁‖ + C₁) * (‖P‖ * C₂ * ‖Pi‖)
  have hV0 : V = 0 := by
    refine eq_zero_of_norm_mul_sq_le_cube (C := K) (δ := δ) (by positivity) hδ fun s hs_pos hs_lt => ?_
    have hs12 : ‖(s : ℂ)‖ < δ₁₂ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hs1 : ‖(s : ℂ)‖ < δ₁ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have hs2 : ‖(s : ℂ)‖ < δ₂ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hs_le1 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hsε : ‖(s : ℂ)‖ < ε := lt_of_lt_of_le hs12 hδ₁₂ε
    have hs2_le1 : s ^ 2 ≤ 1 := by nlinarith only [hs_pos, hs_le1]
    have hs3_le1 : s ^ 3 ≤ 1 := by nlinarith only [hs_pos, hs_le1, hs2_le1]
    have hs2_les : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_le1]
    have hs4_les3 : s ^ 4 ≤ s ^ 3 := by
      calc s ^ 4 = s ^ 3 * s := by ring
        _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs_le1 (pow_nonneg hs_pos.le 3)
        _ = s ^ 3 := mul_one _
    let X₁₂ : M2C := NormedSpace.exp (∑' n : ℕ, ((s : ℂ) ^ (n + 1)) • u n (g₁ * g₂))
    let X₁ : M2C := NormedSpace.exp (∑' n : ℕ, ((s : ℂ) ^ (n + 1)) • u n g₁)
    let X₂ : M2C := NormedSpace.exp (∑' n : ℕ, ((s : ℂ) ^ (n + 1)) • u n g₂)
    have hX_hom : X₁₂ = X₁ * (P * X₂ * Pi) := by
      have hh := hhom (s : ℂ) hsε g₁ g₂
      have hmul_r := congrArg (fun M : M2C => M * (rho (g₁ * g₂))⁻¹.1) hh
      have hR12 : (rho (g₁ * g₂)).1 * (rho (g₁ * g₂))⁻¹.1 = 1 := by
        have h : ((rho (g₁ * g₂) * (rho (g₁ * g₂))⁻¹ : SL2C) : M2C) = ((1 : SL2C) : M2C) :=
          congrArg Subtype.val (mul_inv_cancel (rho (g₁ * g₂)))
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
        exact h
      have hR2 : (rho g₂).1 * (rho (g₁ * g₂))⁻¹.1 = Pi := by
        have h : ((rho g₂ * (rho (g₁ * g₂))⁻¹ : SL2C) : M2C) = ((rho g₁)⁻¹ : SL2C).1 := by
          congr 1
          rw [map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [Matrix.SpecialLinearGroup.coe_mul] at h
        exact h
      calc X₁₂ = X₁₂ * 1 := (mul_one _).symm
        _ = X₁₂ * ((rho (g₁ * g₂)).1 * (rho (g₁ * g₂))⁻¹.1) := by rw [hR12]
        _ = (expLift u rho (s : ℂ) (g₁ * g₂)) * (rho (g₁ * g₂))⁻¹.1 := by
            simp only [expLift, X₁₂, mul_assoc]
        _ = (expLift u rho (s : ℂ) g₁ * expLift u rho (s : ℂ) g₂) * (rho (g₁ * g₂))⁻¹.1 := hmul_r
        _ = X₁ * P * X₂ * ((rho g₂).1 * (rho (g₁ * g₂))⁻¹.1) := by
            simp only [expLift, X₁, X₂, P, mul_assoc]
        _ = X₁ * (P * X₂ * Pi) := by rw [hR2]; noncomm_ring
    let E₁₂ : M2C := X₁₂ - (1 + (s : ℂ) • (A + C_) + (s : ℂ) ^ 2 • Q₁₂)
    let E₁ : M2C := X₁ - (1 + (s : ℂ) • A + (s : ℂ) ^ 2 • Q₁)
    let E₂ : M2C := X₂ - (1 + (s : ℂ) • u 0 g₂ + (s : ℂ) ^ 2 • (u 1 g₂ + (2 : ℂ)⁻¹ • u 0 g₂ ^ 2))
    have hE₁₂ : ‖E₁₂‖ ≤ C₁₂ * s ^ 3 := by
      have h := ht₁₂ (s : ℂ) hs12
      simpa [E₁₂, X₁₂, Q₁₂, hA12, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using h
    have hE₁ : ‖E₁‖ ≤ C₁ * s ^ 3 := by
      have h := ht₁ (s : ℂ) hs1
      simpa [E₁, X₁, A, Q₁, B, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using h
    have hE₂ : ‖E₂‖ ≤ C₂ * s ^ 3 := by
      have h := ht₂ (s : ℂ) hs2
      simpa [E₂, X₂, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using h
    have hX₁₂_eq : X₁₂ = 1 + (s : ℂ) • (A + C_) + (s : ℂ) ^ 2 • Q₁₂ + E₁₂ := by
      simp only [E₁₂]; abel
    have hX₁_eq : X₁ = 1 + (s : ℂ) • A + (s : ℂ) ^ 2 • Q₁ + E₁ := by
      simp only [E₁]; abel
    have hPX₂Pi_eq : P * X₂ * Pi = 1 + (s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂ + P * E₂ * Pi := by
      have hX₂_eq : X₂ = 1 + (s : ℂ) • u 0 g₂ +
          (s : ℂ) ^ 2 • (u 1 g₂ + (2 : ℂ)⁻¹ • u 0 g₂ ^ 2) + E₂ := by
        simp only [E₂]; abel
      rw [hX₂_eq]
      simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, hPPi, C_, D_, Q₂]
      rw [hC_sq]
    have hV_id : (s : ℂ) ^ 2 • V =
        -E₁₂ + E₁ + (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_) + (s : ℂ) ^ 4 • (Q₁ * Q₂) +
        E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂) + X₁ * (P * E₂ * Pi) := by
      have hdiff : X₁₂ - X₁ * (P * X₂ * Pi) = 0 := sub_eq_zero.mpr hX_hom
      have hprod : X₁ * (P * X₂ * Pi) =
          X₁ * (1 + (s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂) + X₁ * (P * E₂ * Pi) := by
        rw [hPX₂Pi_eq, mul_add]
      rw [hprod, hX₁₂_eq] at hdiff
      have hX₁_mul : X₁ * (1 + (s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂) =
          1 + (s : ℂ) • (A + C_) + (s : ℂ) ^ 2 • (Q₁ + Q₂ + A * C_) +
          (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_) + (s : ℂ) ^ 4 • (Q₁ * Q₂) +
          E₁ + E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂) := by
        rw [hX₁_eq]
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          smul_add, smul_smul]
        have h3 : (s : ℂ) * (s : ℂ) ^ 2 = (s : ℂ) ^ 3 := by ring
        have h3' : (s : ℂ) ^ 2 * (s : ℂ) = (s : ℂ) ^ 3 := by ring
        have h4 : (s : ℂ) ^ 2 * (s : ℂ) ^ 2 = (s : ℂ) ^ 4 := by ring
        have h2 : (s : ℂ) * (s : ℂ) = (s : ℂ) ^ 2 := by ring
        rw [h2, h3, h3', h4]
        abel
      rw [hX₁_mul] at hdiff
      simp only [V, smul_sub]
      rw [← sub_eq_zero]
      calc (s : ℂ) ^ 2 • Q₁₂ - (s : ℂ) ^ 2 • (Q₁ + Q₂ + A * C_) -
          (-E₁₂ + E₁ + (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_) + (s : ℂ) ^ 4 • (Q₁ * Q₂) +
            E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂) + X₁ * (P * E₂ * Pi))
          = 1 + (s : ℂ) • (A + C_) + (s : ℂ) ^ 2 • Q₁₂ + E₁₂ -
            (1 + (s : ℂ) • (A + C_) + (s : ℂ) ^ 2 • (Q₁ + Q₂ + A * C_) +
              (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_) + (s : ℂ) ^ 4 • (Q₁ * Q₂) +
              E₁ + E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂) + X₁ * (P * E₂ * Pi)) := by abel
        _ = 0 := hdiff
    have hX₁_norm : ‖X₁‖ ≤ ‖(1 : M2C)‖ + ‖A‖ + ‖Q₁‖ + C₁ := by
      rw [hX₁_eq]
      have h2 : ‖(s : ℂ) • A‖ ≤ ‖A‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        nlinarith only [hs_le1, norm_nonneg A]
      have h3 : ‖(s : ℂ) ^ 2 • Q₁‖ ≤ ‖Q₁‖ := by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        nlinarith only [hs2_le1, norm_nonneg Q₁]
      have h4 : ‖E₁‖ ≤ C₁ := by nlinarith only [hE₁, hs3_le1, hC₁]
      have t1 := norm_add_le (1 + (s : ℂ) • A + (s : ℂ) ^ 2 • Q₁) E₁
      have t2 := norm_add_le (1 + (s : ℂ) • A) ((s : ℂ) ^ 2 • Q₁)
      have t3 := norm_add_le (1 : M2C) ((s : ℂ) • A)
      linarith only [t1, t2, t3, h2, h3, h4]
    have hE1_tail : ‖E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂)‖ ≤
        C₁ * (‖C_‖ + ‖Q₂‖) * s ^ 4 := by
      have h1 : ‖(s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂‖ ≤ (‖C_‖ + ‖Q₂‖) * s := by
        have ht := norm_add_le ((s : ℂ) • C_) ((s : ℂ) ^ 2 • Q₂)
        rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at ht
        nlinarith only [ht, hs2_les, norm_nonneg Q₂]
      calc ‖E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂)‖
          ≤ ‖E₁‖ * ‖(s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂‖ := norm_mul_le _ _
        _ ≤ (C₁ * s ^ 3) * ((‖C_‖ + ‖Q₂‖) * s) :=
            mul_le_mul hE₁ h1 (norm_nonneg _) (by positivity)
        _ = C₁ * (‖C_‖ + ‖Q₂‖) * s ^ 4 := by ring
    have hPE2 : ‖X₁ * (P * E₂ * Pi)‖ ≤
        (‖(1 : M2C)‖ + ‖A‖ + ‖Q₁‖ + C₁) * (‖P‖ * C₂ * ‖Pi‖) * s ^ 3 := by
      have h1 : ‖P * E₂ * Pi‖ ≤ ‖P‖ * C₂ * ‖Pi‖ * s ^ 3 := by
        calc ‖P * E₂ * Pi‖ ≤ ‖P * E₂‖ * ‖Pi‖ := norm_mul_le _ _
          _ ≤ (‖P‖ * ‖E₂‖) * ‖Pi‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖P‖ * (C₂ * s ^ 3)) * ‖Pi‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hE₂ (norm_nonneg _)) (norm_nonneg _)
          _ = ‖P‖ * C₂ * ‖Pi‖ * s ^ 3 := by ring
      calc ‖X₁ * (P * E₂ * Pi)‖ ≤ ‖X₁‖ * ‖P * E₂ * Pi‖ := norm_mul_le _ _
        _ ≤ (‖(1 : M2C)‖ + ‖A‖ + ‖Q₁‖ + C₁) * (‖P‖ * C₂ * ‖Pi‖ * s ^ 3) :=
            mul_le_mul hX₁_norm h1 (norm_nonneg _) (by positivity)
        _ = (‖(1 : M2C)‖ + ‖A‖ + ‖Q₁‖ + C₁) * (‖P‖ * C₂ * ‖Pi‖) * s ^ 3 := by ring
    have hAQ : ‖(s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_)‖ ≤ (‖A‖ * ‖Q₂‖ + ‖Q₁‖ * ‖C_‖) * s ^ 3 := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have h1 : ‖A * Q₂ + Q₁ * C_‖ ≤ ‖A‖ * ‖Q₂‖ + ‖Q₁‖ * ‖C_‖ := by
        have ht := norm_add_le (A * Q₂) (Q₁ * C_)
        have hm1 := norm_mul_le A Q₂
        have hm2 := norm_mul_le Q₁ C_
        linarith only [ht, hm1, hm2]
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hs_pos.le 3)
      linarith only [hmul]
    have hQQ : ‖(s : ℂ) ^ 4 • (Q₁ * Q₂)‖ ≤ (‖Q₁‖ * ‖Q₂‖) * s ^ 3 := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have hm := norm_mul_le Q₁ Q₂
      have h1 : s ^ 4 * ‖Q₁ * Q₂‖ ≤ s ^ 3 * (‖Q₁‖ * ‖Q₂‖) :=
        mul_le_mul hs4_les3 hm (norm_nonneg _) (pow_nonneg hs_pos.le 3)
      linarith only [h1]
    have hE1_tail3 : ‖E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂)‖ ≤ C₁ * (‖C_‖ + ‖Q₂‖) * s ^ 3 := by
      have hnn : 0 ≤ C₁ * (‖C_‖ + ‖Q₂‖) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hs4_les3 hnn
      linarith only [hE1_tail, h1]
    have hVs : ‖V‖ * s ^ 2 = ‖(s : ℂ) ^ 2 • V‖ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_comm]
    rw [hVs, hV_id]
    have t1 := norm_add_le
      (-E₁₂ + E₁ + (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_) + (s : ℂ) ^ 4 • (Q₁ * Q₂) +
        E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂))
      (X₁ * (P * E₂ * Pi))
    have t2 := norm_add_le
      (-E₁₂ + E₁ + (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_) + (s : ℂ) ^ 4 • (Q₁ * Q₂))
      (E₁ * ((s : ℂ) • C_ + (s : ℂ) ^ 2 • Q₂))
    have t3 := norm_add_le
      (-E₁₂ + E₁ + (s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_))
      ((s : ℂ) ^ 4 • (Q₁ * Q₂))
    have t4 := norm_add_le (-E₁₂ + E₁) ((s : ℂ) ^ 3 • (A * Q₂ + Q₁ * C_))
    have t5 := norm_add_le (-E₁₂) E₁
    rw [norm_neg] at t5
    have hKmul : K * s ^ 3 =
        C₁₂ * s ^ 3 + C₁ * s ^ 3 + (‖A‖ * ‖Q₂‖ + ‖Q₁‖ * ‖C_‖) * s ^ 3 +
        (‖Q₁‖ * ‖Q₂‖) * s ^ 3 + C₁ * (‖C_‖ + ‖Q₂‖) * s ^ 3 +
        (‖(1 : M2C)‖ + ‖A‖ + ‖Q₁‖ + C₁) * (‖P‖ * C₂ * ‖Pi‖) * s ^ 3 := by
      simp only [K]; ring
    linarith only [t1, t2, t3, t4, t5, hE₁₂, hE₁, hAQ, hQQ, hE1_tail3, hPE2, hKmul]
  rw [hV_eq] at hV0
  have hsub : C_ * A - A * C_ = 0 := by
    have := congrArg (fun X : M2C => (2 : ℂ) • X) hV0
    simpa [smul_smul] using this
  exact (sub_eq_zero.mp hsub).symm

end TaylorBounds

/-! ### Section 3: Algebraic elimination on `TrefoilGroup` -/

private lemma cocycle_pow2 (u : TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ)
    (hcoc : IsAdCocycle rho u) (g : TrefoilGroup) :
    u (g ^ (2 : ℕ)) = u g + (rho g).1 * u g * (rho g)⁻¹.1 := by
  rw [sq, hcoc.2 g g]

private lemma cocycle_pow3 (u : TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ)
    (hcoc : IsAdCocycle rho u) (g : TrefoilGroup) :
    u (g ^ (3 : ℕ)) = u g + (rho g).1 * u g * (rho g)⁻¹.1 +
      (rho (g ^ (2 : ℕ))).1 * u g * (rho (g ^ (2 : ℕ)))⁻¹.1 := by
  rw [pow_succ g 2, hcoc.2 (g ^ (2 : ℕ)) g, cocycle_pow2 u hcoc g]

private lemma trace_lin_coeff_eq_zero_of_comm
    (u : TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ)
    (hcoc : IsAdCocycle rho u)
    (hcomm : ∀ g₁ g₂ : TrefoilGroup,
      u g₁ * ((rho g₁).1 * u g₂ * (rho g₁)⁻¹.1) =
        ((rho g₁).1 * u g₂ * (rho g₁)⁻¹.1) * u g₁) :
    (u (genA * genB) * (rho (genA * genB)).1).trace = 0 := by
  let x₁ : ℂ := u genA 0 0
  let y₁ : ℂ := u genA 0 1
  let z₁ : ℂ := u genA 1 0
  let x₂ : ℂ := u genB 0 0
  let y₂ : ℂ := u genB 0 1
  let z₂ : ℂ := u genB 1 0
  have ha00 : u genA 0 0 = x₁ := rfl
  have ha01 : u genA 0 1 = y₁ := rfl
  have ha10 : u genA 1 0 = z₁ := rfl
  have hb00 : u genB 0 0 = x₂ := rfl
  have hb01 : u genB 0 1 = y₂ := rfl
  have hb10 : u genB 1 0 = z₂ := rfl
  have ha11 : u genA 1 1 = -x₁ := by
    have htr := hcoc.1 genA
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, ha00] at htr
    linear_combination htr
  have hb11 : u genB 1 1 = -x₂ := by
    have htr := hcoc.1 genB
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, hb00] at htr
    linear_combination htr
  have hA_val : (rho genA).1 = !![Complex.I, 0; 0, -Complex.I] := by
    simp [rho, sigma_genA, matA]
  have hAi_val : (rho genA)⁻¹.1 = !![-Complex.I, 0; 0, Complex.I] := by
    ext i j
    rw [sl2c_inv_apply, hA_val]
    fin_cases i <;> fin_cases j <;> simp
  have hB_val : (rho genB).1 = !![(1 : ℂ) / 2, 1; -(3 : ℂ) / 4, (1 : ℂ) / 2] := by
    ext i j
    simp only [rho, sigma_genB, matB]
    fin_cases i <;> fin_cases j <;> simp
  have hBi_val : (rho genB)⁻¹.1 = !![(1 : ℂ) / 2, -1; (3 : ℂ) / 4, (1 : ℂ) / 2] := by
    ext i j
    rw [sl2c_inv_apply, hB_val]
    fin_cases i <;> fin_cases j <;> simp [neg_div]
  have hB2_val : (rho (genB ^ (2 : ℕ))).1 = !![-(1 : ℂ) / 2, 1; -(3 : ℂ) / 4, -(1 : ℂ) / 2] := by
    have hpow : ((rho (genB ^ (2 : ℕ)) : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) =
        (rho genB).1 * (rho genB).1 := by
      rw [map_pow, sq, Matrix.SpecialLinearGroup.coe_mul]
    rw [hpow, hB_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hB2i_val : (rho (genB ^ (2 : ℕ)))⁻¹.1 = !![-(1 : ℂ) / 2, -1; (3 : ℂ) / 4, -(1 : ℂ) / 2] := by
    ext i j
    rw [sl2c_inv_apply, hB2_val]
    fin_cases i <;> fin_cases j <;> simp [neg_div]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  -- Step 1: u (genA ^ 2) = u (genB ^ 3) gives x₁ = 0 and y₂ = 4 / 3 * z₂
  have hrel : u (genA ^ (2 : ℕ)) = u (genB ^ (3 : ℕ)) := by rw [genA_sq_eq_genB_cube]
  rw [cocycle_pow2 u hcoc genA, cocycle_pow3 u hcoc genB] at hrel
  have hx1 : x₁ = 0 := by
    have h00 := congr_fun (congr_fun hrel 0) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hA_val, hAi_val, hB_val,
      hBi_val, hB2_val, hB2i_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ha00, ha01, ha10, ha11,
      hb00, hb01, hb10, hb11] at h00
    have h2 : (2 : ℂ) * x₁ = 0 := by linear_combination h00 + x₁ * hI
    linear_combination (1 / 2 : ℂ) * h2
  have hy2 : y₂ = (4 : ℂ) / 3 * z₂ := by
    have h01 := congr_fun (congr_fun hrel 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hA_val, hAi_val, hB_val,
      hBi_val, hB2_val, hB2i_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ha00, ha01, ha10, ha11,
      hb00, hb01, hb10, hb11, hx1] at h01
    linear_combination -(2 / 3 : ℂ) * h01 + (2 / 3 : ℂ) * y₁ * hI
  -- Step 2: [u genB, Ad_B (u genB)] = 0 gives 3 * x₂ ^ 2 + 4 * z₂ ^ 2 = 0
  have hbb := congr_fun (congr_fun (hcomm genB genB) 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hB_val, hBi_val, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, hb00, hb01, hb10, hb11, hy2] at hbb
  have hsq_xz : 3 * x₂ ^ 2 + 4 * z₂ ^ 2 = 0 := by linear_combination 2 * hbb
  -- Step 3: [u genA, Ad_A (u genB)] = 0 gives x₂ * y₁ = 0 and x₂ * z₁ = 0
  have hab01 := congr_fun (congr_fun (hcomm genA genB) 0) 1
  have hab10 := congr_fun (congr_fun (hcomm genA genB) 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA_val, hAi_val, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hx1, hy2] at hab01 hab10
  have hx2y1 : x₂ * y₁ = 0 := by linear_combination -(1 / 2 : ℂ) * hab01 + (x₂ * y₁) * hI
  have hx2z1 : x₂ * z₁ = 0 := by linear_combination (1 / 2 : ℂ) * hab10 + (x₂ * z₁) * hI
  -- Step 4: Case split on x₂ = 0 vs x₂ ≠ 0
  by_cases hx2 : x₂ = 0
  · have hz2 : z₂ = 0 := by
      have : 4 * z₂ ^ 2 = 0 := by linear_combination hsq_xz - 3 * x₂ * hx2
      exact sq_eq_zero_iff.mp (by linear_combination (1 / 4 : ℂ) * this)
    have hy2' : y₂ = 0 := by rw [hy2, hz2]; ring
    have hc := hcomm genA (genB * genA)
    rw [hcoc.2 genB genA] at hc
    have hc01 := congr_fun (congr_fun hc 0) 1
    have hc10 := congr_fun (congr_fun hc 1) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hA_val, hAi_val, hB_val,
      hBi_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11,
      hx1, hx2, hy2', hz2] at hc01 hc10
    have heq1 : y₁ * (3 * y₁ + 4 * z₁) = 0 := by
      linear_combination -4 * hc01 + (3 * y₁ ^ 2 + 4 * y₁ * z₁) * hI
    have heq2 : z₁ * (3 * y₁ + 4 * z₁) = 0 := by
      linear_combination 4 * hc10 + (3 * y₁ * z₁ + 4 * z₁ ^ 2) * hI
    have hlin : 3 * y₁ + 4 * z₁ = 0 := by
      by_cases h : 3 * y₁ + 4 * z₁ = 0
      · exact h
      · have hy10 : y₁ = 0 := (mul_eq_zero.mp heq1).resolve_right h
        have hz10 : z₁ = 0 := (mul_eq_zero.mp heq2).resolve_right h
        rw [hy10, hz10]; ring
    rw [hcoc.2 genA genB, map_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.mul_apply, hA_val, hAi_val, hB_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hx1, hx2, hy2', hz2]
    linear_combination (Complex.I / 4) * hlin
  · have hy10 : y₁ = 0 := (mul_eq_zero.mp hx2y1).resolve_left hx2
    have hz10 : z₁ = 0 := (mul_eq_zero.mp hx2z1).resolve_left hx2
    have hc := hcomm genB (genA * genB)
    rw [hcoc.2 genA genB] at hc
    have hc10 := congr_fun (congr_fun hc 1) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hA_val, hAi_val, hB_val,
      hBi_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11,
      hx1, hy10, hz10, hy2] at hc10
    have hfac : (x₂ - 2 * z₂) * (3 * x₂ + 2 * z₂) = 0 := by
      linear_combination 2 * hc10 + (3 * x₂ ^ 2 - 4 * x₂ * z₂ - 4 * z₂ ^ 2) * hI
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have h16 : 16 * z₂ ^ 2 = 0 := by linear_combination hsq_xz - 3 * (x₂ + 2 * z₂) * h1
      have hz20 : z₂ = 0 := sq_eq_zero_iff.mp (by linear_combination (1 / 16 : ℂ) * h16)
      exact (hx2 (by linear_combination h1 + 2 * hz20)).elim
    · have h12 : 12 * x₂ ^ 2 = 0 := by linear_combination hsq_xz + (3 * x₂ - 2 * z₂) * h2
      have hx20 : x₂ = 0 := sq_eq_zero_iff.mp (by linear_combination (1 / 12 : ℂ) * h12)
      exact (hx2 hx20).elim

end OMA.P_mo_163375

theorem OMA.solution : type_of% @OMA.S_mo_163375.main := by
  refine ⟨OMA.P_mo_163375.rho, 1, OMA.P_mo_163375.sigma, zero_lt_one,
    OMA.P_mo_163375.rho_isNonAbelian, rfl,
    fun t ht => OMA.P_mo_163375.sigma_isIrreducible ht,
    fun g => OMA.P_mo_163375.charOf_sigma_analyticOnNhd g,
    ⟨OMA.P_mo_163375.genA * OMA.P_mo_163375.genB, (1 : ℂ) / 2, by norm_num, ?_⟩,
    ?_⟩
  · rw [OMA.P_mo_163375.charOf_sigma_genAB]
    have h0 : OMA.S_mo_163375.charOf OMA.P_mo_163375.rho
        (OMA.P_mo_163375.genA * OMA.P_mo_163375.genB) = 0 := by
      simpa [OMA.P_mo_163375.rho] using OMA.P_mo_163375.charOf_sigma_genAB 0
    rw [h0]
    norm_num
  · intro u hcoc ε hε ⟨hsumm, hhom, htr⟩
    have hneg1 := OMA.P_mo_163375.trace_lin_coeff_eq_neg_one u hε hsumm htr
    have hcomm := OMA.P_mo_163375.commutator_eq_zero_of_hom u (hcoc 0) (hcoc 1) hε hsumm hhom
    have hzero := OMA.P_mo_163375.trace_lin_coeff_eq_zero_of_comm (u 0) (hcoc 0) hcomm
    rw [hzero] at hneg1
    norm_num at hneg1
