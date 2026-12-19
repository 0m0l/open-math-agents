import OMAStatements.S_mo_441049
import Mathlib

namespace OMA.P_mo_441049

open OMA.S_mo_441049
open MeasureTheory Matrix MvPolynomial

private theorem no_effective_action :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G], admitsAction G := by
  classical
  intro h
  let U := Σ n : ℕ, Euclid n ≃ᵢ Euclid n
  let G := Multiplicative (U → ZMod 2)
  obtain ⟨n, ρ, hρ, _, _⟩ := h G
  let encode : Set U → G :=
    fun s => Multiplicative.ofAdd (fun x => if x ∈ s then 1 else 0)
  have hencode : Function.Injective encode := by
    intro s t he
    have hp := congrArg Multiplicative.toAdd he
    ext x
    have hx := congrFun hp x
    change (if x ∈ s then (1 : ZMod 2) else 0) =
      (if x ∈ t then (1 : ZMod 2) else 0) at hx
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all
  let embed : G → U := fun g => ⟨n, ρ g⟩
  have hembed : Function.Injective embed := by
    intro a b he
    apply hρ
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  exact Function.cantor_injective (embed ∘ encode) (hembed.comp hencode)

private theorem full_average (n : ℕ) : fullAverageZero n := by
  let O := Matrix.orthogonalGroup (Fin n) ℝ
  let _ : MeasurableSpace O := borel O
  let _ : BorelSpace O := ⟨rfl⟩
  change ∀ (μ : Measure O), μ.IsHaarMeasure → IsProbabilityMeasure μ → _
  intro μ hμ _ x
  let _ : μ.IsHaarMeasure := hμ
  let a : O := ⟨-1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp⟩
  apply integral_eq_zero_of_mul_left_eq_neg (g := a)
  intro g
  change x ⬝ᵥ (((-1 : Mat n) * (g : Mat n)) *ᵥ x) =
    -(x ⬝ᵥ ((g : Mat n) *ᵥ x))
  rw [neg_mul, one_mul, Matrix.neg_mulVec, dotProduct_neg]

private theorem quad_add {n : ℕ} (A B : Mat n) :
    quad (A + B) = quad A + quad B := by
  simp [quad, add_mul, Finset.sum_add_distrib]

private theorem quad_smul {n : ℕ} (a : ℝ) (A : Mat n) :
    quad (a • A) = C a * quad A := by
  simp only [quad, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private theorem quad_outer {n : ℕ} (v : Fin n → ℝ) :
    quad (vecMulVec v v) = (∑ i, C (v i) * X i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  unfold quad
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [vecMulVec_apply, map_mul]
  ring

-- The average of the identity and an involutive reflection is its projection.
private theorem projection_mem {n : ℕ} (P : Mat n) (hP : P * P = P)
    (hPt : Pᵀ = P) : quad P ∈ finiteIdeal n := by
  classical
  let A : Mat n := (2 : ℝ) • P - 1
  have hAt : Aᵀ = A := by simp [A, hPt]
  have hAA : A * A = 1 := by
    simp only [A, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hP, one_mul,
      mul_one]
    module
  have hsum : 1 + A = (2 : ℝ) • P := by
    dsimp [A]
    abel
  by_cases hA : A = 1
  · have hPI : P = 1 := by
      have h := hsum
      rw [hA] at h
      ext i j
      have hij := congrArg (fun M : Mat n => M i j) h
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      linarith
    apply Ideal.subset_span
    refine ⟨{1}, by simp, ?_, ?_, ?_⟩
    · intro B hB
      have : B = 1 := by simpa using hB
      simp [this]
    · intro B hB D hD
      have hB' : B = 1 := by simpa using hB
      have hD' : D = 1 := by simpa using hD
      simp [hB', hD']
    · simp [hPI]
  · apply Ideal.subset_span
    refine ⟨{1, A}, by simp, ?_, ?_, ?_⟩
    · intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · simp
      · rw [hAt, hAA]
    · intro B hB D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB hD
      rcases hB with rfl | rfl <;> rcases hD with rfl | rfl <;> simp [hAA]
    · have hnot : (1 : Mat n) ∉ ({A} : Finset (Mat n)) := by
        intro h
        exact hA (Finset.mem_singleton.mp h).symm
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton,
        Finset.sum_insert hnot, Finset.sum_singleton, ← quad_add, hsum, quad_smul,
        ← mul_assoc, ← map_mul]
      norm_num

private theorem outer_mem {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    quad (vecMulVec v v) ∈ finiteIdeal n := by
  let d := v ⬝ᵥ v
  have hd : d ≠ 0 := fun he => hv (dotProduct_self_eq_zero.mp he)
  let P : Mat n := d⁻¹ • vecMulVec v v
  have hout : vecMulVec v v * vecMulVec v v = d • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp [d, vecMulVec_apply, mul_left_comm]
  have hP : P * P = P := by
    simp only [P, smul_mul_assoc, mul_smul_comm, hout, smul_smul]
    rw [inv_mul_cancel₀ hd, mul_one]
  have hPt : Pᵀ = P := by simp [P, transpose_vecMulVec]
  have hrestore : d • P = vecMulVec v v := by simp [P, smul_smul, hd]
  rw [← hrestore, quad_smul]
  exact Ideal.mul_mem_left _ _ (projection_mem P hP hPt)

private theorem coordinate_square_mem {n : ℕ} (i : Fin n) :
    X i ^ 2 ∈ finiteIdeal n := by
  let v : Fin n → ℝ := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [v] at hi
  have hm := outer_mem v hv
  rw [quad_outer] at hm
  simpa [v, Pi.single_apply] using hm

private theorem coordinate_product_mem {n : ℕ} (i j : Fin n) :
    X i * X j ∈ finiteIdeal n := by
  classical
  by_cases hij : i = j
  · subst j
    simpa [pow_two] using coordinate_square_mem i
  let v : Fin n → ℝ := Pi.single i 1 + Pi.single j 1
  have hv : v ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [v, hij] at hi
  have hlin : (∑ k, C (v k) * X k) = X i + X j := by
    simp [v, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  have hm := outer_mem v hv
  rw [quad_outer, hlin] at hm
  have hd := (finiteIdeal n).sub_mem
    ((finiteIdeal n).sub_mem hm (coordinate_square_mem i)) (coordinate_square_mem j)
  have hscale : (C ((2 : ℝ)⁻¹) : Poly n) * 2 = 1 := by
    have htwo : C (2 : ℝ) = (2 : Poly n) := by
      simpa using map_natCast (C : ℝ →+* Poly n) 2
    rw [← htwo, ← map_mul]
    norm_num
  have heq : C ((2 : ℝ)⁻¹) * ((X i + X j)^2 - X i^2 - X j^2) = X i * X j := by
    calc
      _ = (C ((2 : ℝ)⁻¹) * 2) * (X i * X j) := by ring
      _ = _ := by rw [hscale, one_mul]
  rw [← heq]
  exact Ideal.mul_mem_left _ _ hd

private theorem finite_ideal (n : ℕ) :
    finiteIdeal n = Ideal.span {p | ∃ i j : Fin n, p = X i * X j} := by
  classical
  let J : Ideal (Poly n) := Ideal.span {p | ∃ i j : Fin n, p = X i * X j}
  change finiteIdeal n = J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨s, _, _, _, rfl⟩
    apply Ideal.mul_mem_left
    apply Submodule.sum_mem
    intro A _
    unfold quad
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact Ideal.mul_mem_left J _ (Ideal.subset_span ⟨i, j, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro p ⟨i, j, rfl⟩
    exact coordinate_product_mem i j

end OMA.P_mo_441049

theorem OMA.solution : type_of% @OMA.S_mo_441049.main := by
  exact ⟨OMA.P_mo_441049.no_effective_action, OMA.P_mo_441049.full_average,
    OMA.P_mo_441049.finite_ideal⟩
