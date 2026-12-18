import OMAReductions.R_arxiv_2505_23152_R1
import Mathlib

/-! In dimension two the coordinate projections have rank one. Their
two products have squared Frobenius norm equal to the squared off-diagonal
entry of the original matrix. This gives the covariance bound in dimensions
one and two. -/

-- Credit: @TheBeems
-- Source: Kim, Lee and Yun, arXiv:2505.23152, Conjecture 4.1.

open Matrix
open scoped Kronecker MatrixOrder

namespace OMA.R_arxiv_2505_23152_R1_H2_R1

private lemma kron_norm_le_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ‖(M ⊗ₖ M).toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i, ∑ j, (M i j)^2 := by
  let s := ∑ i, ∑ j, (M i j)^2
  let K := M ⊗ₖ M
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : ∑ i, ∑ j, (K i j)^2 = s^2 := by
    calc
      _ = ∑ a, ∑ b, (∑ c, (M a c)^2) * (∑ d, (M b d)^2) := by
        simp only [K, Fintype.sum_prod_type, kronecker_apply, mul_pow]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ = s^2 := by
        dsimp only [s]
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  change ‖K.toEuclideanLin.toContinuousLinearMap‖ ≤ s
  refine ContinuousLinearMap.opNorm_le_bound _ hs fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))).mp
  change ‖K.toEuclideanLin x‖^2 ≤ _
  calc
    _ = ∑ i, ((K *ᵥ x.ofLp) i)^2 := EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ i, (∑ j, (K i j)^2) * ∑ j, (x j)^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (K i) (fun j => x j)
    _ = (s * ‖x‖)^2 := by
      rw [← Finset.sum_mul, hK, ← EuclideanSpace.real_norm_sq_eq, mul_pow]

private lemma gram_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (i j : Fin n) :
    (CFC.sqrt A *ᵥ Pi.single i 1) ⬝ᵥ (CFC.sqrt A *ᵥ Pi.single j 1) = A i j := by
  let B := CFC.sqrt A
  have hB : B * B = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hbHerm : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsym (i j : Fin n) : B i j = B j i := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) (show Bᴴ = B from hbHerm)
    simpa using h
  have hu (i j : Fin n) : (B *ᵥ Pi.single i 1) j = B j i := by
    change (B j) ⬝ᵥ Pi.single i 1 = B j i
    exact dotProduct_single_one _ _
  change (B *ᵥ Pi.single i 1) ⬝ᵥ (B *ᵥ Pi.single j 1) = _
  calc
    _ = (B * B) i j := by
      simp only [dotProduct, mul_apply, hu]
      exact Finset.sum_congr rfl fun k _ => by rw [hsym k i]
    _ = A i j := by rw [hB]

private lemma two_projection_sq_sum (u v : Fin 2 → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (∑ i, ∑ j, (((1 - vecMulVec v v) * (1 - vecMulVec u u)) i j)^2) = (v ⬝ᵥ u)^2 := by
  let perp (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]
  have hperp (x y : Fin 2 → ℝ) : perp x ⬝ᵥ perp y = x ⬝ᵥ y := by
    simp [perp, dotProduct, Fin.sum_univ_two, add_comm]
  have hproj (x : Fin 2 → ℝ) (hx : x ⬝ᵥ x = 1) :
      1 - vecMulVec x x = vecMulVec (perp x) (perp x) := by
    simp only [dotProduct, Fin.sum_univ_two] at hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [perp, Matrix.sub_apply, vecMulVec_apply] <;> nlinarith
  have hs (x : Fin 2 → ℝ) (hx : x ⬝ᵥ x = 1) : ∑ i, (perp x i)^2 = 1 := by
    simpa only [dotProduct, pow_two] using (hperp x x).trans hx
  rw [hproj v hv, hproj u hu, vecMulVec_mul_vecMulVec, hperp]
  calc
    _ = ∑ i, (perp v i)^2 * ((v ⬝ᵥ u)^2 * ∑ j, (perp u j)^2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = (v ⬝ᵥ u)^2 := by rw [← Finset.sum_mul, hs v hv, hs u hu, mul_one, one_mul]

private lemma sigma_le_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (σ : ℝ)
    (hd : ∀ i, A i i = 1) (hmin : IsLeast (Set.range hA.isHermitian.eigenvalues) σ) :
    ∀ i j, i ≠ j → |A i j| ≤ 1 - σ := by
  let a := A 0 1
  have hsym : A 1 0 = a := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1)
      (show Aᴴ = A from hA.isHermitian)
    simpa [a] using h
  have hspec (t : ℝ) (ht : t^2 = 1) : σ ≤ 1 + t * a := by
    let x : Fin 2 → ℝ := ![1, t]
    let f := (Matrix.toLinAlgEquiv' A : Module.End ℝ (Fin 2 → ℝ))
    have hvec : Module.End.HasEigenvector f (1 + t * a) x := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · change A *ᵥ x = (1 + t * a) • x
        funext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, hd, a, mul_comm]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, hd, hsym, a]
          linear_combination -(A 0 1) * ht
      · intro h
        have h0 := congrFun h (0 : Fin 2)
        norm_num [x] at h0
    have hm : 1 + t * a ∈ spectrum ℝ f := (Module.End.hasEigenvalue_of_hasEigenvector hvec).mem_spectrum
    have hMA : 1 + t * a ∈ spectrum ℝ A := by simpa only [f, AlgEquiv.spectrum_eq] using hm
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hMA
    exact hmin.2 hMA
  have hplus := hspec 1 (by norm_num)
  have hminus := hspec (-1) (by norm_num)
  have ha : |a| ≤ 1 - σ := abs_le.mpr ⟨by linarith, by linarith⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ha
  · change |A 1 0| ≤ 1 - σ
    rw [hsym]
    exact ha
  · exact (hij rfl).elim

private lemma two_projection_kron_norm (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (σ : ℝ)
    (hd : ∀ i, A i i = 1) (hσ : σ ≤ 1)
    (hmin : IsLeast (Set.range hA.isHermitian.eigenvalues) σ) (i j : Fin 2) (hij : i ≠ j) :
    let u := CFC.sqrt A *ᵥ Pi.single i 1
    let v := CFC.sqrt A *ᵥ Pi.single j 1
    let T := (1 - vecMulVec u u) * (1 - vecMulVec v v)
    ‖(T ⊗ₖ T).toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - σ)^2 := by
  let u (i : Fin 2) := CFC.sqrt A *ᵥ Pi.single i 1
  have hu (i : Fin 2) : u i ⬝ᵥ u i = 1 := (gram_columns A hA i i).trans (hd i)
  have habs := sigma_le_two A hA σ hd hmin i j hij
  dsimp only
  refine (kron_norm_le_sq_sum _).trans ?_
  rw [two_projection_sq_sum (u j) (u i) (hu j) (hu i)]
  change ((CFC.sqrt A *ᵥ Pi.single i 1) ⬝ᵥ (CFC.sqrt A *ᵥ Pi.single j 1))^2 ≤ _
  rw [gram_columns A hA]
  calc
    _ = |A i j|^2 := by rw [sq_abs]
    _ ≤ _ := (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr hσ)).mpr habs

private lemma average_kron_norm_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (T : α → Matrix ι ι ℝ) (r : ℝ)
    (hr : ∀ p, ‖(T p ⊗ₖ T p).toEuclideanLin.toContinuousLinearMap‖ ≤ r) :
    let C : Matrix (ι × ι) (ι × ι) ℝ := ((Fintype.card α : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ r := by
  let L : Matrix (ι × ι) (ι × ι) ℝ ≃ₗ[ℝ]
      (EuclideanSpace ℝ (ι × ι) →L[ℝ] EuclideanSpace ℝ (ι × ι)) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let q := (Fintype.card α : ℝ)
  have hq : 0 < q := by
    change (0 : ℝ) < (Fintype.card α : ℝ)
    exact_mod_cast (Fintype.card_pos (α := α))
  change ‖L (q⁻¹ • ∑ p, T p ⊗ₖ T p)‖ ≤ r
  rw [map_smul, map_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq.le)]
  calc
    _ ≤ q⁻¹ * (∑ _p : α, r) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq.le)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hr p)
    _ = r := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc]
      change q⁻¹ * q * r = r
      rw [inv_mul_cancel₀ hq.ne', one_mul]

/-- In dimensions at least three, the regime where the dimension-only bound dominates. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    3 ≤ n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    (1 - σ / (n : ℝ))^2 ≤ 1 - 1 / (n : ℝ) →
    let B := CFC.sqrt A
    let P (i : Fin n) :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - 1 / (n : ℝ)) ^ n

/-- In dimensions at least three, the regime where the smallest eigenvalue controls the bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    3 ≤ n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    1 - 1 / (n : ℝ) < (1 - σ / (n : ℝ))^2 →
    let B := CFC.sqrt A
    let P (i : Fin n) :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - σ / (n : ℝ)) ^ (2 * n)

theorem main : H1 → H2 → OMA.R_arxiv_2505_23152_R1.H2 := by
  intro hdim hsigma n A hA σ hn hd hpositive hσ hmin
  let B := CFC.sqrt A
  let P (i : Fin n) :=
    let u := B *ᵥ Pi.single i 1
    1 - vecMulVec u u
  let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
  let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
  change ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤
    max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n))
  by_cases hn' : 3 ≤ n
  · by_cases h : (1 - σ / (n : ℝ))^2 ≤ 1 - 1 / (n : ℝ)
    · exact (hdim n A hA σ hn' hd hpositive hσ hmin h).trans (le_max_left _ _)
    · exact (hsigma n A hA σ hn' hd hpositive hσ hmin (lt_of_not_ge h)).trans (le_max_right _ _)
  · have hsmall : n = 1 ∨ n = 2 := by omega
    rcases hsmall with rfl | rfl
    · have hp (i : Fin 1) : P i = 0 := by
        ext j k
        rw [Subsingleton.elim j i, Subsingleton.elim k i]
        let u := CFC.sqrt A *ᵥ Pi.single i 1
        have h : u ⬝ᵥ u = 1 := (gram_columns A hA i i).trans (hd i)
        have h' : u i * u i = 1 := by
          simpa only [dotProduct, Fin.sum_univ_one, Fin.eq_zero i] using h
        change ((1 : Matrix (Fin 1) (Fin 1) ℝ) - vecMulVec u u) i i = 0
        simp [Matrix.sub_apply, vecMulVec_apply, h']
      have h := average_kron_norm_le T 0 (fun p => by
        have hp' : T p = 0 := by
          simp [T, List.ofFn_succ, hp]
        simp [hp'])
      exact h.trans (le_max_of_le_left (by norm_num))
    · have h := average_kron_norm_le T ((1 - σ)^2) (fun p => by
        have hp : T p = P (p 1) * P (p 0) := by
          simp [T, List.ofFn_succ]
        rw [hp]
        exact two_projection_kron_norm A hA σ hd hσ hmin (p 1) (p 0)
          (fun h => (by decide : (1 : Fin 2) ≠ 0) (p.injective h)))
      refine h.trans (le_max_of_le_right ?_)
      change (1 - σ)^2 ≤ (1 - σ / 2)^(2 * 2)
      have hbase : 1 - σ ≤ (1 - σ / 2)^2 := by nlinarith [sq_nonneg σ]
      calc
        _ ≤ ((1 - σ / 2)^2)^2 :=
          (sq_le_sq₀ (sub_nonneg.mpr hσ) (sq_nonneg _)).mpr hbase
        _ = (1 - σ / 2)^(2 * 2) := by ring

end OMA.R_arxiv_2505_23152_R1_H2_R1
