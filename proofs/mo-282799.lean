import OMAStatements.S_mo_282799
import Mathlib
open OMA.S_mo_282799
namespace MO282799
open Matrix
lemma spec_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∀ x ∈ spectrum ℝ M, 0 < x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hM.eigenvalues_pos i

lemma cont {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ M) := by
  apply Set.Finite.continuousOn
  rw [hM.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _

lemma root4 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ Q W : Matrix (Fin n) (Fin n) ℝ, Qᵀ = Q ∧ Wᵀ = W ∧ W * Q = 1 ∧ Q * Q * (Q * Q) = M ∧
      ∀ X, M * X = X * M → Q * X = X * Q ∧ W * X = X * W := by
  have hs : IsSelfAdjoint M := hM.1
  have hp := spec_pos hM
  refine ⟨cfc (fun x => Real.sqrt (Real.sqrt x)) M,
    cfc (fun x => (Real.sqrt (Real.sqrt x))⁻¹) M, ?_, ?_, ?_, ?_, ?_⟩
  · have h := cfc_predicate (fun x => Real.sqrt (Real.sqrt x)) M
    have h2 : (cfc (fun x => Real.sqrt (Real.sqrt x)) M)ᴴ = _ := h
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  · have h := cfc_predicate (fun x => (Real.sqrt (Real.sqrt x))⁻¹) M
    have h2 : (cfc (fun x => (Real.sqrt (Real.sqrt x))⁻¹) M)ᴴ = _ := h
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  · rw [← cfc_mul _ _ M (cont hM.1 _) (cont hM.1 _), ← cfc_const_one ℝ M]
    apply cfc_congr
    intro x hx
    have := hp x hx
    have : 0 < Real.sqrt (Real.sqrt x) := by positivity
    field_simp
  · rw [← cfc_mul _ _ M (cont hM.1 _) (cont hM.1 _), ← cfc_mul _ _ M (cont hM.1 _) (cont hM.1 _)]
    conv_rhs => rw [← cfc_id' ℝ M]
    apply cfc_congr
    intro x hx
    have := (hp x hx).le
    simp only
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt this]
  · intro X hX
    exact ⟨(Commute.cfc_real hX _ : _), (Commute.cfc_real hX _ : _)⟩

lemma core {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ωᵀ = -Ω) (hu : IsUnit Ω) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ, J * J = -1 ∧
      (∀ X, Ω * X = X * Ω → J * X = X * J) ∧ (Ω * J).PosDef := by
  have hMd : (Ωᴴ * Ω).PosDef :=
    PosDef.conjTranspose_mul_self Ω (mulVec_injective_iff_isUnit.mpr hu)
  have hM : Ωᴴ * Ω = -(Ω * Ω) := by
    rw [conjTranspose_eq_transpose_of_trivial, hΩ, neg_mul]
  obtain ⟨Q, W, hQt, -, hWQ, hQ4, hcomm⟩ := root4 hMd
  have hQW : Q * W = 1 := mul_eq_one_comm.mp hWQ
  have hcΩ : (Ωᴴ * Ω) * Ω = Ω * (Ωᴴ * Ω) := by rw [hM]; noncomm_ring
  have hWΩ := (hcomm Ω hcΩ).2
  refine ⟨-(Ω * (W * W)), ?_, ?_, ?_⟩
  · have e : -(Ω * Ω) = Q * Q * (Q * Q) := by rw [← hM, hQ4]
    calc -(Ω * (W * W)) * -(Ω * (W * W)) = Ω * (W * (W * Ω)) * W * W := by
          simp only [neg_mul_neg, mul_assoc]
      _ = -(-(Ω * Ω)) * W * W * W * W := by rw [hWΩ, ← mul_assoc W Ω W, hWΩ]; noncomm_ring
      _ = -1 := by
          rw [e]
          have : Q * Q * (Q * Q) * W * W * W * W = Q * (Q * (Q * (Q * W) * W) * W) * W := by
            noncomm_ring
          rw [neg_mul, neg_mul, neg_mul, neg_mul, this, hQW, mul_one, hQW, mul_one, hQW,
            mul_one, hQW]
  · intro X hX
    have hMX : (Ωᴴ * Ω) * X = X * (Ωᴴ * Ω) := by
      rw [hM, neg_mul, mul_neg, mul_assoc, hX, ← mul_assoc, hX, mul_assoc]
    have hW := (hcomm X hMX).2
    have : Ω * (W * W) * X = X * (Ω * (W * W)) := by
      rw [mul_assoc, mul_assoc, hW, ← mul_assoc W X W, hW, mul_assoc, ← mul_assoc Ω X, hX, mul_assoc]
    rw [neg_mul, mul_neg, this]
  · have : Ω * -(Ω * (W * W)) = Qᴴ * Q := by
      rw [conjTranspose_eq_transpose_of_trivial, hQt, mul_neg, ← mul_assoc, ← neg_mul, ← hM,
        ← hQ4]
      have : Q * Q * (Q * Q) * (W * W) = Q * (Q * (Q * (Q * W) * W)) := by noncomm_ring
      rw [this, hQW, mul_one, hQW, mul_one]
    rw [this]
    have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (Matrix.isUnit_det_of_right_inverse hQW)
    exact PosDef.conjTranspose_mul_self Q (mulVec_injective_iff_isUnit.mpr hQu)

lemma sympl {n : ℕ} (Ω J : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ωᵀ = -Ω) (hJ : J * J = -1)
    (hP : (Ω * J)ᵀ = Ω * J) : Jᵀ * Ω * J = Ω := by
  rw [transpose_mul, hΩ, mul_neg] at hP
  have : Jᵀ * Ω = -(Ω * J) := by rw [← hP, neg_neg]
  rw [this, neg_mul, mul_assoc, hJ]; simp

theorem main' : ∀ (n : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ),
    Ωᵀ = -Ω → IsUnit Ω.det →
    ∀ (K : Type) [Group K] [Fintype K] (ρ : K →* Matrix (Fin n) (Fin n) ℝ),
    (∀ k : K, (ρ k)ᵀ * Ω * ρ k = Ω) →
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J * J = -1 ∧
      (∀ k : K, J * ρ k = ρ k * J) ∧
      Jᵀ * Ω * J = Ω ∧
      (Ω * J).PosDef := by
  intro n Ω hΩ hdet K _ _ ρ hρ
  have hinv : ∀ k, ρ k⁻¹ * ρ k = 1 := by intro k; rw [← map_mul, inv_mul_cancel, map_one]
  have hunit : ∀ k, IsUnit (ρ k) := fun k =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (hinv k))
  have hGd : (∑ k, (ρ k)ᴴ * ρ k).PosDef := posDef_sum Finset.univ_nonempty
    (fun k _ => PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr (hunit k)))
  have hGinv : ∀ k, (ρ k)ᵀ * (∑ j, (ρ j)ᴴ * ρ j) * ρ k = ∑ j, (ρ j)ᴴ * ρ j := by
    intro k
    rw [Finset.mul_sum, Finset.sum_mul]
    have : ∀ j, (ρ k)ᵀ * ((ρ j)ᴴ * ρ j) * ρ k = (ρ (j * k))ᴴ * ρ (j * k) := by
      intro j
      rw [map_mul, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        conjTranspose_eq_transpose_of_trivial]
      simp only [mul_assoc]
    simp only [this]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun j => rfl)
  obtain ⟨Q, W, hQt, hWt, hWQ, hQ4, -⟩ := root4 hGd
  set G := ∑ j, (ρ j)ᴴ * ρ j with hG
  have hQW : Q * W = 1 := mul_eq_one_comm.mp hWQ
  set R := Q * Q with hR
  set Ri := W * W with hRi
  clear_value R Ri
  have h1 : ∀ x, Ri * (R * x) = x := by
    intro x; simp only [hR, hRi, mul_assoc]; rw [← mul_assoc W Q, hWQ, one_mul, ← mul_assoc, hWQ,
      one_mul]
  have h2 : ∀ x, R * (Ri * x) = x := by
    intro x; simp only [hR, hRi, mul_assoc]; rw [← mul_assoc Q W, hQW, one_mul, ← mul_assoc, hQW,
      one_mul]
  have hRiR : Ri * R = 1 := by simpa using h1 1
  have hRRi : R * Ri = 1 := by simpa using h2 1
  have hRt : Rᵀ = R := by rw [hR, transpose_mul, hQt]
  have hRit : Riᵀ = Ri := by rw [hRi, transpose_mul, hWt]
  have hRR : R * R = G := hQ4
  set Ω' := Ri * Ω * Ri with hΩ'
  clear_value Ω'
  have hΩ't : Ω'ᵀ = -Ω' := by
    rw [hΩ', transpose_mul, transpose_mul, hRit, hΩ]; simp [mul_assoc]
  have hRiu : IsUnit Ri := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse hRRi)
  have hΩu : IsUnit Ω := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hΩ'u : IsUnit Ω' := by rw [hΩ']; exact (hRiu.mul hΩu).mul hRiu
  obtain ⟨J', hJJ, hJc, hJP⟩ := core Ω' hΩ't hΩ'u
  have hJ2 : Ri * J' * R * (Ri * J' * R) = -1 := by
    simp only [mul_assoc, h2]; rw [← mul_assoc J', hJJ]; simp [hRiR]
  have hPd : (Ω * (Ri * J' * R)).PosDef := by
    have : Ω * (Ri * J' * R) = Rᴴ * (Ω' * J') * R := by
      rw [conjTranspose_eq_transpose_of_trivial, hRt, hΩ']; simp only [mul_assoc, h2]
    rw [this]
    have hRu : IsUnit R := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_left_inverse hRiR)
    exact hJP.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hRu)
  refine ⟨Ri * J' * R, hJ2, ?_, sympl Ω _ hΩ hJ2 ?_, hPd⟩
  · intro k
    set X := R * ρ k * Ri with hX
    have hXt : Xᵀ * X = 1 := by
      rw [hX, transpose_mul, transpose_mul, hRit, hRt]
      simp only [mul_assoc]
      rw [← mul_assoc R R, hRR, show (ρ k)ᵀ * (G * (ρ k * Ri)) = G * Ri by rw [← mul_assoc, ← mul_assoc, hGinv], ← hRR]
      simp only [mul_assoc, h1, hRRi]
    have hXs : Xᵀ * Ω' * X = Ω' := by
      rw [hX, transpose_mul, transpose_mul, hRit, hRt, hΩ']
      simp only [mul_assoc, h1, h2]
      rw [show (ρ k)ᵀ * (Ω * (ρ k * Ri)) = Ω * Ri by rw [← mul_assoc, ← mul_assoc, hρ]]
    have hXX : X * Xᵀ = 1 := mul_eq_one_comm.mp hXt
    have hcX : Ω' * X = X * Ω' := by
      calc Ω' * X = X * Xᵀ * Ω' * X := by rw [hXX, one_mul]
        _ = X * Ω' := by rw [mul_assoc X, mul_assoc X, hXs]
    have hJX := hJc X hcX
    have e1 : R * ρ k = X * R := by rw [hX]; simp only [mul_assoc, hRiR, mul_one]
    have e2 : ρ k * Ri = Ri * X := by rw [hX]; simp only [mul_assoc, h1]
    calc Ri * J' * R * ρ k = Ri * (J' * X) * R := by rw [mul_assoc, e1]; simp only [mul_assoc]
      _ = Ri * X * J' * R := by rw [hJX]; simp only [mul_assoc]
      _ = ρ k * (Ri * J' * R) := by rw [← e2]; simp only [mul_assoc]
  · rw [← conjTranspose_eq_transpose_of_trivial]; exact hPd.1

end MO282799
theorem OMA.solution : type_of% @OMA.S_mo_282799.main := by
  exact MO282799.main'
