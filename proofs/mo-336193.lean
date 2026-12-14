import OMAStatements.S_mo_336193
import Mathlib

open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace OMA.P_mo_336193

open OMA.S_mo_336193

private lemma unitaryPart_add_hermitianPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    unitaryPart M + hermitianPart M = M := by
  simp only [unitaryPart, hermitianPart, ← smul_add]
  have h : (M - Mᴴ) + (M + Mᴴ) = (2 : ℝ) • M := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

private lemma unitaryPart_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (unitaryPart M)ᴴ = - unitaryPart M := by
  simp only [unitaryPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, star_trivial, ← smul_neg, neg_sub]

private lemma hermitianPart_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianPart M)ᴴ = hermitianPart M := by
  simp only [hermitianPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, star_trivial, add_comm]

private lemma matrixCommutator_conjTranspose {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    (matrixCommutator M N)ᴴ = - matrixCommutator (Mᴴ) (Nᴴ) := by
  simp only [matrixCommutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, neg_sub]

private lemma matrixCommutator_add_left {n : ℕ} (M₁ M₂ N : Matrix (Fin n) (Fin n) ℂ) :
    matrixCommutator (M₁ + M₂) N = matrixCommutator M₁ N + matrixCommutator M₂ N := by
  simp only [matrixCommutator, add_mul, mul_add]
  abel

private lemma matrixCommutator_add_right {n : ℕ} (M N₁ N₂ : Matrix (Fin n) (Fin n) ℂ) :
    matrixCommutator M (N₁ + N₂) = matrixCommutator M N₁ + matrixCommutator M N₂ := by
  simp only [matrixCommutator, add_mul, mul_add]
  abel

private noncomputable def conjTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        simp [Matrix.conjTranspose_smul] }

private noncomputable def unitaryPartCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - conjTransposeCLM n)

private noncomputable def hermitianPartCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + conjTransposeCLM n)

private lemma unitaryPartCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    unitaryPartCLM n M = unitaryPart M := by
  simp [unitaryPartCLM, conjTransposeCLM, unitaryPart]

private lemma hermitianPartCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPartCLM n M = hermitianPart M := by
  simp [hermitianPartCLM, conjTransposeCLM, hermitianPart]

private lemma fderivWithin_comp_clm {d n : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    (L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    {f : Coordinates d → Matrix (Fin n) (Fin n) ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {x : Coordinates d} (hx : x ∈ U) (v : Coordinates d) :
    fderivWithin ℝ (fun y => L (f y)) U x v = L (fderivWithin ℝ f U x v) := by
  have hdiff : DifferentiableWithinAt ℝ f U x :=
    (hf.differentiableOn (by simp)) x hx
  have hhas : HasFDerivWithinAt (fun y => L (f y)) (L.comp (fderivWithin ℝ f U x)) U x :=
    L.hasFDerivWithinAt.comp x hdiff.hasFDerivWithinAt (Set.mapsTo_univ _ _)
  rw [hhas.fderivWithin (hU.uniqueDiffWithinAt hx)]
  rfl

private lemma exteriorDerivative_unitary {d n : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {A : Coefficients d n} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    {x : Coordinates d} (hx : x ∈ U) (i j : Fin d) :
    exteriorDerivative U (fun k y => unitaryPart (A k y)) x i j =
      unitaryPart (exteriorDerivative U A x i j) := by
  have hB : ∀ k, (fun y => unitaryPart (A k y)) = (fun y => unitaryPartCLM n (A k y)) :=
    fun k => funext fun y => (unitaryPartCLM_apply (A k y)).symm
  simp only [exteriorDerivative, hB]
  rw [fderivWithin_comp_clm hU (unitaryPartCLM n) (hA j) hx,
    fderivWithin_comp_clm hU (unitaryPartCLM n) (hA i) hx,
    ← map_sub, unitaryPartCLM_apply]

private lemma exteriorDerivative_hermitian {d n : ℕ} {U : Set (Coordinates d)} (hU : IsOpen U)
    {A : Coefficients d n} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    {x : Coordinates d} (hx : x ∈ U) (i j : Fin d) :
    exteriorDerivative U (fun k y => hermitianPart (A k y)) x i j =
      hermitianPart (exteriorDerivative U A x i j) := by
  have hφ : ∀ k, (fun y => hermitianPart (A k y)) = (fun y => hermitianPartCLM n (A k y)) :=
    fun k => funext fun y => (hermitianPartCLM_apply (A k y)).symm
  simp only [exteriorDerivative, hφ]
  rw [fderivWithin_comp_clm hU (hermitianPartCLM n) (hA j) hx,
    fderivWithin_comp_clm hU (hermitianPartCLM n) (hA i) hx,
    ← map_sub, hermitianPartCLM_apply]

end OMA.P_mo_336193

theorem OMA.solution : type_of% @OMA.S_mo_336193.main := by
  intro d n U hU A hA B φ
  have hsplit : ∀ x ∈ U, ∀ i j,
      (OMA.S_mo_336193.curvature U B x i j +
        OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x)) +
      OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j =
      OMA.S_mo_336193.curvature U A x i j := by
    intro x hx i j
    simp only [OMA.S_mo_336193.curvature, OMA.S_mo_336193.covariantExteriorDerivative]
    have hex : OMA.S_mo_336193.exteriorDerivative U B x i j +
        OMA.S_mo_336193.exteriorDerivative U φ x i j =
        OMA.S_mo_336193.exteriorDerivative U A x i j := by
      dsimp only [B, φ]
      rw [OMA.P_mo_336193.exteriorDerivative_unitary hU hA hx,
        OMA.P_mo_336193.exteriorDerivative_hermitian hU hA hx,
        OMA.P_mo_336193.unitaryPart_add_hermitianPart]
    have hcomm : OMA.S_mo_336193.matrixCommutator (B i x) (B j x) +
        OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x) +
        (OMA.S_mo_336193.matrixCommutator (B i x) (φ j x) +
        OMA.S_mo_336193.matrixCommutator (φ i x) (B j x)) =
        OMA.S_mo_336193.matrixCommutator (A i x) (A j x) := by
      have hAi : B i x + φ i x = A i x := OMA.P_mo_336193.unitaryPart_add_hermitianPart (A i x)
      have hAj : B j x + φ j x = A j x := OMA.P_mo_336193.unitaryPart_add_hermitianPart (A j x)
      rw [← hAi, ← hAj, OMA.P_mo_336193.matrixCommutator_add_left,
        OMA.P_mo_336193.matrixCommutator_add_right, OMA.P_mo_336193.matrixCommutator_add_right]
      abel
    rw [← hex, ← hcomm]
    abel
  have hS_skew : ∀ x ∈ U, ∀ i j,
      (OMA.S_mo_336193.curvature U B x i j +
        OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x))ᴴ =
      -(OMA.S_mo_336193.curvature U B x i j +
        OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x)) := by
    intro x hx i j
    simp only [OMA.S_mo_336193.curvature, Matrix.conjTranspose_add]
    have h1 : (OMA.S_mo_336193.exteriorDerivative U B x i j)ᴴ =
        -OMA.S_mo_336193.exteriorDerivative U B x i j := by
      dsimp only [B]
      rw [OMA.P_mo_336193.exteriorDerivative_unitary hU hA hx,
        OMA.P_mo_336193.unitaryPart_conjTranspose]
    have h2 : (OMA.S_mo_336193.matrixCommutator (B i x) (B j x))ᴴ =
        -OMA.S_mo_336193.matrixCommutator (B i x) (B j x) := by
      rw [OMA.P_mo_336193.matrixCommutator_conjTranspose]
      dsimp only [B]
      rw [OMA.P_mo_336193.unitaryPart_conjTranspose, OMA.P_mo_336193.unitaryPart_conjTranspose]
      simp [OMA.S_mo_336193.matrixCommutator]
    have h3 : (OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x))ᴴ =
        -OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x) := by
      rw [OMA.P_mo_336193.matrixCommutator_conjTranspose]
      dsimp only [φ]
      rw [OMA.P_mo_336193.hermitianPart_conjTranspose, OMA.P_mo_336193.hermitianPart_conjTranspose]
    rw [h1, h2, h3]
    abel
  have hH_herm : ∀ x ∈ U, ∀ i j,
      (OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j)ᴴ =
      OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j := by
    intro x hx i j
    simp only [OMA.S_mo_336193.covariantExteriorDerivative, Matrix.conjTranspose_add]
    have h1 : (OMA.S_mo_336193.exteriorDerivative U φ x i j)ᴴ =
        OMA.S_mo_336193.exteriorDerivative U φ x i j := by
      dsimp only [φ]
      rw [OMA.P_mo_336193.exteriorDerivative_hermitian hU hA hx,
        OMA.P_mo_336193.hermitianPart_conjTranspose]
    have h2 : (OMA.S_mo_336193.matrixCommutator (B i x) (φ j x))ᴴ =
        OMA.S_mo_336193.matrixCommutator (B i x) (φ j x) := by
      rw [OMA.P_mo_336193.matrixCommutator_conjTranspose]
      dsimp only [B, φ]
      rw [OMA.P_mo_336193.unitaryPart_conjTranspose, OMA.P_mo_336193.hermitianPart_conjTranspose]
      simp [OMA.S_mo_336193.matrixCommutator]
      abel
    have h3 : (OMA.S_mo_336193.matrixCommutator (φ i x) (B j x))ᴴ =
        OMA.S_mo_336193.matrixCommutator (φ i x) (B j x) := by
      rw [OMA.P_mo_336193.matrixCommutator_conjTranspose]
      dsimp only [B, φ]
      rw [OMA.P_mo_336193.unitaryPart_conjTranspose, OMA.P_mo_336193.hermitianPart_conjTranspose]
      simp [OMA.S_mo_336193.matrixCommutator]
      abel
    rw [h1, h2, h3]
  constructor
  · intro hF
    constructor
    · intro x hx i j
      have hsum : _ = (0 : Matrix (Fin n) (Fin n) ℂ) := (hsplit x hx i j).trans (hF x hx i j)
      have hconj : (OMA.S_mo_336193.curvature U B x i j +
          OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x) +
          OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j)ᴴ = 0 := by
        rw [hsum, Matrix.conjTranspose_zero]
      rw [Matrix.conjTranspose_add, hS_skew x hx i j, hH_herm x hx i j] at hconj
      have h2S : (2 : ℂ) • (OMA.S_mo_336193.curvature U B x i j +
          OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x)) = 0 := by
        calc (2 : ℂ) • (OMA.S_mo_336193.curvature U B x i j +
              OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x))
            = (OMA.S_mo_336193.curvature U B x i j +
                OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x) +
                OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j) -
              (-(OMA.S_mo_336193.curvature U B x i j +
                OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x)) +
                OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j) := by
              rw [two_smul]
              abel
          _ = 0 - 0 := by rw [hsum, hconj]
          _ = 0 := sub_zero 0
      exact (smul_eq_zero.mp h2S).resolve_left two_ne_zero
    · intro x hx i j
      have hsum : _ = (0 : Matrix (Fin n) (Fin n) ℂ) := (hsplit x hx i j).trans (hF x hx i j)
      have hconj : (OMA.S_mo_336193.curvature U B x i j +
          OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x) +
          OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j)ᴴ = 0 := by
        rw [hsum, Matrix.conjTranspose_zero]
      rw [Matrix.conjTranspose_add, hS_skew x hx i j, hH_herm x hx i j] at hconj
      have h2H : (2 : ℂ) • OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j = 0 := by
        calc (2 : ℂ) • OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j
            = (OMA.S_mo_336193.curvature U B x i j +
                OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x) +
                OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j) +
              (-(OMA.S_mo_336193.curvature U B x i j +
                OMA.S_mo_336193.matrixCommutator (φ i x) (φ j x)) +
                OMA.S_mo_336193.covariantExteriorDerivative U B φ x i j) := by
              rw [two_smul]
              abel
          _ = 0 + 0 := by rw [hsum, hconj]
          _ = 0 := add_zero 0
      exact (smul_eq_zero.mp h2H).resolve_left two_ne_zero
  · rintro ⟨hS, hH⟩ x hx i j
    rw [← hsplit x hx i j, hS x hx i j, hH x hx i j, add_zero]
