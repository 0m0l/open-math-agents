import OMAStatements.S_mo_177441

open OMA.S_mo_177441

namespace OMA.P_mo_177441

open Matrix Complex
open scoped Matrix.Norms.L2Operator

section CplxHelpers

@[simp]
lemma cplx_apply {α β : Type} (M : Matrix α β ℝ) (i : α) (j : β) :
    cplx M i j = (M i j : ℂ) := rfl

@[simp]
lemma cplx_zero {α β : Type} : cplx (0 : Matrix α β ℝ) = 0 := by
  ext i j; simp

@[simp]
lemma cplx_one {α : Type} [DecidableEq α] : cplx (1 : Matrix α α ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

@[simp]
lemma cplx_add {α β : Type} (A B : Matrix α β ℝ) :
    cplx (A + B) = cplx A + cplx B := by
  ext i j; simp

@[simp]
lemma cplx_sub {α β : Type} (A B : Matrix α β ℝ) :
    cplx (A - B) = cplx A - cplx B := by
  ext i j; simp

@[simp]
lemma cplx_neg {α β : Type} (A : Matrix α β ℝ) :
    cplx (-A) = -cplx A := by
  ext i j; simp

@[simp]
lemma cplx_mul {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    cplx (A * B) = cplx A * cplx B := by
  ext i j; simp [Matrix.mul_apply]

@[simp]
lemma cplx_conjTranspose {α β : Type} (A : Matrix α β ℝ) :
    (cplx A)ᴴ = cplx Aᵀ := by
  ext i j; simp

@[simp]
lemma cplx_diagonal {α : Type} [DecidableEq α] (d : α → ℝ) :
    cplx (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]

@[simp]
lemma cplx_submatrix {α β α' β' : Type} (A : Matrix α β ℝ) (f : α' → α) (g : β' → β) :
    cplx (A.submatrix f g) = (cplx A).submatrix f g := rfl

@[simp]
lemma cplx_fromBlocks {α β γ δ : Type} (A : Matrix α γ ℝ) (B : Matrix α δ ℝ)
    (C : Matrix β γ ℝ) (D : Matrix β δ ℝ) :
    cplx (fromBlocks A B C D) = fromBlocks (cplx A) (cplx B) (cplx C) (cplx D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

lemma cplx_lyap_diag_left {k r m : ℕ}
    (A₁ : Matrix (Fin k) (Fin r) ℝ) (A₂ : Matrix (Fin k) (Fin r) ℝ)
    (B₁ : Matrix (Fin k) (Fin m) ℝ) (B₂ : Matrix (Fin r) (Fin m) ℝ)
    (σ₁ : Fin r → ℝ) (σ : ℝ)
    (h : A₁ * diagonal σ₁ + diagonal (fun _ => σ) * A₂ + B₁ * B₂ᵀ = 0) :
    cplx A₁ * diagonal (fun i => (σ₁ i : ℂ)) + (σ : ℂ) • cplx A₂ + cplx B₁ * (cplx B₂)ᴴ = 0 := by
  ext i j
  have h0 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (congrFun h i) j)
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply] at h0
  erw [Matrix.mul_apply, Matrix.mul_apply] at h0
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.transpose_apply, Matrix.zero_apply, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_zero] at h0
  simpa [Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul] using h0

lemma cplx_lyap_diag_symm {k m : ℕ}
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℝ)
    (B₁ B₂ : Matrix (Fin k) (Fin m) ℝ) (σ : ℝ)
    (h : A₁ * diagonal (fun _ => σ) + diagonal (fun _ => σ) * A₂ + B₁ * B₂ᵀ = 0) :
    (σ : ℂ) • cplx A₁ + (σ : ℂ) • cplx A₂ + cplx B₁ * (cplx B₂)ᴴ = 0 := by
  ext i j
  have h0 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (congrFun h i) j)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.transpose_apply, Matrix.zero_apply, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_zero] at h0
  rw [mul_comm (A₁ i j : ℂ) (σ : ℂ)] at h0
  simpa [Matrix.mul_apply, smul_eq_mul] using h0

end CplxHelpers

section HurwitzHelpers

def IsHurwitzGen {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (cplx A), μ.re < 0

noncomputable def transferFnGen {α : Type} [Fintype α] [DecidableEq α] {m p : ℕ}
    (A : Matrix α α ℝ) (B : Matrix α (Fin m) ℝ) (C : Matrix (Fin p) α ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (s : ℂ) : Matrix (Fin p) (Fin m) ℂ :=
  cplx C * (s • (1 : Matrix α α ℂ) - cplx A)⁻¹ * cplx B + cplx D

lemma isUnit_imag_sub_of_isHurwitzGen {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsHurwitzGen A) (ω : ℝ) :
    IsUnit (((ω : ℂ) * Complex.I) • (1 : Matrix α α ℂ) - cplx A) := by
  set s : ℂ := (ω : ℂ) * Complex.I
  have hs : s ∉ spectrum ℂ (cplx A) := by
    intro hmem
    have hlt := hA s hmem
    have hre : s.re = 0 := by simp [s]
    linarith
  rw [spectrum.mem_iff, not_not] at hs
  simpa [Algebra.algebraMap_eq_smul_one] using hs

lemma isHurwitzGen_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {A : Matrix β β ℝ} :
    IsHurwitzGen (A.submatrix e e) ↔ IsHurwitzGen A := by
  have heq : cplx (A.submatrix e e) = (Matrix.reindexAlgEquiv ℂ ℂ e).symm (cplx A) := by
    ext i j; simp [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
  have hspec : spectrum ℂ (cplx (A.submatrix e e)) = spectrum ℂ (cplx A) := by
    rw [heq]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e).symm (cplx A)
  simp only [IsHurwitzGen, hspec]

lemma transferFnGen_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {m p : ℕ} (e : α ≃ β)
    (A : Matrix β β ℝ) (B : Matrix β (Fin m) ℝ) (C : Matrix (Fin p) β ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (s : ℂ) :
    transferFnGen (A.submatrix e e) (B.submatrix e id) (C.submatrix id e) D s =
      transferFnGen A B C D s := by
  simp only [transferFnGen, cplx_submatrix]
  have h1 : s • (1 : Matrix α α ℂ) - (cplx A).submatrix e e =
      (s • (1 : Matrix β β ℂ) - cplx A).submatrix e e := by
    ext i j; simp [Matrix.one_apply]
  rw [h1]
  have hinv : ((s • (1 : Matrix β β ℂ) - cplx A).submatrix e e)⁻¹ =
      (s • (1 : Matrix β β ℂ) - cplx A)⁻¹.submatrix e e := by
    simpa [Matrix.reindex_apply] using
      (Matrix.inv_reindex e.symm (s • (1 : Matrix β β ℂ) - cplx A)).symm
  rw [hinv]
  have hmul1 : (cplx C).submatrix id e * (s • (1 : Matrix β β ℂ) - cplx A)⁻¹.submatrix e e =
      ((cplx C) * (s • (1 : Matrix β β ℂ) - cplx A)⁻¹).submatrix id e :=
    Matrix.submatrix_mul_equiv (cplx C) (s • (1 : Matrix β β ℂ) - cplx A)⁻¹ id e e
  rw [hmul1]
  have hmul2 : ((cplx C) * (s • (1 : Matrix β β ℂ) - cplx A)⁻¹).submatrix id e *
      (cplx B).submatrix e id =
      (cplx C * (s • (1 : Matrix β β ℂ) - cplx A)⁻¹ * cplx B).submatrix id id := by
    rw [Matrix.submatrix_mul_equiv]
  rw [hmul2, Matrix.submatrix_id_id]

lemma isHurwitz_conj {n : ℕ} {A T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (hA : IsHurwitz A) : IsHurwitz (T * A * T⁻¹) := by
  have hT_det : IsUnit T.det := by rw [← Matrix.isUnit_iff_isUnit_det]; exact hT
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hTT' : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hcT : cplx T * cplx T⁻¹ = 1 := by rw [← cplx_mul, hTT, cplx_one]
  have hcT' : cplx T⁻¹ * cplx T = 1 := by rw [← cplx_mul, hTT', cplx_one]
  have hucT : IsUnit (cplx T) := ⟨⟨cplx T, cplx T⁻¹, hcT, hcT'⟩, rfl⟩
  have hucTi : IsUnit (cplx T⁻¹) := ⟨⟨cplx T⁻¹, cplx T, hcT', hcT⟩, rfl⟩
  intro μ hμ
  apply hA μ
  rw [spectrum.mem_iff] at hμ ⊢
  intro hunit
  apply hμ
  have hmul : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - cplx (T * A * T⁻¹) =
      cplx T * (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - cplx A) * cplx T⁻¹ := by
    simp only [Algebra.algebraMap_eq_smul_one, cplx_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mul_assoc (cplx T) (cplx A) (cplx T⁻¹)]
    congr 1
    rw [hcT]
  rw [hmul]
  exact (hucT.mul hunit).mul hucTi

lemma transferFn_conj {n m p : ℕ} {A T : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hT : IsUnit T) (hA : IsHurwitz A) (ω : ℝ) :
    transferFn (T * A * T⁻¹) (T * B) (C * T⁻¹) D ((ω : ℂ) * Complex.I) =
      transferFn A B C D ((ω : ℂ) * Complex.I) := by
  set s : ℂ := (ω : ℂ) * Complex.I
  have hT_det : IsUnit T.det := by rw [← Matrix.isUnit_iff_isUnit_det]; exact hT
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hTT' : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hcT : cplx T * cplx T⁻¹ = 1 := by rw [← cplx_mul, hTT, cplx_one]
  have hcT' : cplx T⁻¹ * cplx T = 1 := by rw [← cplx_mul, hTT', cplx_one]
  have hcT_inv : (cplx T)⁻¹ = cplx T⁻¹ := Matrix.inv_eq_right_inv hcT
  have hcTi_inv : (cplx T⁻¹)⁻¹ = cplx T := Matrix.inv_eq_right_inv hcT'
  have hconj : s • (1 : Matrix (Fin n) (Fin n) ℂ) - cplx (T * A * T⁻¹) =
      cplx T * (s • 1 - cplx A) * cplx T⁻¹ := by
    simp only [cplx_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mul_assoc (cplx T) (cplx A) (cplx T⁻¹)]
    congr 1
    rw [hcT]
  simp only [transferFn, hconj]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hcTi_inv, hcT_inv]
  simp only [cplx_mul]
  calc
    cplx C * cplx T⁻¹ * (cplx T * ((s • 1 - cplx A)⁻¹ * cplx T⁻¹)) * (cplx T * cplx B) + cplx D
      = cplx C * (cplx T⁻¹ * cplx T) * (s • 1 - cplx A)⁻¹ * (cplx T⁻¹ * cplx T) * cplx B + cplx D := by
        simp only [Matrix.mul_assoc]
    _ = cplx C * (s • 1 - cplx A)⁻¹ * cplx B + cplx D := by
        rw [hcT', Matrix.mul_one, Matrix.mul_one]

lemma lyapunov_conj {n m p : ℕ} {A P Q T : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hT : IsUnit T)
    (hLyapP : A * P + P * Aᵀ + B * Bᵀ = 0)
    (hLyapQ : Aᵀ * Q + Q * A + Cᵀ * C = 0)
    (hP : T * P * Tᵀ = diagonal σ)
    (hQ : (T⁻¹)ᵀ * Q * T⁻¹ = diagonal σ) :
    ((T * A * T⁻¹) * diagonal σ + diagonal σ * (T * A * T⁻¹)ᵀ + (T * B) * (T * B)ᵀ = 0) ∧
    ((T * A * T⁻¹)ᵀ * diagonal σ + diagonal σ * (T * A * T⁻¹) + (C * T⁻¹)ᵀ * (C * T⁻¹) = 0) := by
  have hT_det : IsUnit T.det := by rw [← Matrix.isUnit_iff_isUnit_det]; exact hT
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hTT' : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hTtT : Tᵀ * (T⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hTT', Matrix.transpose_one]
  refine ⟨?_, ?_⟩
  · rw [← hP]
    have h1 : (T * A * T⁻¹) * (T * P * Tᵀ) = T * (A * P) * Tᵀ := by
      calc (T * A * T⁻¹) * (T * P * Tᵀ)
        _ = T * A * (T⁻¹ * T) * P * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = T * (A * P) * Tᵀ := by rw [hTT', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : (T * P * Tᵀ) * (T * A * T⁻¹)ᵀ = T * (P * Aᵀ) * Tᵀ := by
      calc (T * P * Tᵀ) * (T * A * T⁻¹)ᵀ
        _ = (T * P * Tᵀ) * ((T⁻¹)ᵀ * (Aᵀ * Tᵀ)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = T * P * (Tᵀ * (T⁻¹)ᵀ) * Aᵀ * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = T * (P * Aᵀ) * Tᵀ := by rw [hTtT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h3 : (T * B) * (T * B)ᵀ = T * (B * Bᵀ) * Tᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, h3]
    calc T * (A * P) * Tᵀ + T * (P * Aᵀ) * Tᵀ + T * (B * Bᵀ) * Tᵀ
      _ = T * (A * P + P * Aᵀ + B * Bᵀ) * Tᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [hLyapP, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← hQ]
    have h1 : (T * A * T⁻¹)ᵀ * ((T⁻¹)ᵀ * Q * T⁻¹) = (T⁻¹)ᵀ * (Aᵀ * Q) * T⁻¹ := by
      calc (T * A * T⁻¹)ᵀ * ((T⁻¹)ᵀ * Q * T⁻¹)
        _ = ((T⁻¹)ᵀ * (Aᵀ * Tᵀ)) * ((T⁻¹)ᵀ * Q * T⁻¹) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (T⁻¹)ᵀ * Aᵀ * (Tᵀ * (T⁻¹)ᵀ) * Q * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (T⁻¹)ᵀ * (Aᵀ * Q) * T⁻¹ := by rw [hTtT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : ((T⁻¹)ᵀ * Q * T⁻¹) * (T * A * T⁻¹) = (T⁻¹)ᵀ * (Q * A) * T⁻¹ := by
      calc ((T⁻¹)ᵀ * Q * T⁻¹) * (T * A * T⁻¹)
        _ = (T⁻¹)ᵀ * Q * (T⁻¹ * T) * A * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (T⁻¹)ᵀ * (Q * A) * T⁻¹ := by rw [hTT', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h3 : (C * T⁻¹)ᵀ * (C * T⁻¹) = (T⁻¹)ᵀ * (Cᵀ * C) * T⁻¹ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, h3]
    calc (T⁻¹)ᵀ * (Aᵀ * Q) * T⁻¹ + (T⁻¹)ᵀ * (Q * A) * T⁻¹ + (T⁻¹)ᵀ * (Cᵀ * C) * T⁻¹
      _ = (T⁻¹)ᵀ * (Aᵀ * Q + Q * A + Cᵀ * C) * T⁻¹ := by
        simp only [Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [hLyapQ, Matrix.mul_zero, Matrix.zero_mul]

end HurwitzHelpers

section Part1Hurwitz

private lemma star_dotProduct_mulVec_conjTranspose {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (v : α → ℂ) (w : β → ℂ) :
    star v ⬝ᵥ (M *ᵥ w) = star (Mᴴ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma star_dotProduct_self_eq_zero_iff {α : Type} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hre : (star v ⬝ᵥ v).re = 0 := by rw [h]; simp
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at hre
    have hnorm : ∀ j, 0 ≤ (v j).re ^ 2 + (v j).im ^ 2 := fun j => by positivity
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnorm j)).mp (by
      convert hre using 2 with j; ring) i (Finset.mem_univ i)
    have hre0 : (v i).re = 0 := by nlinarith
    have him0 : (v i).im = 0 := by nlinarith
    exact Complex.ext hre0 him0
  · intro h; subst h; simp

private lemma star_dotProduct_diagonal_re {α : Type} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (v : α → ℂ) :
    (star v ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ v)).re = ∑ i, d i * ‖v i‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma star_dotProduct_diagonal_pos {α : Type} [Fintype α] [DecidableEq α]
    {d : α → ℝ} (hd : ∀ i, 0 < d i) {v : α → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ v)).re := by
  rw [star_dotProduct_diagonal_re]
  have hv' : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hv'
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _)) ?_
  refine ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩

private lemma exists_eigenvector_of_mem_spectrum {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : Fin r → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff] at hμ
  have hker : LinearMap.ker (M.toLin' - μ • LinearMap.id) ≠ ⊥ := by
    intro hbot
    rw [Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub] at hμ
    apply hμ
    rw [← Matrix.isUnit_toLin'_iff]
    have hlin : (M - μ • (1 : Matrix (Fin r) (Fin r) ℂ)).toLin' = M.toLin' - μ • LinearMap.id := by
      ext v i
      simp [Matrix.toLin'_apply]
    rw [hlin, LinearMap.isUnit_iff_ker_eq_bot]
    exact hbot
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨v, hv_ne, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.toLin'_apply, sub_eq_zero] at hv_mem
  exact hv_mem

lemma hurwitz_topLeft {r k m p : ℕ}
    (A₁₁ : Matrix (Fin r) (Fin r) ℝ) (A₁₂ : Matrix (Fin r) (Fin k) ℝ)
    (A₂₁ : Matrix (Fin k) (Fin r) ℝ) (A₂₂ : Matrix (Fin k) (Fin k) ℝ)
    (B₁ : Matrix (Fin r) (Fin m) ℝ) (B₂ : Matrix (Fin k) (Fin m) ℝ)
    (C₁ : Matrix (Fin p) (Fin r) ℝ) (C₂ : Matrix (Fin p) (Fin k) ℝ)
    (σ₁ : Fin r → ℝ) (σ₂ : Fin k → ℝ)
    (hA : IsHurwitzGen (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂))
    (hP11 : A₁₁ * diagonal σ₁ + diagonal σ₁ * A₁₁ᵀ + B₁ * B₁ᵀ = 0)
    (hP21 : A₂₁ * diagonal σ₁ + diagonal σ₂ * A₁₂ᵀ + B₂ * B₁ᵀ = 0)
    (hQ11 : A₁₁ᵀ * diagonal σ₁ + diagonal σ₁ * A₁₁ + C₁ᵀ * C₁ = 0)
    (hQ21 : A₁₂ᵀ * diagonal σ₁ + diagonal σ₂ * A₂₁ + C₂ᵀ * C₁ = 0)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j)
    (hsep : ∀ i j, σ₂ j < σ₁ i) :
    IsHurwitz A₁₁ := by
  intro μ hμ
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_mem_spectrum hμ
  set D₁ : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i => (σ₁ i : ℂ))
  set D₂ : Matrix (Fin k) (Fin k) ℂ := diagonal (fun j => (σ₂ j : ℂ))
  have hcQ11 : (cplx A₁₁)ᴴ * D₁ + D₁ * cplx A₁₁ + (cplx C₁)ᴴ * cplx C₁ = 0 := by
    have h := congrArg cplx hQ11
    simpa [cplx_add, cplx_mul, cplx_conjTranspose, cplx_diagonal, cplx_zero, D₁] using h
  have hcP11 : cplx A₁₁ * D₁ + D₁ * (cplx A₁₁)ᴴ + cplx B₁ * (cplx B₁)ᴴ = 0 := by
    have h := congrArg cplx hP11
    simpa [cplx_add, cplx_mul, cplx_conjTranspose, cplx_diagonal, cplx_zero, D₁] using h
  have hcP21 : cplx A₂₁ * D₁ + D₂ * (cplx A₁₂)ᴴ + cplx B₂ * (cplx B₁)ᴴ = 0 := by
    have h := congrArg cplx hP21
    simpa [cplx_add, cplx_mul, cplx_conjTranspose, cplx_diagonal, cplx_zero, D₁, D₂] using h
  have hcQ21 : (cplx A₁₂)ᴴ * D₁ + D₂ * cplx A₂₁ + (cplx C₂)ᴴ * cplx C₁ = 0 := by
    have h := congrArg cplx hQ21
    simpa [cplx_add, cplx_mul, cplx_conjTranspose, cplx_diagonal, cplx_zero, D₁, D₂] using h
  have hre_ident : ∀ w : Fin r → ℂ, cplx A₁₁ *ᵥ w = μ • w →
      2 * μ.re * (star w ⬝ᵥ (D₁ *ᵥ w)).re + (star (cplx C₁ *ᵥ w) ⬝ᵥ (cplx C₁ *ᵥ w)).re = 0 := by
    intro w hw
    have h0 : star w ⬝ᵥ (((cplx A₁₁)ᴴ * D₁ + D₁ * cplx A₁₁ + (cplx C₁)ᴴ * cplx C₁) *ᵥ w) = 0 := by
      rw [hcQ11, Matrix.zero_mulVec, dotProduct_zero]
    simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec] at h0
    have ha : star w ⬝ᵥ ((cplx A₁₁)ᴴ *ᵥ (D₁ *ᵥ w)) = star μ * (star w ⬝ᵥ (D₁ *ᵥ w)) := by
      rw [star_dotProduct_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose, hw]
      simp [smul_eq_mul]
    have hb : star w ⬝ᵥ (D₁ *ᵥ (cplx A₁₁ *ᵥ w)) = μ * (star w ⬝ᵥ (D₁ *ᵥ w)) := by
      rw [hw, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hc : star w ⬝ᵥ ((cplx C₁)ᴴ *ᵥ (cplx C₁ *ᵥ w)) = star (cplx C₁ *ᵥ w) ⬝ᵥ (cplx C₁ *ᵥ w) := by
      rw [star_dotProduct_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [ha, hb, hc] at h0
    have hre := congrArg Complex.re h0
    have hD_im : (star w ⬝ᵥ (D₁ *ᵥ w)).im = 0 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Complex.im_sum, Pi.star_apply, Complex.star_def,
        Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, D₁]
      exact Finset.sum_eq_zero fun i _ => by ring
    simp only [Complex.add_re, Complex.mul_re, Complex.zero_re, Complex.star_def, Complex.conj_re,
      hD_im, mul_zero, sub_zero] at hre
    linarith
  have hle : μ.re ≤ 0 := by
    have hid := hre_ident v hv_eig
    have hpos := star_dotProduct_diagonal_pos hσ₁ hv_ne
    have hCnonneg : 0 ≤ (star (cplx C₁ *ᵥ v) ⬝ᵥ (cplx C₁ *ᵥ v)).re := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      exact Finset.sum_nonneg fun i _ => by ring_nf; positivity
    nlinarith
  by_contra hnot
  have hμre : μ.re = 0 := le_antisymm hle (not_lt.mp hnot)
  have hμstar : star μ = -μ := by
    apply Complex.ext
    · simp [hμre]
    · simp
  let V : Submodule ℂ (Fin r → ℂ) := LinearMap.ker ((cplx A₁₁).toLin' - μ • LinearMap.id)
  have hmem_V : ∀ w : Fin r → ℂ, w ∈ V ↔ cplx A₁₁ *ᵥ w = μ • w := by
    intro w
    simp [V, LinearMap.mem_ker, Matrix.toLin'_apply, sub_eq_zero]
  have hvV : v ∈ V := (hmem_V v).mpr hv_eig
  haveI : Nontrivial V := ⟨⟨⟨v, hvV⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
  have hC_zero : ∀ w ∈ V, cplx C₁ *ᵥ w = 0 := by
    intro w hw
    have hid := hre_ident w ((hmem_V w).mp hw)
    rw [hμre, mul_zero, zero_mul, zero_add] at hid
    have hC0 : star (cplx C₁ *ᵥ w) ⬝ᵥ (cplx C₁ *ᵥ w) = 0 := by
      apply Complex.ext
      · exact hid
      · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_eq_zero fun i _ => by ring
    exact (star_dotProduct_self_eq_zero_iff _).mp hC0
  have hinv_D1sq : ∀ w ∈ V, (D₁ * D₁) *ᵥ w ∈ V := by
    intro w hw
    have hw_eig := (hmem_V w).mp hw
    have hCw := hC_zero w hw
    have hy_eig : (cplx A₁₁)ᴴ *ᵥ (D₁ *ᵥ w) = (-μ) • (D₁ *ᵥ w) := by
      have h0 := congrArg (· *ᵥ w) hcQ11
      simp only [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hCw,
        Matrix.mulVec_zero, add_zero, hw_eig, Matrix.mulVec_smul] at h0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    set y := D₁ *ᵥ w
    have hy_zero : (cplx B₁)ᴴ *ᵥ y = 0 := by
      have h0 : star y ⬝ᵥ ((cplx A₁₁ * D₁ + D₁ * (cplx A₁₁)ᴴ + cplx B₁ * (cplx B₁)ᴴ) *ᵥ y) = 0 := by
        rw [hcP11, Matrix.zero_mulVec, dotProduct_zero]
      simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec] at h0
      have ha : star y ⬝ᵥ (cplx A₁₁ *ᵥ (D₁ *ᵥ y)) = μ * (star y ⬝ᵥ (D₁ *ᵥ y)) := by
        calc star y ⬝ᵥ (cplx A₁₁ *ᵥ (D₁ *ᵥ y))
          _ = star ((cplx A₁₁)ᴴ *ᵥ y) ⬝ᵥ (D₁ *ᵥ y) := by
            rw [star_dotProduct_mulVec_conjTranspose]
          _ = star ((-μ) • y) ⬝ᵥ (D₁ *ᵥ y) := by rw [hy_eig]
          _ = star (-μ) * (star y ⬝ᵥ (D₁ *ᵥ y)) := by simp [smul_eq_mul]
          _ = μ * (star y ⬝ᵥ (D₁ *ᵥ y)) := by rw [star_neg, hμstar, neg_neg]
      have hb : star y ⬝ᵥ (D₁ *ᵥ ((cplx A₁₁)ᴴ *ᵥ y)) = (-μ) * (star y ⬝ᵥ (D₁ *ᵥ y)) := by
        rw [hy_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hc : star y ⬝ᵥ (cplx B₁ *ᵥ ((cplx B₁)ᴴ *ᵥ y)) =
          star ((cplx B₁)ᴴ *ᵥ y) ⬝ᵥ ((cplx B₁)ᴴ *ᵥ y) := by
        rw [star_dotProduct_mulVec_conjTranspose]
      rw [ha, hb, hc] at h0
      have hsum : star ((cplx B₁)ᴴ *ᵥ y) ⬝ᵥ ((cplx B₁)ᴴ *ᵥ y) = 0 := by
        linear_combination h0
      exact (star_dotProduct_self_eq_zero_iff _).mp hsum
    have h0 := congrArg (· *ᵥ y) hcP11
    simp only [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hy_zero,
      Matrix.mulVec_zero, add_zero, hy_eig, neg_smul] at h0
    rw [hmem_V]
    have hdd : cplx A₁₁ *ᵥ (D₁ *ᵥ y) = - (D₁ *ᵥ (-(μ • y))) := eq_neg_of_add_eq_zero_left h0
    simpa [y, Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_neg] using hdd
  let TV : Module.End ℂ V :=
    { toFun := fun x => ⟨(D₁ * D₁) *ᵥ x.1, hinv_D1sq x.1 x.2⟩
      map_add' := fun x y => by ext; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext; simp [Matrix.mulVec_smul] }
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue TV
  obtain ⟨v₀_sub, hv₀_eig, hv₀_ne⟩ := hν.exists_hasEigenvector
  set v₀ : Fin r → ℂ := v₀_sub.1
  have hv₀_mem : v₀ ∈ V := v₀_sub.2
  have hv₀_ne' : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  have hv₀_Dsq : (D₁ * D₁) *ᵥ v₀ = ν • v₀ :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv₀_eig)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, v₀ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv₀_ne' (funext h)
  have hν_eq : ν = (σ₁ i₀ : ℂ) ^ 2 := by
    have hcoord := congrFun hv₀_Dsq i₀
    simp only [D₁, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at hcoord
    rw [← sq] at hcoord
    exact mul_right_cancel₀ hi₀ hcoord.symm
  set s₀ : ℂ := (σ₁ i₀ : ℂ)
  have hs₀_ne : s₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ₁ i₀).ne'
  have hv₀_D : D₁ *ᵥ v₀ = s₀ • v₀ := by
    ext i
    have hcoord := congrFun hv₀_Dsq i
    rw [hν_eq] at hcoord
    simp only [D₁, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at hcoord ⊢
    by_cases hi : v₀ i = 0
    · simp [hi]
    · have hsq : ((σ₁ i : ℂ) - s₀) * ((σ₁ i : ℂ) + s₀) = 0 := by
        linear_combination mul_right_cancel₀ hi hcoord
      have hplus : (σ₁ i : ℂ) + s₀ ≠ 0 := by
        rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
        linarith [hσ₁ i, hσ₁ i₀]
      have hdiff : (σ₁ i : ℂ) - s₀ = 0 := (mul_eq_zero.mp hsq).resolve_right hplus
      rw [sub_eq_zero.mp hdiff]
  have hv₀_A11 : cplx A₁₁ *ᵥ v₀ = μ • v₀ := (hmem_V v₀).mp hv₀_mem
  have hv₀_C1 : cplx C₁ *ᵥ v₀ = 0 := hC_zero v₀ hv₀_mem
  have hv₀_B1 : (cplx B₁)ᴴ *ᵥ v₀ = 0 := by
    have hy_eig : (cplx A₁₁)ᴴ *ᵥ (D₁ *ᵥ v₀) = (-μ) • (D₁ *ᵥ v₀) := by
      have h0 := congrArg (· *ᵥ v₀) hcQ11
      simp only [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hv₀_C1,
        Matrix.mulVec_zero, add_zero, hv₀_A11, Matrix.mulVec_smul] at h0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    have h0 : star (D₁ *ᵥ v₀) ⬝ᵥ ((cplx A₁₁ * D₁ + D₁ * (cplx A₁₁)ᴴ + cplx B₁ * (cplx B₁)ᴴ) *ᵥ (D₁ *ᵥ v₀)) = 0 := by
      rw [hcP11, Matrix.zero_mulVec, dotProduct_zero]
    set y := D₁ *ᵥ v₀
    simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec] at h0
    have ha : star y ⬝ᵥ (cplx A₁₁ *ᵥ (D₁ *ᵥ y)) = μ * (star y ⬝ᵥ (D₁ *ᵥ y)) := by
      rw [star_dotProduct_mulVec_conjTranspose, hy_eig]
      simp [smul_eq_mul, hμstar]
    have hb : star y ⬝ᵥ (D₁ *ᵥ ((cplx A₁₁)ᴴ *ᵥ y)) = (-μ) * (star y ⬝ᵥ (D₁ *ᵥ y)) := by
      rw [hy_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hc : star y ⬝ᵥ (cplx B₁ *ᵥ ((cplx B₁)ᴴ *ᵥ y)) =
        star ((cplx B₁)ᴴ *ᵥ y) ⬝ᵥ ((cplx B₁)ᴴ *ᵥ y) := by
      rw [star_dotProduct_mulVec_conjTranspose]
    rw [ha, hb, hc] at h0
    have hsum : star ((cplx B₁)ᴴ *ᵥ y) ⬝ᵥ ((cplx B₁)ᴴ *ᵥ y) = 0 := by linear_combination h0
    have hyB : (cplx B₁)ᴴ *ᵥ y = 0 := (star_dotProduct_self_eq_zero_iff _).mp hsum
    rw [show y = s₀ • v₀ from hv₀_D, Matrix.mulVec_smul] at hyB
    exact (smul_eq_zero.mp hyB).resolve_left hs₀_ne
  have hP21_v0 : s₀ • (cplx A₂₁ *ᵥ v₀) + D₂ *ᵥ ((cplx A₁₂)ᴴ *ᵥ v₀) = 0 := by
    have h0 := congrArg (· *ᵥ v₀) hcP21
    simpa [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← cplx_conjTranspose,
      hv₀_D, hv₀_B1, Matrix.mulVec_smul] using h0
  have hQ21_v0 : s₀ • ((cplx A₁₂)ᴴ *ᵥ v₀) + D₂ *ᵥ (cplx A₂₁ *ᵥ v₀) = 0 := by
    have h0 := congrArg (· *ᵥ v₀) hcQ21
    simpa [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hv₀_D, hv₀_C1,
      Matrix.mulVec_smul] using h0
  have hA21_v0 : cplx A₂₁ *ᵥ v₀ = 0 := by
    have hcomb : (s₀ ^ 2) • (cplx A₂₁ *ᵥ v₀) - (D₂ * D₂) *ᵥ (cplx A₂₁ *ᵥ v₀) = 0 := by
      have h1 := congrArg (s₀ • ·) hP21_v0
      have h2 := congrArg (D₂ *ᵥ ·) hQ21_v0
      simp only [smul_add, smul_smul, smul_zero, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1 h2
      have h1' : (s₀ ^ 2) • (cplx A₂₁ *ᵥ v₀) + s₀ • ((D₂ * (cplx A₁₂)ᴴ) *ᵥ v₀) = 0 := by
        simpa [sq] using h1
      have h2' : s₀ • ((D₂ * (cplx A₁₂)ᴴ) *ᵥ v₀) + (D₂ * D₂) *ᵥ (cplx A₂₁ *ᵥ v₀) = 0 := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using h2
      calc (s₀ ^ 2) • (cplx A₂₁ *ᵥ v₀) - (D₂ * D₂) *ᵥ (cplx A₂₁ *ᵥ v₀)
        _ = ((s₀ ^ 2) • (cplx A₂₁ *ᵥ v₀) + s₀ • ((D₂ * (cplx A₁₂)ᴴ) *ᵥ v₀)) -
            (s₀ • ((D₂ * (cplx A₁₂)ᴴ) *ᵥ v₀) + (D₂ * D₂) *ᵥ (cplx A₂₁ *ᵥ v₀)) := by abel
        _ = 0 - 0 := by rw [h1', h2']
        _ = 0 := sub_zero 0
    ext j
    have hcoord := congrFun hcomb j
    simp only [D₂, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    have hdiff : s₀ ^ 2 - (σ₂ j : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      have hlt := hsep i₀ j
      have hp := hσ₂ j
      nlinarith
    have hfact : (s₀ ^ 2 - (σ₂ j : ℂ) ^ 2) * (cplx A₂₁ *ᵥ v₀) j = 0 := by
      linear_combination hcoord
    exact (mul_eq_zero.mp hfact).resolve_left hdiff
  let u : Fin r ⊕ Fin k → ℂ := Sum.elim v₀ 0
  have hu_ne : u ≠ 0 := fun h => hv₀_ne' (funext fun i => congrFun h (Sum.inl i))
  have hu_eig : cplx (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) *ᵥ u = μ • u := by
    rw [cplx_fromBlocks, Matrix.fromBlocks_mulVec]
    ext x
    rcases x with i | j
    · simp [u, hv₀_A11]
    · simp [u, hA21_v0]
  have hmem_full : μ ∈ spectrum ℂ (cplx (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    have h0 : (μ • (1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) -
        cplx (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) *ᵥ u = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu_eig, sub_self]
    obtain ⟨U, hU⟩ := hunit
    have hu0 : u = 0 := by
      have := congrArg (U⁻¹.val *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact hu_ne hu0
  have hlt := hA μ hmem_full
  linarith

end Part1Hurwitz

section Part2Bound

lemma norm_schur_bound {k m p : ℕ}
    (H : Matrix (Fin k) (Fin k) ℂ) (Bhat : Matrix (Fin k) (Fin m) ℂ)
    (Chat : Matrix (Fin p) (Fin k) ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hH : IsUnit H)
    (hB : Bhat * Bhatᴴ = (σ : ℂ) • (H + Hᴴ))
    (hC : Chatᴴ * Chat = (σ : ℂ) • (H + Hᴴ)) :
    ‖Chat * H⁻¹ * Bhat‖ ≤ 2 * σ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  set M := Chat * H⁻¹ * Bhat
  have hH_det : IsUnit H.det := by rw [← Matrix.isUnit_iff_isUnit_det]; exact hH
  set uvec : Fin m → ℂ := u.ofLp
  set xvec : Fin k → ℂ := H⁻¹ *ᵥ (Bhat *ᵥ uvec)
  have hx_eq : H *ᵥ xvec = Bhat *ᵥ uvec := by
    dsimp [xvec]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_det, Matrix.one_mulVec]
  set yvec : Fin p → ℂ := Chat *ᵥ xvec
  set zvec : Fin m → ℂ := Bhatᴴ *ᵥ xvec
  have hy_eq : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin p) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap M u).ofLp = yvec := by
    simp [M, yvec, xvec, Matrix.mulVec_mulVec, Matrix.mul_assoc, uvec]
  set y : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 yvec
  set z : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 zvec
  have hy_norm_eq : ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin p) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap M u‖ = ‖y‖ := by
    rw [← WithLp.ofLp_toLp (p := 2) yvec] at hy_eq
    have : (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin p) (n := Fin m)).trans
        LinearMap.toContinuousLinearMap M u = y := by
      ext i; exact congrFun hy_eq i
    rw [this]
  rw [hy_norm_eq]
  have hy_sq : ((‖y‖ ^ 2 : ℝ) : ℂ) = star yvec ⬝ᵥ yvec := by
    rw [EuclideanSpace.norm_sq_eq y, Complex.ofReal_sum]
    simp only [y, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp; ring
  have hz_sq : ((‖z‖ ^ 2 : ℝ) : ℂ) = star zvec ⬝ᵥ zvec := by
    rw [EuclideanSpace.norm_sq_eq z, Complex.ofReal_sum]
    simp only [z, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp; ring
  have hy_dot : star yvec ⬝ᵥ yvec = (σ : ℂ) * (star xvec ⬝ᵥ ((H + Hᴴ) *ᵥ xvec)) := by
    dsimp [yvec]
    calc star (Chat *ᵥ xvec) ⬝ᵥ (Chat *ᵥ xvec)
      _ = star xvec ⬝ᵥ (Chatᴴ *ᵥ (Chat *ᵥ xvec)) := by
        conv_lhs => rw [← Matrix.conjTranspose_conjTranspose Chat]
        rw [← star_dotProduct_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose]
      _ = star xvec ⬝ᵥ ((Chatᴴ * Chat) *ᵥ xvec) := by rw [Matrix.mulVec_mulVec]
      _ = (σ : ℂ) * (star xvec ⬝ᵥ ((H + Hᴴ) *ᵥ xvec)) := by
        rw [hC, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hz_dot : star zvec ⬝ᵥ zvec = (σ : ℂ) * (star xvec ⬝ᵥ ((H + Hᴴ) *ᵥ xvec)) := by
    dsimp [zvec]
    calc star (Bhatᴴ *ᵥ xvec) ⬝ᵥ (Bhatᴴ *ᵥ xvec)
      _ = star xvec ⬝ᵥ (Bhat *ᵥ (Bhatᴴ *ᵥ xvec)) := by
        rw [← star_dotProduct_mulVec_conjTranspose]
      _ = star xvec ⬝ᵥ ((Bhat * Bhatᴴ) *ᵥ xvec) := by rw [Matrix.mulVec_mulVec]
      _ = (σ : ℂ) * (star xvec ⬝ᵥ ((H + Hᴴ) *ᵥ xvec)) := by
        rw [hB, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm_yz : ‖z‖ = ‖y‖ := by
    have hsq : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
      have hc : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
        rw [hz_sq, hy_sq, hz_dot, hy_dot]
      exact Complex.ofReal_injective hc
    nlinarith [norm_nonneg z, norm_nonneg y]
  have hinner_eq : (inner ℂ u z).re * (2 * σ) = ‖y‖ ^ 2 := by
    have hin : inner ℂ u z = star uvec ⬝ᵥ zvec := by
      simp [PiLp.inner_apply, dotProduct, uvec, z, RCLike.inner_apply, mul_comm]
    have h1 : star uvec ⬝ᵥ zvec = star xvec ⬝ᵥ (Hᴴ *ᵥ xvec) := by
      dsimp [zvec]
      rw [star_dotProduct_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose, ← hx_eq]
      conv_lhs => rw [← Matrix.conjTranspose_conjTranspose H]
      rw [← star_dotProduct_mulVec_conjTranspose]
    have hconj : star (star uvec ⬝ᵥ zvec) = star zvec ⬝ᵥ uvec := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    have h2 : star zvec ⬝ᵥ uvec = star xvec ⬝ᵥ (H *ᵥ xvec) := by
      dsimp [zvec]
      rw [← star_dotProduct_mulVec_conjTranspose, hx_eq]
    have hsum : (2 * (inner ℂ u z).re : ℂ) = star xvec ⬝ᵥ ((H + Hᴴ) *ᵥ xvec) := by
      have hre2 : (2 * (inner ℂ u z).re : ℂ) = inner ℂ u z + star (inner ℂ u z) := by
        rw [Complex.star_def]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re]
          ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.conj_im]
          ring
      rw [hre2, hin, hconj, h1, h2, Matrix.add_mulVec, dotProduct_add, add_comm]
    have hmul : ((2 * σ * (inner ℂ u z).re : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [hy_sq, hy_dot, ← hsum]
      push_cast
      ring
    have hreal : 2 * σ * (inner ℂ u z).re = ‖y‖ ^ 2 := Complex.ofReal_injective hmul
    nlinarith
  have hcs : (inner ℂ u z).re ≤ ‖u‖ * ‖z‖ := by simpa using re_inner_le_norm (𝕜 := ℂ) u z
  have hsq_le : ‖y‖ ^ 2 ≤ 2 * σ * ‖u‖ * ‖y‖ := by
    calc ‖y‖ ^ 2 = (inner ℂ u z).re * (2 * σ) := hinner_eq.symm
      _ ≤ (‖u‖ * ‖z‖) * (2 * σ) := mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = 2 * σ * ‖u‖ * ‖y‖ := by rw [hnorm_yz]; ring
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    nlinarith

private lemma mul_fromBlocks_mul {r k m p : ℕ}
    (C : Matrix (Fin p) (Fin r ⊕ Fin k) ℂ)
    (M₁₁ : Matrix (Fin r) (Fin r) ℂ) (M₁₂ : Matrix (Fin r) (Fin k) ℂ)
    (M₂₁ : Matrix (Fin k) (Fin r) ℂ) (M₂₂ : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ) :
    C * fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * B =
      C.submatrix id Sum.inl * M₁₁ * B.submatrix Sum.inl id +
      C.submatrix id Sum.inl * M₁₂ * B.submatrix Sum.inr id +
      C.submatrix id Sum.inr * M₂₁ * B.submatrix Sum.inl id +
      C.submatrix id Sum.inr * M₂₂ * B.submatrix Sum.inr id := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.submatrix_apply,
    id_eq, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  abel

lemma step_error_bound {r k m p : ℕ}
    (A₁₁ : Matrix (Fin r) (Fin r) ℝ) (A₁₂ : Matrix (Fin r) (Fin k) ℝ)
    (A₂₁ : Matrix (Fin k) (Fin r) ℝ) (A₂₂ : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin r ⊕ Fin k) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ)
    (σ₁ : Fin r → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hA : IsHurwitzGen (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂))
    (hA11 : IsHurwitz A₁₁)
    (hP11 : A₁₁ * diagonal σ₁ + diagonal σ₁ * A₁₁ᵀ +
      B.submatrix Sum.inl id * (B.submatrix Sum.inl id)ᵀ = 0)
    (hP21 : A₂₁ * diagonal σ₁ + diagonal (fun _ => σ) * A₁₂ᵀ +
      B.submatrix Sum.inr id * (B.submatrix Sum.inl id)ᵀ = 0)
    (hP22 : A₂₂ * diagonal (fun _ => σ) + diagonal (fun _ => σ) * A₂₂ᵀ +
      B.submatrix Sum.inr id * (B.submatrix Sum.inr id)ᵀ = 0)
    (hQ11 : A₁₁ᵀ * diagonal σ₁ + diagonal σ₁ * A₁₁ +
      (C.submatrix id Sum.inl)ᵀ * C.submatrix id Sum.inl = 0)
    (hQ21 : A₁₂ᵀ * diagonal σ₁ + diagonal (fun _ => σ) * A₂₁ +
      (C.submatrix id Sum.inr)ᵀ * C.submatrix id Sum.inl = 0)
    (hQ22 : A₂₂ᵀ * diagonal (fun _ => σ) + diagonal (fun _ => σ) * A₂₂ +
      (C.submatrix id Sum.inr)ᵀ * C.submatrix id Sum.inr = 0)
    (ω : ℝ) :
    ‖transferFnGen (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) B C D ((ω : ℂ) * Complex.I) -
      transferFn A₁₁ (B.submatrix Sum.inl id) (C.submatrix id Sum.inl) D ((ω : ℂ) * Complex.I)‖ ≤ 2 * σ := by
  set s : ℂ := (ω : ℂ) * Complex.I
  set B₁ := B.submatrix Sum.inl id
  set B₂ := B.submatrix Sum.inr id
  set C₁ := C.submatrix id Sum.inl
  set C₂ := C.submatrix id Sum.inr
  have hs_star : star s = -s := by simp [s]
  set M₁₁ : Matrix (Fin r) (Fin r) ℂ := s • 1 - cplx A₁₁
  set M₁₂ : Matrix (Fin r) (Fin k) ℂ := -cplx A₁₂
  set M₂₁ : Matrix (Fin k) (Fin r) ℂ := -cplx A₂₁
  set M₂₂ : Matrix (Fin k) (Fin k) ℂ := s • 1 - cplx A₂₂
  have hM_eq : s • (1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) -
      cplx (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    rw [cplx_fromBlocks]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [M₁₁, M₁₂, M₂₁, M₂₂, Matrix.one_apply]
  have hM_unit : IsUnit (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) := by
    rw [← hM_eq]
    exact isUnit_imag_sub_of_isHurwitzGen hA ω
  have hM11_unit : IsUnit M₁₁ := isUnit_imag_sub_of_isHurwitzGen hA11 ω
  obtain ⟨iM⟩ := hM_unit.nonempty_invertible
  obtain ⟨iM11⟩ := hM11_unit.nonempty_invertible
  let _ := iM
  let _ := iM11
  let iΔ : Invertible (M₂₂ - M₂₁ * ⅟M₁₁ * M₁₂) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible M₁₁ M₁₂ M₂₁ M₂₂
  set Φ₁ : Matrix (Fin r) (Fin r) ℂ := M₁₁⁻¹
  set Δ : Matrix (Fin k) (Fin k) ℂ := s • 1 - cplx A₂₂ - cplx A₂₁ * Φ₁ * cplx A₁₂
  have hΔ_eq : M₂₂ - M₂₁ * ⅟M₁₁ * M₁₂ = Δ := by
    rw [invOf_eq_nonsing_inv]
    simp only [M₁₂, M₂₁, M₂₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rfl
  have hΔ_unit : IsUnit Δ := by
    rw [← hΔ_eq]
    exact isUnit_of_invertible _
  have hinv_blocks : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)⁻¹ =
      fromBlocks (Φ₁ + Φ₁ * cplx A₁₂ * Δ⁻¹ * cplx A₂₁ * Φ₁) (Φ₁ * cplx A₁₂ * Δ⁻¹)
        (Δ⁻¹ * cplx A₂₁ * Φ₁) Δ⁻¹ := by
    rw [← invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq M₁₁ M₁₂ M₂₁ M₂₂]
    simp only [invOf_eq_nonsing_inv]
    simp only [M₁₂, M₂₁, Φ₁, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rfl
  set Chat : Matrix (Fin p) (Fin k) ℂ := cplx C₂ + cplx C₁ * Φ₁ * cplx A₁₂
  set Bhat : Matrix (Fin k) (Fin m) ℂ := cplx B₂ + cplx A₂₁ * Φ₁ * cplx B₁
  have hdiff_eq : transferFnGen (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) B C D s -
      transferFn A₁₁ B₁ C₁ D s = Chat * Δ⁻¹ * Bhat := by
    simp only [transferFnGen, transferFn, hM_eq, hinv_blocks]
    rw [mul_fromBlocks_mul]
    simp only [cplx_submatrix, B₁, C₁]
    have h1 : cplx C₁ * (Φ₁ + Φ₁ * cplx A₁₂ * Δ⁻¹ * cplx A₂₁ * Φ₁) * cplx B₁ +
        cplx C₁ * (Φ₁ * cplx A₁₂ * Δ⁻¹) * cplx B₂ +
        cplx C₂ * (Δ⁻¹ * cplx A₂₁ * Φ₁) * cplx B₁ +
        cplx C₂ * Δ⁻¹ * cplx B₂ + cplx D - (cplx C₁ * Φ₁ * cplx B₁ + cplx D) =
        (cplx C₂ + cplx C₁ * Φ₁ * cplx A₁₂) * Δ⁻¹ * (cplx B₂ + cplx A₂₁ * Φ₁ * cplx B₁) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    exact h1
  rw [hdiff_eq]
  set D₁ : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i => (σ₁ i : ℂ))
  have hD1_herm : D₁ᴴ = D₁ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D₁]
    · simp [D₁, h, Ne.symm h]
  have hΦ1_mul : Φ₁ * M₁₁ = 1 := by
    dsimp [Φ₁]; rw [← invOf_eq_nonsing_inv, invOf_mul_self]
  have hmul_Φ1 : M₁₁ * Φ₁ = 1 := by
    dsimp [Φ₁]; rw [← invOf_eq_nonsing_inv, mul_invOf_self]
  have hM11H_mul : M₁₁ᴴ * Φ₁ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hΦ1_mul, Matrix.conjTranspose_one]
  have hΦ1H_mul : Φ₁ᴴ * M₁₁ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hmul_Φ1, Matrix.conjTranspose_one]
  have hcP11 : cplx A₁₁ * D₁ + D₁ * (cplx A₁₁)ᴴ + cplx B₁ * (cplx B₁)ᴴ = 0 := by
    simpa [cplx_add, cplx_mul, cplx_conjTranspose, cplx_diagonal, cplx_zero, D₁] using
      congrArg cplx hP11
  have hcQ11 : (cplx A₁₁)ᴴ * D₁ + D₁ * cplx A₁₁ + (cplx C₁)ᴴ * cplx C₁ = 0 := by
    simpa [cplx_add, cplx_mul, cplx_conjTranspose, cplx_diagonal, cplx_zero, D₁] using
      congrArg cplx hQ11
  have hcP21 : cplx A₂₁ * D₁ + (σ : ℂ) • (cplx A₁₂)ᴴ + cplx B₂ * (cplx B₁)ᴴ = 0 := by
    simpa [cplx_conjTranspose] using cplx_lyap_diag_left A₂₁ A₁₂ᵀ B₂ B₁ σ₁ σ hP21
  have hcP22 : (σ : ℂ) • cplx A₂₂ + (σ : ℂ) • (cplx A₂₂)ᴴ + cplx B₂ * (cplx B₂)ᴴ = 0 := by
    simpa [cplx_conjTranspose] using cplx_lyap_diag_symm A₂₂ A₂₂ᵀ B₂ B₂ σ hP22
  have hcQ21 : (cplx A₁₂)ᴴ * D₁ + (σ : ℂ) • cplx A₂₁ + (cplx C₂)ᴴ * cplx C₁ = 0 := by
    have h := cplx_lyap_diag_left A₁₂ᵀ A₂₁ C₂ᵀ C₁ᵀ σ₁ σ (by simpa [Matrix.transpose_transpose] using hQ21)
    simpa [cplx_conjTranspose, Matrix.conjTranspose_conjTranspose] using h
  have hcQ22 : (σ : ℂ) • (cplx A₂₂)ᴴ + (σ : ℂ) • cplx A₂₂ + (cplx C₂)ᴴ * cplx C₂ = 0 := by
    have h := cplx_lyap_diag_symm A₂₂ᵀ A₂₂ C₂ᵀ C₂ᵀ σ (by simpa [Matrix.transpose_transpose] using hQ22)
    simpa [cplx_conjTranspose, Matrix.conjTranspose_conjTranspose] using h
  have hM11H : M₁₁ᴴ = (-s) • 1 - (cplx A₁₁)ᴴ := by
    simp [M₁₁, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hs_star]
  have hBB11 : cplx B₁ * (cplx B₁)ᴴ = M₁₁ * D₁ + D₁ * M₁₁ᴴ := by
    have h1 : M₁₁ * D₁ + D₁ * M₁₁ᴴ = -(cplx A₁₁ * D₁ + D₁ * (cplx A₁₁)ᴴ) := by
      calc M₁₁ * D₁ + D₁ * M₁₁ᴴ
        _ = (s • 1 - cplx A₁₁) * D₁ + D₁ * ((-s) • 1 - (cplx A₁₁)ᴴ) := by rw [hM11H]
        _ = (s • D₁ - cplx A₁₁ * D₁) + ((-s) • D₁ - D₁ * (cplx A₁₁)ᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
        _ = -(cplx A₁₁ * D₁ + D₁ * (cplx A₁₁)ᴴ) := by
          rw [neg_smul]; abel
    rw [h1]
    exact eq_neg_of_add_eq_zero_right hcP11
  have hCC11 : (cplx C₁)ᴴ * cplx C₁ = M₁₁ᴴ * D₁ + D₁ * M₁₁ := by
    have h1 : M₁₁ᴴ * D₁ + D₁ * M₁₁ = -((cplx A₁₁)ᴴ * D₁ + D₁ * cplx A₁₁) := by
      calc M₁₁ᴴ * D₁ + D₁ * M₁₁
        _ = ((-s) • 1 - (cplx A₁₁)ᴴ) * D₁ + D₁ * (s • 1 - cplx A₁₁) := by rw [hM11H]
        _ = ((-s) • D₁ - (cplx A₁₁)ᴴ * D₁) + (s • D₁ - D₁ * cplx A₁₁) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
        _ = -((cplx A₁₁)ᴴ * D₁ + D₁ * cplx A₁₁) := by
          rw [neg_smul]; abel
    rw [h1]
    exact eq_neg_of_add_eq_zero_right hcQ11
  have hΦBBΦ : Φ₁ * cplx B₁ * (cplx B₁)ᴴ * Φ₁ᴴ = D₁ * Φ₁ᴴ + Φ₁ * D₁ := by
    calc Φ₁ * cplx B₁ * (cplx B₁)ᴴ * Φ₁ᴴ
      _ = Φ₁ * (cplx B₁ * (cplx B₁)ᴴ) * Φ₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = Φ₁ * (M₁₁ * D₁ + D₁ * M₁₁ᴴ) * Φ₁ᴴ := by rw [hBB11]
      _ = (Φ₁ * M₁₁) * D₁ * Φ₁ᴴ + Φ₁ * D₁ * (M₁₁ᴴ * Φ₁ᴴ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = D₁ * Φ₁ᴴ + Φ₁ * D₁ := by rw [hΦ1_mul, hM11H_mul, Matrix.one_mul, Matrix.mul_one]
  have hΦCCΦ : Φ₁ᴴ * (cplx C₁)ᴴ * cplx C₁ * Φ₁ = D₁ * Φ₁ + Φ₁ᴴ * D₁ := by
    calc Φ₁ᴴ * (cplx C₁)ᴴ * cplx C₁ * Φ₁
      _ = Φ₁ᴴ * ((cplx C₁)ᴴ * cplx C₁) * Φ₁ := by simp only [Matrix.mul_assoc]
      _ = Φ₁ᴴ * (M₁₁ᴴ * D₁ + D₁ * M₁₁) * Φ₁ := by rw [hCC11]
      _ = (Φ₁ᴴ * M₁₁ᴴ) * D₁ * Φ₁ + Φ₁ᴴ * D₁ * (M₁₁ * Φ₁) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = D₁ * Φ₁ + Φ₁ᴴ * D₁ := by rw [hΦ1H_mul, hmul_Φ1, Matrix.one_mul, Matrix.mul_one]
  have hΔ_sum : Δ + Δᴴ = -cplx A₂₂ - (cplx A₂₂)ᴴ -
      cplx A₂₁ * Φ₁ * cplx A₁₂ - (cplx A₁₂)ᴴ * Φ₁ᴴ * (cplx A₂₁)ᴴ := by
    have hΔH : Δᴴ = (-s) • 1 - (cplx A₂₂)ᴴ - (cplx A₁₂)ᴴ * Φ₁ᴴ * (cplx A₂₁)ᴴ := by
      simp only [Δ, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hs_star,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hΔH]
    dsimp [Δ]
    simp only [neg_smul]
    abel
  have hBhat_eq : Bhat * Bhatᴴ = (σ : ℂ) • (Δ + Δᴴ) := by
    have h22 : cplx B₂ * (cplx B₂)ᴴ = -((σ : ℂ) • cplx A₂₂ + (σ : ℂ) • (cplx A₂₂)ᴴ) :=
      eq_neg_of_add_eq_zero_right hcP22
    have h21 : cplx B₂ * (cplx B₁)ᴴ = -(cplx A₂₁ * D₁ + (σ : ℂ) • (cplx A₁₂)ᴴ) :=
      eq_neg_of_add_eq_zero_right hcP21
    have h12 : cplx B₁ * (cplx B₂)ᴴ = -(D₁ * (cplx A₂₁)ᴴ + (σ : ℂ) • cplx A₁₂) := by
      have h := congrArg Matrix.conjTranspose h21
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, hD1_herm] using h
    calc Bhat * Bhatᴴ
      _ = (cplx B₂ + cplx A₂₁ * Φ₁ * cplx B₁) * ((cplx B₂)ᴴ + (cplx B₁)ᴴ * Φ₁ᴴ * (cplx A₂₁)ᴴ) := by
        simp [Bhat, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = cplx B₂ * (cplx B₂)ᴴ + (cplx B₂ * (cplx B₁)ᴴ) * Φ₁ᴴ * (cplx A₂₁)ᴴ +
          cplx A₂₁ * Φ₁ * (cplx B₁ * (cplx B₂)ᴴ) +
          cplx A₂₁ * (Φ₁ * cplx B₁ * (cplx B₁)ᴴ * Φ₁ᴴ) * (cplx A₂₁)ᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
      _ = -((σ : ℂ) • cplx A₂₂ + (σ : ℂ) • (cplx A₂₂)ᴴ) +
          (-(cplx A₂₁ * D₁ + (σ : ℂ) • (cplx A₁₂)ᴴ)) * Φ₁ᴴ * (cplx A₂₁)ᴴ +
          cplx A₂₁ * Φ₁ * (-(D₁ * (cplx A₂₁)ᴴ + (σ : ℂ) • cplx A₁₂)) +
          cplx A₂₁ * (D₁ * Φ₁ᴴ + Φ₁ * D₁) * (cplx A₂₁)ᴴ := by
        rw [h22, h21, h12, hΦBBΦ]
      _ = (σ : ℂ) • (Δ + Δᴴ) := by
        rw [hΔ_sum]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_neg, Matrix.mul_assoc]
        abel
  have hChat_eq : Chatᴴ * Chat = (σ : ℂ) • (Δ + Δᴴ) := by
    have h22 : (cplx C₂)ᴴ * cplx C₂ = -((σ : ℂ) • (cplx A₂₂)ᴴ + (σ : ℂ) • cplx A₂₂) :=
      eq_neg_of_add_eq_zero_right hcQ22
    have h21 : (cplx C₂)ᴴ * cplx C₁ = -((cplx A₁₂)ᴴ * D₁ + (σ : ℂ) • cplx A₂₁) :=
      eq_neg_of_add_eq_zero_right hcQ21
    have h12 : (cplx C₁)ᴴ * cplx C₂ = -(D₁ * cplx A₁₂ + (σ : ℂ) • (cplx A₂₁)ᴴ) := by
      have h := congrArg Matrix.conjTranspose h21
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, hD1_herm] using h
    calc Chatᴴ * Chat
      _ = ((cplx C₂)ᴴ + (cplx A₁₂)ᴴ * Φ₁ᴴ * (cplx C₁)ᴴ) * (cplx C₂ + cplx C₁ * Φ₁ * cplx A₁₂) := by
        simp [Chat, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (cplx C₂)ᴴ * cplx C₂ + ((cplx C₂)ᴴ * cplx C₁) * Φ₁ * cplx A₁₂ +
          (cplx A₁₂)ᴴ * Φ₁ᴴ * ((cplx C₁)ᴴ * cplx C₂) +
          (cplx A₁₂)ᴴ * (Φ₁ᴴ * (cplx C₁)ᴴ * cplx C₁ * Φ₁) * cplx A₁₂ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
      _ = -((σ : ℂ) • (cplx A₂₂)ᴴ + (σ : ℂ) • cplx A₂₂) +
          (-((cplx A₁₂)ᴴ * D₁ + (σ : ℂ) • cplx A₂₁)) * Φ₁ * cplx A₁₂ +
          (cplx A₁₂)ᴴ * Φ₁ᴴ * (-(D₁ * cplx A₁₂ + (σ : ℂ) • (cplx A₂₁)ᴴ)) +
          (cplx A₁₂)ᴴ * (D₁ * Φ₁ + Φ₁ᴴ * D₁) * cplx A₁₂ := by
        rw [h22, h21, h12, hΦCCΦ]
      _ = (σ : ℂ) • (Δ + Δᴴ) := by
        rw [hΔ_sum]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_neg, Matrix.mul_assoc]
        abel
  exact norm_schur_bound Δ Bhat Chat σ hσ hΔ_unit hBhat_eq hChat_eq

end Part2Bound

section Induction

private def splitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hr)).toEquiv

private lemma splitEquiv_inl {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    splitEquiv hr (Sum.inl i) = Fin.castLE hr i := by
  ext; simp [splitEquiv]

private lemma splitEquiv_inr {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    (splitEquiv hr (Sum.inr j)).1 = r + j.1 := by
  simp [splitEquiv]

lemma balanced_trunc_aux {m p : ℕ} : ∀ (n r : ℕ) (hr : r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (σ : Fin n → ℝ),
    IsHurwitz A →
    A * diagonal σ + diagonal σ * Aᵀ + B * Bᵀ = 0 →
    Aᵀ * diagonal σ + diagonal σ * A + Cᵀ * C = 0 →
    Antitone σ →
    (∀ i, 0 < σ i) →
    (∀ i j : Fin n, (i : ℕ) < r → r ≤ (j : ℕ) → σ j < σ i) →
    IsHurwitz (truncA r hr A) ∧
    ∀ ω : ℝ,
      ‖transferFn A B C D ((ω : ℂ) * Complex.I) -
          transferFn (truncA r hr A) (truncB r hr B) (truncC r hr C) D
            ((ω : ℂ) * Complex.I)‖ ≤ errorBound σ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr A B C D σ hA hP hQ hAnti hPos hsep
    by_cases hr_eq : r = n
    · subst hr_eq
      have hA_eq : truncA r hr A = A := by
        ext i j; simp [truncA]
      have hB_eq : truncB r hr B = B := by
        ext i j; simp [truncB]
      have hC_eq : truncC r hr C = C := by
        ext i j; simp [truncC]
      rw [hA_eq, hB_eq, hC_eq]
      refine ⟨hA, fun ω => ?_⟩
      rw [sub_self, norm_zero]
      simp only [errorBound]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hPos i).le)
    · have hr_lt : r < n := lt_of_le_of_ne hr hr_eq
      have hn_pos : 0 < n := Nat.zero_lt_of_lt hr_lt
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
      set s_min : ℝ := σ last
      have hs_min_pos : 0 < s_min := hPos last
      let S : Finset ℕ := (Finset.range n).filter (fun k => ∀ j : Fin n, k ≤ j.1 → σ j = s_min)
      have hlast_mem : n - 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.sub_lt hn_pos zero_lt_one, fun j hj => ?_⟩
        have hj_eq : j = last := Fin.ext (by simp [last]; omega)
        rw [hj_eq]
      have hS_ne : S.Nonempty := ⟨n - 1, hlast_mem⟩
      set r' : ℕ := S.min' hS_ne
      have hr'_mem : r' ∈ S := Finset.min'_mem S hS_ne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hr'_mem
      have hr'_lt : r' < n := hr'_mem.1
      have hr'_le : r' ≤ n := hr'_lt.le
      have hr'_eq_min : ∀ j : Fin n, r' ≤ j.1 → σ j = s_min := hr'_mem.2
      have hr_le_r' : r ≤ r' := by
        by_contra hlt
        push Not at hlt
        have h1 := hsep ⟨r', hr'_lt⟩ last hlt (by simp [last]; omega)
        have h2 := hr'_eq_min ⟨r', hr'_lt⟩ le_rfl
        linarith
      have hsep' : ∀ i j : Fin n, (i : ℕ) < r' → r' ≤ (j : ℕ) → σ j < σ i := by
        intro i j hi hj
        rw [hr'_eq_min j hj]
        have hle_last : s_min ≤ σ i := hAnti (show i ≤ last from by simp [Fin.le_def, last]; omega)
        refine lt_of_le_of_ne hle_last ?_
        intro heq
        have hi_mem : i.1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨i.2, fun t ht => ?_⟩
          have ht1 : σ t ≤ σ i := hAnti ht
          have ht2 : s_min ≤ σ t := hAnti (show t ≤ last from by simp [Fin.le_def, last]; omega)
          linarith
        have := Finset.min'_le S i.1 hi_mem
        omega
      let k := n - r'
      let e := splitEquiv hr'_le
      let Ae := A.submatrix e e
      let Be := B.submatrix e id
      let Ce := C.submatrix id e
      let σe := σ ∘ e
      let A₁₁ := truncA r' hr'_le A
      let A₁₂ := Ae.toBlocks₁₂
      let A₂₁ := Ae.toBlocks₂₁
      let A₂₂ := Ae.toBlocks₂₂
      have hA11_eq : Ae.toBlocks₁₁ = A₁₁ := by
        ext i j; simp [Ae, A₁₁, truncA, Matrix.toBlocks₁₁, e, splitEquiv_inl]
      have hAe_blocks : Ae = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
        rw [← hA11_eq]
        exact (Matrix.fromBlocks_toBlocks Ae).symm
      have hAe_hurw : IsHurwitzGen Ae := (isHurwitzGen_submatrix e).mpr hA
      rw [hAe_blocks] at hAe_hurw
      have hPe : Ae * diagonal σe + diagonal σe * Aeᵀ + Be * Beᵀ = 0 := by
        have h1 : (A * diagonal σ).submatrix e e + (diagonal σ * Aᵀ).submatrix e e +
            (B * Bᵀ).submatrix e e = 0 := by
          ext i j
          simpa using congrFun (congrFun hP (e i)) (e j)
        have hm1 : (A * diagonal σ).submatrix e e = Ae * diagonal σe := by
          rw [← Matrix.submatrix_mul_equiv A (diagonal σ) e e e]
          congr 1
          ext i j; simp [Matrix.diagonal_apply, σe]
        have hm2 : (diagonal σ * Aᵀ).submatrix e e = diagonal σe * Aeᵀ := by
          rw [← Matrix.submatrix_mul_equiv (diagonal σ) Aᵀ e e e]
          congr 1
          ext i j; simp [Matrix.diagonal_apply, σe]
        have hm3 : (B * Bᵀ).submatrix e e = Be * Beᵀ := by
          rw [← Matrix.submatrix_mul_equiv B Bᵀ e (Equiv.refl (Fin m)) e]
          rfl
        rwa [hm1, hm2, hm3] at h1
      have hQe : Aeᵀ * diagonal σe + diagonal σe * Ae + Ceᵀ * Ce = 0 := by
        have h1 : (Aᵀ * diagonal σ).submatrix e e + (diagonal σ * A).submatrix e e +
            (Cᵀ * C).submatrix e e = 0 := by
          ext i j
          simpa using congrFun (congrFun hQ (e i)) (e j)
        have hm1 : (Aᵀ * diagonal σ).submatrix e e = Aeᵀ * diagonal σe := by
          rw [← Matrix.submatrix_mul_equiv Aᵀ (diagonal σ) e e e]
          congr 1
          ext i j; simp [Matrix.diagonal_apply, σe]
        have hm2 : (diagonal σ * A).submatrix e e = diagonal σe * Ae := by
          rw [← Matrix.submatrix_mul_equiv (diagonal σ) A e e e]
          congr 1
          ext i j; simp [Matrix.diagonal_apply, σe]
        have hm3 : (Cᵀ * C).submatrix e e = Ceᵀ * Ce := by
          rw [← Matrix.submatrix_mul_equiv Cᵀ C e (Equiv.refl (Fin p)) e]
          rfl
        rwa [hm1, hm2, hm3] at h1
      let σ₁ : Fin r' → ℝ := fun i => σ (Fin.castLE hr'_le i)
      let σ₂ : Fin k → ℝ := fun _ => s_min
      have hσe_blocks : diagonal σe = fromBlocks (diagonal σ₁) 0 0 (diagonal σ₂) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · simp [Matrix.diagonal_apply, σe, σ₁, e, splitEquiv_inl]
        · simp
        · simp
        · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Sum.inr.injEq, σe, σ₂]
          split_ifs with h
          · subst h; exact hr'_eq_min (e (Sum.inr i)) (by simp [e, splitEquiv_inr])
          · rfl
      have hBe_blocks : Be * Beᵀ = fromBlocks
          (Be.submatrix Sum.inl id * (Be.submatrix Sum.inl id)ᵀ)
          (Be.submatrix Sum.inl id * (Be.submatrix Sum.inr id)ᵀ)
          (Be.submatrix Sum.inr id * (Be.submatrix Sum.inl id)ᵀ)
          (Be.submatrix Sum.inr id * (Be.submatrix Sum.inr id)ᵀ) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [Matrix.mul_apply]
      have hCe_blocks : Ceᵀ * Ce = fromBlocks
          ((Ce.submatrix id Sum.inl)ᵀ * Ce.submatrix id Sum.inl)
          ((Ce.submatrix id Sum.inl)ᵀ * Ce.submatrix id Sum.inr)
          ((Ce.submatrix id Sum.inr)ᵀ * Ce.submatrix id Sum.inl)
          ((Ce.submatrix id Sum.inr)ᵀ * Ce.submatrix id Sum.inr) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [Matrix.mul_apply]
      rw [hAe_blocks, hσe_blocks, hBe_blocks] at hPe
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_add] at hPe
      rw [hAe_blocks, hσe_blocks, hCe_blocks] at hQe
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_add] at hQe
      have hP11 : A₁₁ * diagonal σ₁ + diagonal σ₁ * A₁₁ᵀ +
          Be.submatrix Sum.inl id * (Be.submatrix Sum.inl id)ᵀ = 0 :=
        congrArg Matrix.toBlocks₁₁ hPe
      have hP21 : A₂₁ * diagonal σ₁ + diagonal σ₂ * A₁₂ᵀ +
          Be.submatrix Sum.inr id * (Be.submatrix Sum.inl id)ᵀ = 0 :=
        congrArg Matrix.toBlocks₂₁ hPe
      have hP22 : A₂₂ * diagonal σ₂ + diagonal σ₂ * A₂₂ᵀ +
          Be.submatrix Sum.inr id * (Be.submatrix Sum.inr id)ᵀ = 0 :=
        congrArg Matrix.toBlocks₂₂ hPe
      have hQ11 : A₁₁ᵀ * diagonal σ₁ + diagonal σ₁ * A₁₁ +
          (Ce.submatrix id Sum.inl)ᵀ * Ce.submatrix id Sum.inl = 0 :=
        congrArg Matrix.toBlocks₁₁ hQe
      have hQ21 : A₁₂ᵀ * diagonal σ₁ + diagonal σ₂ * A₂₁ +
          (Ce.submatrix id Sum.inr)ᵀ * Ce.submatrix id Sum.inl = 0 :=
        congrArg Matrix.toBlocks₂₁ hQe
      have hQ22 : A₂₂ᵀ * diagonal σ₂ + diagonal σ₂ * A₂₂ +
          (Ce.submatrix id Sum.inr)ᵀ * Ce.submatrix id Sum.inr = 0 :=
        congrArg Matrix.toBlocks₂₂ hQe
      have hA₁₁_hurw : IsHurwitz A₁₁ :=
        hurwitz_topLeft A₁₁ A₁₂ A₂₁ A₂₂ (Be.submatrix Sum.inl id) (Be.submatrix Sum.inr id)
          (Ce.submatrix id Sum.inl) (Ce.submatrix id Sum.inr) σ₁ σ₂ hAe_hurw
          hP11 hP21 hQ11 hQ21 (fun i => hPos _) (fun _ => hs_min_pos)
          (fun i j => by
            dsimp [σ₁, σ₂]
            rw [← hr'_eq_min (e (Sum.inr j)) (by simp [e, splitEquiv_inr])]
            exact hsep' (Fin.castLE hr'_le i) (e (Sum.inr j)) i.2 (by simp [e, splitEquiv_inr]))
      have hB1_eq : Be.submatrix Sum.inl id = truncB r' hr'_le B := by
        ext i j; simp [Be, truncB, e, splitEquiv_inl]
      have hC1_eq : Ce.submatrix id Sum.inl = truncC r' hr'_le C := by
        ext i j; simp [Ce, truncC, e, splitEquiv_inl]
      have hih := ih r' hr'_lt r hr_le_r' A₁₁ (truncB r' hr'_le B) (truncC r' hr'_le C) D σ₁
        hA₁₁_hurw (by simpa [hB1_eq] using hP11) (by simpa [hC1_eq] using hQ11)
        (fun i j hij => hAnti hij) (fun i => hPos _)
        (fun i j hi hj => hsep (Fin.castLE hr'_le i) (Fin.castLE hr'_le j) hi hj)
      have htruncA : truncA r hr_le_r' A₁₁ = truncA r hr A := by
        ext i j; simp [truncA, A₁₁]
      have htruncB : truncB r hr_le_r' (truncB r' hr'_le B) = truncB r hr B := by
        ext i j; simp [truncB]
      have htruncC : truncC r hr_le_r' (truncC r' hr'_le C) = truncC r hr C := by
        ext i j; simp [truncC]
      refine ⟨?_, fun ω => ?_⟩
      · rw [← htruncA]; exact hih.1
      · rw [← htruncA, ← htruncB, ← htruncC]
        have hstep := step_error_bound A₁₁ A₁₂ A₂₁ A₂₂ Be Ce D σ₁ s_min hs_min_pos
          hAe_hurw hA₁₁_hurw hP11 hP21 hP22 hQ11 hQ21 hQ22 ω
        have htf_eq : transferFnGen (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) Be Ce D ((ω : ℂ) * Complex.I) =
            transferFn A B C D ((ω : ℂ) * Complex.I) := by
          rw [← hAe_blocks]
          exact transferFnGen_submatrix e A B C D ((ω : ℂ) * Complex.I)
        rw [htf_eq, hB1_eq, hC1_eq] at hstep
        have hih_bd := hih.2 ω
        have htri : ‖transferFn A B C D ((ω : ℂ) * Complex.I) -
            transferFn (truncA r hr_le_r' A₁₁) (truncB r hr_le_r' (truncB r' hr'_le B))
              (truncC r hr_le_r' (truncC r' hr'_le C)) D ((ω : ℂ) * Complex.I)‖ ≤
            2 * s_min + errorBound σ₁ r := by
          calc _ = ‖(transferFn A B C D ((ω : ℂ) * Complex.I) -
                transferFn A₁₁ (truncB r' hr'_le B) (truncC r' hr'_le C) D ((ω : ℂ) * Complex.I)) +
              (transferFn A₁₁ (truncB r' hr'_le B) (truncC r' hr'_le C) D ((ω : ℂ) * Complex.I) -
                transferFn (truncA r hr_le_r' A₁₁) (truncB r hr_le_r' (truncB r' hr'_le B))
                  (truncC r hr_le_r' (truncC r' hr'_le C)) D ((ω : ℂ) * Complex.I))‖ := by
                congr 1; abel
            _ ≤ ‖transferFn A B C D ((ω : ℂ) * Complex.I) -
                  transferFn A₁₁ (truncB r' hr'_le B) (truncC r' hr'_le C) D ((ω : ℂ) * Complex.I)‖ +
                ‖transferFn A₁₁ (truncB r' hr'_le B) (truncC r' hr'_le C) D ((ω : ℂ) * Complex.I) -
                  transferFn (truncA r hr_le_r' A₁₁) (truncB r hr_le_r' (truncB r' hr'_le B))
                    (truncC r hr_le_r' (truncC r' hr'_le C)) D ((ω : ℂ) * Complex.I)‖ :=
              norm_add_le _ _
            _ ≤ 2 * s_min + errorBound σ₁ r := add_le_add hstep hih_bd
        refine htri.trans ?_
        simp only [errorBound]
        have hsum_split :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i) =
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < r'), σ i) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => r' ≤ (i : ℕ)), σ i) := by
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ))) (fun i : Fin n => (i : ℕ) < r')]
          congr 1
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp [Finset.mem_filter]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            constructor
            · intro h; exact h.2
            · intro h; exact ⟨le_trans hr_le_r' h, h⟩
        have hsum1 :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < r'), σ i) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin r' => r ≤ (i : ℕ)), σ₁ i := by
          refine Finset.sum_bij (fun (i : Fin n) hi => ⟨i.1, (Finset.mem_filter.mp hi).2.2⟩)
            ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi.1
          · intro i₁ _ i₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨Fin.castLE hr'_le j, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hj, j.2⟩
          · intro i hi; rfl
        have hsum2 : s_min ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => r' ≤ (i : ℕ)), σ i := by
          have hmem : last ∈ Finset.univ.filter (fun i : Fin n => r' ≤ (i : ℕ)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]
            omega
          exact Finset.single_le_sum (fun i _ => (hPos i).le) hmem
        rw [hsum_split, hsum1]
        linarith

end Induction

end OMA.P_mo_177441

theorem OMA.solution : type_of% @OMA.S_mo_177441.main := by
  intro n m p A B C D P Q T σ r hr hA hLyapP hLyapQ hT hP hQ hAnti hPos hsep
  have hAbal : IsHurwitz (T * A * T⁻¹) := OMA.P_mo_177441.isHurwitz_conj hT hA
  have hLyap := OMA.P_mo_177441.lyapunov_conj hT hLyapP hLyapQ hP hQ
  have hres := OMA.P_mo_177441.balanced_trunc_aux n r hr (T * A * T⁻¹) (T * B) (C * T⁻¹) D σ
    hAbal hLyap.1 hLyap.2 hAnti hPos hsep
  refine ⟨hres.1, fun ω => ?_⟩
  rw [← OMA.P_mo_177441.transferFn_conj B C D hT hA ω]
  exact hres.2 ω
