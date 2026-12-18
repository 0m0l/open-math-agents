import OMAStatements.S_mo_302741
import Mathlib

open Matrix Complex in
theorem OMA.P302741.scal (n : ℕ) (A U : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (c • U) * A * (c • U)ᵀ = (c ^ 2) • (U * A * Uᵀ) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

open Matrix Complex in
theorem OMA.P302741.unit (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (hU : Uᴴ * U = 1) : (c • U)ᴴ * (c • U) = 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
  have : star c * c = 1 := by
    rw [show star c = (starRingEnd ℂ) c from rfl, Complex.conj_mul', hc]; simp
  rw [this, one_smul]

open Matrix Complex in
theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hU, hd, hA⟩ ζ hζ
    have hdetU : U.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hU
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ hk.ne'
    have hdn : ‖U.det‖ = 1 := by
      have := congrArg Matrix.det hU
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
      have h2 := congrArg (fun z : ℂ => ‖z‖) this
      simp only [norm_mul, norm_star, norm_one] at h2
      nlinarith [norm_nonneg U.det]
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / U.det) hn
    have hln : ‖l‖ = 1 := by
      have h1 : ‖l‖ ^ n = 1 := by rw [← norm_pow, hl, norm_div, hζn, hdn]; norm_num
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h1
    refine ⟨l • U, d, l ^ 2, OMA.P302741.unit n U l hln hU, ?_, hd, ?_, ?_, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hl]; field_simp
    · rw [norm_pow, hln, one_pow]
    · rw [OMA.P302741.scal, hA]
    · have hE : (l • U) * A * (l • U)ᵀ = l ^ 2 • diagonal (fun i => (d i : ℂ)) := by
        rw [OMA.P302741.scal, hA]
      have hdet := congrArg Matrix.det hE
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_smul, Fintype.card_fin, hl] at hdet
      rw [← hdet]; field_simp
  · intro h
    obtain ⟨W, d, ph, hW, -, hd, hph, hE, -⟩ := h 1 (one_pow k)
    have hph0 : ph ≠ 0 := by intro h0; rw [h0, norm_zero] at hph; exact zero_ne_one hph
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq ph⁻¹ two_pos
    have hμn : ‖μ‖ = 1 := by
      have h1 : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ, norm_inv, hph, inv_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
    refine ⟨μ • W, d, OMA.P302741.unit n W μ hμn hW, hd, ?_⟩
    rw [OMA.P302741.scal, hE, smul_smul, hμ, inv_mul_cancel₀ hph0, one_smul]
