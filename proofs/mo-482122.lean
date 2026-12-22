import OMAStatements.S_mo_482122
import Mathlib

namespace OMA.W273b

lemma star_mul_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma mul_star_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact star_mul_self_of_norm hz

lemma unitary_smul {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) (hc : ‖c‖ = 1) :
    c • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
  rw [star_smul, smul_mul_smul_comm, hw, mul_star_self_of_norm hc, one_smul]

end OMA.W273b

open OMA.W273b in
theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    unfold OMA.S_mo_482122.ψ
    apply unitary_smul w _ hw.1
    simpa using hz
  · intro w w' z z'
    unfold OMA.S_mo_482122.ψ
    rw [smul_mul_smul_comm, star_mul']
  · intro U hU
    have hdet : ‖U.det‖ = 1 := by
      have := Matrix.det_of_mem_unitary hU
      exact CStarRing.norm_of_mem_unitary this
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.det)⁻¹ (by omega : 0 < n)
    have hzn : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_inv, hdet, inv_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h1
    refine ⟨z • U, z, ⟨unitary_smul U z hU hzn, ?_⟩, hzn, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hz]
      have : U.det ≠ 0 := by
        intro h; rw [h] at hdet; simp at hdet
      field_simp
    · unfold OMA.S_mo_482122.ψ
      rw [smul_smul, star_mul_self_of_norm hzn, one_smul]
  · intro w z hw hz
    unfold OMA.S_mo_482122.ψ
    constructor
    · intro h
      have hw' : w = z • 1 := by
        rw [← h, smul_smul, mul_star_self_of_norm hz, one_smul]
      refine ⟨?_, hw'⟩
      have := hw.2
      rw [hw', Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at this
      exact this
    · rintro ⟨-, rfl⟩
      rw [smul_smul, star_mul_self_of_norm hz, one_smul]

