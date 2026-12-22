import OMAReductions.R_mo_442655_R1_H2_R1

namespace MO442655Q32
open Matrix OMA.S_mo_442655

theorem euclid_sq {n : ℕ} (x : Fin n → ℂ) : euclid x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  unfold euclid
  rw [EuclideanSpace.norm_sq_eq]

theorem col_norm {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    ∑ i, ‖(U : Mat n) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ i, ‖(U : Mat n) i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
  exact_mod_cast h2

theorem euclid_single {n : ℕ} (j : Fin n) (c : ℂ) (hc : ‖c‖ = 1) :
    euclid (Pi.single j c : Fin n → ℂ) = 1 := by
  have h := euclid_sq (Pi.single j c : Fin n → ℂ)
  have h2 : ∑ i, ‖(Pi.single j c : Fin n → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [hc]
    · intro b _ hb; simp [hb]
    · simp
  rw [h2] at h
  have h0 : 0 ≤ euclid (Pi.single j c : Fin n → ℂ) := norm_nonneg _
  nlinarith

theorem H1 : ∀ n : ℕ, 2 ≤ n → Even n → ∀ m ∈ radii n, Real.sqrt 2 ≤ m := by
  intro n hn _ m hm
  obtain ⟨hm0, U, V, hUV⟩ := hm
  let j : Fin n := ⟨0, by omega⟩
  have h1 := hUV (Pi.single j 1)
  have h2 := hUV (Pi.single j Complex.I)
  rw [euclid_single j 1 (by simp), mul_one] at h1
  rw [euclid_single j Complex.I (by simp), mul_one] at h2
  set y1 := (U : Mat n) *ᵥ (Pi.single j 1) - (V : Mat n) *ᵥ star (Pi.single j 1 : Fin n → ℂ)
  set y2 := (U : Mat n) *ᵥ (Pi.single j Complex.I) - (V : Mat n) *ᵥ star (Pi.single j Complex.I : Fin n → ℂ)
  have hy1 : ∀ i, y1 i = (U : Mat n) i j - (V : Mat n) i j := by
    intro i; simp [y1, Pi.star_single, Matrix.mulVec_single]
  have hy2 : ∀ i, y2 i = Complex.I * ((U : Mat n) i j + (V : Mat n) i j) := by
    intro i; simp [y2, Pi.star_single, Matrix.mulVec_single]; ring
  have hsum : euclid y1 ^ 2 + euclid y2 ^ 2 = 4 := by
    rw [euclid_sq, euclid_sq, ← Finset.sum_add_distrib]
    have hpar : ∀ i, ‖y1 i‖ ^ 2 + ‖y2 i‖ ^ 2 = 2 * ‖(U : Mat n) i j‖ ^ 2 + 2 * ‖(V : Mat n) i j‖ ^ 2 := by
      intro i
      rw [hy1, hy2, norm_mul, Complex.norm_I, one_mul]
      have := norm_add_sq_real ((U : Mat n) i j) ((V : Mat n) i j)
      have := norm_sub_sq_real ((U : Mat n) i j) ((V : Mat n) i j)
      linarith
    rw [Finset.sum_congr rfl fun i _ => hpar i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, col_norm U j, col_norm V j]
    norm_num
  have e1 : 0 ≤ euclid y1 := norm_nonneg _
  have e2 : 0 ≤ euclid y2 := norm_nonneg _
  have hm2 : 2 ≤ m ^ 2 := by nlinarith
  calc Real.sqrt 2 ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt hm2
    _ = m := Real.sqrt_sq hm0

end MO442655Q32

theorem OMA.solution : OMA.R_mo_442655_R1_H2_R1.H1 :=
  MO442655Q32.H1
