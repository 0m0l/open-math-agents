import OMAStatements.S_mo_121477
open OMA.S_mo_121477
open Matrix MeasureTheory
open scoped Matrix
namespace OMAAux_S_mo_121477
open Matrix MeasureTheory
open scoped Matrix
theorem main_aux :
    ∀ (H : Matrix (Fin 2) (Fin 2) ℝ), H.PosDef →
      (∀ (A : Matrix (Fin 2) (Fin 2) ℝ),
        (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef) ∧
      volume (ellipse H) =
        ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1)  := by
  intro H hH
  have hsym : H 1 0 = H 0 1 := by
    have := hH.isHermitian.apply 0 1
    simpa using this
  have quad : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + (M 0 1 + M 1 0) * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    intro M x
    simp only [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have mem1 : ∀ x : Fin 2 → ℝ, x ∈ ellipse 1 ↔ x ⬝ᵥ x ≤ 1 := by
    intro x
    show x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤ 1 ↔ _
    rw [one_mulVec]
  have hpsd : H.PosSemidef := hH.posSemidef
  constructor
  · intro A
    have tr : ∀ x : Fin 2 → ℝ, x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
      intro x
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]
    have herm : (1 - Aᵀ * H * A).IsHermitian := by
      apply IsHermitian.sub isHermitian_one
      have := isHermitian_conjTranspose_mul_mul A hH.isHermitian
      simpa [conjTranspose_eq_transpose_of_trivial] using this
    have iff1 : (1 - Aᵀ * H * A).PosSemidef ↔
        ∀ x : Fin 2 → ℝ, (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ x := by
      rw [posSemidef_iff_dotProduct_mulVec]
      simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, tr, sub_nonneg]
      exact and_iff_right herm
    rw [iff1]
    constructor
    · intro h x
      have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
      rcases hnn.lt_or_eq with hp | hz
      · set r := Real.sqrt (x ⬝ᵥ x) with hr
        have hr0 : 0 < r := Real.sqrt_pos.mpr hp
        have hr2 : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hp.le
        have hy : r⁻¹ • x ∈ ellipse 1 := by
          rw [mem1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
          apply le_of_eq
          field_simp
        have h2 : (A *ᵥ (r⁻¹ • x)) ⬝ᵥ (H *ᵥ (A *ᵥ (r⁻¹ • x))) ≤ 1 :=
          h ⟨r⁻¹ • x, hy, rfl⟩
        rw [mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc] at h2
        rw [← hr2]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
        rw [mul_one] at h3
        refine le_trans (le_of_eq ?_) h3
        field_simp
      · have : x = 0 := dotProduct_self_eq_zero.mp hz.symm
        rw [this]
        simp
    · rintro h _ ⟨x, hx, rfl⟩
      exact le_trans (h x) ((mem1 x).mp hx)
  · have ha : 0 < H 0 0 := hH.diag_pos
    have hdet : 0 < H.det := hH.det_pos
    have hd2 : H.det = H 0 0 * H 1 1 - H 0 1 ^ 2 := by
      rw [det_fin_two, hsym]
      ring
    set s := Real.sqrt (H 0 0) with hs
    set t := Real.sqrt (H.det) with ht
    have hs0 : 0 < s := Real.sqrt_pos.mpr ha
    have ht0 : 0 < t := Real.sqrt_pos.mpr hdet
    have hs2 : s ^ 2 = H 0 0 := Real.sq_sqrt ha.le
    have ht2 : t ^ 2 = H.det := Real.sq_sqrt hdet.le
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![s, H 0 1 / s; 0, t / s]
    have hMdet : M.det = t := by
      simp only [M, det_fin_two_of]
      field_simp
      ring
    have hpre : ellipse H = Matrix.toLin' M ⁻¹' ellipse 1 := by
      ext x
      rw [Set.mem_preimage, mem1]
      show x ⬝ᵥ (H *ᵥ x) ≤ 1 ↔ _
      have : x ⬝ᵥ (H *ᵥ x) = (Matrix.toLin' M x) ⬝ᵥ (Matrix.toLin' M x) := by
        rw [quad, hsym]
        simp only [toLin'_apply, M, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
          cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
        have h11 : H 1 1 = (t ^ 2 + H 0 1 ^ 2) / s ^ 2 := by
          rw [ht2, hs2, hd2]
          field_simp
          ring
        rw [h11, ← hs2]
        field_simp
        ring
      rw [this]
    have hL : LinearMap.det (Matrix.toLin' M) = t := by
      rw [LinearMap.det_toLin', hMdet]
    rw [hpre, Measure.addHaar_preimage_linearMap volume (by rw [hL]; exact ht0.ne'), hL,
      abs_of_pos (inv_pos.mpr ht0)]
end OMAAux_S_mo_121477

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by exact @OMAAux_S_mo_121477.main_aux
