import OMAStatements.S_arxiv_2506_20778
import Mathlib

namespace W280A

open OMA.S_arxiv_2506_20778

theorem key {K L : Type*} [Field K] [Field L] [Algebra K L] (conj : L ≃ₐ[K] L) (ι : L)
    (hconj : conj ι = -ι) (hι : ι ^ 2 + 1 = 0) {d : ℕ} (H : Matrix (Fin d) (Fin d) K)
    (i j i' j' : Fin d) :
    form conj (fun k => algebraMap K L (H k j) * (1 + if k = i then -2 * (1 + ι) else 0))
      (fun k => algebraMap K L (H k j') * (1 + if k = i' then -2 * (1 + ι) else 0)) =
    algebraMap K L ((H.transpose * H) j j') +
      (-2 * (1 - ι)) * algebraMap K L (H i j * H i j') +
      (-2 * (1 + ι)) * algebraMap K L (H i' j * H i' j') +
      (if i = i' then 8 * algebraMap K L (H i j * H i j') else 0) := by
  unfold form
  have h : ∀ k, conj (algebraMap K L (H k j) * (1 + if k = i then -2 * (1 + ι) else 0)) *
      (algebraMap K L (H k j') * (1 + if k = i' then -2 * (1 + ι) else 0)) =
      algebraMap K L (H k j * H k j') +
      (if k = i then (-2 * (1 - ι)) * algebraMap K L (H i j * H i j') else 0) +
      (if k = i' then (-2 * (1 + ι)) * algebraMap K L (H i' j * H i' j') else 0) +
      (if k = i then (if k = i' then 8 * algebraMap K L (H i j * H i j') else 0) else 0) := by
    intro k
    simp only [map_mul, map_add, map_one, apply_ite conj, map_neg, map_ofNat, map_zero,
      AlgEquiv.commutes, hconj]
    split_ifs with h1 h2 <;> subst_vars
    · linear_combination (-4 * (algebraMap K L (H k j) * algebraMap K L (H k j'))) * hι
    all_goals ring
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.mul_apply, Matrix.transpose_apply, map_sum]

end W280A

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20778.main := by
  intro K L _ _ _ hK ι hι hadj conj hconj d hd H hH hHH
  have h2 : (2 : K) ≠ 0 := by
    intro h; apply hK 1; linear_combination h
  have hd0 : (d : K) ≠ 0 := by
    rw [hd]; intro h; apply h2
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination h)
  have hd8 : algebraMap K L (d : K) = 8 := by rw [hd, map_ofNat]
  have hdL : (d : L) = 8 := by rw [← map_natCast (algebraMap K L), hd8]
  have hHH' : ∀ j j', (H.transpose * H) j j' = if j = j' then (d : K) else 0 := by
    intro j j'; rw [hHH]; simp [Matrix.smul_apply, Matrix.one_apply]
  have hHt : H * H.transpose = (d : K) • 1 := by
    have h1 : ((d : K)⁻¹ • H.transpose) * H = 1 := by
      rw [Matrix.smul_mul, hHH, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    have h3 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h3
    calc H * H.transpose = (d : K) • ((d : K)⁻¹ • (H * H.transpose)) := by
          rw [smul_smul, mul_inv_cancel₀ hd0, one_smul]
      _ = (d : K) • 1 := by rw [h3]
  have hHt' : ∀ k l, (H * H.transpose) k l = if k = l then (d : K) else 0 := by
    intro k l; rw [hHt]; simp [Matrix.smul_apply, Matrix.one_apply]
  have hH1 : ∀ i j, H i j * H i j = 1 := by intro i j; simpa [sq] using hH i j
  have hsq : ∀ i j j', (algebraMap K L (H i j * H i j')) ^ 2 = 1 := by
    intro i j j'
    rw [← map_pow, mul_pow, hH, hH, mul_one, map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply h2
    exact pow_eq_zero_iff (n := 7) (by norm_num) |>.mp (by linear_combination h)
  · simp [sq]
  · rintro ⟨i, j⟩
    rw [W280A.key conj ι hconj hι H]
    simp only [hHH', if_true, hd8, hH1, map_one, map_ofNat]
    ring
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    rw [W280A.key conj ι hconj hι H, W280A.key conj ι hconj hι H]
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := by rintro rfl; exact hne rfl
      simp only [hHH', hj, Ne.symm hj, if_false, if_true, map_zero]
      have hA := hsq i j j'
      rw [mul_comm (H i j') (H i j)]
      simp only [map_ofNat]
      linear_combination 16 * hA
    · by_cases hj : j = j'
      · subst hj
        simp only [hHH', hi, Ne.symm hi, if_false, if_true, hH1, map_one, hd8]
        simp only [map_ofNat]
        ring
      · simp only [hHH', hj, Ne.symm hj, hi, Ne.symm hi, if_false, map_zero]
        have hA := hsq i j j'
        have hB := hsq i' j j'
        rw [mul_comm (H i' j') (H i' j), mul_comm (H i j') (H i j)]
        set A := algebraMap K L (H i j * H i j')
        set B := algebraMap K L (H i' j * H i' j')
        simp only [map_ofNat]
        linear_combination (8 * A * B - 4 * (A ^ 2 + B ^ 2)) * hι + 8 * hA + 8 * hB
  · ext k l
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hrow : ∀ j, ∑ i : Fin d, algebraMap K L (H k j) * (1 + if k = i then -2 * (1 + ι) else 0) *
        conj (algebraMap K L (H l j) * (1 + if l = i then -2 * (1 + ι) else 0)) =
        algebraMap K L (H k j * H l j) *
          (4 + if k = l then 8 else 0) := by
      intro j
      have hpt : ∀ i, algebraMap K L (H k j) * (1 + if k = i then -2 * (1 + ι) else 0) *
          conj (algebraMap K L (H l j) * (1 + if l = i then -2 * (1 + ι) else 0)) =
          algebraMap K L (H k j * H l j) * (1 + (if k = i then -2 * (1 + ι) else 0) +
            (if l = i then -2 * (1 - ι) else 0) +
            (if k = i then (if l = i then 8 else 0) else 0)) := by
        intro i
        simp only [map_mul, map_add, map_one, apply_ite conj, map_neg, map_ofNat, map_zero,
          AlgEquiv.commutes, hconj]
        split_ifs with h1 h2 <;> subst_vars
        · linear_combination (-4 * (algebraMap K L (H i j) * algebraMap K L (H i j))) * hι
        all_goals ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hdL]
      rcases eq_or_ne k l with hkl | hkl
      · subst hkl; simp only [if_true]; ring
      · simp only [hkl, Ne.symm hkl, if_false]; ring
    rw [Finset.sum_congr rfl (fun j _ => hrow j), ← Finset.sum_mul,
      ← map_sum]
    have : ∑ j, H k j * H l j = (H * H.transpose) k l := by
      simp [Matrix.mul_apply]
    rw [this, hHt']
    split_ifs with hkl
    · rw [hd8]; simp only [map_ofNat, if_true]; norm_num
    · simp
  · have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; exfalso; apply h2
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by simp at hd; linear_combination -hd)
      · exact h
    let i0 : Fin d := ⟨0, hdpos⟩
    let M : Matrix (Fin d) (Fin d) L := fun k j =>
      algebraMap K L (H k j) * (1 + if k = i0 then -2 * (1 + ι) else 0)
    have hM : M = Matrix.diagonal (fun k => (1 + if k = i0 then -2 * (1 + ι) else 0)) *
        (algebraMap K L).mapMatrix H := by
      ext k j; simp [M, Matrix.diagonal_mul]; ring
    have hdetH : H.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hHH
      rw [Matrix.det_mul, Matrix.det_transpose, h0, Matrix.det_smul, Matrix.det_one] at this
      simp at this
      exact hd0 (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hdpos) |>.mp this.symm)
    have hc : (1 + -2 * (1 + ι) : L) ≠ 0 := by
      intro h0
      have h5 : (5 : L) = 0 := by linear_combination 4 * hι + (2 * ι - 1) * h0
      apply hK 2
      apply (algebraMap K L).injective
      rw [map_add, map_pow, map_ofNat, map_one, map_zero]; linear_combination h5
    have hdet : M.det ≠ 0 := by
      rw [hM, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
      have : (∏ k : Fin d, (1 + if k = i0 then -2 * (1 + ι) else 0 : L)) =
          ∏ k : Fin d, (if k = i0 then (1 + -2 * (1 + ι)) else 1 : L) := by
        apply Finset.prod_congr rfl; intro k _; split_ifs <;> simp
      rw [this, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
      exact mul_ne_zero hc (by simpa using hdetH)
    have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hU)
    rw [Matrix.range_mulVecLin] at htop
    rw [eq_top_iff, ← htop]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨(i0, j), rfl⟩
