import OMAStatements.S_mo_414509
import Mathlib

namespace OMA_mo_414509_proof

open OMA.S_mo_414509
open InnerProductSpace
open scoped RealInnerProductSpace

private def frameVec {n : ℕ} (p : SphereFrame n) : Fin (n + 1) → Amb n :=
  Fin.cons p.1.1 p.1.2

private lemma continuous_frameVec {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun p : SphereFrame n => frameVec p k) := by
  refine Fin.cases ?_ ?_ k
  · exact continuous_fst.comp continuous_subtype_val
  · intro i
    exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

private noncomputable def gsVec {n : ℕ} (p : SphereFrame n) (k : Fin (n + 1)) : Amb n :=
  gramSchmidt ℝ (frameVec p) k

private noncomputable def gsNorm {n : ℕ} (p : SphereFrame n) (k : Fin (n + 1)) : Amb n :=
  gramSchmidtNormed ℝ (frameVec p) k

private lemma gsVec_ne_zero {n : ℕ} (p : SphereFrame n) (k : Fin (n + 1)) :
    gsVec p k ≠ 0 := by
  exact gramSchmidt_ne_zero (𝕜 := ℝ) k p.2.2.2

private lemma gsVec_norm_pos {n : ℕ} (p : SphereFrame n) (k : Fin (n + 1)) :
    0 < ‖gsVec p k‖ :=
  norm_pos_iff.mpr (gsVec_ne_zero p k)

private lemma gsVec_zero {n : ℕ} (p : SphereFrame n) : gsVec p 0 = p.1.1 := by
  exact gramSchmidt_bot (𝕜 := ℝ) (frameVec p)

private lemma gsNorm_zero {n : ℕ} (p : SphereFrame n) : gsNorm p 0 = p.1.1 := by
  simp only [gsNorm, gramSchmidtNormed]
  change (‖gsVec p 0‖ : ℝ)⁻¹ • gsVec p 0 = p.1.1
  rw [gsVec_zero, p.2.1, inv_one, one_smul]

private lemma gsNorm_orthonormal {n : ℕ} (p : SphereFrame n) :
    Orthonormal ℝ (gsNorm p) :=
  gramSchmidtNormed_orthonormal (𝕜 := ℝ) p.2.2.2

private lemma continuous_gsVec {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun p : SphereFrame n => gsVec p k) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have heq : (fun p : SphereFrame n => gsVec p k) =
        fun p => frameVec p k - ∑ i ∈ Finset.Iio k,
          (⟪gsVec p i, frameVec p k⟫ / ‖gsVec p i‖ ^ 2) • gsVec p i := by
      funext p
      dsimp only [gsVec]
      have hdef := gramSchmidt_def'' (𝕜 := ℝ) (frameVec p) k
      exact eq_sub_of_add_eq hdef.symm
    rw [heq]
    refine (continuous_frameVec k).sub (continuous_finsetSum _ fun i hi => ?_)
    have hci : Continuous (fun p : SphereFrame n => gsVec p i) := ih i (Finset.mem_Iio.mp hi)
    have hnum : Continuous (fun p : SphereFrame n => ⟪gsVec p i, frameVec p k⟫) :=
      hci.inner (continuous_frameVec k)
    have hden : Continuous (fun p : SphereFrame n => ‖gsVec p i‖ ^ 2) :=
      (hci.norm).pow 2
    have hne : ∀ p : SphereFrame n, ‖gsVec p i‖ ^ 2 ≠ 0 :=
      fun p => pow_ne_zero 2 (ne_of_gt (gsVec_norm_pos p i))
    exact (hnum.div hden hne).smul hci

private lemma continuous_gsNorm {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun p : SphereFrame n => gsNorm p k) := by
  have heq : (fun p : SphereFrame n => gsNorm p k) =
      fun p => (‖gsVec p k‖)⁻¹ • gsVec p k := rfl
  rw [heq]
  exact ((continuous_gsVec k).norm.inv₀ (fun p => ne_of_gt (gsVec_norm_pos p k))).smul
    (continuous_gsVec k)

private lemma gsVec_of_orthonormal {n : ℕ} (p : SphereFrame n)
    (horth : Orthonormal ℝ (frameVec p)) (k : Fin (n + 1)) :
    gsVec p k = frameVec p k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    dsimp only [gsVec]
    have hdef := gramSchmidt_def'' (𝕜 := ℝ) (frameVec p) k
    have hsum : ∑ i ∈ Finset.Iio k,
        (⟪gramSchmidt ℝ (frameVec p) i, frameVec p k⟫ / ‖gramSchmidt ℝ (frameVec p) i‖ ^ 2) •
          gramSchmidt ℝ (frameVec p) i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlt : i < k := Finset.mem_Iio.mp hi
      have heqi : gramSchmidt ℝ (frameVec p) i = frameVec p i := ih i hlt
      rw [heqi, horth.2 (ne_of_lt hlt), zero_div, zero_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdef
    rw [hsum, add_zero] at hdef
    exact hdef.symm

private lemma gsNorm_of_orthonormal {n : ℕ} (p : SphereFrame n)
    (horth : Orthonormal ℝ (frameVec p)) (k : Fin (n + 1)) :
    gsNorm p k = frameVec p k := by
  simp only [gsNorm, gramSchmidtNormed]
  change (‖gsVec p k‖ : ℝ)⁻¹ • gsVec p k = frameVec p k
  rw [gsVec_of_orthonormal p horth k, horth.1 k, inv_one, one_smul]

private noncomputable def retractMat {n : ℕ} (p : SphereFrame n) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨Matrix.of (fun j k => (gsNorm p k).ofLp j), by
    rw [Matrix.mem_unitaryGroup_iff']
    have horth := gsNorm_orthonormal p
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, star_trivial]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      have hn : ‖gsNorm p a‖ = 1 := horth.1 a
      have hi : ⟪gsNorm p a, gsNorm p a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      exact hi
    · rw [if_neg hab]
      have hi : ⟪gsNorm p b, gsNorm p a⟫ = 0 := horth.2 (Ne.symm hab)
      exact hi⟩

private lemma inclFrame_orthonormal {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Orthonormal ℝ (frameVec (inclFrame n M)) := by
  have hM : M.1.transpose * M.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp M.2
  have hinner : ∀ a b : Fin (n + 1), inner ℝ (matCol M.1 a) (matCol M.1 b) =
      if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hM a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    change ∑ j : Fin (n + 1), M.1 j b * M.1 j a = if a = b then 1 else 0
    simpa only [mul_comm] using h
  have hcons : frameVec (inclFrame n M) = matCol M.1 := by
    funext k; refine Fin.cases rfl (fun _ => rfl) k
  rw [hcons]
  refine ⟨fun k => ?_, fun {a b} hab => ?_⟩
  · have hk := hinner k k
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at hk
    nlinarith [norm_nonneg (matCol M.1 k)]
  · simpa only [if_neg hab] using hinner a b

private lemma retractMat_inclFrame {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    retractMat (inclFrame n M) = M := by
  apply Subtype.ext
  ext j k
  change (gsNorm (inclFrame n M) k).ofLp j = M.1 j k
  rw [gsNorm_of_orthonormal _ (inclFrame_orthonormal M) k]
  refine Fin.cases rfl (fun _ => rfl) k

private lemma continuous_inclFrame (n : ℕ) : Continuous (inclFrame n) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ ?_
  · exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun j => (continuous_apply 0).comp ((continuous_apply j).comp continuous_subtype_val))
  · exact continuous_pi fun i =>
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
        (continuous_pi fun j => (continuous_apply i.succ).comp ((continuous_apply j).comp continuous_subtype_val))

private lemma continuous_retractMat (n : ℕ) : Continuous (@retractMat n) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun j => continuous_pi fun k => ?_
  exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.comp (continuous_gsNorm k))

private noncomputable def homotFun {n : ℕ} (t : unitInterval) (p : SphereFrame n) :
    SphereFrame n :=
  let w : Fin (n + 1) → Amb n :=
    Fin.cons p.1.1 (fun i => (1 - (t : ℝ)) • p.1.2 i + (t : ℝ) • gsNorm p i.succ)
  ⟨(p.1.1, fun i => (1 - (t : ℝ)) • p.1.2 i + (t : ℝ) • gsNorm p i.succ), by
    have horth := gsNorm_orthonormal p
    refine ⟨p.2.1, fun i => ?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, p.2.2.1 i]
      have h0 : ⟪p.1.1, gsNorm p i.succ⟫ = 0 := by
        rw [← gsNorm_zero p]
        exact horth.2 (Fin.succ_ne_zero i).symm
      rw [h0]; ring
    · have hinner_lt : ∀ k m : Fin (n + 1), k < m → ⟪gsNorm p m, w k⟫ = 0 := by
        intro k m hkm
        refine Fin.cases ?_ ?_ k hkm
        · intro h0m
          dsimp only [w]
          change ⟪gsNorm p m, p.1.1⟫ = 0
          rw [← gsNorm_zero p]
          exact horth.2 (ne_of_gt h0m)
        · intro i hlt
          dsimp only [w]
          change ⟪gsNorm p m, (1 - (t : ℝ)) • p.1.2 i + (t : ℝ) • gsNorm p i.succ⟫ = 0
          rw [inner_add_right, inner_smul_right, inner_smul_right,
              horth.2 (ne_of_gt hlt), mul_zero, add_zero]
          have hfv : p.1.2 i = frameVec p i.succ := rfl
          rw [hfv, gramSchmidt_def'' (𝕜 := ℝ) (frameVec p) i.succ, inner_add_right, inner_sum]
          have hterm : ∀ j : Fin (n + 1), j ≠ m → ⟪gsNorm p m, gramSchmidt ℝ (frameVec p) j⟫ = 0 := by
            intro j hjm
            dsimp only [gsNorm, gramSchmidtNormed]
            rw [inner_smul_left, RCLike.conj_to_real]
            change (‖gsVec p m‖)⁻¹ * ⟪gramSchmidt ℝ (frameVec p) m, gramSchmidt ℝ (frameVec p) j⟫ = 0
            rw [gramSchmidt_orthogonal (𝕜 := ℝ) (frameVec p) (Ne.symm hjm), mul_zero]
          rw [hterm i.succ (ne_of_lt hlt)]
          rw [Finset.sum_eq_zero]
          · ring
          · intro j hj
            rw [inner_smul_right]
            have hjm : j ≠ m := ne_of_lt (lt_trans (Finset.mem_Iio.mp hj) hlt)
            rw [hterm j hjm, mul_zero]
      have hinner_eq : ∀ m : Fin (n + 1), 0 < ⟪gsNorm p m, w m⟫ := by
        intro m
        refine Fin.cases ?_ ?_ m
        · change 0 < ⟪gsNorm p 0, p.1.1⟫
          rw [gsNorm_zero p, real_inner_self_eq_norm_sq, p.2.1, one_pow]
          exact one_pos
        · intro i
          change 0 < ⟪gsNorm p i.succ, (1 - (t : ℝ)) • p.1.2 i + (t : ℝ) • gsNorm p i.succ⟫
          rw [inner_add_right, inner_smul_right, inner_smul_right,
              real_inner_self_eq_norm_sq, horth.1 i.succ, one_pow, mul_one]
          have hfv : p.1.2 i = frameVec p i.succ := rfl
          have hp_inner : ⟪gsNorm p i.succ, p.1.2 i⟫ = ‖gsVec p i.succ‖ := by
            rw [hfv, gramSchmidt_def'' (𝕜 := ℝ) (frameVec p) i.succ, inner_add_right, inner_sum]
            have hsum0 : ∑ j ∈ Finset.Iio i.succ,
                ⟪gsNorm p i.succ, (⟪gramSchmidt ℝ (frameVec p) j, frameVec p i.succ⟫ /
                  ‖gramSchmidt ℝ (frameVec p) j‖ ^ 2) • gramSchmidt ℝ (frameVec p) j⟫ = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              rw [inner_smul_right]
              have hne : i.succ ≠ j := ne_of_gt (Finset.mem_Iio.mp hj)
              have h0 : ⟪gsNorm p i.succ, gramSchmidt ℝ (frameVec p) j⟫ = 0 := by
                dsimp only [gsNorm, gramSchmidtNormed]
                rw [inner_smul_left, RCLike.conj_to_real]
                change (‖gsVec p i.succ‖)⁻¹ * ⟪gramSchmidt ℝ (frameVec p) i.succ, gramSchmidt ℝ (frameVec p) j⟫ = 0
                rw [gramSchmidt_orthogonal (𝕜 := ℝ) (frameVec p) hne, mul_zero]
              rw [h0, mul_zero]
            simp only [RCLike.ofReal_real_eq_id, id_eq]
            rw [hsum0, add_zero]
            dsimp only [gsNorm, gramSchmidtNormed]
            rw [inner_smul_left, RCLike.conj_to_real]
            change (‖gsVec p i.succ‖)⁻¹ * ⟪gsVec p i.succ, gsVec p i.succ⟫ = ‖gsVec p i.succ‖
            rw [real_inner_self_eq_norm_sq]
            have hpos := ne_of_gt (gsVec_norm_pos p i.succ)
            field_simp [hpos]
          rw [hp_inner]
          have hpos := gsVec_norm_pos p i.succ
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          by_cases ht : (t : ℝ) = 0
          · rw [ht]; linarith
          · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
            nlinarith
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => c k ≠ 0)
      have hS : S.Nonempty := by
        obtain ⟨k, hk⟩ := hne
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let m : Fin (n + 1) := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
      have h0 : ⟪gsNorm p m, ∑ k, c k • w k⟫ = 0 := by
        rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      have hsingle : ∑ k : Fin (n + 1), ⟪gsNorm p m, c k • w k⟫ = c m * ⟪gsNorm p m, w m⟫ := by
        rw [Finset.sum_eq_single m]
        · rw [inner_smul_right]
        · intro k _ hkm
          rw [inner_smul_right]
          by_cases hck : c k = 0
          · rw [hck, zero_mul]
          · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
            have hlt : k < m := lt_of_le_of_ne (Finset.le_max' S k hkS) hkm
            rw [hinner_lt k m hlt, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      rw [hsingle] at h0
      exact (mul_ne_zero hcm (ne_of_gt (hinner_eq m))) h0⟩

end OMA_mo_414509_proof

theorem OMA.solution : type_of% @OMA.S_mo_414509.main := by
  intro n
  let toF : C(Matrix.orthogonalGroup (Fin (n + 1)) ℝ, OMA.S_mo_414509.SphereFrame n) :=
    ⟨OMA.S_mo_414509.inclFrame n, OMA_mo_414509_proof.continuous_inclFrame n⟩
  let invF : C(OMA.S_mo_414509.SphereFrame n, Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
    ⟨OMA_mo_414509_proof.retractMat, OMA_mo_414509_proof.continuous_retractMat n⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := by
      have heq : invF.comp toF = ContinuousMap.id _ := by
        ext1 M; exact OMA_mo_414509_proof.retractMat_inclFrame M
      rw [heq]
    right_inv := by
      refine ⟨{
        toFun := fun x => OMA_mo_414509_proof.homotFun (unitInterval.symm x.1) x.2
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.prodMk ?_ ?_
          · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
          · refine continuous_pi fun i => ?_
            have ht : Continuous (fun x : unitInterval × OMA.S_mo_414509.SphereFrame n => ((unitInterval.symm x.1 : unitInterval) : ℝ)) :=
              continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)
            have h1 : Continuous (fun x : unitInterval × OMA.S_mo_414509.SphereFrame n =>
                (1 - ((unitInterval.symm x.1 : unitInterval) : ℝ)) • x.2.1.2 i) :=
              (continuous_const.sub ht).smul
                ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
            have h2 : Continuous (fun x : unitInterval × OMA.S_mo_414509.SphereFrame n =>
                ((unitInterval.symm x.1 : unitInterval) : ℝ) • OMA_mo_414509_proof.gsNorm x.2 i.succ) :=
              ht.smul ((OMA_mo_414509_proof.continuous_gsNorm i.succ).comp continuous_snd)
            exact h1.add h2
        map_zero_left := fun p => by
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · exact (OMA_mo_414509_proof.gsNorm_zero p).symm
          · funext i
            change (1 - ((unitInterval.symm (0 : unitInterval) : unitInterval) : ℝ)) • p.1.2 i +
                ((unitInterval.symm (0 : unitInterval) : unitInterval) : ℝ) • OMA_mo_414509_proof.gsNorm p i.succ =
              OMA_mo_414509_proof.gsNorm p i.succ
            have h1 : ((unitInterval.symm (0 : unitInterval) : unitInterval) : ℝ) = 1 := by simp
            rw [h1, sub_self, zero_smul, zero_add, one_smul]
        map_one_left := fun p => by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          funext i
          change (1 - ((unitInterval.symm (1 : unitInterval) : unitInterval) : ℝ)) • p.1.2 i +
              ((unitInterval.symm (1 : unitInterval) : unitInterval) : ℝ) • OMA_mo_414509_proof.gsNorm p i.succ = p.1.2 i
          have h0 : ((unitInterval.symm (1 : unitInterval) : unitInterval) : ℝ) = 0 := by simp
          rw [h0, sub_zero, one_smul, zero_smul, add_zero] }⟩ }, fun M => rfl⟩
