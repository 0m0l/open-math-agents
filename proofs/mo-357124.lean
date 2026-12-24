import OMAStatements.S_mo_357124

open OMA.S_mo_357124

namespace OMA.P_mo_357124

open Set Metric Bornology

lemma lower (A B : Set Plane) (r : ℝ)
    (h : ∀ U : Plane ≃ᵢ Plane, r ≤ hausdorffDist (U '' A) B) :
    r ≤ isoDiff A B := by
  letI : Nonempty (Plane ≃ᵢ Plane) := ⟨IsometryEquiv.refl Plane⟩
  exact le_ciInf h

lemma upper (A B : Set Plane) (U : Plane ≃ᵢ Plane) :
    isoDiff A B ≤ hausdorffDist (U '' A) B := by
  unfold isoDiff
  apply ciInf_le
  exact ⟨0, by rintro _ ⟨V, rfl⟩; exact hausdorffDist_nonneg⟩

lemma nonneg_diff (A B : Set Plane) : 0 ≤ isoDiff A B :=
  lower A B 0 (fun _ => hausdorffDist_nonneg)

lemma self_diff (A : Set Plane) : isoDiff A A = 0 := by
  apply le_antisymm _ (nonneg_diff A A)
  have h := upper A A (IsometryEquiv.refl Plane)
  change isoDiff A A ≤ hausdorffDist (id '' A) A at h
  simpa using h

lemma image_trans (U V : Plane ≃ᵢ Plane) (A : Set Plane) :
    (U.trans V) '' A = V '' (U '' A) := by
  rw [Set.image_image]
  rfl

lemma image_inverse (U : Plane ≃ᵢ Plane) (A : Set Plane) :
    U.symm '' (U '' A) = A := by
  rw [Set.image_image]
  simp

lemma invariant_le (A B : Set Plane) (S T : Plane ≃ᵢ Plane) :
    isoDiff (S '' A) (T '' B) ≤ isoDiff A B := by
  apply lower
  intro U
  have h := upper (S '' A) (T '' B) ((S.symm.trans U).trans T)
  rw [image_trans, image_trans, image_inverse, hausdorffDist_image T.isometry] at h
  exact h

lemma invariant (A B : Set Plane) (S T : Plane ≃ᵢ Plane) :
    isoDiff (S '' A) (T '' B) = isoDiff A B := by
  apply le_antisymm (invariant_le A B S T)
  have h := invariant_le (S '' A) (T '' B) S.symm T.symm
  simpa only [image_inverse] using h

lemma symm_le (A B : Set Plane) : isoDiff A B ≤ isoDiff B A := by
  apply lower
  intro U
  have h := upper A B U.symm
  rw [← hausdorffDist_image U.isometry] at h
  have he : U '' (U.symm '' A) = A := by
    simpa only [IsometryEquiv.symm_symm] using image_inverse U.symm A
  rw [he, hausdorffDist_comm] at h
  exact h

lemma symm_diff (A B : Set Plane) : isoDiff A B = isoDiff B A :=
  le_antisymm (symm_le A B) (symm_le B A)

lemma triangle_diff (A B C : Set Plane)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (ba : IsBounded A) (bb : IsBounded B) (bc : IsBounded C) :
    isoDiff A C ≤ isoDiff A B + isoDiff B C := by
  have hp (U V : Plane ≃ᵢ Plane) :
      isoDiff A C ≤ hausdorffDist (U '' A) B + hausdorffDist (V '' B) C := by
    calc
      isoDiff A C ≤ hausdorffDist ((U.trans V) '' A) C := upper _ _ _
      _ ≤ hausdorffDist (U '' A) B + hausdorffDist (V '' B) C := by
        rw [image_trans, ← hausdorffDist_image V.isometry (s := U '' A) (t := B)]
        apply hausdorffDist_triangle
        exact hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((ha.image U).image V) (hb.image V)
          (V.isometry.lipschitz.isBounded_image (U.isometry.lipschitz.isBounded_image ba))
          (V.isometry.lipschitz.isBounded_image bb)
  have hq (V : Plane ≃ᵢ Plane) :
      isoDiff A C - hausdorffDist (V '' B) C ≤ isoDiff A B := by
    apply lower
    intro U
    linarith [hp U V]
  have hr : isoDiff A C - isoDiff A B ≤ isoDiff B C := by
    apply lower
    intro V
    linarith [hq V]
  linarith

lemma diam_bound (A B : Set Plane) (ha : A.Nonempty) (hb : B.Nonempty)
    (ba : IsBounded A) (bb : IsBounded B) :
    diam A ≤ diam B + 2 * hausdorffDist A B := by
  have h0 : 0 ≤ diam B := diam_nonneg
  have h1 : 0 ≤ hausdorffDist A B := hausdorffDist_nonneg
  apply diam_le_of_forall_dist_le (by linarith)
  intro x hx y hy
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  let r := (d - diam B) / 2
  have hr : hausdorffDist A B < r := by dsimp [r]; linarith
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded ha hb ba bb
  obtain ⟨u, hu, hxu⟩ := exists_dist_lt_of_hausdorffDist_lt hx hr hf
  obtain ⟨v, hv, hyv⟩ := exists_dist_lt_of_hausdorffDist_lt hy hr hf
  have huv := dist_le_diam_of_mem bb hu hv
  have hxy := dist_triangle4 x u v y
  rw [dist_comm v y] at hxy
  dsimp [r] at hxu hyv
  linarith

lemma diameter_diff (A B : Set Plane) (ha : A.Nonempty) (hb : B.Nonempty)
    (ba : IsBounded A) (bb : IsBounded B) :
    |diam A - diam B| ≤ 2 * isoDiff A B := by
  have h : |diam A - diam B| / 2 ≤ isoDiff A B := by
    apply lower
    intro U
    have hua := U.isometry.lipschitz.isBounded_image ba
    have h1 := diam_bound (U '' A) B (ha.image U) hb hua bb
    have h2 := diam_bound B (U '' A) hb (ha.image U) bb hua
    rw [U.diam_image] at h1 h2
    rw [hausdorffDist_comm] at h2
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [abs_le]
    constructor <;> linarith
  linarith

end OMA.P_mo_357124

open OMA.P_mo_357124

theorem OMA.solution : type_of% @OMA.S_mo_357124.main := by
  exact ⟨nonneg_diff, self_diff, invariant, symm_diff, triangle_diff, diameter_diff⟩
