import OMAStatements.S_mo_470608
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_470608

namespace OMA_Helpers

lemma face_eq (X : Type*) [TopologicalSpace X] (n : ℕ) (i : Fin (n + 2)) :
    faceHom X n i = (nerveIso X (n + 1)).hom ≫ (nerveIso X n).inv := by
  rw [Iso.eq_comp_inv]
  ext p
  exact congrFun (congrArg Subtype.val ((nerveHomeo X (n+1)).left_inv p)).symm (i.succAbove ⟨0, by omega⟩)

lemma sum_sign (n : ℕ) : ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) = if Even n then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), neg_one_geom_sum]
  simp [Nat.even_add]

lemma diff_eq (X : Type*) [TopologicalSpace X] (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ) :
    cechDiff X F n = (if Even n then (0 : ℤ) else 1) •
      (F.map (nerveIso X n).inv.op ≫ F.map (nerveIso X (n + 1)).hom.op) := by
  rw [← sum_sign, Finset.sum_smul]
  unfold cechDiff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [face_eq, op_comp, F.map_comp]

lemma diff_even (X : Type*) [TopologicalSpace X] (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ)
    (h : Even n) : cechDiff X F n = 0 := by
  rw [diff_eq, if_pos h, zero_smul]

lemma diff_odd (X : Type*) [TopologicalSpace X] (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ)
    (h : Odd n) : cechDiff X F n =
      F.map (nerveIso X n).inv.op ≫ F.map (nerveIso X (n + 1)).hom.op := by
  rw [diff_eq, if_neg (Nat.not_even_iff_odd.2 h), one_smul]

lemma diff_iso (X : Type*) [TopologicalSpace X] (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ)
    (h : Odd n) : IsIso (cechDiff X F n) := by
  rw [diff_odd X F n h]; infer_instance

lemma exact_of (K : CochainComplex AddCommGrpCat ℕ) (h0 : ∀ n, Even n → K.d n (n + 1) = 0)
    (h1 : ∀ n, Odd n → IsIso (K.d n (n + 1))) (n : ℕ) : K.ExactAt (n + 1) := by
  rw [K.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)]
  rcases Nat.even_or_odd n with h | h
  · rw [ShortComplex.exact_iff_mono _ (h0 n h)]
    have := h1 (n + 1) h.add_one
    change Mono (K.d (n + 1) (n + 1 + 1))
    infer_instance
  · rw [ShortComplex.exact_iff_epi _ (h0 (n + 1) h.add_one)]
    have := h1 n h
    change Epi (K.d n (n + 1))
    infer_instance

lemma hom_zero (K : CochainComplex AddCommGrpCat ℕ) (h0 : K.d 0 1 = 0) :
    Nonempty (K.homology 0 ≅ K.X 0) := by
  have := K.isIso_iCycles 0 1 (by simp) h0
  have := K.isIso_homologyπ _ 0 rfl (K.shape _ _ (by simp))
  exact ⟨(asIso (K.homologyπ 0)).symm ≪≫ asIso (K.iCycles 0)⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_470608.main := by
  intro X _ F
  have hd : ∀ n : ℕ, cechDiff X F n ≫ cechDiff X F (n + 1) = 0 := by
    intro n
    rcases Nat.even_or_odd n with h | h
    · rw [diff_even X F n h, zero_comp]
    · rw [diff_even X F (n + 1) h.add_one, comp_zero]
  have hK : ∀ n : ℕ, (CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n))))
      (cechDiff X F) hd).d n (n + 1) = cechDiff X F n :=
    fun n => CochainComplex.of_d (fun n => F.obj (op (TopCat.of (Nerve X n)))) (cechDiff X F) n
  refine ⟨fun n i p => ?_, diff_even X F, fun n h => ⟨diff_odd X F n h, diff_iso X F n h⟩, hd, ?_, ?_⟩
  · exact congrFun (congrArg Subtype.val ((nerveHomeo X (n+1)).left_inv p)).symm (i.succAbove ⟨0, by omega⟩)
  · obtain ⟨e⟩ := hom_zero (CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n))))
      (cechDiff X F) hd) ((hK 0).trans (diff_even X F 0 (by simp)))
    exact ⟨e ≪≫ F.mapIso (nerveIso X 0).symm.op⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := exact_of (CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n))))
      (cechDiff X F) hd)
      (fun n h => (hK n).trans (diff_even X F n h))
      (fun n h => (hK n).symm ▸ diff_iso X F n h) m
    exact ⟨h, h.isZero_homology⟩
