import OMAStatements.S_mo_470608
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_470608

namespace OMA_mo_470608_proof

private lemma nerve_const {X : Type*} {n : ℕ} (p : Nerve X n) (a b : Fin (n + 1)) :
    p.1 a = p.1 b := by
  have h0 : ∀ k : ℕ, (hk : k < n + 1) → p.1 ⟨k, hk⟩ = p.1 ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (p.2 ⟨k, by omega⟩).symm.trans (ih (by omega))
  exact (h0 a.1 a.2).trans (h0 b.1 b.2).symm

private lemma face_eq_id {X : Type*} [TopologicalSpace X] (n : ℕ) (i : Fin (n + 2))
    (p : Nerve X (n + 1)) :
    nerveHomeo X n (nerveFace X n i p) = nerveHomeo X (n + 1) p :=
  nerve_const p (i.succAbove ⟨0, by omega⟩) ⟨0, by omega⟩

private lemma faceHom_eq {X : Type*} [TopologicalSpace X] (n : ℕ) (i : Fin (n + 2)) :
    faceHom X n i = (nerveIso X (n + 1)).hom ≫ (nerveIso X n).inv := by
  ext p
  apply Subtype.ext
  funext a
  change p.1 (i.succAbove a) = p.1 ⟨0, by omega⟩
  exact nerve_const p _ _

private lemma alt_sum_even (k : ℕ) :
    (∑ i : Fin (2 * k + 2), (-1 : ℤ) ^ (i : ℕ)) = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [show ∑ i : Fin (2 * (k + 1) + 2), (-1 : ℤ) ^ (i : ℕ) =
        ∑ i : Fin ((2 * k + 2) + 1 + 1), (-1 : ℤ) ^ (i : ℕ) by
      exact Fintype.sum_equiv (finCongr hstep) _ _ fun _ => rfl]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, zero_add]
    have he : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
    have ho : (-1 : ℤ) ^ (2 * k + 2 + 1) = -1 := by
      rw [pow_succ, he]; norm_num
    rw [he, ho]; norm_num

private lemma alt_sum_odd (k : ℕ) :
    (∑ i : Fin (2 * k + 3), (-1 : ℤ) ^ (i : ℕ)) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [alt_sum_even k, zero_add]
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num

private lemma alt_sum_of_even {n : ℕ} (hn : Even n) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  exact (Fintype.sum_equiv (finCongr (show k + k + 2 = 2 * k + 2 by omega)) _ _ fun _ => rfl).trans
    (alt_sum_even k)

private lemma alt_sum_of_odd {n : ℕ} (hn : Odd n) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  exact (Fintype.sum_equiv (finCongr (show 2 * k + 1 + 2 = 2 * k + 3 by omega)) _ _ fun _ => rfl).trans
    (alt_sum_odd k)

private lemma cechDiff_eq_sum_smul {X : Type*} [TopologicalSpace X]
    (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ) :
    cechDiff X F n =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) •
        (F.map (nerveIso X n).inv.op ≫ F.map (nerveIso X (n + 1)).hom.op) := by
  unfold cechDiff
  have hterm : ∀ i : Fin (n + 2),
      F.map (faceHom X n i).op =
        F.map (nerveIso X n).inv.op ≫ F.map (nerveIso X (n + 1)).hom.op := by
    intro i
    rw [faceHom_eq n i, op_comp, F.map_comp]
  simp_rw [hterm]
  rw [← Finset.sum_smul]

private lemma cechDiff_even {X : Type*} [TopologicalSpace X]
    (F : TopCatᵒᵖ ⥤ AddCommGrpCat) {n : ℕ} (hn : Even n) :
    cechDiff X F n = 0 := by
  rw [cechDiff_eq_sum_smul, alt_sum_of_even hn, zero_smul]

private lemma cechDiff_odd {X : Type*} [TopologicalSpace X]
    (F : TopCatᵒᵖ ⥤ AddCommGrpCat) {n : ℕ} (hn : Odd n) :
    cechDiff X F n = F.map (nerveIso X n).inv.op ≫ F.map (nerveIso X (n + 1)).hom.op := by
  rw [cechDiff_eq_sum_smul, alt_sum_of_odd hn, one_smul]

private lemma cechDiff_comp_zero {X : Type*} [TopologicalSpace X]
    (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ) :
    cechDiff X F n ≫ cechDiff X F (n + 1) = 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [cechDiff_even F hn, Limits.zero_comp]
  · rw [cechDiff_even F (hn.add_odd odd_one), Limits.comp_zero]

private lemma cech_odd_iso {X : Type*} [TopologicalSpace X]
    (F : TopCatᵒᵖ ⥤ AddCommGrpCat) {n : ℕ} (hn : Odd n) :
    IsIso (cechDiff X F n) := by
  rw [cechDiff_odd F hn]
  infer_instance

end OMA_mo_470608_proof

theorem OMA.solution : type_of% @OMA.S_mo_470608.main := by
  intro X _ F
  refine ⟨OMA_mo_470608_proof.face_eq_id,
    fun _ hn => OMA_mo_470608_proof.cechDiff_even F hn,
    fun _ hn => ⟨OMA_mo_470608_proof.cechDiff_odd F hn, OMA_mo_470608_proof.cech_odd_iso F hn⟩,
    OMA_mo_470608_proof.cechDiff_comp_zero F, ?_, ?_⟩
  · refine ⟨?_⟩
    let K := CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n)))) (cechDiff X F)
      (OMA_mo_470608_proof.cechDiff_comp_zero F)
    have hd0 : K.d 0 1 = 0 := by
      change cechDiff X F 0 = 0
      exact OMA_mo_470608_proof.cechDiff_even F Even.zero
    have hf0 : (K.sc' 0 0 1).f = 0 := K.shape 0 0 (by simp)
    have hg0 : (K.sc' 0 0 1).g = 0 := hd0
    have h1 : K.homology 0 ≅ K.X 0 :=
      (K.homologyIsoSc' 0 0 1 (by simp) (by simp)).trans
        ((ShortComplex.HomologyData.ofZeros (K.sc' 0 0 1) hf0 hg0).left.homologyIso)
    exact h1.trans (F.mapIso (nerveIso X 0).op).symm
  · intro n hn
    let K := CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n)))) (cechDiff X F)
      (OMA_mo_470608_proof.cechDiff_comp_zero F)
    have hEx : K.ExactAt n := by
      have hprev : (ComplexShape.up ℕ).prev n = n - 1 := by
        cases n with
        | zero => omega
        | succ m => exact ComplexShape.prev_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel m (m + 1) by simp)
      rw [K.exactAt_iff' (n - 1) n (n + 1) hprev (by simp)]
      rw [ShortComplex.ab_exact_iff]
      intro x₂ hx₂
      rcases Nat.even_or_odd n with he | ho
      · have hprev_odd : Odd (n - 1) := by
          obtain ⟨k, rfl⟩ := he
          exact ⟨k - 1, by omega⟩
        have heq : (n - 1) + 1 = n := by omega
        have hd_eq : K.d (n - 1) n =
            cechDiff X F (n - 1) ≫ eqToHom (by rw [heq]) := by
          cases n with
          | zero => omega
          | succ m =>
            change K.d m (m + 1) = cechDiff X F m ≫ eqToHom rfl
            simp [K]
        have hiso : IsIso (K.d (n - 1) n) := by
          rw [hd_eq]
          have := OMA_mo_470608_proof.cech_odd_iso (X := X) F hprev_odd
          infer_instance
        refine ⟨(inv (K.d (n - 1) n)) x₂, ?_⟩
        change (K.d (n - 1) n) ((inv (K.d (n - 1) n)) x₂) = x₂
        exact IsIso.inv_hom_id_apply (K.d (n - 1) n) x₂
      · have hiso : IsIso (K.d n (n + 1)) := by
          have hd_eq : K.d n (n + 1) = cechDiff X F n := by simp [K]
          rw [hd_eq]
          exact OMA_mo_470608_proof.cech_odd_iso F ho
        refine ⟨0, ?_⟩
        change (K.d n (n + 1)) x₂ = 0 at hx₂
        have hx0 : x₂ = 0 := by
          have := congrArg (inv (K.d n (n + 1))) hx₂
          rw [map_zero] at this
          exact (IsIso.hom_inv_id_apply (K.d n (n + 1)) x₂).symm.trans this
        rw [hx0, map_zero]
    exact ⟨hEx, (K.exactAt_iff_isZero_homology n).mp hEx⟩
