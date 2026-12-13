import OMAStatements.S_mo_343394
import Mathlib
open OMA.S_mo_343394
open scoped Matrix.Norms.Elementwise

private lemma bottomSemi : IsSemisimpleRing (⊥ : Subalgebra ℝ (Mat 2)) := by
  let e := Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective ℝ (Mat 2))
  exact e.toRingEquiv.symm.isSemisimpleRing

private lemma bad : ∃ E : Tuple 2, admissible 0 E := by
  let N : Mat 2 := !![0, 1; 0, 0]
  refine ⟨fun _ => N, ?_⟩
  unfold admissible
  rw [show (0 : Tuple 2) + (fun _ => N) = (fun _ => N) from zero_add _]
  unfold generated
  rw [Set.range_const]
  let S := Algebra.adjoin ℝ ({N} : Set (Mat 2))
  letI : CommRing S := Algebra.adjoinCommRingOfComm _ (by simp [Set.Pairwise])
  intro hs
  let y : S := ⟨N, Algebra.subset_adjoin (Set.mem_singleton N)⟩
  have hy : IsNilpotent y := by
    refine ⟨2, Subtype.ext ?_⟩
    change N ^ 2 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hh : y = 0 := IsNilpotent.eq_zero hy
  have h := congrArg (fun z : S => z.1 0 1) hh
  norm_num [y, N] at h

private lemma scaleGen (E : Tuple 2) : generated ((2⁻¹ : ℝ) • E) = generated E := by
  apply le_antisymm <;> apply Algebra.adjoin_le
  · rintro _ ⟨i,rfl⟩
    exact (generated E).smul_mem (Algebra.subset_adjoin ⟨i,rfl⟩) _
  · rintro _ ⟨i,rfl⟩
    have hh := (generated ((2⁻¹ : ℝ) • E)).smul_mem (Algebra.subset_adjoin (Set.mem_range_self (f := (2⁻¹ : ℝ) • E) i)) (2 : ℝ)
    simpa [Pi.smul_apply, smul_smul] using hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  have hgen : generated (0 : Tuple 2) = ⊥ := by ext x; simp [generated]
  have hs : IsSemisimpleRing (generated (0 : Tuple 2)) := hgen ▸ bottomSemi
  let p := normSeminorm ℝ (Tuple 2)
  obtain ⟨E, he, hm⟩ := h 2 0 (by simp) hs p (fun v hv => (norm_eq_zero (a := v)).mp hv) bad
  have hf : admissible 0 ((2⁻¹ : ℝ) • E) := by
    unfold admissible at he ⊢
    rw [zero_add E] at he
    rw [zero_add ((2⁻¹ : ℝ) • E), scaleGen]
    exact he
  have hl := hm _ hf
  rw [map_smul_eq_mul] at hl
  have hz : p E = 0 := by norm_num at hl; linarith [apply_nonneg p E]
  have hh : E = 0 := norm_eq_zero.mp hz
  subst E
  apply he
  rw [zero_add (0 : Tuple 2)]
  exact hs
