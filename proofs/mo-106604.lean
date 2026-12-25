import OMAStatements.S_mo_106604
import Mathlib

open OMA.S_mo_106604

theorem OMA.solution : type_of% @OMA.S_mo_106604.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c1sq ch2 chiO l; unfold hrrSurf; ring
  · intro r l homF ext1F ext2F homDD ext1DD ext2DD hr hl hF he1F hDD he1DD hle hchi
    have hrl : 0 ≤ r * l := mul_nonneg (by omega) hl
    have heq : ext1DD + (ext2F - ext2DD) + 2 * (r * l) = 0 := by linarith
    have he1 : ext1DD = 0 := by linarith
    have he2 : ext2DD = ext2F := by linarith
    have hrl0 : r * l = 0 := by linarith
    have hl0 : l = 0 := (mul_eq_zero.mp hrl0).resolve_left (by omega)
    exact ⟨he1, he2, hrl0, hl0⟩
  · intro n e h0 hrest
    unfold extEuler
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n + 1))]
    · change (-1 : ℤ) ^ 0 * e ⟨0, by omega⟩ = 1
      rw [pow_zero, one_mul, h0]
    · intro i _ hi
      have hpos : 1 ≤ i.val := by
        by_contra hlt; exact hi (Fin.ext (by change i.val = 0; omega))
      simp [hrest i hpos]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro e h03 h12
    have heul : extEuler 3 e = 0 := by
      unfold extEuler
      rw [Fin.sum_univ_four]
      change (-1 : ℤ) ^ 0 * e 0 + (-1 : ℤ) ^ 1 * e 1 + (-1 : ℤ) ^ 2 * e 2 + (-1 : ℤ) ^ 3 * e 3 = 0
      norm_num; linarith
    refine ⟨heul, ?_⟩
    rintro ⟨he0, hrest⟩
    have := hrest 3 (by decide)
    linarith
  · intro r l
    refine ⟨by unfold chiShift3; ring, fun e h0 h3 heul => ?_⟩
    unfold extEuler at heul
    rw [Fin.sum_univ_four] at heul
    change (-1 : ℤ) ^ 0 * e 0 + (-1) ^ 1 * e 1 + (-1) ^ 2 * e 2 + (-1) ^ 3 * e 3 = 0 at heul
    linarith
  · intro r l hr hl
    exact ⟨by nlinarith, by unfold chiShift3; ring⟩
