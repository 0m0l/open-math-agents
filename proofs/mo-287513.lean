import OMAStatements.S_mo_287513
import Mathlib

namespace OMA.P_mo_287513

open OMA.S_mo_287513

private lemma split_mem (R : Type*) [CommRing R] (z h g w : R) :
    w ^ 2 - (z * h + g ^ 2) ∈ Ideal.span ({z, w - g} : Set R) ∧
    w ^ 2 - (z * h + g ^ 2) ∈ Ideal.span ({z, w + g} : Set R) := by
  constructor
  · have hz : z ∈ Ideal.span ({z, w - g} : Set R) := Ideal.subset_span (by simp)
    have hw : w - g ∈ Ideal.span ({z, w - g} : Set R) := Ideal.subset_span (by simp)
    have heq : w ^ 2 - (z * h + g ^ 2) = (-h) * z + (w + g) * (w - g) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ hw)
  · have hz : z ∈ Ideal.span ({z, w + g} : Set R) := Ideal.subset_span (by simp)
    have hw : w + g ∈ Ideal.span ({z, w + g} : Set R) := Ideal.subset_span (by simp)
    have heq : w ^ 2 - (z * h + g ^ 2) = (-h) * z + (w - g) * (w + g) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ hw)

end OMA.P_mo_287513

open OMA.P_mo_287513 OMA.S_mo_287513 in
theorem OMA.solution : type_of% @OMA.S_mo_287513.main := by
  refine ⟨split_mem, fun R _ x y z w => ?_, ?_, ?_, ?_, fun z w => by simp [smoothQuarticLine]⟩
  · have h1 := split_mem R z (x ^ 5 + y ^ 5 + z ^ 5) (x ^ 3 + y ^ 3) w
    have h2 := split_mem R (x * z - y ^ 2) (x ^ 4 + y ^ 4 + z ^ 4) (x ^ 3 + z ^ 3) w
    exact ⟨by simpa only [add_comm] using h1.1, by simpa only [add_comm] using h1.2,
      by simpa only [add_comm] using h2.1, by simpa only [add_comm] using h2.2⟩
  · refine ⟨?_, by norm_num, ?_, by norm_num, fun d => ⟨?_, fun hd => ?_⟩⟩
    · unfold gram2; exact (Matrix.det_fin_two _).trans (by norm_num)
    · unfold gram2; exact (Matrix.det_fin_two _).trans (by norm_num)
    · unfold gram2; exact (Matrix.det_fin_two _).trans (by simp; ring)
    · have hdet : (gram2 d 1 (2 - d)).det = d * (2 - d) - 1 := by
        unfold gram2; exact (Matrix.det_fin_two _).trans (by simp)
      rw [hdet]; nlinarith
  · intro P _ B H C d m hHH hHC hndiv k hk
    apply hndiv
    refine ⟨k, ?_⟩
    have := congrArg (fun x => B H x) hk
    simp only [map_zsmul, smul_eq_mul, hHH, hHC] at this
    linarith
  · rintro x y z w ⟨h1, h2, h3, h4⟩
    have hpair : ∀ a b : ℂ, 4 * a ^ 3 + b ^ 3 = 0 → 3 * a * b ^ 2 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab hprod
      have hmul : a * b ^ 2 = 0 := (mul_eq_zero.mp (by linear_combination hprod : (3 : ℂ) * (a * b ^ 2) = 0)).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hmul with ha | hb2
      · subst ha
        exact ⟨rfl, eq_zero_of_pow_eq_zero (n := 3) (by linear_combination hab)⟩
      · have hb : b = 0 := eq_zero_of_pow_eq_zero (n := 2) hb2
        subst hb
        exact ⟨eq_zero_of_pow_eq_zero (n := 3) (by linear_combination hab / 4), rfl⟩
    have ⟨hx, hz⟩ := hpair x z h1 h3
    have ⟨hy, hw⟩ := hpair y w h2 h4
    exact ⟨hx, hy, hz, hw⟩
