import OMAStatements.S_mo_325933
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_325933

theorem OMA.solution : type_of% @OMA.S_mo_325933.main := by
  have sing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
      S A d ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, d i * v i = (A *ᵥ v) i := by
    let M := diagonal d - A
    have hker (v : Fin n → ℂ) : M *ᵥ v = 0 ↔ ∀ i, d i * v i = (A *ᵥ v) i := by
      simp only [M, sub_mulVec, sub_eq_zero, funext_iff, mulVec_diagonal]
    have hu : Function.Injective M.mulVec ↔ M.det ≠ 0 :=
      mulVec_injective_iff_isUnit.trans ((isUnit_iff_isUnit_det M).trans isUnit_iff_ne_zero)
    exact ⟨fun h => let ⟨v, w, he, hn⟩ := Function.not_injective_iff.mp fun hi => hu.mp hi h;
        ⟨v - w, sub_ne_zero.mpr hn, (hker _).mp (by rw [mulVec_sub, he, sub_self])⟩,
      fun ⟨v, hv, hm⟩ => by_contra fun hd => hv (hu.mpr hd (by rw [(hker v).mpr hm, mulVec_zero]))⟩
  let smp (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1 + t, -t; t, 1 - t]
  have sdet (t : ℂ) : (smp t).det = 1 := by simp [smp, det_fin_two]; ring
  have spoly (t : ℂ) : (smp t).charpoly = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1 := by
    rw [charpoly_fin_two, sdet, show (smp t).trace = 2 by simp [smp, trace, Fin.sum_univ_two]; ring, map_one, sub_eq_add_neg]
  have seig (t e : ℂ) (v : Fin 2 → ℂ) (ht : t ≠ 0) : smp t *ᵥ v = e • v ↔ v = 0 ∨ (e = 1 ∧ v 0 = v 1) := by
    have h0 : (smp t *ᵥ v) 0 = (1 + t) * v 0 - t * v 1 := by simp [smp, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    have h1 : (smp t *ᵥ v) 1 = t * v 0 + (1 - t) * v 1 := by simp [smp, mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · intro h
      have h0' := congrFun h 0; have h1' := congrFun h 1
      simp only [h0, h1, Pi.smul_apply, smul_eq_mul] at h0' h1'
      have hd : (e - 1) * (v 0 - v 1) = 0 := by linear_combination h1' - h0'
      by_cases he : e = 1
      · right; refine ⟨he, sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left ht)⟩; rw [he] at h0'; linear_combination h0'
      · left
        have hv := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr he))
        have hz := (mul_eq_zero.mp (by rw [hv] at h0'; linear_combination -h0' : (e - 1) * v 1 = 0)).resolve_left (sub_ne_zero.mpr he)
        have hall : ∀ j, v j = 0 := Fin.forall_fin_two.mpr ⟨hv.trans hz, hz⟩
        exact funext hall
    · rintro (rfl | ⟨rfl, hv⟩)
      · simp
      · rw [funext_iff, Fin.forall_fin_two]; simp only [h0, h1, Pi.smul_apply, smul_eq_mul, one_mul, hv]; constructor <;> ring
  refine ⟨fun A d _ => ?_, ?_, fun U d => ?_⟩
  · rw [sing]; exact exists_congr fun v => and_congr_right fun _ => forall_congr' fun i => by by_cases h : v i = 0 <;> simp [h, eq_comm, eq_div_iff]
  · refine ⟨smp 1, smp 2, ![3, -1], by simp [sdet], by simp [sdet], by rw [spoly, spoly],
      fun e v => by rw [seig 1 e v (by norm_num), seig 2 e v (by norm_num)], ?_, ?_⟩
    · norm_num [S, smp, det_fin_two, diagonal_apply]
    · norm_num [S, smp, det_fin_two, diagonal_apply]
  · constructor
    · rintro ⟨hs, hd⟩; obtain ⟨v, hv, h⟩ := (sing U d).mp hs
      refine ⟨v, hv, fun i => by rw [← h i, norm_mul, hd i, one_mul], fun i => ?_⟩
      by_cases hi : v i = 0 <;> simp [hi, hd i, eq_div_iff, h i]
    · rintro ⟨v, hv, hn, hd⟩
      refine ⟨(sing U d).mpr ⟨v, hv, fun i => ?_⟩, fun i => ?_⟩
      · by_cases hi : v i = 0
        · have hz := hn i; simp only [hi, norm_zero, norm_eq_zero] at hz; simp [hi, hz]
        · exact (eq_div_iff hi).mp (by simpa only [if_neg hi] using hd i)
      · by_cases hi : v i = 0
        · simpa only [if_pos hi] using hd i
        · have he : d i = (U *ᵥ v) i / v i := by simpa only [if_neg hi] using hd i
          rw [he, norm_div, hn i, div_self (norm_ne_zero_iff.mpr hi)]
