import OMAStatements.S_mo_331545
import Mathlib.Tactic
open OMA.S_mo_331545

private lemma roots (A B C s : ℝ) : s ∈ slopes A B C ↔ A*(s*s)+B*s+C = 0 := by
  by_cases hA : A = 0
  · subst A
    by_cases hB : B = 0
    · subst B
      by_cases hC : C = 0 <;> simp [slopes, hC]
    · simp [slopes, hB]
      rw [eq_div_iff hB]
      constructor <;> intro h <;> linarith [mul_comm s B]
  · by_cases hD : 0 ≤ discrim A B C
    · simpa [slopes, hA, hD] using (quadratic_eq_zero_iff hA (Real.mul_self_sqrt hD).symm s).symm
    · simp only [slopes, if_neg hA, if_neg hD, Set.mem_empty_iff_false, false_iff]
      intro h
      exact hD ((quadratic_eq_zero_iff_discrim_eq_sq hA s).mp h ▸ sq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_331545.main := by
  intro a b c d e f h prev u next hh
  dsimp only
  have transform (s : ℝ) (hs : next = prev+2*h*s) :
      a*((next-prev)/(2*h))^2 + b*((next-prev)/(2*h))*((next-2*u+prev)/h^2) +
        c*u+d*((next-prev)/(2*h))+e*u^2+f =
      (a+2*b/h)*(s*s)+(d+2*b*(prev-u)/h^2)*s+(c*u+e*u^2+f) := by
    rw [hs]
    field_simp [ne_of_gt hh]
    ring
  constructor
  · intro hz
    let s := (next-prev)/(2*h)
    have hs : next = prev+2*h*s := by dsimp [s]; field_simp [ne_of_gt hh]; ring
    exact ⟨s, (roots ..).2 ((transform s hs) ▸ hz), hs⟩
  · rintro ⟨s, hroot, hs⟩
    rw [transform s hs]
    exact (roots ..).1 hroot
