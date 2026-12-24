import OMAStatements.S_mo_307078
import Mathlib.Analysis.Polynomial.Order

open Polynomial

namespace OMA.Helper

private lemma root_of_nonneg_leadingCoeff {P : Polynomial ℝ}
    (hlc : 0 ≤ P.leadingCoeff) (hodd : Odd P.natDegree) :
    ∃ x : ℝ, P.eval x = 0 := by
  by_contra h
  have hn : ∀ r, ¬ P.IsRoot r := fun r hr => h ⟨r, hr⟩
  have hpos : 0 < P.eval 0 :=
    zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun r hr => (hn r hr).elim) hlc
  have hneg := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (P := P) (x := 0) (fun r hr => (hn r hr).elim) hlc
  rw [Int.cast_negOnePow_natCast, hodd.neg_one_pow, neg_one_mul] at hneg
  exact (neg_lt_zero.mpr hpos).not_ge hneg.le

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_307078.main := by
  constructor
  · intro P hodd
    rcases le_total 0 P.leadingCoeff with hlc | hlc
    · exact OMA.Helper.root_of_nonneg_leadingCoeff hlc hodd
    · obtain ⟨x, hx⟩ := OMA.Helper.root_of_nonneg_leadingCoeff (P := -P)
        (by simpa using hlc) (by simpa using hodd)
      exact ⟨x, by simpa using hx⟩
  · intro R _ _ _ P hP hex
    classical
    let S := P.roots.toFinset
    have mem_S : ∀ {x : R}, x ∈ S ↔ P.eval x = 0 := by
      intro x
      simp [S, mem_roots hP, IsRoot.def]
    obtain ⟨x, hx⟩ := hex
    have hS : S.Nonempty := ⟨x, mem_S.mpr hx⟩
    have hr := mem_S.mp (Finset.min'_mem S hS)
    have hmin : ∀ y, P.eval y = 0 → S.min' hS ≤ y :=
      fun y hy => Finset.min'_le S y (mem_S.mpr hy)
    refine ⟨S.min' hS, ⟨hr, hmin⟩, ?_⟩
    rintro y ⟨hy, hleast⟩
    exact le_antisymm (hleast _ hr) (hmin y hy)
