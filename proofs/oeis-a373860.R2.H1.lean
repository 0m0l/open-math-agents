import OMAReductions.R_oeis_a373860_R2

-- Credit: @KGH1113
open OMA.S_oeis_a373860

namespace A373860Fixed

private def values : List ℕ :=
  [1, 2, 3, 4, 6, 8, 9, 12, 10, 14, 5, 15, 20, 7, 18, 16,
   21, 28, 22, 24, 11, 27, 33, 30, 26, 25, 36, 13, 35, 39, 40, 32,
   34, 38, 17, 42, 19, 51, 57, 45, 48, 44, 46, 50, 23, 54, 52, 56,
   58, 49, 69, 63, 60, 29, 66, 55, 87, 65, 72, 62, 64, 31, 70, 68,
   74, 76, 37, 93, 111, 75, 78, 80, 81, 84, 82, 77, 90, 41, 88, 85,
   123, 95, 96, 86, 92, 43, 100, 94, 98, 47, 129, 141, 99, 102, 91, 105,
   104, 106, 108, 53, 110, 112, 114, 116, 117, 159, 120, 118, 115, 126, 59, 125,
   177, 130, 119, 132, 122, 121, 133, 143, 140, 61, 154, 124, 128, 134, 136, 67]

private def initialTerms (k : ℕ) : List ℕ := (values.take (k + 4)).reverse

private def eligible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)

private def valid (k : ℕ) : Bool :=
  let l := initialTerms k
  let m := values.getD (k + 4) 0
  let p := partner l
  decide (initialTerms (k + 1) = m :: l) &&
    decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m p) &&
    (List.range m).all (fun j => decide (j = 0 ∨ Nat.gcd j p ≤ 1 ∨ j ∈ l))

private theorem validRows : (List.range 124).all valid = true := by decide +kernel

/-- Each row appends an eligible value and rules out every smaller choice. -/
private theorem rows (i : Fin 124) :
    let l := initialTerms i.val
    let m := values.getD (i.val + 4) 0
    initialTerms (i.val + 1) = m :: l ∧ eligible l m ∧ ∀ j : Fin m, ¬ eligible l j.val := by
  have h := (List.all_eq_true.mp validRows) i.val (List.mem_range.mpr i.isLt)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  rintro j ⟨hp, hu, hg⟩
  rcases h.2 j.val j.isLt with hz | hc | hm
  · omega
  · omega
  · exact hu hm

private theorem initialTerms_eq (k : ℕ) (hk : k ≤ 124) : terms k = initialTerms k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let m := values.getD (k + 4) 0
    obtain ⟨hs, hm, hmin⟩ := rows ⟨k, by omega⟩
    have least : IsLeast {j : ℕ | eligible (initialTerms k) j} m := by
      refine ⟨hm, ?_⟩
      intro j hj
      by_contra! h
      exact hmin ⟨j, h⟩ hj
    rw [terms, ih (by omega), hs]
    exact congrArg (fun v => v :: initialTerms k) least.csInf_eq

end A373860Fixed

theorem OMA.solution : OMA.R_oeis_a373860_R2.H1 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  have h := A373860Fixed.initialTerms_eq 124 (by decide)
  rw [OMA.R_oeis_a373860_R2.a_as_getD (k := 124) (by omega), h]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
