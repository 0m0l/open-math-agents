import OMAStatements.S_oeis_a222296

-- Reduction oeis-a222296.R1 of A222296: Fibonacci numbers by their binary digit sum.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a222296_R1

/-- Each row contains nothing beyond the Fibonacci numbers listed for it (the open core:
eleven containments, one per row). -/
def H1 : Prop :=
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 3 →
      (m = 13 ∨ m = 21)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 4 →
      (m = 89 ∨ m = 610 ∨ m = 2584)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 5 →
      (m = 55 ∨ m = 233 ∨ m = 4181)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 6 →
      (m = 377 ∨ m = 10946 ∨ m = 46368 ∨ m = 75025)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 7 →
      (m = 1597)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 8 →
      (m = 987 ∨ m = 6765 ∨ m = 17711 ∨ m = 832040)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 9 →
      (m = 121393 ∨ m = 2178309)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 10 →
      (m = 39088169)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 11 →
      (m = 28657 ∨ m = 196418 ∨ m = 317811 ∨ m = 1346269 ∨ m = 9227465)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 12 →
      (m = 514229 ∨ m = 5702887 ∨ m = 14930352 ∨ m = 63245986 ∨ m = 4807526976)) ∧
  (∀ m : ℕ, m ∈ _root_.OMA.S_oeis_a222296.row 13 →
      (m = 3524578 ∨ m = 2971215073))

/-- Every number listed for a row really is a Fibonacci number with that binary digit sum
(a finite check: the Fibonacci indices run from 7 to 48). -/
def H2 : Prop :=
  (∀ m : ℕ, (m = 13 ∨ m = 21) →
      m ∈ _root_.OMA.S_oeis_a222296.row 3) ∧
  (∀ m : ℕ, (m = 89 ∨ m = 610 ∨ m = 2584) →
      m ∈ _root_.OMA.S_oeis_a222296.row 4) ∧
  (∀ m : ℕ, (m = 55 ∨ m = 233 ∨ m = 4181) →
      m ∈ _root_.OMA.S_oeis_a222296.row 5) ∧
  (∀ m : ℕ, (m = 377 ∨ m = 10946 ∨ m = 46368 ∨ m = 75025) →
      m ∈ _root_.OMA.S_oeis_a222296.row 6) ∧
  (∀ m : ℕ, (m = 1597) →
      m ∈ _root_.OMA.S_oeis_a222296.row 7) ∧
  (∀ m : ℕ, (m = 987 ∨ m = 6765 ∨ m = 17711 ∨ m = 832040) →
      m ∈ _root_.OMA.S_oeis_a222296.row 8) ∧
  (∀ m : ℕ, (m = 121393 ∨ m = 2178309) →
      m ∈ _root_.OMA.S_oeis_a222296.row 9) ∧
  (∀ m : ℕ, (m = 39088169) →
      m ∈ _root_.OMA.S_oeis_a222296.row 10) ∧
  (∀ m : ℕ, (m = 28657 ∨ m = 196418 ∨ m = 317811 ∨ m = 1346269 ∨ m = 9227465) →
      m ∈ _root_.OMA.S_oeis_a222296.row 11) ∧
  (∀ m : ℕ, (m = 514229 ∨ m = 5702887 ∨ m = 14930352 ∨ m = 63245986 ∨ m = 4807526976) →
      m ∈ _root_.OMA.S_oeis_a222296.row 12) ∧
  (∀ m : ℕ, (m = 3524578 ∨ m = 2971215073) →
      m ∈ _root_.OMA.S_oeis_a222296.row 13)

lemma h2_true : H2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨8, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl
    · exact ⟨⟨11, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨15, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨18, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl
    · exact ⟨⟨10, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨13, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨19, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨⟨14, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨21, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨24, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨25, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl
    · exact ⟨⟨17, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨⟨16, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨20, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨22, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨30, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl
    · exact ⟨⟨26, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨32, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl
    · exact ⟨⟨38, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨23, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨27, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨28, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨31, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨35, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨29, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨34, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨36, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨39, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨48, by norm_num⟩, by norm_num⟩
  · intro m hm
    simp only [_root_.OMA.S_oeis_a222296.row, Set.mem_setOf_eq]
    rcases hm with rfl | rfl
    · exact ⟨⟨33, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨47, by norm_num⟩, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222296.main := by
  intro h1 h2
  obtain ⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h1
  obtain ⟨b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a3 m, b3 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a4 m, b4 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a5 m, b5 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a6 m, b6 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a7 m, b7 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a8 m, b8 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a9 m, b9 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a10 m, b10 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a11 m, b11 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a12 m, b12 m⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨a13 m, b13 m⟩

end OMA.R_oeis_a222296_R1
