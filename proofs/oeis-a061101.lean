import OMAStatements.S_oeis_a061101

/- Colin Barker's formula and Robert Israel's residue criterion (OEIS A061101).
   Builds on Sudharsan Rajendiran's first Lean proof, PR #28512. -/
open OMA.S_oeis_a061101

private def root (i : ℕ) := 9 * (i / 2) + 4 + i % 2

private lemma residues (x : ℕ) : digitalRoot (x ^ 2) = 7 ↔ x % 9 = 4 ∨ x % 9 = 5 := by
  have h (m : ℕ) : digitalRoot m = 7 ↔ m % 9 = 7 := by
    unfold digitalRoot
    split_ifs with hm
    · simp [hm]
    · omega
  rw [h, Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0 < 9)
  interval_cases x % 9 <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a061101.main := by
  let P := fun m : ℕ => IsSquare m ∧ digitalRoot m = 7
  let f := fun i => root i ^ 2
  have inc : StrictMono root := strictMono_nat_of_lt_succ fun i => by unfold root; omega
  have mono : StrictMono f := inc.nat_pow (by decide)
  have image : Set.ofPred P = Set.range f := by
    ext m
    change (IsSquare m ∧ digitalRoot m = 7) ↔ ∃ i, root i ^ 2 = m
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      rw [← sq, residues] at hx
      refine ⟨2 * (x / 9) + (x % 9 - 4), ?_⟩
      rw [← sq]
      congr 1
      unfold root
      omega
    · rintro ⟨i, rfl⟩
      exact ⟨⟨_, sq _⟩, (residues _).2 (by unfold root; omega)⟩
  have inf : (Set.ofPred P).Infinite := image ▸ Set.infinite_range_of_injective mono.injective
  have enum := ((Nat.nth_strictMono inf).range_inj mono).mp ((Nat.range_nth_of_infinite inf).trans image)
  intro n hn
  have term : a n = root (n - 1) ^ 2 := congrFun enum (n - 1)
  rw [term, Nat.cast_pow]
  have formula (z : ℤ) (hz : 2 * (root (n - 1) : ℤ) = z) :
      4 * (root (n - 1) : ℤ) ^ 2 = z ^ 2 := by rw [← hz]; ring
  constructor <;> rintro ⟨j, hj⟩ <;> apply formula <;> unfold root <;> omega
