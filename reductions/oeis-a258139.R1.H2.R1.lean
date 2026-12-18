import OMAReductions.R_oeis_a258139_R1

/-
  Existence of a prime-square plus prime representation of 6k+2 is proved for
  every k ≤ 40 outside the eight exceptional indices, by exhibiting an explicit
  prime p with 6k+2-p^2 also prime.  The remaining claim is split into a finite
  range and an unbounded tail.
-/

namespace OMA.R_oeis_a258139_R1_H2_R1

private theorem witnesses_ok :
    ∀ t ∈ ([(2, 3), (3, 3), (4, 3), (5, 3), (6, 3), (7, 5), (8, 3), (9, 3), (10, 3), (11, 3), (13, 3), (14, 5), (15, 3), (16, 3), (17, 5), (18, 3), (19, 3), (20, 3), (21, 5), (22, 5), (23, 3), (24, 3), (25, 5), (26, 3), (27, 5), (29, 3), (30, 3), (31, 3), (32, 11), (33, 3), (34, 3), (35, 7), (36, 5), (37, 5), (38, 7), (39, 3), (40, 3)] : List (ℕ × ℕ)),
      t.1 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) ∧ t.1 ≤ 40 ∧
        t.2.Prime ∧ t.2 ^ 2 < 6 * t.1 + 2 ∧ (6 * t.1 + 2 - t.2 ^ 2).Prime := by
  decide +kernel

private theorem witnesses_complete :
    ∀ n : ℕ, n ≤ 40 → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) →
      n ∈ (([(2, 3), (3, 3), (4, 3), (5, 3), (6, 3), (7, 5), (8, 3), (9, 3), (10, 3), (11, 3), (13, 3), (14, 5), (15, 3), (16, 3), (17, 5), (18, 3), (19, 3), (20, 3), (21, 5), (22, 5), (23, 3), (24, 3), (25, 5), (26, 3), (27, 5), (29, 3), (30, 3), (31, 3), (32, 11), (33, 3), (34, 3), (35, 7), (36, 5), (37, 5), (38, 7), (39, 3), (40, 3)] : List (ℕ × ℕ)).map Prod.fst) := by
  decide +kernel

private theorem from_witness {n p : ℕ}
    (hp : p.Prime) (hlt : p ^ 2 < 6 * n + 2)
    (hq : (6 * n + 2 - p ^ 2).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 :=
  ⟨p, 6 * n + 2 - p ^ 2, hp, hq, by omega⟩

private theorem finite_range :
    ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → n ≤ 40 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  intro n hnex hn
  have hmem := witnesses_complete n hn hnex
  obtain ⟨t, ht, htn⟩ := List.mem_map.mp hmem
  have hok := witnesses_ok t ht
  rw [htn] at hok
  exact from_witness (p := t.2) hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

/-- Representations of 6n+2 as p^2+q in primes, for 40 < n ≤ 400 off the exceptional list. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → 40 < n → n ≤ 400 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2

/-- Representations of 6n+2 as p^2+q in primes, for every n > 400 off the exceptional list. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → 400 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1.H2 := by
  intro h1 h2 n hnex
  rcases Nat.lt_or_ge 40 n with hgt | hle
  · rcases Nat.lt_or_ge 400 n with hgt2 | hle2
    · exact h2 n hnex hgt2
    · exact h1 n hnex hgt hle2
  · exact finite_range n hnex hle

end OMA.R_oeis_a258139_R1_H2_R1
