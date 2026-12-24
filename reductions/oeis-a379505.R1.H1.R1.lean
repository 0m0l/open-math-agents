import OMAReductions.R_oeis_a379505_R1
import Mathlib

/-!
Prime powers form one class. For other positive integers, a partition requires
the divisor sum plus one to be even and at least twice the integer. At the two
smallest eligible sums the unique partition uses just the largest divisor, with
zero or one copy of (1), respectively.
-/

namespace OMA.R_oeis_a379505_R1_H1_R1

open OMA.S_oeis_a379505

private def positivePrimePower (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p ^ (k + 1)

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → positivePrimePower n → a n = 1 → ∃ k : ℕ, n = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ positivePrimePower n → n.divisors.sum id + 1 = 2 * n →
    ∃ k : ℕ, n = 2 ^ k

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ positivePrimePower n → n.divisors.sum id + 1 = 2 * (n + 1) →
    ∃ k : ℕ, n = 2 ^ k

def H4 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ positivePrimePower n →
    (∃ c : ℕ, 2 ≤ c ∧ n.divisors.sum id + 1 = 2 * (n + c)) →
    a n = 1 → ∃ k : ℕ, n = 2 ^ k

private def valid (n : ℕ) : Finset (ℕ × Finset ℕ) :=
  Finset.filter (fun q : ℕ × Finset ℕ =>
    2 * (q.1 + n + q.2.sum id) = n.divisors.sum id + 1)
    (Finset.product (Finset.range 3) (freeDivisors n).powerset)

private theorem a_of_ne_one {n : ℕ} (hn : n ≠ 1) : a n = (valid n).card := by
  simp [a, valid, hn]

theorem partition_sum {n : ℕ} (hn : 1 < n) (ha : a n = 1) :
    ∃ c : ℕ, n.divisors.sum id + 1 = 2 * (n + c) := by
  rw [a_of_ne_one (by omega)] at ha
  have hpos : 0 < (valid n).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  have he := (Finset.mem_filter.mp hq).2
  exact ⟨q.1 + q.2.sum id, by omega⟩

theorem a_eq_one_of_small_surplus {n c : ℕ} (hn : 1 < n) (hc : c ≤ 1)
    (hsum : n.divisors.sum id + 1 = 2 * (n + c)) : a n = 1 := by
  rw [a_of_ne_one (by omega), Finset.card_eq_one]
  refine ⟨(c, ∅), ?_⟩
  ext q
  rw [valid, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hm
    have he : q.1 + q.2.sum id = c := by
      have h := hm.2
      omega
    have hs := (Finset.mem_product.mp hm.1).2
    have hs0 : q.2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hfree : d ∈ freeDivisors n := Finset.mem_powerset.mp hs hd
      have herase := (Finset.mem_erase.mp hfree).2
      have hne := (Finset.mem_erase.mp herase).1
      have hpos := Nat.pos_of_mem_divisors (Finset.mem_erase.mp herase).2
      have hdle : d ≤ q.2.sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
      omega
    exact Prod.ext (by simpa [hs0] using he) hs0
  · rintro rfl
    simpa [show c < 3 by omega, add_comm c n] using hsum.symm

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a379505_R1.H1 := by
  intro h1 h2 h3 h4 n hn ha
  by_cases hn1 : n = 1
  · exact ⟨0, by simpa using hn1⟩
  have hlt : 1 < n := by omega
  by_cases hp : positivePrimePower n
  · exact h1 n hlt hp ha
  obtain ⟨c, hc⟩ := partition_sum hlt ha
  rcases c with _ | c
  · exact h2 n hlt hp (by simpa using hc)
  rcases c with _ | c
  · exact h3 n hlt hp hc
  exact h4 n hlt hp ⟨c + 2, by omega, hc⟩ ha

end OMA.R_oeis_a379505_R1_H1_R1
