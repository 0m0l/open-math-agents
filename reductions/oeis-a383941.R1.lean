import OMAStatements.S_oeis_a383941
import Mathlib

/-!
For a single prime, an unobstructed choice occurs within the next two stages.
This proves occurrence of all prime powers. The remaining cases ask for
simultaneous avoidance of a finite set of primes, which depends only on
the prime support of the proposed term.
-/

namespace OMA.R_oeis_a383941_R1

open OMA.S_oeis_a383941

private def candidates (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}

private theorem next_eq (n : ℕ) : a (n + 1) = sInf (candidates n) := by
  unfold a at *
  rw [terms]
  simp [candidates, a]

private theorem terms_extend (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  rw [next_eq, terms]
  rfl

private theorem sum_step (n : ℕ) : (terms (n + 1)).sum = (terms n).sum + a (n + 1) := by
  rw [terms_extend]
  simp

private theorem member_le_sum {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hm with here | later
    · omega
    · have := ih later
      omega

private theorem zero_choice : 1 ∈ candidates 0 := by
  simp [candidates, terms, a]

private theorem nonempty (n : ℕ) : (candidates n).Nonempty := by
  induction n with
  | zero => exact ⟨1, zero_choice⟩
  | succ n ih =>
    have good : a (n + 1) ∈ candidates n := by
      rw [next_eq]
      exact Nat.sInf_mem ih
    let u := a (n + 1)
    let s := (terms (n + 1)).sum
    let k := 1 + s * u
    have hPos : 1 ≤ u := good.1
    have oneStep : s ≤ s * u := by
      simpa only [mul_one] using Nat.mul_le_mul_left s hPos
    have gt : s < k := by dsimp [k]; omega
    refine ⟨k, by omega, ?_, ?_, ?_⟩
    · intro hit
      exact gt.not_ge (member_le_sum hit)
    · change Nat.Coprime k u
      apply Nat.Coprime.symm
      change Nat.Coprime u (1 + s * u)
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    · change Nat.Coprime k s
      apply Nat.Coprime.symm
      change Nat.Coprime s (1 + s * u)
      rw [mul_comm s u, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _

private theorem chosen (n : ℕ) : a (n + 1) ∈ candidates n := by
  rw [next_eq]
  exact Nat.sInf_mem (nonempty n)

private theorem chosen_le {n m : ℕ} (hm : m ∈ candidates n) : a (n + 1) ≤ m := by
  rw [next_eq]
  exact Nat.sInf_le hm

private theorem occurrence {m n : ℕ} :
    m ∈ terms n ↔ ∃ i : ℕ, i ≤ n ∧ a i = m := by
  induction n with
  | zero => simp [terms, a, eq_comm]
  | succ n ih =>
    rw [terms_extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, bound, eq⟩ | atLast)
      · exact ⟨i, by omega, eq⟩
      · exact ⟨n + 1, le_rfl, atLast.symm⟩
    · rintro ⟨i, bound, eq⟩
      by_cases last : i = n + 1
      · exact Or.inr (by rw [← last]; exact eq.symm)
      · exact Or.inl ⟨i, by omega, eq⟩

private theorem no_repeat : Function.Injective a := by
  intro i j eq
  have unequal {i j : ℕ} (lt : i < j) : a i ≠ a j := by
    intro identical
    cases j with
    | zero => omega
    | succ j =>
      have earlier : a (j + 1) ∈ terms j := occurrence.mpr ⟨i, by omega, identical⟩
      exact (chosen j).2.1 earlier
  obtain lt | rfl | gt := lt_trichotomy i j
  · exact (unequal lt eq).elim
  · rfl
  · exact (unequal gt eq.symm).elim

private theorem eventually_large (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, m < a i := by
  let low : Set ℕ := {i | a i ≤ m}
  have finiteImage : (a '' low).Finite := (Set.finite_Iic m).subset (by
    rintro _ ⟨i, hi, rfl⟩
    exact hi)
  have finite : low.Finite := finiteImage.of_finite_image no_repeat.injOn
  obtain ⟨N, bound⟩ := finite.bddAbove
  refine ⟨N + 1, fun i later => ?_⟩
  by_contra! small
  have le : i ≤ N := bound (show i ∈ low from small)
  omega

private theorem after_divisible_sum {p n : ℕ} (hp : p.Prime) (has : p ∣ (terms n).sum) :
    ¬ p ∣ a (n + 1) ∧ ¬ p ∣ (terms (n + 1)).sum := by
  have fresh : ¬ p ∣ a (n + 1) := hp.coprime_iff_not_dvd.mp ((chosen n).2.2.2.symm.of_dvd_left has)
  refine ⟨fresh, fun next => fresh ?_⟩
  rw [sum_step] at next
  exact (Nat.dvd_add_iff_right has).mpr next

private theorem single_prime_soon {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ N + 2 ∧ ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum := by
  by_cases sum : p ∣ (terms N).sum
  · exact ⟨N + 1, by omega, by omega, after_divisible_sum hp sum⟩
  by_cases term : p ∣ a N
  · by_cases more : p ∣ (terms (N + 1)).sum
    · exact ⟨N + 1 + 1, by omega, by omega, after_divisible_sum hp more⟩
    · have notNext : ¬ p ∣ a (N + 1) :=
        hp.coprime_iff_not_dvd.mp ((chosen N).2.2.1.symm.of_dvd_left term)
      exact ⟨N + 1, by omega, by omega, notNext, more⟩
  · exact ⟨N, le_rfl, by omega, term, sum⟩

private theorem coprime_of_avoids {m x : ℕ} (nz : m ≠ 0)
    (avoid : ∀ p ∈ m.primeFactors, ¬ p ∣ x) : Nat.Coprime m x := by
  change Nat.gcd m x = 1
  by_contra common
  obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd common
  exact avoid p (Nat.mem_primeFactors.mpr
    ⟨prime, divides.trans (Nat.gcd_dvd_left _ _), nz⟩)
    (divides.trans (Nat.gcd_dvd_right _ _))

/-- Simultaneous avoidance of prime supports containing 2. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, 2 ≤ P.card → 2 ∈ P → (∀ p ∈ P, p.Prime) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum

/-- Simultaneous avoidance of prime supports made up of odd primes. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, 2 ≤ P.card → 2 ∉ P → (∀ p ∈ P, p.Prime) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383941.main := by
  intro evenSupport oddSupport m
  by_cases zero : m = 0
  · subst m
    exact ⟨0, rfl⟩
  by_cases one : m = 1
  · subst m
    exact ⟨1, le_antisymm (chosen_le zero_choice) (chosen 0).1⟩
  by_contra! omitted
  obtain ⟨N, large⟩ := eventually_large m
  let P := m.primeFactors
  have primeP : ∀ p ∈ P, p.Prime := fun _ hm => (Nat.mem_primeFactors.mp hm).1
  have someAvoid : ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum := by
    by_cases many : 2 ≤ P.card
    · by_cases two : 2 ∈ P
      · exact evenSupport P many two primeP N
      · exact oddSupport P many two primeP N
    · obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
      have mem : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, dvd, zero⟩
      obtain ⟨n, bound, _, good⟩ := single_prime_soon hp N
      refine ⟨n, bound, fun q hq => ?_⟩
      have eq : q = p := Finset.card_le_one.mp (by omega : P.card ≤ 1) q hq p mem
      rwa [eq]
  obtain ⟨n, bound, avoids⟩ := someAvoid
  have fresh : m ∉ terms n := by
    intro appeared
    obtain ⟨i, _, eq⟩ := occurrence.mp appeared
    exact omitted i eq
  have candidate : m ∈ candidates n := ⟨by omega, fresh,
    coprime_of_avoids zero (fun q hq => (avoids q hq).1),
    coprime_of_avoids zero (fun q hq => (avoids q hq).2)⟩
  exact (large (n + 1) (by omega)).not_ge (chosen_le candidate)

end OMA.R_oeis_a383941_R1
