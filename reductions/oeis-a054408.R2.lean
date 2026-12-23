import OMAStatements.S_oeis_a054408
import Mathlib.Tactic

-- Reduction oeis-a054408.R2 of A054408: a(n) = smallest positive integer not already in sequence such that the partial sum a(1)+...+a(n) is prime.
-- Credit: @pat198707
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Thanks: the existence argument follows @lania980 (merged oeis-a054408.R1.H1, idea by @shingokmg);
-- partialSum_succ follows @hafidh561 (oeis-a054408.R1).

/-!
# A054408 reduced to primes among shifted partial sums

From step 2 on every partial sum `S_n` is an odd prime, so every later term is even and no odd
number is ever eligible again. By strong induction on the even number `k`: once all smaller
even numbers have occurred (say by step `K`), at any step `n ≥ K + 2` with `S_n + k` prime the
only eligible candidate below or at `k` is `k` itself, so `k` is taken there (or earlier).
Hence it suffices that for every even `k > 0`, `S_n + k` is prime for infinitely many `n`:
`H1` for `3 ∤ k`, `H2` for `3 ∣ k` (then `S_n + k` is never divisible by `3`).
The existence of the greedy sequence is proved here.
-/

namespace OMA.R_oeis_a054408_R2
open OMA.S_oeis_a054408

/-- For every even `k > 0` not divisible by `3`, infinitely many partial sums `S_n` of a greedy
sequence have `S_n + k` prime. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → ¬ 3 ∣ k →
  ∀ N : ℕ, ∃ n, N ≤ n ∧ (partialSum a n + k).Prime

/-- For every even `k > 0` divisible by `3`, infinitely many partial sums `S_n` of a greedy
sequence have `S_n + k` prime. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → 3 ∣ k →
  ∀ N : ℕ, ∃ n, N ≤ n ∧ (partialSum a n + k).Prime

lemma partialSum_succ (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  unfold partialSum
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert]
  · ring
  · simp [Finset.mem_Icc]

lemma has_extension (a : ℕ → ℕ) (n : ℕ) : ∃ m, eligible a n m := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (2 * partialSum a n + 2)
  refine ⟨p - partialSum a n, by omega, ?_, ?_⟩
  · intro member
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp member
    have le : a i ≤ partialSum a n := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi
    omega
  · rwa [show partialSum a n + (p - partialSum a n) = p by omega]

lemma exists_greedy : ∃ a : ℕ → ℕ, IsGreedy a := by
  classical
  choose nt hnt using fun (a : ℕ → ℕ) (n : ℕ) =>
    (⟨Nat.find (has_extension a n), Nat.find_spec (has_extension a n),
      fun m h => Nat.find_min' (has_extension a n) h⟩ :
      ∃ c, eligible a n c ∧ ∀ m, eligible a n m → c ≤ m)
  let stage : ℕ → ℕ → ℕ := fun n =>
    Nat.rec (fun _ => 0) (fun n s => Function.update s (n + 1) (nt s n)) n
  have stage_succ : ∀ n, stage (n + 1) = Function.update (stage n) (n + 1) (nt (stage n) n) :=
    fun n => rfl
  have agrees : ∀ n i, i ≤ n → stage n i = stage i i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with h | h
      · rw [h]
      · rw [stage_succ, Function.update_of_ne (by omega)]
        exact ih i (by omega)
  refine ⟨fun i => stage i i, fun n => ?_⟩
  have eq : stage (n + 1) (n + 1) = nt (stage n) n := by
    rw [stage_succ]; simp
  have transfer : ∀ m, eligible (stage n) n m ↔ eligible (fun i => stage i i) n m := by
    intro m
    have sameSet : used (stage n) n = used (fun i => stage i i) n :=
      Finset.image_congr (fun i hi => agrees n i (Finset.mem_Icc.mp hi).2)
    have sameSum : partialSum (stage n) n = partialSum (fun i => stage i i) n :=
      Finset.sum_congr rfl (fun i hi => agrees n i (Finset.mem_Icc.mp hi).2)
    simp only [eligible, sameSet, sameSum]
  have e := hnt (stage n) n
  refine ⟨?_, ?_⟩
  · show eligible _ n (stage (n + 1) (n + 1))
    rw [eq]; exact (transfer _).mp e.1
  · intro m hm
    show stage (n + 1) (n + 1) ≤ m
    rw [eq]; exact e.2 m ((transfer m).mpr hm)

/-- From step 2 on, the partial sums are odd. -/
lemma sum_odd {a : ℕ → ℕ} (ha : IsGreedy a) :
    ∀ n, 2 ≤ n → 3 ≤ partialSum a n ∧ partialSum a n % 2 = 1 := by
  have hprime : ∀ n, (partialSum a (n + 1)).Prime := fun n => by
    rw [partialSum_succ]; exact (ha n).1.2.2
  have h1 : partialSum a 1 = a 1 := by
    rw [partialSum_succ]; simp [partialSum]
  have hpos : ∀ n, 0 < a (n + 1) := fun n => (ha n).1.1
  have hne : a 2 ≠ a 1 := by
    intro h
    apply (ha 1).1.2.1
    rw [h]
    exact Finset.mem_image.mpr ⟨1, by simp, rfl⟩
  have h2 : 3 ≤ partialSum a 2 := by
    rw [partialSum_succ, h1]
    show 3 ≤ a 1 + a 2
    have p1 : 0 < a 1 := (ha 0).1.1
    have p2 : 0 < a 2 := (ha 1).1.1
    omega
  have hge : ∀ n, 2 ≤ n → 3 ≤ partialSum a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h2
    | succ n _ ih => rw [partialSum_succ]; omega
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := hge (m + 1) hn
  rcases (hprime m).eq_two_or_odd with h | h
  · omega
  · exact ⟨this, h⟩

/-- From step 2 on, no odd number is eligible. -/
lemma no_odd {a : ℕ → ℕ} (ha : IsGreedy a) {n m : ℕ} (hn : 2 ≤ n) (hm : m % 2 = 1) :
    ¬ (partialSum a n + m).Prime := by
  intro hp
  have hs := sum_odd ha n hn
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054408.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_greedy
  refine ⟨a, ha, ?_⟩
  have hinf : ∀ k, Even k → 0 < k → ∀ N, ∃ n, N ≤ n ∧ (partialSum a n + k).Prime := by
    intro k he hk
    by_cases h3 : 3 ∣ k
    · exact h2 a ha k he hk h3
    · exact h1 a ha k he hk h3
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro he hk
  have ih' : ∀ j < k, ∃ n, 1 ≤ n ∧ (Even j → 0 < j → a n = j) := by
    intro j hj
    by_cases hj' : Even j ∧ 0 < j
    · obtain ⟨n, hn1, hn⟩ := ih j hj hj'.1 hj'.2
      exact ⟨n, hn1, fun _ _ => hn⟩
    · exact ⟨1, le_refl _, fun e p => absurd ⟨e, p⟩ hj'⟩
  choose! f hf1 hf using ih'
  obtain ⟨n, hn, hp⟩ := hinf k he hk (∑ v ∈ Finset.range k, f v + 2)
  by_cases hku : k ∈ used a n
  · obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp hku
    exact ⟨i, (Finset.mem_Icc.mp hi).1, eq⟩
  · refine ⟨n + 1, by omega, ?_⟩
    obtain ⟨hel, hmin⟩ := ha n
    have hle : a (n + 1) ≤ k := hmin k ⟨hk, hku, hp⟩
    by_contra hne
    have hlt : a (n + 1) < k := lt_of_le_of_ne hle hne
    obtain ⟨hpos, hnot, hpr⟩ := hel
    rcases Nat.even_or_odd (a (n + 1)) with hev | hod
    · apply hnot
      have hfle : f (a (n + 1)) ≤ ∑ v ∈ Finset.range k, f v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
      exact Finset.mem_image.mpr ⟨f (a (n + 1)),
        Finset.mem_Icc.mpr ⟨hf1 _ hlt, by omega⟩, hf _ hlt hev hpos⟩
    · exact no_odd ha (by omega) (Nat.odd_iff.mp hod) hpr

end OMA.R_oeis_a054408_R2
