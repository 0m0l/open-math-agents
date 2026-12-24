import OMAStatements.S_oeis_a356851
import Mathlib

-- Reduction oeis-a356851.R1 of A356851: a(1) = 1, a(2) = 2, a(3) = 4; for n > 3, a(n) is the smallest positive number not occurring earlier such that a(n) shares a factor
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving both of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined: if the two newest terms `a, b` share a factor, let
  `p = minFac (gcd a b)` and let `q` be a prime above the sum of all terms. Then `p * q` is new,
  has `Omega = 2`, and shares the factor `p` with both newest terms (`adm_nonempty`). (A large
  power of the product of all terms would not do: the term `1` shares no factor with anything.)
* the chosen term is new and is not `1` (which is already used), so `Omega ≥ 1` and it shares a
  factor with the newest term; hence the two newest terms always share a factor (`step`, `inv`);
* `terms (k + 1)` reversed is `terms k` reversed with one more entry, so `a n` can be read off any
  later list (`a_eq`). Every term is positive and the lists have no repetitions, so `a` is
  injective on `n ≥ 1` (`a_pos`, `a_inj`).
Surjectivity is split at 100. `H1`: every `m ≤ 100` occurs; numerically all of them occur among
the first 212 terms, the largest of which is 534. `H2`: every `m > 100` occurs, the open part.
-/

namespace OMA.R_oeis_a356851_R1

open OMA.S_oeis_a356851

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, a n = m

/-- The open tail of the permutation claim: every `m > 100` occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ n : ℕ, a n = m

/-- If the two newest terms share a factor, the candidate set of `next` is nonempty. -/
theorem adm_nonempty (x y : ℕ) (rest : List ℕ) (h : 1 < Nat.gcd x y) :
    {k : ℕ | 0 < k ∧ k ∉ x :: y :: rest ∧
      ∀ z ∈ (x :: y :: rest).take k.primeFactorsList.length, 1 < Nat.gcd k z}.Nonempty := by
  set l := x :: y :: rest with hl
  have hp : (Nat.gcd x y).minFac.Prime := Nat.minFac_prime (by omega)
  set p := (Nat.gcd x y).minFac with hpdef
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (l.sum + 1)
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hlen : (p * q).primeFactorsList.length = 2 := by
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq, List.length_append,
      Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
    rfl
  have hpx : p ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left x y)
  have hpy : p ∣ y := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right x y)
  refine ⟨p * q, Nat.mul_pos hp0 hq0, ?_, ?_⟩
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : q ≤ p * q := Nat.le_mul_of_pos_left q hp0
    omega
  · rw [hlen]
    intro z hz
    have hz' : z = x ∨ z = y := by
      simp only [hl, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz
    have hpz : p ∣ z := by
      rcases hz' with rfl | rfl
      · exact hpx
      · exact hpy
    have hz0 : 0 < Nat.gcd (p * q) z := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp0 hq0)
    have := Nat.le_of_dvd hz0 (Nat.dvd_gcd (dvd_mul_right p q) hpz)
    have := hp.two_le
    omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

/-- The new term is positive, unused, and shares a factor with the newest term. -/
theorem step {x y : ℕ} {rest : List ℕ} (h : 1 < Nat.gcd x y) (h1 : 1 ∈ x :: y :: rest) :
    0 < next (x :: y :: rest) ∧ next (x :: y :: rest) ∉ x :: y :: rest ∧
      1 < Nat.gcd (next (x :: y :: rest)) x := by
  have hs := Nat.sInf_mem (adm_nonempty x y rest h)
  have hs' : 0 < next (x :: y :: rest) ∧ next (x :: y :: rest) ∉ x :: y :: rest ∧
      ∀ z ∈ (x :: y :: rest).take (next (x :: y :: rest)).primeFactorsList.length,
        1 < Nat.gcd (next (x :: y :: rest)) z := hs
  obtain ⟨hpos, hnew, hall⟩ := hs'
  refine ⟨hpos, hnew, ?_⟩
  have hne1 : next (x :: y :: rest) ≠ 1 := fun he => hnew (he ▸ h1)
  have hne : (next (x :: y :: rest)).primeFactorsList ≠ [] :=
    (Nat.primeFactorsList_ne_nil _).mpr (by omega)
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
  apply hall
  rw [hc, List.length_cons, List.take_succ_cons]
  exact List.mem_cons_self

/-- The invariant: shape `x :: y :: rest` with `gcd x y > 1`, no repetitions, positive entries,
`1` present, and `k + 3` entries. -/
theorem inv (k : ℕ) : (∃ x y rest, terms k = x :: y :: rest ∧ 1 < Nat.gcd x y) ∧
    (terms k).Nodup ∧ (∀ z ∈ terms k, 0 < z) ∧ 1 ∈ terms k ∧ (terms k).length = k + 3 := by
  induction k with
  | zero => exact ⟨⟨4, 2, [1], rfl, by decide⟩, by decide, by decide, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨⟨x, y, rest, hxy, hg⟩, hnd, hpos, h1, hlen⟩ := ih
    rw [hxy] at hnd hpos h1
    obtain ⟨s1, s2, s3⟩ := step hg h1
    rw [terms_succ, hxy]
    refine ⟨⟨_, x, y :: rest, rfl, s3⟩, List.nodup_cons.mpr ⟨s2, hnd⟩, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact s1
      · exact hpos z hz
    · exact List.mem_cons_of_mem _ h1
    · rw [List.length_cons, ← hxy, hlen]

theorem rev_prefix (k d : ℕ) : ∃ s, (terms (k + d)).reverse = (terms k).reverse ++ s := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ++ [next (terms (k + d))], ?_⟩
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, hs, List.append_assoc]

theorem len_lt {n N : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) : n - 1 < (terms N).reverse.length := by
  rw [List.length_reverse, (inv N).2.2.2.2]
  omega

theorem a_eq {n N : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) : a n = (terms N).reverse.getD (n - 1) 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s, hs⟩ := rev_prefix n d
  unfold a
  rw [if_neg (by omega), hs, List.getD_append _ _ _ _ (len_lt h1 le_rfl)]

theorem a_pos {n : ℕ} (h1 : 1 ≤ n) : 0 < a n := by
  rw [a_eq h1 le_rfl, List.getD_eq_getElem _ _ (len_lt h1 le_rfl)]
  exact (inv n).2.2.1 _ (List.mem_reverse.mp (List.getElem_mem _))

theorem a_inj {n n' : ℕ} (h1 : 1 ≤ n) (h1' : 1 ≤ n') (he : a n = a n') : n = n' := by
  rw [a_eq h1 (le_max_left n n'), a_eq h1' (le_max_right n n'),
    List.getD_eq_getElem _ _ (len_lt h1 (le_max_left n n')),
    List.getD_eq_getElem _ _ (len_lt h1' (le_max_right n n'))] at he
  have hnd : (terms (max n n')).reverse.Nodup := List.nodup_reverse.mpr (inv _).2.1
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356851.main := by
  intro h1 h2
  refine ⟨fun n hn => a_pos hn, fun n hn n' hn' he => a_inj hn hn' he, ?_⟩
  intro m hm
  have hm' : 1 ≤ m := hm
  obtain ⟨n, hn⟩ : ∃ n, a n = m := by
    rcases Nat.lt_or_ge 100 m with h | h
    · exact h2 m h
    · exact h1 m hm' h
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [a] at hn
      omega
    · exact h
  exact ⟨n, hn1, hn⟩

end OMA.R_oeis_a356851_R1
