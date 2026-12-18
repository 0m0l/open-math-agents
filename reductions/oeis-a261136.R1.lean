import OMAStatements.S_oeis_a261136
import Mathlib

-- Credit: @MBimrose

/-!
# Reduction oeis-a261136.R1: the conjecture in A260753 implies A261136 is infinite

A261136 is the set of primes `p` such that `prime(p) - p + 1 = prime(q)` for some prime `q`, and the
entry says in as many words: "The entry records that the conjecture in A260753 implies that this
sequence has infinitely many terms." This reduction proves exactly that implication:
`H1 → H2 → {p : ℕ | p.Prime ∧ ∃ q, q.Prime ∧ prime(p) - p + 1 = prime(q)}.Infinite`.

Throughout, `prime(n)` is the `n`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`,
as in both statement files.

* `H1` is the conjecture of Zhi-Wei Sun stated in A260753, written out in full: for every choice of
  signs `s, t ∈ {1, -1}` every positive rational is a ratio `m / n` of two elements of
  `S s t = {k > 0 | prime(prime(k)) + s * prime(k) + t is prime}`. It is copied verbatim from
  `statements/oeis-a260753.lean`, with `prime` and `S` unfolded (`Nat.nth Nat.Prime (k - 1)` for
  `prime k`, and `m ∈ S s t` for the conjunction that defines it), because a theorem's name denotes
  its proof and not its statement: `OMA.S_oeis_a260753.main` is *definitionally* this proposition,
  so a proof of it can be passed straight to `H1`.
* `H2` is the elementary finiteness the step needs: the level sets of `k ↦ prime(k)` are finite,
  `{k : ℕ | prime(k) ≤ B}` being contained in `{0, …, B + 1}` since `prime(k) ≥ k + 1`. This is the
  injectivity of `Nat.nth Nat.Prime`, in the only form the argument uses; it says nothing about the
  target set.

Why the implication holds. Reading the signs `s = -1`, `t = 1` off `H1`, an `m ∈ S (-1) 1` is a
`k > 0` with `prime(prime(k)) - prime(k) + 1` prime, so its *index* `prime(k)` is a term of
A261136: `prime(k)` is prime, and `prime(prime(k)) - prime(k) + 1 = prime(q)` is literally the
defining equation of the target set with `p = prime(k)` (the integer equation of `S`, in which
`prime(prime(k)) ≥ prime(k)` so that truncated subtraction is honest, is turned into the `ℕ`
equation by `arith` below). So the index map `k ↦ prime(k)` carries `S (-1) 1` into the target set.
If the target set were finite, `H2` would make the preimage of `S (-1) 1` finite, hence bounded,
say by `B`. But `H1` applied to the positive rational `B + 1` gives `m ∈ S (-1) 1` and `n ∈ S (-1) 1`
with `m / n = B + 1`, and `n ≥ 1`, so `m ≥ B + 1 > B`: a contradiction. `H1` therefore supplies
terms of A261136 of unbounded size, which is its infinitude.
-/

namespace OMA.R_oeis_a261136_R1

/-- `n + 2 ≤ prime(n)`: an `n`-th prime (counted from zero) is larger than its index. -/
private lemma nth_prime_ge (j : ℕ) : j + 2 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hmono : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self j)
      omega

/-- Arithmetic bridge: the equation `a + (-1) * b + 1 = c` of `ℤ` (with `c ≥ 2`, so that `b < a`)
is the truncated-subtraction equation `a - b + 1 = c` of `ℕ`. -/
private lemma arith {a b c : ℕ} (hc : 2 ≤ c) (h : (a : ℤ) + (-1) * (b : ℤ) + 1 = (c : ℤ)) :
    a - b + 1 = c := by
  have hb : (b : ℤ) < (a : ℤ) := by omega
  have hb' : b < a := by exact_mod_cast hb
  have hcast : ((a - b + 1 : ℕ) : ℤ) = (c : ℤ) := by
    push_cast [Nat.cast_sub (le_of_lt hb')]
    omega
  exact_mod_cast hcast

/-- The membership step: an index `k > 0` whose `S (-1) 1` equation holds gives a term
`prime(k) = Nat.nth Nat.Prime (k - 1)` of the target set of A261136. -/
private lemma mem_target {k : ℕ} (hk : 0 < k)
    (hS : ∃ p : ℕ, p.Prime ∧
      ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (k - 1) - 1) : ℤ) + (-1) * (Nat.nth Nat.Prime (k - 1) : ℤ) + 1
        = (Nat.nth Nat.Prime (p - 1) : ℤ))) :
    Nat.nth Nat.Prime (k - 1) ∈
      {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime (p - 1) - p + 1 = Nat.nth Nat.Prime (q - 1)} := by
  obtain ⟨p, hpp, hpeq⟩ := hS
  refine ⟨Nat.prime_nth_prime (k - 1), p, hpp, ?_⟩
  exact arith (Nat.prime_nth_prime (p - 1)).two_le hpeq

/-- `H1`: the conjecture of Zhi-Wei Sun stated in A260753, verbatim (with `prime k` written out as
`Nat.nth Nat.Prime (k - 1)` and `m ∈ S s t` written out as its defining conjunction). Every
positive rational is a ratio of two elements of `S s t`, for each of the four sign choices. -/
def H1 : Prop :=
  ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ r : ℚ, 0 < r →
    ∃ m : ℕ, (0 < m ∧ ∃ p : ℕ, p.Prime ∧
        ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (m - 1) - 1) : ℤ) + s * (Nat.nth Nat.Prime (m - 1) : ℤ) + t
          = (Nat.nth Nat.Prime (p - 1) : ℤ))) ∧
      ∃ n : ℕ, (0 < n ∧ ∃ p : ℕ, p.Prime ∧
        ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) : ℤ) + s * (Nat.nth Nat.Prime (n - 1) : ℤ) + t
          = (Nat.nth Nat.Prime (p - 1) : ℤ))) ∧ r = (m : ℚ) / n

/-- `H2`: the level sets of the prime index are finite — for every `B` only finitely many `k` have
`prime(k) ≤ B` (indeed `prime(k) ≥ k + 1`, so `k ≤ B + 1`). -/
def H2 : Prop := ∀ B : ℕ, {k : ℕ | Nat.nth Nat.Prime (k - 1) ≤ B}.Finite

/-- The OEIS sentence: the conjecture in A260753 implies that A261136 has infinitely many terms. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261136.main := by
  intro h1 h2
  set T : Set ℕ := {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧
    Nat.nth Nat.Prime (p - 1) - p + 1 = Nat.nth Nat.Prime (q - 1)} with hT
  intro hTfin
  -- the indices whose prime lies in `T` form a finite set: their primes lie in the finite union of
  -- the level sets of `H2` below the elements of `T`
  have hunion : (⋃ t ∈ T, {k : ℕ | Nat.nth Nat.Prime (k - 1) ≤ t}).Finite :=
    hTfin.biUnion (fun t _ => h2 t)
  have hF : {k : ℕ | 0 < k ∧ Nat.nth Nat.Prime (k - 1) ∈ T}.Finite := by
    refine hunion.subset ?_
    intro k hk
    exact Set.mem_iUnion.mpr ⟨Nat.nth Nat.Prime (k - 1), Set.mem_iUnion.mpr ⟨hk.2, by simp⟩⟩
  -- so those indices are bounded
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ m : ℕ, 0 < m → Nat.nth Nat.Prime (m - 1) ∈ T → m ≤ B := by
    refine ⟨hF.toFinset.sup id, ?_⟩
    intro m hm0 hmT
    exact Finset.le_sup (f := id) (hF.mem_toFinset.mpr ⟨hm0, hmT⟩)
  -- `H1` hits the positive rational `B + 1`
  obtain ⟨m, ⟨hm0, p, hpp, hpeq⟩, n, ⟨hn0, -, -, -⟩, hratio⟩ :=
    h1 (-1) 1 (Or.inr rfl) (Or.inl rfl) ((B : ℚ) + 1) (by positivity)
  have hmT : Nat.nth Nat.Prime (m - 1) ∈ T := mem_target hm0 ⟨p, hpp, hpeq⟩
  have hmB : m ≤ B := hB m hm0 hmT
  -- but `m / n = B + 1` with `n ≥ 1` makes `m ≥ B + 1`
  have hn0q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn0
  have hmul : ((B : ℚ) + 1) * (n : ℚ) = (m : ℚ) := by
    rw [hratio, div_mul_cancel₀ _ (ne_of_gt hn0q)]
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn0
  have hmge : ((B : ℕ) + 1 : ℚ) ≤ (m : ℚ) := by
    rw [hmul.symm]
    nlinarith
  have hmge' : B + 1 ≤ m := by exact_mod_cast hmge
  omega

end OMA.R_oeis_a261136_R1
