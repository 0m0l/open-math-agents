import FormalConjectures.OEIS.«92243»

-- Reduction OeisA92243.conjecture4.R2 of the tug of war score between prime gap increases and decreases
-- Credit: @MBimrose

/-!
# A relative run-start reduction for conjecture 4

Write `g n = p_n - p_{n-1}` for the `n`-th prime gap.  The score in A092243 is
`a n = sum_{2 <= k <= n} sign(g k - g (k-1))`.  Conjecture 4 asserts that `a n > 0` for
infinitely many `n`.

A strictly increasing run of `k` gap comparisons starting at `i` raises the score by `k` in
total, because every comparison in the run contributes `+1`.  Thus a run of length `k` that starts
at score `s` ends at score `s + k`.

The reduction has two hypotheses.

* `H1` says that strictly increasing prime-gap runs of every finite length exist.  This is
  Corollary 1 of Banks, Freiberg and Turnage-Butterbaugh, *Consecutive primes in tuples*
  (arXiv:1311.7003), applied to the admissible tuple `{x + 2^j}`.  It is a published theorem,
  although it has not yet been formalized in this repository.

* `H2` says that for every bound `K` there is a length `k > K` such that the first increasing run
  of length `k` starts at a score strictly above `-k`.  The merged reduction
  `OeisA92243.conjecture4.R1.H2.R1` instead asks for one uniform lower bound on the starts of the
  first runs of all lengths; that uniform condition implies `H2`, so `H2` here is a strict
  weakening of the open run-start hypothesis.  If `H2` holds, the run of length `k` starting at
  `i` ends at a positive score, and `i + k > K`, giving infinitely many positive values.
-/

namespace OMA.R_OeisA92243_conjecture4_R2

open OeisA92243 (a)

/-- An increasing run of length `k` starting at index `i`: all `k` comparisons from `i` to
`i + k` are strict increases of the prime gap. -/
private def GapRise (i k : ℕ) : Prop :=
  2 ≤ i ∧ ∀ t : Fin k, OeisA92243.primeGap (i + t.val) < OeisA92243.primeGap (i + t.val + 1)

/-- `H1`: arbitrarily long strictly increasing prime-gap runs (BFTB Corollary 1). -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ i : ℕ, GapRise i k

/-- `H2`: for every bound `K` there is `k > K` such that every first length-`k` increasing run
starts strictly above `-k`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K < k ∧
    ∀ i : ℕ, GapRise i k → (∀ j : ℕ, j < i → ¬ GapRise j k) → -(k : ℤ) < a i

/-- One step of the score: increasing the gap at stage `n + 1` increases the score by `1`. -/
private lemma a_succ_of_gap_increase {n : ℕ} (hn : 2 ≤ n)
    (hgap : OeisA92243.primeGap n < OeisA92243.primeGap (n + 1)) :
    a (n + 1) = a n + 1 := by
  unfold a
  have h1 : ¬ n + 1 ≤ 1 := by omega
  have h2 : ¬ n ≤ 1 := by omega
  rw [if_neg h1, if_neg h2]
  have hsum : (∑ k ∈ Finset.Icc 2 (n + 1),
        ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign)
      = (∑ k ∈ Finset.Icc 2 n,
        ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign)
        + ((OeisA92243.primeGap (n + 1) : ℤ) - (OeisA92243.primeGap n : ℤ)).sign := by
    have hset : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hlast : ((OeisA92243.primeGap (n + 1) : ℤ) -
        (OeisA92243.primeGap ((n + 1) - 1) : ℤ)).sign
        = ((OeisA92243.primeGap (n + 1) : ℤ) - (OeisA92243.primeGap n : ℤ)).sign := by
      simp
    rw [hset, Finset.sum_insert (by simp), hlast, add_comm]
  rw [hsum]
  have hpos : (0 : ℤ) < (OeisA92243.primeGap (n + 1) : ℤ) - (OeisA92243.primeGap n : ℤ) := by
    have hgap' : (OeisA92243.primeGap n : ℤ) < (OeisA92243.primeGap (n + 1) : ℤ) := by
      exact_mod_cast hgap
    linarith
  rw [Int.sign_eq_one_of_pos hpos]

/-- A full increasing run adds one point for each of its `k` comparisons. -/
private lemma a_add_of_gap_rise {i k : ℕ} (h : GapRise i k) :
    a (i + k) = a i + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpre : GapRise i k := by
        refine ⟨h.1, ?_⟩
        intro t
        exact h.2 ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self k)⟩
      have hstep : OeisA92243.primeGap (i + k) < OeisA92243.primeGap (i + k + 1) :=
        h.2 ⟨k, Nat.lt_succ_self k⟩
      have hik : 2 ≤ i + k := le_trans h.1 (Nat.le_add_right i k)
      have hs := a_succ_of_gap_increase hik hstep
      rw [show i + (k + 1) = (i + k) + 1 by omega, hs, ih hpre]
      push_cast
      ring

/-- Every bound is followed by a positive score. -/
theorem unbounded_positive : H1 → H2 → ∀ K : ℕ, ∃ n : ℕ, K < n ∧ 0 < a n := by
  classical
  intro h1 h2 K
  obtain ⟨k, hKk, hstart⟩ := h2 K
  obtain ⟨i, hi⟩ := h1 k
  let i₀ := Nat.find (h1 k)
  have hi₀ : GapRise i₀ k := Nat.find_spec (h1 k)
  have hfirst : ∀ j : ℕ, j < i₀ → ¬ GapRise j k := fun j hj => Nat.find_min (h1 k) hj
  have hbound : -(k : ℤ) < a i₀ := hstart i₀ hi₀ hfirst
  have hrun := a_add_of_gap_rise hi₀
  refine ⟨i₀ + k, by omega, ?_⟩
  rw [hrun]
  omega

/-- The exact target `OeisA92243.conjecture4` follows from `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OeisA92243.conjecture4 := by
  intro h1 h2 hfinite
  obtain ⟨B, hB⟩ := Set.Finite.bddAbove hfinite
  obtain ⟨n, hnB, hnpos⟩ := unbounded_positive h1 h2 B
  exact (Nat.not_le_of_lt hnB) (hB hnpos)

end OMA.R_OeisA92243_conjecture4_R2
