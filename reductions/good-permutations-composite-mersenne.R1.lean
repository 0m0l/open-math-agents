import OMAStatements.S_good_permutations_composite_mersenne

-- Reduction good-permutations-composite-mersenne.R1 (MathOverflow 514690, Philip Weiss: a good permutation of
-- 1, ..., n exists, for odd n > 1, if and only if n is a Mersenne prime).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here, with no gaps: 1, ..., 15 (the composite Mersenne number 2 ^ 4 - 1) has no good permutation, by an
-- exhaustive search run by the kernel, with a Lean proof that the search is complete (search_complete: every
-- initial segment of a good permutation passes the block check of its last entry, ok_of_blocks); and the assembly of the
-- statement from the steps below, including the small Mersenne numbers 0, 1, 3, 7.
-- Steps:
-- H1 (known, MathOverflow answer of S. A. Biseanu after a comment of te4): a good permutation forces n = 2 ^ m - 1.
-- H2 (known, MathOverflow answer of jvvk): the permutation 1, n - 1, n, n - 3, n - 2, ..., 2, 3 is good for a
--     Mersenne prime n.
-- H3 (open): no good permutation for a composite Mersenne number 2 ^ m - 1 with m >= 5
--     (known by exhaustive search for m = 6, n = 63).

namespace OMA.R_good_permutations_composite_mersenne_R1
open OMA.S_good_permutations_composite_mersenne

/-- Known (MathOverflow 514690): a good permutation of `1, ..., n` forces `n` to be a Mersenne number. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → (∃ a : ℕ → ℕ, IsGoodPerm n a) → ∃ m : ℕ, n = mersenne m

/-- Known (MathOverflow 514690): for a Mersenne prime `n` the permutation `1, n - 1, n, n - 3, n - 2, ..., 2, 3`
is good. -/
def H2 : Prop := ∀ m : ℕ, (mersenne m).Prime → ∃ a : ℕ → ℕ, IsGoodPerm (mersenne m) a

/-- Open: no good permutation exists for a composite Mersenne number `2 ^ m - 1` with `m ≥ 5`. -/
def H3 : Prop := ∀ m : ℕ, 5 ≤ m → ¬ (mersenne m).Prime → ¬ ∃ a : ℕ → ℕ, IsGoodPerm (mersenne m) a

/-- The check of one new entry: walking back through the earlier entries (most recent first), every block
ending at the new entry, of length at most `n - 1`, has a sum not divisible by its length. -/
theorem ok_of_blocks (n : ℕ) (ok : List ℕ → ℕ → ℕ → Bool)
    (hnil : ∀ s L, ok [] s L = true)
    (hcons : ∀ x r s L, ok (x :: r) s L =
      ((decide (n - 1 < L + 1) || (s + x) % (L + 1) != 0) && ok r (s + x) (L + 1)))
    (a : ℕ → ℕ) (hgood : IsGoodPerm n a) (k : ℕ) (hk : k + 1 ≤ n) :
    ∀ t, t ≤ k → ok ((List.range t).map (fun i => a (i + 1))).reverse
      (∑ i ∈ Finset.Icc (t + 1) (k + 1), a i) (k + 1 - t) = true := by
  intro t
  induction t with
  | zero => intro _; simp [hnil]
  | succ t ih =>
    intro ht
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rw [hcons]
    have hsum : ∑ i ∈ Finset.Icc (t + 1 + 1) (k + 1), a i + a (t + 1) =
        ∑ i ∈ Finset.Icc (t + 1) (k + 1), a i := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : t + 1 ≤ k + 1), Finset.sum_insert (by simp)]
      ring
    have hlen : k + 1 - (t + 1) + 1 = k + 1 - t := by omega
    rw [hsum, hlen, ih (by omega), Bool.and_true]
    by_cases hL : n - 1 < k + 1 - t
    · simp [hL]
    · have := hgood.2 (t + 1) (k + 1) (by omega) (by omega) hk (by omega) (by omega)
      have e : k + 1 - (t + 1) + 1 = k + 1 - t := by omega
      rw [e] at this
      simp only [hL, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
      intro h0
      exact this (Nat.dvd_of_mod_eq_zero h0)

/-- Completeness of the search: a good permutation makes the search succeed. -/
theorem search_complete (n : ℕ) (ok : List ℕ → ℕ → ℕ → Bool)
    (hnil : ∀ s L, ok [] s L = true)
    (hcons : ∀ x r s L, ok (x :: r) s L =
      ((decide (n - 1 < L + 1) || (s + x) % (L + 1) != 0) && ok r (s + x) (L + 1)))
    (S : ℕ → List ℕ → Bool)
    (hS : ∀ f p, S (f + 1) p = if p.length = n then true else
      (List.range' 1 n).any (fun v => !(p.contains v) && ok p v 1 && S f (v :: p)))
    (a : ℕ → ℕ) (hgood : IsGoodPerm n a) : S (n + 1) [] = true := by
  have key : ∀ d k, k + d = n → S (d + 1) ((List.range k).map (fun i => a (i + 1))).reverse = true := by
    intro d
    induction d with
    | zero => intro k hk; rw [hS]; simp; omega
    | succ d ih =>
      intro k hk
      rw [hS]
      have hl : ((List.range k).map (fun i => a (i + 1))).reverse.length = k := by simp
      rw [if_neg (by rw [hl]; omega)]
      rw [List.any_eq_true]
      have hmem : a (k + 1) ∈ Set.Icc 1 n := hgood.1.mapsTo (by simp; omega)
      refine ⟨a (k + 1), ?_, ?_⟩
      · simp only [List.mem_range', Set.mem_Icc] at hmem ⊢
        exact ⟨a (k + 1) - 1, by omega, by omega⟩
      · have hnot : (((List.range k).map (fun i => a (i + 1))).reverse.contains (a (k + 1))) = false := by
          rw [Bool.eq_false_iff]
          intro h
          rw [List.contains_iff_mem, List.mem_reverse, List.mem_map] at h
          obtain ⟨i, hi, hia⟩ := h
          rw [List.mem_range] at hi
          have := hgood.1.injOn (by simp; omega) (by simp; omega) hia
          omega
        have hok := ok_of_blocks n ok hnil hcons a hgood k (by omega) k le_rfl
        simp only [Finset.Icc_self, Finset.sum_singleton] at hok
        rw [show k + 1 - k = 1 by omega] at hok
        have hrec := ih (k + 1) (by omega)
        rw [List.range_succ, List.map_append, List.reverse_append] at hrec
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrec
        rw [hnot, hok, hrec]
        rfl
  have := key n 0 (by omega)
  simpa using this

/-- No good permutation of `1, ..., 15` (the composite Mersenne number `2 ^ 4 - 1`): the search is run by the
kernel. -/
theorem no_good_15 : ¬ ∃ a : ℕ → ℕ, IsGoodPerm 15 a := by
  rintro ⟨a, ha⟩
  have h := search_complete 15
    (fun l => List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun x _ ih s L => (decide (15 - 1 < L + 1) || (s + x) % (L + 1) != 0) && ih (s + x) (L + 1)) l)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun f => Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => false)
      (fun _ ih p => if p.length = 15 then true else
        (List.range' 1 15).any (fun v => !(p.contains v) &&
          List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
            (fun x _ ih2 s L => (decide (15 - 1 < L + 1) || (s + x) % (L + 1) != 0) && ih2 (s + x) (L + 1))
            p v 1 && ih (v :: p))) f)
    (fun _ _ => rfl) a ha
  revert h
  decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_good_permutations_composite_mersenne.main := by
  intro h1 h2 h3 n hodd hn
  constructor
  · intro hex
    obtain ⟨m, rfl⟩ := h1 n hodd hn hex
    refine ⟨?_, m, rfl⟩
    by_contra hp
    by_cases hm : 5 ≤ m
    · exact h3 m hm hp hex
    · interval_cases m
      · simp [mersenne] at hn
      · simp [mersenne] at hn
      · exact hp (by norm_num [mersenne])
      · exact hp (by norm_num [mersenne])
      · exact no_good_15 (by simpa [mersenne] using hex)
  · rintro ⟨hp, m, rfl⟩
    exact h2 m hp

end OMA.R_good_permutations_composite_mersenne_R1
