import OMAStatements.S_oeis_a351496

-- Reduction oeis-a351496.R1 of A351496 (common factor with the largest previous term, none with the second largest).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A351496: existence of a valid sequence, and surjectivity

`terms k` lists the first `k` greedy choices; each term is the least `m` keeping the prefix
`Extendable` (the beginning of some `Valid` sequence).

* `H1` (provable): a valid sequence exists. For example `f n = p_n * p_(n+1)` (consecutive primes) is
  strictly increasing, so the largest and second largest of `f 1, ..., f (n-1)` are `f (n-1)` and
  `f (n-2)`, and `gcd (f n) (f (n-1)) = p_n > 1`, `gcd (f n) (f (n-2)) = 1`.
* `H2` (open core, Shannon's conjecture in the OEIS entry): every `m ≥ 1` occurs as some `a n`.

`main`: by induction every greedy prefix is extendable (base case `H1`; each step applies
`Nat.sInf_mem` to the candidate set, which contains the next value of the current witness).
`MapsTo` and `InjOn` follow from the positive, injective witness of `terms N`; `SurjOn` is `H2`.
-/

namespace OMA.R_oeis_a351496_R1

open OMA.S_oeis_a351496

/-- Provable: a valid sequence exists. -/
def H1 : Prop := ∃ f : ℕ → ℕ, Valid f

/-- Open: every positive integer occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Later prefixes extend earlier ones. -/
theorem terms_getD {k n : ℕ} (hkn : k ≤ n) {i : ℕ} (hi : i < k) :
    (terms n).getD i 0 = (terms k).getD i 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hlen : i < (terms n).length := by rw [terms_length]; omega
    rw [show terms (n + 1) = terms n ++ [sInf {m : ℕ | Extendable (terms n ++ [m])}] from rfl,
      List.getD_append _ _ _ _ hlen, ih]

/-- The prefix `terms N` agrees with `a` up to `N`. -/
theorem terms_getD_eq_a {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    (terms N).getD (n - 1) 0 = a n :=
  terms_getD hnN (by omega)

/-- Every greedy prefix is extendable: the base case is `H1`, and each step applies `Nat.sInf_mem`
to the candidate set, which contains the next value of the current witness. -/
theorem terms_extendable (h1 : H1) : ∀ k, Extendable (terms k) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨f, hf⟩ := h1
    exact ⟨f, hf, fun i hi => by simp [terms] at hi⟩
  | succ k ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hne : ({m : ℕ | Extendable (terms k ++ [m])} : Set ℕ).Nonempty := by
      refine ⟨f (k + 1), f, hf, fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton, terms_length] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hi)]
        exact hfa i (by rw [terms_length]; exact hi)
      · rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
        simp [terms_length]
    exact Nat.sInf_mem hne

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351496.main := by
  intro h1 h2
  have hext := terms_extendable h1
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain ⟨f, ⟨hpos, _, _⟩, hf⟩ := hext n
    have h := hf (n - 1) (by rw [terms_length]; omega)
    rw [Nat.sub_add_cancel hn, terms_getD_eq_a hn le_rfl] at h
    rw [← h]
    exact hpos n hn
  · intro n hn n' hn' heq
    change 1 ≤ n at hn
    change 1 ≤ n' at hn'
    obtain ⟨f, ⟨_, hinj, _⟩, hf⟩ := hext (n + n')
    have e1 : f n = a n := by
      have h := hf (n - 1) (by rw [terms_length]; omega)
      rwa [Nat.sub_add_cancel hn, terms_getD_eq_a hn (by omega)] at h
    have e2 : f n' = a n' := by
      have h := hf (n' - 1) (by rw [terms_length]; omega)
      rwa [Nat.sub_add_cancel hn', terms_getD_eq_a hn' (by omega)] at h
    exact hinj hn hn' (e1.trans (heq.trans e2.symm))
  · intro m hm
    obtain ⟨n, hn, h⟩ := h2 m hm
    exact ⟨n, hn, h⟩

end OMA.R_oeis_a351496_R1
