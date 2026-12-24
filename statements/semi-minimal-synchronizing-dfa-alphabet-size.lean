import Mathlib

/-!
# Maximum alphabet size of semi-minimal synchronizing DFAs

Source: https://arxiv.org/abs/1902.05331
Credit: @SkylerIreland

Prove or disprove: for every integer `n ≥ 3`, the maximum alphabet size `|Σ|` of a semi-minimal
synchronizing basic DFA with `n` states is exactly `2n - 3`.

* A DFA `(Q, Σ)`: a finite set `Q` of `n` states and a finite alphabet `Σ`, each letter acting as
  a map `Q → Q`, written `q ↦ qx`; extended to sets by `Sx = {qx : q ∈ S}` and to words by
  `Sλ = S`, `S(xw) = (Sx)w`.
* Basic: no two distinct letters induce the same map, and no letter acts as the identity.
* Synchronizing: some word `w` has `|Qw| = 1`; the synchronization length `rt` is the least length
  of such a word.
* Semi-minimal: synchronizing and basic, and for every letter `x` the DFA without `x` is either
  not synchronizing or has a larger synchronization length.

`Q = Fin n`. A basic DFA is determined by the set of maps its letters induce, so the alphabet is a
finite set of maps `Fin n → Fin n` without the identity, and `|Σ|` is its size. The second part of
de Bondt's conjecture, on the possible synchronization lengths, is not part of this statement.
-/

namespace OMA.S_semi_minimal_synchronizing_dfa_alphabet_size

/-- `Qw`: the image of all states under the word `w`, read from left to right. -/
def imageWord {n : ℕ} (w : List (Fin n → Fin n)) : Finset (Fin n) :=
  Finset.univ.image fun q => w.foldl (fun p x => x p) q

/-- Some word of length `k` over the alphabet `A` synchronizes. -/
def SyncIn {n : ℕ} (A : Finset (Fin n → Fin n)) (k : ℕ) : Prop :=
  ∃ w : List (Fin n → Fin n), w.length = k ∧ (∀ x ∈ w, x ∈ A) ∧ (imageWord w).card = 1

/-- The DFA with alphabet `A` is synchronizing. -/
def IsSync {n : ℕ} (A : Finset (Fin n → Fin n)) : Prop :=
  ∃ k, SyncIn A k

/-- The synchronization length. -/
noncomputable def rt {n : ℕ} (A : Finset (Fin n → Fin n)) : ℕ :=
  sInf {k | SyncIn A k}

/-- Semi-minimal: synchronizing, basic, and no letter can be dropped without losing
synchronization or making the synchronization length larger. -/
def IsSemiMinimal {n : ℕ} (A : Finset (Fin n → Fin n)) : Prop :=
  IsSync A ∧ id ∉ A ∧ ∀ x ∈ A, ¬ IsSync (A.erase x) ∨ rt A < rt (A.erase x)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∃ A : Finset (Fin n → Fin n), IsSemiMinimal A ∧ A.card = 2 * n - 3) ∧
      ∀ A : Finset (Fin n → Fin n), IsSemiMinimal A → A.card ≤ 2 * n - 3 := by
  sorry

end OMA.S_semi_minimal_synchronizing_dfa_alphabet_size
