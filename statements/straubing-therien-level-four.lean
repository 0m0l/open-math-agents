import Mathlib

/-!
# Is membership in level 4 of the Straubing–Thérien (dot-depth) hierarchy decidable?

Source: https://arxiv.org/abs/2612.08408
Credit: @nlhoahiep

Question, as the problem states it: "Over a finite alphabet A, level 0 of the Straubing–Thérien
hierarchy is {∅, A*}. The polynomial closure of a class C is the set of finite unions of marked
products L₀a₁L₁a₂⋯aₙLₙ with each Lᵢ in C and aᵢ letters; level n+1 is the Boolean closure
(complement, intersection) of the polynomial closure of level n. Every star-free language lies in
some level. Is there an algorithm that, given a deterministic finite automaton, decides whether its
language belongs to level 4?"

Conventions:
* The alphabet is `Fin s`; a language is a set of words, `Set (List (Fin s))`.
* `MarkedProduct Ls as`, for languages `L₀, …, L_m` and letters `a₁, …, a_m`, is the set of words
  `w₀ a₁ w₁ ⋯ a_m w_m` with `wᵢ ∈ Lᵢ` (`m = 0` gives `L₀`). `polyClosure C` is the set of finite
  unions of marked products of members of `C`; `boolClosure C` is the smallest class containing `C`
  that is closed under complement and binary intersection; `level n` is defined by
  `level 0 = {∅, A*}` and `level (n+1) = boolClosure (polyClosure (level n))`.
* A deterministic finite automaton is Mathlib's `DFA (Fin s) (Fin n)`; its language is
  `M.accepts`. "Is there an algorithm" is: some computable function of the automaton (its
  transition table, start state and accepting set, which are `Primcodable` data) decides whether
  that language lies in level 4.

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_straubing_therien_level_four

/-- Languages over the alphabet `Fin s`. -/
abbrev Lang (s : ℕ) := Set (List (Fin s))

/-- The marked product `L₀ a₁ L₁ ⋯ a_m L_m`. -/
def MarkedProduct {s m : ℕ} (Ls : Fin (m + 1) → Lang s) (as : Fin m → Fin s) : Lang s :=
  {w | ∃ ws : Fin (m + 1) → List (Fin s), (∀ i, ws i ∈ Ls i) ∧
    w = (List.ofFn fun i : Fin m => ws i.castSucc ++ [as i]).flatten ++ ws (Fin.last m)}

/-- The polynomial closure: finite unions of marked products of members of `C`. -/
def polyClosure {s : ℕ} (C : Set (Lang s)) : Set (Lang s) :=
  {L | ∃ (r : ℕ) (m : Fin r → ℕ) (Ls : (j : Fin r) → Fin (m j + 1) → Lang s)
      (as : (j : Fin r) → Fin (m j) → Fin s),
    (∀ j i, Ls j i ∈ C) ∧ L = ⋃ j, MarkedProduct (Ls j) (as j)}

/-- The Boolean closure: the smallest class containing `C` closed under complement and
intersection. -/
inductive boolClosure {s : ℕ} (C : Set (Lang s)) : Lang s → Prop
  | base {L} : L ∈ C → boolClosure C L
  | compl {L} : boolClosure C L → boolClosure C Lᶜ
  | inter {L K} : boolClosure C L → boolClosure C K → boolClosure C (L ∩ K)

/-- The levels of the Straubing–Thérien hierarchy. -/
def level (s : ℕ) : ℕ → Set (Lang s)
  | 0 => {∅, Set.univ}
  | n + 1 => {L | boolClosure (polyClosure (level s n)) L}

/-- A deterministic finite automaton as `Primcodable` data: transitions, start state, accepting
set. -/
abbrev Code (s n : ℕ) := (Fin n → Fin s → Fin n) × Fin n × List (Fin n)

/-- The automaton of a code. -/
def ofCode {s n : ℕ} (M : Code s n) : DFA (Fin s) (Fin n) where
  step := M.1
  start := M.2.1
  accept := {q | q ∈ M.2.2}

/-- Membership in level 4 of the Straubing–Thérien hierarchy is decidable. -/
theorem main : ∀ s n : ℕ, ∃ d : Code s n → Bool, Computable d ∧
    ∀ M : Code s n, (d M = true ↔ (ofCode M).accepts ∈ level s 4) := by
  sorry

end OMA.S_straubing_therien_level_four
