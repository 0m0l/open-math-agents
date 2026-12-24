import Mathlib

/-!
# Are nondeterministic two-way two-head automata more powerful than deterministic ones?

Source: https://arxiv.org/abs/0906.3051
Credit: @nlhoahiep

Question, as the problem states it: "A two-way two-head finite automaton reads ⊢w⊣ with two
read-only heads that move left, right or stay; each step depends on the state and the two symbols
under the heads (the heads cannot tell whether they coincide). The automaton accepts w if some
computation from the start state with both heads on ⊢ reaches an accepting state. Is there a
language over some finite alphabet accepted by a nondeterministic such automaton but by no
deterministic one?"

Conventions:
* The alphabet is `Fin s`; the tape symbols are `Sym s = Option (Option (Fin s))`, with `none` for
  `⊢`, `some none` for `⊣` and `some (some a)` for a letter. On input `w` the tape is `⊢ w ⊣`,
  positions `0, …, |w| + 1`.
* An automaton has states `Fin n`, a start state, a set of accepting states and, for each state and
  pair of scanned symbols, a finite set of moves `(q', d₁, d₂)` with head moves `d ∈ {−1, 0, 1}`
  (`Fin 3`, read as `d − 1`). A move is applicable only if both heads stay on the tape. It is
  deterministic when each such set has at most one element.
* `w` is accepted when a configuration with an accepting state is reachable from the start state
  with both heads on `⊢` (`Relation.ReflTransGen`).

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_two_head_two_way_nondeterminism

/-- Tape symbols: `none` = `⊢`, `some none` = `⊣`, `some (some a)` = the letter `a`. -/
abbrev Sym (s : ℕ) := Option (Option (Fin s))

/-- The symbol at position `i` of `⊢ w ⊣`. -/
def tapeAt {s : ℕ} (w : List (Fin s)) (i : ℕ) : Sym s :=
  if i = 0 then none else if i = w.length + 1 then some none else some (w[i - 1]?)

/-- A two-way two-head automaton. -/
structure Automaton (s n : ℕ) where
  start : Fin n
  accept : Finset (Fin n)
  δ : Fin n → Sym s → Sym s → Finset (Fin n × Fin 3 × Fin 3)

/-- The automaton is deterministic. -/
def Automaton.IsDeterministic {s n : ℕ} (M : Automaton s n) : Prop :=
  ∀ q a b, (M.δ q a b).card ≤ 1

/-- Move a head by `d − 1`. -/
def shift (h : ℕ) (d : Fin 3) : ℤ := (h : ℤ) + (d : ℤ) - 1

/-- One step on input `w` between configurations (state, head 1, head 2). -/
def Automaton.Step {s n : ℕ} (M : Automaton s n) (w : List (Fin s)) (c c' : Fin n × ℕ × ℕ) : Prop :=
  ∃ d₁ d₂ : Fin 3, (c'.1, d₁, d₂) ∈ M.δ c.1 (tapeAt w c.2.1) (tapeAt w c.2.2) ∧
    (c'.2.1 : ℤ) = shift c.2.1 d₁ ∧ (c'.2.2 : ℤ) = shift c.2.2 d₂ ∧
    0 ≤ shift c.2.1 d₁ ∧ shift c.2.1 d₁ ≤ w.length + 1 ∧
    0 ≤ shift c.2.2 d₂ ∧ shift c.2.2 d₂ ≤ w.length + 1

/-- `w` is accepted. -/
def Automaton.Accepts {s n : ℕ} (M : Automaton s n) (w : List (Fin s)) : Prop :=
  ∃ c, Relation.ReflTransGen (M.Step w) (M.start, 0, 0) c ∧ c.1 ∈ M.accept

/-- Some language is accepted by a nondeterministic two-way two-head automaton but by no
deterministic one. -/
theorem main : ∃ (s n : ℕ) (M : Automaton s n), ∀ (n' : ℕ) (D : Automaton s n'),
    D.IsDeterministic → ∃ w, D.Accepts w ↔ ¬ M.Accepts w := by
  sorry

end OMA.S_two_head_two_way_nondeterminism
