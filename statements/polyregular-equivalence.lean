import Mathlib

/-!
# Is equivalence of polyregular functions decidable?

Source: https://arxiv.org/abs/2604.11935
Credit: @nlhoahiep

Question, as the problem states it: "Polyregular functions are the string-to-string functions computed
by deterministic two-way transducers with nested pebbles. Given two of them, decide whether they give
the same output on every input. Is there an algorithm?"

Conventions:
* Input letters are `Fin s`, output letters `Fin t`. The input `w` is read as `⊢ w ⊣`, so the tape
  symbol at a position is `Sym s = Option (Option (Fin s))` (`none` = `⊢`, `some none` = `⊣`).
* A `k`-pebble transducer has states `Fin n` and a stack of at most `k + 1` positions: the top of
  the stack is the reading head and the others are the pebbles, dropped and lifted in stack order
  (this is what "nested pebbles" means). A step may move the head left or right, drop a new pebble
  at the head's position (which becomes the new head), lift the top pebble (returning the head to
  the position below it), or halt; each step also appends a word to the output.
* The transition is a function of the state, the symbol under the head, and which levels of the
  stack hold a pebble at the head's position (`Fin (k + 1) → Bool`, `false` beyond the current
  depth) — so the machine is deterministic. A step that would leave the tape, drop past level `k`
  or lift the last position is not taken, and the run gets stuck (no output).
* `Outputs M w o` says the run of `M` on `w` halts with output `o`. Two transducers are equivalent
  when they have the same outputs on every input, which includes agreeing on where they are
  undefined.
* "Is there an algorithm" is: some computable function of the two transducers (their transition
  tables, `Primcodable` data) decides equivalence.

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_polyregular_equivalence

/-- Tape symbols: `none` = `⊢`, `some none` = `⊣`, `some (some a)` = the letter `a`. -/
abbrev Sym (s : ℕ) := Option (Option (Fin s))

/-- The symbol at position `i` of `⊢ w ⊣`. -/
def tapeAt {s : ℕ} (w : List (Fin s)) (i : ℕ) : Sym s :=
  if i = 0 then none else if i = w.length + 1 then some none else some (w[i - 1]?)

/-- What a step does to the stack, as a code: `0` move the head left, `1` move it right, `2` leave
it where it is, `3` drop a new pebble at the head's position (which becomes the new head), `4` lift
the top pebble (returning the head to the position below), `5` halt and return the output. -/
abbrev Move := Fin 6

/-- A deterministic two-way `k`-pebble transducer with `n` states: for each state, symbol and
pattern of pebbles under the head, the next state, what to do, and the word to append. -/
abbrev Transducer (s t n k : ℕ) :=
  List (Fin n × Sym s × List Bool × Fin n × Move × List (Fin t))

/-- Which levels of the stack hold a pebble at the head's position, as a list of length `k + 1`. -/
def pattern (k : ℕ) (st : List ℕ) : List Bool :=
  (List.range (k + 1)).map fun i => decide (st[i]? = st.getLast?) && decide (i + 1 < st.length)

/-- The instruction of a configuration, if the table has one. -/
def instr {s t n k : ℕ} (M : Transducer s t n k) (w : List (Fin s)) (q : Fin n) (st : List ℕ) :
    Option (Fin n × Move × List (Fin t)) :=
  (M.find? fun r => decide (r.1 = q) && decide (r.2.1 = tapeAt w (st.getLastD 0)) &&
      decide (r.2.2.1 = pattern k st)).map
    fun r => r.2.2.2

/-- One step: from `(q, st, o)` to the next configuration, or `none` if the machine halts or is
stuck. -/
def step {s t n k : ℕ} (M : Transducer s t n k) (w : List (Fin s))
    (c : Fin n × List ℕ × List (Fin t)) : Option (Fin n × List ℕ × List (Fin t)) :=
  match instr M w c.1 c.2.1 with
  | none => none
  | some (q', mv, out) =>
    let o := c.2.2 ++ out
    let h := c.2.1.getLastD 0
    if mv = 5 then none
    else if mv = 2 then some (q', c.2.1, o)
    else if mv = 0 then (if 1 ≤ h then some (q', c.2.1.dropLast ++ [h - 1], o) else none)
    else if mv = 1 then (if h < w.length + 1 then some (q', c.2.1.dropLast ++ [h + 1], o) else none)
    else if mv = 3 then (if c.2.1.length < k + 1 then some (q', c.2.1 ++ [h], o) else none)
    else (if 2 ≤ c.2.1.length then some (q', c.2.1.dropLast, o) else none)

/-- The configuration is a halting one. -/
def Halts {s t n k : ℕ} (M : Transducer s t n k) (w : List (Fin s))
    (c : Fin n × List ℕ × List (Fin t)) : Prop :=
  ∃ q' out, instr M w c.1 c.2.1 = some (q', (5 : Move), out)

/-- The run of `M` on `w` halts with output `o` (the head starts on `⊢` in state `0`). -/
def Outputs {s t n k : ℕ} (M : Transducer s t n k) (hn : 0 < n) (w : List (Fin s))
    (o : List (Fin t)) : Prop :=
  ∃ (m : ℕ) (c : Fin n × List ℕ × List (Fin t)),
    (fun c => (step M w c).getD c)^[m] (⟨0, hn⟩, [0], []) = c ∧
      ∃ q' out, instr M w c.1 c.2.1 = some (q', (5 : Move), out) ∧ o = c.2.2 ++ out

/-- Equivalence of polyregular functions is decidable. -/
theorem main : ∀ s t n k : ℕ, ∀ hn : 0 < n,
    ∃ d : Transducer s t n k × Transducer s t n k → Bool, Computable d ∧
      ∀ M N : Transducer s t n k,
        (d (M, N) = true ↔ ∀ (w : List (Fin s)) (o : List (Fin t)),
          Outputs M hn w o ↔ Outputs N hn w o) := by
  sorry

end OMA.S_polyregular_equivalence
