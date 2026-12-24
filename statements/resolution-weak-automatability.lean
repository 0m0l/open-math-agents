import Mathlib

/-!
# Is Resolution weakly automatable?

Source: https://eccc.weizmann.ac.il/report/2026/332/
Credit: @nlhoahiep

Question, as the problem states it: "Is there a deterministic algorithm running in time polynomial in
|F|+s that, given a CNF F and a size budget s in unary, distinguishes 'F is satisfiable' from
'F has a Resolution refutation with at most s clauses' (promise problem)?"

Conventions:
* A literal is a variable index with a sign (`Fin m × Bool`, `true` for positive); a clause is a
  list of literals and a CNF `F` a list of clauses. An assignment is `σ : Fin m → Bool`;
  `Sat F σ` means every clause of `F` has a true literal.
* A Resolution refutation of `F` is a list of clauses, each either a clause of `F` or the resolvent
  of two earlier ones on a variable (`IsResolvent`), ending with the empty clause; its size is the
  length of the list, which must be at most `s`.
* The input is the bit string `encode (F, s)`: the clauses of `F`, each literal in binary of fixed
  width, followed by `s` in unary — so its length is polynomial in `|F| + s` and at least `s`.
* "Deterministic algorithm running in time polynomial in |F| + s" is Mathlib's
  `Turing.TM2ComputableInPolyTime` with this encoding (every stack alphabet of the machine finite).
  "Distinguishes" is the promise: it answers `true` on every satisfiable `F` and `false` on every
  `F` with a refutation of at most `s` clauses (no satisfiable `F` has one, so the two sides are
  disjoint); its answer on other inputs is unconstrained.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_resolution_weak_automatability

open Turing

/-- A clause: a list of literals `(variable, sign)`. -/
abbrev Clause (m : ℕ) := List (Fin m × Bool)

/-- A CNF formula. -/
abbrev CNF (m : ℕ) := List (Clause m)

/-- `σ` satisfies `F`. -/
def Sat {m : ℕ} (F : CNF m) (σ : Fin m → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, σ l.1 = l.2

/-- `r` is the resolvent of `c` and `d` on the variable `v`. -/
def IsResolvent {m : ℕ} (c d r : Clause m) (v : Fin m) : Prop :=
  (v, true) ∈ c ∧ (v, false) ∈ d ∧
    ∀ l, l ∈ r ↔ (l.1 ≠ v ∧ (l ∈ c ∨ l ∈ d))

/-- `π` is a Resolution refutation of `F`. -/
def IsRefutation {m : ℕ} (F : CNF m) (π : List (Clause m)) : Prop :=
  π.getLast? = some [] ∧ ∀ i : Fin π.length,
    π[i] ∈ F ∨ ∃ (a b : ℕ) (v : Fin m), a < i.val ∧ b < i.val ∧
      ∃ ha : a < π.length, ∃ hb : b < π.length, IsResolvent π[a] π[b] π[i] v

/-- `F` has a Resolution refutation with at most `s` clauses. -/
def HasShortRefutation {m : ℕ} (F : CNF m) (s : ℕ) : Prop :=
  ∃ π, IsRefutation F π ∧ π.length ≤ s

/-- `n` in `w` bits, least significant first. -/
def bitsOfNat (w n : ℕ) : List Bool := (List.range w).map fun i => n.testBit i

/-- The bit encoding of the input: the clauses of `F`, then `s` in unary. -/
def encode {m : ℕ} (x : CNF m × ℕ) : List Bool :=
  let w := m + 1
  (x.1.map fun c => List.replicate c.length true ++ [false] ++
      (c.map fun l => bitsOfNat w l.1 ++ [l.2]).flatten).flatten ++
    [false] ++ List.replicate x.2 true

/-- `f` is computed in polynomial time from this encoding. -/
def PolyTime {m : ℕ} (f : CNF m × ℕ → Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (encode : CNF m × ℕ → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (c.tm.Γ k)

/-- Resolution is weakly automatable. -/
theorem main : ∀ m : ℕ, ∃ f : CNF m × ℕ → Bool, PolyTime f ∧
    ∀ (F : CNF m) (s : ℕ), ((∃ σ, Sat F σ) → f (F, s) = true) ∧
      (HasShortRefutation F s → f (F, s) = false) := by
  sorry

end OMA.S_resolution_weak_automatability
