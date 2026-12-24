import Mathlib.Computability.PartrecCode

/-!
# Simulation-Medvedev reducibility and numerical Weihrauch problems

Source: https://mathoverflow.net/questions/500856 (Gro-Tsen).
Credit: @samuelkahessay

The question asks for a characterization of this degree structure in terms
of known reducibilities. Following Patrick Lutz's suggestion in the comments
to compare first-order parts, we ask precisely whether simulation-Medvedev
reducibility is inclusion of the Weihrauch lower cones of the two constant
mass problems on partial multivalued problems from ℕ to ℕ. Both the instance
and the output are numbers. This distinction matters since an additional
Baire-space input could supply a noncomputable oracle of its own.

As allowed in the question, the mass problems are inhabited. Programs use
Mathlib's numbering of partial recursive functions. A controller receives
the transcript of its previous oracle answers (initially 0). It halts
with a number or asks a query and continues with the answer appended.
This is the usual oracle-machine model: one can replay an ordinary oracle
program up to its next query given the finite transcript, and conversely
a machine can maintain that transcript. The auxiliary input of the source's
programs is fixed to 0.
-/

namespace OMA.S_mo_500856

open Denumerable

abbrev Oracle := ℕ → ℕ

/-- A terminating computation, from transcript `h` to result `y`.
No derivation exists for a divergent run. -/
inductive Run (step : ℕ →. ℕ) (f : Oracle) : ℕ → ℕ → Prop
  | halt {h y} (done : Nat.pair 0 y ∈ step h) : Run step f h y
  | query {h k y} (ask : Nat.pair 1 k ∈ step h)
      (rest : Run step f (Nat.pair h (f k) + 1) y) : Run step f h y

/-- The partial recursive controller numbered `e`. -/
def program (e : ℕ) : ℕ →. ℕ :=
  Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code e)

def Terminates (A : Set Oracle) (step : ℕ →. ℕ) : Prop :=
  ∀ f ∈ A, ∃ y, Run step f 0 y

def Results (A : Set Oracle) (step : ℕ →. ℕ) : Set ℕ :=
  {y | ∃ f ∈ A, Run step f 0 y}

/-- The partial computable translator need only converge on indices
whose program terminates on all oracles in A. -/
def Simulation (A B : Set Oracle) : Prop :=
  ∃ ρ : ℕ →. ℕ, Partrec ρ ∧
    ∀ e, Terminates A (program e) → ∃ d ∈ ρ e,
      Terminates B (program d) ∧ Results B (program d) ⊆ Results A (program e)

/-- Weihrauch reducibility of a numerical problem P to the constant problem
returning any element of A. The forward functional can send a fixed dummy
instance. Its backward functional gets the original input and oracle access
to the returned function. Empty fibers of P denote inputs outside its domain. -/
def BelowConstant (P : ℕ → Set ℕ) (A : Set Oracle) : Prop :=
  ∃ step : ℕ → ℕ →. ℕ, Partrec₂ step ∧
    ∀ n, (P n).Nonempty → Terminates A (step n) ∧ Results A (step n) ⊆ P n

theorem main : ∀ A B : Set Oracle, A.Nonempty → B.Nonempty →
    (Simulation A B ↔ ∀ P : ℕ → Set ℕ, BelowConstant P A → BelowConstant P B) := by
  sorry

end OMA.S_mo_500856
