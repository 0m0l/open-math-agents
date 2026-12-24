import Mathlib.Computability.TuringMachine.Computable

/-!
# MathOverflow 419290: Approximating the magic tree rotation (P or NP?)

Hauke Reddmann asks for the computational complexity of the following permutation
bi-coloring problem (Task T): given `n : ℕ`, a permutation `pi : Equiv.Perm (Fin n)`,
and a threshold `bound : ℕ`, decide whether there exists a binary assignment
`B : Fin n → Bool` such that the number of consecutive `false`-`false` pairs in
`B 0, ..., B (n - 1)` plus the number of consecutive `true`-`true` pairs in
`B (pi 0), ..., B (pi (n - 1))` is at most `bound`.

We formalize polynomial-time witness verification (`TaskInNP`) and polynomial-time
Karp many-one hardness from CNF-SAT (`TaskNPHard`) using binary encodings over
`Computability.Γ'` and `Turing.TM2ComputableInPolyTime`, asserting that Task T is
NP-complete.
-/

namespace OMA.S_mo_419290

abbrev Alphabet := Computability.Γ'

abbrev CNF := List (List (ℕ × Bool))

def encodeNat (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit ++ [.comma]

def encodeList {α : Type} (encode : α → List Alphabet) (xs : List α) : List Alphabet :=
  encodeNat xs.length ++ xs.flatMap encode

def encodeCNF (formula : CNF) : List Alphabet :=
  encodeList (encodeList (fun lit => encodeNat lit.1 ++ [.bit lit.2])) formula

def Satisfiable (formula : CNF) : Prop :=
  ∃ assignment : ℕ → Bool,
    ∀ clause ∈ formula, ∃ literal ∈ clause, assignment literal.1 = literal.2

structure TaskInstance where
  n : ℕ
  pi : Equiv.Perm (Fin n)
  bound : ℕ

def encodeInstance (inst : TaskInstance) : List Alphabet :=
  encodeNat inst.n ++
    (List.ofFn (fun i : Fin inst.n => (inst.pi i : ℕ))).flatMap encodeNat ++
    encodeNat inst.bound

def encodeWithWitness (pair : TaskInstance × List Bool) : List Alphabet :=
  encodeInstance pair.1 ++ pair.2.map Computability.Γ'.bit

def cost {n : ℕ} (pi : Equiv.Perm (Fin n)) (B : Fin n → Bool) : ℕ :=
  ((List.finRange n).zip ((List.finRange n).drop 1)).countP
      (fun p => !B p.1 && !B p.2) +
    ((List.finRange n).zip ((List.finRange n).drop 1)).countP
      (fun p => B (pi p.1) && B (pi p.2))

def HasCostAtMost (inst : TaskInstance) : Prop :=
  ∃ B : Fin inst.n → Bool, cost inst.pi B ≤ inst.bound

def TaskInNP : Prop :=
  ∃ (boundPoly : Polynomial ℕ) (verify : TaskInstance × List Bool → Bool),
    Nonempty
      (Turing.TM2ComputableInPolyTime encodeWithWitness Computability.encodeBool verify) ∧
    ∀ inst : TaskInstance,
      HasCostAtMost inst ↔
        ∃ w : List Bool,
          w.length ≤ boundPoly.eval (encodeInstance inst).length ∧ verify (inst, w) = true

def TaskNPHard : Prop :=
  ∃ reduce : CNF → TaskInstance,
    Nonempty (Turing.TM2ComputableInPolyTime encodeCNF encodeInstance reduce) ∧
    ∀ formula : CNF, Satisfiable formula ↔ HasCostAtMost (reduce formula)

theorem main : TaskInNP ∧ TaskNPHard := by
  sorry

end OMA.S_mo_419290
