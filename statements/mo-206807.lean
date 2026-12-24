import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.BigOperators

/-!
Obstacles to the proposed program, in particular Edit 2, items 1 and 3.
Exponential means 2^(Ω(n)) in the actual input bit length. Given ANY
NP-complete language, polynomial padding produces another NP-complete
language whose cumulative census is at most 2^(√n+1) and which needs at
most √n guessed bits. This does not give logarithmic nondeterminism.

Use binary words and polynomial-time many-one reductions. A deterministic
program can use finite-alphabet, finite-control polynomial-time stack
Turing machines (the input pair is self-delimited), composition and
elementary string instructions. The latter are concatenation, equality
branching, skipping an initial run and delimiter, and writing a zero
per iteration of a fixed number of nested loops of length n+2. Thus each
instruction is polynomial-time, and composition has fixed finite depth.
An accepting verifier uses precisely the certificate supplied to it.
-/

namespace OMA.S_mo_206807
abbrev W := List Bool
abbrev Op := W → W → W
abbrev Lang := W → Prop

def code (a : W × W) : W := List.replicate a.1.length false ++ true :: (a.1 ++ a.2)
def strip (s : W) : W := (s.dropWhile (!·)).tail

inductive FP : Op → Prop
  | tm (f : Op) (m : Turing.TM2ComputableInPolyTime code (id : W → W)
      (fun p => f p.1 p.2)) (finiteAlphabet : ∀ k, Finite (m.tm.Γ k)) : FP f
  | fst : FP (fun x _ => x)
  | snd : FP (fun _ y => y)
  | const (c : W) : FP (fun _ _ => c)
  | seq {f g h : Op} : FP f → FP g → FP h → FP (fun x y => f (g x y) (h x y))
  | append : FP (fun x y => x ++ y)
  | skip : FP (fun x _ => strip x)
  | zeros (k : ℕ) : FP (fun x _ => List.replicate ((x.length + 2)^k) false)
  | branch {f g h j : Op} : FP f → FP g → FP h → FP j →
      FP (fun x y => if f x y = g x y then h x y else j x y)

def Poly (f : W → W) : Prop := FP (fun x _ => f x)
def Verifies (A : Lang) (v : Op) : Prop :=
  FP v ∧ ∀ x, A x ↔ ∃ w, v x w = [true]
def NP (A : Lang) : Prop :=
  ∃ v, Verifies A v ∧ ∃ d : ℕ, ∀ x w, v x w = [true] → w.length ≤ (x.length+2)^d
def P (A : Lang) : Prop :=
  ∃ f, Poly f ∧ ∀ x, A x ↔ f x = [true]
def Red (A B : Lang) : Prop := ∃ f, Poly f ∧ ∀ x, A x ↔ B (f x)
def Complete (A : Lang) : Prop := NP A ∧ ∀ L, NP L → Red L A

theorem main :
    (∀ A, NP A → (∃ x, A x) → (∃ y, ¬A y) → ¬ Complete A →
      ∃ L, NP L ∧ ¬ P L) ∧
    ∀ A, Complete A → ∃ B, Complete B ∧ Red A B ∧
      (∀ n : ℕ, ∀ S : Finset W, (∀ x ∈ S, B x ∧ x.length ≤ n) →
        S.card ≤ 2 ^ (n.sqrt + 1)) ∧
      (∃ v, Verifies B v ∧ ∀ x w, v x w = [true] → w.length ≤ x.length.sqrt) := by
  sorry

end OMA.S_mo_206807
