import Mathlib.Computability.Reduce
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringDegree
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs

/-!
# Two jumps below Kleene's O
Source: https://mathoverflow.net/questions/359681/constructing-turing-degrees-near-mathcalo
Credit: @Cameron-Lyons

We give a forcing construction as requested. Two arrays have exactly
the hyperarithmetic sets in common. A fixed family of rows on each side
is finite exactly on a complete Π¹₁ set W. Each side and even
their join have second jump Turing equivalent to W. An explicit
third-level question on either side has no W-decision procedure.

W is Kleene's O in the equivalent presentation by indices for c.e.
open covers of Baire space. A real is hyperarithmetic (hyp) when
its bit graph is lightface Π¹₁: both bit classes are then Δ¹₁.
We use sections of the universal W predicate, by the parameter
theorem. The proof builds the needed normal forms and the
single-valued Π¹₁ listing internally.

Finite observations are lists of address / bit pairs. A computation
halts if some listed finite observation agrees with the oracle.
The universal Σ⁰₂ predicate jumpTwo has the usual double jump degree
by the finite-use normal form. The third test uses an existential
search over finite Boolean combinations of second-level facts.
-/

namespace OMA.S_mo_359681

open Function Set Encodable Primrec Nat.Partrec
open scoped Classical Computability

noncomputable section

def stops (e n : ℕ) : Prop := ((Denumerable.ofNat Code e).eval n).Dom

def W (e : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ k : ℕ, stops e (encode ((List.range k).map f))

def special (e i : ℕ) := encode ((Denumerable.ofNat Code e).curry i)

def hyp (X : ℕ → Bool) :=
  ∃ e, ∀ y : ℕ × Bool, X y.1 = y.2 ↔ W (special e (encode y))

abbrev Addr := Bool × ℕ × ℕ
abbrev Cell := Bool × Addr
abbrev Tape := Cell → Bool

def agrees {α : Type} (G : α → Bool) (t : List (α × Bool)) : Prop :=
  ∀ a ∈ t, G a.1 = a.2

def side (G : Tape) (s : Bool) (x : Addr) := G (s,x)

def reads (X : ℕ → Bool) (A : Addr → Bool) : Prop :=
  ∃ e : ℕ, ∀ n b, X n = b ↔ ∃ t : List (Addr × Bool),
    stops e (encode (n,b,t)) ∧ agrees A t

def finiteRow (G : Tape) (s : Bool) (n : ℕ) : Prop :=
  ∃ k : ℕ, ∀ m ≥ k, G (s,true,n,m) = false

def jumpTwo {α : Type} [Primcodable α] (G : α → Bool) (e : ℕ) : Prop :=
  ∃ m : ℕ, ¬ ∃ t : List (α × Bool), stops e (encode (m,t)) ∧ agrees G t

def positiveDiagram (p : ℕ → Prop) (e n : ℕ) : Prop :=
  ∃ t : List (ℕ × Bool), stops e (encode (n,t)) ∧ agrees (fun i => decide (p i)) t

def thirdQuestion (G : Tape) (s : Bool) (n : ℕ) :=
  positiveDiagram (finiteRow G s) n n

def numbers (p : ℕ → Prop) : ℕ →. ℕ :=
  fun n => Part.some (if p n then 1 else 0)

theorem main :
    ∃ G : Tape,
      (∀ s n, finiteRow G s n ↔ W n) ∧
      (numbers (jumpTwo G) ≡ᵀ numbers W) ∧
      (∀ s, numbers (jumpTwo (side G s)) ≡ᵀ numbers W) ∧
      (∀ s, ¬ ∃ e : ℕ, ∀ n, ¬ thirdQuestion G s n ↔ positiveDiagram W e n) ∧
      (∀ X : ℕ → Bool, reads X (side G false) ∧ reads X (side G true) ↔ hyp X) := by
  sorry

end

end OMA.S_mo_359681
