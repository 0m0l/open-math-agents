import Mathlib

/-!
# Minimum edge colors with bounded local palettes

Source: https://mathoverflow.net/questions/283886
Credit: @Venkat-RJ

The source leaves open whether a triangle is a sequence of three edges.
The flag allows both conventions, in each case using three distinct edges.
A local bound of s means that at most s different colors occur at any vertex.
The result asks for an executable minimum, including the possibility that
no coloring satisfies the conditions.
-/

namespace OMA.S_mo_283886

abbrev Edge (n : ℕ) := Sym2 (Fin n)

/-- Store the finite simple graph by its set of unordered, nondiagonal edges. -/
def Simple {n : ℕ} (G : Finset (Edge n)) : Prop := ∀ e ∈ G, ¬ e.IsDiag

def degree {n : ℕ} (G : Finset (Edge n)) (v : Fin n) : ℕ :=
  (G.filter (fun e => v ∈ e)).card

def IsSequence {n : ℕ} (closed : Bool) (a b c d : Fin n) : Prop :=
  a ≠ c ∧ b ≠ d ∧ (closed = true ∨ a ≠ d)

/-- An edge coloring with k available colors, under the two conditions in the question. -/
def Admissible {n : ℕ} (G : Finset (Edge n)) (closed : Bool) (s k : ℕ)
    (f : Edge n → ℕ) : Prop :=
  (∀ e ∈ G, f e < k) ∧
  (∀ v : Fin n, ((G.filter (fun e => v ∈ e)).image f).card ≤ s) ∧
  (∀ a b c d : Fin n, IsSequence closed a b c d →
    s(a,b) ∈ G → s(b,c) ∈ G → s(c,d) ∈ G →
    ¬ (f s(a,b) = f s(b,c) ∧ f s(b,c) = f s(c,d)))

variable {n : ℕ}

def touch (C : Finset (Edge n)) (v : Fin n) : ℕ :=
  if ∃ e ∈ C, v ∈ e then 1 else 0

def good (closed : Bool) (C : Finset (Edge n)) : Prop :=
  ∀ a b c d : Fin n, IsSequence closed a b c d →
    s(a,b) ∈ C → s(b,c) ∈ C → s(c,d) ∉ C

instance decidableSequence (closed : Bool) (a b c d : Fin n) :
    Decidable (IsSequence closed a b c d) := by unfold IsSequence; infer_instance

instance decidableGood (closed : Bool) (C : Finset (Edge n)) :
    Decidable (good closed C) := by
  unfold good
  repeat' refine @Fintype.decidableForallFintype _ _ (fun _ => ?_) _
  infer_instance


/-- Remove an entire color class. Every vertex it touches spends one local color. -/
def search (closed : Bool) : ℕ → Finset (Edge n) → (Fin n → ℕ) → Bool
  | 0, S, _ => decide (S = ∅)
  | k+1, S, b => decide (∃ C ∈ S.powerset, good closed C ∧
      (∀ v, touch C v ≤ b v) ∧ search closed k (S \ C) (fun v => b v - touch C v) = true)

def candidates (n : ℕ) (G : Finset (Edge n)) (closed : Bool) (s : ℕ) : Finset ℕ :=
  (Finset.range (G.card + 1)).filter (fun k => search closed k G (fun _ => s))

def solve (n : ℕ) (G : Finset (Edge n)) (closed : Bool) (s : ℕ) : Option ℕ :=
  let T := candidates n G closed s
  if h : T.Nonempty then some (T.min' h) else none


/-- The explicit color-class recurrence returns the exact minimum for the given graph. -/
theorem main :
    ∀ n G closed s, Simple G → (∃ v, s < degree G v) →
      ((solve n G closed s = none ↔ ∀ k, ¬ ∃ f, Admissible G closed s k f) ∧
       (∀ k, solve n G closed s = some k ↔
         (∃ f, Admissible G closed s k f) ∧
           ∀ j < k, ¬ ∃ f, Admissible G closed s j f)) := by
  sorry

end OMA.S_mo_283886
