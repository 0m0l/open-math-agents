import Mathlib

/-!
# Complexity of the frog game on trees with a prescribed target

Source: https://mathoverflow.net/questions/432689
Credit: @seionwon

The title asks about trees. On a tree the required trail of distinct edges is
the unique simple path, so its length is the graph distance. The target is
part of the input, and initially every vertex carries one frog. We formalize
the proposed NP-completeness under polynomial-time many-one reductions.
Its implication for separation from P is conditional on P differing from NP.
Malformed inputs and graphs that are not trees are negative instances.
-/
namespace OMA.S_mo_432689

abbrev Bits := List Bool
abbrev Move (n : ℕ) := Fin n × Fin n
abbrev State (n : ℕ) := Fin n → ℕ

def afterMove {n : ℕ} (f : State n) (p : Move n) : State n :=
  Function.update (Function.update f p.1 0) p.2 (f p.1 + f p.2)

def legal {n : ℕ} (G : SimpleGraph (Fin n)) (f : State n) (p : Move n) : Prop :=
  p.1 ≠ p.2 ∧ 0 < f p.1 ∧ 0 < f p.2 ∧ G.dist p.1 p.2 = f p.1

def legalWord {n : ℕ} (G : SimpleGraph (Fin n)) (f : State n) : List (Move n) → Prop
  | [] => True
  | p :: ps => legal G f p ∧ legalWord G (afterMove f p) ps

def goal {n : ℕ} (r : Fin n) : State n := fun v => if v = r then n else 0

def wins {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (w : List (Move n)) : Prop :=
  legalWord G (fun _ => 1) w ∧ w.foldl afterMove (fun _ => 1) = goal r

/-- The order and target labels use self-delimiting unary, followed by the
explicit row-major adjacency matrix. This is polynomial in the usual list encoding. -/
def unary (n : ℕ) : Bits := List.replicate n true ++ [false]

noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Bits := by
  classical
  exact unary n ++ unary r.val ++ (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => decide (G.Adj u v)

def certificate {n : ℕ} (w : List (Move n)) : Bits :=
  w.flatMap fun p => unary p.1.val ++ unary p.2.val

def gathers (x : Bits) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n),
    G.IsTree ∧ encode G r = x ∧ ∃ w, wins G r w

def paired (p : Bits × Bits) : Bits := unary p.1.length ++ p.1 ++ p.2

/-- Multitape machines with finite work alphabets, as in project mo-314508. -/
def poly {α β : Type} (ea : α → Bits) (eb : β → Bits) (f : α → β) : Prop :=
  ∃ tm : Turing.TM2ComputableInPolyTime ea eb f, ∀ s, Finite (tm.tm.Γ s)

def inNP (L : Bits → Prop) : Prop :=
  ∃ (v : Bits × Bits → Bool) (c k : ℕ), poly paired (fun b => [b]) v ∧
    ∀ x, L x ↔ ∃ cert : Bits, cert.length ≤ c*(x.length+1)^k ∧ v (x,cert) = true

def reduces (A B : Bits → Prop) : Prop :=
  ∃ f : Bits → Bits, poly id id f ∧ ∀ x, A x ↔ B (f x)

theorem main : inNP gathers ∧ ∀ L : Bits → Prop, inNP L → reduces L gathers := by
  sorry

end OMA.S_mo_432689
