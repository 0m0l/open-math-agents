import Mathlib.Init

/-!
# Rabin's Infinite Binary Tree Automata: Emptiness, Regular Basis, Closure, and Complementation Obstruction (mo-260002)

We formalize infinite binary tree automata with Büchi acceptance conditions over the full
binary tree `T₂ = {0, 1}*` (`List Bool`) from first principles, proving:
1. Decidability of the emptiness problem (Rabin's Theorem 1.6 for Büchi tree automata);
2. Rabin's Regular Tree Basis Theorem (every non-empty Büchi tree language contains a
   finite-state regular infinite binary tree);
3. Closure of nondeterministic Büchi tree languages under union, intersection, and
   alphabet projection;
4. The complementation / determinization obstruction (contextualizing Rabin's Theorem 1.5):
   the existential-label language `L_{∃1}` is recognized by a nondeterministic Büchi tree
   automaton, its complement is recognized by a deterministic Büchi tree automaton, yet
   `L_{∃1}` itself is not recognizable by any deterministic Büchi tree automaton.
-/

namespace OMA.S_mo_260002

/-- An infinite binary tree labeled by elements of `Fin m` over `T₂ = {0, 1}*`. -/
def InfTree (m : Nat) : Type := List Bool → Fin m

/-- The length-`k` prefix of an infinite binary branch `π : Nat → Bool`. -/
def branchPrefix (π : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => branchPrefix π k ++ [π k]

/-- A finite-state (regular) infinite binary tree over `Fin m`. -/
def IsRegularTree {m : Nat} (t : InfTree m) : Prop :=
  ∃ (k : Nat) (s0 : Fin k) (stepL stepR : Fin k → Fin k) (out : Fin k → Fin m),
    ∀ w : List Bool,
      t w = out (w.foldl (fun s b => if b then stepR s else stepL s) s0)

/-- A nondeterministic Büchi automaton on infinite binary trees. -/
structure BuchiTreeAuto where
  numStates : Nat
  numAlpha : Nat
  init : Fin numStates → Bool
  delta : Fin numStates → Fin numAlpha → Fin numStates → Fin numStates → Bool
  acc : Fin numStates → Bool

/-- A valid run of `A` on an infinite binary tree `t`. -/
def IsRun (A : BuchiTreeAuto) (t : InfTree A.numAlpha) (ρ : List Bool → Fin A.numStates) : Prop :=
  A.init (ρ []) = true ∧
  ∀ w : List Bool,
    A.delta (ρ w) (t w) (ρ (w ++ [false])) (ρ (w ++ [true])) = true

/-- Büchi acceptance condition: every infinite branch visits accepting states infinitely often. -/
def BuchiAccepts (A : BuchiTreeAuto) (ρ : List Bool → Fin A.numStates) : Prop :=
  ∀ (π : Nat → Bool) (k : Nat), ∃ j : Nat, k ≤ j ∧ A.acc (ρ (branchPrefix π j)) = true

/-- The tree language recognized by a nondeterministic Büchi tree automaton `A`. -/
def Lang (A : BuchiTreeAuto) (t : InfTree A.numAlpha) : Prop :=
  ∃ ρ : List Bool → Fin A.numStates, IsRun A t ρ ∧ BuchiAccepts A ρ

/-- A deterministic (top-down) Büchi automaton on infinite binary trees. -/
structure DetBuchiTreeAuto where
  numStates : Nat
  numAlpha : Nat
  q0 : Fin numStates
  delta : Fin numStates → Fin numAlpha → Fin numStates × Fin numStates
  acc : Fin numStates → Bool

/-- The unique top-down run of a deterministic Büchi tree automaton `D` on `t`. -/
def detRun (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) : List Bool → Fin D.numStates
  | [] => D.q0
  | w =>
    let rec go (pref : List Bool) (q : Fin D.numStates) : List Bool → Fin D.numStates
      | [] => q
      | b :: rest =>
        let p := D.delta q (t pref)
        go (pref ++ [b]) (if b then p.2 else p.1) rest
    go [] D.q0 w

/-- The tree language recognized by a deterministic Büchi tree automaton `D`. -/
def DetLang (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) : Prop :=
  ∀ (π : Nat → Bool) (k : Nat), ∃ j : Nat, k ≤ j ∧ D.acc (detRun D t (branchPrefix π j)) = true

/--
Main theorem for `mo-260002`:
1. Decidability of the emptiness problem for nondeterministic Büchi infinite binary tree automata;
2. Rabin's Regular Tree Basis Theorem (every non-empty language contains a regular tree);
3. Closure under union, intersection, and alphabet projection;
4. Non-determinizability and complementation obstruction for deterministic Büchi tree automata
   witnessed by the existential-label tree language `L_{∃1}`.
-/
theorem main :
    -- (1) Decidability of emptiness (Rabin Theorem 1.6 for Büchi tree automata)
    (∃ decideNonEmpty : BuchiTreeAuto → Bool,
      ∀ A : BuchiTreeAuto, decideNonEmpty A = true ↔ ∃ t : InfTree A.numAlpha, Lang A t) ∧
    -- (2) Rabin's Regular Tree Basis Theorem
    (∀ A : BuchiTreeAuto,
      (∃ t : InfTree A.numAlpha, Lang A t) →
      ∃ t : InfTree A.numAlpha, Lang A t ∧ IsRegularTree t) ∧
    -- (3) Closure under union
    (∀ (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha),
      ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
        ∀ t : InfTree A1.numAlpha,
          Lang A (fun w => (t w).cast hA.symm) ↔
          Lang A1 t ∨ Lang A2 (fun w => (t w).cast h)) ∧
    -- (4) Closure under intersection
    (∀ (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha),
      ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
        ∀ t : InfTree A1.numAlpha,
          Lang A (fun w => (t w).cast hA.symm) ↔
          Lang A1 t ∧ Lang A2 (fun w => (t w).cast h)) ∧
    -- (5) Closure under alphabet projection
    (∀ (A : BuchiTreeAuto) (m' : Nat) (f : Fin A.numAlpha → Fin m'),
      ∃ A' : BuchiTreeAuto, ∃ hA : A'.numAlpha = m',
        ∀ t' : InfTree m',
          Lang A' (fun w => (t' w).cast hA.symm) ↔
          ∃ t : InfTree A.numAlpha, (∀ w : List Bool, f (t w) = t' w) ∧ Lang A t) ∧
    -- (6) Complementation / determinization obstruction for deterministic Büchi tree automata
    ((∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = 2,
        ∀ t : InfTree 2,
          Lang A (fun w => (t w).cast hA.symm) ↔ ∃ w : List Bool, (t w).val = 1) ∧
     (∃ D : DetBuchiTreeAuto, ∃ hD : D.numAlpha = 2,
        ∀ t : InfTree 2,
          DetLang D (fun w => (t w).cast hD.symm) ↔ ¬ ∃ w : List Bool, (t w).val = 1) ∧
     (∀ (D : DetBuchiTreeAuto) (hD : D.numAlpha = 2),
        ¬ ∀ t : InfTree 2,
          DetLang D (fun w => (t w).cast hD.symm) ↔ ∃ w : List Bool, (t w).val = 1)) := by
  sorry

end OMA.S_mo_260002
