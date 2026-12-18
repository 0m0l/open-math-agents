import Mathlib

/-!
# Recovering optimal Hamiltonian paths and cycles from partial information
Source: https://mathoverflow.net/questions/515627
@RGerhardt-Pressmind

The two oracles are separate. A path oracle can return any endpoint pair of
a minimum Hamiltonian path. A cycle oracle can return any edge of any minimum
Hamiltonian cycle. Both operate on complete undirected real-weighted graphs.
We ask for polynomial-time recovery in a uniform real-arithmetic model,
including the question whether the path oracle also solves the full cycle TSP.
-/

namespace OMA.S_mo_515627

noncomputable section

structure Route (V : Type*) where
  start : V
  middle : List V
  finish : V

def Route.vertices {V : Type*} (r : Route V) := r.start :: (r.middle ++ [r.finish])

def walkCost {V : Type*} (w : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => w x y
  | z :: zs, y => w x z + walkCost w z zs y

def Route.cost {V : Type*} (r : Route V) (w : V → V → ℝ) :=
  walkCost w r.start r.middle r.finish

def Route.endsAt {V : Type*} (r : Route V) (b : V) := r.start = b ∨ r.finish = b

def shifted {V : Type*} (w : V → V → ℝ) (p : V → ℝ) (u v : V) :=
  w u v + p u + p v

def pin {V : Type*} [DecidableEq V] (w : V → V → ℝ) (a b : V) (M : ℝ) (v : V) :=
  -w a v + (if v = b then M else 0)

def completion {V : Type*} (w : V → V → ℝ) (a : V) (r : Route V) :=
  r.cost w + w a r.start + w a r.finish

def minimumOn {V : Type*} (U : List V) (f : Route V → ℝ) (r : Route V) :=
  r.vertices.Perm U ∧ ∀ q : Route V, q.vertices.Perm U → f r ≤ f q

/-- Deleting a previously selected endpoint and pinning the other. The
comparison objective is the cost of the old path up to the fixed cost w(a,b). -/
def endpointStep : Prop :=
  ∀ {V : Type} [DecidableEq V] (U : List V) (w : V → V → ℝ) (a b : V) (W : ℝ),
    U.Nodup → 0 ≤ W → (∀ x y, |w x y| ≤ W) →
    ∀ q₀ : Route V, q₀.vertices.Perm U → q₀.endsAt b →
    ∀ r : Route V,
      minimumOn U (fun q => q.cost (shifted w (pin w a b ((6 * (U.length : ℝ) + 1) * (W+1))))) r →
      r.endsAt b ∧ ∀ q : Route V, q.vertices.Perm U → q.endsAt b →
        completion w a r ≤ completion w a q

/-- Removing any vertex from a cycle turns both missing incident edge costs
into endpoint potentials for a single call to a minimum-path algorithm. -/
def cycleFromPath : Prop :=
  ∀ {V : Type} (U : List V) (w : V → V → ℝ) (a : V) (r : Route V),
    minimumOn U (fun q => q.cost (shifted w (fun v => -w a v))) r ↔
    minimumOn U (completion w a) r
/-- A path is stored without a repeated final vertex. A cyclic tour adds
the closing edge to its initial vertex. -/
def tourCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => walkCost w x xs x

def onTour (u v : ℕ) : List ℕ → Prop
  | [] => False
  | x :: xs =>
    (u,v) ∈ (x :: xs).zip (xs ++ [x]) ∨ (v,u) ∈ (x :: xs).zip (xs ++ [x])

def admissibleTour (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → tourCost w t ≤ tourCost w s

abbrev EdgeOracle := ℕ → (ℕ → ℕ → ℝ) → ℕ × ℕ

/-- Only the upper triangle is part of an undirected oracle input. We
quantify over all choices from all optimum tours. -/
def undirected (w : ℕ → ℕ → ℝ) (i j : ℕ) := w (min i j) (max i j)

def validOracle (oracle : EdgeOracle) :=
  ∀ n w, 3 ≤ n → ∃ t, admissibleTour n (undirected w) t ∧
    onTour (oracle n w).1 (oracle n w).2 t

/-- A finite real-arithmetic register program. It can access its input
weights, compose a new weighted graph entry by entry, and query its oracle.
Natural registers include indirectly addressed storage for the output order. -/
inductive Instruction where
  | nset (out value : ℕ)
  | nplus (out a b : ℕ)
  | nminus (out a b : ℕ)
  | nload (out addr : ℕ)
  | nstore (addr src : ℕ)
  | rconst (out : ℕ) (value : ℤ)
  | rplus (out a b : ℕ)
  | rminus (out a b : ℕ)
  | rtimes (out a b : ℕ)
  | rdiv (out a b : ℕ)
  | rload (out addr : ℕ)
  | rstore (addr src : ℕ)
  | readWeight (out i j : ℕ)
  | queryEntry (i j src : ℕ)
  | ask (size outA outB : ℕ)
  | branchN (a b yes no : ℕ)
  | branchR (a b yes no : ℕ)

structure Registers where
  pc : ℕ
  natReg : ℕ → ℕ
  realReg : ℕ → ℝ
  query : ℕ × ℕ → ℝ

def advance (c : Instruction) (s : Registers) (w : ℕ → ℕ → ℝ)
    (oracle : EdgeOracle) (limit : ℕ) : Registers :=
  let step := {s with pc := s.pc + 1}
  let nput := fun out v => {step with natReg := Function.update s.natReg out v}
  let rput := fun (out : ℕ) (v : ℝ) => {step with realReg := Function.update s.realReg out v}
  let nr := s.natReg
  let rr := s.realReg
  match c with
  | .nset out v => nput out v
  | .nplus out a b => nput out (nr a + nr b)
  | .nminus out a b => nput out (nr a - nr b)
  | .nload out addr => nput out (nr (nr addr))
  | .nstore addr src => nput (nr addr) (nr src)
  | .rconst out v => rput out v
  | .rplus out a b => rput out (rr a + rr b)
  | .rminus out a b => rput out (rr a - rr b)
  | .rtimes out a b => rput out (rr a * rr b)
  | .rdiv out a b => rput out (rr a / rr b)
  | .rload out addr => rput out (rr (nr addr))
  | .rstore addr src => rput (nr addr) (rr src)
  | .readWeight out i j => rput out (undirected w (nr i) (nr j))
  | .queryEntry i j src => {step with query := Function.update s.query (nr i,nr j) (rr src)}
  | .ask size outA outB =>
    let ans := oracle (min limit (nr size)) (fun i j => s.query (i,j))
    {step with natReg := Function.update (Function.update nr outA ans.1) outB ans.2}
  | .branchN a b yes no => {s with pc := if nr a ≤ nr b then yes else no}
  | .branchR a b yes no => {s with pc := if rr a ≤ rr b then yes else no}

def run (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle)
    (limit : ℕ) : ℕ → Registers → Registers
  | 0, s => s
  | fuel + 1, s => match prog[s.pc]? with
    | none => s
    | some c => run prog w oracle limit fuel (advance c s w oracle limit)

def pathCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => w x y + pathCost w (y :: xs)

def admissiblePath (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → pathCost w t ≤ pathCost w s

def validEndpoints (oracle : EdgeOracle) :=
  ∀ n w, 2 ≤ n → ∃ t, admissiblePath n (undirected w) t ∧
    t.head? = some (oracle n w).1 ∧ t.getLast? = some (oracle n w).2

/-- A single uniform program, on arbitrary real edge weights and adversarial
valid oracle choices, uses polynomially many steps and polynomial-order queries.
Weights outside the input matrix carry no information. -/
def recovery (oracleSpec : EdgeOracle → Prop)
    (goal : ℕ → (ℕ → ℕ → ℝ) → List ℕ → Prop) : Prop :=
  ∃ (prog : List Instruction) (k : ℕ), ∀ (oracle : EdgeOracle), oracleSpec oracle →
    ∀ (n : ℕ), 3 ≤ n → ∀ w : ℕ → ℕ → ℝ,
      let cap := (n+1)^k
      let input := fun i j => if i < n ∧ j < n then w i j else 0
      let init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
      let done := run prog input oracle cap cap init
      prog[done.pc]? = none ∧
        goal n (undirected w) ((List.range n).map done.natReg)

theorem main : recovery validEndpoints admissiblePath ∧
    recovery validEndpoints admissibleTour ∧ recovery validOracle admissibleTour := by
  sorry

end

end OMA.S_mo_515627
