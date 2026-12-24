import Mathlib.Data.Nat.Log

/-!
# Explicit superconstant lower bound in the congested clique

Source: https://people.csail.mit.edu/andyd/cong_clique_podc14.pdf
Credit: @592pmp4wyd-dot

Is there a graph property decidable in polynomial time such that every
deterministic unicast congested-clique algorithm (bandwidth `O(log n)` per
pair per round) deciding it needs `ω(1)` rounds?  The definitions below
mirror the TCS500 Atlas formalization of this problem (`AtlasA.TCS6557`,
TCS-6557):

* A language `L` on bit strings is in `P` when a concrete finite multitape
  Turing machine (finitely many states, work symbols and work tapes, a
  finite transition table, a read-only endmarked input, blank work tapes)
  with a deterministic table halts within `(c + 1) * (t + 1) ^ (d + 1)`
  steps on inputs of length `t`, accepting exactly the strings in `L`.
  The property is read off the row-major adjacency matrix of a simple
  graph (no loops, symmetric adjacency), which determines `n` from its
  length `n ^ 2`.

* A congested-clique algorithm is a single local procedure used by every
  node: a Turing machine computing, from the node's saved state and the
  list of messages just received, a reply consisting of a new state, a
  list of messages to send (the `k`-th message goes to the `k`-th port),
  and an optional final answer.  Local computation is unbounded but must
  terminate (the machine halts with the reply encoded as output on every
  state/inbox pair).  In the clique every node is adjacent to every other
  node, ports list the other nodes in increasing order, and node `i`
  starts knowing `n`, its own index `i + 1`, and its adjacency row of the
  input graph.  Each round, the message delivered on each directed pair
  is truncated to `(n - 1).log2 + 1` bits, i.e. `Θ(log n)` bandwidth per
  pair per round (unicast: different messages to different neighbors).
  Once a node answers, the answer persists.

* The algorithm decides `L` when, for every `n ≥ 2` and every simple graph
  on `n` nodes, node `0` eventually answers with the single bit
  `decide (L (matrix g))`.  The main statement says some `L ∈ P` is
  decided by no deterministic such algorithm in a bounded number of
  rounds: for every bound `B ≥ 1` there are arbitrarily large `n` and a
  simple graph on `n` nodes on which node `0` has not answered after `B`
  rounds (round `0` is the initial local computation, before any message
  is received; since answers persist, no answer at round `B` means no
  answer in any earlier round either).  This is the `ω(1)`-round lower
  bound.
-/

namespace OMA.S_e_clique_lb


abbrev Bits := List Bool
abbrev Lang := Bits → Prop

def pack (x : Bits) : Bits := List.replicate x.length true ++ false :: x
def pair (x y : Bits) := pack x ++ y
def tuple (xs : List Bits) := xs.flatMap pack
def bin (n : Nat) : Bits := (List.range (n.log2 + 1)).reverse.map n.testBit
def codeNat (n : Nat) := pack (bin n)

inductive Motion | left | stay | right deriving DecidableEq
def shift (p : Int) : Motion → Int
  | .left => p - 1 | .stay => p | .right => p + 1

inductive InSym | left | right | bit (b : Bool)
inductive Operation (Q Γ I : Type) where
  | halt (answer : Bool)
  | step (state : Q) (input : Motion) (write : I → Γ) (move : I → Motion)
      (emit : Option Bool)
inductive Branch (A : Type) where
  | one (a : A)
  | two (a b : A)

/-- A concrete finite multitape Turing machine: `states + 1` states,
`symbols + 1` work symbols (symbol `0` is blank), `tapes` two-way work
tapes, and a finite transition table.  A `two` branch is a coin flip. -/
structure TM where
  states : Nat
  symbols : Nat
  tapes : Nat
  table : Fin (states + 1) → InSym → (Fin tapes → Fin (symbols + 1)) →
    Branch (Operation (Fin (states + 1)) (Fin (symbols + 1)) (Fin tapes))

structure Config (M : TM) where
  q : Fin (M.states + 1)
  p : Int
  head : Fin M.tapes → Int
  tape : Fin M.tapes → Int → Fin (M.symbols + 1)
  lo : Fin M.tapes → Int
  hi : Fin M.tapes → Int
  trail : Bits
  outRev : Bits

def initial (M : TM) : Config M :=
  ⟨0, 0, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, [], []⟩

def symbolAt (x : Bits) (i : Int) : InSym :=
  if i ≤ 0 then .left
  else match x[i.toNat - 1]? with | none => .right | some b => .bit b

def spaceUsed {M : TM} (s : Config M) : Nat :=
  (List.ofFn fun i => (s.hi i - s.lo i + 1).toNat).sum

structure Result where
  yes : Bool
  work : Nat
  path : Bits
  output : Bits
  deriving DecidableEq

/-- Run `M` on input `x` with coin sequence `oracle` for at most `fuel`
steps from a configuration; `none` if it has not halted by then. -/
def TM.exec (M : TM) (x : Bits) (oracle : Nat → Bool) :
    Nat → Config M → Option Result
  | 0, _ => none
  | fuel + 1, s =>
    let selection := M.table s.q (symbolAt x s.p) fun i => s.tape i (s.head i)
    let (op, trail) := match selection with
      | .one op => (op, s.trail)
      | .two a b =>
        let pick := oracle s.trail.length
        (if pick then b else a, pick :: s.trail)
    match op with
    | .halt yes => some ⟨yes, spaceUsed s, trail, s.outRev.reverse⟩
    | .step q idir write move emit =>
      let head i := shift (s.head i) (move i)
      M.exec x oracle fuel {
        q, p := max 0 (min ((x.length + 1 : Nat) : Int) (shift s.p idir)), head
        tape := fun i j => if j = s.head i then write i else s.tape i j
        lo := fun i => min (s.lo i) (head i)
        hi := fun i => max (s.hi i) (head i)
        trail,
        outRev := match emit with | none => s.outRev | some b => b :: s.outRev }

def Deterministic (M : TM) := ∀ q a t, ∃ op, M.table q a t = .one op

abbrev Budget := Option (Nat → Nat)
def within (b : Budget) (n v : Nat) : Prop := ∀ f, b = some f → v ≤ f n

def Class (det : Bool) (time space : Budget) (L : Lang) : Prop :=
  ∃ M : TM, (det = true → Deterministic M) ∧ ∀ x,
    (∀ choices, ∃ t r, M.exec x choices t (initial M) = some r ∧
      within time x.length t ∧ within space x.length r.work) ∧
    (L x ↔ ∃ choices t r, M.exec x choices t (initial M) = some r ∧
      r.yes = true)

def poly (c d n : Nat) := (c + 1) * (n + 1) ^ (d + 1)
def InP (L : Lang) := ∃ c d, Class true (some (poly c d)) none L

/-- A graph on `n` labelled nodes, by its adjacency function. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def simple {n} (g : Graph n) := (∀ i, g i i = false) ∧ ∀ i j, g i j = g j i

/-- The row-major adjacency matrix of `g`, as a bit string of length `n ^ 2`. -/
def matrix {n} (g : Graph n) := (List.ofFn fun i => List.ofFn (g i)).flatten

/-- One node's reply in a round: new saved state, messages to send (the
`k`-th to the `k`-th port), and an optional final answer. -/
structure NodeReply where
  state : Bits
  send : List Bits
  answer : Option Bits

def NodeReply.code (r : NodeReply) := pair r.state (pair (tuple r.send)
  (match r.answer with | none => [] | some b => true :: b))

/-- The local procedure every node runs: a machine and the reply function
it computes from the saved state, the inbox (one message per port, in port
order), and private coins. -/
structure LocalProc where
  machine : TM
  act : Bits → List Bits → (Nat → Bool) → NodeReply

/-- The machine really computes `act`: on every state and inbox it halts
with the encoded reply as output, so local computation always terminates. -/
def LocalProc.Valid (A : LocalProc) : Prop :=
  ∀ state incoming coins, ∃ t r,
    A.machine.exec (pair state (tuple incoming)) coins t
        (initial A.machine) = some r ∧
      r.output = (A.act state incoming coins).code

/-- In the clique, node `i`'s ports are the other nodes in increasing order. -/
def cliquePorts {n} (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => i ≠ j)

/-- Node `i`'s initial state: `n`, its own index `i + 1`, and its adjacency
row in the input graph. -/
def cliqueInit {n} (g : Graph n) (i : Fin n) :=
  codeNat n ++ codeNat (i.val + 1) ++ List.ofFn (g i)

/-- The reply of each node after `t` rounds of the congested clique:
round `0` is the initial local computation on the empty inbox; in each
further round a node that has not answered receives, from each neighbor
`j`, the message `j` addressed to it truncated to `width` bits (a missing
message is empty), and acts on its saved state and that inbox.  Answers
persist.  Coins are the all-`false` sequence (deterministic algorithm). -/
def localAt {n} (A : LocalProc) (g : Graph n) (width : Nat) :
    Nat → Fin n → NodeReply
  | 0, i => A.act (cliqueInit g i) [] (fun _ => false)
  | t + 1, i =>
    let last := localAt A g width t
    match (last i).answer with
    | some y => ⟨[], [], some y⟩
    | none =>
      let inbox := (cliquePorts i).map fun j =>
        ((last j).send.getD ((cliquePorts j).idxOf i) []).take width
      A.act (last i).state inbox (fun _ => false)

/-- Node `i`'s answer after `t` rounds, with per-pair bandwidth
`(n - 1).log2 + 1` bits. -/
def cliqueAnswer {n} (A : LocalProc) (g : Graph n) (i : Fin n) (t : Nat) :=
  (localAt A g ((n - 1).log2 + 1) t i).answer

theorem main :
    ∃ L, InP L ∧ ∀ A : LocalProc, Deterministic A.machine → A.Valid →
      (∀ (n : Nat) (h : 2 ≤ n) (g : Graph n), simple g →
        ∃ t, cliqueAnswer A g ⟨0, by omega⟩ t =
          some [@decide (L (matrix g)) (Classical.propDecidable _)]) →
      ∀ B ≥ 1, ∃ N : Nat, ∀ (n : Nat) (hn : max 2 N ≤ n),
        ∃ g : Graph n, simple g ∧
          cliqueAnswer A g ⟨0, by have := Nat.le_max_left 2 N; omega⟩ B =
            none := by
  sorry

end OMA.S_e_clique_lb
