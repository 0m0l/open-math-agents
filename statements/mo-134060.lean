import Mathlib

/-!
# Are there very strongly pseudorandom permutations?

Source: https://mathoverflow.net/questions/134060 (posed by gowers, June 2013;
tags: computational-complexity, cryptography).
Credit: @tempico

## The source problem

The source defines a pseudorandom permutation as a function φ from
{0,1}^k × {0,1}^n to {0,1}^n such that for every key x ∈ {0,1}^k the section
φ_x : y ↦ φ(x, y) is a bijection. Hardness is defined as follows: φ has
hardness at least m if every algorithm A that takes at most m steps in the
worst case, with oracle access to the values π(y) of a permutation π (each
query taking one step), satisfies

  | Pr[A outputs 1 when π is a random φ_x] − Pr[A outputs 1 when π is a
  fully random permutation] | ≤ 1/m,

both probabilities over the uniform choice of x and of the permutation. The
source recalls the theorem of Luby and Rackoff: pseudorandom permutations of
superpolynomial hardness exist if pseudorandom functions of superpolynomial
hardness exist. The question posed (with gowers's clarifications in the
comments: the key length k should be "at most a polynomial function of n
(or perhaps a very slightly superpolynomial function)" — `main` below
takes the polynomial option of that hedge; k is allowed to be larger than
n) is whether, under suitable assumptions, there are pseudorandom
permutations of hardness 2^(C·n) for arbitrarily large C. The thread ends
with the author reporting, in his final comment (2013-06-22): "I think
I've now found a construction that does what I want." No details were
posted and the claim is unverified; nothing in the thread settles the
question. `main` below remains open AS FORMALIZED: no construction is
proven here.

## What `main` asserts

`main` states the source question in pure existential form, as the question
about explicit constructions: there is ONE pseudorandom permutation family,
computed by ONE explicit machine uniformly in the block size, with hardness
2^(C·n) for EVERY constant C ≥ 1 against uniform adversaries.

Precisely, `main` asserts that there are a degree `d`, a key-length function
`key`, a family `φ`, an exponent `f`, a single machine `T` and a threshold
`N₀` such that:

* every section `φ n x` is a bijection of `{0,1}^n` — the source's
  definition of a pseudorandom permutation — for every `n` and every key;
* for every `n ≥ N₀` the key length satisfies `key n ≤ n ^ d`, and the one
  machine `T` computes `φ n x y` within `n ^ f` steps; the SAME `T` at every
  block size: uniformity is a property of this single machine across all
  `n`, and it is what makes the family a single explicit construction;
* for every `C ≥ 1` and every machine `A`: if `A`, started on the unary
  encoding of `n`, halts within `2 ^ (C * n)` steps on every permutation
  oracle for all sufficiently large `n`, then for all sufficiently large `n`
  the advantage of `A` between a uniformly random key's `φ n ·` and a
  uniformly random permutation is at most `(2 ^ (C * n))⁻¹ = 2^(−C·n)`.

The threshold `N₀` for the construction and the per-adversary thresholds
behind "sufficiently large" are part of the standard asymptotic reading; see
"Asymptotic form" below.

Reading of the source's phrasings:

* "Under suitable assumptions": the source's ask is conditional, and
  `main` deliberately states the strictly stronger UNCONDITIONAL form —
  existence outright, under no hypothesis — a strengthening of the
  source's question, not merely one reading of it. A conditional
  resolution — exhibiting an assumption under which very strongly
  pseudorandom permutations exist — would answer the source but not
  `main`. The earlier formalization of this question as a Luby–Rackoff-style
  conditional (strong PRFs imply strong PRPs) was strictly weaker than the
  source's ask — the source itself recalls Luby–Rackoff as known — and is
  dropped.
* "For arbitrarily large C" is read with a single family realizing every
  level at once. The requirements are monotone in C — hardness at least
  2^((C+1)·n) implies hardness at least 2^(C·n), since it constrains a
  larger class of adversaries to a smaller bound — so demanding every
  C ≥ 1 is equivalent to demanding unboundedly many levels; asking one
  family for all C simultaneously is the strongest form, and the weaker
  per-C form (for every C some family of hardness 2^(C·n)) follows from it
  trivially.
* Hardness `m` keeps the source's pairing: every algorithm taking at most
  `m` steps in the worst case has distinguishing advantage at most `m⁻¹`,
  with `m = 2 ^ (C * n)`.

## Why uniformity is the right scope

Both the evaluation machine and the adversaries are single machines working
for all block sizes. This is deliberate, and it is what keeps both sides of
the hardness claim honest:

* The source asks for explicit constructions: a block cipher is one
  algorithm computing the family member for every block size, and the
  source's "algorithm A" is likewise one algorithm. Uniformity is the
  formal counterpart of "explicit".
* Non-uniform evaluation would re-open the hardwired-truth-table vacuity.
  If the machine computing the family were chosen afresh at each `n`, there
  would be no single finite object that the whole family answers to: the
  `n`-th machine could depend on the `n`-th member of the family through an
  arbitrary description, and "efficiently computable" would lose its
  content — in particular the unstructured families produced by counting
  arguments at each fixed `n` would qualify. With ONE machine `T` for all
  `n`, the family is compressible: it has a single finite description. A
  family chosen independently at each `n` is computed by no single machine
  (countably many machines, each matching the independent choices at all
  large `n` with probability zero), so counting families do not witness
  `main`.
* Non-uniform adversaries are out of scope because the counting argument
  that shows such hardness definitions are meaningful — a union bound over
  the adversary class, enumerated by the finite descriptions realizable
  within the time budget — fails there: a per-instance adversary is a fresh
  arbitrary machine at each `n` whose description may encode `n`-specific
  information about the public family itself, and the class admits no such
  enumeration. With uniform adversaries the quantified objects are single
  finite programs.
* Both sides have real content: no counting argument is known that produces
  a compressible family with hardness 2^(C·n), and no uniform attack is
  known that breaks every compressible family. That is why the question is
  open as formalized.

## Definitional choices

Mathlib (checked at the time of writing) contains no definition of
pseudorandom function, pseudorandom permutation, or oracle computation, so
everything is defined in this file, completely.

* Strings. {0,1}^n is `Fin n → Bool`; keys are `Fin k → Bool`. The block
  size `n` is the security parameter.

* Machine finiteness. Both quantified machines are FINITE objects. A
  `Machine` is an initial state plus a finite list of instructions; the
  transition function is not a field but is DECODED from the list by
  `stepOf` (from state `l` reading symbol `b`, execute instruction
  `2·l + b`; a slot at or past the end of the code halts). There are
  therefore only countably many machines, each with a single finite
  description — so neither the evaluation machine `T` nor any adversary
  `A` can hardwire an infinite table of answers into a raw transition
  function — while every finite state/symbol transition table is still
  realizable by some code (two consecutive slots per state restore the
  read-dependence), so finiteness costs no computational power. This is
  what makes the uniformity, compressibility and countability claims
  above true of the definitions rather than merely asserted of them.

* The adversary (the algorithm A of the source) is a deterministic
  single-tape oracle machine with states indexed by `ℕ` and tape
  `ℕ → Bool` (one-way infinite, blank = false; moving left from cell 0 stays
  at cell 0). An internal step (write the head cell, move one cell, change
  state) costs one step. A query costs one step, as the source prescribes:
  the machine stores its query y in cells 0, …, n−1 and the atomic query
  step replaces those n cells by the n bits of π(y). The surrounding
  bookkeeping — writing the n query bits and reading back the n answer
  bits — costs Θ(n) internal steps per query, so the EFFECTIVE cost of a
  query is Θ(n) steps: a constant-factor overhead, absorbed by passing
  from C to C + 1. Randomized A is not considered: the source puts all
  randomness into the choice of π.

* Uniform input convention. A single machine cannot have the block size
  baked into its description, so both quantified machines receive it on
  their tape: the evaluation machine `T` through the self-delimiting
  `evalInput` encoding described below, and an adversary `A` as the unary
  encoding of `n` — `n` many `true`s in cells 0, …, n−1 (`unaryInput`). The
  unary input occupies the cells that double as the query register, so a
  machine that queries without preparation asks about the all-ones point;
  an adversary that wants a different first query moves its input to higher
  cells first, at quadratic cost (Θ(n²) head travel on this one-way single
  tape; still polynomial), so the convention does not restrict the
  adversary class.

* Worst case. `A` is required to halt within the step bound on every oracle
  it can possibly face in the two experiments of the definition. For the
  PRP experiments those oracles are exactly the permutations of {0,1}^n
  (each section of the family is a bijection by the first clause of `main`,
  and the second experiment uses a permutation), so the worst case ranges
  over all permutations.

* Evaluation. `T` is an oracle machine that is required to halt with the
  correct value for every oracle; since the oracle is arbitrary, its
  answers cannot influence the accepted output, so this is exactly
  ordinary oracle-free computation. Its input is the self-delimiting
  encoding of n in unary, a separator, k in unary, a separator, then the
  n bits of y and the k bits of x (`evalInput`); the output φ(x, y) is read
  from the first n tape cells at halting. The time bound is `n ^ f` for a
  single exponent `f`, and the SAME `T` must meet it at every block size
  `n ≥ N₀`.

* Model robustness. The truth of `main` is invariant under replacing the
  machine model by any other standard one (multi-tape, two-way tape, larger
  alphabet, several query tapes): any two such models simulate each other
  with polynomial overhead, C is universally quantified, and hardness is
  required only eventually in n, so a polynomial loss in simulation time is
  absorbed by passing from C to C + 1 and re-choosing N. Hence the
  particular model chosen here is not load-bearing.

* Probabilities are uniform counting measures, written as finite sums
  divided by the cardinality of the sampled space (keys, permutations
  respectively).

* Polynomial key length. `key n ≤ n ^ d` eventually. This is gowers's own
  clarification in the comments (in his hedged words, "at most a polynomial
  function of n (or perhaps a very slightly superpolynomial function)";
  `main` takes the polynomial option). Without it the question is trivial (Ryan
  O'Donnell's comment on the source): with k ≈ log((2^n)!) ≈ n·2^n the
  family can enumerate all permutations and is perfectly
  indistinguishable. The degree d is part of the witness; k may exceed n,
  as the source allows.

* Asymptotic form. All requirements are imposed only for all sufficiently
  large n. The source defines hardness for a single φ at fixed k and n, so
  the question about hardness 2^(C·n) is necessarily read as one about
  families whose block size grows, as in the Luby–Rackoff theorem the
  source recalls. The eventual form is also partly forced for the
  construction: the exponent `f` is forced to satisfy `f ≥ 1` — with `f = 0`
  every block size is allotted `n ^ 0 = 1` step, and a halting step writes
  nothing, so `T` would have to output the all-`true` prefix of its input
  tape as `φ x y` for every key, contradicting bijectivity at `n ≥ 2` —
  and then at n = 0 the evaluation clause allots `0 ^ f = 0` steps (note
  Lean has `0 ^ 0 = 1`: it is `f ≥ 1`, not n = 0 alone, that makes the
  allotment zero), in which `T` cannot halt at all.

## Degenerate-parameter sweep

* Fixed-n degeneracy. Every clause binds at all sufficiently large n (the
  construction clauses at all n ≥ N₀, each hardness instance at all
  n ≥ N(C, A)), so no witness can satisfy `main` by mattering at a single
  block size, and the statement is genuinely asymptotic.

* Constant-family instantiation. The trivial uniformly computable families
  fail hardness: take the family that ignores its key and computes the
  identity (uniformly, in quadratic time — Θ(n²) head travel on the single
  tape; polynomial is all the clause needs). The uniform adversary that clears
  its query register, queries the all-zeros point and outputs 1 iff the
  answer is all-zeros has Pr = 1 under the family and Pr = 2^−n under a
  random permutation, an advantage of 1 − 2^−n > 2^(−C·n) at every large n.
  So "any bijective uniformly computable family" does not witness `main`;
  the hardness clause has teeth.

* Short keys. Key length must be superlinear, or the statement is
  falsified: the uniform adversary that enumerates key candidates up to
  its budget and tests each candidate section (computable via the public
  `T`) for consistency with a few oracle points has advantage close to 1 —
  the true key is always consistent, while a random permutation agrees
  with any fixed section at t points with probability at most 2^(−n·t).
  A 2^(C·n)-step budget covers candidate keys of length up to about C·n,
  so a family with key n ≤ (C − 1)·n for infinitely many large n is broken
  at level C. Key length n^d with d ≥ 2 evades this attack at every
  constant level, since enumerating 2^(n^d) candidate keys costs more
  than 2^(C·n) steps for every fixed C. In particular k = 0 (a single key)
  is a genuine, falsifiable condition, not a vacuity.

* Hardwired truth tables (the vacuity this redesign closes). Suppose the
  family were chosen at random independently at each n and the machines
  quantified per instance. Then per-instance evaluation machines could
  depend on the n-th member through their descriptions, and per-instance
  adversaries could likewise encode n-specific information about the
  public family; both sides of the efficiency and hardness clauses could
  be satisfied by unstructured objects with no explicit content. Under the
  present definitions this witness is impossible: one finite machine `T`
  computes every section at every n ≥ N₀, so the family is compressible —
  and the independently chosen family is computed by no single finite
  program, almost surely — while every adversary is a single finite
  program with no room for per-n advice.

* Trivial truth via enumerating all permutations: excluded by
  `key n ≤ n ^ d` at every n ≥ N₀ (Ryan O'Donnell's comment, above). The
  family then realizes at most 2^(n^d) of the (2^n)! permutations, so for
  large n the two sampled distributions are genuinely different; the
  content of `main` is that they are nevertheless computationally
  indistinguishable for uniform adversaries.

* Runtime–advantage interaction. The hardness clause is an implication: a
  machine exceeding 2^(C·n) steps at a block size n is unconstrained there,
  faithfully to hardness at least m constraining only ≤ m-step algorithms.
  A uniform machine running 2^(n²) steps escapes every constant level C —
  as it should, since the hardness levels are exactly the
  constant-exponent exponentials. The clause is never vacuous through an
  empty adversary class: the machine that halts immediately meets every
  time bound, and every polynomial-time uniform machine meets the bound at
  every level, so `main` demands of it advantage at most 2^(−C·n) for
  every C — super-exponentially small.

* Degenerate block sizes. n = 0 enters only through the hardness clause,
  at N = 0: N₀ = 0 is impossible, since the evaluation clause at n = 0
  allots 0 ^ f = 0 steps (with `f ≥ 1`, per "Asymptotic form" above), so
  every witness has N₀ ≥ 1. At n = 0, {0,1}^0 is a singleton, keys and
  permutations are singletons, the two experiments coincide and the bound
  |0 − 0| ≤ 1 holds.
  Below N₀ the key length is unconstrained, so a witness may use very long
  keys at finitely many small block sizes — for instance to make the two
  experiments coincide exactly there; the statement deliberately carries
  no content at small block sizes. m = 1 (C·n = 0) gives the trivial bound
  |Δ| ≤ 1; satisfiable, not false.

* Not known false. No construction is PROVEN to achieve hardness 2^(C·n)
  for every C (Luby–Rackoff yields about 2^(n/2), and the Feistel-type
  results of Patarin reach 2^(n(1−ε)) < 2^(C·n) for large C); the
  author's final in-thread report of a construction (quoted above) was
  never detailed or verified, so it settles nothing here. No uniform
  attack is known to break every uniformly computable family with
  superlinear key length. The statement is open AS FORMALIZED: `main` is
  proven nowhere in this file, and no construction satisfying it is
  known.
-/

namespace OMA.S_mo_134060

/-- One action of an oracle machine in a single step. -/
inductive Act where
  /-- Write `w` into the cell under the head, move one cell in direction `d`,
  go to state `l'`. -/
  | internal (w : Bool) (d : Turing.Dir) (l' : ℕ)
  /-- One atomic oracle step: the query `y` stored in cells `0, …, n-1` is
  answered by replacing those `n` cells with the bits of `π y`; go to state
  `l'`. Costs one step, per the source. -/
  | query (l' : ℕ)
  /-- Halt and output the bit `b`. -/
  | halt (b : Bool)

/-- The instruction type a machine's program is built from: `Act` itself.
An `Act` is already finite data — a tag with at most two booleans, one
direction and one natural number — so it serves directly as the finite
instruction set; what makes a machine finite is that its program is a LIST
of instructions rather than a raw transition function. -/
abbrev MInstr := Act

/-- Decode the transition function of a machine from its program: from
state `l`, reading symbol `b`, execute the instruction stored at index
`2 * l + b` of the code — two consecutive slots per state, one for each
symbol read, which is where read-dependent branching comes from — and a
slot at or past the end of the code decodes to a halt (with output
`false`). Every finite state/symbol transition table is realizable by
some code, so decoding from a list costs no computational power. -/
def stepOf (code : List MInstr) (l : ℕ) (b : Bool) : Act :=
  match code.drop (2 * l + cond b 1 0) with
  | i :: _ => i
  | [] => Act.halt false

/-- A deterministic oracle machine: an initial state and a FINITE program. The transition function is not a field; it is
decoded from `code` by `stepOf`. A machine is therefore one natural number
plus a finite list of finite instructions: there are only countably many
machines, each with a single finite description, so neither the evaluation
machine `T` nor an adversary `A` can carry an infinite hardwired table of
answers in its step function. -/
structure Machine where
  /-- The initial state. -/
  init : ℕ
  /-- The program: a finite list of instructions, decoded by `stepOf`
  (two slots per state; a slot at or past the end halts). -/
  code : List MInstr

/-- A machine configuration: state, head position, tape. The tape is
one-way infinite over `{0,1}`, with `false` as the blank symbol. -/
structure Cfg where
  /-- Current state. -/
  l : ℕ
  /-- Head position. -/
  head : ℕ
  /-- Tape contents. -/
  tape : ℕ → Bool

/-- The state of a run: still running, or halted with an output bit and the
final configuration. -/
inductive Res where
  | running (c : Cfg)
  | halted (b : Bool) (c : Cfg)

/-- The initial configuration of the machine `M` on the input tape `s`:
head at cell 0, initial state. -/
def startOn (M : Machine) (s : ℕ → Bool) : Res :=
  Res.running ⟨M.init, 0, s⟩

/-- The unary input convention shared by the uniform machines: the block
size `n` is given as `n` many `true`s in cells `0, …, n-1` (and `false`
beyond). -/
def unaryInput (n : ℕ) : ℕ → Bool :=
  fun j => j < n

/-- Move the head one cell; moving left from cell 0 stays at cell 0. -/
def moveHead (d : Turing.Dir) (h : ℕ) : ℕ :=
  match d with
  | Turing.Dir.left => h - 1
  | Turing.Dir.right => h + 1

/-- One step of the machine `M` interacting with the oracle `π` (an
arbitrary function on `{0,1}^n`). Halting is absorbing. -/
def stepOnce (n : ℕ) (π : (Fin n → Bool) → (Fin n → Bool)) (M : Machine) : Res → Res
  | Res.running c =>
    match stepOf M.code c.l (c.tape c.head) with
    | Act.internal w d l' =>
      Res.running ⟨l', moveHead d c.head, fun j => if j = c.head then w else c.tape j⟩
    | Act.query l' =>
      Res.running ⟨l', c.head,
        fun j => if h : j < n then π (fun i => c.tape i) ⟨j, h⟩ else c.tape j⟩
    | Act.halt b => Res.halted b c
  | Res.halted b c => Res.halted b c

/-- The bit output by `A` within `m` steps on oracle `π` when started on the
input tape `s`; `false` if `A` has not halted by then. For the time-bounded
machines quantified over below the default never occurs. -/
def outputOn (n m : ℕ) (π : (Fin n → Bool) → (Fin n → Bool)) (A : Machine)
    (s : ℕ → Bool) : Bool :=
  match (stepOnce n π A)^[m] (startOn A s) with
  | Res.halted b _ => b
  | Res.running _ => false

/-- The uniform machine `A` halts within `m` steps on every permutation
oracle of `{0,1}^n` when started on the unary input `n`: the source takes at
most `m` steps in the worst case, and the oracles arising in the two
experiments of the PRP game are exactly the permutations of `{0,1}^n` (each
section of the family is a bijection, and the second experiment uses a
permutation). -/
def HaltsOnPerms (n m : ℕ) (A : Machine) : Prop :=
  ∀ π : Equiv.Perm (Fin n → Bool), ∃ b : Bool, ∃ c : Cfg,
    (stepOnce n (⇑π) A)^[m] (startOn A (unaryInput n)) = Res.halted b c

/-- Probability that `A`, started on the unary input `n`, outputs 1 within
`m` steps when the oracle is `φ x` and the key `x` is uniform random in
`{0,1}^k`. -/
noncomputable def probKey (k n m : ℕ)
    (φ : (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)) (A : Machine) : ℝ :=
  (∑ x : Fin k → Bool, if outputOn n m (φ x) A (unaryInput n) then (1 : ℝ) else 0) /
    (Fintype.card (Fin k → Bool) : ℝ)

/-- Probability that `A`, started on the unary input `n`, outputs 1 within
`m` steps when the oracle is a uniformly random permutation of `{0,1}^n`. -/
noncomputable def probPerm (n m : ℕ) (A : Machine) : ℝ :=
  (∑ π : Equiv.Perm (Fin n → Bool),
      if outputOn n m (⇑π) A (unaryInput n) then (1 : ℝ) else 0) /
    (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ)

/-- The input tape for the computation of `φ x y`: unary `n`, a `false`,
unary `k`, a `false`, then the `n` bits of `y`, then the `k` bits of `x`,
`false` beyond. Self-delimiting, so the single evaluation machine `T` can
recover `n`, `k`, `y` and `x` for all `n` uniformly. -/
def evalInput (k n : ℕ) (x : Fin k → Bool) (y : Fin n → Bool) : ℕ → Bool :=
  fun j =>
    if j < n then true
    else if j = n then false
    else if j < n + 1 + k then true
    else if j = n + 1 + k then false
    else if h : n + 2 + k ≤ j ∧ j < n + 2 + k + n then y ⟨j - (n + 2 + k), by omega⟩
    else if h : n + 2 + k + n ≤ j ∧ j < n + 2 + k + n + k then
      x ⟨j - (n + 2 + k + n), by omega⟩
    else false

/-- The single machine `T` computes the keyed family `φ` (key length `k`)
within `t` steps in the ordinary, oracle-free sense: on the encoded input
`x, y` it halts within `t` steps with `φ x y` in the first `n` tape cells.
The requirement is stated for every oracle `π`; since `π` is arbitrary, its
answers cannot influence the accepted output, so this is exactly oracle-free
computation. In `main` the SAME `T` must satisfy this at every block size:
that single-machine requirement is the uniformity of the construction. -/
def ComputesInTime (k n t : ℕ)
    (φ : (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)) (M : Machine) : Prop :=
  ∀ x : Fin k → Bool, ∀ y : Fin n → Bool,
    ∀ π : (Fin n → Bool) → (Fin n → Bool),
    ∃ b : Bool, ∃ c : Cfg,
      (stepOnce n π M)^[t] (Res.running ⟨M.init, 0, evalInput k n x y⟩) = Res.halted b c ∧
      ∀ i : Fin n, c.tape i = φ x y i

/-- Hardness of the family `φ` (key length `k`) at block size `n` against
the single uniform adversary `A` at level `m`, per the source's definition
of hardness at least `m`: if `A`, started on the unary input `n`, halts
within `m` steps on every permutation oracle, then its distinguishing
advantage between a uniform random key's section and a uniformly random
permutation is at most `m⁻¹`. -/
def HardPRPAt (k n m : ℕ)
    (φ : (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)) (A : Machine) : Prop :=
  HaltsOnPerms n m A →
    |probKey k n m φ A - probPerm n m A| ≤ (m : ℝ)⁻¹

/-- The source question, in pure existential form: there is a single
pseudorandom permutation family (each section a bijection) with polynomial
key length, computed by ONE machine uniformly at every sufficiently large
block size, whose hardness is 2^(C·n) for EVERY constant C ≥ 1 against
uniform adversaries — every machine that halts within 2^(C·n) steps on every
permutation oracle has distinguishing advantage at most 2^(−C·n). All
requirements are asymptotic in n. -/
theorem main :
    ∃ d : ℕ, ∃ key : ℕ → ℕ,
    ∃ φ : ∀ n : ℕ, (Fin (key n) → Bool) → (Fin n → Bool) → (Fin n → Bool),
    ∃ f : ℕ, ∃ T : Machine, ∃ N₀ : ℕ,
      (∀ n : ℕ, ∀ x : Fin (key n) → Bool, Function.Bijective (φ n x)) ∧
      (∀ n : ℕ, N₀ ≤ n →
        key n ≤ n ^ d ∧ ComputesInTime (key n) n (n ^ f) (φ n) T) ∧
      (∀ C : ℕ, 1 ≤ C → ∀ A : Machine, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        HardPRPAt (key n) n (2 ^ (C * n)) (φ n) A) := by
  sorry

end OMA.S_mo_134060
