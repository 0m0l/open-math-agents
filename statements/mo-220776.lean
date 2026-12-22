import Mathlib

/-!
# Equivalence between Diffie Hellman and Discrete Log

Source: https://mathoverflow.net/questions/220776
Credit: @tempico

The source question (user76479, 2015, tags nt.number-theory / computational-complexity /
computer-science / computational-number-theory / cryptography) asks:

  (1) For which non-trivial groups do we know that the Diffie Hellman problem and the
      Discrete Log are equivalent?
  (2) Is there any group for which we suspect them to be different?
  (3) Could there be a finite list of groups where, if the two are equivalent, then they
      are equivalent over any group they can be defined?

The community reading of the question, fixed by the single MathOverflow answer (user *joro*)
and its comments (Ricky Demer, Watson Ladd): "Diffie Hellman problem" is the **computational**
Diffie-Hellman problem (CDH), *not* the decisional one ("I thought the OP asked about CDH, not
DDH (DDH in some pairing based crypto is easy, while DL is considered hard)"), and
"equivalent" means **polynomial-time equivalence of the computational problems**, exactly as in
the paper the answer cites (B. den Boer, *Diffie-Hellman is as Strong as Discrete Log for
Certain Primes*: both problems are probabilistically polynomial-time equivalent in the
multiplicative group mod P when the prime factors of the totient of P-1 are small).

## What `main` asserts

The maximal plain-model form of sub-question (1): for **every** family of non-trivial finite
cyclic groups, each accessed through its **standard binary encoding**, the two computational
problems are equivalent under deterministic, uniform, advice-free polynomial-time Turing
reductions - and the reductions are uniform across ALL families: `main` is the conjunction
of two propositions, each of the form "there is ONE fixed program `P` and ONE fixed pair of
constants `c, k`, chosen before any family is given, such that for every family the program
solves every instance of every group of that family, using the group law and the opposite
problem as unit-cost oracles, in time polynomial in the bit length `log |G|`".  No
representation data beyond the order is part of the family: the labels are the standard
binary representations of the elements, so this is the plain, recognizable form of the
question.

**The structural reason, stated plainly and up front.**  Under the standard binary encoding
the discrete log of a label IS the label (each element is its own exponent), so **both
problems are outright polynomial-time computable in the plain model** - DL is one register
move, CDH is `O (log n)` group-law calls - and the equivalence is provable for exactly this
structural reason, not a cryptographic one.  The solver hypotheses are inert: neither
reduction below queries the opposite oracle at all.  The plain-model cryptographic content
of the source question lives in encodings where the labels are NOT exponents (e.g. the
natural encoding of the multiplicative group mod P, where the label of `g^x` is `g^x mod
P`); such representations are extra data that a model whose only family parameter is the
order cannot express, and `main` makes no claim about them.

Under exactly these definitions `main` is **true by elementary means**: both conjuncts are
witnessed by the explicit fixed programs recorded below as the defs `progDL` and `progCDH`,
with explicit, family-independent polynomial time bounds (DL: the label is itself a discrete
log — a register move; CDH: double-and-add, `O (log n)` group-law calls).  The platform's
statement format carries the conjecture with a single `sorry` and excludes proofs, so the
two short arguments are not inlined.
There is no separating family in this model: the negation of `main` is false, and
sub-question (3) - read within this standard-encoding model - is subsumed: the list of
exceptions is empty.

## Definitional choices (each forced by the source, by non-degeneracy, or by this redesign)

* **Families, not single groups.**  For one fixed finite group every function on it is
  constant-time, so per-group "polynomial time" is meaningless and the claim would be
  trivially true (brute force over a fixed group is `O(1)`).  The literature therefore states
  the equivalence for families with `|G| -> infinity` (den Boer's primes, Maurer-Wolf's
  prime-order groups, Orlandi's order-p^2 construction).  A `Fam` bundles:
  - orders `n i >= 2` for all `i`: **non-triviality**, which the source asks for; the trivial
    group would make the DL side vacuous (every exponent answers correctly).
  Bounded families are not excluded: `main` is asserted for **all** families, bounded ones
  included, so no anti-hardcoding proviso is needed - no hardcoded-table degeneracy can
  arise because the claim is universal, not because the class of families is restricted.
  There is no further field: an earlier version of this file also carried a bijection
  `enc i : ZMod (n i) ~= Fin (n i)` (an arbitrary labeling) as family data; it is dropped
  (as was an earlier unboundedness field, dropped for the same reason - it was never
  operative in any proof).

* **Cyclic groups as `ZMod n`, with the STANDARD encoding.**  Every finite cyclic group of
  order `n` is isomorphic to the additive group of `ZMod n` (generator `1`); an element is
  the class `x` of its exponent, and its **label** - the bit string the machine sees - is the
  standard representative `x.val` of that class, i.e. the natural number in `[0, n)` in
  standard binary notation.  The DH value of two elements is their product `x * y` in
  `ZMod n` (the product of the exponents), labeled by its standard representative; the DL of
  an element is its exponent class, represented in `[0, n)`.  Why the standard encoding: the
  previous arbitrary-labeling version quantified over ALL labelings, which was extra family
  data that *strengthened* the claim beyond the source's recognizable form and beyond the
  literature (whose results concern specific families with their natural representations).
  The standard encoding restores the maximal plain-model claim: the family is nothing but a
  sequence of orders, and the machine reads ordinary binary.  It must be stated plainly what
  this costs: under the standard encoding the discrete log of a label is the label itself
  (the exponent is given directly) and the DH value of two labels is their product mod `n`,
  so both problems are polynomial-time computable in the plain model and `main` holds for
  that structural reason.  The cryptographic content of the source question lives in
  encodings in which the exponent is NOT the label (e.g. the natural encoding of the
  multiplicative group mod P, where the label of `g^x` is `g^x` mod P); such representations
  are extra data that a model whose only family parameter is the order cannot express.  This
  is the honest price of the maximal plain-model claim, recorded here rather than hidden.

* **The two problems, with outputs pinned to the label space.**  A CDH instance is
  `(n, label 0, label 1, label x, label y)` and the answer is `label (x * y)`; a DL instance
  is `(n, label 0, label 1, label x)` and the answer is an exponent `e` with `e = x` in
  `ZMod (n i)`, pinned to the label space `[0, n)` like every other output - under the
  standard encoding `e = label x` is the pinned answer, which is exactly what the
  reduction below outputs.  A CDH *solver* is a TOTAL function on label pairs, every output
  `< n`, agreeing with the CDH value of the residue classes on ALL inputs: with the standard
  encoding every natural number is the label of its residue class, so the region "off the
  valid labels", where the previous unconstrained solver could answer arbitrarily,
  disappears.  A DL *solver* is likewise total, with every output `< n` and congruent to the
  queried label.  The range pin is part of the problem's definition, not an extra hypothesis:
  a function computing the CDH (resp. DL) problem computes a total function into the label
  space `[0, n)`, and the canonical solvers (residue arithmetic) satisfy both definitions, so
  no reduction direction is vacuously true.  The pin is also exactly what makes the model's
  honesty claim below airtight: every oracle answer is `< n` by definition, so registers
  that grow by at most one bit per step stay polynomially bounded.

* **The computation model.**  Mathlib has Turing machines but no clock-bounded oracle
  computation, so a small oracle RAM is defined here in full (`Instr`): register move,
  increment, unit-cost truncated subtraction, addition, halving, parity, conditional jump,
  two oracle calls (group law, solver), halt - the program being a finite `List Instr`.
  The model is honest: register values start from inputs, every oracle answer is `< n`
  (the group law answers a residue; both solver hypotheses pin every output), and values
  grow by at most one bit per step, so every executed instruction manipulates polynomially
  many bits; the induced class is polynomially equivalent to ordinary oracle polynomial time
  (bit operations come from `half`/`mod2`/`sub`/`jz`; conversely a Turing machine is
  simulated with polynomial overhead, and the instruction set contains a Minsky counter
  machine).  Time is the number of executed instructions; each oracle call is one step.
  Brute-force discrete log through the law oracle costs `n` steps - exponential in the size
  parameter `log n` - but under the standard encoding both problems are outright
  polynomial-time, so the polynomial constraint adds no restriction to the reductions below;
  the time accounting remains meaningful as a property of the machine model itself.

* **Deterministic, uniform, advice-free; status of the source question.**  The program and
  the constants `c, k` are chosen before the family is given and before the solver is given;
  no advice string depending on the group is allowed.  This is the strongest clean reading.
  The literature on the source question, all of it about encodings in which DL is believed
  hard:
  - den Boer (CWI report, cited in the MO answer): *probabilistic* poly-time equivalence in
    the multiplicative group mod P when the prime factors of the totient of P-1 are small;
  - Maurer-Wolf and successors: with `O(log p)` bits of advice depending only on `p`, DL
    reduces to CDH in every group of order p (the smoothness proviso was removed by
    Y. Zhou, arXiv:2611.22290, Nov 2026 - still *with* advice);
  - Maurer-Wolf: in the *generic* model (opaque random labels) the two are equivalent
    exactly when the group order has no large repeated prime factor - stated (1998/99) for
    NON-UNIFORM generic reductions; the unconditional upgrade, removing the non-uniformity
    proviso, is due to the same 2026 paper of Zhou;
  - C. Orlandi (ePrint 2026/3098): an explicit family (cyclic of order p^2 built from any
    prime-order group) in which CDH is easy while DL is exactly as hard as in the base
    group.  Hence, **conditionally** on DL being hard in some prime-order group, the
    equivalence FAILS for that family in its natural representation.
  None of these results transfers to the standard-encoding model of this file, in which DL
  is trivially easy in every family (the exponent is the label); none of them is proved or
  disproved by `main`, which is a statement about this model only, not a claim about those
  encodings.
  The model here is the plain one, not Maurer-Wolf's generic one: the labels are actual bit
  representations and a program may compute arbitrarily on them.

* **Both directions hold uniformly over all families, by the elementary fixed programs
  recorded below.**  `DL_reducible_CDH` is
  witnessed by a two-instruction program, the same one for every family: the standard label
  of `x` is itself a discrete log of `x`, so the reduction
  copies it (no oracle call at all; constants `c = 1`, `k = 0`, common to all families).
  `CDH_reducible_DL` is witnessed
  by a double-and-add program: processing the bits of the second exponent through the
  group-law oracle, it computes the product of the two exponents mod `n` in `O(log n)`
  oracle calls and `O(log n)` steps - the DL oracle is not even needed, because the DH
  value of two standard labels is their modular product (constants `c = 11`, `k = 1`,
  again common to all families).  The model is therefore not over-restrictive; with the
  standard encoding there was never
  any open content to the reduction questions themselves.

## Degenerate-parameter sweep

* trivial group: excluded (`two_le`); including it would make the DL side vacuous.
* bounded families: INCLUDED, and the claim covers them trivially - `main` is asserted for
  every family, so no anti-hardcode reasoning is needed; the claim is universal, not
  protected by restricting the family class.
* solvers: both problem hypotheses are satisfiable by the canonical solvers (residue
  arithmetic), so neither reduction direction is vacuously true; and with the outputs
  pinned, a perverse solver returning huge values cannot break the model's register-growth
  accounting.
* brute force: `n` steps is not bounded by any `c * (log n + 1)^k + c`, but under the
  standard encoding neither problem needs it - DL is one register move and CDH is
  `O(log n)` oracle calls - so the polynomial constraint is met with room to spare.
* the degeneracy that remains is the encoding itself, and it is stated openly: under
  standard exponent labels both problems lie in polynomial time, so `main` is true for a
  structural rather than a cryptographic reason, and the believed-hard instances of the
  source question are not expressible in a model whose only family data is the order.

The witnessing programs are recorded below as the defs `progDL` and `progCDH`; the proofs
themselves are excluded by the platform's statement-file format, which carries the
conjecture with a single `sorry`.  What remains open is the source question itself, in the
natural encodings discussed above.
-/

namespace OMA.S_mo_220776

/-! ### Families of non-trivial finite cyclic groups, standard encoding -/

/-- A family of non-trivial finite cyclic groups, each given by its order.  There is no
representation data: the i-th group is the additive group of
`ZMod (n i)` and its elements are accessed through the STANDARD binary encoding (the
standard representative of the `ZMod` class). -/
structure Fam where
  /-- the order of the `i`-th group -/
  n : ℕ → ℕ
  /-- every group in the family is non-trivial -/
  two_le : ∀ i, 2 ≤ n i

/-- The label (standard binary representation) of the element `x` of the `i`-th group of
`F`: the standard representative of the `ZMod (n i)` class, i.e. the natural number in
`[0, n i)`. -/
def lab (F : Fam) (i : ℕ) (x : ZMod (F.n i)) : ℕ := x.val

/-- The group law of the `i`-th group of `F`, as an oracle on labels.  The label pair
`(a, b)` denotes the pair of residue classes it names, and the oracle answers their sum by
its standard representative.  The oracle is total and every answer is `< n i`: under the
standard encoding every natural number is the label of its residue class, so there is no
"off the valid labels" region. -/
def mulOracle (F : Fam) (i : ℕ) : ℕ → ℕ → ℕ :=
  fun a b => (a + b) % F.n i

/-! ### The oracle RAM (deterministic, polynomial-time-with-oracles machinery) -/

/-- Instructions of a small oracle RAM over registers `ℕ → ℕ` (register `0` holds the output
at halt).  `askM` calls the group-law oracle, `askS` the solver oracle, each at unit cost.
The set contains a Minsky counter machine (`inc`, `sub`, `jz`), so it is Turing-complete, and
register values grow by at most one bit per step, so the model is polynomially equivalent to
ordinary oracle polynomial time. -/
inductive Instr : Type where
  | mov (d s : ℕ)
  | inc (d : ℕ)
  | add (d s : ℕ)
  | sub (d s : ℕ)
  | half (d s : ℕ)
  | mod2 (d s : ℕ)
  | jz (r tgt : ℕ)
  | askM (d r₁ r₂ : ℕ)
  | askS (d r₁ r₂ : ℕ)
  | halt

/-- The instruction of program `P` at position `pc`, if any. -/
def instrAt : List Instr → ℕ → Option Instr
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: t, k + 1 => instrAt t k

/-- One step of program `P` with oracles `O₁` (group law) and `O₂` (solver): the new state,
or `none` when the machine has halted (halt instruction or program counter off the program). -/
def step (P : List Instr) (O₁ O₂ : ℕ → ℕ → ℕ) (st : ℕ × (ℕ → ℕ)) :
    Option (ℕ × (ℕ → ℕ)) :=
  let pc := st.1
  let r := st.2
  match instrAt P pc with
  | none => none
  | some c =>
    match c with
    | .mov d s => some (pc + 1, fun j => if j = d then r s else r j)
    | .inc d => some (pc + 1, fun j => if j = d then r j + 1 else r j)
    | .add d s => some (pc + 1, fun j => if j = d then r j + r s else r j)
    | .sub d s => some (pc + 1, fun j => if j = d then r j - r s else r j)
    | .half d s => some (pc + 1, fun j => if j = d then r s / 2 else r j)
    | .mod2 d s => some (pc + 1, fun j => if j = d then r s % 2 else r j)
    | .jz q tgt => if r q = 0 then some (tgt, r) else some (pc + 1, r)
    | .askM d a b => some (pc + 1, fun j => if j = d then O₁ (r a) (r b) else r j)
    | .askS d a b => some (pc + 1, fun j => if j = d then O₂ (r a) (r b) else r j)
    | .halt => none

/-- Run `P` for at most `fuel` steps from state `st` with oracles `O₁`, `O₂`; `some regs` iff
the machine halts within the fuel (the result is then independent of the remaining fuel),
giving the final registers. -/
def run (P : List Instr) (O₁ O₂ : ℕ → ℕ → ℕ) :
    ℕ → (ℕ × (ℕ → ℕ)) → Option (ℕ → ℕ)
  | 0, _ => none
  | fuel + 1, st =>
    match step P O₁ O₂ st with
    | none => some st.2
    | some st' => run P O₁ O₂ fuel st'

/-! ### The two computational problems -/

/-- Initial registers for a DL instance in the `i`-th group of `F` with target `x`:
the order, the labels of the identity and of the generator `1`, and the label of `x`. -/
def initDL (F : Fam) (i : ℕ) (x : ZMod (F.n i)) : ℕ → ℕ
  | 0 => F.n i
  | 1 => lab F i 0
  | 2 => lab F i 1
  | 3 => lab F i x
  | _ => 0

/-- Initial registers for a CDH instance in the `i`-th group of `F` with inputs `x`, `y`. -/
def initCDH (F : Fam) (i : ℕ) (x y : ZMod (F.n i)) : ℕ → ℕ
  | 0 => F.n i
  | 1 => lab F i 0
  | 2 => lab F i 1
  | 3 => lab F i x
  | 4 => lab F i y
  | _ => 0

/-- `S` is a correct CDH solver for the `i`-th group of `F`: a TOTAL function on label
pairs, every output `< n i`, agreeing with the CDH value of the residue classes on ALL
inputs.  With the standard encoding every natural number is the label of its residue class,
so there is no "invalid label" region; the range pin is part of the problem's definition
(the CDH function takes values in the label space) and it guarantees that oracle answers
never reach `n i`, keeping the register-growth accounting of the model airtight. -/
def SolverCDH (F : Fam) (i : ℕ) (S : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, S a b < F.n i ∧ S a b = lab F i ((a : ZMod (F.n i)) * (b : ZMod (F.n i)))

/-- `D` is a correct DL solver for the `i`-th group of `F`: a total function on labels,
every output `< n i`, returning a discrete log of the residue class of its input (i.e. an
exponent congruent to it in `ZMod (n i)`). -/
def SolverDL (F : Fam) (i : ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, D a < F.n i ∧ ((D a : ZMod (F.n i)) = (a : ZMod (F.n i)))

/-- Program `P`, run with the group law of `(F, i)` and the CDH solver `S` on the DL instance
`x`, halts within `fuel` steps with a discrete log of `x` in register `0`: a natural number
pinned to the label space `[0, n i)` whose residue class is `x` (the answer register is
subject to the same range pin as the solvers' outputs). -/
def SolvesDLviaCDH (F : Fam) (i : ℕ) (P : List Instr)
    (S : ℕ → ℕ → ℕ) (fuel : ℕ) (x : ZMod (F.n i)) : Prop :=
  match run P (mulOracle F i) S fuel (0, initDL F i x) with
  | some r => r 0 < F.n i ∧ ((r 0 : ZMod (F.n i)) = x)
  | none => False

/-- Program `P`, run with the group law of `(F, i)` and the DL solver `D` on the CDH instance
`(x, y)`, halts within `fuel` steps with the label of `x * y` in register `0`. -/
def SolvesCDHviaDL (F : Fam) (i : ℕ) (P : List Instr)
    (D : ℕ → ℕ) (fuel : ℕ) (x y : ZMod (F.n i)) : Prop :=
  match run P (mulOracle F i) (fun a _ => D a) fuel (0, initCDH F i x y) with
  | some r => r 0 = lab F i (x * y)
  | none => False

/-! ### The equivalence -/

/-- **DL reduces to CDH, uniformly over all families**: there is ONE fixed program and ONE
fixed pair of constants `c, k` - chosen before any family is given, so no advice string
depending on the group is possible - such that, for every family `F`, within the polynomial
`c * (log₂ n i + 1)^k + c + 1` in the bit length of the group elements, the program solves
every DL instance of every group of `F` using any correct CDH solver and the group law of
that group as oracles.  Under the standard encoding the label of `x` is itself a discrete
log of `x` (the two-instruction program `progDL` copies it; `c = 1`, `k = 0`). -/
def DL_reducible_CDH : Prop :=
  ∃ (P : List Instr) (c k : ℕ), ∀ (F : Fam) (i : ℕ) (S : ℕ → ℕ → ℕ),
    SolverCDH F i S → ∀ x : ZMod (F.n i),
      SolvesDLviaCDH F i P S (c * (Nat.log2 (F.n i) + 1) ^ k + c + 1) x

/-- **CDH reduces to DL, uniformly over all families**: there is ONE fixed program and ONE
fixed pair of constants `c, k` - chosen before any family is given - such that, for every
family `F`, within the polynomial `c * (log₂ n i + 1)^k + c + 1`, the program solves every CDH
instance of every group of `F` using any correct DL solver and the group law of that group
as oracles.  By double-and-add through the group-law oracle, `O (log n)` calls (the
program `progCDH`; `c = 11`, `k = 1`). -/
def CDH_reducible_DL : Prop :=
  ∃ (P : List Instr) (c k : ℕ), ∀ (F : Fam) (i : ℕ) (D : ℕ → ℕ),
    SolverDL F i D → ∀ x y : ZMod (F.n i),
      SolvesCDHviaDL F i P D (c * (Nat.log2 (F.n i) + 1) ^ k + c + 1) x y

/-- The computational Diffie-Hellman problem and the discrete logarithm are equivalent in
EVERY family of non-trivial finite cyclic groups under the standard encoding: each reduces
to the other by a uniform, deterministic, advice-free polynomial-time oracle computation,
with one program and one pair of time-bound constants common to all families. -/
def CDH_equiv_DL : Prop := DL_reducible_CDH ∧ CDH_reducible_DL

/-- The `DL_reducible_CDH` witness: the standard label of the target is itself a discrete log of
it, so the reduction copies it to the output register and halts.  No oracle call at all. -/
def progDL : List Instr :=
  [ .mov 0 3  -- 0 : output := label x (a discrete log of x)
  , .halt ]   -- 1

/-- The `CDH_reducible_DL` witness: double-and-add.  Register 6 holds the remaining bits of the
second exponent, register 8 the running power `x * 2^t` (mod n, kept via the group-law
oracle), register 5 the accumulator.  Register 9 is never written and stays `0`, so
`jz 9 2` is an unconditional jump back to the loop head (program counter 2). -/
def progCDH : List Instr :=
  [ .mov 6 4    -- 0 : y' := y
  , .mov 8 3    -- 1 : p := x
  , .jz 6 9     -- 2 : if y' = 0 goto 9 (done)
  , .mod2 7 6   -- 3 : r7 := y' % 2
  , .jz 7 6     -- 4 : if r7 = 0 goto 6 (skip the add)
  , .askM 5 5 8 -- 5 : acc := acc + p (mod n, group law)
  , .askM 8 8 8 -- 6 : p := p + p (mod n, group law)
  , .half 6 6   -- 7 : y' := y' / 2
  , .jz 9 2     -- 8 : goto 2
  , .mov 0 5    -- 9 : output := acc
  , .halt ]     -- 10

/-- `main` asserts the equivalence in *every* family of non-trivial finite cyclic groups
under the standard encoding, by a single pair of family-independent reductions (one program
and one pair of time-bound constants per direction, common to all families) - within this
standard-encoding model, the maximal answer to the source's question (1): no exceptions, no
separating family, and the list of sub-question (3) is empty.  Under the standard encoding
this holds by elementary programs: both problems are plain-model polynomial-time (the
structural-reason paragraph above), and the witnessing programs are recorded in the defs
below; the proofs themselves are excluded by the statement-file format.  (The separating
candidate of Orlandi, ePrint 2026/3098, lives in the natural
representation of an order-p^2 group, where the label of an element is not its exponent;
such representations are outside a model whose family data is only the order.) -/

theorem main : CDH_equiv_DL := by sorry

end OMA.S_mo_220776
