import Mathlib

/-!
# Kolmogorov complexity of points on a planar Brownian path

Source: https://mathoverflow.net/questions/474295 (seamus, 2024-07-02)
Credit: @tempico

The source's question, in full: "Given a 2 dimensional Brownian motion
path `B ⊂ ℝ²`, I am trying to show that for any oracle `A ⊂ ℕ`, there is
a point `x ∈ B` such that `liminf_{r→∞} K_r^A(x) / r = 2`, where
`K_r^A(x)` denotes the Kolmogorov complexity of `x` at precision `r`
(truncating the decimal expansion of `x` at `r` digits) given the
oracle `A`." The asker is *trying to show* the claim, so the pinned
polarity is the positive one: a typical planar Brownian path carries a
point of full oracle-relative effective dimension, for every oracle.
The source cites the Lutz–Lutz survey (arXiv 1912.00284) for the
framework.

What `main` pins, and the reading it takes:

* A "2 dimensional Brownian motion path" is the range of the two
  coordinate processes of a planar Brownian motion: two independent
  one-dimensional Brownian motions in the sense of Mathlib's
  `ProbabilityTheory.IsBrownianReal` (finite-dimensional laws equal to
  the projective family, almost-surely continuous paths), independent
  in the finite-dimensional sense (`IsPlanarBrownian` below). A point
  `x ∈ B` is, by definition of the path as the range, a value
  `(X₁ t ω, X₂ t ω)` for some time `t : ℝ≥0`; the existential is
  stated over the time, which is the same thing and keeps the path
  itself out of the statement.
* "Given a ... path" is read almost surely: the claim is about the
  random path (a claim for *every* continuous path is false — a line
  segment path only reaches points of effective dimension ≤ 1 — and
  the source's own framing "I am trying to show" is a statement about
  the random object). So the a.s. quantifier `∀ᵐ ω ∂P` comes first.
* The oracle `A ⊆ ℕ` is presented to the machine as the singleton
  oracle family containing its characteristic function
  (`oracleFamily` below) — the standard relativization of partial
  computability, via Mathlib's `RecursiveIn`. The point `x` is chosen
  after the oracle: `∀ A, ∃ t`.
* `K_r^A(x)`: the length of a shortest binary program for the
  `r`-truncation of `x` on an additively optimal oracle prefix machine
  (`ocomplexity` below). The machine model is the relativized version
  of the prefix machines of the merged statement `mo-314767`: partial
  machines recursive in the oracle with prefix-free halting domains,
  and additive optimality up to a constant that may depend on the
  machine simulated but not on the oracle or the program. The
  relativized invariance theorem makes `K` well-defined up to `O(1)`
  over optimal machines, and additive `O(1)` changes leave the liminf
  ratio untouched; this is why the statement quantifies over all
  optimal machines `U` and asserts the existence of one — the same
  shape as `mo-314767`.
* Precision: the source says "truncating the decimal expansion at `r`
  digits" and, in the same breath, expects the complexity at precision
  `r` to be "basically `2r`" for a planar point. Those two are
  compatible only under the bits convention of the survey the source
  cites: binary expansions, `r` bits per coordinate, complexity
  measured in bits, so a fully random planar point has `K_r ≈ 2r` and
  full effective dimension reads `liminf K_r / r = 2`. (Under decimal
  digits the same normalization would read `2 · log 10 / log 2`.) The
  truncation below takes, per coordinate, the `r` bits after the
  binary point of `x`, most significant first; the integer part of a
  fixed point costs only `O(1)` extra bits, and any computable
  reordering of the bits changes `K_r` by `O(1)` — neither affects
  the liminf.
-/

namespace OMA.S_mo_474295

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal

open Classical in
/-- The oracle as a machine sees it: a subset `A ⊆ ℕ` is the singleton
oracle family containing its characteristic function `n ↦ 1 if n ∈ A,
0 otherwise`, with which Mathlib's `RecursiveIn` relativizes partial
computability. (The classical decidability instance is the standard one
for an arbitrary subset of `ℕ`.) -/
noncomputable def oracleFamily (A : Set ℕ) : Set (ℕ →. ℕ) :=
  {fun n => Part.some (if n ∈ A then (1 : ℕ) else 0)}

/-- An **oracle prefix machine**: a functional `U` assigning to every
oracle `A` a partial machine on binary programs, uniformly recursive
in the oracle, each section `U A` having a prefix-free halting domain
(no halting program is a proper prefix of another). This is the
relativized form of the prefix machines of the merged statement
`mo-314767`: the prefix condition is what makes program lengths
self-delimiting, i.e. what makes prefix Kolmogorov complexity
subadditive and well-behaved for dimension. -/
def OraclePrefixMachine (U : Set ℕ → List Bool →. List Bool) : Prop :=
  ∀ A : Set ℕ, RecursiveIn (oracleFamily A) (U A) ∧
    ∀ p q : List Bool, (U A p).Dom → (U A q).Dom → p <+: q → p = q

/-- **Additive optimality**, relativized: `U` simulates every oracle
prefix machine `V` with an overhead in program length that is a
constant depending on `V` alone — not on the oracle, the program, or
the output. This is the relativized invariance theorem's hypothesis;
an additively optimal oracle prefix machine exists (the universal
oracle machine), which the first conjunct of `main` records. -/
def OracleOptimal (U : Set ℕ → List Bool →. List Bool) : Prop :=
  OraclePrefixMachine U ∧
    ∀ V, OraclePrefixMachine V → ∃ c : ℕ, ∀ (A : Set ℕ) (p x : List Bool),
      x ∈ V A p → ∃ q : List Bool, x ∈ U A q ∧ q.length ≤ p.length + c

/-- The **oracle prefix Kolmogorov complexity** of a binary word `s`
with oracle `A` on `U`: the length of a shortest `U A`-program
printing `s`. On an optimal machine every word is printable (the
machine that halts only on the empty program printing `s` is an
oracle prefix machine, and optimality simulates it), so the infimum is
a minimum; `mo-314767` defines the unrelativized version in the same
way. -/
noncomputable def ocomplexity (U : Set ℕ → List Bool →. List Bool)
    (A : Set ℕ) (s : List Bool) : ℕ :=
  sInf {n : ℕ | ∃ p : List Bool, s ∈ U A p ∧ p.length = n}

/-- The `r`-bit truncation of a real `x`: the `r` bits after the
binary point, most significant first — the residue of
`⌊2^r · x⌋` modulo `2^r`, read as an `r`-bit word. -/
noncomputable def truncBits (x : ℝ) (r : ℕ) : List Bool :=
  List.ofFn fun i : Fin r =>
    Nat.testBit (Int.toNat (⌊(2 : ℝ) ^ r * x⌋ % ((2 : ℤ) ^ r : ℤ))) (r - 1 - (i : ℕ))

/-- The `r`-bit truncation of a planar point: both coordinates'
truncations concatenated, a binary word of length `2r` — the string
whose oracle prefix complexity is `K_r^A(x)`. -/
noncomputable def truncPt (x : ℝ × ℝ) (r : ℕ) : List Bool :=
  truncBits x.1 r ++ truncBits x.2 r

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A **planar Brownian motion** on the probability space `(Ω, P)`:
two coordinate processes, each a one-dimensional Brownian motion
(`ProbabilityTheory.IsBrownianReal`: Brownian finite-dimensional laws
and almost-surely continuous paths), independent of each other in the
finite-dimensional sense — every finite family of `X₁`-coordinates is
independent of every finite family of `X₂`-coordinates. The path is
the range `{(X₁ t ω, X₂ t ω) : t ≥ 0}`. -/
structure IsPlanarBrownian (X₁ X₂ : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  brown₁ : IsBrownianReal X₁ P
  brown₂ : IsBrownianReal X₂ P
  indep : ∀ I J : Finset ℝ≥0,
    IndepFun (fun ω => I.restrict (X₁ · ω)) (fun ω => J.restrict (X₂ · ω)) P

/-- **A planar Brownian path carries a point of full effective
dimension relative to every oracle (source: MathOverflow 474295).**
Almost surely, for every oracle `A ⊆ ℕ` there is a point on the planar
Brownian path — some time `t` — whose oracle prefix complexity at
precision `r` satisfies `liminf_{r→∞} K_r^A / r = 2`, the effective
Hausdorff dimension of the point being the full dimension of the plane.
The first conjunct records that an additively optimal oracle prefix
machine exists (relativized invariance); the second says every optimal
machine `U` sees the same liminf, which is the machine-independent
form of the claim. -/
theorem main :
    (∃ U, OracleOptimal U) ∧
    ∀ U, OracleOptimal U →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (X₁ X₂ : ℝ≥0 → Ω → ℝ),
        IsPlanarBrownian X₁ X₂ P →
        ∀ᵐ ω ∂P,
          ∀ A : Set ℕ, ∃ t : ℝ≥0,
            liminf (fun r : ℕ =>
              (ocomplexity U A (truncPt (X₁ t ω, X₂ t ω) r) : ℝ) / (r : ℝ)) atTop = 2 := by
  sorry

end OMA.S_mo_474295
