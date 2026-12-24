import Mathlib

/-!
# Maximum clique in disk graphs (arbitrary radii): polynomial or NP-hard?

Source: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2025.63
(also https://arxiv.org/abs/1803.01822 and https://arxiv.org/abs/2512.09899)
Credit: @sbkoth

We formalize the question "Given n disks in the plane with arbitrary rational centres and radii,
can a maximum clique of their intersection graph be computed in polynomial time, or is the
problem NP-hard?" using Mathlib's `Turing.TM2ComputableInPolyTime` and `SimpleGraph`:
- Disks are represented by rational centres `(cx, cy) : ℚ × ℚ` and nonnegative rational radii
  `r : ℚ` (`0 ≤ r`).
- Two distinct closed disks intersect iff `(a.cx - b.cx)^2 + (a.cy - b.cy)^2 ≤ (a.r + b.r)^2`,
  giving `diskGraph D : SimpleGraph (Fin D.length)`.
- All numbers and lists use injective prefix-free binary encodings into `List Bool` so that
  input length reflects true bit-size rather than unary magnitude.
- `InP` states that the maximum clique size `(diskGraph D).cliqueNum` is computable in
  polynomial time on valid disk lists.
- `NPHard` states that every language in `NP` (defined via a polynomial-time TM2 verifier
  with polynomially bounded binary witness) has a polynomial-time many-one (Karp) reduction
  to the valid disk-graph clique decision problem `∃ S, (diskGraph D).IsNClique k S`.
-/

namespace OMA.S_e_disk_graph_clique

/-- A closed disk in the plane specified by rational centre `(cx, cy)` and rational radius `r`. -/
structure Disk : Type where
  cx : ℚ
  cy : ℚ
  r : ℚ

/-- A disk is valid when its radius is nonnegative. -/
def ValidDisk (d : Disk) : Prop := 0 ≤ d.r

/-- A list of disks is valid when every disk has nonnegative radius. -/
def ValidDisks (D : List Disk) : Prop := ∀ d ∈ D, ValidDisk d

/-- The intersection graph of a finite list of closed disks in the plane (equivalent to nonempty
intersection of `Metric.closedBall`s when all radii are nonnegative). -/
def diskGraph (D : List Disk) : SimpleGraph (Fin D.length) where
  Adj i j :=
    i ≠ j ∧
      ((D.get i).cx - (D.get j).cx) ^ 2 + ((D.get i).cy - (D.get j).cy) ^ 2 ≤
        ((D.get i).r + (D.get j).r) ^ 2
  symm := ⟨fun _ _ ⟨hne, hle⟩ => ⟨hne.symm, by linarith⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Prefix-free self-delimiting framing of a bitstring: each bit `b` becomes `[true, b]`,
terminated by `false`. -/
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free binary encoding of a natural number (length `O(log (n + 1))`). -/
def encNat (n : ℕ) : List Bool :=
  frame ((Nat.digits 2 n).map (fun d => d == 1))

/-- Prefix-free binary encoding of an integer (sign bit followed by encoded absolute value). -/
def encInt (z : ℤ) : List Bool :=
  decide (0 ≤ z) :: encNat z.natAbs

/-- Prefix-free binary encoding of a rational number (reduced numerator and denominator). -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Prefix-free binary encoding of a disk. -/
def encDisk (d : Disk) : List Bool :=
  encRat d.cx ++ encRat d.cy ++ encRat d.r

/-- Prefix-free encoding of a list given a prefix-free element encoding. -/
def encList {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (fun x => true :: e x) ++ [false]

/-- Binary encoding of a list of disks. -/
def encDisks : List Disk → List Bool :=
  encList encDisk

/-- Binary encoding of a disk-clique decision instance `(D, k)`. -/
def encInstance (p : List Disk × ℕ) : List Bool :=
  encDisks p.1 ++ encNat p.2

/-- Binary encoding of a pair of bitstrings (framed first component followed by second). -/
def encPair (p : List Bool × List Bool) : List Bool :=
  frame p.1 ++ p.2

/-- Binary encoding of a single Boolean value. -/
def encBool (b : Bool) : List Bool := [b]

/-- The maximum clique size of disk intersection graphs is computable in polynomial time. -/
def InP : Prop :=
  ∃ f : List Disk → ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime encDisks encNat f) ∧
    ∀ D : List Disk, ValidDisks D → f D = (diskGraph D).cliqueNum

/-- A binary language lies in NP if it has a polynomial-time TM2 verifier with a polynomially
bounded binary witness. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

/-- The disk-graph clique decision problem is NP-hard under polynomial-time many-one (Karp)
reductions. -/
def NPHard : Prop :=
  ∀ L : List Bool → Prop, InNP L →
    ∃ f : List Bool → List Disk × ℕ,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encInstance f) ∧
      ∀ x : List Bool,
        ValidDisks (f x).1 ∧
        (L x ↔ ∃ S : Finset (Fin (f x).1.length), (diskGraph (f x).1).IsNClique (f x).2 S)

/-- Open problem: maximum clique in arbitrary-radius disk graphs is either computable in
polynomial time or NP-hard. -/
theorem main : InP ∨ NPHard := by
  sorry

end OMA.S_e_disk_graph_clique
