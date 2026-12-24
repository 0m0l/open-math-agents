import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Powerset

/-!
# All-rank combinatorial branching for the three block subgroups

Source: https://mathoverflow.net/questions/354519

For SL(n+m), SO(n+m) and Sp(2n+2m), take the source character as a finite
list of torus weights, with repetitions. For highest-weight input this
standard list can for instance be obtained by Kostant's weight multiplicity
formula over the lattice points of the Weyl polytope. See Christandl, Doran
and Walter, Computing Multiplicities of Lie Group Representations,
https://arxiv.org/abs/1204.4379, §§II–IV, especially Proposition III.1,
Corollary III.2 and Lemma IV.1. We use their character coordinates: after
restriction, multiply by the target Weyl denominator with the leading
monomial removed, then read each dominant coefficient. The Lie-theoretic
identification of these coefficients is not reproved here.

Here is a signed finite set rule. Choose an occurrence of a source weight
and a subset of the positive roots of the two blocks. Keep the pair when
subtracting the chosen roots from the restricted weight gives the desired
target weight. Count even subsets positively and odd subsets negatively.
This uses just coordinate arithmetic and finite sets. It requires no stable
range or full-rank hypothesis, and works for reducible inputs too.

Coordinates are zero based and zero padded. For SL use a GL lift, subtract
the last coordinate separately in each block, and use that same convention
on roots and on requested weights. For SO(k) keep floor(k/2) rotation
planes. If both blocks are odd the remaining plane in the source is
trivial on the block torus, so its coordinate is dropped. SO(2) has no
positive roots. For Sp(2k) keep k coordinates. The roots in the two
different blocks are tagged by their position in a pair.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_354519

open scoped Classical

inductive Family where
  | sl | so | sp
  deriving DecidableEq

abbrev Weight := ℕ → ℤ
abbrev Target := Weight × Weight

def rank (g : Family) (n : ℕ) : ℕ := if g = .so then n / 2 else n

def block (g : Family) (n start : ℕ) (x : Weight) : Weight := fun i =>
  if i < rank g n then
    x (start + i) - (if g = .sl then x (start + (n - 1)) else 0)
  else 0

def restrictWeight (g : Family) (n m : ℕ) (x : Weight) : Target :=
  (block g n 0 x, block g m (rank g n) x)

def e (i : ℕ) : Weight := fun j => if i = j then 1 else 0

noncomputable def positive (g : Family) (k : ℕ) : Finset Weight :=
  let indices := Finset.range (rank g k)
  let pairs := (indices ×ˢ indices).filter fun p => p.1 < p.2
  let diff := pairs.image fun p => e p.1 - e p.2
  let both := diff ∪ pairs.image (fun p => e p.1 + e p.2)
  match g with
  | .sl => diff.image (block .sl k 0)
  | .so => if k % 2 = 1 then both ∪ indices.image e else both
  | .sp => both ∪ indices.image (fun i => e i + e i)

noncomputable def roots (g : Family) (n m : ℕ) : Finset Target :=
  ((positive g n).image fun x => (x, 0)) ∪ ((positive g m).image fun x => (0, x))

variable {ι : Type*} [Fintype ι]

noncomputable def multiplicity (g : Family) (n m : ℕ) (w : ι → Weight) (v : Target) : ℤ :=
  let ch : AddMonoidAlgebra ℤ Target :=
    ∑ i, AddMonoidAlgebra.single (restrictWeight g n m (w i)) 1
  let den : AddMonoidAlgebra ℤ Target :=
    ∏ a ∈ roots g n m, (1 - AddMonoidAlgebra.single (-a) 1)
  (den * ch).coeff v

noncomputable def choices (g : Family) (n m : ℕ) (w : ι → Weight) (v : Target)
    (parity : ℕ) : Finset (Finset Target × ι) :=
  (((roots g n m).powerset) ×ˢ Finset.univ).filter fun p =>
    p.1.card % 2 = parity ∧ restrictWeight g n m (w p.2) - ∑ a ∈ p.1, a = v

theorem main :
    ∀ (g : Family) (n m : ℕ) (ι : Type*) [Fintype ι] (w : ι → Weight) (v : Target),
      multiplicity g n m w v =
        ((choices g n m w v 0).card : ℤ) - ((choices g n m w v 1).card : ℤ) := by
  sorry

end OMA.S_mo_354519
