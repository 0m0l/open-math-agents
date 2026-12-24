import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
# Quadratic evaluation of a binary sequence correlation measure

Source: Mango, https://mathoverflow.net/questions/256996 (11 December 2016).
Credit: @DanielSiwecki
See also md5's answer, https://mathoverflow.net/a/258474 (31 December 2016).

For a fixed lag d = d2-d1, the original objective is the maximum absolute
contiguous sum of the products e(i)*e(i+d). It is the difference between
the largest and smallest prefix sum (including the empty prefix), since
absolute value allows either order of the two extremal prefix positions.
The recursive scan maintains the current prefix sum and its two extrema
in one pass. Summing the scan lengths over all positive lags gives at
most N*(N-1)/2 product evaluations, hence quadratic arithmetic-operation
count. The statement below expresses the correctness of this scan, not
a formal machine-level runtime theorem. The identity actually holds for
arbitrary integer sequences; binary sequences are a special case.
We use zero-based indexing. Empty intervals contribute zero and do not
change the maximum for N >= 2; the value for N < 2 is defined as zero.
-/

namespace OMA.S_mo_256996

def brute (N : Nat) (e : Nat -> Int) : Nat :=
  (Finset.range N).sup (fun d2 =>
    (Finset.range d2).sup (fun d1 =>
      (Finset.range (N-d2+1)).sup (fun m =>
        ((Finset.range m).sum (fun i => e (i+d1) * e (i+d2))).natAbs)))

def scan (e : Nat -> Int) (d : Nat) : Nat -> Int × Int × Int
  | 0 => (0, 0, 0)
  | k+1 =>
    let (s, lo, hi) := scan e d k
    let t := s + e k * e (k+d)
    (t, min lo t, max hi t)

def fast (N : Nat) (e : Nat -> Int) : Nat :=
  (Finset.range N).sup (fun j =>
    let d := j+1
    let (_, lo, hi) := scan e d (N-d)
    (hi-lo).toNat)

theorem main : forall (N : Nat) (e : Nat -> Int), brute N e = fast N e := by
  sorry

end OMA.S_mo_256996