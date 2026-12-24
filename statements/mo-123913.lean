import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/123913
Credit: @Kay0k1

An Euler characteristic construction for ordered sums of line bundles
O(d) on complex projective n-space and arbitrary integral expressions
in their Chern classes. We work in the standard cohomology presentation:
h is the positive hyperplane generator, h^n integrates to one, and
the total Chern class is the product of 1+d*h. Thus c i has coefficient
the elementary symmetric function and products use convolution.

Spaces are specified by finite CW recipes. Points k is k isolated
points; rose k is one vertex with k loop edges. Sum and prod are
disjoint union and cartesian product with product cells. Euler is
computed by counting even and odd cells, not assigned as a valuation.
The construction compiles each homogeneous part separately, without
first evaluating the Chern number. No general base or geometric
realization of the cohomology presentation is claimed.
-/

namespace OMA.S_mo_123913

inductive Space
  | points (k : ℕ)
  | rose (k : ℕ)
  | sum (x y : Space)
  | prod (x y : Space)

def cells : Space → ℕ × ℕ
  | .points k => (k, 0)
  | .rose k => (1, k)
  | .sum x y => ((cells x).1 + (cells y).1, (cells x).2 + (cells y).2)
  | .prod x y =>
    ((cells x).1 * (cells y).1 + (cells x).2 * (cells y).2,
     (cells x).1 * (cells y).2 + (cells x).2 * (cells y).1)

def chi (x : Space) : ℤ := (cells x).1 - ((cells x).2 : ℤ)

def scalar : ℤ → Space
  | .ofNat n => .points n
  | .negSucc n => .rose (n+2)

def elem : List ℤ → ℕ → ℤ
  | [], i => if i = 0 then 1 else 0
  | _ :: _, 0 => 1
  | d :: ds, i+1 => elem ds (i+1) + d * elem ds i

def locus : List ℤ → ℕ → Space
  | [], i => .points (if i = 0 then 1 else 0)
  | _ :: _, 0 => .points 1
  | d :: ds, i+1 => .sum (locus ds (i+1)) (.prod (scalar d) (locus ds i))

inductive Expr
  | const (a : ℤ)
  | chern (i : ℕ)
  | plus (x y : Expr)
  | times (x y : Expr)

def coeff (ds : List ℤ) : Expr → ℕ → ℤ
  | .const a, n => if n = 0 then a else 0
  | .chern i, n => if i = n then elem ds i else 0
  | .plus x y, n => coeff ds x n + coeff ds y n
  | .times x y, n => ∑ i ∈ Finset.range (n+1), coeff ds x i * coeff ds y (n-i)

def unionN (f : ℕ → Space) : ℕ → Space
  | 0 => .points 0
  | k+1 => .sum (unionN f k) (f k)

def build (ds : List ℤ) : Expr → ℕ → Space
  | .const a, n => if n = 0 then scalar a else .points 0
  | .chern i, n => if i = n then locus ds i else .points 0
  | .plus x y, n => .sum (build ds x n) (build ds y n)
  | .times x y, n =>
    unionN (fun i => .prod (build ds x i) (build ds y (n-i))) (n+1)

theorem main :
    ∀ (ds : List ℤ) (P : Expr) (n : ℕ), chi (build ds P n) = coeff ds P n := by
  sorry

end OMA.S_mo_123913
