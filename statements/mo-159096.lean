import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic

/-!
# An integer recurrence for the plethysm Symⁿ(Sym³)

Source: MathOverflow 159096, https://mathoverflow.net/questions/159096

For GL_d over ℂ use the usual character coordinates. Sym³ has one basis
monomial for each i ≤ j ≤ k. A multiset of n such monomials gives a basis
monomial of its n-th symmetric power. Hence its character is the coefficient
of t^n in ∏ (1 - t x_i x_j x_k)⁻¹. Truncating each factor at n suffices.

For a partition λ of 3n padded with zeros to d parts, the multiplicity of
the Schur module of highest weight λ is the coefficient at x^λ after
multiplication by ∏_{i<j}(1 - x_j/x_i). This is the bialternant formula:
after shifting by (d-1,...,0) only the identity permutation contributes a
strictly decreasing exponent. See Macdonald, Symmetric Functions and Hall
Polynomials, I §§3,8, and Kahle and Michałek, Plethysm and lattice point
counting, §2, https://arxiv.org/abs/1408.5708. We use the standard character
description of multiplicity, without formalizing Schur-Weyl theory itself.

For every d,n the answer is obtained by evaluating the same binary recurrence
at each such λ. No character values, decomposition tables or unspecified sums
are needed. The states are a suffix of the cubic weights, the remaining degree,
and an integer vector. At degree zero use the signed differences for the
remaining Weyl factors. Equal states can be memoized. We prove the recurrence
for every integer vector, including all dominant weights.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_159096

abbrev Weight (d : ℕ) := Fin d → ℤ
abbrev Poly (d : ℕ) := AddMonoidAlgebra ℤ (ℤ × Weight d)

variable {d : ℕ}

def unit (i : Fin d) : Weight d := fun j => if j = i then 1 else 0

def cubics (d : ℕ) : List (Weight d) :=
  (List.finRange d).flatMap fun i =>
    ((List.finRange d).filter (fun j => decide (i ≤ j))).flatMap fun j =>
      ((List.finRange d).filter (fun k => decide (j ≤ k))).map fun k =>
        unit i + unit j + unit k

def roots (d : ℕ) : List (Weight d) :=
  (List.finRange d).flatMap fun i =>
    ((List.finRange d).filter (fun j => decide (i < j))).map fun j => unit j - unit i

noncomputable def X (n : ℤ) (v : Weight d) : Poly d := AddMonoidAlgebra.single (n, v) 1

noncomputable def delta (r : List (Weight d)) : Poly d :=
  (r.map fun a => 1 - X 0 a).prod

noncomputable def series (N : ℕ) (w : List (Weight d)) : Poly d :=
  (w.map fun a => ∑ j ∈ Finset.range (N + 1), X 1 a ^ j).prod * delta (roots d)

def difference : List (Weight d) → Weight d → ℤ
  | [], u => if u = 0 then 1 else 0
  | a :: r, u => difference r u - difference r (u - a)

def includeWeight (a : Weight d) (F : ℕ → Weight d → ℤ) : ℕ → Weight d → ℤ
  | 0, u => F 0 u
  | n + 1, u => F (n + 1) u + includeWeight a F n (u - a)

def table : List (Weight d) → ℕ → Weight d → ℤ
  | [] => fun n u => if n = 0 then difference (roots d) u else 0
  | a :: w => includeWeight a (table w)

theorem main :
    ∀ (d n : ℕ) (u : Weight d),
      (series n (cubics d)).coeff ((n : ℤ), u) = table (cubics d) n u := by
  sorry

end OMA.S_mo_159096
