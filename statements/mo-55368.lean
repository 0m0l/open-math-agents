import Mathlib

/-!
# Norm in the fundamental representations of Lie algebras

Source: https://mathoverflow.net/questions/55368
Credit: @pankajarm

What is stated: the question is settled for the Lie algebras of type A, that is for sl_n with
n at least 2, and all of its fundamental representations, the exterior powers of the defining
representation of degree k with 0 < k < n.  The dominant weight omega_0 is given by real numbers
x_1 > ... > x_n (the pairing of the positive root e_p - e_q, p < q, with omega_0 is x_p - x_q).
The exterior power has the basis e_S, S a k-element subset of {1..n}, of weight sum of e_j, j in S;
this basis is orthonormal for the contravariant form normalised by norm 1 on the highest weight
vector e_{1..k}; the lowering operator E_i^- sends e_S to e_{S - i + (i+1)} when i is in S and
i+1 is not, and to 0 otherwise (`lower`).  So every weight space is one-dimensional, the vector
v(w) of the question for w the weight of e_S is `coeff k x S` times e_S, where `coeff` is the sum
over all words i_1, ..., i_m in the lowering operators (m = `depth k S` is the only length that can
lead from the highest weight to w) of the product over the weights w_1, ..., w_m met before
reaching w of 1 / <w - w_a, omega_0> (`pathTerm`, which is 0 for words that kill the highest
weight vector or do not end in e_S), and its norm is `coeff k x S ^ 2`.
* First part of `main` (question one, a simple formula for the norm): the norm of v(w) is the
  product of (x_p - x_q)^(-2) over the pairs p < q with q in S and p not in S.
* Second part of `main` (question two): the identity
  sum over the weights w of (-1)^m <v(w)|v(w)> prod over positive roots beta of
  <omega_0, beta>^(-2<w,beta>/<beta,beta>) = 0, where for beta = e_p - e_q and w the weight of e_S
  the exponent 2<w,beta>/<beta,beta> is [p in S] - [q in S].

Reading choices: omega_0 is taken regular dominant with real coordinates (strictly decreasing x),
since otherwise the denominators in the question vanish; integrality of omega_0 is not needed.
Indices are 0-based (`Fin n`); a lowering index i with i+1 = n names no simple root and acts as 0.
The exponent in the second part is an integer power (`zpow`) of the nonzero real x_p - x_q.

Asks left out: the simple Lie algebras of the other types (B, C, D, E, F, G), where weight spaces
of fundamental representations can have dimension bigger than 1, and the request for literature.
-/

namespace OMA.S_mo_55368

open Finset

/-- The pairing of the weight of `e_S` with `omega_0` (up to a constant that cancels in all
differences of weights of one representation). -/
def wt {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ j ∈ S, x j

/-- The lowering operator `E_i^-` on basis vectors of the exterior power: `some` of the new
index set when `i ∈ S` and `i + 1 ∉ S`, and `none` when the basis vector is sent to 0. -/
def lower {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Option (Finset (Fin n)) :=
  if h : i.val + 1 < n then
    (if i ∈ S ∧ (⟨i.val + 1, h⟩ : Fin n) ∉ S then
      some (insert (⟨i.val + 1, h⟩ : Fin n) (S.erase i)) else none)
  else none

/-- The contribution of a word of lowering operators applied (first letter first) to `e_T`:
the product of `1 / <w - w_a, omega_0>` over the weights `w_a` met before the end, where `w` is
the weight of `e_S`, if the word leads from `e_T` to `e_S`, and 0 otherwise. -/
noncomputable def pathTerm {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    Finset (Fin n) → List (Fin n) → ℝ
  | T, [] => if T = S then 1 else 0
  | T, i :: l =>
    match lower i T with
    | none => 0
    | some T' => (wt x S - wt x T)⁻¹ * pathTerm x S T' l

/-- The index set of the highest weight vector `e_{1..k}`. -/
def top (n k : ℕ) : Finset (Fin n) := univ.filter (fun j => j.val < k)

/-- The number of lowering steps from the highest weight to the weight of `e_S`. -/
def depth {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : ℕ := (∑ j ∈ S, j.val) - ∑ j ∈ range k, j

/-- The coefficient of `e_S` in the vector `v(w)` of the question, `w` the weight of `e_S`. -/
noncomputable def coeff {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ f : Fin (depth k S) → Fin n, pathTerm x S (top n k) (List.ofFn f)

theorem main : ∀ (n k : ℕ) (x : Fin n → ℝ), 0 < k → k < n → StrictAnti x →
    (∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      coeff k x S ^ 2 =
        ∏ q ∈ S, ∏ p ∈ univ.filter (fun p => p < q ∧ p ∉ S), ((x p - x q) ^ 2)⁻¹) ∧
    ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
      (-1 : ℝ) ^ depth k S * coeff k x S ^ 2 *
        ∏ p, ∏ q, (if p < q then
          (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
          else 1) = 0 := by sorry

end OMA.S_mo_55368
