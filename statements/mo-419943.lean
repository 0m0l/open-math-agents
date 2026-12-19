import Mathlib

/-!
# Primes as expected values of minima of coprime samples

Source: https://mathoverflow.net/questions/419943
Credit: @seionwon

The samples are iid within each primorial level. The question specifies no
coupling between different levels. A joint one-draw table with uniform
marginals, sampled repeatedly and independently, gives admissible models.
A product table gives independence, and a dependent law is possible exactly
when both supports have more than one element. Independence of finite integer
variables is equivalently factorization of all joint upper-tail probabilities.
The degenerate support for 3# is included; 2# has no admissible draw.

For the second question, use two successive primorials. If q is the first
prime above p and r the first above q, their minima tend to q and r.
The finite-sample bounds involve the observable uniform means and an explicit
geometric tolerance computable using only p, q and the sample size.
-/

namespace OMA.S_mo_419943
open Finset

def support (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun x => 1<x ∧ Nat.Coprime x N

def above (A : Finset ℕ) (t : ℕ) : Finset ℕ := A.filter fun i => t < i

def tail (A : Finset ℕ) (t : ℕ) : ℚ := ((above A t).card : ℚ)/A.card

def tables (A B : Finset ℕ) (w : ℕ → ℕ → ℚ) : Prop :=
  (∀ i ∈ A, ∀ j ∈ B, 0 ≤ w i j) ∧
  (∀ i ∈ A, ∑ j ∈ B, w i j = 1/(A.card : ℚ)) ∧
  (∀ j ∈ B, ∑ i ∈ A, w i j = 1/(B.card : ℚ))

def joint (A B : Finset ℕ) (w : ℕ → ℕ → ℚ) (x y : ℕ) : ℚ :=
  ∑ i ∈ above A x, ∑ j ∈ above B y, w i j

/-- Both minima exceed their respective thresholds iff every pair of draws does. -/
def factors (A B : Finset ℕ) (m : ℕ) (w : ℕ → ℕ → ℚ) : Prop :=
  ∀ x y, (joint A B w x y)^m = (tail A x)^m * (tail B y)^m

def draws (A : Finset ℕ) (m : ℕ) : Finset (Fin (m+1) → ℕ) :=
  Fintype.piFinset fun _ => A

def low {m : ℕ} (f : Fin (m+1) → ℕ) : ℕ := univ.inf' univ_nonempty f

def mean (N m : ℕ) : ℚ :=
  (∑ f ∈ draws (support N) m, (low f : ℚ)) / (support N).card^(m+1)

def tolerance (N m : ℕ) : ℚ :=
  N * ((((support N).card-1 : ℕ) : ℚ)/(support N).card)^(m+1)

noncomputable def next (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p+1))

theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → 3≤p → 3≤q → p≠q → ∀ m : ℕ,
      let A := support (primorial p)
      let B := support (primorial q)
      (∃ w, tables A B w ∧ factors A B (m+1) w) ∧
      ((∃ w, tables A B w ∧ ¬factors A B (m+1) w) ↔ 2≤A.card ∧ 2≤B.card)) ∧
    (∀ p : ℕ, p.Prime → 3≤p → ∀ m : ℕ,
      let q := next p
      let r := next q
      let N := primorial p
      let M := primorial q
      let delta := mean M m - mean N m
      delta - tolerance M m ≤ (r : ℚ)-q ∧
      (r : ℚ)-q ≤ delta + tolerance N m) := by
  sorry

end OMA.S_mo_419943
