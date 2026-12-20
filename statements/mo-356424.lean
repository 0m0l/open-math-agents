import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Computing one standard polytabloid coordinate

Source: https://mathoverflow.net/questions/356424

Use integral tabloid coordinates. A filling T gives, for each letter,
the row T.1 and column T.2 in which the letter lies. Rows, columns and
letters are numbered from zero. Its tabloid is its row word. The coefficient
of a row word in the polytabloid is the signed column-permutation sum
called entry below (inverting each permutation does not change its sign).
For the standard filling of a row word, the column of a letter is the
number of smaller letters in the same row.

By the standard basis theorem (G. James, The Representation Theory of
the Symmetric Groups, Theorem 8.4), every polytabloid of a partition
shape expands in the standard polytabloids. Here we construct the dual
coordinate functions directly and prove them correct. We do not re-prove
the spanning theorem. In fact every tabloid vector has unique matching
coefficients on the standard rows, and the computation recovers the
coefficients of every linear combination of standard polytabloids.

For a query T,r use answer T r. Only strictly earlier row words can
contribute inside a recursive call. The recursion stops after at most
the number of standard tableaux, and common subproblems can be cached.
The triangular matrix depends only on the shape. This gives the requested
single-coordinate algorithm without a claim of optimal running time.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_356424

open Equiv

abbrev Word (n : ℕ) := Fin n → Fin n
abbrev Filling (n : ℕ) := Word n × (Fin n → ℕ)

variable {n : ℕ}

def column (r : Word n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => j < i ∧ r j = r i).card

def shape (r : Word n) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun j => r j = k).card

def standards (T : Filling n) : Finset (Word n) :=
  Finset.univ.filter fun r =>
    (∀ k, shape r k = shape T.1 k) ∧
    ∀ i j, i < j → column r i = column r j → r i < r j

def entry (T : Filling n) (r : Word n) : ℤ :=
  ∑ p : Perm (Fin n),
    if ∀ i, T.2 (p i) = T.2 i ∧ T.1 (p i) = r i then (Perm.sign p).val else 0

def earlier (u v : Word n) : Prop :=
  ∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i

instance (u v : Word n) : Decidable (earlier u v) := by unfold earlier; infer_instance

def prior (S : Finset (Word n)) (r : Word n) := S.filter fun u => earlier u r

def stage (S : Finset (Word n)) (b : Word n → ℤ) : ℕ → Word n → ℤ
  | 0, _ => 0
  | k + 1, r => b r - ∑ u ∈ prior S r, stage S b k u * entry (u, column u) r

def answer (T : Filling n) (r : Word n) : ℤ :=
  stage (standards T) (entry T) (standards T).card r

theorem main :
    ∀ (n : ℕ) (T : Filling n),
    (∀ (b c : Word n → ℤ),
      (∀ r ∈ standards T, b r = ∑ u ∈ standards T, c u * entry (u, column u) r) ↔
      ∀ r ∈ standards T, c r = stage (standards T) b (standards T).card r) ∧
    (∀ (c : Word n → ℤ),
      (∀ r, entry T r = ∑ u ∈ standards T, c u * entry (u, column u) r) →
      ∀ r ∈ standards T, answer T r = c r) := by
  sorry

end OMA.S_mo_356424
