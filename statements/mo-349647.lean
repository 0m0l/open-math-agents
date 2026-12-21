import Mathlib

/-!
# Equiangular lines with symmetry requirements

Source: https://mathoverflow.net/questions/349647
Question by M. Winter. Lean formalization by @sturdy4days.

We interpret easier listing quantitatively, by the size of a finite
candidate enumeration of real equiangular line systems on n labels.
All dimensions and common angles are allowed. Vectors have equal squared
length b and off-diagonal inner products of absolute value a, 0 < a < b.
Their Gram matrix is specified by a, b and a symmetric sign pattern.
The case a = 0 has only one pattern of inner products (orthogonal lines).
The same sign pattern search works for every a and b. For a prescribed
angle and dimension one keeps just the realized patterns. Equal Gram
matrices yield congruent vectors, and line congruences allow relabelling
and independent sign changes. Compare the switching description in
desk note 523317 by @thematthewdunlop-cpu.

Given n ≤ 2^k, our list has at most 2^n (n! 2^n)^(3k) candidates, by
enumerating one row and 3k signed permutations. A step copies already
known rows to their images under a signed permutation. We check coverage,
symmetry of the final pattern and invariance under the supplied steps.
For every realized pattern, membership is equivalent to geometric
transitivity. Taking k = ceil(log₂ n) gives 2^O(n (log n)²) candidates.

For comparison, at the single cosine 1/n, unrestricted arrangements
already need at least 2^(n choose 2)/(n! 2^n) representatives, even
allowing sign changes and relabellings. Thus for large n the transitive
candidate list is smaller than the unrestricted output itself.
-/

namespace OMA.S_mo_349647

open scoped RealInnerProductSpace

abbrev Pattern (n : ℕ) := Fin n → Fin n → Bool

def Valid {n : ℕ} (P : Pattern n) : Prop :=
  (∀ i, P i i = false) ∧ ∀ i j, P i j = P j i

def sign (b : Bool) : ℝ := if b then -1 else 1

abbrev Signed (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

def Move {n : ℕ} (P Q : Pattern n) (g : Signed n) : Prop :=
  ∀ i j, Q (g.1 i) (g.1 j) = (P i j ^^ g.2 i ^^ g.2 j)

def hit {n : ℕ} (z : Fin n) : List (Signed n) → Finset (Fin n)
  | [] => {z}
  | g :: l => let s := hit z l
              s ∪ s.image g.1

def decode {n : ℕ} (z : Fin n) (r : Fin n → Bool) : List (Signed n) → Pattern n
  | [] => fun _ j => r j
  | g :: l => fun i j =>
    let P := decode z r l
    let u := g.1.symm i
    let v := g.1.symm j
    if i ∈ hit z l then P i j else P u v ^^ g.2 u ^^ g.2 v

abbrev Code (n k : ℕ) := (Fin n → Bool) × (Fin (3*k) → Signed n)

def output {n k : ℕ} (z : Fin n) (c : Code n k) : Pattern n :=
  decode z c.1 (List.ofFn c.2)

def Accept {n k : ℕ} (z : Fin n) (c : Code n k) : Prop :=
  hit z (List.ofFn c.2) = Finset.univ ∧ Valid (output z c) ∧
    ∀ g ∈ List.ofFn c.2, Move (output z c) (output z c) g

noncomputable def listed {n : ℕ} (z : Fin n) (k : ℕ) : Finset (Pattern n) := by
  classical
  exact (Finset.univ.filter (Accept (k := k) z)).image (output z)

abbrev E (ι : Type) := EuclideanSpace ℝ ι

def Gram {n : ℕ} {ι : Type} [Fintype ι] (x : Fin n → E ι) (P : Pattern n)
    (a b : ℝ) : Prop :=
  ∀ i j, ⟪x i, x j⟫ = if i = j then b else sign (P i j) * a

def Congruent {n : ℕ} {ι : Type} [Fintype ι] (x y : Fin n → E ι) (g : Signed n) : Prop :=
  ∃ e : E ι ≃ₗᵢ[ℝ] E ι, ∀ i, e (x i) = sign (g.2 i) • y (g.1 i)

def SymmetricLines {n : ℕ} {ι : Type} [Fintype ι] (x : Fin n → E ι) : Prop :=
  ∀ i j, ∃ g : Signed n, g.1 i = j ∧ Congruent x x g

theorem main : ∀ (n k : ℕ), 2 ≤ n → n ≤ 2^k → ∀ (z : Fin n),
    (listed z k).card ≤ 2^n * (n.factorial * 2^n)^(3*k) ∧
    (∀ (ι : Type) [Fintype ι] (a b : ℝ), 0 < a → a < b →
      ∀ (x y : Fin n → E ι) (P Q : Pattern n), Valid P → Valid Q →
      Gram x P a b → Gram y Q a b →
        (P ∈ listed z k ↔ SymmetricLines x) ∧
        (∀ g : Signed n, Move P Q g ↔ Congruent x y g)) ∧
    (∀ L : Finset (Pattern n),
      (∀ P : Pattern n, Valid P →
        (∃ x : Fin n → E (Fin n × Fin n), Gram x P 1 n) →
        ∃ Q ∈ L, ∃ g : Signed n, Move P Q g) →
      2 ^ (n.choose 2) ≤ L.card * (n.factorial * 2^n)) := by
  sorry

end OMA.S_mo_349647
