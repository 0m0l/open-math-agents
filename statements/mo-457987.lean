import Mathlib

/-!
# Non-translation association schemes duality

Source: https://mathoverflow.net/questions/457987

The asker asks if Delsarte's duality construction applies beyond translation schemes.
There exists a finite association scheme to which the construction applies that admits
no abelian group of translations. The scheme will come from the Higman–Sims graph.

The relation labels encode the partition of ordered pairs, with label zero the diagonal.
Delsarte regularity is stated using his orthogonal diagonalizing matrix, pointed row and
column, and regularity of the relations defined by equality of the column signatures.
Translation invariance is tested against every abelian group structure on the vertex set.
Godsil's linked text, section 7.6, names the Higman–Sims scheme as self-dual and
nontranslation. The question page has no answers.
-/

namespace OMA.S_mo_457987

open scoped BigOperators

def IsScheme {n d : ℕ} (r : Fin n → Fin n → Fin (d + 1)) : Prop :=
  (∀ x y, r x y = 0 ↔ x = y) ∧
  (∀ i, ∃ x y, r x y = i) ∧
  (∀ i, ∃ j, ∀ x y, r x y = i ↔ r y x = j) ∧
  (∀ i j k, ∃ p : ℕ, ∀ x y, r x y = k →
    (Finset.univ.filter (fun z => r x z = i ∧ r z y = j)).card = p ∧
    (Finset.univ.filter (fun z => r x z = j ∧ r z y = i)).card = p)

def adjacency {n d : ℕ} (r : Fin n → Fin n → Fin (d + 1))
    (i : Fin (d + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  fun x y => if r x y = i then 1 else 0

def signature {n d : ℕ} (r : Fin n → Fin n → Fin (d + 1)) (e : Fin n)
    (S : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) (i : Fin (d + 1)) : ℂ :=
  ∑ z ∈ Finset.univ.filter (fun z => r e z = i), star (S z x) * S z y

noncomputable def IsDelsarteRegular {n d : ℕ}
    (r : Fin n → Fin n → Fin (d + 1)) : Prop := by
  classical
  exact ∃ (e e' : Fin n) (S : Matrix (Fin n) (Fin n) ℂ),
    S * S.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    (∀ x, S e x = 1) ∧ (∀ x, S x e' = 1) ∧
    (∀ i x y, x ≠ y → (S.conjTranspose * adjacency r i * S) x y = 0) ∧
    (∀ (v : Fin (d + 1) → ℂ) (x y : Fin n),
      (Finset.univ.filter (fun z => signature r e S z x = v)).card =
      (Finset.univ.filter (fun z => signature r e S z y = v)).card)

def IsTranslation {n d : ℕ} (r : Fin n → Fin n → Fin (d + 1)) : Prop :=
  ∃ G : AddCommGroup (Fin n), ∀ x y z : Fin n, r (G.add x z) (G.add y z) = r x y

theorem main :
    ∃ n d : ℕ, 2 ≤ n ∧ 1 ≤ d ∧
      ∃ r : Fin n → Fin n → Fin (d + 1),
        IsScheme r ∧ IsDelsarteRegular r ∧ ¬ IsTranslation r := by
  sorry

end OMA.S_mo_457987
