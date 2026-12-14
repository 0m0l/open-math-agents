import Mathlib

/-!
# Young-tableau formulas for spanning trees of permutohedra and subset graphs

Source: https://mathoverflow.net/questions/506164
Credit: @romechenko

The permutohedron formula uses the regular representation: a Young
tableau block occurs with multiplicity equal to the number of tableaux.
On k-subsets, the Johnson graph allows every exchange. The Schreier
graph using adjacent transpositions only allows adjacent exchanges.
Both subset formulas are stated, with two-row shapes in the latter.
-/

namespace OMA.S_mo_506164

open scoped BigOperators

noncomputable def treeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

def adjacentSwap {n : ℕ} (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

def permutohedron (n : ℕ) : SimpleGraph (Equiv.Perm (Fin (n + 1))) where
  Adj x y := x ≠ y ∧ ∃ i : Fin n, x * adjacentSwap i = y ∨ y * adjacentSwap i = x
  symm := by
    constructor
    rintro x y ⟨hne, i, hi⟩
    exact ⟨hne.symm, i, hi.symm⟩
  loopless := by
    constructor
    intro x hx
    exact hx.1 rfl

abbrev SubsetOfSize (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

def johnson (n k : ℕ) : SimpleGraph (SubsetOfSize n k) where
  Adj S T := (S.val \ T.val).card = 1 ∧ (T.val \ S.val).card = 1
  symm := by
    constructor
    intro S T h
    exact h.symm
  loopless := by
    constructor
    intro S h
    simpa using h.1

def adjacentSubsetGraph (n k : ℕ) : SimpleGraph (SubsetOfSize (n + 1) k) where
  Adj S T := S ≠ T ∧ ∃ i : Fin n,
    S.val.image (adjacentSwap i) = T.val ∨ T.val.image (adjacentSwap i) = S.val
  symm := by
    constructor
    rintro S T ⟨hne, i, hi⟩
    exact ⟨hne.symm, i, hi.symm⟩
  loopless := by
    constructor
    intro S h
    exact h.1 rfl

abbrev Shape (n : ℕ) := Fin n → Fin (n + 1)

abbrev Cell {n : ℕ} (w : Shape n) := Σ i : Fin n, Fin (w i).val

def IsStandard {n : ℕ} {w : Shape n} (T : Fin n ≃ Cell w) : Prop :=
  (∀ a b : Cell w, a.1 = b.1 → a.2.val < b.2.val → T.symm a < T.symm b) ∧
  (∀ a b : Cell w, a.1 < b.1 → a.2.val = b.2.val → T.symm a < T.symm b)

abbrev Tableau {n : ℕ} (w : Shape n) := {T : Fin n ≃ Cell w // IsStandard T}

def content {n : ℕ} {w : Shape n} (T : Tableau w) (i : Fin n) : ℤ :=
  let c := T.val i
  (c.2.val : ℤ) - (c.1.val : ℤ)

noncomputable def generator {n : ℕ} (w : Shape (n + 1)) (i : Fin n) :
    Matrix (Tableau w) (Tableau w) ℝ := by
  classical
  exact fun U T =>
    let a : ℝ := (content T i.succ - content T i.castSucc : ℤ)
    if U = T then a⁻¹
    else if ∀ j, U.val j = T.val (adjacentSwap i j) then
      Real.sqrt (1 - (a⁻¹) ^ 2)
    else 0

noncomputable def blockDet {n : ℕ} (w : Shape (n + 1)) : ℝ := by
  classical
  exact (∑ i : Fin n, ((1 : Matrix (Tableau w) (Tableau w) ℝ) - generator w i)).det

noncomputable def nontrivialShapes (n : ℕ) : Finset (Shape (n + 1)) := by
  classical
  exact Finset.univ.filter fun w =>
    Antitone w ∧ (∑ i, (w i).val) = n + 1 ∧ (w 0).val < n + 1

def twoRow (n j : ℕ) : Shape n := by
  intro i
  let width := if i.val = 0 then n - j else if i.val = 1 then j else 0
  exact ⟨min width n, Nat.lt_succ_of_le (min_le_right width n)⟩

theorem main :
    (∀ n : ℕ, ((n + 1).factorial : ℝ) * (treeCount (permutohedron n) : ℝ) =
      ∏ w ∈ nontrivialShapes n, blockDet w ^ Nat.card (Tableau w)) ∧
    (∀ n k : ℕ, 1 ≤ n → k ≤ n →
      n.choose k * treeCount (johnson n k) =
        ∏ j ∈ Finset.Icc 1 (min k (n - k)),
          (j * (n + 1 - j)) ^ (n.choose j - n.choose (j - 1))) ∧
    (∀ n k : ℕ, k ≤ n + 1 →
      ((n + 1).choose k : ℝ) * (treeCount (adjacentSubsetGraph n k) : ℝ) =
        ∏ j ∈ Finset.Icc 1 (min k (n + 1 - k)), blockDet (twoRow (n + 1) j)) := by
  sorry

end OMA.S_mo_506164
