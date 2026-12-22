import Mathlib

/-!
# Linear relations among the rank and edge counts of Bruhat intervals

Source: https://mathoverflow.net/questions/32833
Credit: @romechenko

The upper and lower rank bands are disjoint and leave middle ranks unused.
The conjecture compares the stated counts on Bruhat intervals with the same
counts on finite Eulerian posets. The latter are the relations induced by the
Bayer–Billera relations on flag vectors.
-/

namespace OMA.S_mo_32833

universe u

/-- The strong Bruhat order via reduced subwords. -/
def BruhatLE {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (C : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ a b : List B,
    C.IsReduced a ∧ C.IsReduced b ∧ C.wordProd a = x ∧ C.wordProd b = y ∧ a.Sublist b

abbrev Interval {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (C : CoxeterSystem M W) (x y : W) :=
  {z : W // BruhatLE C x z ∧ BruhatLE C z y}

/-- A bounded graded poset is Eulerian if each nontrivial interval has
equally many elements of even and odd relative rank. -/
def IsEulerianRank {P : Type*} [PartialOrder P] [OrderBot P] [OrderTop P]
    (rank : P → ℕ) (n : ℕ) : Prop :=
  rank ⊥ = 0 ∧ rank ⊤ = n ∧
  (∀ x y : P, x < y → rank x < rank y) ∧
  (∀ x y : P, x ⋖ y → rank y = rank x + 1) ∧
  ∀ x y : P, x < y →
    Nat.card {z : P // x ≤ z ∧ z ≤ y ∧ (rank z - rank x) % 2 = 0} =
      Nat.card {z : P // x ≤ z ∧ z ≤ y ∧ (rank z - rank x) % 2 = 1}

noncomputable def vertexCount {P : Type*} (rank : P → ℕ) (j : ℕ) : ℤ :=
  (Nat.card {x : P // rank x = j} : ℤ)

noncomputable def edgeCount {P : Type*} (le : P → P → Prop) (rank : P → ℕ)
    (j : ℕ) : ℤ :=
  (Nat.card {xy : P × P // rank xy.1 = j ∧ rank xy.2 = j + 1 ∧ le xy.1 xy.2} : ℤ)

structure Coefficients (k : ℕ) where
  lowerVertices : Fin (k + 1) → ℤ
  upperVertices : Fin (k + 1) → ℤ
  lowerEdges : Fin (k + 1) → ℤ
  upperEdges : Fin (k + 1) → ℤ
  constant : ℤ

noncomputable def relationValue {P : Type*} {k : ℕ} (c : Coefficients k)
    (n : ℕ) (le : P → P → Prop) (rank : P → ℕ) : ℤ :=
  c.constant + (∑ i : Fin (k + 1),
    (c.lowerVertices i * vertexCount rank i.val +
    c.upperVertices i * vertexCount rank (n - i.val) +
    c.lowerEdges i * edgeCount le rank i.val +
    c.upperEdges i * edgeCount le rank (n - 1 - i.val)))

/-- Do the indicated rank and cover counts satisfy any extra linear
relations on Bruhat intervals beyond those for all Eulerian posets? -/
theorem main :
    ∀ (n k : ℕ), 2 * k + 2 < n → ∀ c : Coefficients k,
      (∀ (B W : Type u) [Group W] (M : CoxeterMatrix B) (C : CoxeterSystem M W)
          (x y : W), BruhatLE C x y → C.length y - C.length x = n →
        relationValue c n (fun a b : Interval C x y => BruhatLE C a.val b.val)
          (fun a => C.length a.val - C.length x) = 0) ↔
      (∀ (P : Type u) [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
          (rank : P → ℕ), IsEulerianRank rank n →
        relationValue c n (fun a b : P => a ≤ b) rank = 0) := by
  sorry

end OMA.S_mo_32833
