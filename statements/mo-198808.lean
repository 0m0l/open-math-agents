import Mathlib

/-!
# An action groupoid for the cycle index of a species

Source: https://mathoverflow.net/questions/198808
Credit: @romechenko

For each size n, objects are permutations with a fixed species
structure and one color on each orbit. The color palette depends on
the orbit length. Relabeling simultaneously conjugates the permutation
and transports the structure and colors. The cardinality of the
resulting action groupoid is the degree-n contribution to the cycle
index, including the factors for fixed points.
-/

open scoped BigOperators

namespace OMA.S_mo_198808

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

noncomputable def orbitLength {n : ℕ} (σ : Permutation n) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n => ∃ k : ℕ, (σ ^ k) i = j).card

def palette (n : ℕ) (colors : ℕ → ℕ) : ℕ :=
  (Finset.range (n + 1)).sup colors

def Objects (n : ℕ) (F : Type*) [MulAction (Permutation n) F]
    (colors : ℕ → ℕ) :=
  Σ σ : Permutation n, {p : F × (Fin n → Fin (palette n colors)) //
    σ • p.1 = p.1 ∧
    ∀ i : Fin n, p.2 (σ i) = p.2 i ∧ (p.2 i).val < colors (orbitLength σ i)}

noncomputable def groupoidCardinality (G X : Type*) [Group G] [Fintype G] [Finite X]
    [MulAction G X] : ℚ := by
  classical
  letI := Fintype.ofFinite (Quotient (MulAction.orbitRel G X))
  exact ∑ q : Quotient (MulAction.orbitRel G X),
    (Nat.card (MulAction.stabilizer G q.out) : ℚ)⁻¹

noncomputable def cycleContribution (n : ℕ) (F : Type*) [Fintype F]
    [MulAction (Permutation n) F] (colors : ℕ → ℕ) : ℚ :=
  (∑ σ : Permutation n,
    (Nat.card {x : F // σ • x = x} : ℚ) *
      ((σ.cycleType.map colors).prod : ℚ) *
      (colors 1 : ℚ) ^ (n - σ.support.card)) / (n.factorial : ℚ)

theorem main :
    ∀ (n : ℕ) (F : Type*) [Fintype F] [MulAction (Permutation n) F]
      (colors : ℕ → ℕ),
      ∃ (finite : Finite (Objects n F colors))
        (action : MulAction (Permutation n) (Objects n F colors)),
        letI := finite
        letI := action
        (∀ (τ : Permutation n) (u : Objects n F colors),
          (τ • u).1 = τ * u.1 * τ⁻¹ ∧
          (τ • u).2.val.1 = τ • u.2.val.1 ∧
          ∀ i : Fin n, (τ • u).2.val.2 (τ i) = u.2.val.2 i) ∧
        groupoidCardinality (Permutation n) (Objects n F colors) =
          cycleContribution n F colors := by
  sorry

end OMA.S_mo_198808
