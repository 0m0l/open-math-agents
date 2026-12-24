import Mathlib

/-!
# Computing the universal family for a moduli problem

Source: https://mathoverflow.net/questions/506346/computing-the-universal-family-for-a-moduli-problem

Compute the total space and its projection for decreasing ordered real marks on the
distinguished line of a cylinder, modulo common axial translation. Zero gaps give
collisions on one cylinder. An infinite gap breaks the cylinder between the two
consecutive marks. The base for a positive number of marks has one extended
nonnegative real coordinate per gap.

For `n + 1` marks, take one chart over the full gap cube for each mark. The axial
coordinate in this chart is the position of the extra point relative to that mark.
Glue charts over the same base exactly when their marks are in the same unbroken
block, using the signed sum of intervening gaps to change the axial origin.
The circle coordinate is unchanged. The quotient topology gives the topology of
these charts. The projection forgets the extra point. In particular, each block
gives a cylinder in the fiber. With one mark the whole total space is one cylinder.
With zero marks we use the translation orbit spaces, as in the stated circle case:
the base is a point and the map sends the orbit of an extra point to that point.
-/

namespace OMA.S_mo_506346

open scoped BigOperators ENNReal
open Topology

abbrev Base (n : ℕ) := Fin n → ℝ≥0∞
abbrev Cylinder := ℝ × Circle
abbrev Chart (n : ℕ) := Base n × Cylinder
abbrev Charts (n : ℕ) := Σ _ : Fin (n + 1), Chart n

/-- The infinite gaps strictly before the reference mark. -/
def cuts {n : ℕ} (b : Base n) (i : Fin (n + 1)) : Set (Fin n) :=
  {k | k.castSucc < i ∧ b k = ⊤}

/-- The sum of finite gaps before the mark. Only differences within a block are used. -/
noncomputable def gapSum {n : ℕ} (b : Base n) (i : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n, if k.castSucc < i then (b k).toReal else 0

/-- Equal keys identify the same base, block, axial position and angle. -/
noncomputable def chartKey {n : ℕ} (p : Charts n) :
    Base n × Set (Fin n) × ℝ × Circle :=
  (p.2.1, cuts p.2.1 p.1, p.2.2.1 - gapSum p.2.1 p.1, p.2.2.2)

noncomputable def chartSetoid (n : ℕ) : Setoid (Charts n) := Setoid.ker chartKey

abbrev Total (n : ℕ) := Quotient (chartSetoid n)

noncomputable def chart {n : ℕ} (i : Fin (n + 1)) (p : Chart n) : Total n :=
  Quotient.mk _ ⟨i, p⟩

noncomputable def project {n : ℕ} : Total n → Base n :=
  Quotient.lift (fun p : Charts n => p.2.1) (fun a b h => by
    change chartKey a = chartKey b at h
    exact congrArg (fun q : Base n × Set (Fin n) × ℝ × Circle => q.1) h)

/-- On an unmarked cylinder, translation orbits are exactly equality of angle. -/
def zeroSetoid : Setoid Cylinder :=
  ⟨fun p q => ∃ t : ℝ, p.1 + t = q.1 ∧ p.2 = q.2,
    ⟨fun p => ⟨0, add_zero _, rfl⟩,
      fun ⟨t, ht, ha⟩ => ⟨-t, by rw [← ht, add_neg_cancel_right], ha.symm⟩,
      fun ⟨t, ht, ha⟩ ⟨u, hu, hb⟩ => ⟨t + u, by rw [← add_assoc, ht, hu], ha.trans hb⟩⟩⟩

abbrev ZeroTotal := Quotient zeroSetoid

def projectZero : ZeroTotal → PUnit := fun _ => PUnit.unit

theorem main :
    (∃ e : ZeroTotal ≃ₜ Circle, ∀ p : Cylinder, e (Quotient.mk zeroSetoid p) = p.2) ∧
    (∃ e : Cylinder ≃ₜ Total 0, ∀ p : Cylinder, e p = chart 0 ((fun k => Fin.elim0 k), p)) ∧
    ∀ n : ℕ,
      Continuous (@project n) ∧
      (∀ i : Fin (n + 1), IsOpenEmbedding (@chart n i)) ∧
      (∀ z : Total n, ∃ (i : Fin (n + 1)) (p : Cylinder), z = chart i (project z, p)) ∧
      (∀ (i j : Fin (n + 1)) (b c : Base n) (x y : ℝ) (u v : Circle),
        chart i (b, x, u) = chart j (c, y, v) ↔
          b = c ∧ cuts b i = cuts b j ∧ y = x + (gapSum b j - gapSum b i) ∧ u = v) ∧
      (∀ (b : Base n) (k : Fin n),
        (cuts b k.castSucc = cuts b k.succ ↔ b k ≠ ⊤) ∧
        (b k ≠ ⊤ → ∀ (x : ℝ) (u : Circle),
          chart k.castSucc (b, x, u) = chart k.succ (b, x + (b k).toReal, u)) ∧
        (chart k.castSucc (b, 0, 1) = chart k.succ (b, 0, 1) ↔ b k = 0)) := by
  sorry

end OMA.S_mo_506346
