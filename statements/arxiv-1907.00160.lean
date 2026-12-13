import Mathlib

/-!
# Expected shares in a type-changing decomposable branching process

Ranbir Dhounchak and Veeraruna Kavitha,
*Decomposable Branching Processes and Viral Marketing*,
https://arxiv.org/abs/1907.00160, Section 4.2, in particular equation (16)
and the concluding conjecture about the expected number of shares.

The two classes are mixed and exclusive. A type change is excluded from the
share count. An offspring of either class created at a sharing transition
contributes one share. The expected counts, excluding the initial particle,
are expressed by the first-transition renewal equations of Section 4.2.1.
-/

namespace OMA.S_arxiv_1907_00160

open Matrix

structure Process (m e : ℕ) where
  changeRate : ℝ
  shareRate : ℝ
  changeRate_pos : 0 < changeRate
  shareRate_pos : 0 < shareRate
  changeMixed : Matrix (Fin m) (Fin m) ℝ
  changeExclusive : Matrix (Fin e) (Fin e) ℝ
  offspringMixed : Matrix (Fin m) (Fin m) ℝ
  offspringExclusive : Matrix (Fin e) (Fin e) ℝ
  offspringAcross : Matrix (Fin m) (Fin e) ℝ
  changeMixed_nonneg : ∀ i j, 0 ≤ changeMixed i j
  changeExclusive_nonneg : ∀ i j, 0 ≤ changeExclusive i j
  changeMixed_substochastic : ∀ i, ∑ j, changeMixed i j ≤ 1
  changeExclusive_substochastic : ∀ i, ∑ j, changeExclusive i j ≤ 1
  offspringMixed_nonneg : ∀ i j, 0 ≤ offspringMixed i j
  offspringExclusive_nonneg : ∀ i j, 0 ≤ offspringExclusive i j
  offspringAcross_nonneg : ∀ i j, 0 ≤ offspringAcross i j
  decomposes : ∃ i j, 0 < offspringAcross i j
  mixedIrreducible : ∀ i j, Relation.ReflTransGen
    (fun a b => 0 < changeRate * changeMixed a b + shareRate * offspringMixed a b) i j
  exclusiveIrreducible : ∀ i j, Relation.ReflTransGen
    (fun a b => 0 < changeRate * changeExclusive a b + shareRate * offspringExclusive a b) i j

noncomputable def Process.mixedGenerator {m e : ℕ} (p : Process m e) :
    Matrix (Fin m) (Fin m) ℝ :=
  p.changeRate • p.changeMixed + p.shareRate • p.offspringMixed -
    (p.changeRate + p.shareRate) • 1

noncomputable def Process.exclusiveGenerator {m e : ℕ} (p : Process m e) :
    Matrix (Fin e) (Fin e) ℝ :=
  p.changeRate • p.changeExclusive + p.shareRate • p.offspringExclusive -
    (p.changeRate + p.shareRate) • 1

def IsRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = r • v

def IsPerronRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v

noncomputable def Process.mixedSource {m e : ℕ} (p : Process m e)
    (y : ℝ → Fin m → ℝ) (z : ℝ → Fin e → ℝ) (t : ℝ) (i : Fin m) : ℝ :=
  p.changeRate * (∑ j, p.changeMixed i j * y t j) +
    p.shareRate * ((∑ j, p.offspringMixed i j * (1 + y t j)) +
      (∑ j, p.offspringAcross i j * (1 + z t j)))

noncomputable def Process.exclusiveSource {m e : ℕ} (p : Process m e)
    (z : ℝ → Fin e → ℝ) (t : ℝ) (i : Fin e) : ℝ :=
  p.changeRate * (∑ j, p.changeExclusive i j * z t j) +
    p.shareRate * (∑ j, p.offspringExclusive i j * (1 + z t j))

def Process.expectedShares {m e : ℕ} (p : Process m e)
    (y : ℝ → Fin m → ℝ) (z : ℝ → Fin e → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => y t i) (Set.Ici 0)) ∧
  (∀ i, ContinuousOn (fun t => z t i) (Set.Ici 0)) ∧
  (∀ t ≥ 0, ∀ i, y t i = ∫ s in 0..t,
    Real.exp (-(p.changeRate + p.shareRate) * s) * p.mixedSource y z (t - s) i) ∧
  (∀ t ≥ 0, ∀ i, z t i = ∫ s in 0..t,
    Real.exp (-(p.changeRate + p.shareRate) * s) * p.exclusiveSource z (t - s) i)

/-- The time curve for each initial mixed type has the two
exponential terms of equation (16), with rates from the two classes. -/
theorem main : ∀ (m e : ℕ) (p : Process m e) (α : ℝ),
    0 < α → IsPerronRate p.exclusiveGenerator α →
    ∀ (y : ℝ → Fin m → ℝ) (z : ℝ → Fin e → ℝ), p.expectedShares y z →
    ∃ β : ℝ, IsRate p.mixedGenerator β ∧
      ∃ g h o : Fin m → ℝ, ∀ t ≥ 0, ∀ i,
        y t i = g i + h i * Real.exp (α * t) + o i * Real.exp (β * t) := by
  sorry

end OMA.S_arxiv_1907_00160
