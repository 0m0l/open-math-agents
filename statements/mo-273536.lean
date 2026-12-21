import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List

/-!
# Optimal grouping for canonical correlation

Marr Gia, MathOverflow 273536, CC BY-SA 4.0.
https://mathoverflow.net/questions/273536

For centered data, the unnormalized column Gram matrix determines canonical correlation.
The first two equivalences give a division-free decision problem for all groupings and
a quadratic-form test for any fixed grouping. The remaining assertions give an integer
full-rank realization of a reduction from PARTITION, the attained squared canonical
correlation for every split of these data, and an exact subset-sum dynamic program.
-/

namespace OMA.S_mo_273536
open Finset
abbrev Col (n : ℕ) := Fin n → ℝ
abbrev Gram (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Covariance of two linear combinations, up to the common sample normalization. -/
def blockForm {n} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, x i * G i j * y j

/-- A square canonical correlation of at least r is attainable between two complementary
groups. The two variances must be positive. Squaring allows either orientation of a variate. -/
def reaches {n} (G : Gram n) (s : Finset (Fin n)) (r : ℝ) : Prop :=
  ∃ x y : Col n, 0 < blockForm G s s x x ∧ 0 < blockForm G sᶜ sᶜ y y ∧
    r * (blockForm G s s x x * blockForm G sᶜ sᶜ y y) ≤ (blockForm G s sᶜ x y)^2

def weightSum {n} (w : Col n) (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, w i

def special {n} (w : Col n) : Gram n :=
  fun i j => (if i=j then w i else 0) + w i*w j

noncomputable def splitScore (a b : ℝ) : ℝ := (a*b)/((1+a)*(1+b))

def inputGram {n} {ι : Type*} [Fintype ι] (X : ι → Fin n → ℝ) : Gram n :=
  fun i j => ∑ k, X k i * X k j

def centered {n} {ι : Type*} [Fintype ι] (X : ι → Fin n → ℝ) : Prop := ∀ i, ∑ k, X k i=0

def nonsingularData {n} {ι : Type*} [Fintype ι] (X : ι → Fin n → ℝ) : Prop :=
  ∀ x : Col n, x≠0 → 0<blockForm (inputGram X) univ univ x x

end OMA.S_mo_273536

namespace OMA.S_mo_273536
open Finset

/-- Realize a positive integer as a sum of at most three integer squares per base-four digit. -/
def squareDigit : (L : ℕ) → ℕ → Fin L → Fin 3 → ℕ
  | 0, _, i => Fin.elim0 i
  | L+1, w, i => Fin.cases (fun r => if r.val < w%4 then 1 else 0)
      (fun j r => 2 * squareDigit L (w/4) j r) i

abbrev Private (n L : ℕ) := Fin n × (Fin L × Fin 3)
abbrev Row (n L : ℕ) := Bool × Option (Private n L)

def unsignedEntry {n} (w : Fin n → ℕ) (L : ℕ) (t : Option (Private n L)) (i : Fin n) : ℤ :=
  match t with
  | none => (w i : ℤ)
  | some (j,k,r) => if j=i then (squareDigit L (w i) k r : ℤ) else 0

def integerEntry {n} (w : Fin n → ℕ) (L : ℕ) (t : Row n L) (i : Fin n) : ℤ :=
  if t.1 then unsignedEntry w L t.2 i else -unsignedEntry w L t.2 i

def design {n} (w : Fin n → ℕ) (L : ℕ) (t : Row n L) (i : Fin n) : ℝ :=
  (integerEntry w L t i : ℝ)

def mass {n} (w : Fin n → ℕ) (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, w i

noncomputable def partitionThreshold {n} (w : Fin n → ℕ) : ℝ :=
  ((mass w univ:ℝ)/(2+(mass w univ:ℝ)))^2

/-- A fixed split fails positive definiteness at correlation threshold t if a nonzero
coefficient vector has nonpositive value for this rational quadratic form. -/
def pencil {n} (G : Gram n) (s : Finset (Fin n)) (t : ℝ) (z : Col n) : ℝ :=
  t*(blockForm G s s z z + blockForm G sᶜ sᶜ z z) + 2*blockForm G s sᶜ z z

/-- Keep each attainable partial sum once. -/
def sumTable {n} (w : Fin n → ℕ) : List (Fin n) → Finset ℕ
  | [] => {0}
  | i::is => let u := sumTable w is; u ∪ u.image (fun a => w i+a)

def totals {n} (w : Fin n → ℕ) : Finset ℕ := sumTable w (List.finRange n)

theorem main :
    (∀ {n : ℕ} (G : Gram n) (r : ℝ), (∃ s, reaches G s r) ↔
      ∃ x y : Col n, (∀ i, x i*y i=0) ∧
        0<blockForm G univ univ x x ∧ 0<blockForm G univ univ y y ∧
        r*(blockForm G univ univ x x * blockForm G univ univ y y) ≤ (blockForm G univ univ x y)^2) ∧
    (∀ {n : ℕ} (G : Gram n), (∀ z : Col n, z≠0 → 0<blockForm G univ univ z z) →
      ∀ (s : Finset (Fin n)) (t : ℝ), 0<t →
        (reaches G s (t^2) ↔ ∃ z : Col n, z≠0 ∧ pencil G s t z≤0)) ∧
    (∀ {n L : ℕ} (w : Fin n → ℕ), (∀ i,0<w i) → (∀ i,w i<4^L) →
      centered (design w L) ∧ nonsingularData (design w L) ∧
      Fintype.card (Row n L)=2*(1+n*(L*3)) ∧
      (∀ s : Finset (Fin n), s.Nonempty → sᶜ.Nonempty → ∀ r : ℝ,
        reaches (inputGram (design w L)) s r ↔ r≤splitScore (mass w s) (mass w sᶜ)) ∧
      (∀ s : Finset (Fin n), reaches (inputGram (design w L)) s (partitionThreshold w) ↔
        s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s=mass w sᶜ) ∧
      (0<mass w univ → ((∃ s, reaches (inputGram (design w L)) s (partitionThreshold w)) ↔
        mass w univ % 2=0 ∧ mass w univ / 2∈totals w))) ∧
    (∀ {n : ℕ} (w : Fin n → ℕ) (a : ℕ), a∈totals w ↔ ∃ s : Finset (Fin n), mass w s=a) := by
  sorry

end OMA.S_mo_273536
