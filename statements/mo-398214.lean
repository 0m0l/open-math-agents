import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.DiophantineApproximation.Basic

open MeasureTheory Set
open scoped Interval ENNReal

namespace OMA.S_mo_398214

noncomputable def center (q a : ℕ) : ℝ := (a : ℝ) / q
noncomputable def width (B : ℝ) (q : ℕ) : ℝ := 1 / ((q : ℝ) * B ^ 2)
noncomputable def radius (B D : ℝ) : ℝ := B ^ (-4 + D)
noncomputable def denominators (B : ℝ) : Finset ℕ := Finset.Icc 1 ⌊B ^ 2⌋₊

/-- Include both representatives 0 and 1 of the integer center to account for wraparound. -/
noncomputable def minor (B D : ℝ) : Set ℝ :=
  Icc 0 1 \ {x | ∃ q a : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
    (q : ℝ) ≤ B ^ D ∧ |x - center q a| ≤ radius B D}

noncomputable def posted (B p z : ℝ) : ℝ≥0∞ :=
  if z = 0 then ⊤ else ENNReal.ofReal ((min 1 (|z| * B ^ 4)) ^ (-p))

noncomputable def decay (B p z : ℝ) : ℝ := (max 1 (|z| * B ^ 4)) ^ (-p)

/-- The pointwise expressions have been normalized by the common factor
(C_ε B^{n+ε}). Here (p=n/24). -/
noncomputable def weyl (B p : ℝ) (q : ℕ) (z : ℝ) : ℝ :=
  ((B ^ (-3 : ℝ)) + (q : ℝ) * max |z| (1 / B ^ 4) +
    ((q : ℝ) * max 1 (|z| * B ^ 4))⁻¹) ^ p

/-- The literal pointwise bound, with the numerator range from the post. -/
def PostedBound (B p : ℝ) (F : ℝ → ℝ≥0∞) : Prop :=
  ∀ q a : ℕ, 0 < q → 1 ≤ a → a ≤ q → a.Coprime q → (q : ℝ) ≤ B ^ 2 →
    ∀ z : ℝ, |z| ≤ 1 / (q : ℝ) ^ 2 →
      F (center q a + z) ≤ ENNReal.ofReal ((q : ℝ) ^ (-p)) * posted B p z

/-- One weighted term in the outer sum written in the question. -/
noncomputable def outerTerm (B p q : ℝ) : ℝ :=
  q ^ (1-p) * ∫ z in (1 / B^4)..(1 / (q * B^2)), (|z| * B^4) ^ (-p)

noncomputable def outerSum (B p : ℝ) : ℝ :=
  ∑ q ∈ denominators B, outerTerm B p (q : ℝ)

noncomputable def postedSum (B p : ℝ) : ℝ≥0∞ :=
  ∑ q ∈ denominators B, ENNReal.ofReal ((2 : ℝ) * (q : ℝ) ^ (1-p)) *
    ∫⁻ z in Icc (-width B q) (width B q), posted B p z

/-- The interval supporting the period-one example for the literal bound. -/
def exampleInterval (B : ℝ) : Set ℝ := Icc (1 / (4 * B^2)) (1 / (3 * B^2))

noncomputable def periodicExample (B : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (exampleInterval B).indicator (fun _ => 1) (Int.fract x)

/-- The Dirichlet cover gives a sum upper bound, which diverges for the
literal kernel after the minor-arc restriction is dropped. On the outer
interval the literal kernel is constant. The alternative power calculation
has a different exact weighted numerator, and its unrestricted sum has order
B to the power minus four. A periodic indicator shows that the literal
pointwise bound alone cannot yield the claimed saving, even on the minor
arcs. With the decaying kernel, the inner range only contains large
denominators and satisfies the target bound. The stronger Weyl estimate
from equation (8.18), as suggested in the comments, gives the full bound. -/
theorem main :
    (∀ (B D p : ℝ) (F : ℝ → ℝ≥0∞), 2 ≤ B → 0 < D → D < 1 → 2 < p →
      Function.Periodic F 1 → PostedBound B p F →
      (∫⁻ x in minor B D, F x) ≤ postedSum B p ∧ postedSum B p = ⊤) ∧
    (∀ B p q : ℝ, 2 ≤ B → 2 < p → 0 < q → q ≤ B ^ 2 →
      (¬ IntegrableOn (fun z : ℝ => (min 1 (|z| * B^4)) ^ (-p))
        (Icc (-1 / (q * B^2)) (1 / (q * B^2)))) ∧
      (∫ z in (1 / B^4)..(1 / (q * B^2)), (min 1 (|z| * B^4)) ^ (-p)) =
        1 / (q * B^2) - 1 / B^4 ∧
      outerTerm B p q = (B ^ (2 - 2*p) - q ^ (1-p)) / ((1-p) * B^4)) ∧
    (∀ p : ℝ, 2 < p → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ B : ℝ, 2 ≤ B →
      c / B^4 ≤ outerSum B p ∧ outerSum B p ≤ K / B^4) ∧
    (∀ p D : ℝ, 2 < p → 0 < D → D < 1 → ∀ C : ℝ, 0 < C →
      ∃ B : ℝ, 2 ≤ B ∧ C * B ^ (-4 - D * (p - 2)) < outerSum B p) ∧
    (∀ B D p : ℝ, 8 ≤ B → 0 < D → D < 1 → 2 < p →
      exampleInterval B ⊆ minor B D ∧ Function.Periodic (periodicExample B) 1 ∧
      Measurable (periodicExample B) ∧ PostedBound B p (periodicExample B) ∧
      (∫⁻ x in minor B D, periodicExample B x) = ENNReal.ofReal (1 / (12 * B^2))) ∧
    (∀ p D : ℝ, 2 < p → 0 < D → D < 1 → ∀ C : ℝ, 0 < C →
      ∃ (B : ℝ) (F : ℝ → ℝ≥0∞), 8 ≤ B ∧ Function.Periodic F 1 ∧
        Measurable F ∧ PostedBound B p F ∧
        ENNReal.ofReal (C * B ^ (-4 - D * (p - 2))) < ∫⁻ x in minor B D, F x) ∧
    (∀ B D p : ℝ, 2 ≤ B → 0 < D → 2 < p →
      (∀ (q a : ℕ) (z : ℝ), 0 < q → a ≤ q → a.Coprime q →
        |z| ≤ 1 / B^4 → center q a + z ∈ minor B D →
        B^D < (q : ℝ) ∧ decay B p z = 1) ∧
      (∑ q ∈ (denominators B).filter (fun q : ℕ => B^D < (q : ℝ)),
        (q : ℝ)^(1-p)) / B^4 ≤
          ((1/2 : ℝ)^(2-p) / (p-2)) * B^(-4-D*(p-2))) ∧
    (∀ p : ℝ, 2 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (B D : ℝ) (F : ℝ → ℝ≥0∞), 2 ≤ B → 0 < D → D < 1 →
      Function.Periodic F 1 →
      (∀ q a : ℕ, 0 < q → 1 ≤ a → a ≤ q → a.Coprime q → (q : ℝ) ≤ B ^ 2 →
        ∀ z : ℝ, |z| ≤ width B q → F (center q a + z) ≤ ENNReal.ofReal (weyl B p q z)) →
      (∫⁻ x in minor B D, F x) ≤ ENNReal.ofReal (C * B ^ (-4 - D * (p - 2)))) := by
  sorry

end OMA.S_mo_398214
