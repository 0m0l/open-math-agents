import Mathlib

/-!
Source: https://mathoverflow.net/questions/89469
Credit: @Kay0k1

Orbits under the coordinate reflection subgroup of the carpet homeomorphism
group. Two points are related by independent coordinate reflections exactly
when all distances to the coordinate midpoints agree. In particular every
pair of cube vertices belongs to one full homeomorphism orbit. The ternary
test uses open middle thirds at every level, so ambiguous endpoints are not
forced. This does not count all orbits under arbitrary homeomorphisms.
-/

namespace OMA.S_mo_89469

def middle : ℕ → ℝ → Prop
  | 0, t => 1 < 3*t ∧ 3*t < 2
  | m+1, t => middle m (3*t) ∨ middle m (3*t-1) ∨ middle m (3*t-2)

def carpet (n : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ m : ℕ, ¬ ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ i ∈ s, middle m (x i)}

def carpetFlip (s : ℕ → Bool) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if s i then 1 - x i else x i

theorem main :
    ∀ n : ℕ, 1 < n →
    (∀ x y : carpet n, (∀ i, |2*x.val i-1| = |2*y.val i-1|) ↔
      ∃ (s : ℕ → Bool) (h : carpet n ≃ₜ carpet n),
        (∀ z, (h z).val = carpetFlip s z.val) ∧ h x = y) ∧
    (∀ x y : ℕ → ℝ, (∀ i, x i = 0 ∨ x i = 1) →
      (∀ i, y i = 0 ∨ y i = 1) →
      ∃ (a b : carpet n) (h : carpet n ≃ₜ carpet n), a.val = x ∧ b.val = y ∧ h a = b) := by
  sorry

end OMA.S_mo_89469
