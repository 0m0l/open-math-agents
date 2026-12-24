import Mathlib
/-! # A conformal mapping onto a region bounded by convex contours (Ahlfors)
https://mathoverflow.net/questions/222641

We address step (iii), using the slit mappings of Exercise 2. In the doubled,
rotated normalization these are F + u G for every unit u, where F=p+q
and G=q-p. Zero winding is expressed by a contraction in the punctured plane.
-/
namespace OMA.S_mo_222641
open Set

def F (p q : ℂ → ℂ) (z : ℂ) := p z + q z
def G (p q : ℂ → ℂ) (z : ℂ) := q z - p z

theorem main : ∀ (D : Set ℂ) (a : ℂ) (p q : ℂ → ℂ) (n : ℕ) (C : Fin n → Circle → ℂ),
  0 < n → IsOpen D → a ∈ D → IsPreconnected (D \ {a}) →
  frontier D = ⋃ k, range (C k) → (∀ k, Continuous (C k) ∧ Function.Injective (C k)) →
  AnalyticOnNhd ℂ p (closure D \ {a}) → AnalyticOnNhd ℂ q (closure D \ {a}) →
  Filter.Tendsto (fun z => (z-a)*p z) (nhdsWithin a ({a}ᶜ)) (nhds 1) →
  Filter.Tendsto (fun z => (z-a)*q z) (nhdsWithin a ({a}ᶜ)) (nhds 1) →
  (∀ k, ∃ r s : ℝ, ∀ b, (p (C k b)).re = r ∧ (q (C k b)).im = s) →
  (∀ u : ℂ, ‖u‖ = 1 → ∀ k b z, z ∈ D \ {a} →
    F p q (C k b) + u * G p q (C k b) ≠ F p q z + u * G p q z) →
  ∀ k z, z ∈ D \ {a} → ∃ H : ℝ × Circle → ℂ, Continuous H ∧
    (∀ b, H (0,b) = F p q (C k b)) ∧ (∃ c, ∀ b, H (1,b) = c) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ b, H (t,b) ≠ F p q z := by sorry
end OMA.S_mo_222641
