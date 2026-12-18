import Mathlib

namespace OMA.S_mo_110710

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsTest {n : ℕ} (Ω : Set (E n)) (v : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω

-- The closure of the pairs (v, ∇v) for smooth compactly supported v in Ω.
def MemH10WithGradient {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ)
    (g : E n → E n) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
  ∃ φ : ℕ → E n → ℝ, (∀ k, IsTest Ω (φ k)) ∧
    Tendsto (fun k => eLpNorm (φ k - u) 2 (volume.restrict Ω)) atTop (nhds 0) ∧
    Tendsto (fun k => eLpNorm (gradient (φ k) - g) 2 (volume.restrict Ω)) atTop (nhds 0)

theorem main :
    ∀ (n : ℕ) (Ω : Set (E n)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (u f : E n → ℝ) (g : E n → E n),
      MemH10WithGradient Ω u g → MemLp f 2 (volume.restrict Ω) →
      (∀ v : E n → ℝ, IsTest Ω v →
        (∫ x in Ω, ⟪g x, gradient v x⟫_ℝ) = ∫ x in Ω, f x * v x) →
      ∀ Γ : Set (E n), Γ ⊆ Ω → NullMeasurableSet Γ volume → 0 < volume Γ →
        (∀ᵐ x ∂volume.restrict Γ, g x = 0) →
        ∀ᵐ x ∂volume.restrict Γ, f x = 0 := by sorry

end OMA.S_mo_110710
