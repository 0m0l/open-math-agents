import Mathlib
/-! # Woronowicz's boundary term for SU_q(2)
https://mathoverflow.net/questions/218483 -/
namespace OMA.S_mo_218483
open Filter Topology
structure ZeroRel {A : Type} [CStarAlgebra A] (a b : A) : Prop where
  first : star a * a + star b * b = 1
  second : a * star a = 1
  normal : star b * b = b * star b
  comm : a * b = 0
  commStar : a * star b = 0

def Universal {A : Type} [CStarAlgebra A] (a b : A) : Prop :=
  ZeroRel a b ∧ ∀ (B : Type) [CStarAlgebra B] (x y : B), ZeroRel x y →
    ∃! F : A →⋆ₐ[ℂ] B, Continuous F ∧ F a = x ∧ F b = y

theorem main : ∀ (A : Type) [CStarAlgebra A] (a b : A), Universal a b →
  ∀ q : ℝ, -1 < q → q < 1 →
  ¬ Tendsto (fun n : ℕ => Real.sqrt (1 - q^(2*n)) • ((star a)^n * a^(n+1))) atTop (𝓝 0) := by sorry
end OMA.S_mo_218483
