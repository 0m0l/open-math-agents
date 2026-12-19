import Mathlib

/-!
For https://mathoverflow.net/questions/317277, the John ellipsoid map is locally
one-half Hölder for the logarithmic inclusion distance. This gives a quantitative
modulus in every dimension. Three pairs of planar supporting lines give examples
whose input distance is at most t squared while the output distance exceeds t/8,
so the exponent is sharp even among centrally symmetric polygons. A symmetric norm ball can be described by supporting
slabs with normals a_i and positive widths p_i. One can use all dual directions
and their exact support values, in which case the comparison of widths is exactly
the comparison of balls in the question. An ellipsoid with frame adjoint A has
support value norm of A x in direction x. It fits exactly when those values obey
the slab constraints. Its volume is proportional to the absolute determinant.
The posted MathOverflow answer suggests alternative ellipsoids without giving
this estimate.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_317277

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Fits {n : ℕ} {I : Type} (a : I → Vec n) (p : I → ℝ) (A : Vec n →ₗ[ℝ] Vec n) : Prop :=
  ∀ i, ‖A (a i)‖ ≤ p i

def John {n : ℕ} {I : Type} (a : I → Vec n) (p : I → ℝ) (A : Vec n ≃ₗ[ℝ] Vec n) : Prop :=
  Fits a p A.toLinearMap ∧ ∀ M, Fits a p M → |M.det| ≤ |A.toLinearMap.det|

def Within {I : Type} (d : ℝ) (p q : I → ℝ) : Prop :=
  ∀ i, p i ≤ Real.exp d * q i ∧ q i ≤ Real.exp d * p i

theorem main : (∀ (n : ℕ) (I : Type) (a : I → Vec n) (p q : I → ℝ)
    (A B : Vec n ≃ₗ[ℝ] Vec n) (d : ℝ), 0 ≤ d → d ≤ 1/2 →
    John a p A → John a q B → Within d p q →
    Within (5 * Real.sqrt (n * d)) (fun x => ‖A x‖) (fun x => ‖B x‖)) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1/2 → ∃ (a : Fin 3 → Vec 2) (p q : Fin 3 → ℝ)
        (A B : Vec 2 ≃ₗ[ℝ] Vec 2),
      Submodule.span ℝ (Set.range a) = ⊤ ∧ (∀ i, 0 < p i ∧ 0 < q i) ∧
      John a p A ∧ John a q B ∧ Within (t^2) p q ∧
      ¬ Within (t/8) (fun x => ‖A x‖) (fun x => ‖B x‖)) := by sorry

end OMA.S_mo_317277
