import Mathlib
/-! # How does the C*-algebra of an orbifold groupoid relate to the corresponding orbifold?
https://mathoverflow.net/questions/324683

For finite one-object groupoids, present the group algebra by its regular convolution
coefficients. A Fourier equivalence identifies it with the complete pointwise C*-algebra.
-/
namespace OMA.S_mo_324683
noncomputable def conv {G : Type} [AddGroup G] [Fintype G] (f g : G → ℂ) (x : G) : ℂ := ∑ y, f y * g (x-y)
noncomputable def invStar {G : Type} [AddGroup G] (f : G → ℂ) (x : G) : ℂ := star (f (-x))
def FourierModel (G : Type) [AddGroup G] [Fintype G] : Prop := ∃ e : (G → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ), (∀ f g, e (conv f g) = e f * e g) ∧ ∀ f, e (invStar f) = star (e f)
/-- A Morita equivalence of one-object discrete groupoids is a principal bibundle:
commuting left and right actions on a nonempty space, each free and transitive.
For finite groups principality identifies the space with a finite discrete fiber. -/
def MoritaPoint (G H : Type) [AddGroup G] [AddGroup H] : Prop :=
  ∃ (P : Type) (_ : Nonempty P) (l : G → P → P) (r : H → P → P),
    (∀ p, l 0 p = p) ∧ (∀ p, r 0 p = p) ∧
    (∀ g h p, l (g+h) p = l g (l h p)) ∧
    (∀ g h p, r (g+h) p = r h (r g p)) ∧
    (∀ g h p, l g (r h p) = r h (l g p)) ∧
    (∀ p, Function.Bijective (fun g => l g p)) ∧
    (∀ p, Function.Bijective (fun h => r h p))
theorem main : FourierModel (Fin 4) ∧ FourierModel (Fin 2 × Fin 2) ∧ ¬ MoritaPoint (Fin 4) (Fin 2 × Fin 2) := by sorry
end OMA.S_mo_324683
