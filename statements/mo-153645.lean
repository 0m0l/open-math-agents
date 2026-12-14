import Mathlib
/-! # Nilpotent Localization in Group Theory
Source: https://mathoverflow.net/questions/153645
A group-theoretic application for abelian groups (nilpotency class at most one):
isomorphisms are detected by localization at all maximal ideals of the integers.
Abelian groups and their homomorphisms are expressed as integer modules.
-/
namespace OMA.S_mo_153645
 theorem main : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B),
    Function.Bijective f ↔ ∀ (p : Ideal ℤ) [p.IsMaximal],
      Function.Bijective (LocalizedModule.map p.primeCompl f) := by sorry
end OMA.S_mo_153645
