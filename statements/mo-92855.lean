import Mathlib

/-!
# Reducing ordinary symmetric-group immanants in positive characteristic

Source: https://mathoverflow.net/questions/92855
Credit: @romechenko

The ordinary irreducible characters of a symmetric group take integer
values. Cast those integer coefficients into the target field to define the
immanant in any characteristic. The sign and trivial characters specialize
to the determinant and permanent.
-/

namespace OMA.S_mo_92855

def immanant {R : Type*} [CommRing R] {n : ℕ}
    (c : Equiv.Perm (Fin n) → ℤ) (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), (c σ : R) * ∏ i : Fin n, A i (σ i)

theorem main :
    (∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin n)) V), ρ.IsIrreducible →
      ∃! c : Equiv.Perm (Fin n) → ℤ, ∀ σ, (c σ : ℂ) = ρ.character σ) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (c : Equiv.Perm (Fin n) → ℤ)
      (A : Matrix (Fin n) (Fin n) ℤ),
      immanant c (A.map (Int.castRingHom R)) = ((immanant c A : ℤ) : R)) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      immanant (fun σ => (Equiv.Perm.sign σ : ℤ)) A = A.det ∧
      immanant (fun _ => 1) A = A.permanent) := by
  sorry

end OMA.S_mo_92855
