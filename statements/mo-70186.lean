import Mathlib

namespace OMA.S_mo_70186

/-- A pre-log structure `(M, α)` on a commutative monoid `R` is a log structure if `α : M →* R`
induces a bijection from `α⁻¹(Rˣ)` to `Rˣ`. -/
def IsLogStructure {R M : Type*} [CommMonoid R] [CommMonoid M] (α : M →* R) : Prop :=
  ∀ u : Rˣ, ∃! m : M, α m = (u : R)

/-- The congruence on `M` defining the characteristic monoid `M / α⁻¹(Rˣ)`: two elements are
equivalent if they differ by multiplication by elements of `α⁻¹(Rˣ)`. -/
def charCon {R M : Type*} [CommMonoid R] [CommMonoid M] (α : M →* R) : Con M where
  r a b := ∃ u v : M, IsUnit (α u) ∧ IsUnit (α v) ∧ a * u = b * v
  iseqv :=
    { refl := fun a => ⟨1, 1, by simp, by simp, rfl⟩
      symm := fun ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, h.symm⟩
      trans := fun {a b c} ⟨u₁, v₁, hu₁, hv₁, h₁⟩ ⟨u₂, v₂, hu₂, hv₂, h₂⟩ =>
        ⟨u₁ * u₂, v₁ * v₂,
          by rw [map_mul]; exact hu₁.mul hu₂,
          by rw [map_mul]; exact hv₁.mul hv₂,
          by calc
            a * (u₁ * u₂) = (a * u₁) * u₂ := by rw [mul_assoc]
            _ = (b * v₁) * u₂ := by rw [h₁]
            _ = (b * u₂) * v₁ := by ac_rfl
            _ = (c * v₂) * v₁ := by rw [h₂]
            _ = c * (v₁ * v₂) := by ac_rfl⟩ }
  mul' := fun {w x y z} ⟨u₁, v₁, hu₁, hv₁, h₁⟩ ⟨u₂, v₂, hu₂, hv₂, h₂⟩ =>
    ⟨u₁ * u₂, v₁ * v₂,
      by rw [map_mul]; exact hu₁.mul hu₂,
      by rw [map_mul]; exact hv₁.mul hv₂,
      by calc
        (w * y) * (u₁ * u₂) = (w * u₁) * (y * u₂) := by ac_rfl
        _ = (x * v₁) * (z * v₂) := by rw [h₁, h₂]
        _ = (x * z) * (v₁ * v₂) := by ac_rfl⟩

/-- The characteristic monoid `M / α⁻¹(Rˣ)` of a pre-log structure `α : M →* R`. -/
abbrev Characteristic {R M : Type*} [CommMonoid R] [CommMonoid M] (α : M →* R) : Type _ :=
  (charCon α).Quotient

theorem main :
    ∀ (R : Type) [CommMonoid R],
      IsLogStructure (Units.coeHom R) ∧
      Subsingleton (Characteristic (Units.coeHom R)) ∧
      ∀ (M : Type) [CommMonoid M] (α : M →* R),
        Subsingleton (Characteristic α) ↔ ∀ m : M, IsUnit (α m) := by
  sorry

end OMA.S_mo_70186
