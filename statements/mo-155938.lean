import Mathlib

/- For any order R in a number field we use its intrinsic finite places.
Grouping the maximal ideals over a base prime gives the factors of the
completed order there. Inverting nonzero elements gives the corresponding
product of local fields. Infinite factors are suppressed since the entire
archimedean group occurs in the denominator. -/
noncomputable section
namespace OMA.S_mo_155938
open scoped nonZeroDivisors
namespace OrderIdele
variable {R : Type} [CommRing R] [IsDomain R] (m : MaximalSpectrum R)

abbrev B := AdicCompletion m.asIdeal R
abbrev C := Localization (Algebra.algebraMapSubmonoid (B m) R⁰)

def integralUnits : Subgroup (C m)ˣ :=
  (Units.map (algebraMap (B m) (C m)).toMonoidHom).range

def embed : FractionRing R →+* C m :=
  IsLocalization.lift (M := R⁰) (g := algebraMap R (C m)) fun y => by
    rw [IsScalarTower.algebraMap_apply R (B m) (C m)]
    exact IsLocalization.map_units (C m)
      (⟨_, y.val, y.property, rfl⟩ : Algebra.algebraMapSubmonoid (B m) R⁰)

def diag := Units.map (embed m).toMonoidHom

variable (R)
def ideles : Subgroup (∀ m : MaximalSpectrum R, (C m)ˣ) where
  carrier := {z | ∀ᶠ m in Filter.cofinite, z m ∈ integralUnits m}
  one_mem' := by
    change ∀ᶠ m : MaximalSpectrum R in Filter.cofinite, 1 ∈ integralUnits m
    exact Filter.Eventually.of_forall fun m => (integralUnits m).one_mem
  mul_mem' := by
    intro x y h k
    change ∀ᶠ m in Filter.cofinite, x m ∈ integralUnits m at h
    change ∀ᶠ m in Filter.cofinite, y m ∈ integralUnits m at k
    change ∀ᶠ m in Filter.cofinite, x m * y m ∈ integralUnits m
    exact (h.and k).mono fun m e => (integralUnits m).mul_mem e.1 e.2
  inv_mem' := by
    intro x h
    change ∀ᶠ m in Filter.cofinite, x m ∈ integralUnits m at h
    change ∀ᶠ m in Filter.cofinite, (x m)⁻¹ ∈ integralUnits m
    exact h.mono fun m e => (integralUnits m).inv_mem e

def principalTimesUnits : Subgroup (ideles R) where
  carrier := {z | ∃ a : (FractionRing R)ˣ, ∀ m, diag m a / z.val m ∈ integralUnits m}
  one_mem' := ⟨1, fun m => by simp⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a*b, fun m => ?_⟩
    change diag m (a*b) / (x.val m * y.val m) ∈ _
    rw [map_mul, mul_div_mul_comm]
    exact (integralUnits m).mul_mem (ha m) (hb m)
  inv_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨a⁻¹, fun m => ?_⟩
    change diag m a⁻¹ / (x.val m)⁻¹ ∈ _
    rw [map_inv, inv_div_inv, ← inv_div]
    exact (integralUnits m).inv_mem (ha m)
end OrderIdele
open OrderIdele

/-- Every order, including O_F[i] in F(i) for F = ℚ(√(-d)). -/
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R],
    Nonempty ((ideles R ⧸ principalTimesUnits R) ≃* CommRing.Pic R) := by sorry
end OMA.S_mo_155938
