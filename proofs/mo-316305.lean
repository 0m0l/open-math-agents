import OMAStatements.S_mo_316305
import Mathlib

namespace OMA.MO316305

open OMA.S_mo_316305

open OMA.S_mo_316305

theorem main' : 
    ∀ (X Y V W T U : Type) [AddCommGroup V] [AddCommGroup W]
      [Module ℚ V] [Module ℚ W] [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
      (g : X → Y) (regular : (Y → X) → Prop) (closed curve : Set X → Prop)
      (pull : V →ₗ[ℚ] W) (complement : T → U) (P : V → T → ℚ)
      (Q : W → U → ℚ) (deg : W → Set X → ℚ) (H : W),
    ((∀ y, (g ⁻¹' {y}).Finite) → ∃ h, regular h ∧ Function.LeftInverse h g ∧
      Function.RightInverse h g) →
    (∀ y, closed (g ⁻¹' {y})) →
    (∀ Z, closed Z → Z.Infinite → ∃ D, curve D ∧ D ⊆ Z) →
    (∀ a b, (∀ t, P a t = P b t) → a = b) →
    (∀ a t, Q (pull a) (complement t) = P a t) →
    (∀ a D, curve D → ∀ y, (∀ x ∈ D, g x = y) → deg (pull a) D = 0) →
    (∀ D, curve D → 0 < deg H D) →
    Module.finrank ℚ V = Module.finrank ℚ W →
    ∃ h, regular h ∧ Function.LeftInverse h g ∧ Function.RightInverse h g
    := by
  intro X Y V W T U _ _ _ _ _ _ g regular closed curve pull complement P Q deg H h1 hcl hcurve hP hQ hdeg hH hrank
  apply h1
  intro y
  by_contra hinf
  obtain ⟨D, hD, hDZ⟩ := hcurve (g ⁻¹' {y}) (hcl y) hinf
  have hinj : Function.Injective pull := by
    intro a b hab
    apply hP
    intro t
    rw [← hQ a t, ← hQ b t, hab]
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj H
  have h0 := hdeg a D hD y (fun x hx => hDZ hx)
  have hpos := hH D hD
  rw [← ha, h0] at hpos
  exact lt_irrefl 0 hpos

end OMA.MO316305

theorem OMA.solution : type_of% @OMA.S_mo_316305.main := by
  exact OMA.MO316305.main'
