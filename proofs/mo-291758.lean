import OMAStatements.S_mo_291758
import Mathlib

/-!
Forward: push (pull E) = E lies in CX. Backward: E := push L lies in CX, and
m • E = push (m • L) = push (pull D) = D, so m • pull E = pull D = m • L; since
Y₁ →₀ ℤ has no torsion (checked pointwise in ℤ), pull E = L.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291758.main := by
  intro X₁ Y₁ CX CY pull push hleft m hm L D hD
  constructor
  · rintro ⟨E, rfl⟩
    rw [hleft]
    exact E.2
  · intro h
    refine ⟨⟨push L, h⟩, ?_⟩
    have h1 : m • (⟨push L, h⟩ : CX) = D := by
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul, ← map_nsmul, ← AddSubgroup.coe_nsmul, hD, hleft]
    have h3 : m • pull ⟨push L, h⟩ = m • L := by
      rw [← map_nsmul, h1]
      exact hD.symm
    apply Subtype.ext
    ext y
    have h4 : ((m • pull ⟨push L, h⟩ : CY) : Y₁ →₀ ℤ) y = ((m • L : CY) : Y₁ →₀ ℤ) y := by
      rw [h3]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, Finsupp.smul_apply, Finsupp.smul_apply] at h4
    exact IsAddTorsionFree.nsmul_right_injective (M := ℤ) hm.ne' h4
