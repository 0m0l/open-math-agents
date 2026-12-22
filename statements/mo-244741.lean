import Mathlib

/-!
# Conjugacy in SL(2,Z) versus conjugacy of the images in PSL(2,Z), and the signature
Source: https://mathoverflow.net/questions/244741

The asker compares, for finite index subgroups `Γ₁, Γ₂ ≤ SL(2,ℤ)`, the statements
(A) `Γ₁` and `Γ₂` are conjugate in `SL(2,ℤ)`, (A') their images in `PSL(2,ℤ)` are conjugate,
(B) they have the same signature `(c₂, c₃, c₋₁, d, n, {w_i})`, where `c₋₁ = 1` iff `-I ∈ Γ`.

The claim below shows that (A') implies neither (A) nor (B): there are finite index subgroups
(the congruence subgroups `Γ₀(4)` and `Γ₁(4)`) with *equal* images in `PSL(2,ℤ) = SL(2,ℤ)/{±I}`,
such that `-I ∈ Γ₁` but `-I ∉ Γ₂`.  Hence `c₋₁` differs (so the signatures differ), and no
conjugate of `Γ₁` in `SL(2,ℤ)` equals `Γ₂`.
-/

namespace OMA.S_mo_244741

/-- The modular group `SL(2,ℤ)`. -/
abbrev SL2Z : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ

theorem main :
    ∃ Γ₁ Γ₂ : Subgroup SL2Z, Γ₁.FiniteIndex ∧ Γ₂.FiniteIndex ∧
      Γ₁.map (QuotientGroup.mk' (Subgroup.center SL2Z)) =
        Γ₂.map (QuotientGroup.mk' (Subgroup.center SL2Z)) ∧
      (-1 : SL2Z) ∈ Γ₁ ∧ (-1 : SL2Z) ∉ Γ₂ ∧
      ∀ g : SL2Z, Γ₁.map (MulAut.conj g).toMonoidHom ≠ Γ₂ := by
  sorry

end OMA.S_mo_244741
