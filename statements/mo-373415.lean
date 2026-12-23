import Mathlib
/-! # Kernel of the restriction from lower-unipotent invariants to upper-unipotent coordinates
https://mathoverflow.net/questions/373415 -/
namespace OMA.S_mo_373415
noncomputable section
open MvPolynomial Matrix
abbrev Idx (k : ℕ) := Fin k × Fin k
abbrev Upper (k : ℕ) := {p : Idx k // p.1 < p.2}
abbrev P (k : ℕ) := MvPolynomial (Idx k) ℂ
abbrev Q (k : ℕ) := MvPolynomial (Upper k) ℂ
abbrev G (k : ℕ) := Matrix.SpecialLinearGroup (Fin k) ℂ
def val {k} (p : P k) (g : G k) := eval (fun ij => g.1 ij.1 ij.2) p
def lower {k} (u : G k) := (∀ i j, i < j → u.1 i j = 0) ∧ ∀ i, u.1 i i = 1
def inv (k : ℕ) : Subalgebra ℂ (G k → ℂ) where
  carrier := {f | (∃ p : P k, f = val p) ∧ ∀ u : G k, lower u → ∀ g, f (u*g) = f g}
  algebraMap_mem' c := ⟨⟨C c, by funext g; simp [val]⟩, by intros; rfl⟩
  add_mem' := by rintro f h ⟨⟨p,rfl⟩,hp⟩ ⟨⟨q,rfl⟩,hq⟩; exact ⟨⟨p+q, by funext g; simp [val]⟩, fun u hu g => congrArg₂ (·+·) (hp u hu g) (hq u hu g)⟩
  mul_mem' := by rintro f h ⟨⟨p,rfl⟩,hp⟩ ⟨⟨q,rfl⟩,hq⟩; exact ⟨⟨p*q, by funext g; simp [val]⟩, fun u hu g => congrArg₂ (·*·) (hp u hu g) (hq u hu g)⟩
def substU {k} (a : Idx k) : Q k := if h : a.1 < a.2 then X ⟨a,h⟩ else if a.1 = a.2 then 1 else 0
def restrictP (k) : P k →ₐ[ℂ] Q k := aeval substU
def equations (k) : Ideal (P k) := Ideal.span {p | (∃ i j : Fin k, j < i ∧ p = X (i,j)) ∨ ∃ i : Fin k, p = X (i,i) - 1}
abbrev A := ↥(inv 3)
abbrev Entry := G 3 → ℂ
def a (i j : Fin 3) : Entry := fun g => g.1 i j
def d (i j : Fin 3) : Entry := a 0 i * a 1 j - a 0 j * a 1 i
def principal : Ideal A := Ideal.span {f | f.1 = a 0 0 ∨ f.1 = d 0 1}
theorem main : (∀ k : ℕ, 1 ≤ k → ∀ f : inv k, ∀ p : P k, f.1 = val p →
    (restrictP k p = 0 ↔ ∃ q ∈ equations k, f.1 = val q)) ∧
    (∃ f : A, f ∈ principal ∧ f.1 1 ≠ 0) ∧ IsEmpty ((A ⧸ principal) ≃ₐ[ℂ] Q 3) := by sorry
end
end OMA.S_mo_373415
