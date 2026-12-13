import Mathlib

namespace OMA.S_mo_506320

open Filter Polynomial

noncomputable def primary (a : ℂ × ℕ) (z : ℂ) : ℂ :=
  (1-z/a.1) * Complex.exp (∑ j ∈ Finset.range a.2, (z/a.1)^(j+1)/(j+1:ℂ))

/-- Includes finite products and infinite products in their specified order. -/
def normalized (F : ℂ → ℂ) : Prop :=
  ∃ m : ℕ,
    (∃ A : List (ℂ × ℕ), (∀ q ∈ A, q.1 ≠ 0) ∧
      ∀ z, F z = z^m * (A.map (fun q => primary q z)).prod) ∨
    (∃ A : ℕ → ℂ × ℕ, (∀ j, (A j).1 ≠ 0) ∧
      ∀ z, Tendsto (fun n => z^m * ∏ j ∈ Finset.range n, primary (A j) z) atTop (nhds (F z)))

/-- A presentation of the Taylor polynomial over the field generated over ℚ
by its coefficients. Different presentations give isomorphic Galois groups. -/
def presents {K : Type} [Field K] (ι : K →+* ℂ) (P : K[X]) (α : ℕ → ℂ) (n : ℕ) : Prop :=
  ι.fieldRange = Subfield.closure (α '' (Set.Iic n)) ∧
  P.map ι = ∑ j ∈ Finset.range (n+1), monomial j (α j)

def stable (α : ℕ → ℂ) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (n : ℕ), 1 ≤ n ∧
    ∀ j ≥ n, ∀ (K : Type) [Field K] (ι : K →+* ℂ) (P : K[X]),
      presents ι P α j → Nonempty (P.Gal ≃* H)

/-- Field containment and a finite spanning family over the coefficient field. -/
def finiteZeroExtension (f : ℂ → ℂ) (α : ℕ → ℂ) : Prop :=
  let C₀ := Subfield.closure (Set.range α)
  let Z₀ := Subfield.closure {z : ℂ | z ≠ 0 ∧ f z = 0}
  C₀ ≤ Z₀ ∧ ∃ (n : ℕ) (u : Fin n → ℂ), (∀ j, u j ∈ Z₀) ∧ ∀ z ∈ Z₀,
    ∃ c : Fin n → ℂ, (∀ j, c j ∈ C₀) ∧ z = ∑ j, c j * u j

theorem main : ∀ (f g F : ℂ → ℂ), Differentiable ℂ f → Differentiable ℂ g →
    (∀ m : ℕ, ∃ n ≥ m, iteratedDeriv n f 0 ≠ 0) →
    normalized F → (∀ z, f z = Complex.exp (g z) * F z) →
    ∀ α : ℕ → ℂ, (∀ n, α n = iteratedDeriv n F 0 / n.factorial) →
    (stable α ↔ finiteZeroExtension f α) := by sorry

end OMA.S_mo_506320
