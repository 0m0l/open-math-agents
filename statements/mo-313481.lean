import Mathlib

/-!
# Is a domain of a holomorphic flow pseudoconvex?

Let `Z` be a holomorphic vector field on `ℂ^n`. Is the domain `D_φ ⊆ ℂ × ℂ^n` of a maximal
holomorphic flow `φ : D_φ → ℂ^n` associated to `Z` always pseudoconvex, i.e., a domain of
holomorphy?

*Reference:* <https://mathoverflow.net/questions/313481>
-/

namespace OMA.S_mo_313481

/-- A holomorphic (local) flow of a holomorphic vector field `Z` on `ℂ^n`, defined on an open
flow domain `D ⊆ ℂ × ℂ^n` containing `{0} × ℂ^n` with connected time fibers, solving the
initial-value problem `∂φ/∂t (t, z) = Z(φ(t, z))`, `φ(0, z) = z`, and satisfying the local
one-parameter group law `φ(s, φ(t, z)) = φ(s + t, z)` wherever defined. -/
def IsHolomorphicFlow {n : ℕ} (Z : (Fin n → ℂ) → (Fin n → ℂ))
    (D : Set (ℂ × (Fin n → ℂ))) (φ : ℂ × (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  IsOpen D ∧
    (∀ z : Fin n → ℂ, (0, z) ∈ D) ∧
    (∀ z : Fin n → ℂ, IsConnected {t : ℂ | (t, z) ∈ D}) ∧
    DifferentiableOn ℂ φ D ∧
    (∀ z : Fin n → ℂ, φ (0, z) = z) ∧
    (∀ p ∈ D, HasDerivAt (fun t : ℂ => φ (t, p.2)) (Z (φ p)) p.1) ∧
    (∀ (z : Fin n → ℂ) (t s : ℂ),
      (t, z) ∈ D → (s, φ (t, z)) ∈ D → (s + t, z) ∈ D →
        φ (s, φ (t, z)) = φ (s + t, z))

/-- A holomorphic flow `(D, φ)` associated to `Z` is maximal if it has no extension to a
holomorphic flow of `Z` on any strictly larger flow domain `D' ⊇ D`. -/
def IsMaximalHolomorphicFlow {n : ℕ} (Z : (Fin n → ℂ) → (Fin n → ℂ))
    (D : Set (ℂ × (Fin n → ℂ))) (φ : ℂ × (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  IsHolomorphicFlow Z D φ ∧
    ∀ (D' : Set (ℂ × (Fin n → ℂ))) (φ' : ℂ × (Fin n → ℂ) → (Fin n → ℂ)),
      IsHolomorphicFlow Z D' φ' → D ⊆ D' → Set.EqOn φ φ' D → D' = D

/-- A domain of holomorphy (equivalently, by the Oka-Bremermann-Norguet theorem in `ℂ^N`, a
pseudoconvex open set), following Hormander's Definition 2.5.1: an open set `D` for which no
connected open set `U₂ ⊄ D` and nonempty open subset `U₁ ⊆ U₂ ∩ D` force every holomorphic
function on `D` to extend holomorphically from `U₁` to `U₂`. -/
def IsDomainOfHolomorphy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : Prop :=
  IsOpen D ∧
    ¬ ∃ U₁ U₂ : Set E,
      IsOpen U₁ ∧ IsOpen U₂ ∧
      U₁.Nonempty ∧ U₁ ⊆ U₂ ∩ D ∧
      IsConnected U₂ ∧ ¬ U₂ ⊆ D ∧
      ∀ f : E → ℂ, DifferentiableOn ℂ f D →
        ∃ F : E → ℂ, DifferentiableOn ℂ F U₂ ∧ Set.EqOn f F U₁

/-- For every holomorphic vector field `Z` on `ℂ^n` (`n ≥ 1`), the domain `D_φ ⊆ ℂ × ℂ^n` of
every maximal holomorphic flow `φ : D_φ → ℂ^n` associated to `Z` is a domain of holomorphy
(pseudoconvex). -/
theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (Z : (Fin n → ℂ) → (Fin n → ℂ)), Differentiable ℂ Z →
        ∀ (D : Set (ℂ × (Fin n → ℂ))) (φ : ℂ × (Fin n → ℂ) → (Fin n → ℂ)),
          IsMaximalHolomorphicFlow Z D φ → IsDomainOfHolomorphy D := by
  sorry

end OMA.S_mo_313481
