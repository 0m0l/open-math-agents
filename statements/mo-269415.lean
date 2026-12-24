import Mathlib

/-!
# Non-Lifting of the `PSL₂(ℂ)` Action on `ℙ¹(ℂ)` to `𝒪(1)` (and Sharpness for `𝒪(2)`)

Source: https://mathoverflow.net/q/269415 (comment by Allen Knutson noting that
the `PSL₂` action on `ℙ¹` does not extend to `𝒪(1)` since `PSL₂` cannot act
on the 2-dimensional space of sections `H⁰(ℙ¹, 𝒪(1))`).

Statement: Over `ℂ`, let `SL₂(ℂ) = Matrix.SpecialLinearGroup (Fin 2) ℂ` and
`PSL₂(ℂ) = SL₂(ℂ) ⧸ {±I}`.
1. The central element `-I ∈ SL₂(ℂ)` is a single commutator `s * t * s⁻¹ * t⁻¹`
   in `SL₂(ℂ)` (hence lies in the commutator subgroup).
2. Every group homomorphism `φ : SL₂(ℂ) →* GL₂(ℂ)` lifting the standard
   projective action of `SL₂(ℂ)` on `ℙ¹(ℂ)` (meaning `φ g` sends every line
   `ℂ · v` to `ℂ · (g v)`) differs from `g` by a homomorphism `λ : SL₂(ℂ) →* ℂˣ`,
   hence satisfies `φ (-I) = -I` and cannot factor through `PSL₂(ℂ)`.
3. Consequently, there is no group homomorphism `ψ : PSL₂(ℂ) →* GL₂(ℂ)` lifting
   the standard `PSL₂(ℂ)` action on `ℙ¹(ℂ)` (no `PSL₂(ℂ)`-equivariant structure
   on `𝒪(1)` compatible with the action on `ℙ¹(ℂ)`).
4. Sharpness for `𝒪(2)`: the conjugation action `g · M = g M g⁻¹` on the
   3-dimensional space of traceless `2 × 2` complex matrices (isomorphic to
   `H⁰(ℙ¹(ℂ), 𝒪(2))` via symmetric tensors) descends to a faithful
   `PSL₂(ℂ)`-representation preserving the action on rank-1 lines (`v ⊗ v`).

Conventions:
- `centerSL2` is the normal subgroup `{g : SL₂(ℂ) | g.1 = 1 ∨ g.1 = -1}`.
- `PSL2 := SL₂(ℂ) ⧸ centerSL2`.
- Not formalized: the open main question of `mo-269415` on deforming arbitrary
  holomorphic vector bundles to admit a lifted `ℂ*`-action.

Credit: @yhay81
-/

namespace OMA.S_mo_269415

/-- The group `SL₂(ℂ)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- The group `GL₂(ℂ)`. -/
abbrev GL2 : Type := Matrix.GeneralLinearGroup (Fin 2) ℂ

/-- The center `{I, -I}` of `SL₂(ℂ)`. -/
def centerSL2 : Subgroup SL2 where
  carrier := { g | g.1 = 1 ∨ g.1 = -1 }
  one_mem' := Or.inl rfl
  mul_mem' := fun {a b} ha hb => by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  inv_mem' := fun {a} ha => by
    rcases ha with ha | ha
    · left
      have hmul : a * a = 1 := Subtype.ext (by change a.1 * a.1 = 1; simp [ha])
      have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right hmul
      rw [hinv, ha]
    · right
      have hmul : a * a = 1 := Subtype.ext (by change a.1 * a.1 = 1; simp [ha])
      have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right hmul
      rw [hinv, ha]

instance centerSL2_normal : centerSL2.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hn' : n.1 = 1 ∨ n.1 = -1 := hn
  rcases hn' with h | h
  · left
    change g.1 * n.1 * (g⁻¹).1 = 1
    rw [h, mul_one]
    exact congrArg Subtype.val (mul_inv_cancel g)
  · right
    change g.1 * n.1 * (g⁻¹).1 = -1
    rw [h, mul_neg, mul_one, neg_mul]
    have : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [this]

/-- The projective special linear group `PSL₂(ℂ) = SL₂(ℂ) / {±I}`. -/
abbrev PSL2 : Type := SL2 ⧸ centerSL2

/-- The 3-dimensional subspace of traceless `2 × 2` complex matrices. -/
def sl2Space : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)

/-- A matrix `M` lifts `g ∈ SL₂(ℂ)` on `ℙ¹(ℂ)` if it maps every line `ℂ v` into `ℂ (g v)`. -/
def LiftsOnP1 (g : SL2) (M : GL2) : Prop :=
  ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ c : ℂ, M.1.mulVec v = c • g.1.mulVec v

theorem main :
    -- (1) -I is a commutator in SL₂(ℂ)
    (∃ s t : SL2, s * t * s⁻¹ * t⁻¹ = (-1 : SL2)) ∧
    -- (2) Every SL₂(ℂ)-lift on ℙ¹(ℂ) differs by a character λ : SL₂(ℂ) →* ℂˣ and sends -I to -I
    (∀ φ : SL2 →* GL2, (∀ g : SL2, LiftsOnP1 g (φ g)) →
      (∃ lam : SL2 →* ℂˣ, ∀ g : SL2, (φ g).1 = (lam g : ℂ) • g.1) ∧
      (φ (-1)).1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    -- (3) No homomorphism PSL₂(ℂ) →* GL₂(ℂ) lifts the projective action on ℙ¹(ℂ)
    (¬ ∃ ψ : PSL2 →* GL2, ∀ g : SL2, LiftsOnP1 g (ψ (QuotientGroup.mk' centerSL2 g))) ∧
    -- (4) Sharpness (𝒪(2)): adjoint action on traceless 2×2 matrices descends faithfully to PSL₂(ℂ)
    (∃ ρ : PSL2 →* (sl2Space ≃ₗ[ℂ] sl2Space),
      Function.Injective ρ ∧
      (∀ (g : SL2) (M : sl2Space),
        (ρ (QuotientGroup.mk' centerSL2 g) M).1 = g.1 * M.1 * (g⁻¹).1)) := by
  sorry

end OMA.S_mo_269415
