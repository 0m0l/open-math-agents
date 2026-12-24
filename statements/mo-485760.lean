import Mathlib

/-!
# Orthogonal analogue of Deligne's non-residually finite extensions of $\mathrm{Sp}_{2g}(\mathbb{Z})$

Source: https://mathoverflow.net/questions/485760
Credit: @chenyangsu

For `g ≥ 3` let `O_{g,g}(ℝ)` be the group of real `2g × 2g` matrices `A` with
`Aᵀ J A = J`, where `J = ((0, I_g), (I_g, 0))` is the Gram matrix of the split symmetric
form of signature `(g, g)`. The question writes `Aᵀ J A = Id_{2g}`; with that literal
reading the set is empty (it would make the indefinite `J` equal to the positive definite
`(A Aᵀ)⁻¹`), so the intended condition is `Aᵀ J A = J`, which gives the group with maximal
compact subgroup `O(g) × O(g)` named in the question. Let
`O_{g,g}(ℤ) = O_{g,g}(ℝ) ∩ GL_{2g}(ℤ)` and let `Õ_{g,g}(ℤ)` be the pullback of the universal
cover. The question asks whether `Õ_{g,g}(ℤ)` is residually finite.

Conventions of this formalization.

* `O g` is `O_{g,g}(ℝ)` as a subgroup of `GL (Fin g ⊕ Fin g) ℝ`, with the topology of the unit
  group. On `GL_{2g}(ℝ)` it agrees with the subspace topology from matrices, because matrix
  inversion is continuous there.
* `GLZ g` is the image of `GL_{2g}(ℤ)` in `GL_{2g}(ℝ)`, so integral points are `O g ⊓ GLZ g`.
* `Paths g` is the group, under pointwise multiplication, of continuous paths
  `p : [0,1] → O_{g,g}(ℝ)` with `p 0 = 1` and `p 1 ∈ GLZ g`.
* `homotopyCon g` identifies two such paths when they are homotopic relative to `{0, 1}`
  (this forces equal endpoints). The quotient `TildeGamma g` is the set of homotopy classes
  of paths from `1` to integral points, which is the standard model of the preimage of
  `O_{g,g}(ℤ) ∩ SO⁺_{g,g}(ℝ)` in the universal covering group of the identity component
  `SO⁺_{g,g}(ℝ)`, with its group law. It is a central extension of
  `O_{g,g}(ℤ) ∩ SO⁺_{g,g}(ℝ)` by `π₁(SO⁺_{g,g}(ℝ)) ≅ ℤ/2 × ℤ/2`.
* `O_{g,g}(ℝ)` has four components, and a covering group of the whole group depends on extra
  choices. Every such choice of `Õ_{g,g}(ℤ)` contains `TildeGamma g` as a subgroup of index at
  most `4`. Residual finiteness passes to subgroups and to overgroups of finite index, so
  `Õ_{g,g}(ℤ)` is residually finite if and only if `TildeGamma g` is, for every choice.

The statement asserts a positive answer for every `g ≥ 3`. A disproof would show that the
answer is negative for some `g ≥ 3`.
-/

namespace OMA.S_mo_485760

open scoped unitInterval Matrix

/-- Index type for `2g × 2g` matrices in `g + g` block form. -/
abbrev Idx (g : ℕ) := Fin g ⊕ Fin g

/-- The Gram matrix `((0, I_g), (I_g, 0))` of the split form of signature `(g, g)`. -/
def J (g : ℕ) : Matrix (Idx g) (Idx g) ℝ := Matrix.fromBlocks 0 1 1 0

/-- The real split orthogonal group `O_{g,g}(ℝ) = {A ∈ GL_{2g}(ℝ) | Aᵀ J A = J}`. -/
def O (g : ℕ) : Subgroup (GL (Idx g) ℝ) where
  carrier := {A | (A : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * A = J g}
  mul_mem' := by
    intro A B hA hB
    change (A : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * A = J g at hA
    change (B : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * B = J g at hB
    change ((A * B : GL (Idx g) ℝ) : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * (A * B : GL (Idx g) ℝ)
      = J g
    rw [Units.val_mul, Matrix.transpose_mul]
    calc (B : Matrix (Idx g) (Idx g) ℝ)ᵀ * (A : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * (A * B)
        = (B : Matrix (Idx g) (Idx g) ℝ)ᵀ * ((A : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * A) * B := by
          simp only [Matrix.mul_assoc]
      _ = J g := by rw [hA, hB]
  one_mem' := by
    change ((1 : GL (Idx g) ℝ) : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * (1 : GL (Idx g) ℝ) = J g
    simp
  inv_mem' := by
    intro A hA
    change (A : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * A = J g at hA
    change ((A⁻¹ : GL (Idx g) ℝ) : Matrix (Idx g) (Idx g) ℝ)ᵀ * J g * (A⁻¹ : GL (Idx g) ℝ) = J g
    generalize hM : (A : Matrix (Idx g) (Idx g) ℝ) = M at hA
    generalize hN : ((A⁻¹ : GL (Idx g) ℝ) : Matrix (Idx g) (Idx g) ℝ) = N
    have h1 : M * N = 1 := by rw [← hM, ← hN, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc Nᵀ * J g * N = Nᵀ * (Mᵀ * J g * M) * N := by rw [hA]
      _ = (M * N)ᵀ * J g * (M * N) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J g := by rw [h1]; simp

/-- The image of `GL_{2g}(ℤ)` in `GL_{2g}(ℝ)`. -/
def GLZ (g : ℕ) : Subgroup (GL (Idx g) ℝ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) : GL (Idx g) ℤ →* GL (Idx g) ℝ).range

/-- Paths `p : [0,1] → O_{g,g}(ℝ)` with `p 0 = 1` and `p 1 ∈ O_{g,g}(ℤ)`, a group under
pointwise multiplication. -/
def Paths (g : ℕ) : Subgroup C(I, O g) where
  carrier := {p | p 0 = 1 ∧ ((p 1 : O g) : GL (Idx g) ℝ) ∈ GLZ g}
  mul_mem' := by
    rintro p q ⟨hp0, hp1⟩ ⟨hq0, hq1⟩
    refine ⟨by simp [hp0, hq0], ?_⟩
    simpa using (GLZ g).mul_mem hp1 hq1
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' := by
    rintro p ⟨hp0, hp1⟩
    refine ⟨by simp [hp0], ?_⟩
    simpa using (GLZ g).inv_mem hp1

/-- Two paths are identified when they are homotopic relative to the endpoints `{0, 1}`. -/
def homotopyCon (g : ℕ) : Con (Paths g) where
  r p q := (p : C(I, O g)).HomotopicRel (q : C(I, O g)) {0, 1}
  iseqv := ⟨fun _ => ContinuousMap.HomotopicRel.refl _, fun h => h.symm, fun h k => h.trans k⟩
  mul' := by
    rintro p p' q q' ⟨H⟩ ⟨K⟩
    exact ⟨((H.prod K).compContinuousMap ⟨fun x : O g × O g => x.1 * x.2, continuous_mul⟩).cast
      (by ext; rfl) (by ext; rfl)⟩

/-- The pullback of the universal covering group of `SO⁺_{g,g}(ℝ)` to the integral points:
homotopy classes, relative to the endpoints, of paths in `O_{g,g}(ℝ)` from `1` to a point of
`O_{g,g}(ℤ)`, with pointwise multiplication. -/
abbrev TildeGamma (g : ℕ) := (homotopyCon g).Quotient

theorem main : ∀ g : ℕ, 3 ≤ g → Group.ResiduallyFinite (TildeGamma g) := by
  sorry

end OMA.S_mo_485760
