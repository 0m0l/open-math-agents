import Mathlib

/-!
# Vanishing of Negative Exts and Trivial Automorphisms for Bryan-Steinberg Pairs

Source: https://arxiv.org/abs/2110.14561 (Section 3.1 `msbs`, unlabelled Proposition right before
Proposition `aut` and Proposition `aut`).

Statement: Let `I = [O_Y → F]` and `J = [O_Y → G]` be Bryan-Steinberg pairs in `D^b(Y)` sitting in
distinguished triangles
- `tri1`: `I → O_Y → F → I[1]` and `J → O_Y → G → J[1]`,
- `tri2`: `I_C → I → Q[-1] → I_C[1]` and `I_D → J → K[-1] → I_D[1]`.

1. (Unlabelled Proposition in Section `msbs`) If `Ext^{≤ 0}(Q, O_Y) = Ext^{≤ -1}(I_C, O_Y) = 0`
   and `Ext^{≤ 0}(Q, F) = Ext^{≤ -1}(I_C, F) = 0`, then `Ext^{≤ -1}(I, I) = 0`.
2. (Proposition `aut`) If `Hom(G, O_Y) = Ext¹(G, O_Y) = 0`, `Hom(K, F) = 0` (from torsion-pair
   orthogonality `K ∈ T`, `F ∈ F`), and `Ext^{-1}(I_D, F) = 0`, then:
   - precomposition with `J → O_Y` is an additive bijection `Hom(O_Y, O_Y) ≃+ Hom(J, O_Y)`,
   - there exists a unique additive homomorphism `natMap : Hom(J, I) →+ Hom(O_Y, O_Y)` compatible
     with `J → O_Y` and `I → O_Y` (i.e. `(J → O_Y) ≫ natMap φ = φ ≫ (I → O_Y)`), and `natMap`
     is injective,
   - in particular, for a `ℂ`-linear category with `Hom(O_Y, O_Y) = ℂ · id`, every endomorphism
     `φ ∈ Hom(I, I)` is a complex scalar multiple `c • id_I`.
3. (Non-vacuous `ℂ`-linear realization) Taking the finite-dimensional `ℂ`-algebra
   `R := T₂(ℂ) × ℂ` (upper-triangular `2 × 2` matrices times `ℂ`, i.e., path algebra of `A₂ ⊔ •`)
   and the `ℂ`-linear triangulated category `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`,
   there exist all-nonzero objects `O_Y, F, G, I, J, I_D, K` satisfying every hypothesis of
   Parts (1) and (2), with `Hom(O_Y, O_Y) = ℂ · id`, `Nontrivial (J ⟶ I)`,
   `∀ i ≤ -1, Subsingleton (I ⟶ I⟦i⟧)`, and `∀ φ : I ⟶ I, ∃ c : ℂ, φ = c • 𝟙 I`.

Conventions mapped to Mathlib:
- `CategoryTheory.Pretriangulated`, `distTriang`, `shiftFunctor 𝒞 i` written `X⟦i⟧`.
- `Ext^i(A, B)` is formalized as `A ⟶ B⟦i⟧`.
- `CategoryTheory.Linear ℂ 𝒞` and `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`.
- Not stated: projective threefold geometry or Artin representability (we formalize the exact
  triangulated homological-algebra proofs of both propositions plus a concrete all-nonzero
  `ℂ`-linear triangulated realization).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2110_14561

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- Upper-triangular `2 × 2` complex matrices (path algebra of the `A₂` quiver). -/
abbrev T2C : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := fun {A B} hA hB => by
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    change (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0; simp
  add_mem' := fun {A B} hA hB => by change A 1 0 + B 1 0 = 0; rw [hA, hB, add_zero]
  zero_mem' := rfl
  algebraMap_mem' := fun c => by
    change (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c) 1 0 = 0
    simp [Algebra.algebraMap_eq_smul_one]

/-- Main theorem formalizing both BS-pair propositions in Section 3.1 of arXiv:2110.14561
(negative Ext vanishing and Proposition `aut`), plus an all-nonzero `ℂ`-linear realization in
`HomotopyCategory (ModuleCat (T₂(ℂ) × ℂ)) (ComplexShape.up ℤ)`. -/
theorem main :
    -- (1) Vanishing of Ext^{≤ -1}(I, I)
    (∀ (𝒞 : Type) [Category 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
      [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
      (O_Y F I I_C Q : 𝒞)
      (T_I : Triangle 𝒞) (T_C : Triangle 𝒞),
      T_I ∈ distTriang 𝒞 →
      T_I.obj₁ = I → T_I.obj₂ = O_Y → T_I.obj₃ = F →
      T_C ∈ distTriang 𝒞 →
      T_C.obj₁ = I_C → T_C.obj₂ = I → T_C.obj₃ = Q⟦(-1 : ℤ)⟧ →
      (∀ i : ℤ, i ≤ 0 → Subsingleton (Q ⟶ O_Y⟦i⟧)) →
      (∀ i : ℤ, i ≤ -1 → Subsingleton (I_C ⟶ O_Y⟦i⟧)) →
      (∀ i : ℤ, i ≤ 0 → Subsingleton (Q ⟶ F⟦i⟧)) →
      (∀ i : ℤ, i ≤ -1 → Subsingleton (I_C ⟶ F⟦i⟧)) →
      ∀ i : ℤ, i ≤ -1 → Subsingleton (I ⟶ I⟦i⟧)) ∧
    -- (2) Proposition `aut`: injectivity of Hom(J, I) → Hom(O_Y, O_Y) and scalar End(I)
    (∀ (𝒞 : Type) [Category 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
      [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [Linear ℂ 𝒞]
      (O_Y F G I J I_D K : 𝒞)
      (T_I : Triangle 𝒞) (T_J : Triangle 𝒞) (T_D : Triangle 𝒞)
      (hI₁ : T_I.obj₁ = I) (hI₂ : T_I.obj₂ = O_Y) (hI₃ : T_I.obj₃ = F)
      (hJ₁ : T_J.obj₁ = J) (hJ₂ : T_J.obj₂ = O_Y) (hJ₃ : T_J.obj₃ = G)
      (hD₁ : T_D.obj₁ = I_D) (hD₂ : T_D.obj₂ = J) (hD₃ : T_D.obj₃ = K⟦(-1 : ℤ)⟧),
      T_I ∈ distTriang 𝒞 → T_J ∈ distTriang 𝒞 → T_D ∈ distTriang 𝒞 →
      Subsingleton (G ⟶ O_Y) →
      Subsingleton (G ⟶ O_Y⟦(1 : ℤ)⟧) →
      Subsingleton (K ⟶ F) →
      Subsingleton (I_D ⟶ F⟦(-1 : ℤ)⟧) →
      let fI : I ⟶ O_Y := eqToHom hI₁.symm ≫ T_I.mor₁ ≫ eqToHom hI₂
      let fJ : J ⟶ O_Y := eqToHom hJ₁.symm ≫ T_J.mor₁ ≫ eqToHom hJ₂
      Function.Bijective (fun β : O_Y ⟶ O_Y => fJ ≫ β) ∧
      (∃ natMap : (J ⟶ I) →+ (O_Y ⟶ O_Y),
        Function.Injective natMap ∧
        (∀ φ : J ⟶ I, fJ ≫ natMap φ = φ ≫ fI) ∧
        (∀ g : (J ⟶ I) →+ (O_Y ⟶ O_Y), (∀ φ : J ⟶ I, fJ ≫ g φ = φ ≫ fI) → g = natMap)) ∧
      (∀ hIJ : I = J, eqToHom hIJ ≫ fJ = fI →
        (∀ β : O_Y ⟶ O_Y, ∃ c : ℂ, β = c • 𝟙 O_Y) →
        ∀ φ : I ⟶ I, ∃ c : ℂ, φ = c • 𝟙 I)) ∧
    -- (3) All-nonzero concrete realization in HomotopyCategory (ModuleCat (T₂(ℂ) × ℂ))
    (let 𝒞 := HomotopyCategory (ModuleCat.{0} (T2C × ℂ)) (ComplexShape.up ℤ)
     ∃ (O_Y F G I J I_D K : 𝒞)
       (T_I : Triangle 𝒞) (T_J : Triangle 𝒞) (T_D : Triangle 𝒞)
       (hI₁ : T_I.obj₁ = I) (hI₂ : T_I.obj₂ = O_Y) (_ : T_I.obj₃ = F)
       (hJ₁ : T_J.obj₁ = J) (hJ₂ : T_J.obj₂ = O_Y) (_ : T_J.obj₃ = G)
       (_ : T_D.obj₁ = I_D) (_ : T_D.obj₂ = J) (_ : T_D.obj₃ = K⟦(-1 : ℤ)⟧),
       ¬ IsZero O_Y ∧ ¬ IsZero F ∧ ¬ IsZero G ∧
       ¬ IsZero I ∧ ¬ IsZero J ∧ ¬ IsZero I_D ∧ ¬ IsZero K ∧
       T_I ∈ distTriang 𝒞 ∧ T_J ∈ distTriang 𝒞 ∧ T_D ∈ distTriang 𝒞 ∧
       Subsingleton (G ⟶ O_Y) ∧
       Subsingleton (G ⟶ O_Y⟦(1 : ℤ)⟧) ∧
       Subsingleton (K ⟶ F) ∧
       Subsingleton (I_D ⟶ F⟦(-1 : ℤ)⟧) ∧
       (∀ β : O_Y ⟶ O_Y, ∃ c : ℂ, β = c • 𝟙 O_Y) ∧
       Nontrivial (J ⟶ I) ∧
       (∀ i : ℤ, i ≤ -1 → Subsingleton (I ⟶ I⟦i⟧)) ∧
       (let fI : I ⟶ O_Y := eqToHom hI₁.symm ≫ T_I.mor₁ ≫ eqToHom hI₂
        let fJ : J ⟶ O_Y := eqToHom hJ₁.symm ≫ T_J.mor₁ ≫ eqToHom hJ₂
        ∃ natMap : (J ⟶ I) →+ (O_Y ⟶ O_Y),
          Function.Injective natMap ∧
          ∀ φ : J ⟶ I, fJ ≫ natMap φ = φ ≫ fI) ∧
       (∀ φ : I ⟶ I, ∃ c : ℂ, φ = c • 𝟙 I)) := by
  sorry

end OMA.S_arxiv_2110_14561
