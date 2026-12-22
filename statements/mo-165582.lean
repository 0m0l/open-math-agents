import Mathlib

/-!
# Are dualizable modules finitely generated?

Source: https://mathoverflow.net/questions/165582

Let `A` be a commutative Noetherian ring with a dualizing complex `R`, and let
`D(-) := RHom_A(-, R)` be the associated dualizing functor on the derived category of `A`-modules.
If `M` is a finitely generated `A`-module (or a bounded complex with finitely generated cohomology),
then the canonical biduality map `M → D(D(M))` is an isomorphism in the derived category.

The MathOverflow question asks for the converse: if a bounded complex `M` of `A`-modules has the
property that the canonical map `M → D(D(M))` is an isomorphism in `D(A)`, must `M` have finitely
generated cohomology?

## Formalization notes

A dualizing complex `R` over a commutative Noetherian ring `A` has finite injective dimension by
definition, so it is represented in `DerivedCategory (ModuleCat A)` by a bounded cochain complex
`I` of injective `A`-modules (which is automatically K-injective). For any cochain complex `X`,
`RHom_A(X, R)` is computed by the internal Hom complex `modHomComplex X I` (the `A`-linear
enhancement of Mathlib's `CochainComplex.HomComplex X I`), and `D(D(M))` is computed by
`modHomComplex (modHomComplex M I) I`.

A bounded injective complex `I` is a dualizing complex (Stacks Project Tag 0A7B) if:
1. `I` is strictly bounded and degreewise injective;
2. `I.homology n` is a finitely generated `A`-module for every `n : ℤ`;
3. the canonical homothety map `A[0] → Hom_A^•(I, I)` is an isomorphism in `D(A)`.

The canonical biduality morphism `bidualityMap M I : M ⟶ Hom_A^•(Hom_A^•(M, I), I)` uses the
standard Koszul sign `(-1)^(p * r)` matching Mathlib's `CochainComplex.HomComplex.δ` sign
conventions (Conrad, *Grothendieck Duality and Base Change*).
-/

namespace OMA.S_mo_165582

open CategoryTheory

/-- The internal Hom cochain complex `Hom_A^•(X, Y)` of two cochain complexes of `A`-modules,
endowing `CochainComplex.HomComplex X Y` with its canonical `A`-module structure. -/
noncomputable def modHomComplex {A : Type} [CommRing A]
    (X Y : CochainComplex (ModuleCat.{0} A) ℤ) :
    CochainComplex (ModuleCat.{0} A) ℤ where
  X i := ModuleCat.of A (CochainComplex.HomComplex.Cochain X Y i)
  d i j := ModuleCat.ofHom (CochainComplex.HomComplex.δ_hom A X Y i j)
  shape _ _ hij :=
    ModuleCat.hom_ext <| LinearMap.ext fun z =>
      CochainComplex.HomComplex.δ_shape _ _ hij z
  d_comp_d' _ _ _ _ _ :=
    ModuleCat.hom_ext <| LinearMap.ext fun z =>
      CochainComplex.HomComplex.δ_δ _ _ _ z

/-- The canonical homothety morphism `A[0] ⟶ Hom_A^•(I, I)` sending `a : A` in degree `0` to
multiplication by `a` on `I`. -/
noncomputable def homothetiesMap {A : Type} [CommRing A]
    (I : CochainComplex (ModuleCat.{0} A) ℤ) :
    (HomologicalComplex.single (ModuleCat.{0} A) (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A) ⟶
      modHomComplex I I :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom
      { toFun := fun a => a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)
        map_add' := fun a b => add_smul a b _
        map_smul' := fun r a => by simp [mul_smul] })
    (fun k hk => by
      have hk' : k = 1 := by simpa using hk.symm
      subst hk'
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change CochainComplex.HomComplex.δ 0 1
        (a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) = 0
      rw [CochainComplex.HomComplex.δ_smul]
      have h0 : CochainComplex.HomComplex.δ 0 1
          (CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) = 0 := by
        apply CochainComplex.HomComplex.Cochain.ext
        intro p q hpq
        rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) _ p q hpq p (p + 1)
          (by omega) rfl]
        simp
      rw [h0, smul_zero])

/-- The canonical biduality (evaluation) morphism `M ⟶ Hom_A^•(Hom_A^•(M, I), I)`, sending
`x ∈ M^p` to the degree-`p` cochain `f ↦ (-1)^(p * r) • f(x)` for `f ∈ Hom_A^r(M, I)`. -/
noncomputable def bidualityMap {A : Type} [CommRing A]
    (M I : CochainComplex (ModuleCat.{0} A) ℤ) :
    M ⟶ modHomComplex (modHomComplex M I) I where
  f p := ModuleCat.ofHom
    { toFun := fun x => CochainComplex.HomComplex.Cochain.mk fun r s hrs =>
        ModuleCat.ofHom
          { toFun := fun f => (p * r).negOnePow • (f.v p s (by omega)).hom x
            map_add' := fun f g => by
              rw [CochainComplex.HomComplex.Cochain.add_v, ModuleCat.hom_add,
                LinearMap.add_apply, smul_add]
            map_smul' := fun a f => by
              rw [CochainComplex.HomComplex.Cochain.smul_v, ModuleCat.hom_smul,
                LinearMap.smul_apply, smul_comm]
              rfl }
      map_add' := fun x y => by
        apply CochainComplex.HomComplex.Cochain.ext
        intro r s hrs
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change (p * r).negOnePow • (f.v p s (by omega)).hom (x + y) =
          (p * r).negOnePow • (f.v p s (by omega)).hom x +
          (p * r).negOnePow • (f.v p s (by omega)).hom y
        rw [map_add, smul_add]
      map_smul' := fun a x => by
        apply CochainComplex.HomComplex.Cochain.ext
        intro r s hrs
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change (p * r).negOnePow • (f.v p s (by omega)).hom (a • x) =
          a • ((p * r).negOnePow • (f.v p s (by omega)).hom x)
        rw [map_smul, smul_comm] }
  comm' p q hpq := by
    have hq : p + 1 = q := hpq
    subst hq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply CochainComplex.HomComplex.Cochain.ext
    intro r s hrs
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let α : CochainComplex.HomComplex.Cochain (modHomComplex M I) I p :=
      CochainComplex.HomComplex.Cochain.mk fun r' s' hrs' =>
        ModuleCat.ofHom
          { toFun := fun g => (p * r').negOnePow • (g.v p s' (by omega)).hom x
            map_add' := fun g₁ g₂ => by
              rw [CochainComplex.HomComplex.Cochain.add_v, ModuleCat.hom_add,
                LinearMap.add_apply, smul_add]
            map_smul' := fun a g => by
              rw [CochainComplex.HomComplex.Cochain.smul_v, ModuleCat.hom_smul,
                LinearMap.smul_apply, smul_comm]
              rfl }
    change ModuleCat.Hom.hom ((CochainComplex.HomComplex.δ p (p + 1) α).v r s hrs) f =
      ((p + 1) * r).negOnePow • (f.v (p + 1) s (by omega)).hom ((M.d p (p + 1)).hom x)
    rw [CochainComplex.HomComplex.δ_v p (p + 1) rfl α r s hrs (s - 1) (r + 1) rfl rfl]
    change (I.d (s - 1) s).hom ((p * r).negOnePow • (f.v p (s - 1) (by omega)).hom x) +
      (p + 1).negOnePow • ((p * (r + 1)).negOnePow •
        (((CochainComplex.HomComplex.δ r (r + 1) f).v p s (by omega)).hom x)) =
      ((p + 1) * r).negOnePow • (f.v (p + 1) s (by omega)).hom ((M.d p (p + 1)).hom x)
    rw [CochainComplex.HomComplex.δ_v r (r + 1) rfl f p s (by omega) (s - 1) (p + 1) rfl rfl]
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      Units.smul_def, map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_add, smul_smul]
    have h1 : (((p + 1).negOnePow : ℤˣ) : ℤ) * ((p * (r + 1)).negOnePow : ℤ) =
        -((p * r).negOnePow : ℤ) := by
      have hmul : (p + 1).negOnePow * (p * (r + 1)).negOnePow = -(p * r).negOnePow := by
        rw [← Int.negOnePow_add]
        have heq : p + 1 + p * (r + 1) = p * r + (2 * p + 1) := by ring
        rw [heq, Int.negOnePow_add, Int.negOnePow_odd (2 * p + 1) ⟨p, by ring⟩, mul_neg, mul_one]
      exact_mod_cast hmul
    have h2 : (((p + 1).negOnePow : ℤˣ) : ℤ) * ((p * (r + 1)).negOnePow : ℤ) *
        ((r + 1).negOnePow : ℤ) = (((p + 1) * r).negOnePow : ℤ) := by
      have hmul : (p + 1).negOnePow * (p * (r + 1)).negOnePow * (r + 1).negOnePow =
          ((p + 1) * r).negOnePow := by
        rw [← Int.negOnePow_add, ← Int.negOnePow_add]
        have heq : p + 1 + p * (r + 1) + (r + 1) = (p + 1) * r + 2 * (p + 1) := by ring
        rw [heq, Int.negOnePow_add, Int.negOnePow_even (2 * (p + 1)) ⟨p + 1, by ring⟩, mul_one]
      exact_mod_cast hmul
    rw [h1, ← mul_assoc, h2, neg_smul, add_neg_cancel_left]

/-- A cochain complex `I` of `A`-modules is a bounded injective dualizing complex over `A` if
it is strictly bounded, degreewise injective, has finitely generated cohomology in every degree,
and the canonical homothety map `A[0] ⟶ Hom_A^•(I, I)` is an isomorphism in `D(A)`. -/
def IsDualizingComplex {A : Type} [CommRing A]
    (I : CochainComplex (ModuleCat.{0} A) ℤ) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  (∃ a b : ℤ, I.IsStrictlyGE a ∧ I.IsStrictlyLE b) ∧
  (∀ n : ℤ, Injective (I.X n)) ∧
  (∀ n : ℤ, Module.Finite A (I.homology n)) ∧
  IsIso (DerivedCategory.Q.map (homothetiesMap I))

/-- If `A` is a commutative Noetherian ring, `I` is a dualizing complex over `A`, and `M` is a
bounded cochain complex of `A`-modules whose canonical biduality map `M ⟶ D(D(M))` is an
isomorphism in `D(A)`, must `M` have finitely generated cohomology in every degree? -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A]
      (I : CochainComplex (ModuleCat.{0} A) ℤ),
      IsDualizingComplex I →
      ∀ (M : CochainComplex (ModuleCat.{0} A) ℤ),
        (∃ a b : ℤ, M.IsStrictlyGE a ∧ M.IsStrictlyLE b) →
        (letI := HasDerivedCategory.standard (ModuleCat.{0} A)
         IsIso (DerivedCategory.Q.map (bidualityMap M I))) →
        ∀ n : ℤ, Module.Finite A (M.homology n) := by
  sorry

end OMA.S_mo_165582
