import Mathlib

/-!
# Bass `N^q` Functorial Regularity, Homotopy Invariance, and Normal Crossing Examples

Source: https://mathoverflow.net/questions/223216

This file formalizes the algebraic `N^q` regularity framework displayed in
MathOverflow 223216 for any functor `F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}`
(such as `K_p` on affine schemes `Spec R`, where `X × 𝔸¹` corresponds to `Polynomial R`
and `X × 𝔾_m` corresponds to `LaurentPolynomial R`):
1. Define the Bass `N`-construction recursively:
   - `NFun F 0 := F`,
   - `(NFun F (q + 1)).obj R := ker(i_0^* : (NFun F q).obj (Polynomial R) → (NFun F q).obj R)`,
   where `i_0^*` is induced by evaluation at `0 : R`.
   Prove the canonical splitting
   `F(R[X]) ≃+ F(R) × N¹F(R)`,
   so `N¹F(R) = 0 ↔ F(C : R → R[X])` is bijective.
2. **Exact homotopy-invariance equivalence:** For every functor `F` and every
   commutative ring `R`,
   `(∀ q > 0, Subsingleton ((NFun F q).obj R))`
   if and only if for every `n : ℕ`, the constant-polynomial map
   `F(R) → F(R[X_1, ..., X_n])` is bijective.
3. **Retract and Bass-shift descent:** If `G` is a natural retract of `H`, then
   `Subsingleton ((NFun H q).obj R) → Subsingleton ((NFun G q).obj R)` for all `q`.
   Moreover, `NFun` commutes up to additive equivalence with precomposition by the
   Laurent polynomial functor `R ↦ R[T; T⁻¹]`, so whenever `G` is a natural retract
   of `F(-[T; T⁻¹])`, `N^q`-triviality of `F` on `R[T; T⁻¹]` implies `N^q`-triviality
   of `G` on `R`.
4. **Concrete normal crossing vs non-reduced examples (`unitsFun R := Additive Rˣ`):**
   - For every reduced commutative ring `R`, `N^q unitsFun R` is trivial for all `q > 0`.
   - In particular, the affine normal crossing nodal ring `k[X, Y] ⧸ (X * Y)` over any
     field `k` is reduced and hence `unitsFun`-regular for all `q > 0`, whereas the
     non-reduced dual numbers `k[X] ⧸ (X^2)` have nontrivial `N¹ unitsFun` (witnessed
     by `1 + X · T`).

Conventions:
- Uses `CommRingCat`, `AddCommGrpCat`, `CategoryTheory.Functor`, `Polynomial`,
  `MvPolynomial`, `LaurentPolynomial`, and `IsReduced` from Mathlib.

What is not stated:
- Quillen/Bass-Thomason-Trobaugh algebraic `K`-groups `K_p(X)` for non-affine normal
  crossing varieties (including projective ones), the open question whether strict
  normal crossing varieties are `K_p`-regular for all `p ≤ 0`, and the Bass fundamental
  theorem step deducing `K_p`-regularity of `X × 𝔾_m` from `K_p`-regularity of `X`
  are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_223216

open CategoryTheory

universe u

/-- Polynomial ring endofunctor `R ↦ R[X]` on `CommRingCat.{u}`. -/
noncomputable def polyFunctor : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (Polynomial R)
  map f := CommRingCat.ofHom (Polynomial.mapRingHom f.hom)
  map_id R := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext <;> simp
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext <;> simp

/-- Evaluation at `0 : R` as a morphism `R[X] ⟶ R` in `CommRingCat.{u}`. -/
noncomputable def eval0Hom (R : CommRingCat.{u}) : polyFunctor.obj R ⟶ R :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- Constant polynomial embedding `R ⟶ R[X]` in `CommRingCat.{u}`. -/
noncomputable def constHom (R : CommRingCat.{u}) : R ⟶ polyFunctor.obj R :=
  CommRingCat.ofHom Polynomial.C

/-- Unit `T` in `LaurentPolynomial R`. -/
noncomputable def laurentUnitT (R : Type u) [CommRing R] : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

/-- Functorial ring homomorphism `R[T; T⁻¹] →+* S[T; T⁻¹]` induced by `f : R →+* S`. -/
noncomputable def laurentMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (laurentUnitT S)

/-- Laurent polynomial endofunctor `R ↦ R[T; T⁻¹]` on `CommRingCat.{u}`. -/
noncomputable def laurentFunctor : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (LaurentPolynomial R)
  map f := CommRingCat.ofHom (laurentMap f.hom)
  map_id R := by
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro p
    induction p using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T n a =>
      have hTn : ((laurentUnitT R) ^ n).val = LaurentPolynomial.T n := by
        refine Int.induction_on n (by simp) (fun m ih => ?_) (fun m ih => ?_)
        · rw [zpow_add, zpow_one, Units.val_mul, ih, show (laurentUnitT R).val = LaurentPolynomial.T 1 from rfl, ← LaurentPolynomial.T_add]
        · rw [zpow_sub, zpow_one, Units.val_mul, ih, show ((laurentUnitT R)⁻¹).val = LaurentPolynomial.T (-1) from rfl, ← LaurentPolynomial.T_add]; rfl
      rw [map_mul, map_mul]
      simp [laurentMap, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hTn]
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro p
    induction p using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T n a =>
      have hTn : ∀ {T : Type u} [CommRing T], ((laurentUnitT T) ^ n).val = LaurentPolynomial.T n := by
        intro T _
        refine Int.induction_on n (by simp) (fun m ih => ?_) (fun m ih => ?_)
        · rw [zpow_add, zpow_one, Units.val_mul, ih, show (laurentUnitT T).val = LaurentPolynomial.T 1 from rfl, ← LaurentPolynomial.T_add]
        · rw [zpow_sub, zpow_one, Units.val_mul, ih, show ((laurentUnitT T)⁻¹).val = LaurentPolynomial.T (-1) from rfl, ← LaurentPolynomial.T_add]; rfl
      rw [map_mul, map_mul]
      change (laurentMap (g.hom.comp f.hom)) (LaurentPolynomial.C a) *
          (laurentMap (g.hom.comp f.hom)) (LaurentPolynomial.T n) =
        (laurentMap g.hom) ((laurentMap f.hom) (LaurentPolynomial.C a)) *
          (laurentMap g.hom) ((laurentMap f.hom) (LaurentPolynomial.T n))
      simp [laurentMap, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hTn]

/-- One step of the Bass `N`-construction: `NF(R) = ker(i_0^* : F(R[X]) → F(R))`. -/
noncomputable def NStep (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (F.map (eval0Hom R)).hom.ker
  map {R S} f :=
    AddCommGrpCat.ofHom
      { toFun := fun x =>
          ⟨F.map (polyFunctor.map f) x.1, by
            change F.map (eval0Hom S) (F.map (polyFunctor.map f) x.1) = 0
            have hcomm : polyFunctor.map f ≫ eval0Hom S = eval0Hom R ≫ f := by
              apply CommRingCat.hom_ext
              apply Polynomial.ringHom_ext
              · intro r; simp [polyFunctor, eval0Hom]
              · simp [polyFunctor, eval0Hom]
            have hmap := congrArg (fun φ : F.obj (polyFunctor.obj R) ⟶ F.obj S => φ x.1)
              (by rw [← F.map_comp, hcomm, F.map_comp] :
                F.map (polyFunctor.map f) ≫ F.map (eval0Hom S) =
                F.map (eval0Hom R) ≫ F.map f)
            change F.map (eval0Hom S) (F.map (polyFunctor.map f) x.1) =
              F.map f (F.map (eval0Hom R) x.1) at hmap
            rw [hmap, show F.map (eval0Hom R) x.1 = 0 from x.2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  map_id R := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change F.map (polyFunctor.map (𝟙 R)) x.1 = x.1
    rw [polyFunctor.map_id, F.map_id]
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change F.map (polyFunctor.map (f ≫ g)) x.1 =
      F.map (polyFunctor.map g) (F.map (polyFunctor.map f) x.1)
    rw [polyFunctor.map_comp, F.map_comp]
    rfl

/-- Iterated Bass functor `N^q F`. -/
noncomputable def NFun (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    ℕ → (CommRingCat.{u} ⥤ AddCommGrpCat.{u})
  | 0 => F
  | q + 1 => NStep (NFun F q)

/-- Underlying element in `F(R[X])` of a class in `N¹F(R)`. -/
def N1toF (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (R : CommRingCat.{u})
    (b : (NFun F 1).obj R) : F.obj (polyFunctor.obj R) := b.1

/-- The units functor `R ↦ Additive Rˣ` on `CommRingCat.{u}`. -/
def unitsFun : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive
  map_id R := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact congrArg Additive.ofMul (Units.ext rfl)
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact congrArg Additive.ofMul (Units.ext rfl)

/-- Splitting of `F(R[X])`, exact equivalence between `N^q`-regularity and homotopy
invariance in all polynomial variables, retract and Laurent-shift descent for `N^q`,
and reduced normal crossing vs non-reduced dual-number examples for `unitsFun`. -/
theorem main : (∀ (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (R : CommRingCat.{u}), (∃ e : F.obj (polyFunctor.obj R) ≃+ F.obj R × (NFun F 1).obj R, (∀ x, (e x).1 = F.map (eval0Hom R) x) ∧ (∀ a b, e.symm (a, b) = F.map (constHom R) a + N1toF F R b)) ∧ (Subsingleton ((NFun F 1).obj R) ↔ Function.Bijective (F.map (constHom R)).hom)) ∧ (∀ (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (R : CommRingCat.{u}), (∀ q : ℕ, 0 < q → Subsingleton ((NFun F q).obj R)) ↔ (∀ n : ℕ, Function.Bijective (F.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))).hom)) ∧ (∀ (G H : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (s : G ⟶ H) (d : H ⟶ G), s ≫ d = 𝟙 G → ∀ (q : ℕ) (R : CommRingCat.{u}), Subsingleton ((NFun H q).obj R) → Subsingleton ((NFun G q).obj R)) ∧ (∀ (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (q : ℕ) (R : CommRingCat.{u}), Nonempty ((NFun (laurentFunctor ⋙ F) q).obj R ≃+ (NFun F q).obj (laurentFunctor.obj R))) ∧ (∀ (F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (s : G ⟶ laurentFunctor ⋙ F) (d : laurentFunctor ⋙ F ⟶ G), s ≫ d = 𝟙 G → ∀ (R : CommRingCat.{u}), (∀ q : ℕ, 0 < q → Subsingleton ((NFun F q).obj (laurentFunctor.obj R))) → (∀ q : ℕ, 0 < q → Subsingleton ((NFun G q).obj R))) ∧ (∀ (R : Type u) [CommRing R] [IsReduced R] (q : ℕ), 0 < q → Subsingleton ((NFun unitsFun q).obj (CommRingCat.of R))) ∧ ∀ (k : Type u) [Field k], IsReduced (MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}) ∧ (∀ q : ℕ, 0 < q → Subsingleton ((NFun unitsFun q).obj (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})))) ∧ Nontrivial ((NFun unitsFun 1).obj (CommRingCat.of (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 2}))) := by sorry

end OMA.S_mo_223216