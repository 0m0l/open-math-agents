import Mathlib

/-!
# Frobenius on the local cohomology in the purity argument

Source: https://mathoverflow.net/questions/282255

In the inductive step, let `A` be a Noetherian local ring of prime characteristic
`p`, with flat Frobenius, and let `B` be an (A)-algebra that is étale over the
punctured spectrum. If `x₁, …, xₙ` generate the maximal ideal, cover that
spectrum by the principal opens `D(xⱼ)`. On each nonempty intersection the
corresponding localization of `B` is étale over `A`, since the localization of
`A` is itself étale over `A`.

For `i ≥ 2`, compute the relevant local cohomology in degree `i - 1` of the
unaugmented Čech complex on this cover. Its Frobenius base change is isomorphic
to itself, via the comparison induced on sections by `a ⊗ b ↦ a * b^p`.
Flatness of Frobenius is the regularity input here. Étaleness on the cover is
the input that makes the relative Frobenius invertible.
-/

namespace OMA.S_mo_282255

open CategoryTheory SimplexCategory
open scoped BigOperators

universe u

noncomputable section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Elements inverted on an intersection of members of the cover. -/
def denominator {n m : ℕ} (x : Fin n → A) (t : Fin (m + 1) → Fin n) : B :=
  ∏ k ∈ Finset.univ.image t, algebraMap A B (x k)

abbrev Chart {n m : ℕ} (x : Fin n → A) (t : Fin (m + 1) → Fin n) :=
  Localization.Away (denominator (B := B) x t)

def denominatorUnit {n : ℕ} (x : Fin n → A) {s t : SimplexCategory}
    (f : s ⟶ t) (j : Fin (t.len + 1) → Fin n) :
    IsUnit (algebraMap B (Chart (B := B) x j) (denominator (B := B) x (j ∘ f.toOrderHom))) := by
  apply IsLocalization.Away.isUnit_of_dvd (denominator (B := B) x j)
  apply Finset.prod_dvd_prod_of_subset
  intro k hk
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_image.mpr ⟨f.toOrderHom i, Finset.mem_univ _, rfl⟩

/-- Restriction from a tuple pulled back along a simplex map to the full tuple. -/
def restrictChart {n : ℕ} (x : Fin n → A) {s t : SimplexCategory}
    (f : s ⟶ t) (j : Fin (t.len + 1) → Fin n) :
    Chart (B := B) x (j ∘ f.toOrderHom) →ₐ[A] Chart (B := B) x j :=
  IsLocalization.Away.liftAlgHom (denominator (B := B) x (j ∘ f.toOrderHom))
    (f := IsScalarTower.toAlgHom A B (Chart (B := B) x j)) (denominatorUnit (B := B) x f j)

def restrictChart_algebraMap {n : ℕ} (x : Fin n → A) {s t : SimplexCategory}
    (f : s ⟶ t) (j : Fin (t.len + 1) → Fin n) (b : B) :
    restrictChart (B := B) x f j (algebraMap B (Chart (B := B) x (j ∘ f.toOrderHom)) b) =
      algebraMap B (Chart (B := B) x j) b := by
  exact IsLocalization.Away.lift_eq
    (S := Chart (B := B) x (j ∘ f.toOrderHom))
    (denominator (B := B) x (j ∘ f.toOrderHom)) (denominatorUnit (B := B) x f j) b

set_option maxHeartbeats 1000000 in
/-- The cosimplicial module of sections on the Čech nerve of the cover. -/
def cechSections {n : ℕ} (x : Fin n → A) : CosimplicialObject (ModuleCat.{u} A) where
  obj t := ModuleCat.of A (∀ j : Fin (t.len + 1) → Fin n, Chart (B := B) x j)
  map f := ModuleCat.ofHom <| LinearMap.pi fun j =>
    (restrictChart (B := B) x f j).toLinearMap ∘ₗ LinearMap.proj (j ∘ f.toOrderHom)
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext j
    change restrictChart (B := B) x (𝟙 t) j (v j) = v j
    have e : restrictChart (B := B) x (𝟙 t) j = AlgHom.id A _ := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers
        (denominator (B := B) x (j ∘ (𝟙 t : t ⟶ t).toOrderHom)))
      ext1 b
      exact restrictChart_algebraMap x (𝟙 t) j b
    rw [e]
    rfl
  map_comp {s t v} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    funext j
    change restrictChart (B := B) x (f ≫ g) j (w (j ∘ (f ≫ g).toOrderHom)) =
      restrictChart (B := B) x g j
        (restrictChart (B := B) x f (j ∘ g.toOrderHom) (w ((j ∘ g.toOrderHom) ∘ f.toOrderHom)))
    have e : restrictChart (B := B) x (f ≫ g) j =
        (restrictChart (B := B) x g j).comp (restrictChart (B := B) x f (j ∘ g.toOrderHom)) := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (B := B) x (j ∘ (f ≫ g).toOrderHom)))
      ext1 b
      change restrictChart (B := B) x (f ≫ g) j (algebraMap B _ b) =
        restrictChart (B := B) x g j (restrictChart (B := B) x f (j ∘ g.toOrderHom)
          (algebraMap B _ b))
      rw [restrictChart_algebraMap, restrictChart_algebraMap, restrictChart_algebraMap]
    exact DFunLike.congr_fun e _

/-- The unaugmented Čech cochain complex of the principal-open cover. -/
abbrev cech {n : ℕ} (x : Fin n → A) :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} A)).obj
    (cechSections (B := B) x)

variable (p : ℕ) [Fact p.Prime] [CharP A p]

/-- The map `b ↦ b^p` on any (A)-algebra, including the zero ring. -/
def powerFrobenius (C : Type u) [CommRing C] [Algebra A C] : C →+* C where
  toFun b := b ^ p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_one' := one_pow p
  map_mul' b c := mul_pow b c p
  map_add' b c := by
    cases subsingleton_or_nontrivial C with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      have hp : ringChar C ∣ p := CharP.dvd_of_ringHom (algebraMap A C) p (ringChar C)
      have hc : ringChar C = p :=
        ((Nat.dvd_prime (Fact.out : p.Prime)).mp hp).resolve_left (CharP.ringChar_ne_one (R := C))
      letI : CharP C p := hc ▸ ringChar.charP C
      letI : ExpChar C p := .prime Fact.out
      exact add_pow_expChar b c p

abbrev Fr : A →+* A := frobenius A p

/-- The Frobenius on sections viewed as a map into the restricted module. -/
def sectionsFrobenius (C : Type u) [CommRing C] [Algebra A C] :
    ModuleCat.of A C ⟶ (ModuleCat.restrictScalars (Fr (A := A) p)).obj (ModuleCat.of A C) :=
  let M := ModuleCat.of A C
  let N := (ModuleCat.restrictScalars (Fr (A := A) p)).obj M
  let f : M →ₗ[A] N :=
    { toFun := powerFrobenius (A := A) p C
      map_add' := (powerFrobenius (A := A) p C).map_add
      map_smul' := by
        intro a b
        change (powerFrobenius (A := A) p C) (a • (b : C)) =
          (Fr (A := A) p a) • (powerFrobenius (A := A) p C b)
        simp only [Algebra.smul_def, map_mul]
        change (algebraMap A C a) ^ p * b ^ p = algebraMap A C (a ^ p) * b ^ p
        rw [map_pow] }
  ConcreteCategory.ofHom (C := ModuleCat A) (X := M) (Y := N) f

/-- Linearized Frobenius, given on pure tensors by `a ⊗ b ↦ a * b^p`. -/
def relativeSections (C : Type u) [CommRing C] [Algebra A C] :
    (ModuleCat.extendScalars (Fr (A := A) p)).obj (ModuleCat.of A C) ⟶ ModuleCat.of A C :=
  ((ModuleCat.extendRestrictScalarsAdj (Fr (A := A) p)).homEquiv _ _).symm
    (sectionsFrobenius p C)

/-- Flat Frobenius gives the indicated isomorphism on positive cohomology of the
punctured spectrum, using its Čech model. -/
theorem main :
    ∀ [IsNoetherianRing A] [IsLocalRing A] {n : ℕ} (x : Fin n → A)
    (_cover : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A)
    (flat : (Fr (A := A) p).Flat)
    (etale : ∀ (m : ℕ) (j : Fin (m + 1) → Fin n), Algebra.Etale A (Chart (B := B) x j))
    (k : ℕ),
    Nonempty (((ModuleCat.extendScalars (Fr (A := A) p)).obj
      ((cech (B := B) x).homology (k + 1))) ≅ (cech (B := B) x).homology (k + 1)) := by sorry

end

end OMA.S_mo_282255
