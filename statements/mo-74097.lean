import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Alternative Approaches to the Universal Coefficient Theorem (MO 74097)

Let `R` be a principal ideal domain with fraction field `Q = FractionRing R`, and let `I` be the
two-term injective resolution `0 → Q → Q/R → 0` concentrated in degrees `0` and `1` with
coaugmentation `R → I`. For a cochain complex `A` of free `R`-modules (`d^n : A^n → A^{n+1}`) and
any `n : ℤ` (corresponding to cohomological degree `i = -(n + 1)`, so `-i = n + 1` and
`-i + 1 = n + 2`), we formalize the direct homological algebra derivation of the Universal
Coefficient Theorem formula

  `H^i(Hom*(A, R)) ≃ₗ[R] Hom_R(H^{-i}(A), R) × Hom_R(T^{-i+1}(A), Q/R)`

from the coaugmentation `Hom*(A, R) → Hom*(A, I)`:
1. The coaugmentation induces an `R`-linear isomorphism `H^i(Hom*(A, R)) ≃ H^i(Hom*(A, I))`.
2. The canonical evaluation map `evalMap : H^i(Hom*(A, I)) → Hom_R(H^{-i}(A), R)` is surjective.
3. On `ker(evalMap)`, when `H^{-i+1}(A)` is finitely generated, there is an `R`-linear isomorphism
   `ψ : ker(evalMap) ≃ₗ[R] Hom_R(T^{-i+1}(A), Q/R)` given explicitly by the torsion pairing
   `[f, g], [w] ↦ g(w) + π(r⁻¹ · f(x))` whenever `r ∈ R \ {0}` and `r • w = d(x)`.
4. When `H^{-i}(A)` and `H^{-i+1}(A)` are finitely generated, the resulting short exact sequence
   splits, yielding an `R`-linear isomorphism
   `H^i(Hom*(A, R)) ≃ₗ[R] Hom_R(H^{-i}(A), R) × Hom_R(T^{-i+1}(A), Q/R)`.
-/

namespace OMA.S_mo_74097

/-- Canonical `R`-linear inclusion `R → FractionRing R`. -/
noncomputable def inclR (R : Type) [CommRing R] [IsDomain R] : R →ₗ[R] FractionRing R :=
  Algebra.linearMap R (FractionRing R)

/-- `R` viewed as an `R`-submodule of `FractionRing R`. -/
noncomputable def rSubQ (R : Type) [CommRing R] [IsDomain R] : Submodule R (FractionRing R) :=
  LinearMap.range (inclR R)

/-- The quotient `R`-module `Q(R) / R`. -/
abbrev QModR (R : Type) [CommRing R] [IsDomain R] : Type :=
  FractionRing R ⧸ rSubQ R

/-- Canonical projection `π : Q(R) → Q(R)/R`. -/
noncomputable def projQ (R : Type) [CommRing R] [IsDomain R] : FractionRing R →ₗ[R] QModR R :=
  (rSubQ R).mkQ

/-- A `ℤ`-graded cochain complex of `R`-modules (`d^n : X^n → X^{n+1}`). -/
structure CochainComplexR (R : Type) [CommRing R] where
  X : ℤ → Type
  addCommGroup : ∀ n : ℤ, AddCommGroup (X n)
  module : ∀ n : ℤ, @Module R (X n) _ (addCommGroup n).toAddCommMonoid
  d : ∀ n : ℤ, @LinearMap R R _ _ (RingHom.id R) (X n) (X (n + 1))
    (addCommGroup n).toAddCommMonoid (addCommGroup (n + 1)).toAddCommMonoid
    (module n) (module (n + 1))
  d_comp_d : ∀ (n : ℤ) (x : X n), d (n + 1) (d n x) = 0

instance {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) : AddCommGroup (A.X n) :=
  A.addCommGroup n

instance {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) : Module R (A.X n) :=
  A.module n

/-- Cocycle submodule `Z^m(A) = ker(d^m : A^m → A^{m+1})`. -/
def cocycles {R : Type} [CommRing R] (A : CochainComplexR R) (m : ℤ) : Submodule R (A.X m) :=
  LinearMap.ker (A.d m)

/-- Coboundary map `A^n →ₗ[R] Z^{n+1}(A)`. -/
def coboundaryIntoZ {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    A.X n →ₗ[R] cocycles A (n + 1) where
  toFun x := ⟨A.d n x, A.d_comp_d n x⟩
  map_add' x y := Subtype.ext (map_add (A.d n) x y)
  map_smul' r x := Subtype.ext (map_smul (A.d n) r x)

/-- Coboundary submodule `B^{n+1}(A) = im(d^n) ≤ Z^{n+1}(A)`. -/
def coboundaries {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    Submodule R (cocycles A (n + 1)) :=
  LinearMap.range (coboundaryIntoZ A n)

/-- Cohomology `R`-module `H^{n+1}(A) = Z^{n+1}(A) / B^{n+1}(A)`. -/
abbrev Cohom {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) : Type :=
  cocycles A (n + 1) ⧸ coboundaries A n

/-- Torsion submodule `T^{n+1}(A) ≤ H^{n+1}(A)`. -/
def TorsionCohom {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    Submodule R (Cohom A n) :=
  Submodule.torsion R (Cohom A n)

/-- Cochains in `Hom*(A, R)` at degree `-m`: `Hom_R(A^m, R)`. -/
abbrev HomR {R : Type} [CommRing R] (A : CochainComplexR R) (m : ℤ) : Type :=
  A.X m →ₗ[R] R

/-- Differential `Hom_R(A^{n+1}, R) →ₗ[R] Hom_R(A^n, R)`, `f ↦ -(f ∘ d^n)`. -/
def homRDiff {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    HomR A (n + 1) →ₗ[R] HomR A n where
  toFun f := -(f.comp (A.d n))
  map_add' f₁ f₂ := by ext x; simp [add_comm]
  map_smul' r f := by ext x; simp

/-- Cocycles `Z^{-(n+1)}(Hom*(A, R)) = ker(homRDiff A n)`. -/
structure HomRCocycle {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) : Type where
  val : HomR A (n + 1)
  isCocycle : homRDiff A n val = 0

instance {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    AddCommGroup (HomRCocycle A n) :=
  let addFn : HomRCocycle A n → HomRCocycle A n → HomRCocycle A n :=
    fun a b => ⟨a.1 + b.1, by rw [map_add, a.2, b.2, add_zero]⟩
  let zeroEl : HomRCocycle A n := ⟨0, map_zero _⟩
  let negFn : HomRCocycle A n → HomRCocycle A n :=
    fun a => ⟨-a.1, by rw [map_neg, a.2, neg_zero]⟩
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun a b c => (HomRCocycle.mk.injEq _ _ _ _).mpr (add_assoc a.1 b.1 c.1)
    zero_add := fun a => (HomRCocycle.mk.injEq _ _ _ _).mpr (zero_add a.1)
    add_zero := fun a => (HomRCocycle.mk.injEq _ _ _ _).mpr (add_zero a.1)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    neg_add_cancel := fun a => (HomRCocycle.mk.injEq _ _ _ _).mpr (neg_add_cancel a.1)
    add_comm := fun a b => (HomRCocycle.mk.injEq _ _ _ _).mpr (add_comm a.1 b.1) }

instance {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    Module R (HomRCocycle A n) where
  smul r a := ⟨r • a.1, by rw [map_smul, a.2, smul_zero]⟩
  one_smul a := (HomRCocycle.mk.injEq _ _ _ _).mpr (one_smul R a.1)
  mul_smul r s a := (HomRCocycle.mk.injEq _ _ _ _).mpr (mul_smul r s a.1)
  smul_zero r := (HomRCocycle.mk.injEq _ _ _ _).mpr (smul_zero r)
  smul_add r a b := (HomRCocycle.mk.injEq _ _ _ _).mpr (smul_add r a.1 b.1)
  add_smul r s a := (HomRCocycle.mk.injEq _ _ _ _).mpr (add_smul r s a.1)
  zero_smul a := (HomRCocycle.mk.injEq _ _ _ _).mpr (zero_smul R a.1)

/-- Coboundary map `Hom_R(A^{n+2}, R) →ₗ[R] Z^{-(n+1)}(Hom*(A, R))`. -/
def homRCoboundaryMap {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    HomR A (n + 1 + 1) →ₗ[R] HomRCocycle A n where
  toFun f := ⟨homRDiff A (n + 1) f, by
    ext x
    simp only [homRDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, A.d_comp_d n x, map_zero, neg_zero]⟩
  map_add' f₁ f₂ := (HomRCocycle.mk.injEq _ _ _ _).mpr (map_add (homRDiff A (n + 1)) f₁ f₂)
  map_smul' r f := (HomRCocycle.mk.injEq _ _ _ _).mpr (map_smul (homRDiff A (n + 1)) r f)

/-- Cohomology `H^{-(n+1)}(Hom*(A, R))`. -/
abbrev HomRCohom {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) : Type :=
  HomRCocycle A n ⧸ LinearMap.range (homRCoboundaryMap A n)

/-- Cochains in `Hom*(A, I)` at degree `-m`: pairs `(f : A^m → Q, g : A^{m+1} → Q/R)`. -/
abbrev HomI {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R) (m : ℤ) : Type :=
  (A.X m →ₗ[R] FractionRing R) × (A.X (m + 1) →ₗ[R] QModR R)

/-- Differential `D : HomI A (n + 1) →ₗ[R] HomI A n`,
    `D(f, g) = (-(f ∘ d^n), π ∘ f + g ∘ d^{n+1})`. -/
noncomputable def homIDiff {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R) (n : ℤ) :
    HomI A (n + 1) →ₗ[R] HomI A n where
  toFun fg := (-(fg.1.comp (A.d n)), (projQ R).comp fg.1 + fg.2.comp (A.d (n + 1)))
  map_add' a b := by
    apply Prod.ext
    · ext x; simp [add_comm]
    · ext x; simp [add_assoc, add_left_comm]
  map_smul' r a := by
    apply Prod.ext
    · ext x; simp
    · ext x; simp

/-- Cocycles `Z^{-(n+1)}(Hom*(A, I)) = ker(homIDiff A n)`. -/
structure HomICocycle {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R)
    (n : ℤ) : Type where
  val : HomI A (n + 1)
  isCocycle : homIDiff A n val = 0

noncomputable instance {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R) (n : ℤ) :
    AddCommGroup (HomICocycle A n) :=
  let addFn : HomICocycle A n → HomICocycle A n → HomICocycle A n :=
    fun a b => ⟨a.1 + b.1, by rw [map_add, a.2, b.2, add_zero]⟩
  let zeroEl : HomICocycle A n := ⟨0, map_zero _⟩
  let negFn : HomICocycle A n → HomICocycle A n :=
    fun a => ⟨-a.1, by rw [map_neg, a.2, neg_zero]⟩
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun a b c => (HomICocycle.mk.injEq _ _ _ _).mpr (add_assoc a.1 b.1 c.1)
    zero_add := fun a => (HomICocycle.mk.injEq _ _ _ _).mpr (zero_add a.1)
    add_zero := fun a => (HomICocycle.mk.injEq _ _ _ _).mpr (add_zero a.1)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    neg_add_cancel := fun a => (HomICocycle.mk.injEq _ _ _ _).mpr (neg_add_cancel a.1)
    add_comm := fun a b => (HomICocycle.mk.injEq _ _ _ _).mpr (add_comm a.1 b.1) }

noncomputable instance {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R) (n : ℤ) :
    Module R (HomICocycle A n) where
  smul r a := ⟨r • a.1, by rw [map_smul, a.2, smul_zero]⟩
  one_smul a := (HomICocycle.mk.injEq _ _ _ _).mpr (one_smul R a.1)
  mul_smul r s a := (HomICocycle.mk.injEq _ _ _ _).mpr (mul_smul r s a.1)
  smul_zero r := (HomICocycle.mk.injEq _ _ _ _).mpr (smul_zero r)
  smul_add r a b := (HomICocycle.mk.injEq _ _ _ _).mpr (smul_add r a.1 b.1)
  add_smul r s a := (HomICocycle.mk.injEq _ _ _ _).mpr (add_smul r s a.1)
  zero_smul a := (HomICocycle.mk.injEq _ _ _ _).mpr (zero_smul R a.1)

/-- Coboundary map `HomI A (n + 2) →ₗ[R] Z^{-(n+1)}(Hom*(A, I))`. -/
noncomputable def homICoboundaryMap {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) : HomI A (n + 1 + 1) →ₗ[R] HomICocycle A n where
  toFun fg := ⟨homIDiff A (n + 1) fg, by
    apply Prod.ext
    · ext x
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.comp_apply, Prod.fst_zero, LinearMap.zero_apply, A.d_comp_d n x, map_zero,
        neg_zero]
    · ext x
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.neg_apply, Prod.snd_zero, LinearMap.zero_apply,
        A.d_comp_d (n + 1) x, map_zero, add_zero, map_neg, neg_add_cancel]⟩
  map_add' a b := (HomICocycle.mk.injEq _ _ _ _).mpr (map_add (homIDiff A (n + 1)) a b)
  map_smul' r a := (HomICocycle.mk.injEq _ _ _ _).mpr (map_smul (homIDiff A (n + 1)) r a)

/-- Cohomology `H^{-(n+1)}(Hom*(A, I))`. -/
abbrev HomICohom {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R) (n : ℤ) : Type :=
  HomICocycle A n ⧸ LinearMap.range (homICoboundaryMap A n)

/-- Coaugmentation map on cochains `HomR A m →ₗ[R] HomI A m`, `f ↦ (inclR ∘ f, 0)`. -/
noncomputable def coaugCochain {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R)
    (m : ℤ) : HomR A m →ₗ[R] HomI A m where
  toFun f := ((inclR R).comp f, 0)
  map_add' f₁ f₂ := by
    apply Prod.ext
    · ext x; simp
    · ext x; simp
  map_smul' r f := by
    apply Prod.ext
    · ext x; exact map_smul (inclR R) r (f x)
    · ext x; simp

/-- Coaugmentation map on cohomology `H^{-(n+1)}(Hom*(A, R)) →ₗ[R] H^{-(n+1)}(Hom*(A, I))`. -/
noncomputable def coaugCohom {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R)
    (n : ℤ) : HomRCohom A n →ₗ[R] HomICohom A n :=
  let fMap : HomRCocycle A n →ₗ[R] HomICocycle A n :=
    { toFun := fun c => ⟨coaugCochain A (n + 1) c.1, by
        have hc : homRDiff A n c.1 = 0 := c.2
        change homIDiff A n ((inclR R).comp c.1, 0) = 0
        apply Prod.ext
        · ext x
          have hx := LinearMap.congr_fun hc x
          simp only [homIDiff, homRDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
            LinearMap.comp_apply, Prod.fst_zero, LinearMap.zero_apply, neg_eq_zero] at hx ⊢
          rw [hx, map_zero]
        · ext x
          simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            LinearMap.comp_apply, Prod.snd_zero, LinearMap.zero_apply, add_zero]
          exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mpr ⟨c.1 x, rfl⟩⟩
      map_add' := fun a b =>
        (HomICocycle.mk.injEq _ _ _ _).mpr (map_add (coaugCochain A (n + 1)) a.1 b.1)
      map_smul' := fun r a =>
        (HomICocycle.mk.injEq _ _ _ _).mpr (map_smul (coaugCochain A (n + 1)) r a.1) }
  Submodule.liftQ (LinearMap.range (homRCoboundaryMap A n))
    ((LinearMap.range (homICoboundaryMap A n)).mkQ.comp fMap)
    (by
      rintro c ⟨h, rfl⟩
      change (LinearMap.range (homICoboundaryMap A n)).mkQ _ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨coaugCochain A (n + 1 + 1) h, (HomICocycle.mk.injEq _ _ _ _).mpr ?_⟩
      apply Prod.ext
      · ext x
        change -(inclR R (h (A.d (n + 1) x))) = inclR R (-(h (A.d (n + 1) x)))
        rw [map_neg]
      · ext x
        change projQ R (inclR R (h x)) + (0 : A.X (n + 1 + 1 + 1) →ₗ[R] QModR R) (A.d (n + 1 + 1) x) = 0
        rw [LinearMap.zero_apply, add_zero]
        exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mpr ⟨h x, rfl⟩)

/-- Canonical evaluation map `H^{-(n+1)}(Hom*(A, I)) →ₗ[R] Hom_R(H^{n+1}(A), R)` sending `[f, g]`
    to `[z] ↦ f(z)` (pulled back uniquely along `inclR : R ↪ Q(R)`). -/
noncomputable def evalMap {R : Type} [CommRing R] [IsDomain R] (A : CochainComplexR R) (n : ℤ) :
    HomICohom A n →ₗ[R] (Cohom A n →ₗ[R] R) :=
  let memR : ∀ (c : HomICocycle A n) (z : cocycles A (n + 1)),
      ∃ r : R, inclR R r = c.1.1 z.1 := fun c z => by
    have hc : homIDiff A n c.1 = 0 := c.2
    have h2 := LinearMap.congr_fun (congrArg Prod.snd hc) z.1
    simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Prod.snd_zero] at h2
    have hz : A.d (n + 1) z.1 = 0 := z.2
    rw [hz, map_zero, add_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mp h2
  let evalCocycle : HomICocycle A n →ₗ[R] (Cohom A n →ₗ[R] R) :=
    { toFun := fun c =>
        let zMap : cocycles A (n + 1) →ₗ[R] R :=
          { toFun := fun z => Classical.choose (memR c z)
            map_add' := fun z₁ z₂ => by
              apply IsFractionRing.injective R (FractionRing R)
              change inclR R (Classical.choose (memR c (z₁ + z₂))) =
                inclR R (Classical.choose (memR c z₁) + Classical.choose (memR c z₂))
              rw [map_add (inclR R), Classical.choose_spec (memR c (z₁ + z₂)),
                Classical.choose_spec (memR c z₁), Classical.choose_spec (memR c z₂)]
              exact map_add c.1.1 z₁.1 z₂.1
            map_smul' := fun r z => by
              apply IsFractionRing.injective R (FractionRing R)
              change inclR R (Classical.choose (memR c (r • z))) =
                inclR R (r • Classical.choose (memR c z))
              rw [map_smul (inclR R), Classical.choose_spec (memR c (r • z)),
                Classical.choose_spec (memR c z)]
              exact map_smul c.1.1 r z.1 }
        Submodule.liftQ (coboundaries A n) zMap (by
          rintro z ⟨y, rfl⟩
          simp only [LinearMap.mem_ker]
          apply IsFractionRing.injective R (FractionRing R)
          change inclR R (Classical.choose (memR c (coboundaryIntoZ A n y))) = inclR R 0
          rw [map_zero, Classical.choose_spec (memR c (coboundaryIntoZ A n y))]
          have hc : homIDiff A n c.1 = 0 := c.2
          have h1 := LinearMap.congr_fun (congrArg Prod.fst hc) y
          simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
            LinearMap.comp_apply, LinearMap.zero_apply, Prod.fst_zero, neg_eq_zero] at h1
          exact h1)
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext; intro q; refine Quotient.inductionOn' q fun z => ?_
        apply IsFractionRing.injective R (FractionRing R)
        change inclR R (Classical.choose (memR (c₁ + c₂) z)) =
          inclR R (Classical.choose (memR c₁ z) + Classical.choose (memR c₂ z))
        rw [map_add (inclR R), Classical.choose_spec (memR (c₁ + c₂) z),
          Classical.choose_spec (memR c₁ z), Classical.choose_spec (memR c₂ z)]
        rfl
      map_smul' := fun r c => by
        apply LinearMap.ext; intro q; refine Quotient.inductionOn' q fun z => ?_
        apply IsFractionRing.injective R (FractionRing R)
        change inclR R (Classical.choose (memR (r • c) z)) =
          inclR R (r • Classical.choose (memR c z))
        rw [map_smul (inclR R), Classical.choose_spec (memR (r • c) z),
          Classical.choose_spec (memR c z)]
        rfl }
  Submodule.liftQ (LinearMap.range (homICoboundaryMap A n)) evalCocycle (by
    rintro c ⟨hk, rfl⟩
    simp only [LinearMap.mem_ker]
    apply LinearMap.ext; intro q; refine Quotient.inductionOn' q fun z => ?_
    apply IsFractionRing.injective R (FractionRing R)
    change inclR R (Classical.choose (memR (homICoboundaryMap A n hk) z)) = inclR R 0
    rw [map_zero (inclR R), Classical.choose_spec (memR (homICoboundaryMap A n hk) z)]
    have hz : A.d (n + 1) z.1 = 0 := z.2
    simp only [homICoboundaryMap, homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      LinearMap.comp_apply, hz, map_zero, neg_zero])

/-- Main theorem (MO 74097): direct derivation of the Universal Coefficient Theorem formula
    `H^{-(n+1)}(Hom*(A, R)) ≃ₗ[R] Hom_R(H^{n+1}(A), R) × Hom_R(T^{n+2}(A), Q/R)` via the two-term
    injective resolution `I = (0 → Q(R) → Q(R)/R → 0)` of a PID `R`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      (A : CochainComplexR R) (_ : ∀ m : ℤ, Module.Free R (A.X m)) (n : ℤ),
      Function.Bijective (coaugCohom A n) ∧
      Function.Surjective (evalMap A n) ∧
      (Module.Finite R (Cohom A (n + 1)) →
        ∃ ψ : LinearMap.ker (evalMap A n) ≃ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R),
          ∀ (c : HomICocycle A n)
            (hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n))
            (w : cocycles A (n + 1 + 1))
            (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
            (r : R) (_ : r ≠ 0) (x : A.X (n + 1)),
            r • w.1 = A.d (n + 1) x →
            ψ ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩
              ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
              c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x)) ∧
      (Module.Finite R (Cohom A n) → Module.Finite R (Cohom A (n + 1)) →
        Nonempty (HomRCohom A n ≃ₗ[R]
          (Cohom A n →ₗ[R] R) × (TorsionCohom A (n + 1) →ₗ[R] QModR R))) := by
  sorry

end OMA.S_mo_74097
