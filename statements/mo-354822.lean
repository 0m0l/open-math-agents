import Mathlib

/-!
# The theta functional and the rational splitting of the metaplectic double cover

Monty asks whether the adelic metaplectic double cover splits over the rational
symplectic group. In the final comment Monty asks how Weil's theta functional
implies that splitting. Here the conclusion is a group homomorphism lifting
the diagonal embedding of rational symplectic matrices.
https://mathoverflow.net/questions/354822#comment892269_354822

The title specifies the full adele ring of a global field and the rank
parameter `n` through `Sp(2n)`. We use number fields and function fields over
finite fields. Finite places are normalized discrete valuations, and the
finite adeles are the restricted product of their completions with respect
to their valuation rings. The full adeles include the infinite completions.
The global field package records the finiteness of the infinite places and
of the poles of each field element. The diagonal embedding applies the
local embeddings entry by entry.
https://mathoverflow.net/questions/354822

Monty's first comment specifies the double covering of the symplectic group.
We take the characteristic different from two convention of the classical
Weil cover of `Sp` used there. In characteristic two Weil's construction
uses the pseudosymplectic group. The space of test functions is the complex
span of products of an archimedean Schwartz function and a compactly
supported locally constant function on the finite adeles. The Schrödinger
formula uses a nontrivial additive character trivial on the diagonal field.
For rational Heisenberg elements the half-pairing and the center act trivially.
https://mathoverflow.net/questions/354822#comment890299_354822
https://www.chromotopy.org/latex/misc/weil-eng.pdf#page=47

The circle extension consists of the unitary intertwiners for the full
adelic Schrödinger action, paired with the symplectic matrices they cover.
Unitarity on the test space means preserving its squared norm for additive
Haar measure. As in Weil's §4.4, the metaplectic double cover is the kernel
of the character of this extension that squares scalar operators. This
character is unique because the ratio of two such characters descends to
the perfect adelic symplectic group. In fixed rank the bounded root group
factorizations over local rings give adelic root group generation, and the
root elements are commutators with diagonal elements. The cover data records
the surjective projection and its two-element kernel acting by signs.
https://www.chromotopy.org/latex/misc/weil-eng.pdf#page=52
https://arxiv.org/abs/1109.5254

`WeilThetaTheorem` is the explicit input named in Monty's final comment.
The sum over `F^n` defines a nonzero linear form and spans the space of
rational Heisenberg-invariant linear forms. See Prasad, Lemma 8.1 and
Theorem 8.2, for this formulation of Weil's result.
https://www.math.iitb.ac.in/~dprasad/weil-repn.pdf#page=18
The implication for the double cover is stated in Corollary 1.1 here.
https://web.math.princeton.edu/~gyujino/GrossKudla.pdf#page=3

Not stated here: the unconditional assertion in the title, which also
requires the construction of the adelic Weil model and Weil's theorem on
the theta functional. The comment asking for a page on more general covers
is a reference request about a different class of covers.

The previous numerical controls used exact rational arithmetic in ranks 1
and 2. For 6 and 54 upper and lower block unipotents, respectively, the
checks compared the symplectic form before and after applying each matrix
and compared each matrix with its commutator expression using the block
diagonal matrix with blocks `2I` and `I/2`. For the same ranks, a Gaussian
at the real place and the characteristic function of the integral adeles
at the finite places gave theta sums truncated to `[-8, 8]^n`. For 6 and
54 signed lower shear lifts, respectively, the transformed sum agreed
with the original sum times the kernel sign, with relative tolerance
`10⁻¹⁵`.

For the full Schrödinger formula, exact phase calculations in ranks 0, 1
and 2 compared compositions against the half-pairing phase over the field
with five elements. For rational adeles supported at the real place and
at 2, 3 and 5, we also compared phases with and without the rational
half-pairing. All 128 cases of each comparison in each rank agreed.
-/

namespace OMA.S_mo_354822

open scoped BigOperators Matrix RestrictedProduct WithZero
open NumberField

universe u

structure FunctionFieldPresentation (F : Type u) [Field F] where
  constants : Type u
  [field : Field constants]
  finite : Finite constants
  [algebra : Algebra (RatFunc constants) F]
  finiteDimensional : FiniteDimensional (RatFunc constants) F

abbrev FinitePlace (F : Type*) [Field F] :=
  {v : Valuation F ℤᵐ⁰ // Function.Surjective v}

structure GlobalField (F : Type u) [Field F] : Prop where
  isGlobal : NumberField F ∨ Nonempty (FunctionFieldPresentation F)
  finiteInfinitePlaces : Finite (InfinitePlace F)
  finitePoles : ∀ x : F, {v : FinitePlace F | 1 < v.val x}.Finite

abbrev LocalCompletion {F : Type*} [Field F] (v : FinitePlace F) :=
  v.val.Completion

noncomputable def localIntegers {F : Type*} [Field F] (v : FinitePlace F) :
    Subring (LocalCompletion v) :=
  (Valued.v : Valuation (LocalCompletion v) ℤᵐ⁰).integer

abbrev FiniteAdeles (F : Type*) [Field F] :=
  Πʳ v : FinitePlace F, [LocalCompletion v, localIntegers v]

abbrev Adeles (F : Type*) [Field F] :=
  InfiniteAdeleRing F × FiniteAdeles F

noncomputable def localEmbedding {F : Type*} [Field F] (v : FinitePlace F) :
    F →+* LocalCompletion v :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v.val).symm.toRingHom

noncomputable def finiteDiagonal (F : Type*) [Field F] (global : GlobalField F) :
    F →+* FiniteAdeles F where
  toFun x := ⟨fun v => localEmbedding v x, by
    rw [Filter.eventually_cofinite]
    convert global.finitePoles x using 1
    ext v
    change ¬ Valued.extensionValuation
      (((WithVal.equiv v.val).symm x : WithVal v.val) : LocalCompletion v) ≤
        (1 : ℤᵐ⁰) ↔ 1 < v.val x
    rw [Valued.extensionValuation_apply_coe]
    exact not_le⟩
  map_one' := Subtype.ext (funext fun v => map_one (localEmbedding v))
  map_mul' x y := Subtype.ext (funext fun v => map_mul (localEmbedding v) x y)
  map_zero' := Subtype.ext (funext fun v => map_zero (localEmbedding v))
  map_add' x y := Subtype.ext (funext fun v => map_add (localEmbedding v) x y)

noncomputable instance {F : Type*} [Field F] [Fact (GlobalField F)] :
    Algebra F (FiniteAdeles F) :=
  (finiteDiagonal F Fact.out).toAlgebra

abbrev ArchCoordinates (F : Type*) [Field F] (n : ℕ) :=
  ((Fin n × {v : InfinitePlace F // v.IsReal}) → ℝ) ×
    ((Fin n × {v : InfinitePlace F // ¬ v.IsReal}) → ℂ)

noncomputable def archCoordinates {F : Type*} [Field F] {n : ℕ}
    (x : Fin n → Adeles F) : ArchCoordinates F n :=
  (fun (i, v) => InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property ((x i).1 v.val),
   fun (i, v) => InfinitePlace.Completion.extensionEmbedding v.val ((x i).1 v.val))

noncomputable def schwartzBruhat (F : Type*) [Field F] [Fact (GlobalField F)] (n : ℕ) :
    Submodule ℂ ((Fin n → Adeles F) → ℂ) := by
  classical
  letI : Finite (InfinitePlace F) := (Fact.out : GlobalField F).finiteInfinitePlaces
  letI : Fintype (InfinitePlace F) := Fintype.ofFinite _
  exact Submodule.span ℂ {f | ∃ (p : SchwartzMap (ArchCoordinates F n) ℂ)
    (q : LocallyConstant (Fin n → FiniteAdeles F) ℂ), HasCompactSupport q ∧
      f = fun x => p (archCoordinates x) * q (fun i => (x i).2)}

abbrev Symplectic (R : Type*) [CommRing R] (n : ℕ) :=
  Matrix.symplecticGroup (Fin n) R

abbrev SymplecticVector (R : Type*) (n : ℕ) := Sum (Fin n) (Fin n) → R

def diagonal {F A : Type*} [Field F] [CommRing A] [Algebra F A] (n : ℕ) :
    Symplectic F n →* Symplectic A n where
  toFun g := ⟨g.val.map (algebraMap F A), SymplecticGroup.map_mem g.property _⟩
  map_one' := Subtype.ext (Matrix.map_one (algebraMap F A) (map_zero _) (map_one _))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

def diagonalVector {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {n : ℕ} (x : Fin n → F) : Fin n → A :=
  fun i => algebraMap F A (x i)

open MeasureTheory
open scoped ENNReal

abbrev TestFunctions (F : Type*) [Field F] [Fact (GlobalField F)] (n : ℕ) :=
  ↥(schwartzBruhat F n)

structure SchrodingerModel (F : Type*) [Field F] [Fact (GlobalField F)]
    [NeZero (2 : F)] (n : ℕ) where
  character : AddChar (Adeles F) Circle
  character_continuous : Continuous character
  character_nontrivial : ∃ a, character a ≠ 1
  character_on_F : ∀ a : F, character (algebraMap F (Adeles F) a) = 1
  measure : @Measure (Fin n → Adeles F) (borel _)
  measure_haar :
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    measure.IsAddHaarMeasure
  adelicHeisenberg : SymplecticVector (Adeles F) n →
    (TestFunctions F n ≃ₗ[ℂ] TestFunctions F n)
  adelicSchrodinger : ∀ w φ x,
    (adelicHeisenberg w φ).val x =
      (character (∑ i, (x i + algebraMap F (Adeles F) ((2 : F)⁻¹) * w (Sum.inl i)) *
        w (Sum.inr i)) : ℂ) * φ.val (fun i => x i + w (Sum.inl i))
  heisenberg : Multiplicative (SymplecticVector F n) →*
    (TestFunctions F n ≃ₗ[ℂ] TestFunctions F n)
  schrodinger : ∀ (w : SymplecticVector F n) (φ : TestFunctions F n) (x : Fin n → Adeles F),
    (heisenberg (Multiplicative.ofAdd w) φ).val x =
      (character (∑ i, x i * algebraMap F (Adeles F) (w (Sum.inr i))) : ℂ) *
        φ.val (fun i => x i + algebraMap F (Adeles F) (w (Sum.inl i)))

section

variable {F : Type*} [Field F] [Fact (GlobalField F)] [NeZero (2 : F)] {n : ℕ}

noncomputable def mass (model : SchrodingerModel F n) (φ : TestFunctions F n) : ℝ≥0∞ :=
  letI : MeasurableSpace (Fin n → Adeles F) := borel _
  ∫⁻ x, ENNReal.ofReal (‖φ.val x‖ ^ 2) ∂model.measure

noncomputable def intertwiners (model : SchrodingerModel F n) :
    Subgroup (Symplectic (Adeles F) n × (TestFunctions F n ≃ₗ[ℂ] TestFunctions F n)) where
  carrier := {p | (∀ φ, mass model (p.2 φ) = mass model φ) ∧
    ∀ w φ, p.2 (model.adelicHeisenberg w φ) =
      model.adelicHeisenberg (p.1.val *ᵥ w) (p.2 φ)}
  one_mem' := by
    change (∀ φ, mass model φ = mass model φ) ∧
      ∀ w φ, model.adelicHeisenberg w φ = model.adelicHeisenberg (1 *ᵥ w) φ
    simp
  mul_mem' {a b} ha hb := by
    refine ⟨fun φ => (ha.1 (b.2 φ)).trans (hb.1 φ), ?_⟩
    intro w φ
    change a.2 (b.2 (model.adelicHeisenberg w φ)) =
      model.adelicHeisenberg ((a.1.val * b.1.val) *ᵥ w) (a.2 (b.2 φ))
    rw [hb.2 w φ, ha.2 (b.1.val *ᵥ w) (b.2 φ), Matrix.mulVec_mulVec]
  inv_mem' {a} ha := by
    change (∀ φ, mass model (a.2.symm φ) = mass model φ) ∧
      ∀ w φ, a.2.symm (model.adelicHeisenberg w φ) =
        model.adelicHeisenberg ((a.1⁻¹).val *ᵥ w) (a.2.symm φ)
    refine ⟨fun φ => ?_, fun w φ => ?_⟩
    · simpa using (ha.1 (a.2.symm φ)).symm
    · apply a.2.injective
      have hmul : a.1.val * (a.1⁻¹).val = 1 :=
        congrArg Subtype.val (mul_inv_cancel a.1)
      rw [ha.2, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      simp

noncomputable def scalarIntertwiner (model : SchrodingerModel F n) (z : Circle) : intertwiners model :=
  ⟨(1, LinearEquiv.smulOfUnit (Circle.toUnits z)), by
    change (∀ φ : TestFunctions F n, mass model ((z : ℂ) • φ) = mass model φ) ∧
      ∀ w (φ : TestFunctions F n), (z : ℂ) • model.adelicHeisenberg w φ =
        model.adelicHeisenberg (1 *ᵥ w) ((z : ℂ) • φ)
    refine ⟨fun φ => ?_, fun w φ => ?_⟩
    · unfold mass
      congr 1
      funext x
      change ENNReal.ofReal (‖(z : ℂ) * φ.val x‖ ^ 2) =
        ENNReal.ofReal (‖φ.val x‖ ^ 2)
      rw [norm_mul, Circle.norm_coe, one_mul]
    · rw [Matrix.one_mulVec, map_smul]⟩

noncomputable abbrev Metaplectic (model : SchrodingerModel F n)
    (normalization : intertwiners model →* Circle) :=
  normalization.ker

noncomputable def projection (model : SchrodingerModel F n)
    (normalization : intertwiners model →* Circle) :
    Metaplectic model normalization →* Symplectic (Adeles F) n :=
  (MonoidHom.fst _ _).comp ((intertwiners model).subtype.comp normalization.ker.subtype)

noncomputable def weil (model : SchrodingerModel F n)
    (normalization : intertwiners model →* Circle) :
    Metaplectic model normalization →* (TestFunctions F n ≃ₗ[ℂ] TestFunctions F n) :=
  (MonoidHom.snd _ _).comp ((intertwiners model).subtype.comp normalization.ker.subtype)

structure DoubleCoverData {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (projection : G →* H) (weil : G →* (V ≃ₗ[ℂ] V)) where
  projection_surjective : Function.Surjective projection
  centralSign : G
  centralSign_ne_one : centralSign ≠ 1
  centralSign_commutes : ∀ m, Commute centralSign m
  kernel_eq : ∀ m, projection m = 1 ↔ m = 1 ∨ m = centralSign
  genuine : ∀ φ, weil centralSign φ = -φ

def SquaresScalars (model : SchrodingerModel F n) (norm : intertwiners model →* Circle) :
    Prop :=
  ∀ z, norm (scalarIntertwiner model z) = z ^ 2

def RationalCovariance (model : SchrodingerModel F n)
    (norm : intertwiners model →* Circle) : Prop :=
  ∀ (m : Metaplectic model norm) (g : Symplectic F n),
    projection model norm m = diagonal n g →
      ∀ (w : SymplecticVector F n) (φ : TestFunctions F n),
        weil model norm m (model.heisenberg (Multiplicative.ofAdd w) φ) =
          model.heisenberg (Multiplicative.ofAdd (g.val *ᵥ w)) (weil model norm m φ)

structure WeilModel (F : Type*) [Field F] [Fact (GlobalField F)] [NeZero (2 : F)]
    (n : ℕ) where
  toSchrodingerModel : SchrodingerModel F n
  normalization : intertwiners toSchrodingerModel →* Circle
  normalization_on_scalars : SquaresScalars toSchrodingerModel normalization
  cover : DoubleCoverData (projection toSchrodingerModel normalization)
    (weil toSchrodingerModel normalization)
  covariance : RationalCovariance toSchrodingerModel normalization

def HeisenbergInvariant (model : WeilModel F n) (L : TestFunctions F n →ₗ[ℂ] ℂ) : Prop :=
  ∀ w φ, L (model.toSchrodingerModel.heisenberg w φ) = L φ

def WeilThetaTheorem (model : WeilModel F n) : Prop :=
  ∃ Θ : TestFunctions F n →ₗ[ℂ] ℂ,
    (∀ φ : TestFunctions F n, HasSum
      (fun x : Fin n → F => φ.val (diagonalVector x)) (Θ φ)) ∧
    Θ ≠ 0 ∧ HeisenbergInvariant model Θ ∧
    ∀ L : TestFunctions F n →ₗ[ℂ] ℂ,
      HeisenbergInvariant model L → ∃ c : ℂ, L = c • Θ

end

theorem main :
    ∀ (F : Type*) [Field F] [Infinite F] [Fact (GlobalField F)] [NeZero (2 : F)]
      (n : ℕ) (model : WeilModel F n),
      WeilThetaTheorem model →
        ∃ s : Symplectic F n →* Metaplectic model.toSchrodingerModel model.normalization,
          (projection model.toSchrodingerModel model.normalization).comp s = diagonal n := by
  sorry

end OMA.S_mo_354822
