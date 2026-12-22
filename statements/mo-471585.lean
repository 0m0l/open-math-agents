import Mathlib

/-!
# Computing derived Hom using adic completions

MathOverflow question 471585 by Xin Jin, https://mathoverflow.net/questions/471585.
For every positive integer k, does the canonical map from the derived Hom
over A to the derived Hom over its completion induce an isomorphism? The
first argument of each derived Hom is obtained by derived extension of scalars
from the corresponding quotient of B or its completion. The source is
`RHom_A((B / I^k) ⊗^L_B A, A)` and the target is
`RHom_Â((B̂ / (Î)^k) ⊗^L_B̂ Â, Â)`, where Î is the extension of I to B̂.

The opening sentence gives a map of Noetherian rings. Rings are commutative and
unital, as in the commutative algebra and formal schemes setting of the question.
The next sentences specify completion at I on B and at its extended ideal on A,
and define the ideal on the completed B by extension. The range k > 0 comes
from the first sentence of the question proper.

The left derived tensors are computed by projective resolutions in homological
degrees zero and above. On the completed side the resolution is the scalar
extension of the same resolution over B, using flatness of the completion of B.
Tensor associativity identifies the two ways of extending the resolution to the
completion of A. The Hom cochain map is induced by extending linear maps and
using the canonical identification of the extension of the regular module with
the regular module of the completed ring. The completion of A is flat over A,
so this ordinary scalar extension computes the derived scalar extension in
the question. Quasi-isomorphism on the underlying abelian groups expresses the
requested derived isomorphism after restricting along the completion map of A.
Negative cochain degrees are zero in these models.

For the numerical check, I used B = Z/12, A = Z/6 with the quotient map,
and I = (2). The completions are Z/4 and Z/2. For k = 1 and k = 2, I enumerated the
cohomology classes in degrees 0 through 5 using the rank-one periodic
resolution and checked bijectivity of the comparison induced by reduction
modulo 2. The class counts on each side were 2 in every tested degree for
k = 1, and 2 in degree 0 and 1 in each tested positive degree for k = 2.

Not stated here: the conditional follow-up asking for conditions for an
isomorphism, since it does not propose a particular condition to formalize.
-/

namespace OMA.S_mo_471585

open CategoryTheory ModuleCat

universe u

variable {B A : Type u} [CommRing B] [CommRing A]

def completionQuotientMap (φ : B →+* A) (I : Ideal B) (n : ℕ) :
    B ⧸ I ^ n →+* A ⧸ (I.map φ) ^ n :=
  Ideal.quotientMap _ φ (by
    rw [← Ideal.map_pow]
    exact Ideal.le_comap_map)

def completionQuotientCompatible (φ : B →+* A) (I : Ideal B)
    {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (I.map φ) h).comp
        ((completionQuotientMap φ I n).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (completionQuotientMap φ I m).comp (AdicCompletion.evalₐ I m).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I B x
  change Ideal.Quotient.factorPow (I.map φ) h
    (completionQuotientMap φ I n (AdicCompletion.evalₐ I n (AdicCompletion.mk I B s))) =
    completionQuotientMap φ I m (AdicCompletion.evalₐ I m (AdicCompletion.mk I B s))
  simp only [AdicCompletion.evalₐ_mk, completionQuotientMap, Ideal.quotientMap_mk]
  change Ideal.Quotient.mk ((I.map φ) ^ m) (φ (s.val n)) =
    Ideal.Quotient.mk ((I.map φ) ^ m) (φ (s.val m))
  have hs : Ideal.Quotient.mk (I ^ m) (s.val n) = Ideal.Quotient.mk (I ^ m) (s.val m) := by
    have hle : (I ^ m • ⊤ : Ideal B) ≤ I ^ m := by rw [smul_eq_mul, Ideal.mul_top]
    exact congrArg (Ideal.Quotient.factor hle)
      (AdicCompletion.AdicCauchySequence.mk_eq_mk h s)
  simpa only [completionQuotientMap, Ideal.quotientMap_mk] using
    congrArg (completionQuotientMap φ I m) hs

noncomputable def completedRingMap (φ : B →+* A) (I : Ideal B) :
    AdicCompletion I B →+* AdicCompletion (I.map φ) A :=
  AdicCompletion.liftRingHom (I.map φ)
    (fun n => (completionQuotientMap φ I n).comp (AdicCompletion.evalₐ I n).toRingHom)
    (completionQuotientCompatible φ I)

def completionSquare (φ : B →+* A) (I : Ideal B) :
    (completedRingMap φ I).comp (algebraMap B (AdicCompletion I B)) =
      (algebraMap A (AdicCompletion (I.map φ) A)).comp φ := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ (I.map φ) n
      (completedRingMap φ I (AdicCompletion.of I B x)) =
    AdicCompletion.evalₐ (I.map φ) n (AdicCompletion.of (I.map φ) A (φ x))
  calc
    _ = completionQuotientMap φ I n (AdicCompletion.evalₐ I n (AdicCompletion.of I B x)) :=
      AdicCompletion.evalₐ_liftRingHom _ _ (completionQuotientCompatible φ I) _ _
    _ = _ := by simp [completionQuotientMap]

instance {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} f).Additive := by
  let := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (ModuleCat.extendScalars.{u, u, u} f)
  exact Functor.additive_of_preservesBinaryBiproducts _

noncomputable def completedResolution [IsNoetherianRing B] (I : Ideal B) (k : ℕ)
    (P : ProjectiveResolution (ModuleCat.of B (B ⧸ I ^ k))) :
    ProjectiveResolution (ModuleCat.of (AdicCompletion I B)
      (AdicCompletion I B ⧸ (I.map (algebraMap B (AdicCompletion I B))) ^ k)) := by
  let mapToCompletion := algebraMap B (AdicCompletion I B)
  let F := ModuleCat.extendScalars.{u, u, u} mapToCompletion
  have hflat : mapToCompletion.Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  letI : Limits.PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj mapToCompletion)
  let Q := F.mapProjectiveResolution P
  let e : F.obj (ModuleCat.of B (B ⧸ I ^ k)) ≅ ModuleCat.of (AdicCompletion I B)
      (AdicCompletion I B ⧸ (I.map mapToCompletion) ^ k) := by
    rw [← Ideal.map_pow]
    exact
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (AdicCompletion I B) (I ^ k)).symm
        |>.toLinearEquiv.toModuleIso
  exact
    { complex := Q.complex
      projective := Q.projective
      π := Q.π ≫ (ChainComplex.single₀ _).map e.hom
      quasiIso := by infer_instance }

noncomputable abbrev extendChain {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) : ChainComplex (ModuleCat.{u} S) ℕ :=
  ((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K

noncomputable def homBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (g : R →+* S) (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (L : ChainComplex (ModuleCat.{u} S) ℕ)
    (e : L ⟶ extendChain g K) :
    K.linearYonedaObj ℤ (ModuleCat.of R R) ⟶ L.linearYonedaObj ℤ (ModuleCat.of S S) := by
  let F := ModuleCat.extendScalars.{u, u, u} g
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun r x => g.map_mul r x }
  let ε : F.obj (ModuleCat.of R R) ⟶ ModuleCat.of S S :=
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm γ
  let ei (i : ℕ) : L.X i ⟶ F.obj (K.X i) := e.f i
  let component (i : ℕ) : (K.X i ⟶ ModuleCat.of R R) →+
      (L.X i ⟶ ModuleCat.of S S) :=
    { toFun := fun h => ei i ≫ F.map h ≫ ε
      map_zero' := by simp
      map_add' := fun f h => by simp [Preadditive.add_comp, Preadditive.comp_add] }
  refine { f := fun i => ModuleCat.ofHom (component i).toIntLinearMap, comm' := ?_ }
  intro i j _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change (K.X i ⟶ ModuleCat.of R R) at h
  change L.d j i ≫ (ei i ≫ F.map h ≫ ε) = ei j ≫ F.map (K.d j i ≫ h) ≫ ε
  have he : ei j ≫ F.map (K.d j i) = L.d j i ≫ ei i := e.comm j i
  rw [Functor.map_comp]
  simpa only [Category.assoc] using congrArg (fun t => t ≫ F.map h ≫ ε) he.symm

noncomputable def completionComparison [IsNoetherianRing B] (φ : B →+* A)
    (I : Ideal B) (k : ℕ)
    (P : ProjectiveResolution (ModuleCat.of B (B ⧸ I ^ k))) :
    (extendChain φ P.complex).linearYonedaObj ℤ (ModuleCat.of A A) ⟶
    (extendChain (completedRingMap φ I) (completedResolution I k P).complex).linearYonedaObj ℤ
      (ModuleCat.of (AdicCompletion (I.map φ) A) (AdicCompletion (I.map φ) A)) := by
  let f := algebraMap B (AdicCompletion I B)
  let g := algebraMap A (AdicCompletion (I.map φ) A)
  let ψ := completedRingMap φ I
  let e : ModuleCat.extendScalars.{u, u, u} f ⋙ ModuleCat.extendScalars.{u, u, u} ψ ≅
      ModuleCat.extendScalars.{u, u, u} φ ⋙ ModuleCat.extendScalars.{u, u, u} g :=
    (ModuleCat.extendScalarsComp f ψ).symm ≪≫
      eqToIso (congrArg (fun m => ModuleCat.extendScalars.{u, u, u} m) (completionSquare φ I)) ≪≫
      ModuleCat.extendScalarsComp φ g
  let comparison : extendChain ψ (completedResolution I k P).complex ⟶
      extendChain g (extendChain φ P.complex) :=
    (Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).hom.app P.complex
  exact homBaseChange g _ _ comparison

theorem main :
    ∀ (B A : Type u) [CommRing B] [CommRing A] [IsNoetherianRing B] [IsNoetherianRing A]
      (φ : B →+* A) (I : Ideal B) (k : ℕ), 0 < k →
    QuasiIso (completionComparison φ I k
      (ProjectiveResolution.of (ModuleCat.of B (B ⧸ I ^ k)))) := by
  sorry

end OMA.S_mo_471585
