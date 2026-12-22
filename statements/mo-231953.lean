import Mathlib

/-!
# Is the formal neighborhood of the diagonal a generalization of the Jet bundle?

Source https://mathoverflow.net/questions/231953, asked by Cory.

Does the sheaf of smooth sections of the order-`k` jet bundle of a smooth vector
bundle agree with the order-`k` formal neighborhood sheaf defined in the question?

The sentence beginning with the smooth vector bundle `E → X` uses the usual real,
finite-dimensional, Hausdorff, second-countable smooth manifold without boundary
and a real vector bundle of finite rank. For this comparison the product is over
the real point, as in Safronov's comment using `X × X`.
See https://mathoverflow.net/questions/231953#comment573728_231953.
The exponent `k + 1` in the displayed definition gives the convention `k : ℕ`, including order zero.
The displayed diagonal star and the mention of pullback of modules in the comments
give the module pullback convention. Agreement means isomorphism as sheaves of
modules over the smooth functions on `X`, with scalar action on jet sections by
pointwise multiplication on the jet fibers.

Not stated here: the general fiber-bundle question and the characterization for
torsors mentioned in a comment. Both ask for a generalization without specifying
a precise comparison of two sheaves.

Control calculations used Gaussian elimination on the matrices of the Taylor
coefficient map and its specialization at zero diagonal difference. For the
trivial line over the real line, at order zero both ranks were 1. At order one
the ranks were 2 for the jet and 1 for the pullback. A sheaf isomorphism
would give equal dimensions after taking the stalk at zero and reducing
modulo the ideal of smooth germs vanishing there.
-/

namespace OMA.S_mo_231953

open Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff BigOperators

section Germs

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness throughout some neighborhood of the point. -/
def SmoothNear (I : ModelWithCorners ℝ D H) (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y

def smoothGerms (I : ModelWithCorners ℝ D H) (x : M) :
    Subring (Germ (𝓝 x) ℝ) where
  carrier := {g | ∃ f : M → ℝ, SmoothNear I f x ∧ Germ.ofFun f = g}
  zero_mem' := ⟨0, Eventually.of_forall (fun _ => contMDiffAt_const), rfl⟩
  one_mem' := ⟨1, Eventually.of_forall (fun _ => contMDiffAt_const), rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, rfl⟩
    filter_upwards [hf, hg] with y hfy hgy using hfy.add hgy
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, rfl⟩
    filter_upwards [hf, hg] with y hfy hgy using hfy.mul hgy
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨-f, ?_, rfl⟩
    filter_upwards [hf] with y hfy using hfy.neg

def diagonalGerm (x : M) : Germ (𝓝 (x, x)) ℝ →+* Germ (𝓝 x) ℝ where
  toFun := Germ.map' (fun f (y : M) => f (y, y)) (by
    intro f g hfg
    have hdiag : Continuous (fun y : M => (y, y)) := continuous_id.prodMk continuous_id
    exact hdiag.continuousAt.tendsto.eventually hfg)
  map_zero' := rfl
  map_one' := rfl
  map_add' g h := by
    induction g, h using Germ.inductionOn₂
    rfl
  map_mul' g h := by
    induction g, h using Germ.inductionOn₂
    rfl

def diagonalRestriction (I : ModelWithCorners ℝ D H) (x : M) :
    smoothGerms (I.prod I) (x, x) →+* smoothGerms I x where
  toFun g := ⟨diagonalGerm x g.val, by
    rcases g.property with ⟨f, hf, heq⟩
    refine ⟨fun y => f (y, y), ?_, ?_⟩
    · have hdiag : Continuous (fun y : M => (y, y)) := continuous_id.prodMk continuous_id
      filter_upwards [hdiag.continuousAt.preimage_mem_nhds hf] with y hy
      have hd : ContMDiffAt I (I.prod I) ∞ (fun z : M => (z, z)) y :=
        contMDiffAt_id.prodMk contMDiffAt_id
      exact hy.comp (f := fun z : M => (z, z)) y hd
    · rw [← heq]
      rfl⟩
  map_zero' := Subtype.ext (diagonalGerm x).map_zero
  map_one' := Subtype.ext (diagonalGerm x).map_one
  map_add' g h := Subtype.ext ((diagonalGerm x).map_add g.val h.val)
  map_mul' g h := Subtype.ext ((diagonalGerm x).map_mul g.val h.val)

/-- Extension of scalars of a cyclic quotient `A ⧸ J` along `A → B` gives
`B ⧸ Ideal.map (A → B) J`. Apply this at the stalk of the diagonal point. -/
abbrev neighborhoodStalk (I : ModelWithCorners ℝ D H) (k : ℕ) (x : M) :=
  smoothGerms I x ⧸ (RingHom.ker (diagonalRestriction I x) ^ (k + 1)).map
    (diagonalRestriction I x)

noncomputable def neighborhoodGerm (I : ModelWithCorners ℝ D H) (k : ℕ) {f : M → ℝ} {U : Opens M}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    neighborhoodStalk I k x :=
  Ideal.Quotient.mk _ ⟨Germ.ofFun f, f, by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact (hf y hy).contMDiffAt (U.isOpen.mem_nhds hy), rfl⟩

/-- Sections are families of stalk elements locally represented by smooth
coefficients times the image of the cyclic generator `1`. -/
def NeighborhoodSections (I : ModelWithCorners ℝ D H) (k : ℕ) (U : Opens M) :=
  {s : ∀ x : U, neighborhoodStalk I k x.val //
    ∀ x : U, ∃ (V : Opens M) (_ : x.val ∈ V) (f : M → ℝ)
        (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V),
      ∀ (y : U) (hy : y.val ∈ V),
        s y = neighborhoodGerm I k hf hy}

end Germs

section Jets

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace D M]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

/-- Coordinate arrays for jets, including the value in degree zero. -/
abbrev JetFiber (D F : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :=
  (i : Fin (k + 1)) → D [×i.val]→L[ℝ] F

/-- Coordinates of the jet of a local section in the chart and trivialization
through its base point. The input section is defined arbitrarily off its domain. -/
noncomputable def jetAt (k : ℕ) (x : M) (s : ∀ y, E y) : JetFiber D F k :=
  fun i =>
    let e := extChartAt 𝓘(ℝ, D) x
    iteratedFDeriv ℝ i.val
      (fun z => (trivializationAt F E x ⟨e.symm z, s (e.symm z)⟩).2) (e x)

/-- The smooth sections of the jet bundle are locally finite smooth linear
combinations of jets of smooth local sections. In a bundle chart the jets of
coordinate monomials times frame vectors form a local frame, giving this
description of smooth sections. -/
def JetSections (D F : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
    [ChartedSpace D M] (E : M → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] (k : ℕ) (U : Opens M) :=
  {j : U → JetFiber D F k //
    ∀ x : U, ∃ (V : Opens M) (_ : x.val ∈ V) (m : ℕ)
        (a : Fin m → M → ℝ) (s : Fin m → ∀ y, E y),
      (∀ i, ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, ℝ) ∞ (a i) V) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, D) (𝓘(ℝ, D).prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, s i y⟩ : TotalSpace F E)) V) ∧
      ∀ (y : U), y.val ∈ V → j y = ∑ i, a i y.val • jetAt k y.val (s i)}

end Jets

/-- Isomorphism on all open sets, compatible with restriction, addition and the
action of smooth functions. The operations are expressed on the underlying
families of stalk or fiber values. -/
theorem main : ∀ (n r k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    (E : M → Type*) [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) E 𝓘(ℝ, EuclideanSpace ℝ (Fin n))],
    let D := EuclideanSpace ℝ (Fin n)
    let F := EuclideanSpace ℝ (Fin r)
    let I := 𝓘(ℝ, D)
    ∃ iso : ∀ U : Opens M, NeighborhoodSections I k U ≃ JetSections D F E k U,
      (∀ (U V : Opens M) (h : V ≤ U) (s : NeighborhoodSections I k U)
          (t : NeighborhoodSections I k V),
        (∀ x : V, s.val ⟨x.val, h x.property⟩ = t.val x) →
        ∀ x : V, (iso U s).val ⟨x.val, h x.property⟩ = (iso V t).val x) ∧
      (∀ (U : Opens M) (s t u : NeighborhoodSections I k U),
        (∀ x : U, u.val x = s.val x + t.val x) →
        ∀ x : U, (iso U u).val x = (iso U s).val x + (iso U t).val x) ∧
      (∀ (U : Opens M) (a : M → ℝ) (ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a U)
          (s t : NeighborhoodSections I k U),
        (∀ x : U, t.val x = neighborhoodGerm I k ha x.property *
          s.val x) →
        ∀ x : U, (iso U t).val x = a x.val • (iso U s).val x) := by
  sorry

end OMA.S_mo_231953
