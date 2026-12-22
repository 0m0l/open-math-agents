import Mathlib

/-!
# Finite generation of the image of the induced homomorphism on homotopy groups of infinite loops spaces

Source: https://mathoverflow.net/questions/331828
Credit: @qadmium
Conventions: An infinite loop map is the level-zero map of a map of sequential Ω-spectra (Kuhn, arXiv:0802.0510, §§2.1–2.2). Structure maps induce bijections in all degrees including zero, at every point. The image question concerns positive degrees, with the distinguished basepoint for homotopy. The covering map mentioned by the author is an optional special case.
-/

namespace OMA.S_mo_331828

open Topology AlgebraicTopology CategoryTheory

noncomputable section

def postLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) (p : GenLoop (Fin n) X x) :
    GenLoop (Fin n) Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩

def induced {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y (f x) :=
  Quotient.map (postLoop f x n) fun a b h =>
    ContinuousMap.HomotopicRel.comp_continuousMap
      (show a.val.HomotopicRel b.val (Cube.boundary (Fin n)) from h) f

structure OmegaSpectrum where
  space : ℕ → TopCat.{0}
  compactlyGenerated : ∀ i, CompactlyGeneratedSpace (space i)
  base : ∀ i, space i
  structureMap : ∀ i, C(space i, Path (base (i + 1)) (base (i + 1)))
  based : ∀ i, structureMap i (base i) = Path.refl (base (i + 1))
  weakEquivalence : ∀ i (x : space i) (n : ℕ),
    Function.Bijective (induced (structureMap i) x n)

structure SpectrumMap (X Y : OmegaSpectrum) where
  level : ∀ i, C(X.space i, Y.space i)
  based : ∀ i, level i (X.base i) = Y.base i
  commutes : ∀ i (x : X.space i) (t : unitInterval),
    Y.structureMap i (level i x) t = level (i + 1) (X.structureMap i x t)

def FinitelyGeneratedHomologyImage {X Y : TopCat.{0}} (f : C(X, Y)) (n : ℕ) : Prop :=
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  (LinearMap.range (H.map (TopCat.ofHom f)).hom).FG

def FinitelyGeneratedHomotopyImage {X Y : TopCat.{0}} (f : C(X, Y)) (x : X) (n : ℕ) [NeZero n] : Prop :=
  ∃ G : Subgroup (HomotopyGroup (Fin n) Y (f x)),
    (G : Set _) = Set.range (induced f x n) ∧ G.FG

theorem main :
    ∀ (X Y : OmegaSpectrum) (f : SpectrumMap X Y),
      (∀ i : ℕ, FinitelyGeneratedHomologyImage (f.level 0) (i + 1)) →
        ∀ n : ℕ, FinitelyGeneratedHomotopyImage (f.level 0) (X.base 0) (n + 1) := by
  sorry

end

end OMA.S_mo_331828
