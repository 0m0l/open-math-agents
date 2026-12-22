import Mathlib

/-!
# Flatness and locally freeness

Source: https://mathoverflow.net/questions/433961 (Hephaistos, 5 November 2022)
Credit: @sobrien032

Question (MathOverflow 433961, quoted in full).

> Let $X$, $S$ be integral quasi-projective schemes (over $\Bbb C$). Let $\mathcal F$ be a coherent sheaf on $X\times S$, flat on $S$. Suppose that $x\in X$, $s\in S$ are closed points, and ${\mathcal F}(s)={\mathcal F}_{\rvert X\times\{s\}}$. Suppose that ${\mathcal F}(s)_x$ is a free ${\mathcal O}_{X,x}$-module. Does this imply that ${\mathcal F}_{x,s}$ is a free ${\mathcal O}_{X\times S,(x,s)}$-module ?

`main` states the affirmative implication asked in the question.

* The structure maps have target `Spec ℂ` and `pullback f g` is the product over this base.
  `IsIntegral` is Mathlib's scheme predicate. Quasi-projective means there is a locally
  closed immersion over `Spec ℂ` into some projective space. We use `Proj` of the
  total-degree grading on the complex polynomial ring in `n + 1` variables, with its
  degree-zero structure map to `Spec ℂ`.
* `F` is a sheaf of modules over the product's structure sheaf. On this locally Noetherian
  scheme, coherence is equivalent to quasi-coherence plus finite type. The finite-type
  condition uses finitely many sections on a common neighborhood whose germs generate
  at every point of that neighborhood. `FlatOver` says every stalk is flat over the
  corresponding stalk of the base under the projection's local ring map.
* We quantify over the product point `z` with both projections closed. Every pair of
  closed points `x`, `s` gives exactly one such `z = (x,s)`, since their residue fields
  are canonically `ℂ` via the structure maps.
* For the projection `π` and `s = π z`, put `B = O_{X × S,z}` and
  `J = m_s B`, the extension to `B` of the maximal ideal of `O_{S,s}`.
  `FiberRing` is `B ⧸ J`, the local ring of the scheme-theoretic fiber at `z`.
  Since `κ(s) = ℂ` via the structure map, this fiber is canonically `X` and the
  ring is canonically `O_{X,x}`. The stalk of the pullback sheaf to the fiber is
  `FiberStalk`, the tensor product of `B ⧸ J` with the total-space stalk over `B`.
  Both freeness predicates use `Module.Free`, including rank zero.
* The statement retains all mathematical hypotheses and the conclusion.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OMA.S_mo_433961

noncomputable abbrev complexSpec : Scheme := Spec (CommRingCat.of ℂ)

abbrev projectiveGrading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable abbrev ProjectiveSpace (n : ℕ) : Scheme :=
  letI : GradedRing (projectiveGrading n) := MvPolynomial.gradedAlgebra
  Proj (projectiveGrading n)

noncomputable def projectiveSpaceMap (n : ℕ) : ProjectiveSpace n ⟶ complexSpec :=
  letI : GradedRing (projectiveGrading n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (projectiveGrading n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (projectiveGrading n 0)))

/-- A locally closed embedding into projective space over the complex numbers. -/
def QuasiProjective {Y : Scheme} (f : Y ⟶ complexSpec) : Prop :=
  ∃ (n : ℕ) (i : Y ⟶ ProjectiveSpace n),
    IsImmersion i ∧ i ≫ projectiveSpaceMap n = f

abbrev Stalk {Y : Scheme} (F : Y.Modules) (z : Y) :=
  ↥(F.presheaf.stalk z)

/-- The usual structure-sheaf stalk action on a sheaf-of-modules stalk. -/
noncomputable abbrev stalkModule {Y : Scheme} (F : Y.Modules) (z : Y) :
    Module (Y.presheaf.stalk z) (Stalk F z) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := Y.presheaf) F.val z

/-- Coherence in the locally Noetherian setting of the question. -/
def Coherent {Y : Scheme} (F : Y.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent F ∧
    ∀ z : Y, ∃ (U : Y.Opens) (_ : z ∈ U) (n : ℕ) (a : Fin n → Γ(F, U)),
      ∀ (w : Y) (hw : w ∈ U),
        letI := stalkModule F w
        Submodule.span (Y.presheaf.stalk w)
          (Set.range fun j => (F.presheaf.germ U w hw (a j) : Stalk F w)) =
          (⊤ : Submodule _ (Stalk F w))

noncomputable def FlatOver {Y S : Scheme} (F : Y.Modules) (π : Y ⟶ S) : Prop :=
  ∀ z : Y,
    letI := stalkModule F z
    letI : Module (S.presheaf.stalk (π z)) (Stalk F z) :=
      Module.compHom (Stalk F z) (π.stalkMap z).hom
    Module.Flat (S.presheaf.stalk (π z)) (Stalk F z)

noncomputable def fiberIdeal {Y S : Scheme} (π : Y ⟶ S) (z : Y) :
    Ideal (Y.presheaf.stalk z) :=
  (IsLocalRing.maximalIdeal (S.presheaf.stalk (π z))).map (π.stalkMap z).hom

abbrev FiberRing {Y S : Scheme} (π : Y ⟶ S) (z : Y) :=
  (Y.presheaf.stalk z) ⧸ fiberIdeal π z

abbrev FiberStalk {Y S : Scheme} (F : Y.Modules) (π : Y ⟶ S) (z : Y) :=
  letI := stalkModule F z
  (FiberRing π z) ⊗[Y.presheaf.stalk z] (Stalk F z)

/-- Freeness of the fiber stalk implies freeness of the total-space stalk. -/
theorem main : ∀ (X S : Scheme) (f : X ⟶ complexSpec) (g : S ⟶ complexSpec),
    IsIntegral X → IsIntegral S → QuasiProjective f → QuasiProjective g →
    ∀ (F : (pullback f g).Modules), Coherent F → FlatOver F (pullback.snd f g) →
    ∀ (z : ↥(pullback f g : Scheme)),
    IsClosed ({pullback.fst f g z} : Set X) → IsClosed ({pullback.snd f g z} : Set S) →
    Module.Free (FiberRing (pullback.snd f g) z) (FiberStalk F (pullback.snd f g) z) →
    letI := stalkModule F z
    Module.Free ((pullback f g).presheaf.stalk z) (Stalk F z) := by
  sorry

end OMA.S_mo_433961
