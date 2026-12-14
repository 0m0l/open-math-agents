import Mathlib

/-!
# $\mathrm{Ext}^i(\pi_1, \pi_2)\neq0$ implies same central character

Source: https://mathoverflow.net/questions/457137 (user515481, 25 October 2023)
Credit: @sobrien032

Question: “If $\pi_1$ and $\pi_2$ are two smooth admissible representations of
$\operatorname{GL}_2(\mathbb{Q}_p)$ over $\overline{\mathbb{F}}_p$ with central characters.
I want to prove that if $\pi_1$ has central character $\phi$ and
$\operatorname{Ext}^i(\pi_1, \pi_2)\neq0$ for some $i>0$, then $\phi$ is also the central
character of $\pi_2$.”

`main` states the affirmative answer for every prime and every positive Ext degree.

Conventions:
* `GL2 p` is the group of invertible two-by-two matrices over Mathlib's `Padic p`, with the
  usual p-adic matrix topology (the units topology agrees with the subspace topology here).
  `Coefficients p` is Mathlib's algebraic closure of `ZMod p`.
* `SmoothRep` is the full subcategory of linear representations with open vector stabilizers.
  Smoothness is expressed by fixing each vector throughout some neighborhood of the identity.
  Admissibility is finite dimension of the invariant subspace for each compact open subgroup.
* A central character is a multiplicative character of the center into the field's units,
  with open kernel (the coefficient field is discrete). Having that character means that
  every central element acts by its character value as a scalar on every vector.
* `SmoothExt` is Mathlib's derived-category Ext in the abelian category of all smooth
  representations, with the first argument contravariant. The endpoints are admissible, as
  in the question, and the ambient category is the smooth category used for the middle terms.
  `Nontrivial` means the Ext group has an element distinct from zero.
* The suggested test by a single morphism of extensions is motivation. Ext uses the usual
  Yoneda equivalence of extensions, given by zigzags of maps fixing the endpoints. The request
  for a reference or explanation does not add a mathematical assertion.
-/

namespace OMA.S_mo_457137

open CategoryTheory CategoryTheory.Limits Filter Topology ZeroObject

universe u

/-- The two-dimensional general linear group over the p-adic field. -/
abbrev GL2 (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) (Padic p)

/-- The coefficient field, an algebraic closure of the field with `p` elements. -/
abbrev Coefficients (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

section SmoothCategory

variable (k : Type) (G : Type) [Field k] [Group G] [TopologicalSpace G]

/-- Each vector is fixed by all group elements sufficiently close to the identity. -/
def IsSmooth : ObjectProperty (Rep.{u} k G) :=
  fun X ↦ ∀ v : X, ∀ᶠ g in 𝓝 (1 : G), X.ρ g v = v

/-- Smooth representations and all equivariant linear maps between them. -/
abbrev SmoothRep := (IsSmooth.{u} k G).FullSubcategory

/-- Subrepresentations of smooth representations are smooth. -/
abbrev smoothSubobjects : (IsSmooth.{u} k G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f hf hY v := by
    filter_upwards [hY (f.hom v)] with g hg
    exact (Rep.mono_iff_injective f).1 hf ((Rep.hom_comm_apply f g v).trans hg)

/-- Quotients of smooth representations are smooth. -/
abbrev smoothQuotients : (IsSmooth.{u} k G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f hf hX w := by
    obtain ⟨v, rfl⟩ := (Rep.epi_iff_surjective f).1 hf w
    filter_upwards [hX v] with g hg
    exact (Rep.hom_comm_apply f g v).symm.trans (congrArg f.hom hg)

/-- A zero representation is smooth. -/
abbrev smoothZero : (IsSmooth.{u} k G).ContainsZero where
  exists_zero := by
    let Z : Rep.{u} k G := 0
    have hZ : IsZero Z := isZero_zero _
    refine ⟨Z, hZ, fun v ↦ Filter.Eventually.of_forall fun g ↦ ?_⟩
    have hv : v = 0 := congrArg (fun f : Z ⟶ Z ↦ f.hom v) (hZ.eq_of_src (𝟙 Z) 0)
    simp [hv]

/-- A finite product of smooth representations is smooth. -/
abbrev smoothProducts : (IsSmooth.{u} k G).IsClosedUnderFiniteProducts := by
  refine ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape
    (fun (J : Type u) hJ ↦ ?_)
  refine ⟨?_⟩
  intro X hX
  obtain ⟨P⟩ := hX
  intro v
  let F := forget₂ (Rep.{u} k G) (ModuleCat.{u} k) ⋙ forget (ModuleCat.{u} k)
  let e := Types.isLimitEquivSections (isLimitOfPreserves F P.isLimit)
  have h : ∀ᶠ g in 𝓝 (1 : G), ∀ j : Discrete J,
      (P.diag.obj j).ρ g ((P.π.app j).hom v) = (P.π.app j).hom v :=
    Filter.eventually_all.2 fun j ↦ P.prop_diag_obj j ((P.π.app j).hom v)
  filter_upwards [h] with g hg
  apply e.injective
  apply Subtype.ext
  funext j
  change (P.π.app j).hom (X.ρ g v) = (P.π.app j).hom v
  exact (Rep.hom_comm_apply (P.π.app j) g v).trans (hg j)

/-- The abelian category of smooth representations with its usual equivariant maps. -/
noncomputable abbrev smoothAbelian : Abelian (SmoothRep.{u} k G) := by
  letI := smoothSubobjects.{u} k G
  letI := smoothQuotients.{u} k G
  letI := smoothZero.{u} k G
  letI := smoothProducts.{u} k G
  infer_instance

variable {k G}

/-- Admissibility for a smooth representation over a field. -/
def IsAdmissible (X : SmoothRep.{u} k G) : Prop :=
  ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
    Module.Finite k (Representation.invariants (X.obj.ρ.comp K.toSubgroup.subtype))

/-- The center acts on the representation by the given smooth character. -/
def HasCentralCharacter (X : SmoothRep.{u} k G) (χ : Subgroup.center G →* kˣ) : Prop :=
  IsOpen (χ.ker : Set (Subgroup.center G)) ∧
    ∀ z : Subgroup.center G, ∀ v : X.obj, X.obj.ρ (z : G) v = (χ z : k) • v

/-- Ext in the abelian category of smooth representations. -/
noncomputable def SmoothExt (X Y : SmoothRep.{u} k G) (n : ℕ) : Type (u + 1) := by
  letI := smoothAbelian.{u} k G
  letI := HasExt.standard (SmoothRep.{u} k G)
  exact Abelian.Ext X Y n

end SmoothCategory

/-- A nonzero positive-degree Ext group forces the two central characters to agree. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (π₁ π₂ : SmoothRep.{u} (Coefficients p) (GL2 p))
    (φ : Subgroup.center (GL2 p) →* (Coefficients p)ˣ),
    IsAdmissible π₁ → IsAdmissible π₂ → HasCentralCharacter π₁ φ →
    (∃ ψ : Subgroup.center (GL2 p) →* (Coefficients p)ˣ, HasCentralCharacter π₂ ψ) →
    (∃ i : ℕ, 0 < i ∧ Nontrivial (SmoothExt π₁ π₂ i)) → HasCentralCharacter π₂ φ := by
  sorry

end OMA.S_mo_457137
