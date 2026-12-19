import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Single
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Abelian

/-!
# Does hypercohomology of the Koszul complex compute sheaf cohomology?

Source: https://mathoverflow.net/questions/271639
Credit: @TeranUpchurch

Let `i : X → ℙⁿ` be a smooth projective variety defined as the vanishing locus of homogeneous
polynomials `(f₁, …, fₘ)` of positive degrees that are pairwise coprime (`gcd(f_a, f_b) = 1`
for `a ≠ b`). The question asks whether the hypercohomology `ℍⁱ(ℙⁿ, K_•(f))` of the sheaf-theoretic
Koszul complex on `ℙⁿ` computes the sheaf cohomology `Hⁱ(X, 𝒪_X)` even when `X` is smooth but not
necessarily a complete intersection.

The answer is negative over every field `k`, already in degree `i = 0`:
* In `ℙ³_k`, the pairwise coprime homogeneous polynomials `f = (x₀, x₁, x₀² + x₁²)` of degrees
  `(1, 1, 2)` cut out the smooth projective line `X = V₊(x₀, x₁) ≅ ℙ¹_k`, yet
  `K^•(f) ≃ i_* 𝒪_X ⊕ (i_* 𝒪_X(-2))[1]`, giving `dim_k ℍ⁰(ℙ³, K^•(f)) = 2 ≠ 1 = dim_k H⁰(X, 𝒪_X)`.
  (The same phenomenon also occurs for minimal generators, e.g. the twisted cubic
  `V₊(x₀x₂ - x₁², x₀x₃ - x₁x₂, x₁x₃ - x₂²) ⊂ ℙ³_k`, where `dim_k ℍ⁰ = 8 ≠ 1`.)

Reading choices:
* `ℙⁿ_k = Proj k[x₀, …, xₙ]` and `X = V₊(f₁, …, fₘ) = Proj (k[x₀, …, xₙ] / (f₁, …, fₘ))` use
  Mathlib's `AlgebraicGeometry.Proj`, with smoothness `AlgebraicGeometry.Smooth` over `Spec k` and
  irreducibility/reducedness `AlgebraicGeometry.IsIntegral`.
* Twisting sheaves `𝒪_{ℙⁿ}(t)` (`t : ℤ`) are defined directly via degree-`t` homogeneous fractions
  in `Localization.AtPrime x`, and `K^•(f)` is the cochain Koszul complex in degrees `-m, …, 0`.
* Sheaf cohomology `Hⁱ(X, 𝒪_X)` and hypercohomology `ℍⁱ(ℙⁿ, K^•(f))` are defined in the derived
  category of sheaves of `k`-vector spaces via `Hom_{D(Sh_k(Y))}(k[0], K[i])`.
* Quantifying `i : ℕ` inside the negated universal claim makes the negation stronger (it fails
  already in a nonnegative cohomological degree `i = 0`).
-/

namespace OMA.S_mo_271639

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DirectSum

/-! ### Projective space and homogeneous vanishing locus -/

/-- The polynomial ring `k[x₀, …, xₙ]` in `n + 1` variables over a field `k`. -/
abbrev PolyRing (k : Type) [Field k] (n : ℕ) : Type :=
  MvPolynomial (Fin (n + 1)) k

/-- The standard `ℕ`-grading of `k[x₀, …, xₙ]` by total degree. -/
abbrev polyGrading (k : Type) [Field k] (n : ℕ) : ℕ → Submodule k (PolyRing k n) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- The canonical `GradedRing` instance on `polyGrading k n`. -/
noncomputable scoped instance polyGradedRing (k : Type) [Field k] (n : ℕ) :
    GradedRing (polyGrading k n) :=
  MvPolynomial.gradedAlgebra

/-- Projective `n`-space `ℙⁿ_k = Proj k[x₀, …, xₙ]`. -/
noncomputable abbrev projSpace (k : Type) [Field k] (n : ℕ) : Scheme.{0} :=
  AlgebraicGeometry.Proj (polyGrading k n)

/-- The homogeneous ideal `(f₁, …, fₘ) ⊆ k[x₀, …, xₙ]`. -/
noncomputable def vanishingIdeal {k : Type} [Field k] {n m : ℕ} (f : Fin m → PolyRing k n) :
    Ideal (PolyRing k n) :=
  Ideal.span (Set.range f)

/-- The induced `ℕ`-grading on the quotient ring `k[x₀, …, xₙ] / (f₁, …, fₘ)`. -/
noncomputable def quotientGrading {k : Type} [Field k] {n m : ℕ} (f : Fin m → PolyRing k n) :
    ℕ → Submodule k (PolyRing k n ⧸ vanishingIdeal f) :=
  fun r => Submodule.map (Ideal.Quotient.mkₐ k (vanishingIdeal f)).toLinearMap (polyGrading k n r)

/-- The quotient of `k[x₀, …, xₙ]` by a homogeneous ideal inherits a `GradedRing` structure. -/
noncomputable def quotientGradedRing {k : Type} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    GradedRing (quotientGrading f) := by
  have hI : (vanishingIdeal f).IsHomogeneous (polyGrading k n) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨j, rfl⟩
    exact ⟨d j, hf j⟩
  let qLin : PolyRing k n →ₗ[k] PolyRing k n ⧸ vanishingIdeal f :=
    (Ideal.Quotient.mkₐ k (vanishingIdeal f)).toLinearMap
  have h_one : (1 : PolyRing k n ⧸ vanishingIdeal f) ∈ quotientGrading f 0 :=
    ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk (vanishingIdeal f))⟩
  have h_mul : ∀ ⦃i j : ℕ⦄ {a b : PolyRing k n ⧸ vanishingIdeal f},
      a ∈ quotientGrading f i → b ∈ quotientGrading f j → a * b ∈ quotientGrading f (i + j) := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb,
      map_mul (Ideal.Quotient.mk (vanishingIdeal f)) a b⟩
  let toDS : PolyRing k n →+ ⨁ r, quotientGrading f r :=
    (DirectSum.map (fun r => (qLin.submoduleMap (polyGrading k n r)).toAddMonoidHom)).comp
      (DirectSum.decomposeAddEquiv (polyGrading k n)).toAddMonoidHom
  have hker : ∀ x ∈ vanishingIdeal f, toDS x = 0 := by
    intro x hx
    ext r
    change Ideal.Quotient.mk (vanishingIdeal f)
      (DirectSum.decompose (polyGrading k n) x r : PolyRing k n) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.IsHomogeneous.mem_iff (polyGrading k n) hI).mp hx r
  let decompHom : (PolyRing k n ⧸ vanishingIdeal f) →+ ⨁ r, quotientGrading f r :=
    QuotientAddGroup.lift (vanishingIdeal f).toAddSubgroup toDS hker
  refine
    { one_mem := h_one
      mul_mem := h_mul
      decompose' := decompHom
      left_inv := fun y => by
        classical
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        change DirectSum.coeAddMonoidHom (quotientGrading f) (toDS x) = qLin x
        have hdecomp := DirectSum.sum_support_decompose (polyGrading k n) x
        conv_rhs => rw [← hdecomp]
        rw [map_sum]
        have htoDS : toDS x = ∑ r ∈ (DirectSum.decompose (polyGrading k n) x).support,
            DirectSum.of (fun r => quotientGrading f r) r
              ⟨qLin (DirectSum.decompose (polyGrading k n) x r : PolyRing k n),
                ⟨_, (DirectSum.decompose (polyGrading k n) x r).2, rfl⟩⟩ := by
          ext s
          change qLin (DirectSum.decompose (polyGrading k n) x s : PolyRing k n) =
            ((∑ r ∈ (DirectSum.decompose (polyGrading k n) x).support,
              DirectSum.of (fun r => quotientGrading f r) r
                ⟨qLin (DirectSum.decompose (polyGrading k n) x r : PolyRing k n),
                  ⟨_, (DirectSum.decompose (polyGrading k n) x r).2, rfl⟩⟩) s : PolyRing k n ⧸ vanishingIdeal f)
          rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
          by_cases hs : s ∈ (DirectSum.decompose (polyGrading k n) x).support
          · rw [Finset.sum_eq_single s]
            · simp
            · intro b _ hbs; rw [DirectSum.of_eq_of_ne b s _ hbs.symm]; rfl
            · intro hns; exact absurd hs hns
          · have h0 : DirectSum.decompose (polyGrading k n) x s = 0 := by
              by_contra hne; exact hs (DFinsupp.mem_support_iff.mpr hne)
            rw [h0, ZeroMemClass.coe_zero, map_zero]
            symm
            apply Finset.sum_eq_zero
            intro b hb
            have hbs : b ≠ s := fun h => hs (h ▸ hb)
            rw [DirectSum.of_eq_of_ne b s _ hbs.symm]; rfl
        rw [htoDS, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp [DirectSum.coeAddMonoidHom_of]
      right_inv := fun z => by
        induction z using DirectSum.induction_on with
        | zero => exact map_zero decompHom
        | of r b =>
          rcases b with ⟨_, ⟨a, ha, rfl⟩⟩
          rw [DirectSum.coeAddMonoidHom_of]
          change toDS a = DirectSum.of (fun r => quotientGrading f r) r ⟨qLin a, ⟨a, ha, rfl⟩⟩
          ext s
          change (qLin.submoduleMap (polyGrading k n s)
            (DirectSum.decompose (polyGrading k n) a s)).1 = _
          rw [DirectSum.decompose_of_mem (polyGrading k n) ha]
          by_cases hs : r = s
          · subst hs; simp [qLin]
          · rw [DirectSum.of_eq_of_ne r s _ (Ne.symm hs),
              DirectSum.of_eq_of_ne r s _ (Ne.symm hs)]
            simp [qLin]
        | add u v hu hv =>
          rw [map_add, map_add, hu, hv] }

/-- The closed subscheme `X = V₊(f₁, …, fₘ) = Proj (k[x₀, …, xₙ] / (f₁, …, fₘ))`. -/
noncomputable def vanishingScheme (k : Type) [Field k] (n m : ℕ)
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    Scheme.{0} :=
  letI := quotientGradedRing d f hf
  AlgebraicGeometry.Proj (quotientGrading f)

/-- The canonical ring map `k → (k[x₀, …, xₙ] / (f₁, …, fₘ))₀`. -/
noncomputable def kToQuotDegZero {k : Type} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    letI := quotientGradedRing d f hf
    k →+* quotientGrading f 0 :=
  letI := quotientGradedRing d f hf
  { toFun := fun c =>
      ⟨Ideal.Quotient.mk (vanishingIdeal f) (MvPolynomial.C c),
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, rfl⟩⟩
    map_one' := by ext; simp
    map_mul' := fun a b => by ext; simp
    map_zero' := by ext; simp
    map_add' := fun a b => by ext; simp }

/-- The structure morphism `X = V₊(f₁, …, fₘ) ⟶ Spec k`. -/
noncomputable def vanishingToSpec (k : Type) [Field k] (n m : ℕ)
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    vanishingScheme k n m d f hf ⟶ Scheme.Spec.obj (.op (CommRingCat.of k)) :=
  letI := quotientGradedRing d f hf
  Proj.toSpecZero (quotientGrading f) ≫
    Scheme.Spec.map (CommRingCat.ofHom (kToQuotDegZero d f hf)).op

/-! ### Sheaves of `k`-vector spaces and hypercohomology -/

/-- Sheaves of `k`-vector spaces on a topological space `Y`. -/
abbrev SheafMod (k : Type) [Field k] (Y : TopCat.{0}) : Type 1 :=
  TopCat.Sheaf (ModuleCat.{0} k) Y

/-- The canonical `k`-linear structure on `SheafMod k Y`. -/
noncomputable instance sheafModLinear (k : Type) [Field k] (Y : TopCat.{0}) :
    Linear k (SheafMod k Y) where
  homModule _F _G :=
    { smul := fun c φ => ⟨c • φ.hom⟩
      one_smul := fun φ => Sheaf.hom_ext (one_smul k φ.hom)
      mul_smul := fun a b φ => Sheaf.hom_ext (mul_smul a b φ.hom)
      smul_zero := fun a => Sheaf.hom_ext (smul_zero a)
      smul_add := fun a φ ψ => Sheaf.hom_ext (smul_add a φ.hom ψ.hom)
      add_smul := fun a b φ => Sheaf.hom_ext (add_smul a b φ.hom)
      zero_smul := fun φ => Sheaf.hom_ext (zero_smul k φ.hom) }
  smul_comp := fun _ _ _ c φ ψ => Sheaf.hom_ext (Linear.smul_comp _ _ _ c φ.hom ψ.hom)
  comp_smul := fun _ _ _ φ c ψ => Sheaf.hom_ext (Linear.comp_smul _ _ _ φ.hom c ψ.hom)

/-- The constant sheaf `k` on `Y`. -/
noncomputable def constSheafOne (k : Type) [Field k] (Y : TopCat.{0}) : SheafMod k Y :=
  (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} k)).obj (ModuleCat.of k k)

/-- Hypercohomology `ℍⁱ(Y, K) = Hom_{D(Sh_k(Y))}(k[0], K[i])` as a `k`-vector space. -/
noncomputable def hypercohomology (k : Type) [Field k] (Y : TopCat.{0})
    (K : CochainComplex (SheafMod k Y) ℤ) (i : ℤ) : Type 1 :=
  letI := HasDerivedCategory.standard (SheafMod k Y)
  (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶
    (DerivedCategory.Q.obj K)⟦i⟧

noncomputable instance hypercohomologyAddCommGroup (k : Type) [Field k] (Y : TopCat.{0})
    (K : CochainComplex (SheafMod k Y) ℤ) (i : ℤ) :
    AddCommGroup (hypercohomology k Y K i) :=
  letI := HasDerivedCategory.standard (SheafMod k Y)
  inferInstanceAs (AddCommGroup
    ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶
      (DerivedCategory.Q.obj K)⟦i⟧))

noncomputable instance hypercohomologyModule (k : Type) [Field k] (Y : TopCat.{0})
    (K : CochainComplex (SheafMod k Y) ℤ) (i : ℤ) :
    Module k (hypercohomology k Y K i) :=
  letI := HasDerivedCategory.standard (SheafMod k Y)
  inferInstanceAs (Module k
    ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶
      (DerivedCategory.Q.obj K)⟦i⟧))

/-- Sheaf cohomology `Hⁱ(Y, F) = ℍⁱ(Y, F[0])` of a single sheaf `F` of `k`-vector spaces. -/
noncomputable abbrev sheafCohomology (k : Type) [Field k] (Y : TopCat.{0})
    (F : SheafMod k Y) (i : ℤ) : Type 1 :=
  hypercohomology k Y ((HomologicalComplex.single (SheafMod k Y) (ComplexShape.up ℤ) 0).obj F) i

/-- The structure sheaf `𝒪_X` of a `k`-scheme `p : X ⟶ Spec k`, viewed as a sheaf of
`k`-vector spaces on `X`. -/
noncomputable def structureSheafMod {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Scheme.Spec.obj (.op (CommRingCat.of k))) : SheafMod k X.carrier :=
  let α : ∀ U : Opens X.carrier, k →+* Γ(X, U) := fun U =>
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫
      X.presheaf.map (homOfLE le_top).op).hom
  let F : (Opens X.carrier)ᵒᵖ ⥤ ModuleCat.{0} k :=
    { obj := fun U =>
        letI : Module k Γ(X, U.unop) := RingHom.toModule (α U.unop)
        ModuleCat.of k Γ(X, U.unop)
      map := fun {U V} i =>
        letI : Module k Γ(X, U.unop) := RingHom.toModule (α U.unop)
        letI : Module k Γ(X, V.unop) := RingHom.toModule (α V.unop)
        ModuleCat.ofHom
          { toFun := X.presheaf.map i
            map_add' := map_add (X.presheaf.map i).hom
            map_smul' := fun c x => by
              change X.presheaf.map i (α U.unop c * x) = α V.unop c * X.presheaf.map i x
              rw [map_mul]
              congr 1
              change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫
                X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map i) c = _
              rw [← Functor.map_comp]
              rfl }
      map_id := fun U => by
        let _ : Module k Γ(X, U.unop) := RingHom.toModule (α U.unop)
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact congr_fun (congr_arg (fun φ : Γ(X, U.unop) ⟶ Γ(X, U.unop) =>
          (φ : Γ(X, U.unop) → Γ(X, U.unop))) (X.presheaf.map_id U)) x
      map_comp := fun {U V W} f g => by
        let _ : Module k Γ(X, U.unop) := RingHom.toModule (α U.unop)
        let _ : Module k Γ(X, W.unop) := RingHom.toModule (α W.unop)
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact congr_fun (congr_arg (fun φ : Γ(X, U.unop) ⟶ Γ(X, W.unop) =>
          (φ : Γ(X, U.unop) → Γ(X, W.unop))) (X.presheaf.map_comp f g)) x }
  ⟨F, by
    change TopCat.Presheaf.IsSheaf F
    rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k))]
    have hcomp : F ⋙ forget (ModuleCat.{0} k) = X.presheaf ⋙ forget CommRingCat := rfl
    rw [hcomp]
    exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) X.presheaf).mp
      X.sheaf.property⟩

/-! ### Twisting sheaves `𝒪_{ℙⁿ}(t)` and the Koszul complex `K_•(f)` -/

/-- The stalk of `𝒪_{ℙⁿ}(t)` at a homogeneous prime `x ∈ ℙⁿ_k`: the degree-`t` homogeneous
elements of `Localization.AtPrime x`. -/
noncomputable def twistedStalk (k : Type) [Field k] (n : ℕ) (t : ℤ)
    (x : ProjectiveSpectrum (polyGrading k n)) :
    Submodule k (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) where
  carrier := { q | ∃ (i j : ℕ) (r : polyGrading k n i) (s : polyGrading k n j)
    (hs : s.1 ∉ x.asHomogeneousIdeal), (i : ℤ) - (j : ℤ) = t ∧
    q = Localization.mk r.1 ⟨s.1, hs⟩ }
  zero_mem' := by
    classical
    have hrel : ∃ v : Fin (n + 1), MvPolynomial.X v ∉ x.asHomogeneousIdeal := by
      by_contra hall
      push Not at hall
      apply x.not_irrelevant_le
      intro g hg
      rw [HomogeneousIdeal.mem_irrelevant_iff] at hg
      have hdecomp := DirectSum.sum_support_decompose (polyGrading k n) g
      rw [← hdecomp]
      apply Ideal.sum_mem
      intro r _
      by_cases hr : r = 0
      · subst hr
        have h0 : (DirectSum.decompose (polyGrading k n) g 0 : PolyRing k n) = 0 := by
          simpa [GradedRing.proj_apply] using hg
        rw [h0]; exact Ideal.zero_mem _
      · have hhom : (DirectSum.decompose (polyGrading k n) g r : PolyRing k n).IsHomogeneous r :=
          (DirectSum.decompose (polyGrading k n) g r).2
        rw [MvPolynomial.as_sum (DirectSum.decompose (polyGrading k n) g r : PolyRing k n)]
        apply Ideal.sum_mem
        intro mon hmon
        have hdeg : mon.sum (fun _ e => e) = r := by
          have := hhom (MvPolynomial.mem_support_iff.mp hmon)
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
        have hne : mon ≠ 0 := by
          intro h0; subst h0; simp at hdeg; exact hr hdeg.symm
        obtain ⟨v, hv⟩ : ∃ v, 0 < mon v := by
          by_contra hnone; push Not at hnone
          apply hne; ext v; exact Nat.eq_zero_of_le_zero (hnone v)
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
        have hvmem : v ∈ mon.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hv)
        rw [← Finset.mul_prod_erase _ _ hvmem]
        have hpow : (MvPolynomial.X v : PolyRing k n) ^ mon v ∈ x.asHomogeneousIdeal.toIdeal := by
          obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hv)
          rw [he, pow_succ]
          exact Ideal.mul_mem_left _ _ (hall v)
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hpow)
    obtain ⟨v, hv⟩ := hrel
    let j : ℕ := (-t).toNat
    let i : ℕ := (t + j).toNat
    have hij : (i : ℤ) - (j : ℤ) = t := by
      have hj : 0 ≤ t + (j : ℤ) := by omega
      omega
    have hs : ((MvPolynomial.X v : PolyRing k n) ^ j) ∉ x.asHomogeneousIdeal := by
      intro hmem
      exact hv (x.isPrime.mem_of_pow_mem j hmem)
    have hshom : ((MvPolynomial.X v : PolyRing k n) ^ j) ∈ polyGrading k n j := by
      simpa using (MvPolynomial.isHomogeneous_X k v).pow j
    refine ⟨i, j, ⟨0, zero_mem _⟩, ⟨(MvPolynomial.X v) ^ j, hshom⟩, hs, hij, ?_⟩
    simp [Localization.mk_zero]
  add_mem' := by
    rintro _ _ ⟨i₁, j₁, r₁, s₁, hs₁, h₁, rfl⟩ ⟨i₂, j₂, r₂, s₂, hs₂, h₂, rfl⟩
    have hdeg : i₁ + j₂ = i₂ + j₁ := by omega
    have hmem : r₁.1 * s₂.1 + r₂.1 * s₁.1 ∈ polyGrading k n (i₁ + j₂) := by
      refine add_mem (SetLike.GradedMul.mul_mem r₁.2 s₂.2) ?_
      rw [hdeg]
      exact SetLike.GradedMul.mul_mem r₂.2 s₁.2
    have hsmem : s₁.1 * s₂.1 ∈ polyGrading k n (j₁ + j₂) :=
      SetLike.GradedMul.mul_mem s₁.2 s₂.2
    have hsnin : s₁.1 * s₂.1 ∉ x.asHomogeneousIdeal :=
      x.isPrime.mul_notMem hs₁ hs₂
    refine ⟨i₁ + j₂, j₁ + j₂, ⟨r₁.1 * s₂.1 + r₂.1 * s₁.1, hmem⟩,
      ⟨s₁.1 * s₂.1, hsmem⟩, hsnin, by omega, ?_⟩
    rw [Localization.add_mk]
    congr 1; ring
  smul_mem' := by
    rintro c _ ⟨i, j, r, s, hs, hij, rfl⟩
    refine ⟨i, j, ⟨c • r.1, Submodule.smul_mem _ c r.2⟩, s, hs, hij, ?_⟩
    rw [Localization.smul_mk]

/-- Predicate that a dependent section on `U` is a single homogeneous fraction of degree `t`. -/
def IsTwistedFraction {k : Type} [Field k] {n : ℕ} (t : ℤ)
    {U : Opens (projSpace k n).carrier}
    (f : ∀ x : U, twistedStalk k n t x.1) : Prop :=
  ∃ (i j : ℕ) (r : polyGrading k n i) (s : polyGrading k n j)
    (hs : ∀ x : U, s.1 ∉ (x.1 : ProjectiveSpectrum (polyGrading k n)).asHomogeneousIdeal),
    (i : ℤ) - (j : ℤ) = t ∧ ∀ x : U, (f x).1 = Localization.mk r.1 ⟨s.1, hs x⟩

/-- `IsTwistedFraction` is a prelocal predicate. -/
noncomputable def isTwistedFractionPrelocal (k : Type) [Field k] (n : ℕ) (t : ℤ) :
    TopCat.PrelocalPredicate (fun x : (projSpace k n).carrier =>
      (twistedStalk k n t x : Type)) where
  pred := IsTwistedFraction t
  res := by
    rintro V U i f ⟨a, b, r, s, hs, hab, h⟩
    exact ⟨a, b, r, s, fun x => hs (i x), hab, fun x => h (i x)⟩

/-- Local predicate for sections of `𝒪_{ℙⁿ}(t)`. -/
noncomputable def isLocallyTwistedFraction (k : Type) [Field k] (n : ℕ) (t : ℤ) :
    TopCat.LocalPredicate (fun x : (projSpace k n).carrier =>
      (twistedStalk k n t x : Type)) :=
  (isTwistedFractionPrelocal k n t).sheafify

/-- The `k`-vector space of sections of `𝒪_{ℙⁿ}(t)` on an open set `U ⊆ ℙⁿ_k`. -/
noncomputable def twistedSections (k : Type) [Field k] (n : ℕ) (t : ℤ)
    (U : Opens (projSpace k n).carrier) :
    Submodule k (∀ x : U, twistedStalk k n t x.1) where
  carrier := { f | (isLocallyTwistedFraction k n t).pred f }
  zero_mem' := by
    intro ⟨x, hxU⟩
    have h0 := (twistedStalk k n t x).zero_mem
    rcases h0 with ⟨i, j, r, s, hs, hij, _⟩
    let V : Opens (projSpace k n).carrier :=
      U ⊓ ProjectiveSpectrum.basicOpen (polyGrading k n) s.1
    refine ⟨V, ⟨hxU, hs⟩, Opens.infLELeft _ _, i, j, ⟨0, zero_mem _⟩, s, fun y => y.2.2, hij, ?_⟩
    intro y
    simp [Localization.mk_zero]
  add_mem' := by
    intro f g hf hg ⟨x, hxU⟩
    rcases hf ⟨x, hxU⟩ with ⟨V₁, hx₁, hV₁U, i₁, j₁, r₁, s₁, hs₁, h₁, eq₁⟩
    rcases hg ⟨x, hxU⟩ with ⟨V₂, hx₂, hV₂U, i₂, j₂, r₂, s₂, hs₂, h₂, eq₂⟩
    have hdeg : i₁ + j₂ = i₂ + j₁ := by omega
    have hmem : r₁.1 * s₂.1 + r₂.1 * s₁.1 ∈ polyGrading k n (i₁ + j₂) := by
      refine add_mem (SetLike.GradedMul.mul_mem r₁.2 s₂.2) ?_
      rw [hdeg]
      exact SetLike.GradedMul.mul_mem r₂.2 s₁.2
    have hsmem : s₁.1 * s₂.1 ∈ polyGrading k n (j₁ + j₂) :=
      SetLike.GradedMul.mul_mem s₁.2 s₂.2
    refine ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, Opens.infLELeft V₁ V₂ ≫ hV₁U,
      i₁ + j₂, j₁ + j₂, ⟨r₁.1 * s₂.1 + r₂.1 * s₁.1, hmem⟩, ⟨s₁.1 * s₂.1, hsmem⟩,
      fun y => (y.1 : ProjectiveSpectrum (polyGrading k n)).isPrime.mul_notMem
        (hs₁ ⟨y.1, y.2.1⟩) (hs₂ ⟨y.1, y.2.2⟩), by omega, ?_⟩
    intro ⟨y, hy₁, hy₂⟩
    have e1 : (f (hV₁U ⟨y, hy₁⟩)).1 = Localization.mk r₁.1 ⟨s₁.1, hs₁ ⟨y, hy₁⟩⟩ :=
      eq₁ ⟨y, hy₁⟩
    have e2 : (g (hV₂U ⟨y, hy₂⟩)).1 = Localization.mk r₂.1 ⟨s₂.1, hs₂ ⟨y, hy₂⟩⟩ :=
      eq₂ ⟨y, hy₂⟩
    change (f (hV₁U ⟨y, hy₁⟩)).1 + (g (hV₂U ⟨y, hy₂⟩)).1 = _
    rw [e1, e2, Localization.add_mk]
    congr 1; ring
  smul_mem' := by
    intro c f hf ⟨x, hxU⟩
    rcases hf ⟨x, hxU⟩ with ⟨V, hxV, hVU, i, j, r, s, hs, hij, eqf⟩
    refine ⟨V, hxV, hVU, i, j, ⟨c • r.1, Submodule.smul_mem _ c r.2⟩, s, hs, hij, ?_⟩
    intro ⟨y, hyV⟩
    have ef : (f (hVU ⟨y, hyV⟩)).1 = Localization.mk r.1 ⟨s.1, hs ⟨y, hyV⟩⟩ := eqf ⟨y, hyV⟩
    change c • (f (hVU ⟨y, hyV⟩)).1 = _
    rw [ef, Localization.smul_mk]

noncomputable instance (k : Type) [Field k] (n : ℕ) (t : ℤ)
    (U : Opens (projSpace k n).carrier) : AddCommGroup (twistedSections k n t U) :=
  @Submodule.addCommGroup k (∀ x : U, twistedStalk k n t x.1) _ _ _ (twistedSections k n t U)

/-- Restriction linear map on sections of `𝒪_{ℙⁿ}(t)`. -/
noncomputable def resTwisted {k : Type} [Field k] {n : ℕ} (t : ℤ)
    {U V : Opens (projSpace k n).carrier} (i : V ⟶ U) :
    twistedSections k n t U →ₗ[k] twistedSections k n t V where
  toFun s := ⟨fun x => s.1 (i x), (isLocallyTwistedFraction k n t).res i s.1 s.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The twisting sheaf `𝒪_{ℙⁿ}(t)` on `ℙⁿ_k` as a sheaf of `k`-vector spaces. -/
noncomputable def twistingSheaf (k : Type) [Field k] (n : ℕ) (t : ℤ) :
    SheafMod k (projSpace k n).carrier :=
  ⟨{ obj := fun U => ModuleCat.of k (twistedSections k n t U.unop)
     map := fun i => ModuleCat.ofHom (resTwisted t i.unop)
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl },
   by
     change TopCat.Presheaf.IsSheaf _
     rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k))]
     exact (TopCat.subsheafToTypes (isLocallyTwistedFraction k n t)).property⟩

/-- Multiplication by a homogeneous polynomial `g` of degree `dg` on sections over `U`. -/
noncomputable def mulHomPolyApp {k : Type} [Field k] {n : ℕ}
    (g : PolyRing k n) (dg : ℕ) (hg : g.IsHomogeneous dg)
    {t t' : ℤ} (ht : t + (dg : ℤ) = t') (U : Opens (projSpace k n).carrier) :
    twistedSections k n t U →ₗ[k] twistedSections k n t' U where
  toFun s :=
    ⟨fun x =>
      ⟨Localization.mk g 1 * (s.1 x).1, by
        rcases (s.1 x).2 with ⟨i, j, r, q, hq, hij, eqx⟩
        refine ⟨dg + i, j, ⟨g * r.1, SetLike.GradedMul.mul_mem hg r.2⟩, q, hq,
          by omega, ?_⟩
        rw [eqx, Localization.mk_mul, one_mul]⟩,
      by
        intro ⟨x, hxU⟩
        rcases s.2 ⟨x, hxU⟩ with ⟨V, hxV, hVU, i, j, r, q, hq, hij, eqx⟩
        refine ⟨V, hxV, hVU, dg + i, j, ⟨g * r.1, SetLike.GradedMul.mul_mem hg r.2⟩,
          q, hq, by omega, ?_⟩
        intro ⟨y, hyV⟩
        have ey : (s.1 (hVU ⟨y, hyV⟩)).1 = Localization.mk r.1 ⟨q.1, hq ⟨y, hyV⟩⟩ :=
          eqx ⟨y, hyV⟩
        change Localization.mk g 1 * (s.1 (hVU ⟨y, hyV⟩)).1 = _
        rw [ey, Localization.mk_mul, one_mul]⟩
  map_add' a b := by
    apply Subtype.ext; funext x; apply Subtype.ext; exact mul_add _ _ _
  map_smul' c a := by
    apply Subtype.ext; funext x; apply Subtype.ext
    exact mul_smul_comm c (Localization.mk g 1) (a.1 x).1

/-- Multiplication by a homogeneous polynomial `g` of degree `dg` gives a morphism of sheaves
`𝒪_{ℙⁿ}(t) ⟶ 𝒪_{ℙⁿ}(t')` whenever `t + dg = t'`. -/
noncomputable def mulHomPoly {k : Type} [Field k] {n : ℕ}
    (g : PolyRing k n) (dg : ℕ) (hg : g.IsHomogeneous dg)
    {t t' : ℤ} (ht : t + (dg : ℤ) = t') :
    twistingSheaf k n t ⟶ twistingSheaf k n t' :=
  ⟨{ app := fun U => ModuleCat.ofHom (mulHomPolyApp g dg hg ht U.unop)
     naturality := fun _ _ _ => rfl }⟩

/-- The `p`-th term of the Koszul complex `K_•(f₁, …, fₘ)` on `ℙⁿ_k`:
the finite direct sum `⨁_{|s| = -p} 𝒪_{ℙⁿ}(-∑_{j ∈ s} d_j)`. -/
noncomputable def koszulTerm (k : Type) [Field k] (n m : ℕ)
    (d : Fin m → ℕ) (p : ℤ) : SheafMod k (projSpace k n).carrier :=
  ⟨{ obj := fun U =>
      ModuleCat.of k (∀ s : { s : Finset (Fin m) // (s.card : ℤ) = -p },
        twistedSections k n (- ∑ j ∈ s.1, (d j : ℤ)) U.unop)
     map := fun i =>
       ModuleCat.ofHom
         { toFun := fun α s => resTwisted (- ∑ j ∈ s.1, (d j : ℤ)) i.unop (α s)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl },
   by
     change TopCat.Presheaf.IsSheaf _
     rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k))]
     apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
     intro J U sf hcomp
     have hsh : ∀ s : { s : Finset (Fin m) // (s.card : ℤ) = -p },
         TopCat.Presheaf.IsSheafUniqueGluing
           ((twistingSheaf k n (- ∑ j ∈ s.1, (d j : ℤ))).obj ⋙ forget (ModuleCat.{0} k)) := fun s =>
       (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
         ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k)) _).mp
           (twistingSheaf k n (- ∑ j ∈ s.1, (d j : ℤ))).property)
     have glue : ∀ s : { s : Finset (Fin m) // (s.card : ℤ) = -p }, ∃! g, ∀ j : J,
         ((twistingSheaf k n (- ∑ j ∈ s.1, (d j : ℤ))).obj.map (Opens.leSupr U j).op) g = sf j s :=
       fun s => hsh s U (fun j => sf j s) fun j₁ j₂ => congr_fun (hcomp j₁ j₂) s
     refine ⟨fun s => (glue s).choose, fun j => funext fun s => (glue s).choose_spec.1 j, ?_⟩
     intro g hg
     funext s
     exact (glue s).choose_spec.2 (g s) (fun j => congr_fun (hg j) s)⟩

/-- The linear map underlying `koszulDiff` on sections over `U`. -/
noncomputable def koszulDiffApp {k : Type} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j))
    {p q : ℤ} (hpq : p + 1 = q) (U : Opens (projSpace k n).carrier) :
    (∀ s : { s : Finset (Fin m) // (s.card : ℤ) = -p },
      twistedSections k n (- ∑ j ∈ s.1, (d j : ℤ)) U) →ₗ[k]
    (∀ s : { s : Finset (Fin m) // (s.card : ℤ) = -q },
      twistedSections k n (- ∑ j ∈ s.1, (d j : ℤ)) U) :=
  LinearMap.pi fun s =>
    ∑ j : Fin m,
      if hj : j ∉ s.1 then
        let s' : { s : Finset (Fin m) // (s.card : ℤ) = -p } :=
          ⟨insert j s.1, by rw [Finset.card_insert_of_notMem hj]; have := s.2; omega⟩
        let ht : (- ∑ a ∈ s'.1, (d a : ℤ)) + (d j : ℤ) = - ∑ a ∈ s.1, (d a : ℤ) := by
          simp [s', Finset.sum_insert hj]
        ((-1 : k) ^ (s.1.filter (· < j)).card) •
          ((mulHomPolyApp (f j) (d j) (hf j) ht U).comp (LinearMap.proj s'))
      else 0

/-- The non-trivial differential `K^p(f) ⟶ K^q(f)` when `p + 1 = q`. -/
noncomputable def koszulDiffPos {k : Type} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j))
    {p q : ℤ} (hpq : p + 1 = q) : koszulTerm k n m d p ⟶ koszulTerm k n m d q :=
  ⟨{ app := fun U => ModuleCat.ofHom (koszulDiffApp d f hf hpq U.unop)
     naturality := fun U V i => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext; intro α
       dsimp only [koszulTerm] at α
       funext s
       change koszulDiffApp d f hf hpq V.unop (fun s' => resTwisted _ i.unop (α s')) s =
         resTwisted (- ∑ j ∈ s.1, (d j : ℤ)) i.unop (koszulDiffApp d f hf hpq U.unop α s)
       simp only [koszulDiffApp, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
         map_sum]
       apply Finset.sum_congr rfl
       intro j _
       by_cases hj : j ∉ s.1
       · simp only [dif_pos hj, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
           map_smul]
         rfl
       · simp only [dif_neg hj, LinearMap.zero_apply, map_zero] }⟩

/-- The differential `d^{p, q} : K^p(f) ⟶ K^q(f)` of the Koszul complex on `ℙⁿ_k`. -/
noncomputable def koszulDiff (k : Type) [Field k] (n m : ℕ)
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (p q : ℤ) : koszulTerm k n m d p ⟶ koszulTerm k n m d q :=
  if hpq : p + 1 = q then koszulDiffPos d f hf hpq else 0

/-- The cochain Koszul complex `K^•(f₁, …, fₘ)` on `ℙⁿ_k`, concentrated in degrees `-m, …, 0`. -/
noncomputable def koszulComplex (k : Type) [Field k] (n m : ℕ)
    (d : Fin m → ℕ) (f : Fin m → PolyRing k n) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    CochainComplex (SheafMod k (projSpace k n).carrier) ℤ where
  X := koszulTerm k n m d
  d := koszulDiff k n m d f hf
  shape := fun p q hpq => dif_neg hpq
  d_comp_d' := fun p q r hpq hqr => by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    have h1 : koszulDiff k n m d f hf p q = koszulDiffPos d f hf hpq' := dif_pos hpq'
    have h2 : koszulDiff k n m d f hf q r = koszulDiffPos d f hf hqr' := dif_pos hqr'
    rw [h1, h2]
    apply Sheaf.hom_ext
    apply NatTrans.ext; funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro α
    dsimp only [koszulTerm] at α
    funext u
    apply Subtype.ext; funext x; apply Subtype.ext
    change ((koszulDiffApp d f hf hqr' U.unop (koszulDiffApp d f hf hpq' U.unop α) u).1 x).1 = 0
    unfold koszulDiffApp
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply,
      AddSubmonoidClass.coe_finsetSum]
    let xp : ProjectiveSpectrum (polyGrading k n) := x.1
    let _ : xp.asHomogeneousIdeal.toIdeal.IsPrime := xp.isPrime
    let term : Fin m × Fin m → Localization.AtPrime xp.asHomogeneousIdeal.toIdeal :=
      fun a => if h : a.1 ∉ u.1 ∧ a.2 ∉ u.1 ∧ a.1 ≠ a.2 then
        ((-1 : k) ^ ((u.1.filter (· < a.1)).card + ((insert a.1 u.1).filter (· < a.2)).card)) •
          (Localization.mk (f a.1 * f a.2) 1 *
            ((α ⟨insert a.2 (insert a.1 u.1), by
              rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
                  Finset.card_insert_of_notMem h.1]; have := u.2; omega⟩).1 x).1)
      else 0
    trans (∑ j : Fin m, ∑ l : Fin m, term (j, l))
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∉ u.1
      · simp only [dif_pos hj, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.pi_apply, LinearMap.sum_apply, Pi.smul_apply, SetLike.val_smul]
        change ((-1 : k) ^ (u.1.filter (· < j)).card) •
          (Localization.mk (f j) 1 *
            ((∑ l : Fin m, _ : twistedSections k n _ U.unop).1 x).1) = _
        simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
          Finset.mul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro l _
        simp only [term]
        by_cases hlj : l ∉ insert j u.1
        · have hl : l ∉ u.1 := fun hlu => hlj (Finset.mem_insert_of_mem hlu)
          have hne : j ≠ l := fun h => hlj (h ▸ Finset.mem_insert_self j u.1)
          have hcond : j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l := ⟨hj, hl, hne⟩
          simp only [dif_pos hlj, dif_pos hcond, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.proj_apply, Pi.smul_apply, SetLike.val_smul]
          change ((-1 : k) ^ _) • (Localization.mk (f j) 1 *
            (((-1 : k) ^ _) • (Localization.mk (f l) 1 * _))) = _
          rw [mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc, Localization.mk_mul, one_mul]
        · have hnot : ¬ (j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l) := by
            rintro ⟨_, hl, hne⟩
            exact hlj (by simp [hl, hne.symm])
          simp only [dif_neg hlj, dif_neg hnot, LinearMap.zero_apply]
          change _ • (Localization.mk (f j) 1 * 0) = 0
          simp
      · simp only [dif_neg hj, LinearMap.zero_apply]
        symm
        apply Finset.sum_eq_zero
        intro l _
        have hnot : ¬ (j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l) := fun h => hj h.1
        simp only [term, dif_neg hnot]
    rw [← Fintype.sum_prod_type']
    have hneg : ∀ a : Fin m × Fin m, term a.swap = - term a := by
      rintro ⟨j, l⟩
      simp only [Prod.swap_prod_mk, term]
      by_cases h : j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l
      · have h' : l ∉ u.1 ∧ j ∉ u.1 ∧ l ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
        rw [dif_pos h', dif_pos h]
        have hset : insert j (insert l u.1) = insert l (insert j u.1) := Finset.insert_comm j l u.1
        have hmul : f l * f j = f j * f l := mul_comm _ _
        have hexp :
            ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card) % 2 ≠
            ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card) % 2 := by
          rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
          · have h1 : (insert l u.1).filter (· < j) = u.1.filter (· < j) := by
              rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hlt))]
            have h2 : (insert j u.1).filter (· < l) = insert j (u.1.filter (· < l)) := by
              rw [Finset.filter_insert, if_pos hlt]
            have hjn : j ∉ u.1.filter (· < l) := fun hm => h.1 (Finset.mem_filter.mp hm).1
            rw [h1, h2, Finset.card_insert_of_notMem hjn]
            omega
          · have h1 : (insert l u.1).filter (· < j) = insert l (u.1.filter (· < j)) := by
              rw [Finset.filter_insert, if_pos hgt]
            have h2 : (insert j u.1).filter (· < l) = u.1.filter (· < l) := by
              rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hgt))]
            have hln : l ∉ u.1.filter (· < j) := fun hm => h.2.1 (Finset.mem_filter.mp hm).1
            rw [h1, h2, Finset.card_insert_of_notMem hln]
            omega
        have hsign : ((-1 : k) ^ ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card)) =
            - ((-1 : k) ^ ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card)) := by
          rcases Nat.even_or_odd ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card) with ⟨c, hc⟩ | ⟨c, hc⟩
          · have hodd : Odd ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card) :=
              Nat.odd_iff.mpr (by omega)
            rw [hodd.neg_one_pow, (Even.neg_one_pow ⟨c, hc⟩)]
          · have heven : Even ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card) :=
              Nat.even_iff.mpr (by omega)
            rw [heven.neg_one_pow, (Odd.neg_one_pow ⟨c, hc⟩), neg_neg]
        have hsub : (⟨insert j (insert l u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h'.2.1, h'.2.2.symm]),
                Finset.card_insert_of_notMem h'.1]; have := u.2; omega⟩ :
            { s : Finset (Fin m) // (s.card : ℤ) = -p }) =
            ⟨insert l (insert j u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
                Finset.card_insert_of_notMem h.1]; have := u.2; omega⟩ := Subtype.ext hset
        have hα : ((α ⟨insert j (insert l u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h'.2.1, h'.2.2.symm]),
                Finset.card_insert_of_notMem h'.1]; have := u.2; omega⟩).1 x).1 =
            ((α ⟨insert l (insert j u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
                Finset.card_insert_of_notMem h.1]; have := u.2; omega⟩).1 x).1 :=
          congr_arg (fun s : { s : Finset (Fin m) // (s.card : ℤ) = -p } => ((α s).1 x).1) hsub
        rw [hsign, hmul, hα]
        exact neg_smul
          ((-1 : k) ^ ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card))
          (Localization.mk (f j * f l) 1 *
            ((α ⟨insert l (insert j u.1), by
              rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
                  Finset.card_insert_of_notMem h.1]; have := u.2; omega⟩).1 x).1)
      · have h' : ¬ (l ∉ u.1 ∧ j ∉ u.1 ∧ l ≠ j) := fun hm => h ⟨hm.2.1, hm.1, hm.2.2.symm⟩
        rw [dif_neg h', dif_neg h, neg_zero]
    have hsplit : ∑ a : Fin m × Fin m, term a =
        (∑ a ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), term a) +
        (∑ a ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), term a) +
        (∑ a ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), term a) := by
      rw [← Finset.sum_union, ← Finset.sum_union]
      · congr 1
        ext ⟨j, l⟩
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j l with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rw [Finset.disjoint_left]
        rintro ⟨j, l⟩ h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      · rw [Finset.disjoint_left]
        rintro ⟨j, l⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    rw [hsplit]
    have hdiag : ∑ a ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), term a = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨j, l⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [term, h]
    have hlower :
        ∑ a ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), term a =
        - ∑ a ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), term a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ => a.swap) ?_ ?_ ?_ ?_
      · rintro ⟨j, l⟩ h; simpa using h
      · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ h
        exact Prod.swap_injective h
      · rintro ⟨j, l⟩ h
        exact ⟨⟨l, j⟩, by simpa using h, rfl⟩
      · rintro ⟨j, l⟩ _
        exact (hneg (l, j)).symm ▸ by simp [Prod.swap]
    rw [hdiag, add_zero, hlower, add_neg_cancel]

/-- Main theorem (MathOverflow 271639): Over every field `k`, the hypercohomology of the Koszul
complex `K_•(f₁, …, fₘ)` on `ℙⁿ_k` does NOT in general compute the sheaf cohomology `Hⁱ(X, 𝒪_X)`
of the smooth projective variety `X = V₊(f₁, …, fₘ)` defined by pairwise coprime homogeneous
polynomials of positive degree. -/
theorem main :
    ∀ (k : Type) [Field k],
    ¬ ∀ (n m : ℕ) (d : Fin m → ℕ) (f : Fin m → PolyRing k n)
        (hd : ∀ j, 0 < d j)
        (hf : ∀ j, (f j).IsHomogeneous (d j)),
        (∀ a b, a ≠ b → IsRelPrime (f a) (f b)) →
        AlgebraicGeometry.Smooth (vanishingToSpec k n m d f hf) →
        AlgebraicGeometry.IsIntegral (vanishingScheme k n m d f hf) →
        ∀ i : ℕ,
          Nonempty
            (sheafCohomology k (vanishingScheme k n m d f hf).carrier
                (structureSheafMod (vanishingToSpec k n m d f hf)) i ≃ₗ[k]
              hypercohomology k (projSpace k n).carrier
                (koszulComplex k n m d f hf) i) := by
  sorry

end OMA.S_mo_271639
