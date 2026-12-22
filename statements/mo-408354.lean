import Mathlib

/-!
# Cup product in modified (Tate) group hypercohomology

Source: https://mathoverflow.net/questions/408354 (Mikhail Borovoi, 12 November 2021)
Credit: @sobrien032

Question (MathOverflow 408354).
“I wish to define a cup-product map
$$H^n(G,M^\bullet)\to H^{n+2}(G, M^\bullet\otimes C),\quad \xi\mapsto\xi\cup\alpha,$$
where
$$ M^\bullet\otimes C=\,(\dots\to M^{-1}\otimes C\to M^0\otimes C\to M^1\otimes C\to\dots)$$
and the tensor product is taken over $\Bbb Z$.”

`main` states that right cup product by every class in ordinary `H²(G,C)` is a well-defined
additive map on Tate hypercohomology of the given bounded complex, in every integer degree.

Conventions:
* A `G`-module is a representation over `ℤ`. `GComplex ℤ G` is a cochain complex indexed by `ℤ`.
  `Bounded` requires its terms to be zero outside an integer interval. `tensorTermwise` uses
  the ordinary tensor product over `ℤ` with diagonal action and differential `d ⊗ id`.
* `tateHyper` uses the homology of the direct-sum totalization of the termwise Mathlib Tate
  complexes, with complex degree first. Mathlib splices the bar chains in negative degrees and
  bar cochains in nonnegative degrees with the norm at degrees `-1` and `0`. In bidegree `(i,j)`
  the differential is the coefficient differential plus `(-1)^i` times the Tate differential.
* The right cup product is specified by the standard extension construction. For a coefficient
  module `A`, `coeffSeq A` is `0 → A → I(A) → Q(A) → 0`, where `I(A)` is coinduced from the
  trivial subgroup, the injection sends `a` to `g ↦ g • a`, and `Q(A)` is its cokernel.
  Evaluation at the identity gives an underlying module retraction. The two ordinary connecting
  maps give `coefficientClass : H⁰(G,Q(Q(C))) → H²(G,C)`. A lift `x` corresponds to a map from
  the trivial module to `Q(Q(C))`. Pulling back the second coefficient sequence along this map
  and splicing with the first gives the extension representing `α`. Inserting the invariant
  element and taking the two connecting maps after tensoring with `M` computes its cup action
  by naturality. `main` requires that every `α` is represented and that the same cup map is
  obtained from every lift. The sequences split over the base ring before tensoring, so the
  construction applies to arbitrary terms and coefficients, including torsion.
* The request for a reference or a sketch is omitted because it concerns the form of the answer.
  The source's comments cite Nikolaus and Scholze, Theorem I.3.1, for the prior existence result.
-/

namespace OMA.S_mo_408354

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

variable {R G : Type} [CommRing R] [Group G]

abbrev GComplex (R G : Type) [CommRing R] [Group G] := CochainComplex (Rep R G) ℤ
abbrev CoeffComplex (R : Type) [CommRing R] := CochainComplex (ModuleCat R) ℤ
abbrev upZ := ComplexShape.up ℤ

def Bounded (M : GComplex R G) : Prop :=
  ∃ a b : ℤ, M.IsStrictlyGE a ∧ M.IsStrictlyLE b

abbrev tensorTermwise (M : GComplex R G) (C : Rep R G) : GComplex R G :=
  ((tensorRight C).mapHomologicalComplex upZ).obj M

abbrev tensorCoeffs (M : GComplex R G) : Rep R G ⥤ GComplex R G where
  obj C := tensorTermwise M C
  map f :=
    { f := fun i ↦ M.X i ◁ f
      comm' := fun i j _ ↦ by
        exact whisker_exchange (M.d i j) f }
  map_id C := by ext i : 1; exact whiskerLeft_id (M.X i) C
  map_comp f g := by ext i : 1; exact whiskerLeft_comp (M.X i) f g

abbrev bicomplexTotal (R : Type) [CommRing R] :=
  HomologicalComplex₂.totalFunctor (ModuleCat R) upZ upZ upZ

abbrev tateTotal [Fintype G] : GComplex R G ⥤ CoeffComplex R :=
  (tateComplexFunctor R G).mapHomologicalComplex upZ ⋙
    bicomplexTotal R

abbrev tateHyper [Fintype G] (M : GComplex R G) (n : ℤ) : ModuleCat R :=
  (tateTotal.obj M).homology n

abbrev totalCoeffs [Fintype G] (M : GComplex R G) : Rep R G ⥤ CoeffComplex R := tensorCoeffs M ⋙ tateTotal

abbrev Coind (A : Rep R G) : Rep R G :=
  Rep.coind (⊥ : Subgroup G).subtype (Rep.trivial R (⊥ : Subgroup G) A)

def coindι (A : Rep R G) : A ⟶ Coind A := Rep.ofHom
  { toLinearMap := (LinearMap.pi fun g : G ↦ A.ρ g).codRestrict _ (by
      intro x g h
      have hg : (g : G) = 1 := g.property
      change A.ρ ((g : G) * h) x = A.ρ h x
      rw [hg, one_mul])
    isIntertwining' g := by
      ext x h
      change A.ρ h (A.ρ g x) = A.ρ (h * g) x
      rw [map_mul, Module.End.mul_apply] }

abbrev coeffSeq (A : Rep R G) : ShortComplex (Rep R G) :=
  ShortComplex.mk (coindι A) (cokernel.π (coindι A)) (cokernel.condition _)

abbrev coindQuotient (A : Rep R G) := (coeffSeq A).X₃

def invariantHom {A : Rep R G} (x : A.ρ.invariants) : (𝟙_ (Rep R G)) ⟶ A := Rep.ofHom
  { toLinearMap := LinearMap.toSpanSingleton R A x.val
    isIntertwining' g := by
      apply LinearMap.ext
      intro z
      change (z : R) • x.val = A.ρ g ((z : R) • x.val)
      rw [map_smul, x.property g] }

def insertInvariant (M : GComplex R G) {A : Rep R G} (x : A.ρ.invariants) : M ⟶ tensorTermwise M A where
  f i := (ρ_ (M.X i)).inv ≫ (M.X i ◁ invariantHom x)
  comm' i j _ := by
    change (ρ_ (M.X i)).inv ≫ (M.X i ◁ invariantHom x) ≫ M.d i j ▷ A =
      M.d i j ≫ (ρ_ (M.X j)).inv ≫ (M.X j ◁ invariantHom x)
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]

abbrev tensorCoeffsAdditive (M : GComplex R G) : (tensorCoeffs M).Additive where
  map_add {X Y} f g := by
    ext i : 1
    exact MonoidalPreadditive.whiskerLeft_add f g

abbrev bicomplexTotalAdditive : (bicomplexTotal R).Additive where
  map_add {X Y} f g := by
    ext n : 1
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    change X.ιTotal upZ i j n h ≫ (HomologicalComplex₂.total.map (f + g) upZ).f n =
      X.ιTotal upZ i j n h ≫ ((HomologicalComplex₂.total.map f upZ + HomologicalComplex₂.total.map g upZ).f n)
    simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add, HomologicalComplex₂.ιTotal_map,
      Preadditive.add_comp]

abbrev totalSequence [Fintype G] (M : GComplex R G) (A : Rep R G) : ShortComplex (CoeffComplex R) := by
  letI := tensorCoeffsAdditive M
  letI := bicomplexTotalAdditive (R := R)
  exact (coeffSeq A).map (totalCoeffs M)

def coefficientClass {A : Rep R G} (hA : (coeffSeq A).ShortExact)
    (hQ : (coeffSeq (coindQuotient A)).ShortExact) :
    groupCohomology (coindQuotient (coindQuotient A)) 0 ⟶ groupCohomology A 2 :=
  groupCohomology.δ hQ 0 1 rfl ≫ groupCohomology.δ hA 1 2 rfl

def cupFromLift [Fintype G] (M : GComplex R G) {A : Rep R G}
    (hA : (totalSequence M A).ShortExact) (hQ : (totalSequence M (coeffSeq A).X₃).ShortExact)
    (n : ℤ) (x : groupCohomology (coindQuotient (coindQuotient A)) 0) :
    tateHyper M n ⟶ tateHyper (tensorTermwise M A) (n + 2) :=
  HomologicalComplex.homologyMap (tateTotal.map (insertInvariant M ((groupCohomology.H0Iso _).hom x))) n ≫
    hQ.δ n (n + 1) rfl ≫ hA.δ (n + 1) (n + 2) (by simp [add_assoc])

/-- Right cup product with a degree-two class on Tate hypercohomology. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (M : GComplex ℤ G),
      Bounded M → ∀ (C : Rep ℤ G) (n : ℤ),
      ∃ (hC : (coeffSeq C).ShortExact) (hQ : (coeffSeq (coindQuotient C)).ShortExact)
        (hMC : (totalSequence M C).ShortExact)
        (hMQ : (totalSequence M (coindQuotient C)).ShortExact),
        Function.Surjective (coefficientClass hC hQ) ∧
          ∃ cup : groupCohomology C 2 →+
              (tateHyper M n ⟶ tateHyper (tensorTermwise M C) (n + 2)),
            ∀ x, cup (coefficientClass hC hQ x) = cupFromLift M hMC hMQ n x := by
  sorry

end
end OMA.S_mo_408354
