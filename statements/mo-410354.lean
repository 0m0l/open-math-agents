import Mathlib

/-!
# Looking for an elementary proof of the fact that a bijective morphism of smooth varieties is an isomorphism

Source: https://mathoverflow.net/questions/410354 (user2520938, 8 December 2021)
Credit: @sobrien032

Question (MathOverflow 410354). “Let $X,Y$ be smooth varieties over $\mathbb{C}$, and
$f:X\to Y$ be a bijective morphism. Then it is true that $f$ is in fact an isomorphism.
The only proof that I know of this fact uses some fairly non-trivial results, and makes me
wonder if there is some elementary way to see this?

It is clear that $f$ has an analytic inverse, using the analytic inverse function theorem.
So my question is essentially, why does the inverse function theorem in this situation
produce an algebraic function?”

`main` states that the given morphism of smooth complex varieties is an isomorphism.

We use the standard convention that a variety over a field is an integral separated scheme
of finite type over that field. `IsIntegral` includes nonemptiness, irreducibility and
reducedness. `ComplexBase` is the spectrum of the ring of complex numbers. The structure
maps `s` and `t` are separated, quasi-compact and smooth. Smoothness implies locally finite
type, which together with quasi-compactness gives finite type. The equation `f ≫ t = s`
expresses that `f` is a morphism over the complex numbers.

`ComplexPoints` consists of the sections of the structure map, and `mapComplexPoints` sends
a section to its composite with `f`. Bijectivity refers to this map on complex-valued points,
as in the question's analytic discussion. `IsIso f` asserts that the same morphism has an
algebraic inverse. This also gives an inverse over the base because `f ≫ t = s`.

The question's request for an elementary proof and its discussion of the analytic inverse
motivate the assertion without imposing a mathematical condition on the pair of varieties
or their morphism. The statement expresses the algebraicity of the inverse through
`IsIso f`.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_410354

noncomputable abbrev ComplexBase : Scheme := Spec (CommRingCat.of ℂ)

abbrev ComplexPoints {X : Scheme} (s : X ⟶ ComplexBase) :=
  {p : ComplexBase ⟶ X // p ≫ s = 𝟙 ComplexBase}

noncomputable def mapComplexPoints {X Y : Scheme} {s : X ⟶ ComplexBase} {t : Y ⟶ ComplexBase}
    (f : X ⟶ Y) (h : f ≫ t = s) : ComplexPoints s → ComplexPoints t :=
  fun p => ⟨p.1 ≫ f, by rw [Category.assoc, h, p.2]⟩

theorem main : ∀ (X Y : Scheme) (s : X ⟶ ComplexBase) (t : Y ⟶ ComplexBase)
    [IsIntegral X] [IsIntegral Y] [IsSeparated s] [IsSeparated t]
    [QuasiCompact s] [QuasiCompact t] [Smooth s] [Smooth t]
    (f : X ⟶ Y) (h : f ≫ t = s),
    Function.Bijective (mapComplexPoints f h) → IsIso f := by
  sorry

end OMA.S_mo_410354
