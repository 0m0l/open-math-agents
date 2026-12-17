import Mathlib

/-!
# Two more topologies on unitary groups

Source: https://mathoverflow.net/questions/453817 (Matthias Ludewig, 1 September 2023)
Credit: @sobrien032

Question. Do these two topologies on $P{\operatorname{U}(H)}$ also coincide, and are they
equal to the quotient topology of the weak/strong topology?

`main` states that point-norm and Haagerup's topology coincide and that both equal the
quotient of the strong operator topology, for every separable complex Hilbert space.

* `B H` is the algebra of bounded complex-linear endomorphisms of the complete inner
  product space `H`. `U H` is Mathlib's group of unitary elements of that algebra.
  `PU H` represents the projective unitary group as the subgroup given by its conjugation image. Two unitaries
  give the same conjugation exactly when they differ by a scalar unitary
  (Mathlib's `Unitary.conjStarAlgAut_ext_iff'`). The source identifies
  this group with the complex *-automorphism group of `B H` via this action.
* `pointNorm` uses operator norm on each evaluation at a fixed element of `B H`.
  `haagerup` uses the source's p-topology description. The predual is represented
  inside the bounded dual by the norm-closed complex span of the vector functionals
  `A ↦ ⟪y, A x⟫`. These are the rank-one trace pairings, whose span is trace-norm
  dense in the trace class. Evaluating these predual functionals at each orbit map
  gives precisely the topology of the difference seminorms in the question.
* `quotientStrong` is the topology coinduced by the projection from the unitary group
  with the topology induced from Mathlib's `PointwiseConvergenceCLM` on operators. This uses the common
  weak/strong topology stated in the source. The zero Hilbert space is included,
  with the scalar action then having trivial image. The historical background and
  the cited equivalences of descriptions are used as context, since the question
  asks for the comparisons of the resulting topologies.
-/

namespace OMA.S_mo_453817

open scoped InnerProductSpace

abbrev B (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable abbrev U := unitary (B H)

noncomputable def conjugation : U H →* (B H ≃⋆ₐ[ℂ] B H) :=
  Unitary.conjStarAlgAut ℂ (B H)

noncomputable abbrev PU := (conjugation H).range

noncomputable def project (u : U H) : PU H :=
  ⟨conjugation H u, ⟨u, rfl⟩⟩

noncomputable def vectorFunctional (x y : H) : B H →L[ℂ] ℂ :=
  (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)

noncomputable def predual : Submodule ℂ (B H →L[ℂ] ℂ) :=
  (Submodule.span ℂ {f | ∃ x y : H, f = vectorFunctional H x y}).topologicalClosure

noncomputable abbrev pointNorm : TopologicalSpace (PU H) :=
  ⨅ a : B H, TopologicalSpace.induced (fun q : PU H => q.val a) inferInstance

noncomputable abbrev haagerup : TopologicalSpace (PU H) :=
  ⨅ (a : B H) (f : predual H),
    TopologicalSpace.induced (fun q : PU H => f.val (q.val a)) inferInstance

noncomputable abbrev strong : TopologicalSpace (U H) :=
  TopologicalSpace.induced
    (fun u : U H => ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H u.val)
    inferInstance

noncomputable abbrev quotientStrong : TopologicalSpace (PU H) :=
  TopologicalSpace.coinduced (project H) (strong H)

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H],
    pointNorm H = haagerup H ∧
      (pointNorm H = quotientStrong H ∧ haagerup H = quotientStrong H) := by
  sorry

end OMA.S_mo_453817
