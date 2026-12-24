import Mathlib

/-!
# What is projective duality from modern point of view?

Source: https://mathoverflow.net/questions/107997
Credit: @TeranUpchurch

Question (MathOverflow 107997): Consider a vector space `V` and its dual `V*`;
to any line subspace in `V` one can correspond its kernel in `V*`, which is a
hyperplane. Projective duality states that this correspondence satisfies many
remarkable properties. The question asks for a modern point of view on
projective duality: does it act on submanifolds of `P(V)`, sending them to
submanifolds of `P(V*)`, something like a Fourier-Mukai transform or the
Fourier transform on `D`-modules? The page has no answers; comments point to
dual-curve theory, GKZ hypergeometric systems, and Kuznetsov's homological
projective duality.

Mathematical formulation and reading choices (all built directly from Mathlib):
* Mathlib has no projective varieties as geometric objects in this sense, no
  Fourier-Mukai transforms, and no `D`-modules on `V`. The statement below
  formalizes the classical correspondence that the question itself states in
  its opening sentences: lines in `V` correspond to hyperplanes in the dual
  `V*` (the kernel of a nonzero linear functional, i.e. the dual annihilator
  of the line), and conversely hyperplanes in `V*` correspond to lines in `V`
  (the dual coannihilator).
* Precisely, for a finite-dimensional vector space `V` over a field `K`:
  clause A says that a line `S ≤ V` (`Module.finrank K S = 1`) has dual annihilator
  `S.dualAnnihilator ≤ V*` of finrank one less than `V`
  (`Module.finrank K S.dualAnnihilator + 1 = Module.finrank K V`), i.e. a hyperplane;
  clause B says that a hyperplane `T ≤ V*` (`Module.finrank K T + 1 = Module.finrank K V`)
  has dual coannihilator `T.dualCoannihilator ≤ V` of finrank `1`, i.e. a line.
* The modern viewpoint asked about (action on submanifolds of `P(V)`,
  Fourier-Mukai type transforms, homological projective duality) is not
  formalized and nothing about it is claimed. Degenerate cases are consistent:
  for `V = 0` there are no lines and clause A is vacuous, while clause B forces
  `T = 0` in the zero dual and gives coannihilator `0`.
-/

namespace OMA.S_mo_107997

/-- MathOverflow 107997 (classical projective-duality correspondence stated in
the question): lines in a finite-dimensional space `V` correspond to
hyperplanes in the dual space, and hyperplanes in the dual correspond back to
lines in `V`, measured by finrank of annihilators. -/
theorem main :
    ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V],
      (∀ S : Subspace K V, Module.finrank K S = 1 →
        Module.finrank K S.dualAnnihilator + 1 = Module.finrank K V) ∧
      (∀ T : Subspace K (Module.Dual K V), Module.finrank K T + 1 = Module.finrank K V →
        Module.finrank K T.dualCoannihilator = 1) := by
  sorry

end OMA.S_mo_107997
