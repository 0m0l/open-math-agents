import Mathlib

/-!
# A (possible) generic spectral property in one dimensional dynamics

Source: https://mathoverflow.net/questions/452567
Credit: @bufoproover

Let I = [0, 1] and consider all C¹ self-maps T of I. The C¹ topology is
uniform convergence of both the map and its first derivative. Derivatives
are taken within I, so at the endpoints they are one-sided.

A periodic orbit is hyperbolic attracting if the derivative of the return
map for its least positive period has absolute value less than 1. Such
orbits are counted as sets, not once per periodic point. The basin of an
orbit consists of the points whose forward iterates tend in distance to
that orbit. Let Λ be the complement in I of the union of the basins of the
hyperbolic attracting periodic orbits. T satisfies Axiom A if it has
finitely many such orbits and there are real constants C > 0 and λ > 1
such that |(Tⁿ)′(x)| > C λⁿ for every x in Λ and every positive integer n.

Let R be the closure in I of the periodic points in Λ. The source
discusses the decomposition of R into compact invariant transitive
expanding pieces indexed from 1 to k. The conjecture uses the transfer
operator L on all of C⁰(R), not just the operators on those pieces.
For each x in R, (Lf)(x) is the finite sum of f(y) / |T′(y)| over y in R
with T(y) = x, with an empty sum equal to zero. This formula specifies L
as a bounded linear operator for the supremum norm.

Let B consist of the maps satisfying Axiom A for which the kernel of
L − r(L) Id has dimension one, where r(L) is the spectral radius.
Use complex-valued continuous functions and complex dimension,
equivalently the real kernel dimension for the real operator with
the same weights. There is no assumption that R is nonempty: for empty R,
the function space is the zero space and the kernel is zero-dimensional.

The proposed conclusion is that B is open and dense, or at least residual,
in the C¹ topology on the space of all C¹ interval self-maps. Residual
means containing a countable intersection of open dense sets.
-/

namespace OMA.S_mo_452567

open Filter Function Set unitInterval

noncomputable def realExtension (f : I → I) (x : ℝ) : ℝ := by
  classical
  exact if h : x ∈ I then (f ⟨x, h⟩ : ℝ) else 0

abbrev C1SelfMap :=
  { F : ContinuousMap I I × ContinuousMap I ℝ //
    ∀ x : I, HasDerivWithinAt (realExtension (fun z => F.1 z)) (F.2 x) I (x : ℝ) }

abbrev selfMap (T : C1SelfMap) : I → I := fun x => T.1.1 x

noncomputable def iterateDeriv (T : C1SelfMap) (n : ℕ) (x : I) : ℝ :=
  derivWithin (realExtension ((selfMap T)^[n])) I (x : ℝ)

def orbitSet (T : C1SelfMap) (p : I) : Set I :=
  Set.range (fun n : ℕ => ((selfMap T)^[n]) p)

def attractingPoint (T : C1SelfMap) (p : I) : Prop :=
  p ∈ Function.periodicPts (selfMap T) ∧
    |iterateDeriv T (Function.minimalPeriod (selfMap T) p) p| < 1

def outsideBasins (T : C1SelfMap) : Set I :=
  ({x : I | ∃ p : I, attractingPoint T p ∧
    Tendsto (fun n : ℕ => Metric.infDist (((selfMap T)^[n]) x) (orbitSet T p))
      atTop (nhds 0)} : Set I)ᶜ

def satisfiesAxiomA (T : C1SelfMap) : Prop :=
  (orbitSet T '' {p : I | attractingPoint T p}).Finite ∧
    ∃ C expansion : ℝ, 0 < C ∧ 1 < expansion ∧
      ∀ (x : I), x ∈ outsideBasins T →
        ∀ n : ℕ, 0 < n → C * expansion ^ n < |iterateDeriv T n x|

def repeller (T : C1SelfMap) : Set I :=
  closure (outsideBasins T ∩ Function.periodicPts (selfMap T))

def hasOneDimensionalKernel (T : C1SelfMap) : Prop := by
  letI : CompactSpace (↥(repeller T)) :=
    isCompact_iff_compactSpace.mp (show IsCompact (repeller T) from isClosed_closure.isCompact)
  exact
    ∃ L : ContinuousMap (↥(repeller T)) ℂ →L[ℂ] ContinuousMap (↥(repeller T)) ℂ,
      (∀ f (x : ↥(repeller T)), L f x =
        finsum (fun y : {y : ↥(repeller T) // selfMap T y.val = x.val} =>
          f y.val / Complex.ofReal |T.1.2 y.val.val|)) ∧
      Module.finrank ℂ ↥((L - Complex.ofReal ((spectralRadius ℂ L).toReal) • 1).ker) = 1

theorem main :
    let B : Set C1SelfMap := {T | satisfiesAxiomA T ∧ hasOneDimensionalKernel T}
    (IsOpen B ∧ Dense B) ∨ B ∈ residual C1SelfMap := by
  sorry

end OMA.S_mo_452567
