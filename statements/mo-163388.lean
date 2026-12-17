import Mathlib

/-!
# Finite Volume 1D Anderson Tight Binding Model

Source: https://mathoverflow.net/questions/163388
Credit: @bufoproover

For each positive natural number n, let Hₙ = Δₙ + Vₙ be the real symmetric
matrix on the periodic lattice ℤ/nℤ. The tight-binding discrete Laplacian
acts by (Δₙ f)(i) = f(i + 1) + f(i − 1), with both shifts counted even
when they coincide. The diagonal entries of Vₙ are independent within
each volume and have a common law of mean zero and finite variance.
The law is fixed across volumes, but no independence between volumes
is required.

Let Λₙ be the eigenvalues of Hₙ, counted with multiplicity as real roots
of its characteristic polynomial. For E ∈ (−2, 2), set
Pₙ(E) = n(Λₙ − E). The post invokes spectral containment in (−2, 2) to
motivate the scale 1/n away from the edges. That containment is not
assumed: (−2, 2) is the range of the centers E, and an eigenvalue
contributes whenever its rescaled value belongs to K.

For each fixed compact subset K of ℝ, is there a real p > 1 and real
constants C(n, E) such that the expectation of the p-th power of the
number of points of Pₙ(E) in K is at most C(n, E) for every positive n
and every E ∈ (−2, 2), with a finite supremum of C(n, E) over those n
and E? The exponent and the bounds may depend on K and the common
potential law. Expectation is integration against the probability measure.
-/

namespace OMA.S_mo_163388

open MeasureTheory ProbabilityTheory

noncomputable def hamiltonian {n : ℕ} (v : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of (fun i j =>
    (if i + 1 = j then (1 : ℝ) else 0) +
      (if j + 1 = i then (1 : ℝ) else 0)) +
    Matrix.diagonal v

noncomputable def microscopicCount (n : ℕ+) (v : ZMod (n : ℕ) → ℝ)
    (E : ℝ) (K : Set ℝ) : ℕ :=
  let eigenvalues := (hamiltonian v).charpoly.roots
  (@Multiset.filter ℝ
    (fun x => ((n : ℕ) : ℝ) * (x - E) ∈ K)
    (fun _ => Classical.propDecidable _) eigenvalues).card

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (V : (n : ℕ+) → ZMod (n : ℕ) → Ω → ℝ)
      (hIndep : ∀ n, iIndepFun (V n) μ)
      (hLaw : ∀ (n m : ℕ+) (i : ZMod (n : ℕ)) (j : ZMod (m : ℕ)),
        IdentDistrib (V n i) (V m j) μ μ)
      (hMean : ∀ n i, (∫ ω, V n i ω ∂μ) = 0)
      (hVariance : ∀ n i, MemLp (V n i) 2 μ)
      (K : Set ℝ) (hK : IsCompact K),
    ∃ (p : ℝ) (C : ℕ+ → ℝ → ℝ), 1 < p ∧
      (∀ (n : ℕ+) (E : ℝ), E ∈ Set.Ioo (-2 : ℝ) 2 →
        (∫ ω, Real.rpow (microscopicCount n (fun i => V n i ω) E K : ℝ) p ∂μ)
          ≤ C n E) ∧
      BddAbove {c : ℝ | ∃ (n : ℕ+) (E : ℝ), E ∈ Set.Ioo (-2 : ℝ) 2 ∧ c = C n E} := by
  sorry

end OMA.S_mo_163388
