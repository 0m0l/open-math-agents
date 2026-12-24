import Mathlib

/-!
# Genericity of the set of Riemannian metrics with discrete critical set of Riemannian distance

Source: https://mathoverflow.net/questions/511322
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source defines, for a smooth connected manifold `M`, a point
  `p`, and a smooth Riemannian metric `g`, the cut locus `C(p,g)`
  (in the edited segment-domain form suitable also for incomplete
  manifolds) and the critical set `C'(p,g)` of the Riemannian
  distance function `d_g(p, .)` in the generalized Clarke sense. It
  asks whether `D'(M) = {g : C'(p,g) discrete}` is dense in all
  Riemannian metrics, and whether `D'_c(M)`, its complete-metric
  analogue, is dense in the complete metrics. The page contains an
  answer (by the author): both answers are generally no. In the
  complete case, the set `S(p,g)` of cut-locus points admitting no
  neighborhood in which the cut locus is a locally Lipschitz
  hypersurface lies in `C'(p,g)` (Clarke's regular value theorem),
  `S(p,g)` need not be discrete, and `C^0`-stability of the cut
  locus then prevents density. Concretely, Buchner's structure
  theorem for `C^infinity`-stable cut loci in compact dimension 3
  gives a dense open set of metrics with stable cut loci, some of
  which have non-discrete `S(p,g)`; for compact `M` every metric is
  complete, so this also answers the unrestricted question in the
  negative there. Dimension 2 is recorded in the answer as possibly
  different, and is not asserted here.
* Encoding: Mathlib has smooth manifolds and Riemannian metrics
  only in part, and no cut locus, no Clarke critical set of a
  distance function, no Buchner stability theorem, and no space of
  Riemannian metrics with the Whitney topology as a usable object
  for this question (grep-verified in the accompanying notes). The
  data therefore record the compact dimension 3 counterexample
  inputs: the manifold `M` (as a charted space modeled on
  `EuclideanSpace R (Fin 3)`, compact and connected in the intended
  reading), a metric space `Riem` with its complete subset `Riemc`
  (here all metrics, by compactness), the cut and critical sets as
  functions of the metric, Buchner's dense open stable set `U` with
  a metric `g0` in it whose non-hypersurface cut points `S` lie in
  the critical set `C'(p,g0)`, are non-discrete, and are transported
  by homeomorphisms into the critical sets of all nearby metrics in
  `U` (`C^0`-stability transport). The conclusion derives from
  those inputs: a dense set of metrics with discrete critical set
  would meet `U`, but every metric met there has a non-discrete
  subset of its critical set. The inclusion `C' <= C` in the
  complete case is recorded as a field but is not needed for the
  derivation.
-/

namespace OMA.S_mo_511322

/-- Buchner counterexample data for genericity of discrete critical
sets: a compact connected 3-manifold `M` intended reading, a space
`Riem` of Riemannian metrics with complete subset `Riemc`, cut and
Clarke critical sets depending on the metric, and a dense open
stable set `U` with a metric `g0` whose non-hypersurface cut points
`S` are non-discrete, lie in the critical set at `g0`, and are
transported by homeomorphisms into the critical sets of all metrics
in `U`. -/
structure CutLocusData (M Riem : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [CompactSpace M] [ConnectedSpace M] [TopologicalSpace Riem] where
  /-- The base point `p`. -/
  p : M
  /-- The complete Riemannian metrics. -/
  Riemc : Set Riem
  /-- For compact `M` every metric is complete. -/
  complete_all : Riemc = Set.univ
  /-- The cut locus `C(p,g)` as a function of the metric. -/
  cut : Riem → Set M
  /-- The Clarke critical set `C'(p,g)` of the Riemannian distance
  function, as a function of the metric. -/
  crit : Riem → Set M
  /-- In the complete case the critical set lies in the cut locus. -/
  crit_subset_cut : ∀ g ∈ Riemc, crit g ⊆ cut g
  /-- The non-hypersurface cut points at the stable metric. -/
  S : Set M
  /-- Buchner's dense open set of metrics with stable cut locus. -/
  U : Set Riem
  /-- A stable metric with non-discrete non-hypersurface cut
  points. -/
  g0 : Riem
  /-- The stable metric lies in the stable open set. -/
  g0_mem_U : g0 ∈ U
  /-- The stable metric is complete. -/
  g0_mem_Riemc : g0 ∈ Riemc
  /-- The stable set is open. -/
  U_open : IsOpen U
  /-- The stable set is dense. -/
  U_dense : Dense U
  /-- The non-hypersurface cut points lie in the critical set at
  the stable metric. -/
  S_subset_crit_g0 : S ⊆ crit g0
  /-- The non-hypersurface cut points are not discrete. -/
  S_nondiscrete : ¬ DiscreteTopology S
  /-- Stability transport: every metric in the stable open set has
  a homeomorphic copy of `S` inside its critical set. -/
  transport : ∀ g ∈ U, ∃ φ : M ≃ₜ M, φ '' S ⊆ crit g

/-- The answer to both density questions in the compact dimension 3
case: the metrics with discrete critical set of the Riemannian
distance are not dense among complete metrics. -/
theorem main :
    ∀ {M Riem : Type}
      [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [CompactSpace M] [ConnectedSpace M] [TopologicalSpace Riem]
      (D : CutLocusData M Riem),
      ¬ Dense {g : D.Riemc | DiscreteTopology (D.crit g.1)} := by
  sorry

end OMA.S_mo_511322
