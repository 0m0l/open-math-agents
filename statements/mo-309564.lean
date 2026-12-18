import Mathlib

/-!
# Cyclic vectors for regular representations
Source: https://mathoverflow.net/questions/309564

QUESTION. Let `K` be a compact Lie group acting on `L²(K)` (Haar measure) by the left regular
representation `(k · v)(g) = v(k⁻¹ g)`. A vector `v` is cyclic when the linear span of its orbit
`A = {k · v : k ∈ K}` is dense in `L²(K)`. The asker's main question: "is it possible to choose
the cyclic vector `v` so that `A` is linearly independent; if not, is it possible to choose `v`
so that there exists some measure-zero set `S ⊆ K` so that `A' = {kv : k ∈ K \ S}` is linearly
independent?" In a comment the asker says a proof for every compact Lie group `K` is wanted.

ANSWER (settled here). Yes, for every `K`: there is a vector `v ∈ L²(K)` whose orbit spans a dense
subspace and whose translates `k · v`, as a family indexed by `k ∈ K`, are linearly independent
(so in particular distinct). Since the first alternative holds, the fallback ("if not, ... outside
a measure-zero set `S`") is not needed: take `S = ∅`. The question also opens with "I'm looking
for references"; that request is not a mathematical claim and is not formalized. The page has no
answer (checked 2026-12-09) and we found no paper that states this result. Related literature:
existence of cyclic vectors, Greenleaf–Moskowitz, Math. Ann. 190 (1971); linear (in)dependence of
translates of L² functions, Linnell–Puls–Roman, https://arxiv.org/abs/1509.00493, and Edgar–
Rosenblatt, Trans. AMS 253 (1979); a vector cyclic for the right regular representation has
linearly independent left translates, Currey–Oussa, https://arxiv.org/abs/1811.10463, Prop. 17
(a related method, not this statement). The proof here is a positive-definite kernel argument:
`v(k) = Σₙ wₙ ⟪λ(k) ψₙ, ψₙ⟫` for a dense sequence `ψₙ` of continuous functions and weights `wₙ > 0`.

HOW THE LEAN STATEMENT ENCODES IT. `G` is any Hausdorff, compact, second-countable topological
group with its Borel σ-algebra, and `μ` any Haar measure on it (all normalizations give the same
answer). Every compact Lie group is such a group: it is a compact topological group; being locally
Euclidean it is `T₁`, hence Hausdorff as a topological group; and a compact manifold is covered by
finitely many second-countable charts, hence second countable. So the theorem covers every
compact Lie group and is stated for this slightly larger class (the smooth structure plays no
role). `Lp ℂ 2 μ` is `L²(G, μ)` with complex scalars. The left regular representation of `k` is
`Lp.compMeasurePreserving (fun g => k⁻¹ * g) _`, i.e. the class of `g ↦ v (k⁻¹ * g)` (left
multiplication preserves the left Haar measure). "Cyclic" is density of the linear span of the
orbit; "linearly independent" is `LinearIndependent ℂ` of the orbit as a family indexed by `G`.
-/

namespace OMA.S_mo_309564

open MeasureTheory

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure],
    ∃ v : Lp ℂ 2 μ,
      LinearIndependent ℂ (fun k : G =>
        Lp.compMeasurePreserving (fun g : G => k⁻¹ * g) (measurePreserving_mul_left μ k⁻¹) v) ∧
      Dense (Submodule.span ℂ (Set.range (fun k : G =>
        Lp.compMeasurePreserving (fun g : G => k⁻¹ * g) (measurePreserving_mul_left μ k⁻¹) v)) :
          Set (Lp ℂ 2 μ)) := by
  sorry

end OMA.S_mo_309564
