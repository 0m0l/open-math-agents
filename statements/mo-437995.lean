import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An explicit harmonic envelope for all positive exponents
Source: https://mathoverflow.net/questions/437995

For n ≥ 2 use the Lelong sphere-path description of the harmonicity
cell and the harmonic extension theorem for star-shaped domains. See
M. Boutaleb, EJDE Conference 11 (2004), pp. 81–82,
https://ftp.gwdg.de/pub/EMIS/journals/EJDE/conf-proc/11/b6/boutaleb.pdf#page=2.
In that description a path must join z = x + iy to the real domain
while every orthogonal sphere T(z) remains inside the domain.
Here the analytic input is built into the choice of the path description
on the left of the equivalence.

The answer is a single explicit compact maximization test. Over unit
vectors v perpendicular to y, the maximum of
  ∑ |xᵢ + ‖y‖ vᵢ|^(2pᵢ)
must be strictly below 1. We use its pointwise equivalent by compactness.
No connected-component search is required. In particular one need not
assume convexity or that the exponents are at least 1/2. When n=1
harmonic functions on the real interval are affine and extend to all
of ℂ, with the real-trace constraint alone imposing the two real cuts.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_437995

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def domain {n : ℕ} (p : Fin n → ℝ) : Set (V n) :=
  {x | ∑ i, |x i| ^ (2*p i) < (1 : ℝ)}

def test {n : ℕ} (p : Fin n → ℝ) : Set (V n × V n) :=
  {z | ∀ v : V n, ‖v‖ = 1 → ⟪v,z.2⟫ = 0 →
    z.1 + ‖z.2‖ • v ∈ domain p}

theorem main : ∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 < p i) →
    StarConvex ℝ 0 (domain p) ∧ StarConvex ℝ 0 (test p) ∧
    ∀ x y : V n, (∃ u ∈ domain p, JoinedIn (test p) (x,y) (u,0)) ↔
      ∀ v : V n, ‖v‖ = 1 → ⟪v,y⟫ = 0 →
        ∑ i, |x i + ‖y‖ * v i| ^ (2*p i) < (1 : ℝ) := by
  sorry

end OMA.S_mo_437995
