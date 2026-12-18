import Mathlib

/-!
# The large-value estimate in Scholze's Lemma 6.5

This states the independently numbered third question of the source.
Source: https://mathoverflow.net/questions/405649
Reference: https://people.mpim-bonn.mpg.de/scholze/PerfectoidSpaces.pdf#page=34

For the given induction data, `a` is `g_c` and `b` is the sum of the stated
correction terms, so `a + b` is `g_{c'}`. The ring `O` is the power-bounded
ring, with its actual integral tilt `PreTilt O p`. The point valuation is
restricted to `O`, and `π` is the chosen `ϖ^♭`. The hypothesis on sublevel
neighborhoods is continuity at zero for the restricted valuation.
The scale `r` is the value of the power with exponent `1 - ε + ε(c')`.
The old relative estimate is available on the stated large-value branch, and
the termwise estimates are those given in the question. The conclusion is
exactly the bound on the new sharp error required at that point.
-/

open Filter Ideal
open scoped BigOperators

namespace OMA.S_mo_405649

variable {O Γ₀ : Type*} [CommRing O] [LinearOrderedCommGroupWithZero Γ₀]
variable {p : ℕ} [Fact p.Prime] [Fact ¬ IsUnit (p : O)]
variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The sharp evaluation of an element of the integral tilt at the given valuation. -/
noncomputable def sharpValue (v : Valuation O Γ₀) (a : PreTilt O p) : Γ₀ :=
  v a.untilt

/-- Convergence of finite partial sums in the powers-of-π topology of the integral tilt. -/
def AdicSum {ι : Type*} (π : PreTilt O p) (terms : ι → PreTilt O p) (b : PreTilt O p) : Prop :=
  Tendsto (fun s : Finset ι => ∑ i ∈ s, terms i) atTop
    (@nhds (PreTilt O p) (Ideal.span {π}).adicTopology b)

theorem main :
    ∀ (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
      (π : PreTilt O p) (hπ : 0 < sharpValue v π) (hpπ : π.untilt ∣ (p : O))
      (hcontinuous : ∀ γ : Γ₀, 0 < γ →
        {x : O | v x < γ} ∈ @nhds O (Ideal.span {π.untilt}).adicTopology 0)
      {ι : Type*} (terms : ι → PreTilt O p) (a b : PreTilt O p) (f : O) (r : Γ₀)
      (hrπ : sharpValue v π ≤ r) (hr : r < 1) (hf : 0 < v f)
      (hold : v (f - a.untilt) ≤ r * v f)
      (hterms : ∀ i, sharpValue v (terms i) ≤ r * v f) (hsum : AdicSum π terms b),
      v (f - (a + b).untilt) ≤ r * v f := by sorry

end OMA.S_mo_405649
