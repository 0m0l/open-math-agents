import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1
import Mathlib

/-!
# Step `ReedOmegaDeltaChi…R1.H2.R1.H2.R1`: split off the edgeless case `ω = 0`

`H2` of that reduction is Reed's colouring bound with the clique number and maximum degree named as natural numbers:

    ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ), G.ecliqueNum = ω → G.emaxDegree = d → ω < d →
      G.Colorable ((ω + d + 2) / 2)

The split is by `ω = 0` versus `ω ≠ 0`:

* `H1` — `ω = 0`: the graph has **no clique of size one**, i.e. it is edgeless. Then the bound reads
  `G.Colorable ((d + 2) / 2)`, and for an edgeless graph `G.Colorable 1` already holds, so the claim reduces to the
  arithmetic fact that `(0 + d + 2) / 2 ≥ 1` — the colouring conclusion is satisfied by a single colour and the
  inequality is where the content lies.
* `H2` — `ω ≠ 0`, so `1 ≤ ω`: the graph has at least one vertex with a trivial clique, and the hypothesis `ω < d` puts
  the maximum degree strictly above the clique number. This is the regime in which the bound
  `⌊(ω + d + 2)/2⌋` is genuinely between `ω` and `d`, and where Reed's theorem has real content.

The split marks where the colouring claim becomes substantive: at `ω = 0` a one-colour bound already suffices, while for
`ω ≥ 1` the number `(ω + d + 2)/2` exceeds `ω` and the theorem must be applied.

Both branches are nonempty (`ω = 0` and `ω = 1` both satisfy the hypotheses with suitable `G` and `d`), so there is no
empty branch; neither is an identity (round 638) — even `ω = 0` requires the arithmetic comparison.

**Rules checked before writing:** parent declares `namespace OMA.R_ReedOmegaDeltaChi_…_R1_H2_R1` and its `main` concludes
`OMA.R_ReedOmegaDeltaChi_…_R1.H2`; no `open` line needed (`G.…` fully qualified); both branches nonempty (round 506/620);
decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Round 664's `ℕ∞` lesson checked here, not assumed:** the parameters `ω` and `d` in this statement are `ℕ` (they are
bound as `(ω d : ℕ)` and equated to `ecliqueNum`/`emaxDegree` *as naturals*), so unlike round 664 `omega` **does** apply
to the arithmetic — the `ℕ∞` caveat is specific to statements that compare `chromaticNumber` directly.
-/

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H2.R1 of step
-- ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1

/-- The edgeless case `ω = 0`. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ), G.ecliqueNum = ω → G.emaxDegree = d → ω < d → ω = 0 →
    G.Colorable ((ω + d + 2) / 2)

/-- The case `ω ≠ 0`, where the bound is substantive. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ), G.ecliqueNum = ω → G.emaxDegree = d → ω < d → ω ≠ 0 →
    G.Colorable ((ω + d + 2) / 2)

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V G ω d hω hd hlt
  by_cases h : ω = 0
  · exact h1 G ω d hω hd hlt h
  · exact h2 G ω d hω hd hlt h

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1
