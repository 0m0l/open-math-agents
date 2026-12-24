import OMAReductions.R_arxiv_2404_04085_R1
import Mathlib.Data.Nat.Choose.Basic

-- Reduction arxiv-2404.04085.R1.H1.R2 of step arxiv-2404.04085.R1.H1
-- Credit: @theopavlove
-- Shvets arXiv:2607.19427 split: elementary binomial packet vs modular bridge.

namespace OMA.R_arxiv_2404_04085_R1_H1_R2

open OMA.S_arxiv_2404_04085

/-- Shvets Lemma 3.2: pairwise binomial divisibility for the hypergeometric packet
`u_m = C(4m, 2m) * C(2m, m)`. -/
def H1 : Prop :=
  ∀ r s : ℕ,
    r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *
      ((4 * s).choose (2 * s) * (2 * s).choose s)

/-- Modular-forms bridge: the pairwise packet implies magnetic depth one for `candidateFour`.
    Packages the hypergeometric primitive, identification with `D 𝒫`, and composition of
    integer power series (Shvets §2–3 after Lemma 3.2). -/
def H2 : Prop :=
  (∀ r s : ℕ,
      r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *
        ((4 * s).choose (2 * s) * (2 * s).choose s)) →
    HasMagneticDepth 1 candidateFour

theorem main : H1 → H2 → OMA.R_arxiv_2404_04085_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_arxiv_2404_04085_R1_H1_R2
