import Mathlib

/-!
# Genus 0 Gopakumar–Vafa invariants n_{0,d}(H², H²) of T*P² from the multiple cover formula

Source: https://arxiv.org/abs/2201.10878, Corollary cor on inte on local p2, genus 0 part
(Yalong Cao, Georg Oberdieck and Yukinobu Toda, "Gopakumar-Vafa type invariants of holomorphic
symplectic 4-folds").

The paper defines the genus 0 invariants n_{0,β}(γ_1, ..., γ_n) by the multiple cover formula
  ⟨τ_0(γ_1) ⋯ τ_0(γ_n)⟩^GW_{0,β} = Σ_{k ≥ 1, k | β} k^{n-3} n_{0,β/k}(γ_1, ..., γ_n),
and for X = T*P² its Proposition prop:TstartP2 gives ⟨τ_0(H²), τ_0(H²)⟩^GW_{0,d} = (-1)^{d-1}/d
for the degree d ≥ 1 multiples of the line class. The Corollary states n_{0,d}(H², H²) = 1 if
d = 1, -1 if d = 2 and 0 otherwise, "by a direct calculation using the definition".

That calculation is stated here: with n = 2 insertions, so k^{n-3} = 1/k, a function
g : ℕ → ℚ (g d standing for n_{0,d}(H², H²), d ≥ 1; g 0 plays no role) satisfies
Σ_{k | d} (1/k) g(d/k) = (-1)^{d-1}/d for every d ≥ 1 if and only if g 1 = 1, g 2 = -1 and
g d = 0 for every d ≥ 3. In particular the recursion has exactly the solution the paper states.

Credit: @yhay81

Not stated: the Gromov–Witten computation of Proposition prop:TstartP2 (taken as the input of
the recursion), the genus 1 and 2 parts of the Corollary, and the paper's integrality conjecture.
-/

namespace OMA.S_arxiv_2201_10878

theorem main : ∀ g : ℕ → ℚ,
    (∀ d : ℕ, 1 ≤ d →
      ∑ k ∈ d.divisors, (k : ℚ)⁻¹ * g (d / k) = (-1) ^ (d - 1) / d) ↔
    (g 1 = 1 ∧ g 2 = -1 ∧ ∀ d : ℕ, 3 ≤ d → g d = 0) := by
  sorry

end OMA.S_arxiv_2201_10878
