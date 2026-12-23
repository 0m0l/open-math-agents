import Mathlib

/-!
# Dirichlet-to-Neumann map on C^(k,1) domains

Source: https://mathoverflow.net/questions/69381
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* For a `C^{k,1}` domain, the Dirichlet-to-Neumann
  (Poincaré-Steklov) map is known to be bounded
  `H^{s+1/2} → H^{s-1/2}` on the boundary for
  `s ∈ [-1/2, 1/2]` when `k = 0` (Lipschitz domains) and
  for `s ∈ [-k, k]` when `k ≥ 1` (e.g. McLean, *Strongly
  Elliptic Systems*). The source expects room for
  improvement in the `k ≥ 1` case and asks whether
  boundedness in fact holds for the wider range
  `s ∈ [-k-1/2, k+1/2]`, with a reference or proof sketch.
  The main statement below is that expected wider-range
  boundedness. This submission is STATEMENT-ONLY: the
  sharp boundary-regularity range for the DtN map on
  `C^{k,1}` domains is not established on the page (0
  answers/comments) and Mathlib has no
  Dirichlet-to-Neumann/Poincaré-Steklov boundedness
  theory (below), so no proof is claimed.
* Encoding: the boundary Sobolev spaces are recorded as a
  normed family `H : ℝ → Type` over a `C^{k,1}` domain
  (data fields), the DtN maps as functions
  `H^{s+1/2} → H^{s-1/2}`, and boundedness as a constant
  `C` with a norm inequality at each `s` in the expected
  range. The known narrower range (`s ∈ [-k, k]`, resp.
  `[-1/2, 1/2]` for `k = 0`) is documented in this header
  as context, not asserted as a conjunct.
-/

namespace OMA.S_mo_69381

/-- Dirichlet-to-Neumann data on a `C^{k,1}` domain: the
boundary Sobolev scale and the DtN maps between levels. -/
structure DtNData (k : ℕ) (H : ℝ → Type) [∀ s : ℝ, NormedAddCommGroup (H s)] where
  /-- The Dirichlet-to-Neumann maps `H^{s+1/2} → H^{s-1/2}`. -/
  dtn : ∀ s : ℝ, H (s + 1 / 2) → H (s - 1 / 2)

/-- Expected sharp boundedness: on a `C^{k,1}` domain the
DtN map is bounded `H^{s+1/2} → H^{s-1/2}` for every
`s ∈ [-k-1/2, k+1/2]`. -/
theorem main :
    ∀ {k : ℕ} {H : ℝ → Type} [∀ s : ℝ, NormedAddCommGroup (H s)]
      (D : DtNData k H) {s : ℝ},
      -(k : ℝ) - 1 / 2 ≤ s → s ≤ (k : ℝ) + 1 / 2 →
      ∃ C : ℝ, ∀ f : H (s + 1 / 2), ‖D.dtn s f‖ ≤ C * ‖f‖ := by
  sorry

end OMA.S_mo_69381
