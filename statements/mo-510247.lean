import Mathlib

/-!
# Continuous cohomology of a profinite group with rational coefficients vanishes
Source: https://mathoverflow.net/questions/510247
The asker takes a profinite group `G` acting on a space `X` (so on the rational vector spaces
`H^*(X; Q)`), and asks, after identifying the continuous cohomology `H^i_cont(G; H^*(X; Q))`
with the sheaf cohomology of `B_G` with these local coefficients, whether it vanishes for
`i >= 1`.  We prove the vanishing on the continuous-cohomology side, in the standard
inhomogeneous-cochain model: for a profinite group `G` (compact, totally disconnected
topological group) and any `Q`-vector space `M` (a discrete module) on which `G` acts
additively with open stabilizers, every locally constant `(n+1)`-cocycle with `n >= 0`
is the coboundary of a locally constant `n`-cochain, i.e. `H^i_cont(G; M) = 0` for `i >= 1`.
The coboundary `dcoch` is the usual inhomogeneous one (the formula of Mathlib's
`groupCohomology.inhomogeneousCochains.d`).
-/

namespace OMA.S_mo_510247

/-- The inhomogeneous coboundary of an `n`-cochain `f : G^n -> M`. -/
def dcoch {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin n → G) → M) : (Fin (n + 1) → G) → M :=
  fun g => g 0 • f (fun i => g i.succ) + ∑ j : Fin (n + 1),
    ((-1 : ℤ) ^ ((j : ℕ) + 1)) • f (Fin.contractNth j (· * ·) g)

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : Type) [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (_ : ∀ m : M, IsOpen {g : G | g • m = m}) (n : ℕ) (f : (Fin (n + 1) → G) → M),
    IsLocallyConstant f → dcoch (n + 1) f = 0 →
      ∃ h : (Fin n → G) → M, IsLocallyConstant h ∧ dcoch n h = f := by
  sorry

end OMA.S_mo_510247
