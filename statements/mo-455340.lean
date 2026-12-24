import Mathlib

/-!
# Torsion in the Lie algebra cohomology of gl_n(ℤ) (MathOverflow 455340)

Source: https://mathoverflow.net/questions/455340

We formalize the main question of MathOverflow 455340: finding an explicit positive integer `M_n`
that annihilates the torsion subgroup of the integral Chevalley-Eilenberg Lie algebra cohomology
`H^*(gl_n(ℤ), ℤ)` with trivial `ℤ`-coefficients for every `n : ℕ`.

Conventions:
* `GlZ n` is the Lie ring `Matrix (Fin n) (Fin n) ℤ` with commutator `[X, Y] = X * Y - Y * X`.
* `CECochain n k` is the `ℤ`-module of alternating `k`-multilinear forms `gl_n(ℤ)^k → ℤ`
  (`AlternatingMap ℤ (GlZ n) ℤ (Fin k)`).
* `ceDiffRaw n k ω` is the standard Chevalley-Eilenberg differential with trivial coefficients:
  `(d ω)(v_0, ..., v_k) = ∑_{0 ≤ i < j ≤ k} (-1)^{i + j} ω([v_i, v_j], v_0, ..., v_k)`
  with `v_i` and `v_j` omitted.
* `IsCocycle n k ω` means `d ω = 0`, and `IsCoboundary n k ω` means `ω = 0` (for `k = 0`) or
  `ω = d η` for some `η : CECochain n (k - 1)` (for `k ≥ 1`). Thus a cocycle `ω` represents a
  torsion class in `H^k(gl_n(ℤ), ℤ) = Z^k / B^k` precisely when `m • ω` is a coboundary for some
  positive integer `m`.
* `torsionAnnihilator n := 2 ^ (n * (n - 1) ^ 2) * (n * (n - 1) ^ 2)!` is the explicit positive
  integer annihilating all torsion in `H^k(gl_n(ℤ), ℤ)` for all `k`.
* `main` asserts both that `ceDiffRaw` defines a cochain complex on `CECochain n` (`d` lands in
  `CECochain` and `d ∘ d = 0`) and that `torsionAnnihilator n` annihilates every torsion class in
  `H^k(gl_n(ℤ), ℤ)` for all `n, k : ℕ`.
-/

namespace OMA.S_mo_455340

/-- The Lie ring `gl_n(ℤ)` of `n × n` integer matrices. -/
abbrev GlZ (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℤ

/-- Integral Chevalley-Eilenberg `k`-cochains on `gl_n(ℤ)` with trivial `ℤ`-coefficients. -/
abbrev CECochain (n k : ℕ) : Type := AlternatingMap ℤ (GlZ n) ℤ (Fin k)

/-- The raw Chevalley-Eilenberg differential `d : C^k(gl_n(ℤ), ℤ) → (gl_n(ℤ)^(k+1) → ℤ)`
with trivial coefficients. -/
def ceDiffRaw (n : ℕ) : (k : ℕ) → CECochain n k → (Fin (k + 1) → GlZ n) → ℤ
  | 0, _, _ => 0
  | m + 1, ω, v =>
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
        if i.val ≤ j.val then
          (-1 : ℤ) ^ (i.val + (i.succAbove j).val) *
            ω (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
              (v ∘ i.succAbove ∘ j.succAbove))
        else 0

/-- A Chevalley-Eilenberg `k`-cochain is a cocycle if its differential vanishes. -/
def IsCocycle (n k : ℕ) (ω : CECochain n k) : Prop :=
  ceDiffRaw n k ω = 0

/-- A Chevalley-Eilenberg `k`-cochain is a coboundary if it is `0` (for `k = 0`) or lies in the
image of `ceDiffRaw n (k - 1)` (for `k ≥ 1`). -/
def IsCoboundary (n : ℕ) : (k : ℕ) → CECochain n k → Prop
  | 0, ω => ω = 0
  | k + 1, ω => ∃ η : CECochain n k, (ω : (Fin (k + 1) → GlZ n) → ℤ) = ceDiffRaw n k η

/-- Explicit positive integer `M_n = 2^(n(n-1)^2) * (n(n-1)^2)!` annihilating all torsion in
`H^*(gl_n(ℤ), ℤ)`. -/
def torsionAnnihilator (n : ℕ) : ℕ :=
  2 ^ (n * (n - 1) ^ 2) * (n * (n - 1) ^ 2).factorial

/-- `ceDiffRaw` defines a cochain complex on `CECochain n`, and for all `n, k : ℕ`, every torsion
class in `H^k(gl_n(ℤ), ℤ)` is annihilated by `torsionAnnihilator n`. -/
theorem main :
    (∀ n : ℕ, 0 < torsionAnnihilator n) ∧
    (∀ (n k : ℕ) (ω : CECochain n k),
      ∃ ω' : CECochain n (k + 1),
        (∀ v, ω' v = ceDiffRaw n k ω v) ∧ IsCocycle n (k + 1) ω') ∧
    (∀ (n k : ℕ) (ω : CECochain n k),
      IsCocycle n k ω →
      (∃ m : ℕ, 0 < m ∧ IsCoboundary n k ((m : ℤ) • ω)) →
      IsCoboundary n k ((torsionAnnihilator n : ℤ) • ω)) := by
  sorry

end OMA.S_mo_455340
