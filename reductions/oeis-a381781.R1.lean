import OMAStatements.S_oeis_a381781

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
# Katzoff's conjecture: basin of attraction plus a one-step negative kick

Since `tan` has period `π`, `newton (t + k π) = k π + (t - tan t)`, and for `|t| ≤ 1` one has
`|t - tan t| ≤ (4/5) |t|` (because `t ≤ tan t ≤ (9/5) t` on `[0, 1]`). Hence:

* `H1` (basin lemma, provable): every `x` with `|x - k π| < 1` has Newton iterates converging
  to `k π`.
* `H2` (open, one-step kick): for every `N` there is a natural `n` whose first Newton step
  `n - tan n` lies within `1` of `k π` for some `k < -N`.

Given both, the iterates from `n` converge to `k π`, so the set of negative limits is unbounded
below, hence infinite. The kick in `H2` occurs when `n mod π` lies slightly below `π/2`, i.e.
`2 n / q < π` with `q` odd and `q (q π - 2 n) < 4 / π` (one-sided parity-restricted rational
approximation of `π`), and the landing phase falls in `(-1, 1)`.
-/

namespace OMA.R_oeis_a381781_R1
open OMA.S_oeis_a381781 Filter

/-- Basin lemma: points within `1` of `k π` converge to `k π` under Newton's iteration. -/
def H1 : Prop := ∀ (x : ℝ) (k : ℤ), |x - (k : ℝ) * Real.pi| < 1 →
  Tendsto (fun j : ℕ => newton^[j] x) atTop (nhds ((k : ℝ) * Real.pi))

/-- One-step kick: arbitrarily negative roots are reached, to within `1`, in one step from
a natural number. -/
def H2 : Prop := ∀ N : ℕ, ∃ n : ℕ, ∃ k : ℤ, k < -(N : ℤ) ∧
  |(n : ℝ) - Real.tan (n : ℝ) - (k : ℝ) * Real.pi| < 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381781.main := by
  intro h1 h2
  apply Set.infinite_of_not_bddBelow
  rintro ⟨b, hb⟩
  obtain ⟨n, k, hk, hn⟩ := h2 b.natAbs
  have hconv : ConvergesTo n k := by
    have h := h1 _ k hn
    unfold ConvergesTo
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa [Function.iterate_succ_apply, newton] using h
  have hmem : k ∈ {k : ℤ | k < 0 ∧ ∃ n : ℕ, ConvergesTo n k} := ⟨by omega, n, hconv⟩
  have := hb hmem
  omega

end OMA.R_oeis_a381781_R1
