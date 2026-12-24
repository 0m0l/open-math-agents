import Mathlib

/-!
# No influential coalitions of size n/10

Source: https://arxiv.org/abs/1409.3033
Credit: @SkylerIreland

For a Boolean function `f : {0,1}^n → {0,1}` and `S ⊆ [n]` write `Ω(S) = {0,1}^S`, let `μ` and
`μ_{[n]∖S}` be the uniform measures on `{0,1}^n` and `Ω([n] ∖ S)`, and let `E f = μ{x : f(x) = 1}`
and `I⁺_S(f) = μ_{[n]∖S}({u : ∃ v ∈ Ω(S), f(u, v) = 1}) - E f`.

Is it true that there is a fixed `β > 0` and a family of Boolean functions `f_n : {0,1}^n → {0,1}`
such that `n^(-β) < E f_n ≤ 1/2` for all sufficiently large `n`, and for every `c > 0` and all
sufficiently large `n`, `I⁺_S(f_n) < c` for every `S ⊆ [n]` of size `n/10` (floor signs
suppressed)?

Points of `{0,1}^n` are maps `Fin n → Bool`. The `μ_{[n]∖S}`-measure of a set of `u` that is read
off the coordinates outside `S` equals the proportion of points `x` of `{0,1}^n` whose
restriction to `[n] ∖ S` lies in it; that is how `I⁺` is computed below. The size `n/10` is the
floor `n / 10`.
-/

namespace OMA.S_no_influential_coalitions_of_size_n_10_p_0103

/-- `E f = μ{x : f x = 1}` for the uniform measure on `{0,1}^n`. -/
noncomputable def E {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → Bool => f x = true).card : ℝ) / 2 ^ n

/-- `I⁺_S(f) = μ_{[n]∖S}{u : ∃ v ∈ Ω(S), f(u, v) = 1} - E f`. -/
noncomputable def Iplus {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → Bool =>
      ∃ y : Fin n → Bool, (∀ i, i ∉ S → y i = x i) ∧ f y = true).card : ℝ) / 2 ^ n - E f

theorem main : ∃ β : ℝ, 0 < β ∧ ∃ f : ∀ n : ℕ, (Fin n → Bool) → Bool,
    (∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-β) < E (f n) ∧ E (f n) ≤ 1 / 2) ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in Filter.atTop,
        ∀ S : Finset (Fin n), S.card = n / 10 → Iplus S (f n) < c := by
  sorry

end OMA.S_no_influential_coalitions_of_size_n_10_p_0103
