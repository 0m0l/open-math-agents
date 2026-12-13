import Mathlib

/-!
# Monotonicity of `β(s) = b(s) / (s p(s)^2)` in the lower bound for the heat-kernel response

Source: https://arxiv.org/abs/2610.37520, proof of Proposition `prop:responseglobal`, lower bound
in (ii) (Gunhee Cho and Hyun Chul Jang, "Statistical Uniformization of Surfaces by Heat-Kernel
Fisher Information").
Credit: @yhay81

The paper defines `p(z) = z^3 - z^2 + 2z + 2` and `b(z) = 2z^3 - 4z^2 + 2z + 1` (before
Lemma `lem:closedform`). For the lower bound `q ≥ -1/40` in Proposition `prop:responseglobal` (ii)
it puts `β(s) = b(s) / (s p(s)^2)`, evaluates
`β(27/20) = 1703360000/49235747643 < 8/225`, and uses that `β` decreases on `[27/20, ∞)`,
which it checks through the sign of `Π = s p b' - p b - 2 s p' b`.

Stated here: `β` is strictly decreasing on `[27/20, ∞)` (`StrictAntiOn` on `Set.Ici (27/20)`),
the value `β(27/20) = 1703360000/49235747643`, and `1703360000/49235747643 < 8/225`.

Not stated here: the rest of the proof of Proposition `prop:responseglobal` (the heat-kernel
response `q`, the bounds on `Ω` and `𝒱`) and the paper's main theorems.
-/

namespace OMA.S_arxiv_2610_37520

/-- `β(s) = b(s) / (s p(s)^2)` with `b(s) = 2s^3 - 4s^2 + 2s + 1`, `p(s) = s^3 - s^2 + 2s + 2`. -/
noncomputable def β (s : ℝ) : ℝ :=
  (2 * s ^ 3 - 4 * s ^ 2 + 2 * s + 1) / (s * (s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2)

/-- `β` is strictly decreasing on `[27/20, ∞)`, and `β(27/20) = 1703360000/49235747643 < 8/225`. -/
theorem main :
    StrictAntiOn β (Set.Ici (27 / 20)) ∧ β (27 / 20) = 1703360000 / 49235747643 ∧
      (1703360000 / 49235747643 : ℝ) < 8 / 225 := by
  sorry

end OMA.S_arxiv_2610_37520
