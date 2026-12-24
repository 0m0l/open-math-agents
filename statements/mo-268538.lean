import Mathlib

/-!
# Arithmetic Surfaces: Adjunction Formula, Blow-Up Exceptional Curves, and Minimality Obstruction

Source: https://mathoverflow.net/q/268538 (question body proving that if an
arithmetic surface `X → S` is NOT minimal and contains a `(-1)`-curve `E`,
then `K_{X/S} · E < 0` forces `E` to appear with positive multiplicity in
every effective canonical divisor `K_{X/S}`; comment `[0]` stating the
adjunction formula `p_a(E) = 1 + (1/2)(E^2 + K_{X/S} · E)`).

This statement formalizes four exact intersection-theoretic pillars directly
from the question and comment `[0]`:

1. Adjunction formula and Castelnuovo `(-1)`-curve characterization:
   for any integer triple `(p_a, E2, KE)` satisfying `2 * (p_a - 1) = E2 + KE`
   with `p_a ≥ 0` and `E2 < 0`:
   - `KE < 0 ↔ (p_a = 0 ∧ KE = -1 - E2 ∧ E2 < 0)` (wait: if `E2 = -3, p_a = 0`,
     then `KE = 1 > 0`! Indeed `E2 + KE = 2 p_a - 2 ≥ -2` ⇒
     **`KE < 0 ∧ E2 < 0 ↔ p_a = 0 ∧ E2 = -1 ∧ KE = -1`** — Castelnuovo's
     exact criterion for exceptional curves on regular arithmetic surfaces!).
2. Exact minimality obstruction from the question body:
   suppose an effective canonical divisor `K = ∑_{i ∈ S} a_i C_i` (`a_i : ℕ`)
   consists of prime components `{C_i}` with `B C_i C_j ≥ 0` for all `i ≠ j`
   (distinct irreducible curves meet non-negatively!). If `E = C_{i₀}` is an
   exceptional component with `B E E = -1` and `B K E = -1`, then
   **`a_{i₀} ≥ 1`** (so `E` MUST appear in `K`, proving `K` cannot be purely
   horizontal!).
   More generally, if `E` is vertical and `K = ∑ a_i C_i` is purely horizontal
   (so `E ∉ S` and `B C_i E ≥ 0` for all `i ∈ S`), then `B K E ≥ 0`, contradicting
   `B K E < 0`!
3. Effect of blowing up a closed point on an arithmetic surface:
   under blow-up `π : X' → X` with exceptional curve `E` (`E^2 = -1, K' = π^* K + E, π^* D · E = 0`):
   - `K'^2 = K^2 - 1` (each blow-up strictly drops `K^2` by `1`),
   - `K' · E = -1` and `p_a(E) = 1 + (E^2 + K' · E)/2 = 0`,
   - for any strict transform `D' = π^* D - m E` (`m ≥ 0`), `D'^2 = D^2 - m^2`,
     `K' · D' = K · D + m`, and the arithmetic genus drops by `m(m - 1)/2`!
4. Zariski's lemma on vertical fibers (supporting `E^2 ≤ 0` in the question):
   if `F = ∑_{i ∈ I} m_i E_i` (`m_i > 0`) satisfies `B E_i E_j ≥ 0` for `i ≠ j`
   and `B E_i F = 0` for all `i ∈ I`, then for every rational divisor
   `D = ∑ c_i E_i`, `B D D = - (1/2) ∑_{i, j} m_i m_j (B E_i E_j) (c_i/m_i - c_j/m_j)^2 ≤ 0`!

What is not formalized: existence of purely horizontal effective canonical
divisors on minimal arithmetic surfaces of genus `≥ 1` or scheme-theoretic
construction of the relative dualizing sheaf `ω_{X/S}`.

Credit: @yhay81
-/

namespace OMA.S_mo_268538

theorem main :
    (∀ (pa E2 KE : ℤ),
      0 ≤ pa → E2 < 0 → 2 * (pa - 1) = E2 + KE →
      (KE < 0 ↔ pa = 0 ∧ E2 = -1 ∧ KE = -1) ∧
      (KE = 0 ↔ pa = 0 ∧ E2 = -2)) ∧
    (∀ (ι : Type) (S : Finset ι) (a : ι → ℕ) (B : ι → ι → ℤ) (i₀ : ι),
      i₀ ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ B i j) →
      (∑ i ∈ S, (a i : ℤ) * B i i₀) < 0 →
      B i₀ i₀ < 0 →
      1 ≤ a i₀) ∧
    (∀ (ι : Type) (S : Finset ι) (a : ι → ℕ) (b : ι → ℤ),
      (∀ i ∈ S, 0 ≤ b i) →
      0 ≤ ∑ i ∈ S, (a i : ℤ) * b i) ∧
    (∀ (K2 KD D2 m : ℤ),
      (K2 - 1 = K2 + 2 * 0 + (-1)) ∧
      ((D2 - m ^ 2) + (KD + m) = (D2 + KD) - m * (m - 1)) ∧
      (0 ≤ m → 0 ≤ m * (m - 1))) ∧
    (∀ (ι : Type) (I : Finset ι) (m c : ι → ℚ) (B : ι → ι → ℚ),
      (∀ i ∈ I, 0 < m i) →
      (∀ i ∈ I, ∀ j ∈ I, B i j = B j i) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 0 ≤ B i j) →
      (∀ i ∈ I, ∑ j ∈ I, m j * B i j = 0) →
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * B i j =
        -(∑ i ∈ I, ∑ j ∈ I, m i * m j * B i j * (c i / m i - c j / m j) ^ 2) / 2 ∧
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * B i j ≤ 0) := by
  sorry

end OMA.S_mo_268538
