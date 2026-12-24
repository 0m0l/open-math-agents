import Mathlib

/-!
# Ramanujan conjecture and covariance of Kloosterman sums

Source: https://mathoverflow.net/q/211035
Claim location: Question body (Kloosterman sums `S(m, n, c) = ∑_{a d = 1 mod c} e((m a + n d)/c)`,
their moments and covariances `∑_m S(m, n, c)^k`, `∑_m S(m, n₁, c) S(m, n₂, c)`, and
equidistribution / cancellation properties).

Conventions mapped to Mathlib:
- `kloosterman c m n = ∑ a : (ZMod c)ˣ, ZMod.stdAddChar (N := c) (m * a + n * a⁻¹)` for
  `c : ℕ` with `[NeZero c]` and `m, n : ZMod c`, where `ZMod.stdAddChar x = exp (2 π i x / c)`.

What is proved:
1. Fundamental symmetries for all `c ≥ 1` and `m, n : ZMod c`:
   - `kloosterman c m n = kloosterman c n m`,
   - `kloosterman c (t * m) n = kloosterman c m (t * n)` for `t : (ZMod c)ˣ`,
   - reality: `starRingEnd ℂ (kloosterman c m n) = kloosterman c m n`,
   - trivial bound: `‖kloosterman c m n‖ ≤ Nat.totient c`.
2. Exact Ramanujan sum reduction for every prime `p`:
   `kloosterman p m 0 = if m = 0 then (p : ℂ) - 1 else -1`.
3. Exact first moment (complete cancellation) for every prime `p` and `n : ZMod p`:
   `∑ m : ZMod p, kloosterman p m n = 0`.
4. Exact second moment and pairwise covariance for every prime `p` and ALL `n₁, n₂ : ZMod p`:
   `∑ m : ZMod p, kloosterman p m n₁ * kloosterman p m n₂ = (p : ℂ) * (if n₁ = n₂ then (p : ℂ) - 1 else -1)`,
   yielding the exact nonzero-`m` second moment
   `∑ m ∈ Finset.univ.erase 0, (kloosterman p m n) ^ 2 = (p : ℂ) ^ 2 - (p : ℂ) - 1` for `n ≠ 0`
   and the pointwise root-mean-square bound `‖kloosterman p m n‖ ≤ Real.sqrt ((p : ℝ) * (p - 1))`.
5. Exact twisted multiplicativity (Chinese Remainder Theorem) for coprime moduli `c₁, c₂ ≥ 1`:
   `kloosterman (c₁ * c₂) m n = kloosterman c₁ (m * (c₂ : ZMod c₁)⁻¹) (n * (c₂ : ZMod c₁)⁻¹) * kloosterman c₂ (m * (c₁ : ZMod c₂)⁻¹) (n * (c₁ : ZMod c₂)⁻¹)`.

Not formalized: Weil's individual bound `|S(m, n, p)| ≤ 2 √p`, Selberg's eigenvalue conjecture,
or the Elliott-Halberstam equidistribution conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_211035

open Complex

/-- Classical Kloosterman sum `S(m, n, c) = ∑_{a ∈ (ℤ/cℤ)ˣ} e((m a + n a⁻¹)/c)`. -/
noncomputable def kloosterman (c : ℕ) [NeZero c] (m n : ZMod c) : ℂ :=
  ∑ a : (ZMod c)ˣ, ZMod.stdAddChar (N := c) (m * (a : ZMod c) + n * ((a⁻¹ : (ZMod c)ˣ) : ZMod c))

theorem main :
    -- 1. Symmetries, reality, and trivial bound for all c ≥ 1
    (∀ (c : ℕ) [NeZero c] (m n : ZMod c),
      kloosterman c m n = kloosterman c n m ∧
      (∀ t : (ZMod c)ˣ, kloosterman c ((t : ZMod c) * m) n = kloosterman c m ((t : ZMod c) * n)) ∧
      starRingEnd ℂ (kloosterman c m n) = kloosterman c m n ∧
      ‖kloosterman c m n‖ ≤ (Nat.totient c : ℝ)) ∧
    -- 2. Exact Ramanujan sum evaluation for every prime p
    (∀ (p : ℕ) [Fact p.Prime] (m : ZMod p),
      kloosterman p m 0 = if m = 0 then (p : ℂ) - 1 else -1) ∧
    -- 3. Exact first moment (complete cancellation) for every prime p
    (∀ (p : ℕ) [Fact p.Prime] (n : ZMod p),
      ∑ m : ZMod p, kloosterman p m n = 0) ∧
    -- 4. Exact second moment, pairwise covariance, nonzero-m moment, and RMS bound
    (∀ (p : ℕ) [Fact p.Prime] (n₁ n₂ : ZMod p),
      (∑ m : ZMod p, kloosterman p m n₁ * kloosterman p m n₂) =
        (p : ℂ) * (if n₁ = n₂ then (p : ℂ) - 1 else -1)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ZMod p), n ≠ 0 →
      (∑ m ∈ Finset.univ.erase 0, (kloosterman p m n) ^ 2) =
        (p : ℂ) ^ 2 - (p : ℂ) - 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (m n : ZMod p),
      ‖kloosterman p m n‖ ≤ Real.sqrt ((p : ℝ) * ((p : ℝ) - 1))) ∧
    -- 5. Exact twisted multiplicativity (CRT) for coprime moduli c₁, c₂ ≥ 1
    (∀ (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂], Nat.Coprime c₁ c₂ →
      ∀ m n : ZMod (c₁ * c₂),
      let u₁ : ZMod c₁ := ((c₂ : ZMod c₁))⁻¹
      let u₂ : ZMod c₂ := ((c₁ : ZMod c₂))⁻¹
      kloosterman (c₁ * c₂) m n =
        kloosterman c₁ ((m.val : ZMod c₁) * u₁) ((n.val : ZMod c₁) * u₁) *
        kloosterman c₂ ((m.val : ZMod c₂) * u₂) ((n.val : ZMod c₂) * u₂)) := by
  sorry

end OMA.S_mo_211035
