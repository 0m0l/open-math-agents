import OMAReductions.R_Erdos288_erdos_288_R2_H2_R4

-- Reduction Erdos288.erdos_288.R2.H2.R4.H1.R1 of step Erdos288.erdos_288.R2.H2.R4.H1
-- Credit: @MBimrose
--
-- ## What is new
--
-- The singleton residual `H1` of the parent reduction is, after clearing denominators, a
-- *divisor-class* statement.  Let `L = lcm(a..b)`, `N = Σ_{x ∈ [a,b]} L/x`, and suppose
-- `1 ≤ a < b`, `2a ≤ b`, `c > b`, `c ∣ L` and `Σ_{x ∈ [a,b]} 1/x + 1/c = n`.  Then
--
--   * every prime `q` with `b/2 < q ≤ b` ("band prime") has `a ≤ q` and `2q > b`, so `q` is the
--     only multiple of `q` in `[a,b]`: `v_q(L) = 1`, and `N ≡ L/q (mod q)`, hence `q ∤ N`;
--   * `cN + L = nLc` mod `q` gives `q ∣ c`;  dividing the same identity by `q` and reducing mod
--     `q` gives `c/q ≡ -1 (mod q)`, i.e. `c ≡ -q (mod q²)`;
--   * the band primes are distinct, so their product `P = ∏_{q ∈ band} q` divides `c`;  with
--     `c = P·μ` and `q ∣ P` one gets `(P/q)·μ ≡ -1 (mod q)` for every band prime `q`, and
--     `c ∣ L` gives `μ ∣ lcm(1..b)/P`.
--
-- So a singleton solution *produces a divisor of `lcm(1..b)/P` in a prescribed residue class
-- modulo `P`*.  `H1` below is exactly this derivation (elementary modular arithmetic, no
-- estimate), and `H2` is the exclusion of such a divisor: the anti-concentration statement that
-- remains.  `main` is then immediate: a solution with `b > B` would produce the divisor that
-- `H2` forbids.
--
-- Numerical support (exact integers, `focus288/cofactor/`): (A)-type class exclusions hold for
-- every `b` in `[17, 2·10⁴]` (they fail only for `b ∈ {3,4,6,10,14,15,16,26,27,28}` in the dual
-- form), and a direct scan of the parent's `H1` regime finds only `(a,b,c) = (1,3,6)` and
-- `(3,6,20)` for `b ≤ 1200`.  Both exceptional cases are small, so an eventual statement is the
-- right shape.

namespace OMA.R_Erdos288_erdos_288_R2_H2_R4_H1_R1

open Finset

open scoped BigOperators

/-- **The derivation.**  Every singleton solution (`c ∣ lcm(a..b)`, `2a ≤ b`, `c > b`) produces a
positive divisor `μ` of `lcm(1..b) / ∏_{b/2<q≤b, q prime} q` that satisfies the CRT congruences
`(∏_{band} q / q)·μ ≡ -1 (mod q)` simultaneously for every band prime `q`. -/
def H1 : Prop :=
  ∀ a b c n : ℕ, 1 ≤ a → a < b → 2 * a ≤ b → b < c →
    c ∣ (Finset.Icc a b).lcm id →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) →
    ∃ μ : ℕ, 0 < μ ∧
      μ ∣ (Finset.Icc 1 b).lcm id / (∏ q ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, q) ∧
      ∀ q : ℕ, q.Prime → b / 2 < q → q ≤ b →
        q ∣ ((∏ p ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, p) / q) * μ + 1

/-- **The exclusion (the wall).**  Eventually there is NO positive divisor of `lcm(1..b) / P_b`
in the prescribed residue class modulo `P_b`, `P_b = ∏_{b/2<q≤b, q prime} q`: some band prime
always violates its congruence.  This is an anti-concentration statement about the CRT residue —
it is exactly the shape of the cofactor-tail condition `(A)` of this project, and it is measured
to hold for every `b > 16` up to `b = 2·10⁴`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B < b → ∀ μ : ℕ, 0 < μ →
    μ ∣ (Finset.Icc 1 b).lcm id / (∏ q ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, q) →
    ∃ q : ℕ, q.Prime ∧ b / 2 < q ∧ q ≤ b ∧
      ¬ (q ∣ ((∏ p ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, p) / q) * μ + 1)

/-- `H1` and `H2` together give the singleton residual: no solution has `b > B`. -/
theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R2_H2_R4.H1 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, ?_⟩
  intro a b c n ha hab h2ab hbc hcdvd heq
  by_contra hlt
  have hBb : B < b := Nat.lt_of_not_le hlt
  obtain ⟨μ, hμpos, hμdvd, hcong⟩ := h1 a b c n ha hab h2ab hbc hcdvd heq
  obtain ⟨q, hq, hqa, hqb, hqno⟩ := hB b hBb μ hμpos hμdvd
  exact hqno (hcong q hq hqa hqb)

end OMA.R_Erdos288_erdos_288_R2_H2_R4_H1_R1
