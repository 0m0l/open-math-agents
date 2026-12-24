import OMAReductions.R_wp_lander_s_conjecture_R1

/-!
# Sub-Reduction of Even-Order Lander's Conjecture via Turyn's Finite Abelian 2-Group Split

`OMA.R_wp_lander_s_conjecture_R1.H1` reduces Lander's Conjecture in the even-order case to finite
abelian groups `G : Type` of even cardinality `v = Fintype.card G` equipped with a `(v, k, λ)`
difference set `D` of square order `n = k - λ` (`IsSquare n`) and a prime `p` dividing `v`, `k`,
and `λ` with `0 < λ < k`, `2 * k ≤ v`, and `4 * p ≤ v`.

Following Turyn's character-theoretic / Hadamard 2-group obstruction (1965), we partition the
even-order abelian frontier cleanly according to whether `G` is a pure finite abelian `2`-group
(`∃ a : ℕ, Fintype.card G = 2 ^ a`):

* `H1`: **Pure finite abelian `2`-group regime** (`∃ a : ℕ, Fintype.card G = 2 ^ a`), where
  `p ∣ 2 ^ a` forces `p = 2` and `P = ⊤`, so `IsCyclic (P : Subgroup G)` forces `G` itself to be
  a cyclic `2`-group of Hadamard parameters `(2 ^ (2 * d), 2 ^ (2 * d - 1) - 2 ^ (d - 1),
  2 ^ (2 * d - 2) - 2 ^ (d - 1))` (`2 ≤ d`), ruled out unconditionally by Turyn's 1965 nonexistence
  theorem for cyclic `(2 ^ (2 * d), ..., ...)` Hadamard difference sets (`d ≥ 2`).
* `H2`: **Mixed even-order finite abelian regime** (`¬ ∃ a : ℕ, Fintype.card G = 2 ^ a`), where
  `|G|` has at least one odd prime divisor alongside `2`.
-/

namespace OMA.R_wp_lander_s_conjecture_R1_H1_R1

open OMA.S_wp_lander_s_conjecture

/-- `H1`: Lander's Conjecture for finite abelian `2`-groups (`∃ a : ℕ, Fintype.card G = 2 ^ a`),
corresponding to Turyn's 1965 cyclic Hadamard `2`-group nonexistence theorem. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (multiplicity p : ℕ),
    Even (Fintype.card G) →
    (∃ a : ℕ, Fintype.card G = 2 ^ a) →
    IsDifferenceSet D multiplicity →
    0 < multiplicity →
    multiplicity < D.card →
    2 * D.card ≤ Fintype.card G →
    p.Prime →
    p ∣ Fintype.card G →
    p ∣ D.card →
    p ∣ multiplicity →
    4 * p ≤ Fintype.card G →
    IsSquare (D.card - multiplicity) →
    ∀ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)

/-- `H2`: Lander's Conjecture for mixed even-order finite abelian groups whose order is not a
pure power of `2` (`¬ ∃ a : ℕ, Fintype.card G = 2 ^ a`). -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (multiplicity p : ℕ),
    Even (Fintype.card G) →
    (¬ ∃ a : ℕ, Fintype.card G = 2 ^ a) →
    IsDifferenceSet D multiplicity →
    0 < multiplicity →
    multiplicity < D.card →
    2 * D.card ≤ Fintype.card G →
    p.Prime →
    p ∣ Fintype.card G →
    p ∣ D.card →
    p ∣ multiplicity →
    4 * p ≤ Fintype.card G →
    IsSquare (D.card - multiplicity) →
    ∀ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)

theorem main : H1 → H2 → OMA.R_wp_lander_s_conjecture_R1.H1 := by
  intro h1 h2 G _ _ _ D multiplicity p heven hD hm_pos hm_lt h2k hp hpv hpk hpm h4p hsq P
  by_cases h2pow : ∃ a : ℕ, Fintype.card G = 2 ^ a
  · exact h1 G D multiplicity p heven h2pow hD hm_pos hm_lt h2k hp hpv hpk hpm h4p hsq P
  · exact h2 G D multiplicity p heven h2pow hD hm_pos hm_lt h2k hp hpv hpk hpm h4p hsq P

end OMA.R_wp_lander_s_conjecture_R1_H1_R1
