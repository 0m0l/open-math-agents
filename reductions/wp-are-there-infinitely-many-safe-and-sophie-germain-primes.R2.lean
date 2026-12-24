import OMAStatements.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes

/-!
# Von Mangoldt Correlation Reduction for Infinitely Many Sophie Germain Primes

Reduces the infinitude of Sophie Germain primes (`p` and `2 * p + 1` both prime) to the classical
analytic number theory decomposition of the weighted correlation sum
`Ψ_{SG}(x) = ∑ n ∈ Finset.Icc 1 x, Λ(n) * Λ(2 * n + 1)`:
- `H1`: the prime-power error term (summing over `n ∈ [1, x]` where `n` and `2 * n + 1` are not
  both prime) is `o(x)`;
- `H2`: the Hardy–Littlewood linear lower bound `c * x ≤ Ψ_{SG}(x)` for some `c > 0` and all
  sufficiently large `x`.
-/

namespace OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R2

open Classical
open OMA.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes

private noncomputable def sgWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (2 * n + 1)

private lemma sgWeight_nonneg (n : ℕ) : 0 ≤ sgWeight n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

/-- Prime-power error term: the non-(prime, prime) contribution to `∑_{1 ≤ n ≤ x} Λ(n) Λ(2n+1)`
is `o(x)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x →
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ IsSophieGermainPrime n),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (2 * n + 1)) ≤
      ε * (x : ℝ)

/-- Hardy–Littlewood linear lower bound for the Sophie Germain von Mangoldt correlation sum. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    c * (x : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 x,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (2 * n + 1)

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes.main := by
  intro h1 h2 hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  obtain ⟨c, hc_pos, X₀, hX₀⟩ := h2
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  obtain ⟨X₁, hX₁⟩ := h1 (c / 2) hc2_pos
  let K : ℝ := ∑ n ∈ Finset.Icc 1 N₀, sgWeight n
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (c / 2))
  let x : ℕ := max N₀ (max X₀ (max X₁ m))
  have hx0 : X₀ ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hxm : m ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hlower : c * (x : ℝ) ≤ ∑ n ∈ Finset.Icc 1 x, sgWeight n := hX₀ x hx0
  have hsplit :
      (∑ n ∈ (Finset.Icc 1 x).filter IsSophieGermainPrime, sgWeight n) +
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ IsSophieGermainPrime n), sgWeight n) =
      ∑ n ∈ Finset.Icc 1 x, sgWeight n :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) IsSophieGermainPrime sgWeight
  have hsub : (Finset.Icc 1 x).filter IsSophieGermainPrime ⊆ Finset.Icc 1 N₀ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, hN₀ hn.2⟩
  have hsg_le : ∑ n ∈ (Finset.Icc 1 x).filter IsSophieGermainPrime, sgWeight n ≤ K :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sgWeight_nonneg n)
  have herr_le :
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ IsSophieGermainPrime n), sgWeight n ≤
        (c / 2) * (x : ℝ) := hX₁ x hx1
  have hx_gt : K / (c / 2) < (x : ℝ) := lt_of_lt_of_le hm (Nat.cast_le.mpr hxm)
  have hK_lt : K < (c / 2) * (x : ℝ) := by
    rwa [div_lt_iff₀ hc2_pos, mul_comm] at hx_gt
  linarith

end OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R2
