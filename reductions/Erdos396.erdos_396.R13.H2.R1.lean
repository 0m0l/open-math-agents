import OMAReductions.R_Erdos396_erdos_396_R13

-- Reduction Erdos396.erdos_396.R13.H2.R1 of step Erdos396.erdos_396.R13.H2
-- Credit: @TheBarLab

/-!
# Explicit Sieve-Budget Domination, Medium-Prime `(2/3)^R` Base-`p` Digit Sieve, and Large-Prime Smoothness Core (`Erdos396.R13.H2.R1`)

We reduce `OMA.R_Erdos396_erdos_396_R13.H2` (depth-1 child of `Erdos396.R13`) by proving
unconditionally:

1. **Modulus positivity, shift safety, and prime-support cap (`M_gt_k_add_one`, `prime_le_B_of_dvd_M`)**:
   For `B ≥ max 2 (k + 2)`, `M = (k + 2)! ^ (k + 1) * ∏_{p ∈ (k + 2, B] prime} p` satisfies
   `k + 1 < M` and every prime divisor of `M` is at most `B`.
2. **Explicit sieve-budget domination (`sieve_budget_lt_half_density`)**:
   Whenever `0 < δ`, `4 * (k + 1) / δ < B`, and `16 * (k + 1)² * M / δ² < T`, we prove
   unconditionally that `((k + 1) * (T / B + Nat.sqrt (M * T)) : ℝ) < (δ / 2) * T`.
3. **Automatic quadratic-shell smoothness for medium primes (`med_prime_sq_le_two_n`)**:
   For every `t ≥ Q²` and prime `p ≤ Q`, `p² ≤ 2 * (M * (t + 1) - 1)` holds unconditionally, and
   pruning `Finset.range (Q²)` removes at most `(δ / 4) * T` shifts once `4 * Q² / δ ≤ T`.

This splits `OMA.R_Erdos396_erdos_396_R13.H2` cleanly into:
- `H1`: Medium-prime `(2/3)^R` base-`p` cofactor-digit sieve for any finite prime band `(B, Q]`
  (`|bad_med| ≤ η * T` for all sufficiently large `T`);
- `H2`: Large-prime (`p > Q`) smoothness and cofactor-digit positive-density survivor core.
-/

namespace OMA.R_Erdos396_erdos_396_R13_H2_R1

open scoped BigOperators
open Finset

/-- Medium-prime base-`p` cofactor-digit sieve: for any finite prime range `Q < p ≤ Y`
(`2 ≤ B ≤ Q`, `p ∤ M`) and any density tolerance `η > 0`, for all sufficiently large `T`, at most
`η * T` indices `t < T` fail to have a high base-`p` digit `p ≤ 2 * (((n - i) / p ^ s) % p)`
(`s ≥ 1`) for some `i ≤ k` and `Q < p ≤ Y` dividing `n - i = M * (t + 1) - 1 - i`. -/
def H1 : Prop :=
  ∀ k B Q Y M : ℕ, ∀ η : ℝ, 0 < η → 2 ≤ B → 2 * k < B → B ≤ Q → Q ≤ Y → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ∃ bad_med : Finset ℕ, (bad_med.card : ℝ) ≤ η * (T : ℝ) ∧
        ∀ t < T, t ∉ bad_med → ∀ p : ℕ, p.Prime → Q < p → p ≤ Y →
          let n := M * (t + 1) - 1
          ∀ i ≤ k, p ∣ n - i →
            ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p)

/-- Core: for every `k`, existence of positive density `δ > 0` and cutoffs `B ≤ Q`
(with `4 * (k + 1) < δ * B`, `2 * k < B`, `k + 2 ≤ B`) such that for arbitrarily large `T`
(every `T ≥ T₀`), some `G₀ ⊆ range T` with `δ * T ≤ |G₀|` satisfies the `√(2n)`-smoothness and
cofactor-digit condition for all large primes `p > Q`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ B Q T₀ : ℕ,
    2 ≤ B ∧ k + 2 ≤ B ∧ 2 * k < B ∧ B ≤ Q ∧
    4 * ((k + 1 : ℕ) : ℝ) < δ * (B : ℝ) ∧
    let M := (k + 2).factorial ^ (k + 1) *
      ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
    ∀ T : ℕ, T₀ ≤ T →
      ∃ G₀ : Finset ℕ, G₀ ⊆ Finset.range T ∧
        δ * (T : ℝ) ≤ (G₀.card : ℝ) ∧
        ∀ t ∈ G₀, ∀ i ≤ k, ∀ p : ℕ, p.Prime → Q < p →
          p ∣ M * (t + 1) - 1 - i →
          p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
          (p ^ 2 ≤ M * (t + 1) - 1 →
            ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p))

lemma M_gt_k_add_one (k B : ℕ) :
    k + 1 < (k + 2).factorial ^ (k + 1) * ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p := by
  have hfac_gt : k + 1 < (k + 2).factorial := by
    have h1 : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
    omega
  have hpow_ge : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hprod_pos : 0 < ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hmul : (k + 2).factorial ^ (k + 1) ≤
      (k + 2).factorial ^ (k + 1) * ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p :=
    Nat.le_mul_of_pos_right _ hprod_pos
  omega

lemma prime_le_B_of_dvd_M {k B p : ℕ} (hkB : k + 2 ≤ B) (hp : p.Prime)
    (hdvd : p ∣ (k + 2).factorial ^ (k + 1) * ∏ q ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, q) :
    p ≤ B := by
  rcases hp.dvd_mul.mp hdvd with hfac | hprod
  · have h1 := hp.dvd_of_dvd_pow hfac
    have h2 := (Nat.Prime.dvd_factorial hp).mp h1
    omega
  · obtain ⟨q, hq, hpdvdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    have hq_mem := Finset.mem_filter.mp hq
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_mem.2).mp hpdvdq
    rw [hpeq]
    exact (Finset.mem_Ioc.mp hq_mem.1).2

lemma sieve_budget_lt_half_density {k B M T : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hBpos : 0 < B) (hTpos : 0 < T)
    (hB_lo : 4 * ((k + 1 : ℕ) : ℝ) < δ * (B : ℝ))
    (hT_lo : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) ≤ δ ^ 2 * (T : ℝ)) :
    (((k + 1) * (T / B + Nat.sqrt (M * T)) : ℕ) : ℝ) < (δ / 2) * (T : ℝ) := by
  have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hBpos
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hdiv_le : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
    have h1 : (T / B) * B ≤ T := Nat.div_mul_le_self T B
    have h1r : ((T / B : ℕ) : ℝ) * (B : ℝ) ≤ (T : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ hBr).mpr h1r
  have hterm1 : ((k + 1 : ℕ) : ℝ) * ((T / B : ℕ) : ℝ) < (δ / 4) * (T : ℝ) := by
    have h1 : ((k + 1 : ℕ) : ℝ) * ((T / B : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (B : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have h2 : ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (B : ℝ)) < (δ / 4) * (T : ℝ) := by
      have hm := mul_lt_mul_of_pos_right hB_lo hTr
      rw [mul_div_assoc', div_lt_iff₀ hBr]
      linarith
    exact lt_of_le_of_lt h1 h2
  have hterm2 : ((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ) ≤ (δ / 4) * (T : ℝ) := by
    have hsq_nat : (Nat.sqrt (M * T)) ^ 2 ≤ M * T := by
      rw [sq]; exact Nat.sqrt_le (M * T)
    have hsq_r : ((Nat.sqrt (M * T) : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) * (T : ℝ) := by exact_mod_cast hsq_nat
    have hsq_le : (((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2 ≤
        ((δ / 4) * (T : ℝ)) ^ 2 := by
      have h1 : (((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2 =
          (((k + 1 : ℕ) : ℝ) ^ 2) * (((Nat.sqrt (M * T) : ℕ) : ℝ) ^ 2) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hsq_r (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2)
      have h3 := mul_le_mul_of_nonneg_right hT_lo hTr.le
      nlinarith
    have hnonneg : (0 : ℝ) ≤ (δ / 4) * (T : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (M * T)), hnonneg]
  have hexp : (((k + 1) * (T / B + Nat.sqrt (M * T)) : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * ((T / B : ℕ) : ℝ) +
      ((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ) := by push_cast; ring
  linarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R13.H2 := by
  intro hmed hcore k
  obtain ⟨δ, hδ, B, Q, T₀, hB2, hkB, h2kB, hBQ, hB_lo, hG₀⟩ := hcore k
  let M := (k + 2).factorial ^ (k + 1) * ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
  have hMgt : k + 1 < M := M_gt_k_add_one k B
  have hMp : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := fun p hp hd => prime_le_B_of_dvd_M hkB hp hd
  obtain ⟨T₁, hT₁⟩ := hmed k B B Q M (δ / 4) (by positivity) hB2 h2kB le_rfl hBQ hMgt hMp
  let T_req := max (max T₀ T₁)
    (max (Nat.ceil (16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2) + 1)
         (Nat.ceil (4 * ((Q ^ 2 : ℕ) : ℝ) / δ) + 1))
  have hT_pos : 0 < T_req := by omega
  obtain ⟨G₀, hG₀sub, hG₀card, hG₀prop⟩ := hG₀ T_req (by omega)
  obtain ⟨bad_med, hbad_card, hbad_prop⟩ := hT₁ T_req (by omega)
  let G : Finset ℕ := (G₀ \ bad_med) \ Finset.range (Q ^ 2)
  refine ⟨B, hB2, hkB, T_req, hT_pos, G, ?_, ?_, ?_⟩
  · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans hG₀sub
  · have hT_lo : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) ≤ δ ^ 2 * (T_req : ℝ) := by
      have h1 : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2 ≤ (T_req : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil (16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2) ≤ T_req))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ δ ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hQ2_le : ((Q ^ 2 : ℕ) : ℝ) ≤ (δ / 4) * (T_req : ℝ) := by
      have h1 : 4 * ((Q ^ 2 : ℕ) : ℝ) / δ ≤ (T_req : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil (4 * ((Q ^ 2 : ℕ) : ℝ) / δ) ≤ T_req))
      have hm := mul_le_mul_of_nonneg_left h1 hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hm
      linarith
    have hbud := sieve_budget_lt_half_density hδ (by omega) hT_pos hB_lo hT_lo
    have hG_nat : G₀.card ≤ G.card + bad_med.card + Q ^ 2 := by
      have h1 : G₀.card ≤ (G₀ \ bad_med).card + bad_med.card := by
        have hcs := Finset.card_sdiff_add_card_inter G₀ bad_med
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := G₀) (s₂ := bad_med))
        omega
      have h2 : (G₀ \ bad_med).card ≤ G.card + (Finset.range (Q ^ 2)).card := by
        have hcs := Finset.card_sdiff_add_card_inter (G₀ \ bad_med) (Finset.range (Q ^ 2))
        have hle := Finset.card_le_card
          (Finset.inter_subset_right (s₁ := G₀ \ bad_med) (s₂ := Finset.range (Q ^ 2)))
        dsimp only [G]
        omega
      rw [Finset.card_range] at h2
      omega
    have hG_real : (G₀.card : ℝ) ≤ (G.card : ℝ) + (bad_med.card : ℝ) + ((Q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hG_nat
    have hlt_r : (((k + 1) * (T_req / B + Nat.sqrt (M * T_req)) : ℕ) : ℝ) < (G.card : ℝ) := by
      linarith
    exact_mod_cast hlt_r
  · intro t ht i hik p hp hBp hdvd
    obtain ⟨ht1, ht_not_small⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨htG₀, ht_not_bad⟩ := Finset.mem_sdiff.mp ht1
    by_cases hpQ : Q < p
    · exact hG₀prop t htG₀ i hik p hp hpQ hdvd
    · have hp_le_Q : p ≤ Q := not_lt.mp hpQ
      have ht_ge_Q2 : Q ^ 2 ≤ t := by
        by_contra hlt; exact ht_not_small (Finset.mem_range.mpr (not_le.mp hlt))
      have ht_lt_T : t < T_req := Finset.mem_range.mp (hG₀sub htG₀)
      refine ⟨?_, ?_⟩
      · have h1 : p ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hp_le_Q 2
        have hM2 : 2 ≤ M := by omega
        have hMt : 2 * (t + 1) ≤ M * (t + 1) := Nat.mul_le_mul_right (t + 1) hM2
        have h2 : Q ^ 2 ≤ 2 * (M * (t + 1) - 1) := by omega
        exact h1.trans h2
      · intro _
        obtain ⟨s, hs1, hdig⟩ := hbad_prop t ht_lt_T ht_not_bad p hp hBp hp_le_Q i hik hdvd
        refine ⟨s - 1, ?_⟩
        have hpow : p * p ^ (s - 1) = p ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel hs1]
        rw [Nat.div_div_eq_div_mul, hpow]
        exact hdig

end OMA.R_Erdos396_erdos_396_R13_H2_R1
