import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6

-- Reduction Erdos396.erdos_396.R4.H2.R6.H2.R1 of step Erdos396.erdos_396.R4.H2.R6.H2
-- Credit: @TheBarLab

/-!
# Kummer Base-`p` Carry Bridge, Explicit Sieve-Budget Domination, and Medium-Prime `(2/3)^R` Digit Sieve (`Erdos396.R4.H2.R6.H2.R1`)

We reduce `OMA.R_Erdos396_erdos_396_R4_H2_R6.H2` by proving unconditionally:
1. **Kummer high-digit carry theorem (`dvd_centralBinom_of_high_digit`)**:
   Whenever a prime `p` and integer `q` admit a base-`p` digit `d = (q / p ^ r) % p` with `p ≤ 2 * d`,
   we have `p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1))`, hence `p ∣ Nat.centralBinom q` by `Nat.factorization_choose'`.
2. **Modulus support and positivity (`M_gt_k_add_one`, `prime_le_B_of_dvd_M`)**:
   For `B ≥ 2 * k + 2`, `M = ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)` satisfies `k + 1 < M`
   and every prime divisor of `M` is at most `B`.
3. **Medium-prime (`B < p ≤ Q`) cofactor-digit sieve (`H1`)** reducing the target to large primes
   `p > Q` (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1

open scoped BigOperators
open Finset

/-- Medium-prime base-`p` cofactor-digit sieve for any finite prime band `(Q, Y]` (`2 ≤ B ≤ Q ≤ Y`,
`p ∤ M`). -/
def H1 : Prop :=
  ∀ k B Q Y M : ℕ, ∀ η : ℝ, 0 < η → 2 ≤ B → 2 * k < B → B ≤ Q → Q ≤ Y → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ∃ bad_med : Finset ℕ, (bad_med.card : ℝ) ≤ η * (T : ℝ) ∧
        ∀ t < T, t ∉ bad_med → ∀ p : ℕ, p.Prime → Q < p → p ≤ Y →
          let n := M * (t + 1) - 1
          ∀ i ≤ k, p ∣ n - i →
            ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p)

/-- Core: for every `k`, positive density `δ > 0` and cutoffs `2 * k + 2 ≤ B ≤ Q` with
`4 * (k + 1) < δ * B` such that for all `T ≥ T₀`, some `G₀ ⊆ range T` with `δ * T ≤ |G₀|`
satisfies the cofactor-digit test for all large primes `p > Q`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ B Q T₀ : ℕ,
    2 * k + 2 ≤ B ∧ B ≤ Q ∧
    4 * ((k + 1 : ℕ) : ℝ) < δ * (B : ℝ) ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∀ T : ℕ, T₀ ≤ T →
      ∃ G₀ : Finset ℕ, G₀ ⊆ Finset.range T ∧
        δ * (T : ℝ) ≤ (G₀.card : ℝ) ∧
        ∀ t ∈ G₀, ∀ i ≤ k, ∀ p : ℕ, p.Prime → Q < p →
          p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

lemma dvd_centralBinom_of_high_digit {p q r : ℕ} (hp : p.Prime)
    (hd : p ≤ 2 * ((q / p ^ r) % p)) : p ∣ Nat.centralBinom q := by
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    have hmod_div : q % p ^ (r + 1) = p ^ r * ((q / p ^ r) % p) + q % p ^ r := by
      have h1 := Nat.div_add_mod q (p ^ (r + 1))
      have h2 := Nat.div_add_mod q (p ^ r)
      have h3 := Nat.div_add_mod (q / p ^ r) p
      have h4 : q / p ^ (r + 1) = (q / p ^ r) / p := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      have hmul : p ^ (r + 1) * (q / p ^ (r + 1)) + p ^ r * ((q / p ^ r) % p) =
          p ^ r * (q / p ^ r) := by
        rw [h4, pow_succ]
        calc p ^ r * p * (q / p ^ r / p) + p ^ r * (q / p ^ r % p)
            = p ^ r * (p * (q / p ^ r / p) + q / p ^ r % p) := by ring
          _ = p ^ r * (q / p ^ r) := by rw [h3]
      omega
    have hmul_le : p ^ (r + 1) ≤ 2 * (p ^ r * ((q / p ^ r) % p)) := by
      calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
        _ ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
        _ = 2 * (p ^ r * ((q / p ^ r) % p)) := by ring
    rw [hmod_div]
    exact hmul_le.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos q).ne', Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))]
  change 0 < _
  rw [Finset.card_pos]
  have hbound : r + 1 ≤ Nat.log p (q + q) := Nat.le_log_of_pow_le hp.one_lt
    (hcarry.trans (by have := Nat.mod_le q (p ^ (r + 1)); omega))
  refine ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  simpa only [two_mul] using hcarry

lemma M_gt_k_add_one {k B : ℕ} (hB : 2 * k + 2 ≤ B) :
    k + 1 < ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) := by
  have h2mem : 2 ∈ (Finset.Icc 1 B).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have hprod_pos : 0 < ∏ q ∈ ((Finset.Icc 1 B).filter Nat.Prime).erase 2, q ^ (k + 1) :=
    Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.pos _
  have hsplit := Finset.mul_prod_erase ((Finset.Icc 1 B).filter Nat.Prime) (fun q => q ^ (k + 1)) h2mem
  have h2pow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hmul : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * ∏ q ∈ ((Finset.Icc 1 B).filter Nat.Prime).erase 2, q ^ (k + 1) :=
    Nat.le_mul_of_pos_right _ hprod_pos
  rw [hsplit] at hmul
  omega

lemma prime_le_B_of_dvd_M {k B p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) :
    p ≤ B := by
  obtain ⟨q, hq, hpdvdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hq_mem := Finset.mem_filter.mp hq
  have hpdvd : p ∣ q := hp.dvd_of_dvd_pow hpdvdq
  rw [(Nat.prime_dvd_prime_iff_eq hp hq_mem.2).mp hpdvd]
  exact (Finset.mem_Icc.mp hq_mem.1).2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R6.H2 := by
  intro hmed hcore k
  obtain ⟨δ, hδ, B, Q, T₀, hB2k, hBQ, hB_lo, hG₀⟩ := hcore k
  let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hMgt : k + 1 < M := M_gt_k_add_one hB2k
  have hMp : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := fun p hp hd => prime_le_B_of_dvd_M hp hd
  obtain ⟨T₁, hT₁⟩ := hmed k B B Q M (δ / 4) (by positivity) (by omega) (by omega) le_rfl hBQ hMgt hMp
  let T_req := max (max T₀ T₁)
    (max (Nat.ceil (16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2) + 1)
         (Nat.ceil (4 * ((k + 1 : ℕ) : ℝ) / δ) + 1))
  have hT_pos : 0 < T_req := by omega
  have hB_pos : 0 < B := by omega
  obtain ⟨G₀, hG₀sub, hG₀card, hG₀prop⟩ := hG₀ T_req (by omega)
  obtain ⟨bad_med, hbad_card, hbad_prop⟩ := hT₁ T_req (by omega)
  let G : Finset ℕ := G₀ \ bad_med
  refine ⟨B, hB2k, T_req, G, Finset.sdiff_subset.trans hG₀sub, ?_, ?_⟩
  · have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    have hTr : (0 : ℝ) < (T_req : ℝ) := Nat.cast_pos.mpr hT_pos
    have hdiv_le : ((T_req / B : ℕ) : ℝ) ≤ (T_req : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hBr]
      exact_mod_cast Nat.div_mul_le_self T_req B
    have hterm1 : ((k + 1 : ℕ) : ℝ) * ((T_req / B : ℕ) : ℝ) < (δ / 4) * (T_req : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      have h2 : ((k + 1 : ℕ) : ℝ) * ((T_req : ℝ) / (B : ℝ)) < (δ / 4) * (T_req : ℝ) := by
        have hm := mul_lt_mul_of_pos_right hB_lo hTr
        rw [mul_div_assoc', div_lt_iff₀ hBr]
        have ha : (4 : ℝ) * (((k + 1 : ℕ) : ℝ) * (T_req : ℝ)) = 4 * ((k + 1 : ℕ) : ℝ) * (T_req : ℝ) := by ring
        have hb : (4 : ℝ) * ((δ / 4) * (T_req : ℝ) * (B : ℝ)) = δ * (B : ℝ) * (T_req : ℝ) := by ring
        have hc : (δ / 4) * (T_req : ℝ) * (B : ℝ) = 2 * ((δ / 8) * (T_req : ℝ) * (B : ℝ)) := by ring
        have hnn : (0 : ℝ) ≤ (δ / 8) * (T_req : ℝ) * (B : ℝ) := by positivity
        linarith
      exact lt_of_le_of_lt h1 h2
    have hT_lo : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) ≤ δ ^ 2 * (T_req : ℝ) := by
      have h1 : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2 ≤ (T_req : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil (16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2) ≤ T_req))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ δ ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hterm2 : ((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T_req) : ℕ) : ℝ) ≤ (δ / 4) * (T_req : ℝ) := by
      have hsq_nat : (Nat.sqrt (M * T_req)) ^ 2 ≤ M * T_req := by rw [sq]; exact Nat.sqrt_le _
      have hsq_r : ((Nat.sqrt (M * T_req) : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) * (T_req : ℝ) := by exact_mod_cast hsq_nat
      have hsq_le : (((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T_req) : ℕ) : ℝ)) ^ 2 ≤
          ((δ / 4) * (T_req : ℝ)) ^ 2 := by
        have h1 : (((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T_req) : ℕ) : ℝ)) ^ 2 =
            (((k + 1 : ℕ) : ℝ) ^ 2) * (((Nat.sqrt (M * T_req) : ℕ) : ℝ) ^ 2) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hsq_r (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2)
        have h3 := mul_le_mul_of_nonneg_right hT_lo hTr.le
        nlinarith
      have hnn : (0 : ℝ) ≤ (δ / 4) * (T_req : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (M * T_req)), hnn]
    have hterm3 : ((k + 1 : ℕ) : ℝ) ≤ (δ / 4) * (T_req : ℝ) := by
      have h1 : 4 * ((k + 1 : ℕ) : ℝ) / δ ≤ (T_req : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil (4 * ((k + 1 : ℕ) : ℝ) / δ) ≤ T_req))
      have hm := mul_le_mul_of_nonneg_left h1 hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hm
      linarith
    have hG_nat : G₀.card ≤ G.card + bad_med.card := by
      have hcs := Finset.card_sdiff_add_card_inter G₀ bad_med
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := G₀) (s₂ := bad_med))
      dsimp only [G]
      omega
    have hG_real : (G₀.card : ℝ) ≤ (G.card : ℝ) + (bad_med.card : ℝ) := by exact_mod_cast hG_nat
    have hlt_r : (((k + 1) * (T_req / B + Nat.sqrt (M * T_req) + 1) : ℕ) : ℝ) < (G.card : ℝ) := by
      have hexp : (((k + 1) * (T_req / B + Nat.sqrt (M * T_req) + 1) : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * ((T_req / B : ℕ) : ℝ) +
          ((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T_req) : ℕ) : ℝ) +
          ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      linarith
    exact_mod_cast hlt_r
  · intro t ht p hp hBp
    dsimp only
    intro i hik hdvd
    obtain ⟨htG₀, ht_not_bad⟩ := Finset.mem_sdiff.mp ht
    by_cases hpQ : Q < p
    · obtain ⟨r, hdig⟩ := hG₀prop t htG₀ i hik p hp hpQ hdvd
      exact dvd_centralBinom_of_high_digit hp hdig
    · have hp_le_Q : p ≤ Q := not_lt.mp hpQ
      have ht_lt_T : t < T_req := Finset.mem_range.mp (hG₀sub htG₀)
      obtain ⟨s, hs1, hdig⟩ := hbad_prop t ht_lt_T ht_not_bad p hp hBp hp_le_Q i hik hdvd
      have hpow : p * p ^ (s - 1) = p ^ s := by
        rw [← pow_succ', Nat.sub_add_cancel hs1]
      have hdig' : p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ (s - 1)) % p) := by
        rw [Nat.div_div_eq_div_mul, hpow]
        exact hdig
      exact dvd_centralBinom_of_high_digit hp hdig'

end OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1
