import OMAReductions.R_Erdos396_erdos_396_R6_H2_R2
import Mathlib

/-!
# Large-Prime Square Stripping, Intermediate Cutoff `Y`, and Cofactor-Digit Reduction (`R6.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos396_erdos_396_R6_H2_R2.H2` by combining three unconditional ingredients:

1. **`B`-smoothness of `M = (k + 1)! * primorial B` (`mod_smooth`)**:
   every prime `p ∣ M` satisfies `p ≤ B` (hence `p ≤ Q` for every `B ≤ Q`), enabling direct
   application of `OMA.R_Erdos396_erdos_396_R6.square_sieve` at threshold `Q`.
2. **Unconditional prime-square stripping (`square_sieve_absorb`)**:
   once `Q` and `T` are large enough relative to `k, M, δ₀`, the prime-square bad set
   `bad_sq` (`∃ i ≤ k, ∃ p > Q, p ^ 2 ∣ M * (t + 1) - 1 - i`) has size at most `(δ₀ / 4) * T`.
   Removing `bad_sq` guarantees `¬ p ^ 2 ∣ n - i` for every surviving `t ∈ G`, upgrading
   `p ^ 2 ≤ n - i` strictly to `p ^ 2 < n - i` and ensuring `((n - i) / p) % p ≠ 0`.
3. **Cofactor base-`p` digit reindexing (`div_pow_succ_eq_cofactor_div`)** and **intermediate
   cutoff `Q ≤ Y`**:
   excluding the small prefix `t < Y ^ 2` (which has density `≤ δ₀ / 8` for large `T`) guarantees
   `p * (p + 1) ≤ 2 * (n - i)` automatically for all `p ≤ Y`, decoupling:
   - `H1`: modular medium-prime digit sieve on `p ∈ (Q, Y]` (`|bad_med| ≤ (δ₀ / 8) * T` for
     sufficiently large `T`);
   - `H2`: large-prime (`p > Y`), prime-square-free (`¬ p ^ 2 ∣ n - i`) cofactor-digit core on
     `(n - i) / p`.
-/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R2_H2_R1

open Finset Nat

/-- Modular medium-prime digit-sieve bound on `p ∈ (Q, Y]`: for `B`-smooth `M > k + 1`,
`2 ≤ B ≤ Q ≤ Y`, `k < Q`, and any `η > 0`, for all sufficiently large `T ≥ T₁`, at most `η * T`
indices `t < T` have a prime `p ∈ (Q, Y]` dividing `n - i` (`i ≤ k`) with no base-`p` digit
`s ≥ 1` of `n - i` at least `⌈p / 2⌉`. -/
def H1 : Prop :=
  ∀ k B Q Y M : ℕ, ∀ η : ℝ, 0 < η → 2 ≤ B → 2 * k < B → B ≤ Q → Q ≤ Y → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ∃ bad_med : Finset ℕ, (bad_med.card : ℝ) ≤ η * (T : ℝ) ∧
        ∀ t < T, t ∉ bad_med → ∀ p : ℕ, p.Prime → Q < p → p ≤ Y →
          let n := M * (t + 1) - 1
          ∀ i ≤ k, p ∣ n - i →
            ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p)

/-- Prime-square-free large-prime (`p > Y`) cofactor-digit core: for every `d, A`, provides
cutoffs `Q ≤ Y` and arbitrarily large scales `T` with a positive-density set `G₀ ⊆ range T`
whose prime-square-free elements satisfy the cofactor digit test for all primes `p > Y`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k < B ∧
    let M := (k + 1).factorial * primorial B
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ d A Q₀ : ℕ, ∃ Q Y : ℕ, B ≤ Q ∧ A ≤ Q ∧ Q₀ ≤ Q ∧ Q ≤ Y ∧
      ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧ Q ^ (2 * d + 1) ≤ T ∧
        ∃ G₀ : Finset ℕ, G₀ ⊆ range T ∧ δ₀ * (T : ℝ) ≤ (G₀.card : ℝ) ∧
          ∀ t ∈ G₀, ∀ p : ℕ, p.Prime → Y < p →
            let n := M * (t + 1) - 1
            ∀ i ≤ k, p ∣ n - i → ¬ p ^ 2 ∣ n - i →
              p * (p + 1) ≤ 2 * (n - i) ∧
              (p ^ 2 < n - i →
                (∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2))) →
                ∃ r : ℕ, p ≤ 2 * ((((n - i) / p) / p ^ r) % p))

lemma mod_smooth {k B : ℕ} (h2k : 2 * k < B) :
    ∀ p : ℕ, p.Prime → p ∣ (k + 1).factorial * primorial B → p ≤ B := by
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with hfac | hprim
  · have hle : p ≤ k + 1 := (hp.dvd_factorial).mp hfac
    omega
  · unfold primorial at hprim
    obtain ⟨q, hq_mem, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprim
    obtain ⟨hq_lt, hq_pr⟩ := Finset.mem_filter.mp hq_mem
    have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_lt)
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    omega

lemma div_pow_succ_eq_cofactor_div (a p r : ℕ) :
    a / p ^ (r + 1) = (a / p) / p ^ r := by
  rw [pow_succ', Nat.div_div_eq_div_mul]

lemma square_sieve_real_bound {k Q M T : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hQ : (16 * (k + 1) : ℝ) / δ₀ ≤ (Q : ℝ))
    (hT1 : (256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ)) / δ₀ ^ 2 ≤ (T : ℝ))
    (hT2 : (16 * (k + 1) : ℝ) / δ₀ ≤ (T : ℝ)) :
    (((k + 1) * (T / Q + Nat.sqrt (M * T) + 1) : ℕ) : ℝ) ≤ (δ₀ / 4) * (T : ℝ) := by
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le (by positivity) hQ
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT2
  have hdiv_le : ((T / Q : ℕ) : ℝ) ≤ (T : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]
    have : (T / Q) * Q ≤ T := Nat.div_mul_le_self T Q
    exact_mod_cast this
  have h1 : (k + 1 : ℝ) * ((T / Q : ℕ) : ℝ) ≤ (δ₀ / 16) * (T : ℝ) := by
    have hQ_mul : 16 * (k + 1 : ℝ) ≤ δ₀ * (Q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hQ hδ₀.le
      rwa [mul_div_cancel₀ _ hδ₀.ne'] at this
    calc (k + 1 : ℝ) * ((T / Q : ℕ) : ℝ)
        ≤ (k + 1 : ℝ) * ((T : ℝ) / (Q : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le hk1_pos.le
      _ ≤ (δ₀ / 16) * (T : ℝ) := by
            rw [mul_div_assoc', div_le_iff₀ hQ_pos]
            nlinarith
  have hsqrt_sq : ((Nat.sqrt (M * T) : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) * (T : ℝ) := by
    have : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
    have hcast : ((Nat.sqrt (M * T) * Nat.sqrt (M * T) : ℕ) : ℝ) ≤ ((M * T : ℕ) : ℝ) :=
      Nat.cast_le.mpr this
    simpa [sq] using hcast
  have h2 : (k + 1 : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ) ≤ (δ₀ / 16) * (T : ℝ) := by
    have hsq : ((k + 1 : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2 ≤ ((δ₀ / 16) * (T : ℝ)) ^ 2 := by
      have hT_mul : 256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ) ≤ δ₀ ^ 2 * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ δ₀ ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have h1' : ((k + 1 : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2 ≤
          ((k + 1 : ℝ) ^ 2) * ((M : ℝ) * (T : ℝ)) := by
        calc ((k + 1 : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2
            = (k + 1 : ℝ) ^ 2 * ((Nat.sqrt (M * T) : ℕ) : ℝ) ^ 2 := by ring
          _ ≤ (k + 1 : ℝ) ^ 2 * ((M : ℝ) * (T : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_sq (by positivity)
      nlinarith
    nlinarith [sq_nonneg ((δ₀ / 16) * (T : ℝ) - (k + 1 : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)),
      mul_nonneg hk1_pos.le (Nat.cast_nonneg (Nat.sqrt (M * T))),
      mul_nonneg (by positivity : (0 : ℝ) ≤ δ₀ / 16) hT_pos.le]
  have h3 : (k + 1 : ℝ) ≤ (δ₀ / 16) * (T : ℝ) := by
    have := mul_le_mul_of_nonneg_left hT2 hδ₀.le
    rw [mul_div_cancel₀ _ hδ₀.ne'] at this
    linarith
  push_cast
  linarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R2.H2 := by
  classical
  intro hmed hcore k
  obtain ⟨B, hB2, h2k, δ₀, hδ₀, hQcore⟩ := hcore k
  set M := (k + 1).factorial * primorial B
  have hsmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := mod_smooth h2k
  have hprim2 : 2 ≤ primorial B := by simpa using primorial_mono hB2
  have hM_gt : k + 1 < M := by
    have h := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hprim2
    dsimp [M]; omega
  refine ⟨B, hB2, h2k, δ₀ / 2, by positivity, fun d A => ?_⟩
  let Q₀ : ℕ := Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) + 1
  obtain ⟨Q, Y, hBQ, hAQ, hQ0Q, hQY, hTcore⟩ := hQcore d A Q₀
  obtain ⟨T₁, hmed_T⟩ := hmed k B Q Y M (δ₀ / 8) (by positivity) hB2 h2k hBQ hQY hM_gt hsmooth
  let T_sq : ℕ := Nat.ceil ((256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ)) / δ₀ ^ 2) + 1
  let T_lin : ℕ := Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) + 1
  let T_pref : ℕ := Nat.ceil ((8 * (Y ^ 2 : ℝ)) / δ₀) + 1
  let T₀ : ℕ := max (max (max T₁ (M * A ^ 2 + A + 2)) (max T_sq T_lin)) T_pref
  obtain ⟨T, hTge, hQdT, G₀, hG₀sub, hG₀card, hG₀good⟩ := hTcore T₀
  have hT_ge_T1 : T₁ ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hTge
  have hT_ge_MA : M * A ^ 2 + A + 2 ≤ T := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hTge
  have hT_ge_sq : T_sq ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hTge
  have hT_ge_lin : T_lin ≤ T := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hTge
  have hT_ge_pref : T_pref ≤ T := le_trans (le_max_right _ _) hTge
  obtain ⟨bad_sq, hbad_sq_card, hbad_sq_mem⟩ :=
    OMA.R_Erdos396_erdos_396_R6.square_sieve (M := M) (T := T) (B := Q) (k := k)
      (by omega) hM_gt (fun p hp hd => (hsmooth p hp hd).trans hBQ)
  obtain ⟨bad_med, hbad_med_card, hbad_med_good⟩ := hmed_T T hT_ge_T1
  let bad_pref : Finset ℕ := Finset.range (Y ^ 2)
  let G : Finset ℕ := G₀ \ (bad_sq ∪ bad_med ∪ bad_pref)
  refine ⟨Q, T, hBQ, hAQ, hT_ge_MA, hQdT, G, (Finset.sdiff_subset).trans hG₀sub, ?_, ?_⟩
  · have hQ_real : (16 * (k + 1) : ℝ) / δ₀ ≤ (Q : ℝ) := by
      have h1 : (16 * (k + 1) : ℝ) / δ₀ ≤ (Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by dsimp [Q₀] at hQ0Q; omega : Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) ≤ Q)
      exact h1.trans h2
    have hTsq_real : (256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ)) / δ₀ ^ 2 ≤ (T : ℝ) := by
      have h1 := Nat.le_ceil ((256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ)) / δ₀ ^ 2)
      have h2 : (Nat.ceil ((256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ)) / δ₀ ^ 2) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (by dsimp [T_sq] at hT_ge_sq; omega :
          Nat.ceil ((256 * ((k + 1 : ℝ) ^ 2) * (M : ℝ)) / δ₀ ^ 2) ≤ T)
      exact h1.trans h2
    have hTlin_real : (16 * (k + 1) : ℝ) / δ₀ ≤ (T : ℝ) := by
      have h1 := Nat.le_ceil ((16 * (k + 1) : ℝ) / δ₀)
      have h2 : (Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (by dsimp [T_lin] at hT_ge_lin; omega :
          Nat.ceil ((16 * (k + 1) : ℝ) / δ₀) ≤ T)
      exact h1.trans h2
    have hsq_bound : (bad_sq.card : ℝ) ≤ (δ₀ / 4) * (T : ℝ) :=
      (Nat.cast_le.mpr hbad_sq_card).trans (square_sieve_real_bound hδ₀ hQ_real hTsq_real hTlin_real)
    have hpref_bound : (bad_pref.card : ℝ) ≤ (δ₀ / 8) * (T : ℝ) := by
      have h1 := Nat.le_ceil ((8 * (Y ^ 2 : ℝ)) / δ₀)
      have h2 : (Nat.ceil ((8 * (Y ^ 2 : ℝ)) / δ₀) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (by dsimp [T_pref] at hT_ge_pref; omega :
          Nat.ceil ((8 * (Y ^ 2 : ℝ)) / δ₀) ≤ T)
      have h3 : 8 * (Y ^ 2 : ℝ) ≤ δ₀ * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left (h1.trans h2) hδ₀.le
        rwa [mul_div_cancel₀ _ hδ₀.ne'] at this
      have hcard_pref : (bad_pref.card : ℝ) = (Y ^ 2 : ℝ) := by
        dsimp [bad_pref]; rw [Finset.card_range]; push_cast; rfl
      linarith
    have hcard_sdiff : G₀.card ≤ G.card + (bad_sq ∪ bad_med ∪ bad_pref).card := by
      have hsub : G₀ ⊆ G ∪ (bad_sq ∪ bad_med ∪ bad_pref) := by
        intro x hx
        by_cases h : x ∈ bad_sq ∪ bad_med ∪ bad_pref
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hunion_le : (bad_sq ∪ bad_med ∪ bad_pref).card ≤ bad_sq.card + bad_med.card + bad_pref.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hnat_le : G₀.card ≤ G.card + bad_sq.card + bad_med.card + bad_pref.card := by omega
    have hreal_le : (G₀.card : ℝ) ≤ (G.card : ℝ) + (bad_sq.card : ℝ) + (bad_med.card : ℝ) + (bad_pref.card : ℝ) := by
      exact_mod_cast hnat_le
    linarith
  · intro t ht p hp hQp
    obtain ⟨htG₀, ht_not_bad⟩ := Finset.mem_sdiff.mp ht
    have htT : t < T := Finset.mem_range.mp (hG₀sub htG₀)
    have hnot_sq : t ∉ bad_sq := fun h => ht_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnot_med : t ∉ bad_med := fun h => ht_not_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnot_pref : t ∉ bad_pref := fun h => ht_not_bad (Finset.mem_union_right _ h)
    have ht_ge_Y2 : Y ^ 2 ≤ t := by
      by_contra hlt
      exact hnot_pref (Finset.mem_range.mpr (by omega))
    dsimp only
    set n := M * (t + 1) - 1
    intro i hik hdvd
    have hnot_p2 : ¬ p ^ 2 ∣ n - i := fun hsq => hnot_sq (hbad_sq_mem t htT i hik p hp hQp hsq)
    by_cases hpY : p ≤ Y
    · have hM_ge2 : 2 ≤ M := by omega
      have hlow : p * (p + 1) ≤ 2 * (n - i) := by
        have hY2_le : Y ^ 2 ≤ t := ht_ge_Y2
        have hM_mul : M * Y ^ 2 + M ≤ M * (t + 1) := by nlinarith
        have hY2_mul : Y ^ 2 ≤ M * Y ^ 2 := by nlinarith
        have hp2_le : p * (p + 1) ≤ 2 * Y ^ 2 := by nlinarith
        have hni_ge : Y ^ 2 ≤ n - i := by dsimp [n]; omega
        omega
      refine ⟨hlow, fun _ _ => hbad_med_good t htT hnot_med p hp hQp hpY i hik hdvd⟩
    · have hYp : Y < p := by omega
      obtain ⟨hlow, hhigh⟩ := hG₀good t htG₀ p hp hYp i hik hdvd hnot_p2
      refine ⟨hlow, fun hp2le hnoshell => ?_⟩
      have hp2lt : p ^ 2 < n - i := lt_of_le_of_ne hp2le (fun heq => hnot_p2 (heq ▸ dvd_rfl))
      obtain ⟨r, hr⟩ := hhigh hp2lt hnoshell
      refine ⟨r + 1, by omega, ?_⟩
      rwa [div_pow_succ_eq_cofactor_div]

end OMA.R_Erdos396_erdos_396_R6_H2_R2_H2_R1
