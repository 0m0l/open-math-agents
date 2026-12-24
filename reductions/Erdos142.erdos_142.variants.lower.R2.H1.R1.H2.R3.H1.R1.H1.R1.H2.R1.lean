import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# Gowers U^3 derivative-spectrum reduction for integer 4-AP-free bounds at prime scales

Target: `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R1.H1.R1.H2`, asking for
`∃ C > 0, ∀ᶠ p in atTop, p.Prime → (r 4 p : ℝ) ≤ C * p / (log p * (log log p) ^ 3)`.

We reduce this integer 4-AP-free extremal bound at prime scales `p` to three self-contained
components on a Bertrand prime `q` (`2 * p < q ≤ 4 * p`) via wraparound-free cyclic embedding:
1. `H1`: Gowers `U^3` generalized von Neumann lower bound for 4-AP-free subsets `E ⊆ ZMod q`.
2. `H2`: Parseval derivative-spectrum Fourier upper bound controlling the `U^3` sum of any
   1-bounded function on `ZMod q` by squared Fourier coefficients of multiplicative derivatives.
3. `H3`: Super-polylogarithmic 4-AP existence (`|E| > q * exp(-c * (log log q) ^ A)` with `A > 1`)
   from large derivative-spectrum Fourier correlation on `ZMod q`.

In `main`, we combine `H1`, `H2`, `H3` with super-polylogarithmic density dominance to establish
`|E| ≤ q * exp(-c * (log log q) ^ A)` on `ZMod q`, embed a 4-AP-free extremizer `S ⊆ [1, p]` of
size `r 4 p` into `ZMod q` without wraparound for a Bertrand prime `2 * p < q ≤ 4 * p`, and prove
the asymptotic domination `4 * p * exp(-c * (log log p) ^ A) ≤ 4 * p / (log p * (log log p) ^ 3)`
for `A > 1`.
-/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1_H2_R1

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Gowers `U^3` generalized von Neumann lower bound for 4-AP-free subsets of `ZMod q`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (q : ℝ) →
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Parseval derivative-spectrum Fourier upper bound for the Gowers `U^3` sum on `ZMod q`. -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q,
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Super-polylogarithmic 4-AP existence from derivative-spectrum Fourier correlation on `ZMod q`. -/
def H3 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q,
        (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

lemma balanced_abs_le_one {q : ℕ} [Fact q.Prime] (E : Finset (ZMod q)) (x : ZMod q) :
    |(if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (q : ℝ)| ≤ 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hα0 : 0 ≤ (E.card : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_pos.le
  have hα1 : (E.card : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      2 < (q : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A)) ^ m * (q : ℝ) := by
  have hlog_top : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun q : ℕ => Real.log (Real.log (q : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]
    exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with q ht hq16
  have hq_gt2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (show 2 < q by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  refine ⟨hq_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (q : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t :=
    le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogq_eq : Real.exp t = Real.log (q : ℝ) := Real.exp_log hlogq_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (q : ℝ) := by linarith
  have hexp_le_q : Real.exp (K * t ^ A + Real.log 2) ≤ (q : ℝ) :=
    (Real.le_log_iff_exp_le hq_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_q
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_q (pow_nonneg (Real.exp_pos _).le m)

lemma cyclic_quasi_four (hvn : H1) (hpars : H2) (hinv : H3) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
      ∀ E : Finset (ZMod q),
        (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
        (E.card : ℝ) ≤ (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) := by
  obtain ⟨A, c, hA1, hc, hQ⟩ := hinv
  refine ⟨A, c, hA1, hc, ?_⟩
  filter_upwards [hQ, exp_superpolylog_dense hA1 hc 3] with q hq_inv ⟨hq2, hdens⟩ hq_prime E hfree
  have : Fact q.Prime := ⟨hq_prime⟩
  by_contra! hgt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set α : ℝ := (E.card : ℝ) / (q : ℝ)
  have hα_gt : Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < α := by
    dsimp only [α]
    rw [lt_div_iff₀ hq_pos, mul_comm]
    exact hgt
  have hα3 : Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) ^ 3 ≤ α ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
  have hdense : 2 ≤ α ^ 3 * (q : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα3 hq_pos.le)
  have hu3 := hvn q E hfree hdense
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  obtain ⟨ξ, hξ⟩ := hpars q f (balanced_abs_le_one E)
  have hmul : (q : ℝ) * ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤
      (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    have hpow : (q : ℝ) * ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) = (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
    rw [hpow]
    exact hu3.trans hξ
  exact hfree (hq_inv E hgt ⟨ξ, le_of_mul_le_mul_left hmul hq_pos⟩)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1.H2 := by
  intro hvn hpars hinv
  obtain ⟨A, c, hA1, hc, hQ⟩ := cyclic_quasi_four hvn hpars hinv
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hQ
  set η : ℝ := A - 1 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  refine ⟨4, by norm_num, ?_⟩
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hloglog_top
  filter_upwards [eventually_ge_atTop (max Q₀ 16),
    hlog_top.eventually_ge_atTop 3,
    hloglog_top.eventually_ge_atTop 1,
    hpow_top.eventually_ge_atTop (4 / c)] with p hpQ hlog3 hll1 hpow hp_prime
  have hp16 : 16 ≤ p := (le_max_right _ _).trans hpQ
  have hpQ₀ : Q₀ ≤ p := (le_max_left _ _).trans hpQ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  obtain ⟨S, hSsub, hSfree_set, hScard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (show 1 < 4 by decide) p
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (show 1 < 4 by decide) hSfree_set
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * p) (by omega)
  have hq_ge : Q₀ ≤ q := by omega
  obtain ⟨E, hEcard, hEfree⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1.cyclic_embed_no_wrap
      (show 2 ≤ 4 by decide) hq_prime hq_gt hSsub hSfree
  have hEb := hQ₀ q hq_ge hq_prime E hEfree
  have hEcard' : (E.card : ℝ) = (r 4 p : ℝ) := by exact_mod_cast hEcard.trans hScard
  rw [hEcard'] at hEb
  have hpq : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show p ≤ q by omega)
  have hq4p : (q : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast (show q ≤ 4 * p by omega)
  have hlog_le : Real.log (p : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hp_pos hpq
  have hll_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log hlogp_pos hlog_le
  set t : ℝ := Real.log (Real.log (p : ℝ)) with htdef
  have ht_pos : 0 < t := by linarith
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have hpow_le : t ^ A ≤ Real.log (Real.log (q : ℝ)) ^ A :=
    Real.rpow_le_rpow ht_pos.le hll_le (by linarith)
  have hexp_le : Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) ≤ Real.exp (-c * t ^ A) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsplit : t ^ A = t * t ^ η := by
    have hAeq : A = 1 + η := by rw [hηdef]; ring
    rw [hAeq, Real.rpow_add ht_pos, Real.rpow_one]
  have h4c : 4 ≤ c * t ^ η := by
    have := (div_le_iff₀ hc).mp hpow
    linarith
  have hcA : 4 * t ≤ c * t ^ A := by
    rw [hsplit]
    nlinarith
  have hlogt_le : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hlog_prod : Real.log (Real.log (p : ℝ) * t ^ 3) ≤ c * t ^ A := by
    have ht_eq : Real.log (Real.log (p : ℝ)) = t := htdef.symm
    rw [Real.log_mul hlogp_pos.ne' ht3_pos.ne', Real.log_pow]
    push_cast
    linarith [ht_eq, hlogt_le, hcA]
  have hden_pos : 0 < Real.log (p : ℝ) * t ^ 3 := mul_pos hlogp_pos ht3_pos
  have hden_le_exp : Real.log (p : ℝ) * t ^ 3 ≤ Real.exp (c * t ^ A) :=
    (Real.log_le_iff_le_exp hden_pos).mp hlog_prod
  have hexp_pos : 0 < Real.exp (c * t ^ A) := Real.exp_pos _
  have hexp_inv_le : Real.exp (-c * t ^ A) ≤ 1 / (Real.log (p : ℝ) * t ^ 3) := by
    have hneg : -c * t ^ A = -(c * t ^ A) := by ring
    rw [hneg, Real.exp_neg, le_div_iff₀ hden_pos]
    calc (Real.exp (c * t ^ A))⁻¹ * (Real.log (p : ℝ) * t ^ 3)
        ≤ (Real.exp (c * t ^ A))⁻¹ * Real.exp (c * t ^ A) :=
          mul_le_mul_of_nonneg_left hden_le_exp (inv_pos.mpr hexp_pos).le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  calc (r 4 p : ℝ)
      ≤ (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) := hEb
    _ ≤ (4 * (p : ℝ)) * Real.exp (-c * t ^ A) :=
        mul_le_mul hq4p hexp_le (Real.exp_pos _).le (by positivity)
    _ ≤ (4 * (p : ℝ)) * (1 / (Real.log (p : ℝ) * t ^ 3)) :=
        mul_le_mul_of_nonneg_left hexp_inv_le (by positivity)
    _ = 4 * (p : ℝ) / (Real.log (p : ℝ) * t ^ 3) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1_H2_R1
