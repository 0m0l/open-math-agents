import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Iterating the sub-progression density increment bounds the extremal size
of a four-term-progression-free subset of an integer interval. -/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Erdos142 Real

/-- Pullback along a progression preserves freeness, and a density gain pays for
the loss of length through the concave power potential. -/
def H1 : Prop :=
  (∀ (a d M : ℕ) (S : Finset ℕ), 0 < d →
    (S : Set ℕ).IsAPOfLengthFree 4 →
    (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4) ∧
  (∀ (α ν c₁ L u p : ℝ), 0 ≤ α → α < ν → ν < 1 → 0 < c₁ → 0 < L →
    1 ≤ u → u ≤ p → u + c₁ * p ^ ν ≤ p →
    L * p ^ α ≤ (L / ((1 - ν + α) * c₁)) * (p ^ (1 - ν + α) - u ^ (1 - ν + α)))

/-- A single density increment on a shorter progression with controlled length loss. -/
def H2 : Prop :=
  ∃ (α ν c₀ L R₀ : ℝ), 0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c₀ ∧ 0 < L ∧ 2 ≤ R₀ ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (S : Set ℕ).IsAPOfLengthFree 4 →
      let p := Real.log (4 * (N : ℝ) / (S.card : ℝ))
      L * p ^ α + R₀ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (a d M : ℕ), 0 < d ∧ 16 ≤ M ∧ M < N ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * d ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ S)
        let u := Real.log (4 * (M : ℝ) / (U.card : ℝ))
        0 < U.card ∧ u + c₀ * p ^ ν ≤ p ∧
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

lemma log_density_ge_one {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hs : 0 < S.card) :
    1 ≤ log (4 * (N : ℝ) / S.card) := by
  have hcard : S.card ≤ N := by simpa using Finset.card_le_card hS
  have hs' : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hfour : (4 : ℝ) ≤ 4 * N / S.card :=
    (le_div_iff₀ hs').mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num))
  calc
    1 = log (exp 1) := (log_exp _).symm
    _ ≤ log 4 := log_le_log (exp_pos _) (exp_one_lt_three.le.trans (by norm_num))
    _ ≤ _ := log_le_log (by norm_num) hfour

private lemma extremizer (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧ S.card = r 4 N := by
  let T := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree 4)}
  have hne : T.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    apply (R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1.apFree_iff (by decide : 1 < 4)).mpr
    rintro ⟨a, d, _, h⟩
    simpa using h 0 (by decide)
  have hb : BddAbove T := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨hPull, hConcave⟩ ⟨α, ν, c₀, L, R₀, hα, hαν, hν, hc₀, hL, hR₀, hStep⟩
  let β := 1 - ν + α
  let η := (ν - α) / β
  let c₁ := min c₀ (1 / 2)
  let K := L / (β * c₁)
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hαβ : α ≤ β := by dsimp [β]; linarith
  have hη : 0 < η := div_pos (sub_pos.mpr hαν) hβ
  have hexp : β * (1 + η) = 1 := by
    dsimp [η]
    field_simp
    dsimp [β]
    ring
  have hc₁ : 0 < c₁ := lt_min hc₀ (by norm_num)
  have hsmall : β * c₁ < 1 := calc
    β * c₁ ≤ β * (1 / 2) := mul_le_mul_of_nonneg_left (min_le_right ..) hβ.le
    _ < 1 := by linarith
  have hK : 0 < K := div_pos hL (mul_pos hβ hc₁)
  have hLK : L < K := (lt_div_iff₀ (mul_pos hβ hc₁)).mpr (by nlinarith [mul_pos hL (sub_pos.mpr hsmall)])
  have descent (N : ℕ) : ∀ (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      0 < S.card → (S : Set ℕ).IsAPOfLengthFree 4 →
      ¬ K * (log (4 * (N : ℝ) / S.card)) ^ β + R₀ ≤ log (log N) := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro S hN hS hs hfree hbad
      let p := log (4 * (N : ℝ) / S.card)
      have hp : 1 ≤ p := log_density_ge_one hS hs
      have hp0 : 0 ≤ p := zero_le_one.trans hp
      have hpay : L * p ^ α ≤ K * p ^ β :=
        mul_le_mul hLK.le (rpow_le_rpow_of_exponent_le hp hαβ) (rpow_nonneg hp0 _) hK.le
      obtain ⟨a, d, M, hd, hM, hMN, _, huCard, hGain, hLoss⟩ :=
        hStep N S hN hS hs hfree ((add_le_add hpay (le_refl R₀)).trans hbad)
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ S)
      let u := log (4 * (M : ℝ) / U.card)
      have hU : U ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
      have hu : 1 ≤ u := log_density_ge_one hU huCard
      change u + c₀ * p ^ ν ≤ p at hGain
      change log (log (N : ℝ)) - log (log (M : ℝ)) ≤ L * p ^ α at hLoss
      have hgain' : u + c₁ * p ^ ν ≤ p :=
        (add_le_add (le_refl u) (mul_le_mul_of_nonneg_right (min_le_left c₀ (1 / 2))
          (rpow_nonneg hp0 ν))).trans hGain
      have hup : u ≤ p := (le_add_of_nonneg_right (mul_nonneg hc₁.le (rpow_nonneg hp0 ν))).trans hgain'
      have hpot : L * p ^ α ≤ K * (p ^ β - u ^ β) :=
        hConcave α ν c₁ L u p hα hαν hν hc₁ hL hu hup hgain'
      change K * p ^ β + R₀ ≤ log (log (N : ℝ)) at hbad
      apply ih M hMN U hM hU huCard (hPull a d M S hd hfree)
      change K * u ^ β + R₀ ≤ log (log (M : ℝ))
      linarith only [hbad, hLoss, hpot]

  let c := (1 / (2 * K)) ^ (1 + η)
  have hc : 0 < c := rpow_pos_of_pos (by positivity) _
  obtain ⟨n, hn⟩ := exists_nat_ge (exp (exp (2 * R₀)))
  let N₀ := max 16 n
  have h16 : 16 ≤ N₀ := le_max_left _ _
  let F (m : ℕ) := exp (c * (log (log (m : ℝ))) ^ (1 + η))
  have hI : (Finset.Icc 3 N₀).Nonempty := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let C := max 4 ((Finset.Icc 3 N₀).sup' hI F)
  have h4C : 4 ≤ C := le_max_left _ _
  refine ⟨C, c, η, by linarith, hc, hη, ?_⟩
  intro N hN
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer N
  rw [← hcard, neg_mul, exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (exp_pos _)).mpr
  change (S.card : ℝ) * F N ≤ C * N
  have hcardN : S.card ≤ N := by simpa using Finset.card_le_card hS
  by_cases hlarge : N₀ ≤ N
  · by_cases hs : S.card = 0
    · rw [hs, Nat.cast_zero, zero_mul]
      positivity
    have hspos : 0 < S.card := Nat.pos_of_ne_zero hs
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hthreshold : exp (exp (2 * R₀)) ≤ (N : ℝ) :=
      hn.trans (by exact_mod_cast (le_max_right 16 n).trans hlarge)
    have hlog := log_le_log (exp_pos _) hthreshold
    rw [log_exp] at hlog
    have hloglog := log_le_log (exp_pos _) hlog
    rw [log_exp] at hloglog
    let t := log (log (N : ℝ))
    let p := log (4 * (N : ℝ) / S.card)
    change 2 * R₀ ≤ t at hloglog
    have ht : 0 ≤ t := by linarith
    have hp : 0 ≤ p := zero_le_one.trans (log_density_ge_one hS hspos)
    have hbound : t < K * p ^ β + R₀ :=
      lt_of_not_ge (descent N S (h16.trans hlarge) hS hspos hfree)
    have hpow : t / (2 * K) ≤ p ^ β := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hfinal : c * t ^ (1 + η) ≤ p := calc
      c * t ^ (1 + η) = ((1 / (2 * K)) * t) ^ (1 + η) :=
        (mul_rpow (by positivity) ht).symm
      _ = (t / (2 * K)) ^ (1 + η) := by rw [one_div, div_eq_mul_inv, mul_comm]
      _ ≤ (p ^ β) ^ (1 + η) := rpow_le_rpow (by positivity) hpow (by linarith)
      _ = p := by rw [← rpow_mul hp, hexp, rpow_one]
    have hF : F N ≤ 4 * N / S.card := by
      have hx := exp_le_exp.mpr hfinal
      simpa [F, t, p, exp_log (by positivity : (0 : ℝ) < 4 * N / S.card)] using hx
    calc
      (S.card : ℝ) * F N ≤ 4 * N := by
        rw [mul_comm]
        exact (le_div_iff₀ (by exact_mod_cast hspos)).mp hF
      _ ≤ C * N := mul_le_mul_of_nonneg_right h4C (Nat.cast_nonneg _)
  · have hmem : N ∈ Finset.Icc 3 N₀ := Finset.mem_Icc.mpr ⟨hN, by omega⟩
    have hFC : F N ≤ C := (Finset.le_sup' F hmem).trans (le_max_right _ _)
    calc
      (S.card : ℝ) * F N ≤ (N : ℝ) * C :=
        mul_le_mul (by exact_mod_cast hcardN) hFC (exp_pos _).le (Nat.cast_nonneg _)
      _ = C * N := mul_comm _ _

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1
