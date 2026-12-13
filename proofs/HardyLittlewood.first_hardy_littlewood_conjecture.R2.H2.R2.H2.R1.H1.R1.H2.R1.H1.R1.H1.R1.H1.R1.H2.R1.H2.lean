import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @longvvy

/-!
# Elementary divisor-log AP remainder O(1) bound for the Type Ia average

For fixed `W > 0`, `c`, and `r : ZMod W`, and each `d ≤ U = ⌊N^{1/4}⌋ + 1` coprime to `W`:
1. The numbers `n ∈ (0, N]` with `n ≡ r (mod W)`, `U < n + c`, and `d ∣ n + c` correspond
   bijectively to an arithmetic progression `m = m₀ + k * W` (`0 ≤ m₀ < W`), differing from
   `1 ≤ k ≤ K := ⌊N / (W * d)⌋` in at most `U / (W * d) + c + 3` indices.
2. Comparing `∑_{k=1}^K log(m₀ + k * W)` to `K * log(K * W) - K` and then to
   `(N / (W * d)) * log((N + 2) / d) - N / (W * d)` using only `Real.log_le_sub_one_of_pos`
   gives a pointwise error `≤ (U + c + 6) * log(N + c + W + 2) + 3` per divisor `d`.
3. Summing over `d ≤ U` coprime to `W` separates out `-(N / W) * ∑_{d ≤ U, (d, W) = 1} μ(d) / d`,
   which is `O_W(N)` by the elementary Möbius-inversion identity `∑_{d ≤ x} μ(d) ⌊x / d⌋ = 1`
   and strong induction on prime factors of `W`, while the remaining error sum is
   `O_W(U^2 * log N) = O_W(N^{3/4}) = o(N)`.
-/

namespace OMA.HLTypeIaRemainder

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

noncomputable section

/- ### Part 1: Elementary bound on `∑_{d ≤ x, (d, W) = 1} μ(d) / d` -/

private def muRecipSum (W x : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 x).filter (fun d => Nat.Coprime d W), (μ d : ℝ) / (d : ℝ)

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma card_filter_dvd_Icc (x d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = x / d := by
  have hbij : ((Finset.Icc 1 x).filter (fun n => d ∣ n)) =
      (Finset.Icc 1 (x / d)).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hnx)
    · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · exact (Nat.le_div_iff_mul_le (by omega)).mp hkx |> fun h => by simpa [mul_comm] using h
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_moebius_mul_div (x : ℕ) (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 x, (μ d : ℤ) * ((x / d : ℕ) : ℤ) = 1 := by
  have h1 : ∑ d ∈ Finset.Icc 1 x, (μ d : ℤ) * ((x / d : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 x, ∑ _n ∈ (Finset.Icc 1 x).filter (fun n => d ∣ n), (μ d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_dvd_Icc x d hd1, mul_comm]
  rw [h1]
  have h2 : (∑ d ∈ Finset.Icc 1 x, ∑ _n ∈ (Finset.Icc 1 x).filter (fun n => d ∣ n), (μ d : ℤ)) =
      ∑ n ∈ Finset.Icc 1 x, ∑ d ∈ (Finset.Icc 1 x).filter (fun d => d ∣ n), (μ d : ℤ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [h2]
  have h3 : ∀ n ∈ Finset.Icc 1 x,
      (∑ d ∈ (Finset.Icc 1 x).filter (fun d => d ∣ n), (μ d : ℤ)) =
      if n = 1 then 1 else 0 := by
    intro n hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    have hfilt : (Finset.Icc 1 x).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, hn0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
          (Nat.le_of_dvd (by omega) hd).trans hnx⟩, hd⟩
    rw [hfilt]
    have hmz := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
    rw [← hmz]
    have hanti : ∑ x ∈ n.divisorsAntidiagonal,
        μ x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) x.2 =
        ∑ x ∈ n.divisorsAntidiagonal, μ x.1 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : p.2 ≠ 0 := by
        intro h0
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [h0, mul_zero] at hmul
        omega
      simp [ArithmeticFunction.zeta_apply, hp2]
    rw [hanti, Nat.sum_divisorsAntidiagonal (f := fun d _ => μ d)]
  rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq']
  simp [Finset.mem_Icc, hx]

private lemma abs_muRecipSum_one_le (x : ℕ) : |muRecipSum 1 x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp [muRecipSum]
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hsum_eq : ∑ d ∈ Finset.Icc 1 x, (μ d : ℝ) * ((x / d : ℕ) : ℝ) = 1 := by
    have h := congrArg (Int.cast (R := ℝ)) (sum_moebius_mul_div x hx1)
    push_cast at h
    exact h
  have hmu1 : muRecipSum 1 x = ∑ d ∈ Finset.Icc 1 x, (μ d : ℝ) / (d : ℝ) := by
    simp [muRecipSum]
  have hdiff : (x : ℝ) * muRecipSum 1 x - 1 =
      ∑ d ∈ Finset.Icc 1 x, (μ d : ℝ) * (((x % d : ℕ) : ℝ) / (d : ℝ)) := by
    rw [hmu1, Finset.mul_sum, ← hsum_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdivmod : (x : ℝ) = (d : ℝ) * ((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod x d).symm
    field_simp [hdpos.ne']
    rw [hdivmod]
    ring
  have hdiff_bound : |(x : ℝ) * muRecipSum 1 x - 1| ≤ (x : ℝ) - 1 := by
    rw [hdiff]
    have hsplit : ∑ d ∈ Finset.Icc 1 x, (μ d : ℝ) * (((x % d : ℕ) : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 2 x, (μ d : ℝ) * (((x % d : ℕ) : ℝ) / (d : ℝ)) := by
      have hinsert : Finset.Icc 1 x = insert 1 (Finset.Icc 2 x) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hinsert, Finset.sum_insert (by simp)]
      simp [Nat.mod_one]
    rw [hsplit]
    calc
      |∑ d ∈ Finset.Icc 2 x, (μ d : ℝ) * (((x % d : ℕ) : ℝ) / (d : ℝ))|
          ≤ ∑ d ∈ Finset.Icc 2 x, |(μ d : ℝ) * (((x % d : ℕ) : ℝ) / (d : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 2 x, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdpos.le)]
            have hrem : ((x % d : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
              rw [div_le_one hdpos]
              exact_mod_cast (Nat.mod_lt x (by omega : 0 < d)).le
            calc
              |(μ d : ℝ)| * (((x % d : ℕ) : ℝ) / (d : ℝ))
                  ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one d) hrem
                    (div_nonneg (Nat.cast_nonneg _) hdpos.le) zero_le_one
              _ = 1 := one_mul 1
      _ = (x : ℝ) - 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
            have : x + 1 - 2 = x - 1 := by omega
            rw [this, Nat.cast_sub hx1]
            simp
  have habs_mul : |(x : ℝ) * muRecipSum 1 x| ≤ (x : ℝ) := by
    have htri := abs_add_le ((x : ℝ) * muRecipSum 1 x - 1) 1
    simp only [sub_add_cancel, abs_one] at htri
    linarith
  rw [abs_mul, abs_of_pos hxpos] at habs_mul
  exact (mul_le_iff_le_one_right hxpos).mp habs_mul

private lemma muRecipSum_mul_prime_of_dvd {W p : ℕ} (_hp : p.Prime) (hdvd : p ∣ W) (x : ℕ) :
    muRecipSum (p * W) x = muRecipSum W x := by
  unfold muRecipSum
  congr 1
  ext d
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [Nat.coprime_mul_iff_right]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact h.coprime_dvd_right hdvd

private lemma muRecipSum_mul_prime_of_not_dvd {W p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ W) (x : ℕ) :
    muRecipSum (p * W) x = muRecipSum W x + (1 / (p : ℝ)) * muRecipSum (p * W) (x / p) := by
  have hp_pos : 0 < p := hp.pos
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hsplit : muRecipSum W x =
      (∑ d ∈ ((Finset.Icc 1 x).filter (fun d => Nat.Coprime d W)).filter (fun d => ¬ p ∣ d),
        (μ d : ℝ) / (d : ℝ)) +
      (∑ d ∈ ((Finset.Icc 1 x).filter (fun d => Nat.Coprime d W)).filter (fun d => p ∣ d),
        (μ d : ℝ) / (d : ℝ)) := by
    unfold muRecipSum
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hnotdvd_set :
      ((Finset.Icc 1 x).filter (fun d => Nat.Coprime d W)).filter (fun d => ¬ p ∣ d) =
      (Finset.Icc 1 x).filter (fun d => Nat.Coprime d (p * W)) := by
    ext d
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨⟨hd, hcop⟩, hnd⟩
      exact ⟨hd, (hp.coprime_iff_not_dvd.mpr hnd).symm, hcop⟩
    · rintro ⟨hd, hcop_p, hcop_W⟩
      exact ⟨⟨hd, hcop_W⟩, hp.coprime_iff_not_dvd.mp hcop_p.symm⟩
  have hdvd_sum :
      (∑ d ∈ ((Finset.Icc 1 x).filter (fun d => Nat.Coprime d W)).filter (fun d => p ∣ d),
        (μ d : ℝ) / (d : ℝ)) =
      -(1 / (p : ℝ)) * muRecipSum (p * W) (x / p) := by
    have hzero :
        (∑ d ∈ ((Finset.Icc 1 x).filter (fun d => Nat.Coprime d W)).filter (fun d => p ∣ d),
          (μ d : ℝ) / (d : ℝ)) =
        ∑ d ∈ ((Finset.Icc 1 x).filter (fun d => Nat.Coprime d W)).filter (fun d => p ∣ d ∧ ¬ p * p ∣ d),
          (μ d : ℝ) / (d : ℝ) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        exact ⟨hd.1, hd.2.1⟩
      · intro d hd hnot
        simp only [Finset.mem_filter] at hd hnot
        have hpp : p * p ∣ d := by
          by_contra h
          exact hnot ⟨hd.1, hd.2, h⟩
        have hnsq : ¬ Squarefree d := fun hsq => hp.not_isUnit (hsq p hpp)
        have hmu0 : μ d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
        simp [hmu0]
    rw [hzero]
    unfold muRecipSum
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun d _ => d / p) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      obtain ⟨⟨⟨hd1, hdx⟩, hcopW⟩, hpd, hnpp⟩ := hd
      obtain ⟨e, rfl⟩ := hpd
      have he_eq : p * e / p = e := Nat.mul_div_cancel_left e hp_pos
      rw [he_eq]
      have he1 : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        subst this; omega
      have hex : e ≤ x / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa [mul_comm] using hdx)
      have hnp : ¬ p ∣ e := fun hpe => hnpp (mul_dvd_mul_left p hpe)
      have hcop_p : Nat.Coprime e p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hcop_W : Nat.Coprime e W := (Nat.coprime_mul_iff_left.mp hcopW).2
      exact ⟨⟨he1, hex⟩, Nat.coprime_mul_iff_right.mpr ⟨hcop_p, hcop_W⟩⟩
    · intro d1 hd1 d2 hd2 h
      simp only [Finset.mem_filter] at hd1 hd2
      rw [← Nat.mul_div_cancel' hd1.2.1, ← Nat.mul_div_cancel' hd2.2.1, h]
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right] at he
      obtain ⟨⟨he1, hex⟩, hcop_p, hcop_W⟩ := he
      refine ⟨p * e, ?_, Nat.mul_div_cancel_left e hp_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hpe1 : 1 ≤ p * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp_pos.ne' (by omega))
      have hpex : p * e ≤ x := by
        have := (Nat.le_div_iff_mul_le hp_pos).mp hex
        linarith [mul_comm e p]
      have hcop_pW : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hndvd
      have hcop_peW : Nat.Coprime (p * e) W := Nat.coprime_mul_iff_left.mpr ⟨hcop_pW, hcop_W⟩
      have hnp : ¬ p ∣ e := hp.coprime_iff_not_dvd.mp hcop_p.symm
      have hnpp : ¬ p * p ∣ p * e := fun h => hnp ((mul_dvd_mul_iff_left hp_pos.ne').mp h)
      exact ⟨⟨⟨hpe1, hpex⟩, hcop_peW⟩, ⟨e, rfl⟩, hnpp⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      obtain ⟨_, hpd, hnpp⟩ := hd
      obtain ⟨e, rfl⟩ := hpd
      have he_eq : p * e / p = e := Nat.mul_div_cancel_left e hp_pos
      rw [he_eq]
      have hnp : ¬ p ∣ e := fun hpe => hnpp (mul_dvd_mul_left p hpe)
      have hcop : Nat.Coprime p e := hp.coprime_iff_not_dvd.mpr hnp
      have hmu_mul : μ (p * e) = μ p * μ e := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have hmu_p : μ p = -1 := ArithmeticFunction.moebius_apply_prime hp
      rw [hmu_mul, hmu_p]
      push_cast
      ring
  rw [hnotdvd_set, hdvd_sum] at hsplit
  change muRecipSum W x = muRecipSum (p * W) x + -(1 / (p : ℝ)) * muRecipSum (p * W) (x / p) at hsplit
  linarith

private lemma exists_bound_muRecipSum (W : ℕ) (hW : 0 < W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℕ, |muRecipSum W x| ≤ B := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    by_cases hW1 : W = 1
    · subst hW1
      exact ⟨1, zero_le_one, abs_muRecipSum_one_le⟩
    · have hW2 : 2 ≤ W := by omega
      let p := W.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ W := Nat.minFac_dvd W
      obtain ⟨W', hWeq⟩ := hpdvd
      have hW'pos : 0 < W' := by
        by_contra h0
        have : W' = 0 := by omega
        subst this; simp at hWeq; omega
      have hW'lt : W' < W := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨B', hB'0, hB'⟩ := ih W' hW'lt hW'pos
      by_cases hpdvd' : p ∣ W'
      · refine ⟨B', hB'0, fun x => ?_⟩
        rw [hWeq, muRecipSum_mul_prime_of_dvd hp hpdvd' x]
        exact hB' x
      · have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          linarith
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        let B := ((p : ℝ) / ((p : ℝ) - 1)) * B'
        refine ⟨B, mul_nonneg (div_nonneg hp0.le hp1.le) hB'0, ?_⟩
        intro x
        rw [hWeq]
        induction x using Nat.strong_induction_on with
        | _ x ihx =>
          by_cases hx0 : x = 0
          · subst hx0
            simp only [muRecipSum, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
              Finset.filter_empty, Finset.sum_empty, abs_zero]
            exact mul_nonneg (div_nonneg hp0.le hp1.le) hB'0
          · have hlt : x / p < x := Nat.div_lt_self (by omega) hp.one_lt
            have hstep := muRecipSum_mul_prime_of_not_dvd hp hpdvd' x
            rw [hstep]
            have htri := abs_add_le (muRecipSum W' x) ((1 / (p : ℝ)) * muRecipSum (p * W') (x / p))
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hp0)] at htri
            have hrec := ihx (x / p) hlt
            have h1 := hB' x
            have h2 : (1 / (p : ℝ)) * |muRecipSum (p * W') (x / p)| ≤ (1 / (p : ℝ)) * B :=
              mul_le_mul_of_nonneg_left hrec (one_div_pos.mpr hp0).le
            have halg : B' + (1 / (p : ℝ)) * B = B := by
              dsimp only [B]
              field_simp [hp0.ne', hp1.ne']
              ring
            linarith

/- ### Part 2: Elementary `log` sum estimates (zero integrals) -/

private lemma sum_Icc_one_sub (g : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (g (k + 1) - g k) = g (M + 1) - g 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    ring

private lemma sum_log_Icc_bounds (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) ∧
    ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) ≤
      (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) + Real.log ((K + 1 : ℕ) : ℝ) + 1 := by
  let F : ℕ → ℝ := fun n => (n : ℝ) * Real.log (n : ℝ) - (n : ℝ)
  have hstep_upper (k : ℕ) (hk : 1 ≤ k) :
      Real.log (k : ℝ) ≤ F (k + 1) - F k := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk1.le
    have h1 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
      field_simp [hk1.ne']
      push_cast
      ring
    rw [h1] at hmul
    dsimp only [F]
    push_cast at hmul ⊢
    linarith
  have hstep_lower (k : ℕ) (hk : 1 ≤ k) :
      F (k + 1) - F k ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
    rw [Real.log_div hk1.ne' hk0.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk0.le
    have h1 : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
      field_simp [hk0.ne']
      push_cast
      ring
    rw [h1] at hmul
    dsimp only [F]
    push_cast at hmul ⊢
    linarith
  have hF1 : F 1 = -1 := by simp [F]
  constructor
  · have hsum_low : ∑ k ∈ Finset.Icc 1 (K - 1), (F (k + 1) - F k) ≤
        ∑ k ∈ Finset.Icc 1 (K - 1), Real.log ((k + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun k hk => hstep_lower k (Finset.mem_Icc.mp hk).1
    have htele : ∑ k ∈ Finset.Icc 1 (K - 1), (F (k + 1) - F k) = F K - F 1 := by
      have h := sum_Icc_one_sub F (K - 1)
      have hKeq : K - 1 + 1 = K := by omega
      rwa [hKeq] at h
    have hshift : ∑ k ∈ Finset.Icc 1 (K - 1), Real.log ((k + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) := by
      have hinsert : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hinsert, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Real.log_one, zero_add]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [htele, hF1, hshift] at hsum_low
    dsimp only [F] at hsum_low
    linarith
  · have hsum_up : ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K, (F (k + 1) - F k) :=
      Finset.sum_le_sum fun k hk => hstep_upper k (Finset.mem_Icc.mp hk).1
    have htele : ∑ k ∈ Finset.Icc 1 K, (F (k + 1) - F k) = F (K + 1) - F 1 :=
      sum_Icc_one_sub F K
    have hFK1 := hstep_lower K hK
    rw [htele, hF1] at hsum_up
    dsimp only [F] at hsum_up hFK1
    linarith

private lemma xlogx_sub_bounds {W a b : ℝ} (hW : 1 ≤ W) (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) :
    0 ≤ (b * Real.log (b * W) - b) - (a * Real.log (a * W) - a) ∧
    (b * Real.log (b * W) - b) - (a * Real.log (a * W) - a) ≤ Real.log (b * W) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hW0 : 0 < W := by linarith
  have hlog_div : Real.log (b * W) - Real.log (a * W) = Real.log (b / a) := by
    rw [← Real.log_div (mul_pos hb0 hW0).ne' (mul_pos ha0 hW0).ne']
    congr 1
    field_simp [hW0.ne']
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb0.ne' ha0.ne'
    have h3 : (b - a) / b ≤ Real.log (b / a) := by
      have : a / b - 1 = -((b - a) / b) := by field_simp [hb0.ne']; ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hb0.le
    rw [mul_div_cancel₀ _ hb0.ne'] at h4
    have hlog_aW : 0 ≤ Real.log (a * W) := Real.log_nonneg (by nlinarith)
    have hdiff_id : (b * Real.log (b * W) - b) - (a * Real.log (a * W) - a) =
        (b - a) * Real.log (a * W) + b * Real.log (b / a) - (b - a) := by
      rw [← hlog_div]; ring
    rw [hdiff_id]
    nlinarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : a * (b / a - 1) = b - a := by field_simp [ha0.ne']
    rw [h3] at h2
    have hlog_bW : 0 ≤ Real.log (b * W) := Real.log_nonneg (by nlinarith)
    have hdiff_id : (b * Real.log (b * W) - b) - (a * Real.log (a * W) - a) =
        (b - a) * Real.log (b * W) + a * Real.log (b / a) - (b - a) := by
      rw [← hlog_div]; ring
    rw [hdiff_id]
    nlinarith

/- ### Part 3: Per-divisor AP approximation -/

private lemma per_divisor_error
    {W c N U d : ℕ} (hW : 0 < W) (r : ZMod W)
    (hcU : c ≤ U) (hd1 : 1 ≤ d) (hdU : d ≤ U) (hWU : W * U ≤ N) (hcop : Nat.Coprime d W) :
    let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    let Lmax := Real.log ((N + c + W + 2 : ℕ) : ℝ)
    |(∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c), Real.log ((n + c) / d : ℕ)) -
      ((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)) +
      (N : ℝ) / ((W : ℝ) * (d : ℝ))| ≤
      ((U : ℝ) + (c : ℝ) + 6) * Lmax + 3 := by
  intro S Lmax
  have : NeZero W := ⟨hW.ne'⟩
  have hLmax_nn : 0 ≤ Lmax := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c + W + 2))
  -- Identify the unique residue class m₀ < W for m = (n + c) / d
  let ud : (ZMod W)ˣ := ZMod.unitOfCoprime d hcop
  have hud_val : (ud : ZMod W) = (d : ZMod W) := ZMod.coe_unitOfCoprime d hcop
  let target : ZMod W := ((ud⁻¹ : (ZMod W)ˣ) : ZMod W) * (r + (c : ZMod W))
  let m0 : ℕ := target.val
  have hm0_lt : m0 < W := target.val_lt
  have hm0_cast : (m0 : ZMod W) = target := ZMod.natCast_zmod_val target
  -- Bijection between T_d and M_d
  let Td := S.filter (fun n => U < n + c ∧ d ∣ n + c)
  let Md := (Finset.Icc 0 (N + c)).filter
    (fun k => U < d * (m0 + k * W) ∧ d * (m0 + k * W) ≤ N + c)
  have hTd_eq : (∑ n ∈ Td, Real.log ((n + c) / d : ℕ)) =
      ∑ k ∈ Md, Real.log ((m0 + k * W : ℕ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun k _ => d * (m0 + k * W) - c) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Md, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨_, hlo, hhi⟩ := hk
      have hsub_add : d * (m0 + k * W) - c + c = d * (m0 + k * W) := by omega
      simp only [Td, S, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega, ⟨m0 + k * W, hsub_add⟩⟩
      have hmod : ((d * (m0 + k * W) - c + c : ℕ) : ZMod W) = r + (c : ZMod W) := by
        rw [hsub_add]
        push_cast
        rw [hm0_cast, ZMod.natCast_self, mul_zero, add_zero, ← hud_val]
        dsimp only [target]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      push_cast at hmod
      exact add_right_cancel hmod
    · intro k1 hk1 k2 hk2 h
      simp only [Md, Finset.mem_filter] at hk1 hk2
      have h1 : d * (m0 + k1 * W) = d * (m0 + k2 * W) := by omega
      have h2 : m0 + k1 * W = m0 + k2 * W := mul_left_cancel₀ (by omega : d ≠ 0) h1
      have h3 : k1 * W = k2 * W := by omega
      exact mul_right_cancel₀ hW.ne' h3
    · intro n hn
      simp only [Td, S, Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨⟨hn0, hnN⟩, hnr⟩, hUn, ⟨m, hm⟩⟩ := hn
      have hdm : ((d : ZMod W) * (m : ZMod W)) = r + (c : ZMod W) := by
        have hcast := congrArg (Nat.cast (R := ZMod W)) hm
        push_cast at hcast
        rw [← hcast, hnr]
      have hm_zmod : (m : ZMod W) = target := by
        dsimp only [target]
        rw [← hdm, ← hud_val, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hm_mod : m % W = m0 := by
        have h1 : (m : ZMod W).val = target.val := congrArg ZMod.val hm_zmod
        rwa [ZMod.val_natCast] at h1
      let k := m / W
      have hm_eq : m0 + k * W = m := by
        have := Nat.div_add_mod m W
        rw [hm_mod] at this
        dsimp only [k]
        linarith [mul_comm W (m / W)]
      have hk_le : k ≤ N + c := by
        have h1 : k ≤ m := Nat.div_le_self m W
        have h2 : m ≤ d * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      refine ⟨k, ?_, ?_⟩
      · simp only [Md, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.zero_le k, hk_le⟩, by rw [hm_eq, ← hm]; omega, by rw [hm_eq, ← hm]; omega⟩
      · rw [hm_eq, ← hm]; omega
    · intro k hk
      simp only [Md, Finset.mem_filter] at hk
      have hsub_add : d * (m0 + k * W) - c + c = d * (m0 + k * W) := by omega
      rw [hsub_add, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  -- Compare Md to Finset.Icc 1 K where K = N / (W * d)
  let K : ℕ := N / (W * d)
  have hWd_pos : 0 < W * d := Nat.mul_pos hW (by omega)
  have hK1 : 1 ≤ K := (Nat.le_div_iff_mul_le hWd_pos).mpr (by nlinarith)
  have hKWd_le : K * (W * d) ≤ N := Nat.div_mul_le_self N (W * d)
  let f : ℕ → ℝ := fun k => Real.log ((m0 + k * W : ℕ) : ℝ)
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    dsimp only [f]
    by_cases h0 : m0 + k * W = 0
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m0 + k * W))
  have hf_le_Md : ∀ k ∈ Md, f k ≤ Lmax := by
    intro k hk
    simp only [Md, Finset.mem_filter] at hk
    have h1 : m0 + k * W ≤ d * (m0 + k * W) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : m0 + k * W ≤ N + c + W + 2 := by omega
    by_cases h0 : m0 + k * W = 0
    · dsimp only [f]
      rw [h0]
      simpa using hLmax_nn
    · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m0 + k * W)) (by exact_mod_cast h2)
  have hf_le_K : ∀ k ∈ Finset.Icc 1 K, f k ≤ Lmax := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have h1 : k * W ≤ K * W := Nat.mul_le_mul_right W hkK
    have h2 : K * W ≤ K * (W * d) := by
      have : W ≤ W * d := Nat.le_mul_of_pos_right W (by omega)
      exact Nat.mul_le_mul_left K this
    have h3 : m0 + k * W ≤ N + c + W + 2 := by omega
    exact Real.log_le_log (by exact_mod_cast (by nlinarith : 0 < m0 + k * W)) (by exact_mod_cast h3)
  -- Step A: Symmetric difference between Md and Icc 1 K
  have hcard_sdiff1 : (Md \ Finset.Icc 1 K).card ≤ c + 2 := by
    have hsub : Md \ Finset.Icc 1 K ⊆ insert 0 (Finset.Icc (K + 1) (K + c + 1)) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
      simp only [Md, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨_, _, hhi⟩, hnot⟩ := hk
      simp only [Finset.mem_insert, Finset.mem_Icc]
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        have hkK : K + 1 ≤ k := by omega
        have hk_up : k ≤ K + c + 1 := by
          have h1 : k * (W * d) ≤ d * (m0 + k * W) := by
            calc k * (W * d) = d * (k * W) := by ring
              _ ≤ d * (m0 + k * W) := Nat.mul_le_mul_left d (Nat.le_add_left _ _)
          have h2 : N < (K + 1) * (W * d) := by
            have := Nat.lt_div_mul_add (a := N) hWd_pos
            dsimp only [K]
            linarith
          have h3 : k * (W * d) ≤ N + c := h1.trans hhi
          have h4 : (k - (K + 1)) * (W * d) ≤ c := by
            have : k * (W * d) = (k - (K + 1)) * (W * d) + (K + 1) * (W * d) := by
              rw [← add_mul, Nat.sub_add_cancel hkK]
            omega
          have h5 : k - (K + 1) ≤ (k - (K + 1)) * (W * d) :=
            Nat.le_mul_of_pos_right _ hWd_pos
          omega
        exact ⟨hkK, hk_up⟩
    calc (Md \ Finset.Icc 1 K).card
        ≤ (insert 0 (Finset.Icc (K + 1) (K + c + 1))).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (K + 1) (K + c + 1)).card + 1 := Finset.card_insert_le _ _
      _ = c + 2 := by rw [Nat.card_Icc]; omega
  have hcard_sdiff2 : (Finset.Icc 1 K \ Md).card ≤ U + 1 := by
    have hsub : Finset.Icc 1 K \ Md ⊆ insert K (Finset.Icc 1 U) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkK⟩, hnot⟩ := hk
      simp only [Finset.mem_insert, Finset.mem_Icc]
      by_cases hkeq : k = K
      · exact Or.inl hkeq
      · right
        have hkle : k + 1 ≤ K := by omega
        have hhi : d * (m0 + k * W) ≤ N + c := by
          have h1 : m0 + k * W ≤ (k + 1) * W := by nlinarith
          have h2 : d * (m0 + k * W) ≤ d * ((k + 1) * W) := Nat.mul_le_mul_left d h1
          have h3 : d * ((k + 1) * W) = (k + 1) * (W * d) := by ring
          have h4 : (k + 1) * (W * d) ≤ K * (W * d) := Nat.mul_le_mul_right _ hkle
          omega
        have hkNc : k ≤ N + c := by
          have : k ≤ k * (W * d) := Nat.le_mul_of_pos_right k hWd_pos
          have : k * (W * d) ≤ K * (W * d) := Nat.mul_le_mul_right _ hkK
          omega
        have hlo_false : ¬ (U < d * (m0 + k * W)) := by
          intro hlo
          apply hnot
          simp only [Md, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨Nat.zero_le k, hkNc⟩, hlo, hhi⟩
        have hk_le_U : k ≤ U := by
          have h1 : k ≤ d * (m0 + k * W) := by
            have : k ≤ k * W := Nat.le_mul_of_pos_right k hW
            have : k * W ≤ m0 + k * W := Nat.le_add_left _ _
            have : m0 + k * W ≤ d * (m0 + k * W) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          omega
        exact ⟨hk1, hk_le_U⟩
    calc (Finset.Icc 1 K \ Md).card
        ≤ (insert K (Finset.Icc 1 U)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 U).card + 1 := Finset.card_insert_le _ _
      _ = U + 1 := by rw [Nat.card_Icc]; omega
  have hStepA : |(∑ k ∈ Md, f k) - (∑ k ∈ Finset.Icc 1 K, f k)| ≤
      ((U : ℝ) + (c : ℝ) + 3) * Lmax := by
    have hsplit1 : ∑ k ∈ Md, f k =
        (∑ k ∈ Md ∩ Finset.Icc 1 K, f k) + ∑ k ∈ Md \ Finset.Icc 1 K, f k := by
      have hdisj : Disjoint (Md ∩ Finset.Icc 1 K) (Md \ Finset.Icc 1 K) :=
        Finset.disjoint_left.mpr fun a ha1 ha2 =>
          (Finset.mem_sdiff.mp ha2).2 (Finset.mem_inter.mp ha1).2
      have hunion : (Md ∩ Finset.Icc 1 K) ∪ (Md \ Finset.Icc 1 K) = Md := by
        ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hsplit2 : ∑ k ∈ Finset.Icc 1 K, f k =
        (∑ k ∈ Md ∩ Finset.Icc 1 K, f k) + ∑ k ∈ Finset.Icc 1 K \ Md, f k := by
      have hdisj : Disjoint (Md ∩ Finset.Icc 1 K) (Finset.Icc 1 K \ Md) :=
        Finset.disjoint_left.mpr fun a ha1 ha2 =>
          (Finset.mem_sdiff.mp ha2).2 (Finset.mem_inter.mp ha1).1
      have hunion : (Md ∩ Finset.Icc 1 K) ∪ (Finset.Icc 1 K \ Md) = Finset.Icc 1 K := by
        ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hsub_eq : (∑ k ∈ Md, f k) - (∑ k ∈ Finset.Icc 1 K, f k) =
        (∑ k ∈ Md \ Finset.Icc 1 K, f k) - (∑ k ∈ Finset.Icc 1 K \ Md, f k) := by
      linarith
    have hs1_nn : 0 ≤ ∑ k ∈ Md \ Finset.Icc 1 K, f k := Finset.sum_nonneg fun k _ => hf_nn k
    have hs2_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K \ Md, f k := Finset.sum_nonneg fun k _ => hf_nn k
    have hs1_le : ∑ k ∈ Md \ Finset.Icc 1 K, f k ≤ ((c + 2 : ℕ) : ℝ) * Lmax := by
      calc ∑ k ∈ Md \ Finset.Icc 1 K, f k
          ≤ ∑ _k ∈ Md \ Finset.Icc 1 K, Lmax :=
            Finset.sum_le_sum fun k hk => hf_le_Md k (Finset.mem_sdiff.mp hk).1
        _ = ((Md \ Finset.Icc 1 K).card : ℝ) * Lmax := by simp
        _ ≤ ((c + 2 : ℕ) : ℝ) * Lmax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff1) hLmax_nn
    have hs2_le : ∑ k ∈ Finset.Icc 1 K \ Md, f k ≤ ((U + 1 : ℕ) : ℝ) * Lmax := by
      calc ∑ k ∈ Finset.Icc 1 K \ Md, f k
          ≤ ∑ _k ∈ Finset.Icc 1 K \ Md, Lmax :=
            Finset.sum_le_sum fun k hk => hf_le_K k (Finset.mem_sdiff.mp hk).1
        _ = ((Finset.Icc 1 K \ Md).card : ℝ) * Lmax := by simp
        _ ≤ ((U + 1 : ℕ) : ℝ) * Lmax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff2) hLmax_nn
    rw [hsub_eq]
    rw [abs_le]
    push_cast at hs1_le hs2_le
    constructor <;> nlinarith
  -- Step B: Compare ∑_{k=1}^K log(m₀ + k*W) with ∑_{k=1}^K log(k*W)
  have hStepB : |(∑ k ∈ Finset.Icc 1 K, f k) -
      (∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ))| ≤ Lmax := by
    have hlow : ∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K, f k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega) hW)
        (by exact_mod_cast Nat.le_add_left (k * W) m0)
    have hup : ∑ k ∈ Finset.Icc 1 K, f k ≤
        ∑ k ∈ Finset.Icc 1 K, Real.log (((k + 1) * W : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact Real.log_le_log (by exact_mod_cast (by nlinarith : 0 < m0 + k * W))
        (by exact_mod_cast (by nlinarith : m0 + k * W ≤ (k + 1) * W))
    have htele : (∑ k ∈ Finset.Icc 1 K, Real.log (((k + 1) * W : ℕ) : ℝ)) -
        (∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ)) =
        Real.log (((K + 1) * W : ℕ) : ℝ) - Real.log (W : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      simpa using sum_Icc_one_sub (fun k => Real.log ((k * W : ℕ) : ℝ)) K
    have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
    have hlogKW_le : Real.log (((K + 1) * W : ℕ) : ℝ) ≤ Lmax := by
      have h1 : K * W ≤ N := by
        calc K * W ≤ K * (W * d) := Nat.mul_le_mul_left K (Nat.le_mul_of_pos_right W (by omega))
          _ ≤ N := hKWd_le
      have h2 : (K + 1) * W ≤ N + c + W + 2 := by nlinarith
      exact Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega : 0 < K + 1) hW)
        (by exact_mod_cast h2)
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  -- Step C: Evaluate ∑_{k=1}^K log(k*W) against K*log(K*W) - K
  have hStepC : |(∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ)) -
      ((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ))| ≤ Lmax + 1 := by
    have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hsplit : ∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ) =
        (∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)) + (K : ℝ) * Real.log (W : ℝ) := by
      have h1 : ∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 K, (Real.log (k : ℝ) + Real.log (W : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        rw [Nat.cast_mul, Real.log_mul hk0.ne' hW_pos_r.ne']
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have : K + 1 - 1 = K := by omega
      rw [this]
    have hlogKW : (K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) =
        (K : ℝ) * Real.log (K : ℝ) + (K : ℝ) * Real.log (W : ℝ) := by
      rw [Real.log_mul hK_pos_r.ne' hW_pos_r.ne']; ring
    have hbounds := sum_log_Icc_bounds K hK1
    have hlogK1 : Real.log ((K + 1 : ℕ) : ℝ) ≤ Lmax := by
      have h1 : K ≤ N := Nat.div_le_self N (W * d)
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ N + c + W + 2))
    rw [hsplit, hlogKW]
    rw [abs_le]
    constructor <;> linarith
  -- Step D: Compare K*log(K*W) - K with x*log((N+2)/d) - x where x = N/(W*d)
  let x : ℝ := (N : ℝ) / ((W : ℝ) * (d : ℝ))
  have hStepD : |((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ)) -
      (x * Real.log (((N : ℝ) + 2) / (d : ℝ)) - x)| ≤ Lmax + 2 := by
    have hW1_r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hWd_pos_r : (0 : ℝ) < (W : ℝ) * (d : ℝ) := by positivity
    have hK_le_x : (K : ℝ) ≤ x := by
      rw [le_div_iff₀ hWd_pos_r]
      exact_mod_cast hKWd_le
    have hx_le_K1 : x ≤ (K : ℝ) + 1 := by
      rw [div_le_iff₀ hWd_pos_r]
      have hlt : N < (K + 1) * (W * d) := by
        have := Nat.lt_div_mul_add (a := N) hWd_pos
        dsimp only [K]
        linarith
      exact_mod_cast hlt.le
    have hxW : x * (W : ℝ) = (N : ℝ) / (d : ℝ) := by
      have hW0_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      dsimp only [x]
      field_simp [hW0_r.ne', hd_pos_r.ne']
    have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hD1 := xlogx_sub_bounds hW1_r hK1_r hK_le_x hx_le_K1
    have hlog_xW_le : Real.log (x * (W : ℝ)) ≤ Lmax := by
      rw [hxW]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by nlinarith : 0 < N)
      have hdiv_le : (N : ℝ) / (d : ℝ) ≤ ((N + c + W + 2 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) := div_le_self hNpos.le (by exact_mod_cast hd1)
        have h2 : (N : ℝ) ≤ ((N + c + W + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + c + W + 2)
        linarith
      exact Real.log_le_log (div_pos hNpos hd_pos_r) hdiv_le
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by nlinarith : 0 < N)
    have hD2_nn : 0 ≤ x * Real.log (((N : ℝ) + 2) / (d : ℝ)) - x * Real.log (x * (W : ℝ)) := by
      rw [hxW, ← mul_sub]
      refine mul_nonneg (div_nonneg hNpos.le hWd_pos_r.le) ?_
      have hle : (N : ℝ) / (d : ℝ) ≤ ((N : ℝ) + 2) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hd_pos_r.le
      linarith [Real.log_le_log (div_pos hNpos hd_pos_r) hle]
    have hD2_le : x * Real.log (((N : ℝ) + 2) / (d : ℝ)) - x * Real.log (x * (W : ℝ)) ≤ 2 := by
      rw [hxW, ← mul_sub, ← Real.log_div (div_pos (by linarith) hd_pos_r).ne' (div_pos hNpos hd_pos_r).ne']
      have hquot : (((N : ℝ) + 2) / (d : ℝ)) / ((N : ℝ) / (d : ℝ)) = ((N : ℝ) + 2) / (N : ℝ) := by
        field_simp [hd_pos_r.ne', hNpos.ne']
      rw [hquot]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (N : ℝ) + 2) hNpos)
      have hsub : ((N : ℝ) + 2) / (N : ℝ) - 1 = 2 / (N : ℝ) := by field_simp [hNpos.ne']; ring
      rw [hsub] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hNpos.le hWd_pos_r.le)
      have hx2 : x * (2 / (N : ℝ)) = 2 / ((W : ℝ) * (d : ℝ)) := by
        dsimp only [x]; field_simp [hNpos.ne', hWd_pos_r.ne']
      rw [hx2] at hmul
      have hWd1 : (1 : ℝ) ≤ (W : ℝ) * (d : ℝ) := by exact_mod_cast hWd_pos
      have h2le : 2 / ((W : ℝ) * (d : ℝ)) ≤ 2 := div_le_self (by norm_num) hWd1
      linarith
    rw [abs_le]
    constructor <;> linarith
  -- Combine Steps A, B, C, D by triangle inequality
  rw [hTd_eq]
  change |(∑ k ∈ Md, f k) - x * Real.log (((N : ℝ) + 2) / (d : ℝ)) + x| ≤
    ((U : ℝ) + (c : ℝ) + 6) * Lmax + 3
  have hdecomp :
      (∑ k ∈ Md, f k) - x * Real.log (((N : ℝ) + 2) / (d : ℝ)) + x =
      ((∑ k ∈ Md, f k) - (∑ k ∈ Finset.Icc 1 K, f k)) +
      ((∑ k ∈ Finset.Icc 1 K, f k) - (∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ))) +
      ((∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ)) -
        ((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ))) +
      (((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ)) -
        (x * Real.log (((N : ℝ) + 2) / (d : ℝ)) - x)) := by
    ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (((∑ k ∈ Md, f k) - (∑ k ∈ Finset.Icc 1 K, f k)) +
      ((∑ k ∈ Finset.Icc 1 K, f k) - (∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ))) +
      ((∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ)) -
        ((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ))))
    (((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ)) -
      (x * Real.log (((N : ℝ) + 2) / (d : ℝ)) - x))
  have htri2 := abs_add_le
    (((∑ k ∈ Md, f k) - (∑ k ∈ Finset.Icc 1 K, f k)) +
      ((∑ k ∈ Finset.Icc 1 K, f k) - (∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ))))
    ((∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ)) -
      ((K : ℝ) * Real.log ((K : ℝ) * (W : ℝ)) - (K : ℝ)))
  have htri3 := abs_add_le
    ((∑ k ∈ Md, f k) - (∑ k ∈ Finset.Icc 1 K, f k))
    ((∑ k ∈ Finset.Icc 1 K, f k) - (∑ k ∈ Finset.Icc 1 K, Real.log ((k * W : ℕ) : ℝ)))
  linarith

/- ### Part 4: Main theorem -/

private lemma prove_H2 :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro W c hW r _hunit
  obtain ⟨B, hB0, hB⟩ := exists_bound_muRecipSum W hW
  refine ⟨B + 2, by linarith, ?_⟩
  let M0 : ℕ := max (c + W + 10) ((2 * W + c + 40) ^ 4)
  filter_upwards [eventually_ge_atTop M0] with N hN
  dsimp only
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  let Lmax := Real.log ((N + c + W + 2 : ℕ) : ℝ)
  have hN_ge1 : c + W + 10 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge2 : (2 * W + c + 40) ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hsq2 : 2 * W + c + 40 ≤ Nat.sqrt (Nat.sqrt N) := by
    have h1 : (2 * W + c + 40) ^ 2 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc (2 * W + c + 40) ^ 2 * (2 * W + c + 40) ^ 2 = (2 * W + c + 40) ^ 4 := by ring
        _ ≤ N := hN_ge2
    rw [Nat.le_sqrt]
    simpa [sq] using h1
  have hcU : c ≤ U := by dsimp only [U]; omega
  have hU_fourth : (Nat.sqrt (Nat.sqrt N)) ^ 4 ≤ N := by
    have h1 : Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le _
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    calc (Nat.sqrt (Nat.sqrt N)) ^ 4
        = (Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N)) *
            (Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N)) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hWU : W * U ≤ N := by
    set s := Nat.sqrt (Nat.sqrt N)
    have hs : 2 * W + c + 40 ≤ s := hsq2
    have hUeq : U = s + 1 := rfl
    rw [hUeq]
    have h1 : W * (s + 1) ≤ s ^ 4 := by
      have hs2 : 2 ≤ s := by omega
      have hsW : W ≤ s := by omega
      have hss : s + 1 ≤ s * s := by nlinarith
      calc W * (s + 1) ≤ s * (s * s) := Nat.mul_le_mul hsW hss
        _ ≤ s * (s * s) * s := Nat.le_mul_of_pos_right _ (by omega)
        _ = s ^ 4 := by ring
    exact h1.trans hU_fourth
  -- Separate the Möbius reciprocal main term -(N / W) * muRecipSum W U from the error sum
  let err : ℕ → ℝ := fun d =>
    (∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c), Real.log ((n + c) / d : ℕ)) -
      ((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)) +
      (N : ℝ) / ((W : ℝ) * (d : ℝ))
  have hsum_split :
      (∑ d ∈ D, (μ d : ℝ) *
        ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c), Real.log ((n + c) / d : ℕ)) -
          ((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)))) =
      (∑ d ∈ D, (μ d : ℝ) * err d) - ((N : ℝ) / (W : ℝ)) * muRecipSum W U := by
    unfold muRecipSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [err]
    ring
  have herr_sum : |∑ d ∈ D, (μ d : ℝ) * err d| ≤
      (U : ℝ) * (((U : ℝ) + (c : ℝ) + 6) * Lmax + 3) := by
    calc |∑ d ∈ D, (μ d : ℝ) * err d|
        ≤ ∑ d ∈ D, |(μ d : ℝ) * err d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ D, (((U : ℝ) + (c : ℝ) + 6) * Lmax + 3) := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd
          rw [abs_mul]
          have h1 := per_divisor_error hW r hcU hd.1.1 hd.1.2 hWU hd.2
          have h2 := abs_moebius_le_one d
          have herr_nn : 0 ≤ |err d| := abs_nonneg _
          calc |(μ d : ℝ)| * |err d|
              ≤ 1 * |err d| := mul_le_mul_of_nonneg_right h2 herr_nn
            _ = |err d| := one_mul _
            _ ≤ ((U : ℝ) + (c : ℝ) + 6) * Lmax + 3 := h1
      _ = (D.card : ℝ) * (((U : ℝ) + (c : ℝ) + 6) * Lmax + 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * (((U : ℝ) + (c : ℝ) + 6) * Lmax + 3) := by
          have hcard : D.card ≤ U := by
            calc D.card ≤ (Finset.Icc 1 U).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = U := by rw [Nat.card_Icc]; omega
          have hLmax_nn : 0 ≤ Lmax :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c + W + 2))
          have hfac_nn : 0 ≤ ((U : ℝ) + (c : ℝ) + 6) * Lmax + 3 := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hfac_nn
  -- Bound U * ((U + c + 6) * Lmax + 3) ≤ N + 1 using t = (N + c + W + 2)^(1/4)
  have herr_le_N1 : (U : ℝ) * (((U : ℝ) + (c : ℝ) + 6) * Lmax + 3) ≤ ((N + 1 : ℕ) : ℝ) := by
    let X : ℝ := ((N + c + W + 2 : ℕ) : ℝ)
    let t : ℝ := Real.sqrt (Real.sqrt X)
    have hX_pos : 0 < X := by positivity
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hX_pos)
    have ht4 : t ^ 4 = X := by
      dsimp only [t]
      calc (Real.sqrt (Real.sqrt X)) ^ 4
          = ((Real.sqrt (Real.sqrt X)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt X) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg X)]
        _ = X := Real.sq_sqrt hX_pos.le
    have hLmax_le : Lmax ≤ 4 * t := by
      have hlog : Lmax = 4 * Real.log t := by
        dsimp only [Lmax]
        change Real.log X = 4 * Real.log t
        rw [← ht4, Real.log_pow]
        norm_num
      rw [hlog]
      have := Real.log_le_sub_one_of_pos ht_pos
      linarith
    have hU_le_t1 : (U : ℝ) ≤ t + 1 := by
      have hs_le : (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ t := by
        by_contra hlt
        push Not at hlt
        have hs_nn : (0 : ℝ) ≤ (Nat.sqrt (Nat.sqrt N) : ℝ) := Nat.cast_nonneg _
        have hpow : t ^ 4 < ((Nat.sqrt (Nat.sqrt N) : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt ht_pos.le (by decide)
        have hN_le_X : (N : ℝ) ≤ X := by
          dsimp only [X]
          exact_mod_cast (by omega : N ≤ N + c + W + 2)
        have h4 : ((Nat.sqrt (Nat.sqrt N) : ℝ)) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hU_fourth
        linarith
      dsimp only [U]
      push_cast
      linarith
    have ht_ge : (c : ℝ) + 40 ≤ t := by
      have h1 : ((c + 40 : ℕ) : ℝ) ≤ (Nat.sqrt (Nat.sqrt N) : ℝ) := by
        exact_mod_cast (by omega : c + 40 ≤ Nat.sqrt (Nat.sqrt N))
      have h2 : (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ t := by
        by_contra hlt
        push Not at hlt
        have hpow : t ^ 4 < ((Nat.sqrt (Nat.sqrt N) : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt ht_pos.le (by decide)
        have hN_le_X : (N : ℝ) ≤ X := by
          dsimp only [X]
          exact_mod_cast (by omega : N ≤ N + c + W + 2)
        have h4 : ((Nat.sqrt (Nat.sqrt N) : ℝ)) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hU_fourth
        linarith
      push_cast at h1
      linarith
    have hX_le_2N : X ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      dsimp only [X]
      exact_mod_cast (by omega : N + c + W + 2 ≤ 2 * (N + 1))
    have h1 : (U : ℝ) ≤ 2 * t := by linarith
    have h2 : (U : ℝ) + (c : ℝ) + 6 ≤ 2 * t := by linarith
    have hLmax_nn : 0 ≤ Lmax :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c + W + 2))
    have h3 : ((U : ℝ) + (c : ℝ) + 6) * Lmax + 3 ≤ 8 * t ^ 2 + 3 := by
      have hm := mul_le_mul h2 hLmax_le hLmax_nn (by linarith)
      linarith
    have h4 : (U : ℝ) * (((U : ℝ) + (c : ℝ) + 6) * Lmax + 3) ≤ (2 * t) * (8 * t ^ 2 + 3) :=
      mul_le_mul h1 h3 (by positivity) (by linarith)
    have h5 : (2 * t) * (8 * t ^ 2 + 3) ≤ t ^ 4 / 2 := by
      have ht40 : 40 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) c]
      nlinarith [sq_nonneg t]
    linarith
  -- Final assembly
  have hphi_le_W : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hN1_pos_r : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hpref_nn : 0 ≤ (W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ)) := by positivity
  have hpref_le : (W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hW_pos_r hN1_pos_r) hN1_pos_r]
    nlinarith
  rw [hsum_split, abs_mul, abs_of_nonneg hpref_nn]
  have htri := abs_sub (∑ d ∈ D, (μ d : ℝ) * err d) (((N : ℝ) / (W : ℝ)) * muRecipSum W U)
  rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hW_pos_r.le)] at htri
  have hmu_term : (N : ℝ) / (W : ℝ) * |muRecipSum W U| ≤ ((N + 1 : ℕ) : ℝ) * B := by
    have h1 : (N : ℝ) / (W : ℝ) ≤ (N : ℝ) :=
      div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hW)
    have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    have h3 : (N : ℝ) / (W : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := h1.trans h2
    exact mul_le_mul h3 (hB U) (abs_nonneg _) hN1_pos_r.le
  have hsum_bound : |(∑ d ∈ D, (μ d : ℝ) * err d) - ((N : ℝ) / (W : ℝ)) * muRecipSum W U| ≤
      ((N + 1 : ℕ) : ℝ) * (B + 1) := by
    linarith
  calc (W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ)) *
        |(∑ d ∈ D, (μ d : ℝ) * err d) - ((N : ℝ) / (W : ℝ)) * muRecipSum W U|
      ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) * (B + 1)) :=
        mul_le_mul hpref_le hsum_bound (abs_nonneg _) (one_div_pos.mpr hN1_pos_r).le
    _ = B + 1 := by field_simp [hN1_pos_r.ne']
    _ ≤ B + 2 := by linarith

end

end OMA.HLTypeIaRemainder

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.HLTypeIaRemainder.prove_H2
