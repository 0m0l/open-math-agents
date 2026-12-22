import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R2

-- Step CollatzConjecture.collatz_conjecture.R4.H1.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R4.H1.R2
-- Credit: @aaddbda

/-!
# Two-adic collapse and odd shell comparison

The closure hypothesis sends each selected even integer to its selected half.
The reciprocal mass therefore reduces to the odd integers, which are bounded
by their dyadic shell populations.
-/

private lemma dyadic_sum_Ico_H1 (f : ℕ → ℚ) (K : ℕ) :
    ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K : ℕ), f n =
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (Finset.sum_Ico_consecutive f (Nat.one_le_pow K 2 (by omega))
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ K))).symm

open Classical in
private lemma two_adic_odd_collapse (S : ℕ → Prop)
    (hclosed : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) (Y : ℕ) :
    ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter S, (1 : ℚ) / (n : ℚ) ≤
      2 * ∑ m ∈ (Finset.Ico (1 : ℕ) Y).filter (fun m => Odd m ∧ S m),
        (1 : ℚ) / (m : ℚ) := by
  classical
  let T : Finset ℕ := (Finset.Ico (1 : ℕ) Y).filter S
  let E : Finset ℕ := T.filter Even
  let O : Finset ℕ := T.filter (fun n => ¬ Even n)
  let D : Finset ℕ := (Finset.Ico (1 : ℕ) Y).filter
    (fun k => 2 * k < Y ∧ S (2 * k))
  have hsplit : (∑ n ∈ T, (1 : ℚ) / (n : ℚ)) =
      (∑ n ∈ E, (1 : ℚ) / (n : ℚ)) + (∑ n ∈ O, (1 : ℚ) / (n : ℚ)) :=
    (Finset.sum_filter_add_sum_filter_not T Even _).symm
  have hodd : O = (Finset.Ico (1 : ℕ) Y).filter (fun m => Odd m ∧ S m) := by
    ext m
    simp only [O, T, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hmY, hmS⟩, hne⟩
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
      exact ⟨hmY, ⟨k, hk⟩, hmS⟩
    · rintro ⟨hmY, ⟨k, hk⟩, hmS⟩
      refine ⟨⟨hmY, hmS⟩, ?_⟩
      intro he
      exact (Nat.not_even_iff_odd.mpr ⟨k, hk⟩) he
  have heven : (∑ n ∈ E, (1 : ℚ) / (n : ℚ)) ≤
      (1 / 2 : ℚ) * ∑ k ∈ T, (1 : ℚ) / (k : ℚ) := by
    have hbij : (∑ n ∈ E, (1 : ℚ) / (n : ℚ)) =
        ∑ k ∈ D, (1 / 2 : ℚ) * ((1 : ℚ) / (k : ℚ)) := by
      refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [E, T, D, Finset.mem_filter] at hn ⊢
        obtain ⟨⟨hnI, hnS⟩, ⟨r, hr⟩⟩ := hn
        have hnlo := (Finset.mem_Ico.mp hnI).1
        have hnhi := (Finset.mem_Ico.mp hnI).2
        have hdiv : n / 2 = r := by omega
        have hn2r : n = 2 * r := by omega
        rw [hdiv]
        exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          ⟨by omega, hn2r ▸ hnS⟩⟩
      · intro a ha b hb hab
        simp only [E, T, Finset.mem_filter] at ha hb
        obtain ⟨r, hr⟩ := ha.2
        obtain ⟨s, hs⟩ := hb.2
        omega
      · intro k hk
        simp only [D, Finset.mem_filter] at hk
        have hklo : 1 ≤ k := (Finset.mem_Ico.mp hk.1).1
        refine ⟨2 * k, ?_, by omega⟩
        simp only [E, T, Finset.mem_filter]
        exact ⟨⟨Finset.mem_Ico.mpr ⟨by omega, hk.2.1⟩,
          hk.2.2⟩, ⟨k, by omega⟩⟩
      · intro n hn
        simp only [E, T, Finset.mem_filter] at hn
        obtain ⟨⟨hnI, _⟩, ⟨r, hr⟩⟩ := hn
        have hnlo : 1 ≤ n := (Finset.mem_Ico.mp hnI).1
        have h2 : n = 2 * (n / 2) := by omega
        have hq : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast h2
        have hp : ((n / 2 : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n / 2 := by omega
          exact_mod_cast this.ne'
        rw [hq]
        field_simp [hp]
    rw [hbij, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [D, T, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hclosed k (Finset.mem_Ico.mp hk.1).1 hk.2.2⟩
    · intro k _ _
      positivity
  have htotal := hsplit
  rw [hodd] at htotal
  change (∑ n ∈ T, (1 : ℚ) / (n : ℚ)) ≤
    2 * ∑ m ∈ (Finset.Ico (1 : ℕ) Y).filter (fun m => Odd m ∧ S m),
      (1 : ℚ) / (m : ℚ)
  linarith

set_option maxHeartbeats 500000 in
open Classical in
private lemma odd_shell_upper (S : ℕ → Prop) (K : ℕ) :
    ∑ m ∈ (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)).filter (fun m => Odd m ∧ S m),
        (1 : ℚ) / (m : ℚ) ≤
      ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)).filter
          (fun m => Odd m ∧ S m)).card : ℚ) / (2 ^ j : ℚ) := by
  classical
  have hfiltered := dyadic_sum_Ico_H1
    (fun n => if Odd n ∧ S n then (1 : ℚ) / (n : ℚ) else 0) K
  rw [← Finset.sum_filter] at hfiltered
  have hsum : (∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)).filter
      (fun n => Odd n ∧ S n), (1 : ℚ) / (n : ℚ)) =
      ∑ j ∈ Finset.range K,
        ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)).filter
          (fun n => Odd n ∧ S n), (1 : ℚ) / (n : ℚ) := by
    rw [hfiltered]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
  rw [hsum]
  apply Finset.sum_le_sum
  intro j _
  let A := (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)).filter
    (fun m => Odd m ∧ S m)
  have hterm : ∀ n ∈ A, (1 : ℚ) / (n : ℚ) ≤ (1 : ℚ) / (2 ^ j : ℚ) := by
    intro n hn
    have hnlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    have hp : (0 : ℚ) < (2 ^ j : ℕ) := by positivity
    exact one_div_le_one_div_of_le (by exact_mod_cast hp)
      (by exact_mod_cast hnlo)
  calc
    _ ≤ ∑ n ∈ A, (1 : ℚ) / (2 ^ j : ℚ) := Finset.sum_le_sum hterm
    _ = (A.card : ℚ) / (2 ^ j : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma harmonic_dyadic_block_H1 (k : ℕ) :
    (1 : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
      (1 : ℚ) / (n : ℚ) := by
  classical
  have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
      (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (n : ℚ) := by
    intro n hn
    have hlo := (Finset.mem_Ico.mp hn).1
    have hhi := (Finset.mem_Ico.mp hn).2
    have hp : (0 : ℚ) < (n : ℚ) := by
      exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hlo)
    exact one_div_le_one_div_of_le hp (by exact_mod_cast hhi.le)
  have hb := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hb
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
  rw [hsub] at hb
  have hval : ((2 ^ k : ℕ) : ℚ) *
      ((1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)) = (1 : ℚ) / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  linarith

private lemma cauchy_condensation_strict_H1 {K : ℕ} (hK : 1 ≤ K) :
    (K : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / (n : ℚ) := by
  classical
  induction K, hK using Nat.le_induction with
  | base =>
      change (1 : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) 2, (1 : ℚ) / (n : ℚ)
      have hs : Finset.Ico (1 : ℕ) 2 = {1} := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hs, Finset.sum_singleton]
      norm_num
  | succ K hK ih =>
      have hle1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
      have hle2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ K)
      rw [← Finset.sum_Ico_consecutive (f := fun n : ℕ => (1 : ℚ) / (n : ℚ)) hle1 hle2]
      have hb := harmonic_dyadic_block_H1 K
      push_cast
      linarith

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2.H1 := by
  classical
  intro S hclosed hcesaro d hd
  obtain ⟨K₀, hK₀⟩ := hcesaro (5 * d) (by omega)
  refine ⟨2 ^ (max K₀ 4), ?_⟩
  intro X hNX
  have hXpos : 0 < X := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hNX
  let K := Nat.log 2 X
  have htwo : 1 < 2 := by decide
  have hKlower : max K₀ 4 ≤ K := Nat.le_log_of_pow_le htwo hNX
  have hKpos : 4 ≤ K := le_trans (le_max_right _ _) hKlower
  have hpow : 2 ^ K ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hupper : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self htwo X
  have hcK := hK₀ (K + 1) (by omega)
  have hsubset : Finset.Ico (2 : ℕ) X ⊆ Finset.Ico 1 (2 ^ (K + 1)) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    exact ⟨by omega, lt_of_lt_of_le hn.2 hupper.le⟩
  have hmass : (∑ n ∈ (Finset.Ico (2 : ℕ) X).filter S, (1 : ℚ) / (n : ℚ)) ≤
      2 * ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ (K + 1))).filter (fun n => Odd n ∧ S n),
        (1 : ℚ) / (n : ℚ) := by
    calc
      _ ≤ ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ (K + 1))).filter S,
          (1 : ℚ) / (n : ℚ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
              exact ⟨⟨by omega, le_trans hn.1.2 hupper.le⟩, hn.2⟩
            · intro n _ _
              positivity
      _ ≤ _ := two_adic_odd_collapse S hclosed (2 ^ (K + 1))
  have hodd := odd_shell_upper S (K + 1)
  have hfinal : (d : ℚ) *
      (∑ n ∈ (Finset.Ico (2 : ℕ) X).filter S, (1 : ℚ) / (n : ℚ)) <
      ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) := by
    have hKc : (2 * (K + 1 : ℚ)) / 5 ≤ (K : ℚ) / 2 := by
      have hKq : (4 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hKpos
      nlinarith
    have hboundscaled : (d : ℚ) *
        (∑ n ∈ (Finset.Ico (2 : ℕ) X).filter S, (1 : ℚ) / (n : ℚ)) ≤
        (2 * (K + 1 : ℚ)) / 5 := by
      have hdnonneg : (0 : ℚ) ≤ (d : ℚ) := by positivity
      calc
        _ ≤ (d : ℚ) * (2 * ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ (K + 1))).filter
            (fun n => Odd n ∧ S n), (1 : ℚ) / (n : ℚ)) := mul_le_mul_of_nonneg_left hmass hdnonneg
        _ ≤ (2 * (K + 1 : ℚ)) / 5 := by
          have hshell := hodd
          have hc : (5 * (d : ℚ)) *
              (∑ j ∈ Finset.range (K + 1),
                (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
                  (fun m => Odd m ∧ S m)).card : ℚ) / (2 ^ j : ℚ)) ≤ (K + 1 : ℚ) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hcK
          have hmassodd := mul_le_mul_of_nonneg_left hshell (by positivity : (0 : ℚ) ≤ 2 * (d : ℚ))
          nlinarith [hmassodd]
    have hstrict := cauchy_condensation_strict_H1 (by omega : 1 ≤ K)
    have hfullK : (∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / (n : ℚ)) ≤
        ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_Ico] at hn ⊢
        exact ⟨hn.1, lt_of_lt_of_le hn.2 hpow⟩
      · intro n _ _
        positivity
    exact lt_of_le_of_lt (le_trans hboundscaled hKc) (lt_of_lt_of_le hstrict hfullK)
  exact hfinal
