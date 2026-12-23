import OMAReductions.R_oeis_a072105_R2

-- Reduction oeis-a072105.R2.H2.R1 of step oeis-a072105.R2.H2
-- Credit: @EN1AK

namespace OMA.R_oeis_a072105_R2_H2_R1

open OMA.S_oeis_a072105 Filter Finset

/-- Every eligible orbit has a sampled subsequence whose relative gaps tend to zero. -/
def H1 : Prop := ∀ x : ℕ, (x = 3 ∨ x = 5 ∨ x > 6) →
  ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ k, 0 < T k) ∧
    (∀ k, Even (T k) ∧ cSeq (x : ℤ) (T k) % 4 = 0) ∧
    Tendsto (fun k => (T (k + 1) : ℝ) / (T k : ℝ)) atTop (nhds 1)

/-- On every strictly increasing sampled subsequence, the cumulative sum has a common asymptotic. -/
def H2 : Prop := ∃ C : ℝ, 4 < C ∧ C < 5 ∧ ∀ x : ℕ, (x = 3 ∨ x = 5 ∨ x > 6) →
  ∀ T : ℕ → ℕ, StrictMono T →
    (∀ k, Even (T k) ∧ cSeq (x : ℤ) (T k) % 4 = 0) →
    ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K,
      |(∑ i ∈ Icc 1 (T k), (cSeq (x : ℤ) i : ℝ) / (i : ℝ)) - C * (T k : ℝ)| ≤
        δ * (T k : ℝ)

private lemma orbit_lower (x : ℕ) (hx : 3 ≤ x) (n : ℕ) :
    3 ≤ cSeq (x : ℤ) (n + 1) ∧ (n : ℤ) + 2 ≤ cSeq (x : ℤ) (n + 1) := by
  induction n with
  | zero => simp [cSeq]; omega
  | succ n ih =>
    change 3 ≤ (if Even (cSeq (x : ℤ) (n + 1)) then _ else _) ∧ _
    simp only [cSeq, Nat.cast_add, Nat.cast_one, Int.even_iff]
    split_ifs <;> omega

private lemma cumulative_mono (x : ℕ) (hx : 3 ≤ x) : Monotone
    (fun n : ℕ => ∑ i ∈ Icc 1 n, (cSeq (x : ℤ) i : ℝ) / (i : ℝ)) := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab)
  intro i hi _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
    have := (mem_Icc.mp hi).1
    omega)
  have pos := (orbit_lower x hx j).1
  exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ cSeq (x : ℤ) (j + 1) by omega))
    (by positivity)

theorem main : H1 → H2 → OMA.R_oeis_a072105_R2.H2 := by
  intro sampled asymptotic
  obtain ⟨C, hC4, hC5, asymptotic⟩ := asymptotic
  refine ⟨C, hC4, hC5, ?_⟩
  intro x hx ε hε
  obtain ⟨T, hT, hTpos, hTsample, hRatio⟩ := sampled x hx
  let S : ℕ → ℝ := fun n => ∑ i ∈ Icc 1 n, (cSeq (x : ℤ) i : ℝ) / (i : ℝ)
  have hSx : 3 ≤ x := by omega
  have hS : Monotone S := cumulative_mono x hSx
  let δ := min 1 (ε / 8)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  obtain ⟨Ka, hKa⟩ := asymptotic x hx T hT hTsample δ hδ
  obtain ⟨Kr, hKr⟩ := (Metric.tendsto_atTop.mp hRatio) δ hδ
  let K := max Ka Kr
  have hindex (n : ℕ) : n ≤ T n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hs : T n < T (n + 1) := hT (by omega)
      omega
  refine ⟨T K, ?_⟩
  intro t ht _ _
  have hex : ∃ n : ℕ, t < T n := by
    refine ⟨t + 1, ?_⟩
    have := hindex (t + 1)
    omega
  let n := Nat.find hex
  have hn : t < T n := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    rw [hz] at hn
    have := hT.monotone (Nat.zero_le K)
    omega
  let k := n - 1
  have hnk : n = k + 1 := by omega
  have hkn : k < n := by omega
  have hupper : t < T (k + 1) := by simpa [hnk] using hn
  have hlower : T k ≤ t := by
    by_contra! h
    have := Nat.find_min' hex h
    omega
  have hkK : K ≤ k := by
    by_contra! h
    have := hT.monotone (show k + 1 ≤ K by omega)
    omega
  have hka : Ka ≤ k := (le_max_left _ _).trans hkK
  have hkr : Kr ≤ k := (le_max_right _ _).trans hkK
  have hka' : Ka ≤ k + 1 := hka.trans (Nat.le_succ k)
  have e1 := (abs_le.mp (hKa k hka)).1
  have e2 := (abs_le.mp (hKa (k + 1) hka')).2
  change -(δ * (T k : ℝ)) ≤ S (T k) - C * (T k : ℝ) at e1
  change S (T (k + 1)) - C * (T (k + 1) : ℝ) ≤ δ * (T (k + 1) : ℝ) at e2
  have hr := (abs_lt.mp (by simpa [Real.dist_eq] using hKr k hkr)).2
  have hTk : (0 : ℝ) < T k := by exact_mod_cast hTpos k
  have hgap : (T (k + 1) : ℝ) ≤ (1 + δ) * (T k : ℝ) := by
    have hr' : (T (k + 1) : ℝ) / (T k : ℝ) < 1 + δ := by linarith
    have := (div_lt_iff₀ hTk).mp hr'
    nlinarith
  have hlo : (T k : ℝ) ≤ t := by exact_mod_cast hlower
  have htu : (t : ℝ) ≤ T (k + 1) := by exact_mod_cast hupper.le
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hδ0 : 0 ≤ δ := hδ.le
  have hC0 : 0 ≤ C := by linarith
  have hmono1 : S (T k) ≤ S t := hS hlower
  have hmono2 : S t ≤ S (T (k + 1)) := hS hupper.le
  have hδl : δ * (T k : ℝ) ≤ δ * (t : ℝ) :=
    mul_le_mul_of_nonneg_left hlo hδ0
  have htgap : (t : ℝ) - T k ≤ δ * (t : ℝ) := by
    have h1 : (t : ℝ) - T k ≤ T (k + 1) - T k := by linarith
    have h2 : (T (k + 1) : ℝ) - T k ≤ δ * (T k : ℝ) := by nlinarith
    linarith
  have hu : (T (k + 1) : ℝ) ≤ (1 + δ) * (t : ℝ) := by
    calc
      (T (k + 1) : ℝ) ≤ (1 + δ) * (T k : ℝ) := hgap
      _ ≤ (1 + δ) * (t : ℝ) := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hCδl : C * (δ * (T k : ℝ)) ≤ C * (δ * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left hδl hC0
  have hCgap : C * ((t : ℝ) - T k) ≤ C * (δ * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left htgap hC0
  have hCδ : (C + 1) * (δ * (t : ℝ)) ≤ 6 * (δ * (t : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ0 ht0)
    linarith
  have hCu : C * ((T (k + 1) : ℝ) - t) ≤ C * (δ * (t : ℝ)) := by
    have h1 : (T (k + 1) : ℝ) - t ≤ T (k + 1) - T k := by linarith
    have h2 : (T (k + 1) : ℝ) - T k ≤ δ * (T k : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans hδl)) hC0
  have hδu : δ * (T (k + 1) : ℝ) ≤ 2 * (δ * (t : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hu hδ0
    have h2 : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_nonneg hδ0 ht0]
  have hCδ' : (C + 2) * (δ * (t : ℝ)) ≤ 7 * (δ * (t : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ0 ht0)
    linarith
  have he8 : 8 * δ ≤ ε := by linarith
  rw [abs_le]
  constructor <;> nlinarith

end OMA.R_oeis_a072105_R2_H2_R1
