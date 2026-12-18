import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1

/-!
For `k < n ≤ k²`, an integer in `(n,n+k]` has at most one distinct prime
divisor greater than `k`. Counting multiples of each such prime therefore
gives an exact sum of differences of integer quotients. The moving Dickman
profile in this range is `log (log n / log k)`.
-/

open Filter MeasureTheory
open scoped BigOperators

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2

private theorem count_multiples (n k p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 k).filter (fun i => p ∣ n + i)).card = (n + k) / p - n / p := by
  classical
  rw [← Nat.card_Ioc]
  refine Finset.card_bij (fun i _ => (n + i) / p) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hdi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
    have hmul := Nat.div_mul_cancel hdi
    exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by omega),
      Nat.div_le_div_right (by omega)⟩
  · intro i hi j hj hij
    change (n + i) / p = (n + j) / p at hij
    have hmi := Nat.div_mul_cancel (Finset.mem_filter.mp hi).2
    have hmj := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
    rw [hij] at hmi
    omega
  · intro j hj
    obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ioc.mp hj
    have hlo := (Nat.div_lt_iff_lt_mul hp).mp hj₀
    have hhi := (Nat.le_div_iff_mul_le hp).mp hj₁
    have hsum : n + (j * p - n) = j * p := by omega
    refine ⟨j * p - n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [hsum]
      exact dvd_mul_left _ _
    · rw [hsum]
      exact Nat.mul_div_cancel j hp

private theorem count_large_primes {n k : ℕ} (hkn : k < n) (hk : 2 ≤ k) (hn : n ≤ k ^ 2) :
    Erdos1184.f n k = ∑ p ∈ (Finset.Ioc k (n + k)).filter Nat.Prime, ((n + k) / p - n / p) := by
  classical
  let P := (Finset.Ioc k (n + k)).filter Nat.Prime
  let hits := fun p : ℕ => (Finset.Icc 1 k).filter (fun i => p ∣ n + i)
  have hcover : (Finset.Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac) = P.biUnion hits := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi, hiBig⟩ := Finset.mem_filter.mp hi
      have hni : 1 < n + i := by omega
      have hprime := Nat.prime_maxPrimeFac_of_one_lt _ hni
      have hmax : (n + i).maxPrimeFac ≤ n + i := Nat.le_of_dvd (by omega) Nat.maxPrimeFac_dvd
      have hik := (Finset.mem_Icc.mp hi).2
      refine Finset.mem_biUnion.mpr ⟨(n + i).maxPrimeFac, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hiBig, by omega⟩, hprime⟩
      · exact Finset.mem_filter.mpr ⟨hi, Nat.maxPrimeFac_dvd⟩
    · intro hi
      obtain ⟨p, hp, hi⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨hpInt, hpPrime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hpDvd⟩ := Finset.mem_filter.mp hi
      have hpBig := (Finset.mem_Ioc.mp hpInt).1
      exact Finset.mem_filter.mpr ⟨hi, hpBig.trans_le (Nat.le_maxPrimeFac (by omega) hpPrime hpDvd)⟩
  have hdisjoint : (P : Set ℕ).PairwiseDisjoint hits := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨hpInt, hpPrime⟩ := Finset.mem_filter.mp (show p ∈ P from hp)
    obtain ⟨hqInt, hqPrime⟩ := Finset.mem_filter.mp (show q ∈ P from hq)
    obtain ⟨hi, hpDvd⟩ := Finset.mem_filter.mp hi
    have hqDvd := (Finset.mem_filter.mp hj).2
    have hik := (Finset.mem_Icc.mp hi).2
    have hpOne : k + 1 ≤ p := Nat.succ_le_of_lt (Finset.mem_Ioc.mp hpInt).1
    have hqOne : k + 1 ≤ q := Nat.succ_le_of_lt (Finset.mem_Ioc.mp hqInt).1
    have hbound := Nat.mul_le_mul hpOne hqOne
    have hcop := (Nat.coprime_primes hpPrime hqPrime).mpr hpq
    have hprod := Nat.le_of_dvd (by omega : 0 < n + i) (hcop.mul_dvd_of_dvd_of_dvd hpDvd hqDvd)
    nlinarith only [hbound, hprod, hn, hik, hk]
  change ((Finset.Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac)).card =
    ∑ p ∈ P, ((n + k) / p - n / p)
  rw [hcover, Finset.card_biUnion hdisjoint]
  apply Finset.sum_congr rfl
  intro p hp
  exact count_multiples n k p (Finset.mem_filter.mp hp).2.pos

private theorem dickman_on_first_interval {ρ : ℝ → ℝ} (hρ : Erdos1184.IsDickman ρ)
    {a : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2) : ρ a = 1 - Real.log a := by
  let R : ℝ → ℝ := fun x => ρ (max x 0)
  have hR : Continuous R := continuousOn_univ.mp <|
    hρ.1.comp (continuous_id.max continuous_const).continuousOn (fun x _ => le_max_right x 0)
  have heqR (t : ℝ) (ht : 0 ≤ t) : R t = ρ t := by simp [R, max_eq_left ht]
  let I : ℝ → ℝ := fun t => 2 - t + ∫ x in (1 : ℝ)..t, R x
  have hI (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) : I t = t * ρ t := by
    have ht₀ : 0 ≤ t - 1 := by linarith [ht.1]
    have hL : (∫ x in (t - 1)..(1 : ℝ), R x) = 2 - t := by
      calc
        _ = ∫ _ in (t - 1)..(1 : ℝ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by linarith [ht.2] : t - 1 ≤ 1)] at hx
          have hx₀ := ht₀.trans hx.1
          rw [heqR x hx₀, hρ.2.1 x ⟨hx₀, hx.2⟩]
        _ = _ := by simp [intervalIntegral.integral_const] <;> ring
    have hE : (∫ x in (t - 1)..t, R x) = ∫ x in (t - 1)..t, ρ x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith : t - 1 ≤ t)] at hx
      exact heqR x (ht₀.trans hx.1)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hR.intervalIntegrable (t - 1) 1) (hR.intervalIntegrable 1 t)
    change 2 - t + (∫ x in (1 : ℝ)..t, R x) = t * ρ t
    rw [hρ.2.2 t ht.1, ← hE, ← hsplit, hL]
  let G : ℝ → ℝ := fun t => I t / t + Real.log t
  have hG (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) : HasDerivAt G 0 t := by
    have ht₀ : 0 < t := by linarith [ht.1]
    have hbase : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
      have h := (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
      rw [zero_sub] at h
      exact h
    have hDerivI : HasDerivAt I (R t - 1) t := by
      have hInt := (hR.integral_hasStrictDerivAt (1 : ℝ) t).hasDerivAt
      have h := hbase.add hInt
      rw [show -(1 : ℝ) + R t = R t - 1 by ring] at h
      exact h
    have hDerivG := (hDerivI.div (hasDerivAt_id t) ht₀.ne').add (Real.hasDerivAt_log ht₀.ne')
    change HasDerivAt G _ t at hDerivG
    change HasDerivAt G (((R t - 1) * t - I t * 1) / t ^ 2 + t⁻¹) t at hDerivG
    convert hDerivG using 1
    rw [heqR t ht₀.le, hI t ht]
    field_simp [ht₀.ne'] <;> ring
  have hcont : ContinuousOn G (Set.Icc (1 : ℝ) a) := by
    intro t ht
    exact (hG t ⟨ht.1, ht.2.trans ha₂⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (Set.Ioo (1 : ℝ) a) := by
    intro t ht
    exact (hG t ⟨ht.1.le, ht.2.le.trans ha₂⟩).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hSlope⟩ := exists_deriv_eq_slope G ha hcont hdiff
  rw [(hG t ⟨ht.1.le, ht.2.le.trans ha₂⟩).deriv] at hSlope
  have h₀ : a - 1 ≠ 0 := by linarith
  have hGOne : G 1 = 1 := by norm_num [G, I]
  have hGa : G a = G 1 := by
    field_simp [h₀] at hSlope
    linarith
  rw [hGOne] at hGa
  change I a / a + Real.log a = 1 at hGa
  rw [hI a ⟨ha.le, ha₂⟩] at hGa
  have hcancel : a * ρ a / a = ρ a := by
    field_simp [show a ≠ 0 by linarith] <;> ring
  rw [hcancel] at hGa
  linarith

/-- The prime-multiple sum in the range with at most one distinct large prime per integer. -/
def H1 : Prop :=
  ∀ b : ℕ, 0 < b → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ 2 →
    |((∑ p ∈ (Finset.Ioc k (n + k)).filter Nat.Prime, ((n + k) / p - n / p) : ℕ) : ℝ) / k -
      Real.log (Real.log (n : ℝ) / Real.log (k : ℝ))| ≤ 1 / (b : ℝ)

/-- The remaining polynomial ranges, above `k²`. -/
def H2 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → k ^ 2 < n → n ≤ k ^ M →
    |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤ 1 / (b : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H2 := by
  intro hlow hhigh ρ hρ M b hb
  filter_upwards [hlow b hb, hhigh ρ hρ M b hb, eventually_ge_atTop (2 : ℕ)] with k hL hH hk n hkn hn
  by_cases hn₂ : n ≤ k ^ 2
  · have hk₁ : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hk₀ : 0 < (k : ℝ) := by linarith
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    have hn₂' : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hn₂
    have hlog := Real.log_pos hk₁
    have hu : 1 < Real.log (n : ℝ) / Real.log (k : ℝ) := (lt_div_iff₀ hlog).mpr (by
      rw [one_mul]
      exact Real.log_lt_log hk₀ hkn')
    have hu₂ : Real.log (n : ℝ) / Real.log (k : ℝ) ≤ 2 := (div_le_iff₀ hlog).mpr (by
      calc
        _ ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log hn₀ hn₂'
        _ = _ := by norm_num [Real.log_pow])
    rw [count_large_primes hkn hk hn₂, dickman_on_first_interval hρ hu hu₂, sub_sub_cancel]
    exact hL n hkn hn₂
  · exact hH n hkn (lt_of_not_ge hn₂) hn

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2
