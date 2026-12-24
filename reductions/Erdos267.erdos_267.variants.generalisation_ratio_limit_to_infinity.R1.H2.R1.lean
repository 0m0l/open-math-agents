import OMAReductions.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1

open Filter Finset
open OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1

namespace OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1_H2_R1

/- The Fibonacci addition formula gives F_(u+v+1) ≥ F_(u+1) F_(v+1).
Induction therefore suffices for the following denominator estimate, including zero indices. -/
def H1 : Prop :=
  ∀ (n : ℕ → ℕ) (K : ℕ),
    (∏ k ∈ range (K + 1), max 1 (Nat.fib (n k))) ≤
      Nat.fib ((∑ k ∈ range (K + 1), n k) + 1)

/-- Finite escape problem. Under the sharper jump cap, every rational must
escape at least one of the closed intervals enclosing the sum. -/
def H2 : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n →
    Tendsto (fun k => (n (k + 1) / k.succ : ℝ)) atTop atTop →
    (∀ c : ℝ, 1 < c → ∃ᶠ k in atTop, (n (k + 1) : ℝ) < c * n k) →
    (∃ C : ℕ, ∀ k, n (k + 1) ≤ (∑ j ∈ range (k + 1), n j) + C) →
    ∀ r : ℚ, ∃ K : ℕ, 2 ≤ n (K + 1) ∧
      let P := ∑ j ∈ range (K + 1), 1 / (Nat.fib (n j) : ℝ)
      (r : ℝ) < P ∨ P + 3 / Nat.fib (n (K + 1)) < (r : ℝ)

theorem jump (h : H1) (n : ℕ → ℕ) (hn : StrictMono n)
    (hjump : ∀ C : ℕ, ∃ K, ∑ k ∈ range (K + 1), n k + C < n (K + 1)) :
    Irrational (∑' k, 1 / (Nat.fib (n k) : ℝ)) := by
  rintro ⟨r, hr⟩
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (3 * (r.den : ℝ)) (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨K, hK⟩ := hjump (m + 2)
  set s := ∑ k ∈ range (K + 1), n k with hs
  set L : ℕ := ∏ k ∈ range (K + 1), max 1 (Nat.fib (n k)) with hL
  have hL1 : 1 ≤ L := Finset.one_le_prod' (fun k _ => le_max_left _ _)
  have hL2 : (L : ℝ) ≤ Nat.fib (s + 2) := by
    exact_mod_cast (h n K).trans (Nat.fib_mono (show s + 1 ≤ s + 2 by omega))
  -- the partial sum times L is an integer
  obtain ⟨z, hz⟩ : ∃ z : ℕ, (L : ℝ) * ∑ k ∈ range (K + 1), 1 / (Nat.fib (n k) : ℝ) = z := by
    refine ⟨∑ k ∈ range (K + 1), (if Nat.fib (n k) = 0 then 0 else L / Nat.fib (n k)), ?_⟩
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    by_cases h0 : Nat.fib (n k) = 0
    · simp [h0]
    · rw [if_neg h0]
      have hdvd : Nat.fib (n k) ∣ L := by
        have : max 1 (Nat.fib (n k)) = Nat.fib (n k) := max_eq_right (Nat.one_le_iff_ne_zero.mpr h0)
        rw [← this]
        exact Finset.dvd_prod_of_mem _ hk
      rw [Nat.cast_div hdvd (by exact_mod_cast h0)]
      ring
  -- split the sum
  have hsum := (summable_inv_fib n hn).sum_add_tsum_nat_add (K + 1)
  set T := ∑' i, 1 / (Nat.fib (n (i + (K + 1))) : ℝ) with hT
  have hnK : 2 ≤ n (K + 1) := by omega
  have hTpos : 0 < T := by
    have hs' := (summable_nat_add_iff (K + 1)).mpr (summable_inv_fib n hn)
    refine hs'.tsum_pos (fun _ => by positivity) 0 ?_
    have h := fib_ge_pow hnK
    have : (0 : ℝ) < ((3 : ℝ) / 2) ^ (n (K + 1) - 2) := by positivity
    simp only [zero_add]
    exact one_div_pos.mpr (by linarith)
  have hTle := tail_le n hn K hnK
  -- the integer den * L * T
  have hint : (r.den : ℝ) * L * T = ((r.num * L - r.den * z : ℤ) : ℝ) := by
    have hr' : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    have hS : ∑' k, 1 / (Nat.fib (n k) : ℝ) = ∑ k ∈ range (K + 1), 1 / (Nat.fib (n k) : ℝ) + T :=
      hsum.symm
    have hT' : T = r - ∑ k ∈ range (K + 1), 1 / (Nat.fib (n k) : ℝ) := by
      rw [hr, hS]; ring
    push_cast
    rw [hT', mul_sub, ← hz, hr']
    field_simp
  have hwpos : (0 : ℝ) < (r.den : ℝ) * L * T := by positivity
  have hw1 : (1 : ℝ) ≤ (r.den : ℝ) * L * T := by
    rw [hint] at hwpos ⊢
    have : (0 : ℤ) < r.num * L - r.den * z := by exact_mod_cast hwpos
    exact_mod_cast this
  have hpow : (Nat.fib (s + 2) : ℝ) * ((3 : ℝ) / 2) ^ m ≤ Nat.fib (n (K + 1)) := by
    rw [mul_comm]
    refine (fib_add_ge (show 2 ≤ s + 2 by omega) m).trans ?_
    exact_mod_cast Nat.fib_mono (show s + 2 + m ≤ n (K + 1) by omega)
  have h2s : (0 : ℝ) < Nat.fib (s + 2) := by
    exact_mod_cast Nat.fib_pos.mpr (show 0 < s + 2 by omega)
  have hbound : (r.den : ℝ) * L * T ≤ 3 * r.den / ((3 : ℝ) / 2) ^ m := by
    have hm0 : (0 : ℝ) < ((3 : ℝ) / 2) ^ m := by positivity
    calc (r.den : ℝ) * L * T ≤ r.den * (Nat.fib (s + 2) : ℝ) * (3 / Nat.fib (n (K + 1))) := by
          gcongr
      _ ≤ r.den * (Nat.fib (s + 2) : ℝ) * (3 / ((Nat.fib (s + 2) : ℝ) * ((3 : ℝ) / 2) ^ m)) := by
          gcongr
      _ = 3 * r.den / ((3 : ℝ) / 2) ^ m := by
          field_simp
  have hlt : 3 * (r.den : ℝ) / ((3 : ℝ) / 2) ^ m < 1 := by
    rw [div_lt_one (by positivity)]
    exact hm
  linarith

theorem main : H1 → H2 → OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1.H2 := by
  intro hprod hescape n hn hlim hslow _
  by_cases hj : ∀ C : ℕ, ∃ K, (∑ k ∈ range (K + 1), n k) + C < n (K + 1)
  · exact jump hprod n hn hj
  push Not at hj
  rintro ⟨r, hr⟩
  obtain ⟨K, hK, hout⟩ := hescape n hn hlim hslow hj r
  have he := (summable_inv_fib n hn).sum_add_tsum_nat_add (K + 1)
  have ht := tail_le n hn K hK
  have hp : 0 ≤ ∑' i, 1 / (Nat.fib (n (i + (K + 1))) : ℝ) :=
    tsum_nonneg (fun _ => by positivity)
  rw [hr, ← he] at hout
  dsimp only at hout
  rcases hout with hlt | hgt
  · exact (not_lt_of_ge (le_add_of_nonneg_right hp)) hlt
  · exact (not_lt_of_ge (add_le_add_right ht _)) hgt

end OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1_H2_R1
