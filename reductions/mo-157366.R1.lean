import OMAStatements.S_mo_157366

/-! Reduction for MathOverflow 157366. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_157366_R1

open OMA.S_mo_157366 (primorial' S)

private theorem card_primorial_divisors (M : ℕ) : (primorial' M).divisors.card = 2 ^ M := by
  induction M with
  | zero => simp [primorial']
  | succ M ih =>
    have hp := Nat.prime_nth_prime M
    have hc : Nat.Coprime (primorial' M) (Nat.nth Nat.Prime M) := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      unfold primorial'
      apply hp.prime.not_dvd_finsetProd
      intro i hi hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime i)).mp hd
      have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Finset.mem_range.mp hi)
      exact (ne_of_lt hm) he.symm
    have hcard : (Nat.nth Nat.Prime M).divisors.card = 2 := by
      rw [hp.divisors]
      simp [Ne.symm hp.ne_one]
    have hsucc : primorial' (M + 1) = primorial' M * Nat.nth Nat.Prime M := by
      simp only [primorial', Finset.prod_range_succ]
    rw [hsucc, hc.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
      ih, hcard, pow_succ]

/-- For `0 < v < u`, the relative integer gap controls the reciprocal log gap. -/
private theorem log_gap_bound {u v : ℕ} (hv : 0 < v) (hvu : v < u) {B : ℝ}
    (hB : (v : ℝ) ≤ B * ((u : ℝ) - v)) :
    1 / (Real.log u - Real.log v) ≤ B + 1 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hu' : (0 : ℝ) < u := by exact_mod_cast hv.trans hvu
  have hvu' : (v : ℝ) < u := by exact_mod_cast hvu
  have hg : 0 < (u : ℝ) - v := sub_pos.mpr hvu'
  have hlog : ((u : ℝ) - v) / u ≤ Real.log u - Real.log v := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hu' hv')
    rw [inv_div, Real.log_div hu'.ne' hv'.ne'] at h
    simpa only [sub_div, div_self hu'.ne'] using h
  calc
    1 / (Real.log u - Real.log v) ≤ 1 / (((u : ℝ) - v) / u) :=
      one_div_le_one_div_of_le (div_pos hg hu') hlog
    _ = (u : ℝ) / ((u : ℝ) - v) := by rw [one_div_div]
    _ ≤ B + 1 := (div_le_iff₀ hg).2 (by nlinarith only [hB])

/-- Cancel the gcd and order the two entries without changing the absolute log gap. -/
private theorem reduced_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let u := max a b / Nat.gcd a b
    let v := min a b / Nat.gcd a b
    0 < v ∧ v < u ∧ u ∣ max a b ∧ v ∣ min a b ∧ Nat.Coprime u v ∧
      |Real.log a - Real.log b| = Real.log u - Real.log v := by
  wlog hlt : b < a generalizing a b with ih
  · have hab : a < b := lt_of_le_of_ne (le_of_not_gt hlt) hne
    simpa only [max_comm b a, min_comm b a, Nat.gcd_comm b a, abs_sub_comm (Real.log b)]
      using ih hb ha hne.symm hab
  simp only [max_eq_left hlt.le, min_eq_right hlt.le]
  let g := Nat.gcd a b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hua : u * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hvb : v * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hv : 0 < v := by
    by_contra! hn
    have he : v = 0 := Nat.le_antisymm hn (Nat.zero_le v)
    rw [he, zero_mul] at hvb
    exact hb.ne' hvb.symm
  have hvu : v < u := by
    by_contra! hn
    have := Nat.mul_le_mul_right g hn
    omega
  refine ⟨hv, hvu, ⟨g, hua.symm⟩, ⟨g, hvb.symm⟩,
    Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hu' : (0 : ℝ) < u := by exact_mod_cast hv.trans hvu
  have ha' : (a : ℝ) = (u : ℝ) * g := by exact_mod_cast hua.symm
  have hb' : (b : ℝ) = (v : ℝ) * g := by exact_mod_cast hvb.symm
  have hab' : (b : ℝ) < a := by exact_mod_cast hlt
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hb) hab'.le)),
    ha', hb', Real.log_mul hu'.ne' hg'.ne', Real.log_mul hv'.ne' hg'.ne']
  ring

private theorem filtered_sum_bound (M : ℕ) (p : ℕ → ℕ → Prop)
    [∀ a b, Decidable (p a b)] {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ (primorial' M).divisors, ∀ b ∈ (primorial' M).divisors.erase a,
      p a b → 1 / |Real.log a - Real.log b| ≤ B) :
    (∑ a ∈ (primorial' M).divisors, ∑ b ∈ ((primorial' M).divisors.erase a).filter (p a),
      1 / |Real.log a - Real.log b|) ≤ ((2 : ℝ) ^ M) ^ 2 * B := by
  let D := (primorial' M).divisors
  have hD : (D.card : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast card_primorial_divisors M
  calc
    _ ≤ ∑ a ∈ D, (D.card : ℝ) * B := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ ∑ b ∈ (D.erase a).filter (p a), B := by
          apply Finset.sum_le_sum
          intro b hb
          exact h a ha b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
        _ ≤ (D.card : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast Finset.card_le_card
            ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
    _ = ((2 : ℝ) ^ M) ^ 2 * B := by
      rw [Finset.sum_const, nsmul_eq_mul, hD, pow_two, mul_assoc]

/-- The contribution of ratios with smaller reduced entry at most `2^M`. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    (∑ a ∈ (primorial' M).divisors,
      ∑ b ∈ ((primorial' M).divisors.erase a).filter
          (fun b => min a b / Nat.gcd a b ≤ (2 : ℕ) ^ M),
        1 / |Real.log a - Real.log b|) ≤ ((2 : ℝ) ^ M) ^ 2 * ((2 : ℝ) ^ M + 1)

/-- The remaining arithmetic separation problem: only coprime divisor pairs with
both entries above `2^M` need a uniform lower bound on their relative gap. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ M u v : ℕ, 1 ≤ M → (2 : ℕ) ^ M < v → v < u →
    u ∣ primorial' M → v ∣ primorial' M → Nat.Coprime u v →
    v ≤ ((2 : ℕ) ^ M) ^ k * (u - v)

/-- A proof of the small-reduced-entry part; no separation conjecture is needed. -/
theorem small_reduced_entries : H1 := by
  intro M _
  apply filtered_sum_bound M _ (by positivity)
  intro a ha b hb hsmall
  obtain ⟨hv, hvu, _, _, _, hlog⟩ := reduced_pair (Nat.pos_of_mem_divisors ha)
    (Nat.pos_of_mem_divisors (Finset.mem_erase.mp hb).2) (Finset.mem_erase.mp hb).1.symm
  let u := max a b / Nat.gcd a b
  let v := min a b / Nat.gcd a b
  change v ≤ (2 : ℕ) ^ M at hsmall
  have hs : (v : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hsmall
  have hgap : (1 : ℝ) ≤ (u : ℝ) - v := by
    have h : v + 1 ≤ u := hvu
    have h' : (v : ℝ) + 1 ≤ u := by exact_mod_cast h
    linarith
  rw [hlog]
  apply log_gap_bound hv hvu
  exact hs.trans (le_mul_of_one_le_right (by positivity) hgap)

/-- Combine the elementary small-entry estimate with the large-entry separation hypothesis. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_157366.main := by
  intro hsmall hsep
  obtain ⟨k, hk⟩ := hsep
  refine ⟨((k + 4 : ℕ) : ℝ), ?_⟩
  intro M hM
  let x : ℝ := (2 : ℝ) ^ M
  let D := (primorial' M).divisors
  let p (a b : ℕ) : Prop := min a b / Nat.gcd a b ≤ (2 : ℕ) ^ M
  have hS : S M =
      (∑ a ∈ D, ∑ b ∈ (D.erase a).filter (p a), 1 / |Real.log a - Real.log b|) +
      (∑ a ∈ D, ∑ b ∈ (D.erase a).filter (fun b => ¬ p a b),
        1 / |Real.log a - Real.log b|) := by
    rw [S, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlarge := filtered_sum_bound M (fun a b => ¬ p a b) (B := x ^ k + 1)
    (by dsimp [x]; positivity) (by
      intro a ha b hb hlarge
      have hb' := (Finset.mem_erase.mp hb).2
      obtain ⟨hv, hvu, hdu, hdv, hcop, hlog⟩ := reduced_pair (Nat.pos_of_mem_divisors ha)
        (Nat.pos_of_mem_divisors hb') (Finset.mem_erase.mp hb).1.symm
      let u := max a b / Nat.gcd a b
      let v := min a b / Nat.gcd a b
      have hdmax : max a b ∣ primorial' M := by
        rcases le_total a b with hab | hba
        · simpa only [max_eq_right hab] using Nat.dvd_of_mem_divisors hb'
        · simpa only [max_eq_left hba] using Nat.dvd_of_mem_divisors ha
      have hdmin : min a b ∣ primorial' M := by
        rcases le_total a b with hab | hba
        · simpa only [min_eq_left hab] using Nat.dvd_of_mem_divisors ha
        · simpa only [min_eq_right hba] using Nat.dvd_of_mem_divisors hb'
      have hvl : (2 : ℕ) ^ M < v := lt_of_not_ge hlarge
      have hgap := hk M u v hM hvl hvu (hdu.trans hdmax) (hdv.trans hdmin) hcop
      have hreal : (v : ℝ) ≤ x ^ k * ((u : ℝ) - v) := by
        dsimp [x]
        rw [← Nat.cast_sub hvu.le]
        exact_mod_cast hgap
      rw [hlog]
      exact log_gap_bound hv hvu hreal)
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp (j : ℕ) (hj : j ≤ k + 2) : x ^ j ≤ x ^ (k + 2) := pow_le_pow_right₀ hx hj
  have h1 : x ≤ x ^ (k + 2) := by simpa only [pow_one] using hp 1 (by omega)
  have hk' : x ^ k ≤ x ^ (k + 2) := hp k (by omega)
  rw [Real.rpow_natCast, hS]
  calc
    _ ≤ x ^ 2 * (x + 1) + x ^ 2 * (x ^ k + 1) := add_le_add (hsmall M hM) hlarge
    _ ≤ x ^ 2 * (4 * x ^ (k + 2)) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      linarith [hx.trans h1]
    _ = 4 * x ^ (k + 4) := by rw [show k + 4 = 2 + (k + 2) by omega, pow_add]; ring
    _ ≤ ((k + 4 : ℕ) : ℝ) * x ^ (k + 4) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [x]; positivity)
      exact_mod_cast (show 4 ≤ k + 4 by omega)

end OMA.R_mo_157366_R1
