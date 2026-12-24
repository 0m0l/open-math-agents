import OMAReductions.R_oeis_a319012_R1_H2_R1_H1_R1
import Mathlib

namespace A319Aux

/-- Trial division by `2 ≤ d ≤ 46`, exact for `n < 2209`. -/
def isPrimeS (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 47).all (fun d => decide (d < 2) || decide (d = n) || decide (n % d ≠ 0))

lemma isPrimeS_iff (n : ℕ) (hn : n < 2209) : isPrimeS n = true ↔ n.Prime := by
  unfold isPrimeS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hn0 : 0 < n := by omega
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
    have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hlt : n.minFac < 47 := by
      by_contra hge
      push_neg at hge
      have h47 : 47 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
      have h47' : (2209 : ℕ) = 47 ^ 2 := by norm_num
      linarith
    have hne : n.minFac ≠ n := by
      intro he
      exact hnp (he ▸ Nat.minFac_prime (by omega))
    rcases h n.minFac hlt with (h1 | h1) | h1
    · omega
    · exact hne h1
    · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    by_cases hdn : d = n
    · exact Or.inl (Or.inr hdn)
    refine Or.inr (fun hmod => ?_)
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · exact hdn h1

lemma count_eq (n : ℕ) (hn : n ≤ 2209) :
    Nat.count Nat.Prime n = Nat.count (fun k => isPrimeS k = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr (fun x hx => ?_)
  rw [Finset.mem_range] at hx
  exact (isPrimeS_iff x (by omega)).symm

lemma nth_of (q c : ℕ) (hq : Nat.Prime q) (hle : q ≤ 2209)
    (hc : Nat.count (fun k => isPrimeS k = true) q = c) : Nat.nth Nat.Prime c = q := by
  rw [← hc, ← count_eq q hle]
  exact Nat.nth_count hq

lemma p0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_of 2 0 (by norm_num) (by norm_num) (by decide +kernel)

lemma p19 : Nat.nth Nat.Prime 19 = 71 :=
  nth_of 71 19 (by norm_num) (by norm_num) (by decide +kernel)

lemma p38 : Nat.nth Nat.Prime 38 = 167 :=
  nth_of 167 38 (by norm_num) (by norm_num) (by decide +kernel)

lemma p57 : Nat.nth Nat.Prime 57 = 271 :=
  nth_of 271 57 (by norm_num) (by norm_num) (by decide +kernel)

lemma p76 : Nat.nth Nat.Prime 76 = 389 :=
  nth_of 389 76 (by norm_num) (by norm_num) (by decide +kernel)

lemma p95 : Nat.nth Nat.Prime 95 = 503 :=
  nth_of 503 95 (by norm_num) (by norm_num) (by decide +kernel)

lemma p114 : Nat.nth Nat.Prime 114 = 631 :=
  nth_of 631 114 (by norm_num) (by norm_num) (by decide +kernel)

lemma p133 : Nat.nth Nat.Prime 133 = 757 :=
  nth_of 757 133 (by norm_num) (by norm_num) (by decide +kernel)

lemma p152 : Nat.nth Nat.Prime 152 = 883 :=
  nth_of 883 152 (by norm_num) (by norm_num) (by decide +kernel)

lemma p171 : Nat.nth Nat.Prime 171 = 1021 :=
  nth_of 1021 171 (by norm_num) (by norm_num) (by decide +kernel)

lemma p190 : Nat.nth Nat.Prime 190 = 1153 :=
  nth_of 1153 190 (by norm_num) (by norm_num) (by decide +kernel)

lemma p209 : Nat.nth Nat.Prime 209 = 1291 :=
  nth_of 1291 209 (by norm_num) (by norm_num) (by decide +kernel)

lemma p228 : Nat.nth Nat.Prime 228 = 1447 :=
  nth_of 1447 228 (by norm_num) (by norm_num) (by decide +kernel)

lemma p247 : Nat.nth Nat.Prime 247 = 1571 :=
  nth_of 1571 247 (by norm_num) (by norm_num) (by decide +kernel)

lemma p266 : Nat.nth Nat.Prime 266 = 1709 :=
  nth_of 1709 266 (by norm_num) (by norm_num) (by decide +kernel)

lemma p285 : Nat.nth Nat.Prime 285 = 1871 :=
  nth_of 1871 285 (by norm_num) (by norm_num) (by decide +kernel)

lemma p304 : Nat.nth Nat.Prime 304 = 2011 :=
  nth_of 2011 304 (by norm_num) (by norm_num) (by decide +kernel)

lemma p323 : Nat.nth Nat.Prime 323 = 2143 :=
  nth_of 2143 323 (by norm_num) (by norm_num) (by decide +kernel)

/-- The eighteen summands of `a 18`. -/
def vals : List ℕ := [2, 71, 167, 271, 389, 503, 631, 757, 883, 1021, 1153, 1291, 1447, 1571, 1709, 1871, 2011, 2143]

lemma summand (i : ℕ) (hi : i ∈ Finset.Icc 1 18) :
    Nat.nth Nat.Prime (18 * (i - 1) + i - 1) = vals.getD (i - 1) 0 := by
  rw [Finset.mem_Icc] at hi
  obtain ⟨h1, h2⟩ := hi
  interval_cases i
  · first
      | exact p0
      | (norm_num [vals]; exact p0)
  · first
      | exact p19
      | (norm_num [vals]; exact p19)
  · first
      | exact p38
      | (norm_num [vals]; exact p38)
  · first
      | exact p57
      | (norm_num [vals]; exact p57)
  · first
      | exact p76
      | (norm_num [vals]; exact p76)
  · first
      | exact p95
      | (norm_num [vals]; exact p95)
  · first
      | exact p114
      | (norm_num [vals]; exact p114)
  · first
      | exact p133
      | (norm_num [vals]; exact p133)
  · first
      | exact p152
      | (norm_num [vals]; exact p152)
  · first
      | exact p171
      | (norm_num [vals]; exact p171)
  · first
      | exact p190
      | (norm_num [vals]; exact p190)
  · first
      | exact p209
      | (norm_num [vals]; exact p209)
  · first
      | exact p228
      | (norm_num [vals]; exact p228)
  · first
      | exact p247
      | (norm_num [vals]; exact p247)
  · first
      | exact p266
      | (norm_num [vals]; exact p266)
  · first
      | exact p285
      | (norm_num [vals]; exact p285)
  · first
      | exact p304
      | (norm_num [vals]; exact p304)
  · first
      | exact p323
      | (norm_num [vals]; exact p323)

lemma sum_vals : (∑ i ∈ Finset.Icc 1 18, vals.getD (i - 1) 0) = 17891 := by
  decide +kernel

lemma a18 : OMA.S_oeis_a319012.a 18 = 17891 := by
  unfold OMA.S_oeis_a319012.a
  rw [Finset.sum_congr rfl summand, sum_vals]

lemma not_sq : ¬ IsSquare (17891 : ℕ) := by
  rintro ⟨r, hr⟩
  rcases Nat.lt_or_ge r 134 with h | h
  · have h' : r ≤ 133 := by omega
    nlinarith
  · nlinarith

end A319Aux

theorem OMA.solution : OMA.R_oeis_a319012_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a319012_R1_H2_R1_H1_R1.H1
  intro n _ _ hn
  subst hn
  rw [A319Aux.a18]
  exact A319Aux.not_sq
