import OMAReductions.R_oeis_a339185_R1_H1_R1
-- Step oeis-a339185.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a339185.R1.H1.R1
-- Credit: @lennyRug
-- Explicit witnesses for n = 3..8. The index of each prime is certified through a Boolean
-- trial-division test pb (valid below 66^2) and a kernel evaluation of Nat.count; the number of
-- prime factors of each sum comes from an explicit factorisation and Nat.primeFactorsList_unique.

open OMA.S_oeis_a339185

namespace OMA.A339185Small

def pb (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ ∀ m ∈ List.range 66, m < 2 ∨ p < m * m ∨ p % m ≠ 0)

lemma pb_iff (p : ℕ) (hp : p < 4356) : pb p = true ↔ p.Prime := by
  unfold pb
  rw [decide_eq_true_iff, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm66 : m < 66 := by
      by_contra hge
      have h66 : 66 ≤ m := not_lt.mp hge
      have hbig : 66 * 66 ≤ m * m := Nat.mul_le_mul h66 h66
      omega
    rcases h m (List.mem_range.mpr hm66) with h1 | h1 | h1
    · omega
    · exact absurd hmm (not_le.mpr h1)
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · exact Or.inl h1
    · by_cases h3 : p < m * m
      · exact Or.inr (Or.inl h3)
      · refine Or.inr (Or.inr fun hmod => ?_)
        exact h m (by omega) (Nat.le_sqrt.mpr (not_lt.mp h3)) (Nat.dvd_of_mod_eq_zero hmod)

lemma count_eq (N : ℕ) (hN : N ≤ 4356) :
    Nat.count Nat.Prime N = Nat.count (fun p => pb p = true) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hk : k < 4356 := by omega
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : k.Prime
    · rw [if_pos h, if_pos ((pb_iff k hk).mpr h)]
    · rw [if_neg h, if_neg (fun hb => h ((pb_iff k hk).mp hb))]

lemma nthp (p k : ℕ) (hp : p < 4356) (hb : pb p = true)
    (hc : Nat.count (fun q => pb q = true) p = k) : Nat.nth Nat.Prime k = p := by
  rw [← hc, ← count_eq p hp.le]
  exact Nat.nth_count ((pb_iff p hp).mp hb)

set_option maxRecDepth 1000000 in
lemma n2 : Nat.nth Nat.Prime 2 = 5 :=
  nthp 5 2 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n3 : Nat.nth Nat.Prime 3 = 7 :=
  nthp 7 3 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n4 : Nat.nth Nat.Prime 4 = 11 :=
  nthp 11 4 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n5 : Nat.nth Nat.Prime 5 = 13 :=
  nthp 13 5 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n12 : Nat.nth Nat.Prime 12 = 41 :=
  nthp 41 12 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n13 : Nat.nth Nat.Prime 13 = 43 :=
  nthp 43 13 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n14 : Nat.nth Nat.Prime 14 = 47 :=
  nthp 47 14 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n15 : Nat.nth Nat.Prime 15 = 53 :=
  nthp 53 15 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n16 : Nat.nth Nat.Prime 16 = 59 :=
  nthp 59 16 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n28 : Nat.nth Nat.Prime 28 = 109 :=
  nthp 109 28 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n29 : Nat.nth Nat.Prime 29 = 113 :=
  nthp 113 29 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n30 : Nat.nth Nat.Prime 30 = 127 :=
  nthp 127 30 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n31 : Nat.nth Nat.Prime 31 = 131 :=
  nthp 131 31 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n32 : Nat.nth Nat.Prime 32 = 137 :=
  nthp 137 32 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n33 : Nat.nth Nat.Prime 33 = 139 :=
  nthp 139 33 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n34 : Nat.nth Nat.Prime 34 = 149 :=
  nthp 149 34 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n103 : Nat.nth Nat.Prime 103 = 569 :=
  nthp 569 103 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n104 : Nat.nth Nat.Prime 104 = 571 :=
  nthp 571 104 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n105 : Nat.nth Nat.Prime 105 = 577 :=
  nthp 577 105 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n106 : Nat.nth Nat.Prime 106 = 587 :=
  nthp 587 106 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n107 : Nat.nth Nat.Prime 107 = 593 :=
  nthp 593 107 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n108 : Nat.nth Nat.Prime 108 = 599 :=
  nthp 599 108 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n109 : Nat.nth Nat.Prime 109 = 601 :=
  nthp 601 109 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n110 : Nat.nth Nat.Prime 110 = 607 :=
  nthp 607 110 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n582 : Nat.nth Nat.Prime 582 = 4253 :=
  nthp 4253 582 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n583 : Nat.nth Nat.Prime 583 = 4259 :=
  nthp 4259 583 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n584 : Nat.nth Nat.Prime 584 = 4261 :=
  nthp 4261 584 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n585 : Nat.nth Nat.Prime 585 = 4271 :=
  nthp 4271 585 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n586 : Nat.nth Nat.Prime 586 = 4273 :=
  nthp 4273 586 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n587 : Nat.nth Nat.Prime 587 = 4283 :=
  nthp 4283 587 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n588 : Nat.nth Nat.Prime 588 = 4289 :=
  nthp 4289 588 (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w3 : (consecSum 32 3).primeFactorsList.length = 3 := by
  have hs : consecSum 32 3 = 425 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n32, n33, n34]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 425) (l := [5, 5, 17]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w4 : (consecSum 2 4).primeFactorsList.length = 4 := by
  have hs : consecSum 2 4 = 36 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n2, n3, n4, n5]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 36) (l := [2, 2, 3, 3]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w5 : (consecSum 12 5).primeFactorsList.length = 5 := by
  have hs : consecSum 12 5 = 243 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n12, n13, n14, n15, n16]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 243) (l := [3, 3, 3, 3, 3]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w6 : (consecSum 28 6).primeFactorsList.length = 6 := by
  have hs : consecSum 28 6 = 756 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n28, n29, n30, n31, n32, n33]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 756) (l := [2, 2, 3, 3, 3, 7]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w7 : (consecSum 582 7).primeFactorsList.length = 7 := by
  have hs : consecSum 582 7 = 29889 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n582, n583, n584, n585, n586, n587, n588]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 29889) (l := [3, 3, 3, 3, 3, 3, 41]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w8 : (consecSum 103 8).primeFactorsList.length = 8 := by
  have hs : consecSum 103 8 = 4704 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n103, n104, n105, n106, n107, n108, n109, n110]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 4704) (l := [2, 2, 2, 2, 2, 3, 7, 7]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

end OMA.A339185Small

open OMA.A339185Small in
theorem OMA.solution : OMA.R_oeis_a339185_R1_H1_R1.H1 := by
  intro n hn hn8
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨32, w3⟩
  · exact ⟨2, w4⟩
  · exact ⟨12, w5⟩
  · exact ⟨28, w6⟩
  · exact ⟨582, w7⟩
  · exact ⟨103, w8⟩
