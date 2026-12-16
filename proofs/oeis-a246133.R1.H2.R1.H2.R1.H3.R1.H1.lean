import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-
Finite partition check for odd sums 3 <= D.sum <= 15:
bounding p < 1024 from prod_bound (P <= 4^15 < 1024^3 + 2), permuting D to
non-increasing order, and verifying all 388 partitions against primes in [5, 1021]
via a fast central-binomial lookup table and decide +kernel.
-/

private def cbFast : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 6 | 3 => 20 | 4 => 70 | 5 => 252
  | 6 => 924 | 7 => 3432 | 8 => 12870 | 9 => 48620 | 10 => 184756
  | 11 => 705432 | 12 => 2704156 | 13 => 10400600 | 14 => 40116600 | 15 => 155117520
  | n => Nat.centralBinom n

private lemma cbFast_eq (n : ℕ) (hn : n ≤ 15) : cbFast n = Nat.centralBinom n := by
  interval_cases n <;> decide +kernel

private def genParts : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | s + 1, mx =>
    (List.range (min (s + 1) mx)).flatMap fun k =>
      let a := k + 1
      (genParts (s + 1 - a) a).map (a :: ·)

private lemma mem_genParts : ∀ (s mx : ℕ) (D : List ℕ),
    D.Pairwise (· ≥ ·) → (∀ j ∈ D, 0 < j ∧ j ≤ mx) → D.sum = s →
    D ∈ genParts s mx := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro mx D hpair hmem hsum
    cases D with
    | nil =>
      simp only [List.sum_nil] at hsum
      subst hsum
      simp [genParts]
    | cons a r =>
      have ha : 0 < a ∧ a ≤ mx := hmem a (by simp)
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hsum_ar : a' + 1 + r.sum = s := by simpa [List.sum_cons] using hsum
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hpc := List.pairwise_cons.mp hpair
      have hr_mem : ∀ j ∈ r, 0 < j ∧ j ≤ a' + 1 := fun j hj =>
        ⟨(hmem j (by simp [hj])).1, hpc.1 j hj⟩
      have hr_in : r ∈ genParts (s' + 1 - (a' + 1)) (a' + 1) :=
        ih (s' + 1 - (a' + 1)) (by omega) (a' + 1) r hpc.2 hr_mem (by omega)
      simp only [genParts, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a', by omega, r, hr_in, rfl⟩

private def allParts : List (List ℕ) :=
  [3, 5, 7, 9, 11, 13, 15].flatMap fun s => genParts s s

private def primes5_1021 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
   409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
   641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
   881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021]

private def isSmallPrime (p : ℕ) : Bool :=
  2 ≤ p && (List.range 32).all (fun k => k < 2 || p ≤ k || !(p % k == 0))

private lemma primes_filter_ok :
    (List.range 1024).all (fun p => p < 5 || !isSmallPrime p || p ∈ primes5_1021) = true := by
  decide +kernel

private lemma prime_mem_primes5_1021 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hlt : p < 1024) :
    p ∈ primes5_1021 := by
  have hsp : isSmallPrime p = true := by
    simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨hp.two_le, fun k _ => ?_⟩
    by_cases hk2 : k < 2
    · left; left; exact hk2
    · by_cases hpk : p ≤ k
      · left; right; exact hpk
      · right
        rw [beq_eq_false_iff_ne]
        intro hmod
        have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega
  have hrow := List.all_eq_true.mp primes_filter_ok p (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hsp] at hrow
  rcases hrow with (h | h) | h
  · omega
  · simp at h
  · exact h

private def checkPart (D : List ℕ) : Bool :=
  let m := (D.map cbFast).prod - 2
  primes5_1021.all fun p =>
    m < p ^ 3 || !(m % (p ^ 3) == 0) || D.all (fun j => j % p == 0)

private lemma allParts_ok : allParts.all checkPart = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p hp h5 D hpos hlo hhi hodd hmod
  let D' : List ℕ := D.mergeSort (fun x y => decide (x ≥ y))
  have hperm : D'.Perm D := List.mergeSort_perm D _
  have hpair : D'.Pairwise (· ≥ ·) := by
    simpa [decide_eq_true_eq] using List.pairwise_mergeSort' (fun x y => decide (x ≥ y)) D
  have hsum_eq : D'.sum = D.sum := hperm.sum_eq
  have hpos' : ∀ j ∈ D', 0 < j := fun j hj => hpos j (hperm.mem_iff.mp hj)
  have hle_sum : ∀ j ∈ D', j ≤ D'.sum := fun j hj => List.le_sum_of_mem hj
  have hle15 : ∀ j ∈ D', j ≤ 15 := fun j hj => (hle_sum j hj).trans (by omega)
  have hprod_eq : (D'.map Nat.centralBinom).prod = (D.map Nat.centralBinom).prod :=
    (hperm.map Nat.centralBinom).prod_eq
  have hcb_eq : (D'.map cbFast).prod = (D'.map Nat.centralBinom).prod := by
    congr 1
    exact List.map_congr_left fun j hj => cbFast_eq j (hle15 j hj)
  obtain ⟨hlow, hhigh⟩ := OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1.prod_bound D'
  have h2pow : 8 ≤ 2 ^ D'.sum := by
    have : 2 ^ 3 ≤ 2 ^ D'.sum := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h4pow : 4 ^ D'.sum ≤ 4 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hm_pos : 0 < (D'.map cbFast).prod - 2 := by omega
  have hm_lt : (D'.map cbFast).prod - 2 < 1024 ^ 3 := by
    have h415 : 4 ^ 15 = 1024 ^ 3 := by decide
    omega
  have hmod' : (D'.map cbFast).prod ≡ 2 [MOD p ^ 3] := by
    rw [hcb_eq, hprod_eq]
    exact hmod
  have hdvd : p ^ 3 ∣ (D'.map cbFast).prod - 2 :=
    Nat.dvd_of_mod_eq_zero (by rw [Nat.sub_mod_eq_zero_of_mod_eq hmod'])
  have hp3_le : p ^ 3 ≤ (D'.map cbFast).prod - 2 := Nat.le_of_dvd hm_pos hdvd
  have hp_lt : p < 1024 := by
    by_contra! hge
    have : 1024 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hge 3
    omega
  have hp_mem : p ∈ primes5_1021 := prime_mem_primes5_1021 hp h5 hp_lt
  have hsum_mem : D'.sum ∈ [3, 5, 7, 9, 11, 13, 15] := by
    have hs : D'.sum = 3 ∨ D'.sum = 5 ∨ D'.sum = 7 ∨ D'.sum = 9 ∨
        D'.sum = 11 ∨ D'.sum = 13 ∨ D'.sum = 15 := by omega
    rcases hs with h | h | h | h | h | h | h <;> simp [h]
  have hD'_in : D' ∈ allParts := by
    simp only [allParts, List.mem_flatMap]
    refine ⟨D'.sum, hsum_mem, mem_genParts D'.sum D'.sum D' hpair ?_ rfl⟩
    exact fun j hj => ⟨hpos' j hj, hle_sum j hj⟩
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp allParts_ok D' hD'_in) p hp_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    beq_iff_eq] at hchk
  have hdvd_D' : ∀ j ∈ D', p ∣ j := by
    intro j hj
    rcases hchk with (h | h) | h
    · exact absurd h (not_lt_of_ge hp3_le)
    · simp only [Nat.mod_eq_zero_of_dvd hdvd, beq_self_eq_true, Bool.true_eq_false] at h
    · exact Nat.dvd_of_mod_eq_zero (h j hj)
  intro j hj
  exact hdvd_D' j (hperm.mem_iff.mpr hj)
