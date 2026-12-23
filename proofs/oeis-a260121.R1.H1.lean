import OMAReductions.R_oeis_a260121_R1

namespace P22A

def nd (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d*d then true else if n % d = 0 then false else nd n f (d+2)

def isP (n : ℕ) : Bool := decide (n = 2) || (decide (2 ≤ n) && decide (n % 2 = 1) && nd n n 3)

def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => cnt a l + (if isP (a+l) then 1 else 0)

theorem nd_true {n : ℕ} : ∀ f d, nd n f d = true →
    ∀ m, d ≤ m → m < d + 2*f → m % 2 = d % 2 → m*m ≤ n → n % m ≠ 0
  | 0, d, _, m, h1, h2, _, _ => by omega
  | f+1, d, h, m, h1, h2, hm, h3 => by
    simp only [nd] at h
    split_ifs at h with ha hb
    · have := Nat.mul_le_mul h1 h1
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact hb
      · exact nd_true f (d+2) h m (by omega) (by omega) (by omega) h3

theorem nd_false {n : ℕ} : ∀ f d, nd n f d = false → ∃ m, d ≤ m ∧ m*m ≤ n ∧ n % m = 0
  | 0, d, h => by simp [nd] at h
  | f+1, d, h => by
    simp only [nd] at h
    split_ifs at h with ha hb
    · exact ⟨d, le_refl d, by omega, hb⟩
    · obtain ⟨m, h1, h2, h3⟩ := nd_false f (d+2) h
      exact ⟨m, by omega, h2, h3⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨h2, hodd⟩, h⟩
    · subst h; exact Nat.prime_two
    by_contra hp
    have hn1 : n ≠ 1 := by omega
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hmp := Nat.minFac_prime hn1
    have hd := Nat.minFac_dvd n
    have h2m := hmp.two_le
    have hmo : n.minFac % 2 = 1 := by
      rcases Nat.even_or_odd n.minFac with he | ho
      · exact absurd (Nat.mod_eq_zero_of_dvd (dvd_trans (even_iff_two_dvd.1 he) hd)) (by omega)
      · exact Nat.odd_iff.1 ho
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    exact nd_true n 3 h n.minFac (by omega) (by omega) (by omega)
      (by rw [pow_two] at hsq; exact hsq) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    simp only [isP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hp.eq_two_or_odd with h | hodd
    · exact Or.inl h
    right
    refine ⟨⟨hp.two_le, hodd⟩, ?_⟩
    cases hb : nd n n 3 with
    | true => rfl
    | false =>
      obtain ⟨m, h1, h2, h3⟩ := nd_false n 3 hb
      rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h3) with h | h
      · omega
      · subst h
        have := hp.two_le
        have := Nat.mul_le_mul (le_refl m) this
        omega

theorem count_eq (n : ℕ) : Nat.count Nat.Prime n = cnt 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, ih, cnt, Nat.zero_add]
    by_cases h : n.Prime
    · rw [if_pos h, if_pos ((isP_iff n).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((isP_iff n).1 h'))]

theorem cnt_add (a b : ℕ) : cnt 0 (a+b) = cnt 0 a + cnt a b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, cnt, ih, cnt, Nat.zero_add, Nat.add_assoc]

theorem nth_of (n m : ℕ) (h1 : isP n = true) (h2 : cnt 0 n = m) : Nat.nth Nat.Prime m = n := by
  rw [← h2, ← count_eq]
  exact Nat.nth_count ((isP_iff n).1 h1)

set_option maxHeartbeats 0 in
theorem big : cnt 0 49727 = 5105 := by
  have e : (49727:ℕ) = 5000+5000+5000+5000+5000+5000+5000+5000+5000+4727 := by norm_num
  rw [e, cnt_add, cnt_add, cnt_add, cnt_add, cnt_add, cnt_add, cnt_add, cnt_add, cnt_add]
  have c1 : cnt 0 5000 = 669 := by decide +kernel
  have c2 : cnt 5000 5000 = 560 := by decide +kernel
  have c3 : cnt 10000 5000 = 525 := by decide +kernel
  have c4 : cnt 15000 5000 = 508 := by decide +kernel
  have c5 : cnt 20000 5000 = 500 := by decide +kernel
  have c6 : cnt 25000 5000 = 483 := by decide +kernel
  have c7 : cnt 30000 5000 = 487 := by decide +kernel
  have c8 : cnt 35000 5000 = 471 := by decide +kernel
  have c9 : cnt 40000 5000 = 472 := by decide +kernel
  have c10 : cnt 45000 4727 = 430 := by decide +kernel
  norm_num only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

end P22A

open OMA.S_oeis_a260121 in
theorem OMA.solution : OMA.R_oeis_a260121_R1.H1 := by
  intro n h0 h6
  interval_cases n
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    simp only [pr]
    rw [P22A.nth_of 2 0 (by decide +kernel) (by decide +kernel)]
    norm_num
  · refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    simp only [pr]
    rw [P22A.nth_of 3 1 (by decide +kernel) (by decide +kernel),
      P22A.nth_of 7 3 (by decide +kernel) (by decide +kernel)]
    norm_num
  · refine ⟨1, 3, by norm_num, by norm_num, ?_⟩
    simp only [pr]
    rw [P22A.nth_of 5 2 (by decide +kernel) (by decide +kernel),
      P22A.nth_of 23 8 (by decide +kernel) (by decide +kernel)]
    norm_num
  · refine ⟨2, 18, by norm_num, by norm_num, ?_⟩
    simp only [pr]
    rw [P22A.nth_of 19 7 (by decide +kernel) (by decide +kernel),
      P22A.nth_of 359 71 (by decide +kernel) (by decide +kernel)]
    norm_num
  · refine ⟨4, 135, by norm_num, by norm_num, ?_⟩
    simp only [pr]
    rw [P22A.nth_of 71 19 (by decide +kernel) (by decide +kernel),
      P22A.nth_of 5039 674 (by decide +kernel) (by decide +kernel)]
    norm_num
  · refine ⟨8, 851, by norm_num, by norm_num, ?_⟩
    simp only [pr]
    rw [P22A.nth_of 223 47 (by decide +kernel) (by decide +kernel),
      P22A.nth_of 49727 5105 (by decide +kernel) P22A.big]
    norm_num
