import OMAStatements.S_arxiv_2210_11354
import Mathlib

namespace OMA.P_arxiv_2210_11354

open OMA.S_arxiv_2210_11354

lemma s_succ (k : ℕ) : s (k + 1) = s k * (s k - 1) + 1 := rfl

lemma two_le_s : ∀ k, 2 ≤ s k
  | 0 => le_refl _
  | k + 1 => by
    rw [s_succ]
    have h := two_le_s k
    have h1 : 1 ≤ s k - 1 := by omega
    have := Nat.mul_le_mul h h1
    omega

lemma s_sub_succ (k : ℕ) : s (k + 1) - 1 = s k * (s k - 1) := by
  rw [s_succ]; omega

lemma dvd_s_sub : ∀ n, ∀ i < n, s i ∣ s n - 1
  | 0 => by intro i hi; omega
  | n + 1 => by
    intro i hi
    rw [s_sub_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact Dvd.dvd.mul_left (dvd_s_sub n i h) _
    · subst h; exact dvd_mul_right _ _

lemma sum_div : ∀ n, ∑ i ∈ Finset.range n, (s n - 1) / s i = s n - 2
  | 0 => by simp [s]
  | n + 1 => by
    rw [Finset.sum_range_succ, s_sub_succ]
    have e : ∀ i ∈ Finset.range n, s n * (s n - 1) / s i = s n * ((s n - 1) / s i) := by
      intro i hi
      exact Nat.mul_div_assoc _ (dvd_s_sub n i (Finset.mem_range.mp hi))
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_div n,
      Nat.mul_div_cancel_left _ (by have := two_le_s n; omega), s_succ]
    have h2 := two_le_s n
    generalize s n = S at *
    obtain ⟨m, rfl⟩ : ∃ m, S = m + 2 := ⟨S - 2, by omega⟩
    have e1 : m + 2 - 2 = m := by omega
    have e2 : m + 2 - 1 = m + 1 := by omega
    rw [e1, e2]
    have e3 : (m + 2) * (m + 1) + 1 = (m + 2) * m + (m + 1) + 2 := by ring
    omega

lemma s_mod8 : ∀ k, s (2 * k + 1) % 8 = 3 ∧ s (2 * k + 2) % 8 = 7
  | 0 => by decide
  | k + 1 => by
    have ih := (s_mod8 k).2
    have h1 : s (2 * (k + 1) + 1) % 8 = 3 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, s_succ]
      have e : (s (2 * k + 2) - 1) % 8 = 6 := by omega
      rw [Nat.add_mod, Nat.mul_mod, ih, e]
    refine ⟨h1, ?_⟩
    rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, s_succ]
    have e : (s (2 * (k + 1) + 1) - 1) % 8 = 2 := by omega
    rw [Nat.add_mod, Nat.mul_mod, h1, e]

lemma seven_le_s : ∀ n, 2 ≤ n → 7 ≤ s n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [s_succ]
    have h1 : 1 ≤ s k - 1 := by omega
    have := Nat.mul_le_mul (le_refl (s k)) h1
    omega

lemma dvd_four_eq_one (h T : ℕ) (h4 : h ∣ 4) (hT : h ∣ T) (hodd : T % 2 = 1) : h = 1 := by
  have hle : h ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  interval_cases h
  · simp at h4
  · rfl
  · omega
  · norm_num at h4
  · omega

lemma a_lt (n i : ℕ) (hi : i < n) : a n i = (s n - 1) / s i * x n := by
  unfold a
  rw [if_pos hi, d, Nat.div_mul_right_comm (dvd_s_sub n i hi)]

lemma a_self (n : ℕ) : a n n = an n := by
  unfold a; simp

lemma a_top (n : ℕ) : a n (n + 1) = top n := by
  unfold a; simp

lemma sum_a (n : ℕ) : ∑ i ∈ Finset.range n, a n i = (s n - 2) * x n := by
  rw [Finset.sum_congr rfl (fun i hi => a_lt n i (Finset.mem_range.mp hi)), ← Finset.sum_mul,
    sum_div]

lemma generic (n : ℕ) (hn : 2 ≤ n) (hTpos : 0 < top n)
    (hA : ∀ h, h ∣ s n - 1 → h ∣ top n → h = 1)
    (hB : ∀ h, h ∣ s n → h ∣ top n → h = 1) :
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n := by
  have hS7 := seven_le_s n hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact Dvd.dvd.mul_right (dvd_s_sub n i hi) _
  · intro i hi
    rcases lt_trichotomy i n with h | h | h
    · rw [a_lt n i h]
      apply Nat.mul_pos
      · apply Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_s_sub n i h))
        have := two_le_s i; omega
      · unfold x; omega
    · subst h; rw [a_self]; unfold an
      have : 0 < s i - 1 := by omega
      omega
    · have : i = n + 1 := by omega
      subst this; rw [a_top]; exact hTpos
  · intro j hj g hg
    rcases lt_or_ge j n with hjn | hjn
    · have h1 : g ∣ an n := by rw [← a_self]; exact hg n (by omega) (by omega)
      have h2 : g ∣ top n := by rw [← a_top]; exact hg (n + 1) le_rfl (by omega)
      apply hA g _ h2
      unfold an at h1
      exact (Nat.dvd_add_right (Dvd.dvd.mul_left h2 _)).mp h1
    · -- g coprime to x
      have hcop : Nat.Coprime g (x n) := by
        rcases Nat.eq_or_lt_of_le hjn with h | h
        · subst h
          have h2 : g ∣ top n := by rw [← a_top]; exact hg (n + 1) le_rfl (by omega)
          apply Nat.Coprime.coprime_dvd_left h2
          apply Nat.coprime_of_dvd
          intro p hp hp1 hp2
          have hpS : p ∣ s n := by
            have ex : x n = (s n - 1) * top n + s n := by
              unfold x an
              have : s n - 2 + 1 = s n - 1 := by omega
              have : s n - 1 + 1 = s n := by omega
              calc 1 + ((s n - 2) * top n + (s n - 1)) + top n
                  = (s n - 2 + 1) * top n + (s n - 1 + 1) := by ring
                _ = (s n - 1) * top n + s n := by simp only [*]
            rw [ex] at hp2
            exact (Nat.dvd_add_right (Dvd.dvd.mul_left hp1 _)).mp hp2
          exact Nat.Prime.one_lt hp |>.ne' (hB p hpS hp1)
        · have hjn1 : j = n + 1 := by omega
          subst hjn1
          have h1 : g ∣ an n := by rw [← a_self]; exact hg n (by omega) (by omega)
          apply Nat.Coprime.coprime_dvd_left h1
          apply Nat.coprime_of_dvd
          intro p hp hp1 hp2
          have ex : x n = an n + (top n + 1) := by unfold x; ring
          rw [ex] at hp2
          have hq : p ∣ top n + 1 := (Nat.dvd_add_right hp1).mp hp2
          have ea : an n = (s n - 2) * (top n + 1) + 1 := by
            unfold an
            have : s n - 1 = s n - 2 + 1 := by omega
            rw [this]; ring
          rw [ea] at hp1
          have : p ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left hq _)).mp hp1
          exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      have hg0 : g ∣ (s n - 1) / s 0 * x n := by
        rw [← a_lt n 0 (by omega)]; exact hg 0 (by omega) (by omega)
      have hg1 : g ∣ s n - 1 :=
        (hcop.dvd_of_dvd_mul_right hg0).trans (Nat.div_dvd_of_dvd (dvd_s_sub n 0 (by omega)))
      have hsum : g ∣ (s n - 2) * x n := by
        rw [← sum_a]
        apply Finset.dvd_sum
        intro i hi
        have := Finset.mem_range.mp hi
        exact hg i (by omega) (by omega)
      have hg2 : g ∣ s n - 2 := hcop.dvd_of_dvd_mul_right hsum
      have e : s n - 1 = s n - 2 + 1 := by omega
      rw [e] at hg1
      exact Nat.dvd_one.mp ((Nat.dvd_add_right hg2).mp hg1)
  · rw [a_self, a_top]
    unfold d x an
    have h2 : 2 ≤ s n := by omega
    generalize s n = S at *
    generalize top n = T
    obtain ⟨m, rfl⟩ : ∃ m, S = m + 2 := ⟨S - 2, by omega⟩
    have e1 : m + 2 - 2 = m := by omega
    have e2 : m + 2 - 1 = m + 1 := by omega
    rw [e1, e2]; ring
  · rw [sum_a]
    unfold d
    have : s n - 1 = s n - 2 + 1 := by omega
    rw [this, add_mul, one_mul, Nat.add_sub_cancel_left]

lemma even_case (n : ℕ) (hn : 2 ≤ n) (he : Even n) : ∃ q, s n = 8 * q + 7 := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := (s_mod8 j).2
  rw [show n = 2 * j + 2 by omega]
  exact ⟨s (2 * j + 2) / 8, by omega⟩

lemma odd_case (n : ℕ) (hn : 2 ≤ n) (he : ¬ Even n) : ∃ p, s n = 8 * p + 11 := by
  rw [Nat.not_even_iff_odd] at he
  obtain ⟨k, hk⟩ := he
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := (s_mod8 (j + 1)).1
  have h7 := seven_le_s n hn
  subst hk
  rw [show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 by ring] at this
  exact ⟨s (2 * (j + 1) + 1) / 8 - 1, by omega⟩

theorem solution_main : type_of% @OMA.S_arxiv_2210_11354.main := by
  intro n hn
  by_cases he : Even n
  · obtain ⟨q, hq⟩ := even_case n hn he
    have hnum : s n ^ 2 - s n + 2 = 4 * (16 * q ^ 2 + 26 * q + 11) := by
      rw [hq]
      have e : (8 * q + 7) ^ 2 = (8 * q + 7) + (64 * q ^ 2 + 104 * q + 42) := by ring
      rw [e, Nat.add_sub_cancel_left]; ring
    have hT : top n = 16 * q ^ 2 + 26 * q + 11 := by
      unfold top; rw [if_pos he, hnum, Nat.mul_div_cancel_left _ (by norm_num)]
    have hodd : (16 * q ^ 2 + 26 * q + 11) % 2 = 1 := by omega
    have hb : (s n ^ 2 - 2 * s n + 7) / 2 = 32 * q ^ 2 + 48 * q + 21 := by
      rw [hq]
      have e : (8 * q + 7) ^ 2 = 2 * (8 * q + 7) + (64 * q ^ 2 + 96 * q + 35) := by ring
      rw [e, Nat.add_sub_cancel_left]
      rw [show 64 * q ^ 2 + 96 * q + 35 + 7 = 2 * (32 * q ^ 2 + 48 * q + 21) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hA : ∀ h, h ∣ s n - 1 → h ∣ top n → h = 1 := by
      intro h h1 h2
      rw [hq, show 8 * q + 7 - 1 = 8 * q + 6 by omega] at h1
      rw [hT] at h2
      have e : 4 * (16 * q ^ 2 + 26 * q + 11) = (8 * q + 6) * (8 * q + 7) + 2 := by ring
      have h3 : h ∣ (8 * q + 6) * (8 * q + 7) + 2 := e ▸ Dvd.dvd.mul_left h2 4
      have h4 : h ∣ 2 := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).mp h3
      exact dvd_four_eq_one h _ (h4.trans (by norm_num)) h2 hodd
    have hB : ∀ h, h ∣ s n → h ∣ top n → h = 1 := by
      intro h h1 h2
      rw [hq] at h1
      rw [hT] at h2
      have e : 4 * (16 * q ^ 2 + 26 * q + 11) = (8 * q + 7) * (8 * q + 6) + 2 := by ring
      have h3 : h ∣ (8 * q + 7) * (8 * q + 6) + 2 := e ▸ Dvd.dvd.mul_left h2 4
      have h4 : h ∣ 2 := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).mp h3
      exact dvd_four_eq_one h _ (h4.trans (by norm_num)) h2 hodd
    obtain ⟨g1, g2, g3, g4, g5⟩ := generic n hn (by rw [hT]; omega) hA hB
    refine ⟨fun _ => ⟨_, hnum⟩, fun h => absurd he h, g1, g2, g3, g4, g5, fun _ => ?_,
      fun h => absurd he h⟩
    have hsum := sum_a n
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      a_lt n 0 (by omega)] at hsum
    rw [hb, a_self, a_top]
    have hs0 : s 0 = 2 := rfl
    rw [hs0, hq, show (8 * q + 7 - 1) / 2 = 4 * q + 3 by omega,
      show 8 * q + 7 - 2 = 8 * q + 5 by omega] at hsum
    unfold d
    rw [hq, show 8 * q + 7 - 1 = 8 * q + 6 by omega]
    have hx : x n = 1 + an n + top n := rfl
    have han : an n = (8 * q + 5) * top n + (8 * q + 6) := by
      unfold an; rw [hq, show 8 * q + 7 - 2 = 8 * q + 5 by omega,
        show 8 * q + 7 - 1 = 8 * q + 6 by omega]
    rw [hx, han, hT] at hsum ⊢
    generalize ∑ i ∈ Finset.Ico (0 + 1) n, a n i = SS at hsum ⊢
    nlinarith [hsum]
  · obtain ⟨p, hp⟩ := odd_case n hn he
    have hnum : s n ^ 2 - 3 * s n + 4 = 4 * (16 * p ^ 2 + 38 * p + 23) := by
      rw [hp]
      have e : (8 * p + 11) ^ 2 = 3 * (8 * p + 11) + (64 * p ^ 2 + 152 * p + 88) := by ring
      rw [e, Nat.add_sub_cancel_left]; ring
    have hT : top n = 16 * p ^ 2 + 38 * p + 23 := by
      unfold top; rw [if_neg he, hnum, Nat.mul_div_cancel_left _ (by norm_num)]
    have hodd : (16 * p ^ 2 + 38 * p + 23) % 2 = 1 := by omega
    have hb : (s n ^ 2 - 4 * s n + 11) / 2 = 32 * p ^ 2 + 72 * p + 44 := by
      rw [hp]
      have e : (8 * p + 11) ^ 2 = 4 * (8 * p + 11) + (64 * p ^ 2 + 144 * p + 77) := by ring
      rw [e, Nat.add_sub_cancel_left]
      rw [show 64 * p ^ 2 + 144 * p + 77 + 11 = 2 * (32 * p ^ 2 + 72 * p + 44) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hA : ∀ h, h ∣ s n - 1 → h ∣ top n → h = 1 := by
      intro h h1 h2
      rw [hp, show 8 * p + 11 - 1 = 8 * p + 10 by omega] at h1
      rw [hT] at h2
      have e : 4 * (16 * p ^ 2 + 38 * p + 23) = (8 * p + 10) * (8 * p + 9) + 2 := by ring
      have h3 : h ∣ (8 * p + 10) * (8 * p + 9) + 2 := e ▸ Dvd.dvd.mul_left h2 4
      have h4 : h ∣ 2 := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).mp h3
      exact dvd_four_eq_one h _ (h4.trans (by norm_num)) h2 hodd
    have hB : ∀ h, h ∣ s n → h ∣ top n → h = 1 := by
      intro h h1 h2
      rw [hp] at h1
      rw [hT] at h2
      have e : 4 * (16 * p ^ 2 + 38 * p + 23) = (8 * p + 11) * (8 * p + 8) + 4 := by ring
      have h3 : h ∣ (8 * p + 11) * (8 * p + 8) + 4 := e ▸ Dvd.dvd.mul_left h2 4
      have h4 : h ∣ 4 := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).mp h3
      exact dvd_four_eq_one h _ h4 h2 hodd
    obtain ⟨g1, g2, g3, g4, g5⟩ := generic n hn (by rw [hT]; omega) hA hB
    refine ⟨fun h => absurd h he, fun _ => ⟨_, hnum⟩, g1, g2, g3, g4, g5,
      fun h => absurd h he, fun _ => ?_⟩
    have hsum := sum_a n
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      a_lt n 0 (by omega)] at hsum
    rw [hb, a_self, a_top]
    have hs0 : s 0 = 2 := rfl
    rw [hs0, hp, show (8 * p + 11 - 1) / 2 = 4 * p + 5 by omega,
      show 8 * p + 11 - 2 = 8 * p + 9 by omega] at hsum
    unfold d
    rw [hp, show 8 * p + 11 - 1 = 8 * p + 10 by omega]
    have hx : x n = 1 + an n + top n := rfl
    have han : an n = (8 * p + 9) * top n + (8 * p + 10) := by
      unfold an; rw [hp, show 8 * p + 11 - 2 = 8 * p + 9 by omega,
        show 8 * p + 11 - 1 = 8 * p + 10 by omega]
    rw [hx, han, hT] at hsum ⊢
    generalize ∑ i ∈ Finset.Ico (0 + 1) n, a n i = SS at hsum ⊢
    nlinarith [hsum]

end OMA.P_arxiv_2210_11354

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main :=
  OMA.P_arxiv_2210_11354.solution_main
