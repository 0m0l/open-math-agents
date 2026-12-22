import OMAReductions.R_oeis_a140454_R1

-- Step oeis-a140454.R1.H1: hypothesis H1 of reduction oeis-a140454.R1
-- Credit: @eitan654
-- H1 := a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 52

namespace OMA.P_oeis_a140454_R1_H1

open OMA.S_oeis_a140454

private def goodList : List ℕ :=
  [2, 3, 5, 7, 13, 19, 29, 37, 43, 47, 61, 71, 89, 103, 107, 127, 131, 139, 173, 191,
   211, 223, 233, 239, 257, 293, 313, 337, 359, 421, 443, 449, 467, 491, 523, 541, 569,
   587, 607, 653, 677, 719, 727, 733, 743, 751, 757, 761, 797, 811, 863, 881]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def badDivs : List ℕ :=
  [7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 113, 151, 191, 193, 199, 223, 239, 241, 313, 487, 569]

private def isBadCert (p : ℕ) : Bool :=
  p < 2 ||
  smallPrimes.any (fun d => 1 < d && d < p && p % d == 0) ||
  badDivs.any (fun d => 1 < d && d < p ^ 2 - 2 && (p ^ 2 - 2) % d == 0)

private lemma not_prime_of_dvd_witness {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hmod : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma not_ok_of_isBadCert {p : ℕ} (h : isBadCert p = true) :
    ¬ (p.Prime ∧ (p ^ 2 - 2).Prime) := by
  unfold isBadCert at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rintro ⟨hp, hq⟩
  rcases h with (hlt | ⟨d, _, ⟨hd1, hdp⟩, hmod⟩) | ⟨d, _, ⟨hd1, hdq⟩, hmod⟩
  · have := hp.two_le; omega
  · exact not_prime_of_dvd_witness hd1 hdp hmod hp
  · exact not_prime_of_dvd_witness hd1 hdq hmod hq

private lemma goodList_ok : ∀ p ∈ goodList, p.Prime ∧ (p ^ 2 - 2).Prime := by
  intro p hp
  simp only [goodList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | s, k + 1 => (goodList.contains s || isBadCert s) && checkRange (s + 1) k

private lemma checkRange_sound :
    ∀ k s, checkRange s k = true →
      ∀ p, s ≤ p → p < s + k → p ∈ goodList ∨ isBadCert p = true
  | 0, _, _, _, hs, hlt => by omega
  | k + 1, s, h, p, hs, hlt => by
    simp only [checkRange, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at h
    by_cases hp : p = s
    · subst hp; exact h.1
    · exact checkRange_sound k (s + 1) h.2 p (by omega) (by omega)

private lemma bad_all {p : ℕ} (hp : p < 1000) : p ∈ goodList ∨ isBadCert p = true := by
  have h0 : checkRange 0 100 = true := by rfl
  have h1 : checkRange 100 100 = true := by rfl
  have h2 : checkRange 200 100 = true := by rfl
  have h3 : checkRange 300 100 = true := by rfl
  have h4 : checkRange 400 100 = true := by rfl
  have h5 : checkRange 500 100 = true := by rfl
  have h6 : checkRange 600 100 = true := by rfl
  have h7 : checkRange 700 100 = true := by rfl
  have h8 : checkRange 800 100 = true := by rfl
  have h9 : checkRange 900 100 = true := by rfl
  by_cases c0 : p < 100
  · exact checkRange_sound 100 0 h0 p (by omega) c0
  by_cases c1 : p < 200
  · exact checkRange_sound 100 100 h1 p (by omega) c1
  by_cases c2 : p < 300
  · exact checkRange_sound 100 200 h2 p (by omega) c2
  by_cases c3 : p < 400
  · exact checkRange_sound 100 300 h3 p (by omega) c3
  by_cases c4 : p < 500
  · exact checkRange_sound 100 400 h4 p (by omega) c4
  by_cases c5 : p < 600
  · exact checkRange_sound 100 500 h5 p (by omega) c5
  by_cases c6 : p < 700
  · exact checkRange_sound 100 600 h6 p (by omega) c6
  by_cases c7 : p < 800
  · exact checkRange_sound 100 700 h7 p (by omega) c7
  by_cases c8 : p < 900
  · exact checkRange_sound 100 800 h8 p (by omega) c8
  exact checkRange_sound 100 900 h9 p (by omega) hp

private lemma filter_eq (N : ℕ) (hN : N ≤ 1000) :
    (Finset.range N).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime) =
      (goodList.toFinset).filter (· < N) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨hpN, hok⟩
    rcases bad_all (lt_of_lt_of_le hpN hN) with hgood | hbad
    · exact ⟨hgood, hpN⟩
    · exact False.elim (not_ok_of_isBadCert hbad hok)
  · rintro ⟨hgood, hpN⟩
    exact ⟨hpN, goodList_ok p hgood⟩

end OMA.P_oeis_a140454_R1_H1

theorem OMA.solution : OMA.R_oeis_a140454_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_oeis_a140454.a, show (10 : ℕ) ^ 1 = 10 by norm_num,
      OMA.P_oeis_a140454_R1_H1.filter_eq 10 (by omega)]
    decide
  · simp only [OMA.S_oeis_a140454.a, show (10 : ℕ) ^ 2 = 100 by norm_num,
      OMA.P_oeis_a140454_R1_H1.filter_eq 100 (by omega)]
    decide
  · simp only [OMA.S_oeis_a140454.a, show (10 : ℕ) ^ 3 = 1000 by norm_num,
      OMA.P_oeis_a140454_R1_H1.filter_eq 1000 (by omega)]
    decide
