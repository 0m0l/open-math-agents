import OMAReductions.R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 2) k

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivFrom n 3 (n / 2)

private lemma noDivFrom_sound (n : ℕ) : ∀ (k d : ℕ), noDivFrom n d k = true → ∀ m : ℕ, d ≤ m → m < d + 2 * k → m % 2 = d % 2 → m * m ≤ n → ¬ m ∣ n
  | 0, _, _, _, h1, h2, _, _ => by omega
  | k + 1, d, h, m, h1, h2, hpar, hsq => by
    simp only [noDivFrom] at h
    split at h
    · rename_i hgt
      have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · split at h
      · exact absurd h (by decide)
      · rename_i hnd
        by_cases hm : m = d
        · subst hm
          intro hd
          have : n % m = 0 := Nat.mod_eq_zero_of_dvd hd
          simp [this] at hnd
        · exact noDivFrom_sound n k (d + 2) h m (by omega) (by omega) (by omega) hsq

private lemma isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  split at h
  · exact absurd h (by decide)
  · rename_i hge
    split at h
    · rename_i h2; simp only [beq_iff_eq] at h2; subst h2; decide
    · rename_i hne2
      simp only [beq_iff_eq] at hne2
      split at h
      · exact absurd h (by decide)
      · rename_i hodd
        simp only [beq_iff_eq] at hodd
        rw [Nat.prime_def_minFac]
        refine ⟨by omega, ?_⟩
        by_contra hne
        have hpos : 0 < n := by omega
        have hlt : n.minFac < n := by
          have := Nat.minFac_le hpos
          omega
        have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have h2 : 2 ≤ n.minFac := hp.two_le
        have hodd_m : n.minFac % 2 = 1 := by
          by_contra he
          have h2m : 2 ∣ n.minFac := by omega
          have h2n : 2 ∣ n := dvd_trans h2m (Nat.minFac_dvd n)
          exact hodd (Nat.mod_eq_zero_of_dvd h2n)
        have hnp : ¬ n.Prime := fun hpr => hne (Nat.prime_def_minFac.mp hpr).2
        have hsq : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self hpos hnp
        have hge3 : 3 ≤ n.minFac := by omega
        have hlt_b : n.minFac < 3 + 2 * (n / 2) := by omega
        have hpar : n.minFac % 2 = 3 % 2 := by omega
        have hnot := noDivFrom_sound n (n / 2) 3 h n.minFac hge3 hlt_b hpar hsq
        exact hnot (Nat.minFac_dvd n)



private def ws1 : List ℕ := [440903, 442229, 443561, 444893, 446227, 447569, 448907, 450257, 451601, 452953, 454277, 455627, 456979, 458333, 459691, 461051, 462401, 463763, 465133, 466517, 467867, 469229, 470597, 471997, 473351, 474737, 476101, 477497, 478871, 480287, 481639, 483031, 484417, 485819, 487211, 488603, 490001, 491417, 492839, 494213, 495617, 497041, 498439, 499853, 501271, 502687, 504103, 505523, 506963, 508373, 509797, 511237, 512657, 514093, 515539, 516973, 518411, 519863, 521299, 522737, 524189, 525641, 527081, 528559, 529987, 531457, 532907, 534367, 535849, 537307, 538763, 540233, 541699, 543187, 544651, 546137, 547601, 549089, 550577, 552053, 553543, 555029, 556519, 558017, 559511, 561019, 562501, 564013, 565507, 567011, 568523, 570029, 571541, 573101, 574597, 576089, 577601, 579133, 580663, 582173, 583697, 585251, 586769, 588293, 589829, 591377, 592903, 594449, 596009, 597539, 599087, 600631, 602179, 603731, 605309, 606847, 608401, 609979, 611531, 613097, 614657, 616229, 617801, 619373, 620947, 622529, 624119, 625697, 627269, 628861, 630451, 632029, 633623, 635249, 636809, 638423, 640007, 641623, 643213, 644837, 646421, 648029, 649639, 651251, 652871, 654491, 656113, 657743, 659353, 660973]
private def ws2 : List ℕ := [662617, 664243, 665857, 667501, 669127, 670763, 672439, 674057, 675713, 677333, 678989, 680633, 682277, 683933, 685591, 687277, 688907, 690583, 692239, 693943, 695561, 697259, 698899, 700571, 702257, 703943, 705613, 707293, 708979, 710663, 712339, 714029, 715727, 717413, 719119, 720829, 722509, 724211, 725909, 727613, 729329, 731033, 732749, 734471, 736181, 737887, 739601, 741337, 743047, 744791, 746497, 748249, 749971, 751691, 753427, 755171, 756919, 758671, 760411, 762187, 763879, 765649, 767381, 769147, 770897, 772649, 774427, 776173, 777977, 779693, 781481, 783227, 785003, 786803, 788549, 790327, 792101, 793889, 795667, 797473, 799259, 801037, 802829, 804611, 806447, 808211, 810013, 811819, 813613, 815411, 817237, 819029, 820837, 822667, 824477, 826283, 828101, 829949, 831751, 833593, 835399, 837257, 839071, 840907, 842729, 844601, 846401, 848251, 850093, 851953, 853793, 855641, 857513, 859361, 861191, 863047, 864901, 866777, 868639, 870491, 872369, 874229, 876097, 877997, 879859, 881729, 883613, 885487, 887377, 889261, 891151, 893029, 894917, 896837, 898717, 900607, 902501, 904441, 906313, 908213, 910121, 912031, 913943, 915851, 917767, 919691, 921601, 923539, 925447, 927373]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  decide (n ^ 2 < w) && decide (w < (n + 1) ^ 2) && isPrimeBool w

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 664 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 814 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

end OMA.P_R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 813
  · let i := n - 664
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 664 i hi ws1_ok
    have hneq : 664 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, hck.1.1, hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 814
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 814 i hi ws2_ok
    have hneq : 814 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, hck.1.1, hck.1.2, isPrimeBool_sound _ hck.2⟩
