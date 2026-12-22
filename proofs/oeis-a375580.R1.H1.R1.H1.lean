import OMAReductions.R_oeis_a375580_R1_H1_R1

-- Step oeis-a375580.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a375580.R1.H1.R1

open OMA.S_oeis_a375580

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [(197,8,64,40), (269,5,64,40), (293,2,3,12), (317,12,80,60), (389,9,80,60), (461,9,128,72), (509,9,125,75), (557,9,48,60), (653,2,63,42), (677,5,72,60), (701,36,98,126), (773,11,36,66), (797,16,297,132), (821,5,16,40), (941,1,400,60), (1013,2,243,72), (1061,80,81,180), (1109,3,224,84), (1181,11,81,99), (1229,9,20,60), (1277,12,50,90), (1301,1,625,75), (1373,8,13,52), (1493,3,50,60), (1613,5,8,40), (1637,6,63,84), (1709,11,726,198), (1733,3,450,120), (1877,13,512,208), (1901,11,196,154), (1949,25,169,195), (1973,27,196,210), (1997,5,192,120), (2069,3,18,48), (2141,2,23,46), (2213,8,8,52), (2237,18,32,108), (2309,2,3,24), (2333,2,567,126), (2357,11,289,187), (2381,47,125,235), (2477,7,20,70), (2549,5,144,120), (2621,3,17,51), (2693,4,27,66), (2741,35,256,280), (2789,1,1107,123), (2837,2,135,90), (2861,125,144,360), (2909,7,256,168), (2957,11,768,264)]

private def smallDivs : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma a_pos_of_witness {n x y k : ℕ}
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ (n - x) / 2)
    (hk : k ≤ n) (hcube : x * y * (n - x - y) = k ^ 3) : 0 < a n := by
  have hx3 : x ≤ n / 3 := by omega
  unfold a
  have hmemx : x ∈ Finset.Icc 1 (n / 3) := Finset.mem_Icc.mpr ⟨hx1, hx3⟩
  have hpos : 0 < ((Finset.Icc x ((n - x) / 2)).filter fun y =>
      ∃ k ≤ n, x * y * (n - x - y) = k ^ 3).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxy, hy⟩, k, hk, hcube⟩⟩
  exact Nat.lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun x => ((Finset.Icc x ((n - x) / 2)).filter fun y =>
      ∃ k ≤ n, x * y * (n - x - y) = k ^ 3).card) (fun _ _ => Nat.zero_le _) hmemx)

private def okP (p : ℕ) : Bool :=
  !(decide (176 < p)) ||
    smallDivs.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0)) ||
    witnesses.any (fun t =>
      decide (t.1 = p ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ (p - t.2.1) / 2 ∧
        t.2.2.2 ≤ p ∧ t.2.1 * t.2.2.1 * (p - t.2.1 - t.2.2.1) = t.2.2.2 ^ 3))

private lemma okP_all : ∀ i ∈ List.range 125, okP (24 * i + 5) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375580_R1_H1_R1.H1 := by
  intro p hp hprime h176 hmod _
  have hp_eq : p = 24 * (p / 24) + 5 := by omega
  have hok := okP_all (p / 24) (List.mem_range.mpr (by omega))
  rw [← hp_eq] at hok
  simp only [okP, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, decide_eq_true_eq] at hok
  rcases hok with (hbad | ⟨d, _, hd1, hdp, hdvd⟩) | ⟨⟨p', x, y, k⟩, _, _, hx1, hxy, hy, hk, hcube⟩
  · exact absurd h176 hbad
  · rcases hprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with rfl | rfl <;> omega
  · exact a_pos_of_witness hx1 hxy hy hk hcube
