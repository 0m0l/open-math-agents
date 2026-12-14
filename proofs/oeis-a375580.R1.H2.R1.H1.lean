import OMAReductions.R_oeis_a375580_R1_H2_R1

-- Step oeis-a375580.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a375580.R1.H2.R1

open OMA.S_oeis_a375580

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [(179,3,32,24), (227,26,32,52), (251,1,125,25), (347,2,45,30), (419,1,121,33), (443,5,150,60), (467,5,12,30), (491,27,32,72), (563,3,200,60), (587,3,8,24), (659,8,147,84), (683,20,325,130), (827,32,75,120), (947,2,245,70), (971,2,361,76), (1019,14,25,70), (1091,3,512,96), (1163,6,32,60), (1187,3,32,48), (1259,14,20,70), (1283,40,275,220), (1307,2,25,40), (1427,1,54,42), (1451,2,324,90), (1499,2,125,70), (1523,3,720,120), (1571,5,725,145), (1619,9,23,69), (1667,27,40,120), (1787,2,21,42), (1811,9,68,102), (1907,49,108,210), (1931,50,76,190), (1979,11,32,88), (2003,2,972,126), (2027,25,242,220), (2099,9,32,84), (2243,32,33,132), (2267,8,72,108), (2339,50,84,210), (2411,4,841,174), (2459,5,150,120), (2531,32,98,196), (2579,25,54,150), (2699,2,500,130), (2819,3,72,84), (2843,5,363,165), (2939,2,121,88), (2963,8,75,120)]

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

private lemma okP_all : ∀ i ∈ List.range 125, okP (24 * i + 11) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1.H1 := by
  intro p hp hprime h176 hmod _ _
  have hp_eq : p = 24 * (p / 24) + 11 := by omega
  have hok := okP_all (p / 24) (List.mem_range.mpr (by omega))
  rw [← hp_eq] at hok
  simp only [okP, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, decide_eq_true_eq] at hok
  rcases hok with (hbad | ⟨d, _, hd1, hdp, hdvd⟩) | ⟨⟨p', x, y, k⟩, _, _, hx1, hxy, hy, hk, hcube⟩
  · exact absurd h176 hbad
  · rcases hprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with rfl | rfl <;> omega
  · exact a_pos_of_witness hx1 hxy hy hk hcube
