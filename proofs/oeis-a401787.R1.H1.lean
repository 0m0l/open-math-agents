import OMAReductions.R_oeis_a401787_R1

namespace A401787H1

open OMA.S_oeis_a401787

def isP (n : ℕ) : Bool := n.minFac == n && decide (2 ≤ n)

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_minFac]
  simp only [isP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact and_comm

def quadB (q : ℕ) : Bool := isP q && isP (q + 2) && isP (q + 6) && isP (q + 8)

theorem quadB_iff (q : ℕ) : quadB q = true ↔ IsPrimeQuadruplet q := by
  simp only [quadB, Bool.and_eq_true, isP_iff, IsPrimeQuadruplet, and_assoc]

instance decQ : DecidablePred IsPrimeQuadruplet := fun q => decidable_of_iff _ (quadB_iff q)

def T : List ℕ := [
  5, 11, 101, 191, 821, 1481, 1871, 2081, 3251, 3461,
  5651, 9431, 13001, 15641, 15731, 16061, 18041, 18911, 19421, 21011,
  22271, 25301, 31721, 34841, 43781, 51341, 55331, 62981, 67211, 69491,
  72221, 77261, 79691, 81041, 82721, 88811, 97841, 99131, 101111, 109841,
  116531, 119291, 122201, 135461, 144161, 157271, 165701, 166841, 171161, 187631,
  194861, 195731, 201491, 201821, 217361, 225341, 240041, 243701, 247601, 247991,
  257861, 260411, 266681, 268811, 276041, 284741, 285281, 294311, 295871, 299471,
  300491, 301991, 326141, 334421, 340931, 346391, 347981, 354251, 358901, 361211,
  375251, 388691, 389561, 392261, 394811, 397541, 397751, 402131, 402761, 412031,
  419051, 420851, 427241, 442571, 444341, 452531, 463451, 465161, 467471, 470081,
  477011, 490571, 495611, 500231, 510611, 518801, 536441, 536771, 539501, 549161,
  559211, 563411, 570041, 572651, 585911, 594821, 597671, 607301, 622241, 626621,
  632081, 632321, 633461, 633791, 654161, 657491, 661091, 663581, 664661, 666431,
  680291, 681251, 691721, 705161, 715151, 734471, 736361, 739391, 768191, 773021,
  795791, 803441, 814061, 822161, 823721, 829721, 833711, 837071, 845981, 854921,
  855731, 857951, 875261, 876011, 881471, 889871, 907391, 930071, 938051, 946661,
  954971, 958541, 959471, 976301, 978071, 983441, 1002341, 1003361, 1006301, 1006331,
  1008851, 1015361, 1022381, 1022501, 1023941, 1027751, 1043591, 1063961, 1065011, 1068251,
  1068701, 1091261, 1093061, 1093991, 1100831, 1117601, 1117811, 1118861, 1120541, 1121831,
  1122131, 1126661, 1137881, 1146791, 1155611, 1156031, 1157831, 1163711, 1167701, 1168241]

theorem T_chk : T.all (fun q => quadB q && decide (q < 1168242)) = true := by decide +kernel

theorem T_nodup : T.Nodup := by decide +kernel

theorem T_len : T.length = 200 := by decide +kernel

theorem count_ge : 200 ≤ Nat.count IsPrimeQuadruplet 1168242 := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : T.toFinset ⊆ (Finset.range 1168242).filter IsPrimeQuadruplet := by
    intro q hq
    have h := List.all_eq_true.mp T_chk q (List.mem_toFinset.mp hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2, (quadB_iff q).mp h.1⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup T_nodup, T_len] at hc
  exact hc

theorem small_chk : (List.range 821).all
    (fun x => !quadB x || x == 5 || x == 11 || x == 101 || x == 191) = true := by
  decide +kernel

theorem count_small : Nat.count IsPrimeQuadruplet 821 ≤ 4 := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range 821).filter IsPrimeQuadruplet ⊆ ({5, 11, 101, 191} : Finset ℕ) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    have h := List.all_eq_true.mp small_chk x (List.mem_range.mpr hx.1)
    rw [(quadB_iff x).mpr hx.2] at h
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (by decide)

def C : List ℕ := [1481, 2081, 3461, 5651, 9431, 18041, 34841, 69491, 135461, 268811, 536771, 1068701, 1170131]

theorem C_chk : C.all quadB = true := by decide +kernel

theorem C_mem (q : ℕ) (hq : q ∈ C) : IsPrimeQuadruplet q :=
  (quadB_iff q).mp (List.all_eq_true.mp C_chk q hq)

theorem chain (p : ℕ) (h1 : 821 ≤ p) (h2 : p + 8 < 1170131) :
    ∃ q, IsPrimeQuadruplet q ∧ p + 8 < q ∧ q < 2 * (p + 8) := by
  by_cases c0 : p + 8 < 1481
  · exact ⟨1481, C_mem 1481 (by decide), c0, by omega⟩
  by_cases c1 : p + 8 < 2081
  · exact ⟨2081, C_mem 2081 (by decide), c1, by omega⟩
  by_cases c2 : p + 8 < 3461
  · exact ⟨3461, C_mem 3461 (by decide), c2, by omega⟩
  by_cases c3 : p + 8 < 5651
  · exact ⟨5651, C_mem 5651 (by decide), c3, by omega⟩
  by_cases c4 : p + 8 < 9431
  · exact ⟨9431, C_mem 9431 (by decide), c4, by omega⟩
  by_cases c5 : p + 8 < 18041
  · exact ⟨18041, C_mem 18041 (by decide), c5, by omega⟩
  by_cases c6 : p + 8 < 34841
  · exact ⟨34841, C_mem 34841 (by decide), c6, by omega⟩
  by_cases c7 : p + 8 < 69491
  · exact ⟨69491, C_mem 69491 (by decide), c7, by omega⟩
  by_cases c8 : p + 8 < 135461
  · exact ⟨135461, C_mem 135461 (by decide), c8, by omega⟩
  by_cases c9 : p + 8 < 268811
  · exact ⟨268811, C_mem 268811 (by decide), c9, by omega⟩
  by_cases c10 : p + 8 < 536771
  · exact ⟨536771, C_mem 536771 (by decide), c10, by omega⟩
  by_cases c11 : p + 8 < 1068701
  · exact ⟨1068701, C_mem 1068701 (by decide), c11, by omega⟩
  exact ⟨1170131, C_mem 1170131 (by decide), h2, by omega⟩

end A401787H1

open OMA.S_oeis_a401787 A401787H1 in
theorem OMA.solution : OMA.R_oeis_a401787_R1.H1 := by
  intro n h5 h200
  have hlt : n - 1 < Nat.count IsPrimeQuadruplet 1168242 := by
    have := count_ge
    omega
  have hk : ∀ hf : (Set.ofPred IsPrimeQuadruplet).Finite, n - 1 < hf.toFinset.card :=
    fun hf => lt_of_lt_of_le hlt (Nat.count_le_card hf 1168242)
  have hup : Nat.nth IsPrimeQuadruplet (n - 1) < 1168242 := Nat.nth_lt_of_lt_count hlt
  have hmem : IsPrimeQuadruplet (Nat.nth IsPrimeQuadruplet (n - 1)) := Nat.nth_mem (n - 1) hk
  have hlow : 821 ≤ Nat.nth IsPrimeQuadruplet (n - 1) := by
    by_contra hcon
    have h1 := Nat.count_strict_mono hmem (Nat.lt_of_not_le hcon)
    rw [Nat.count_nth hk] at h1
    have := count_small
    omega
  obtain ⟨q, hq, hq1, hq2⟩ := chain _ hlow (by omega)
  have hfin : {x : ℕ | A007530 n + 8 < x ∧ x < 2 * (A007530 n + 8) ∧ IsPrimeQuadruplet x}.Finite :=
    (Set.finite_lt_nat (2 * (A007530 n + 8))).subset fun x hx => hx.2.1
  have hpos := (Set.ncard_pos hfin).mpr ⟨q, hq1, hq2, hq⟩
  unfold a
  omega
