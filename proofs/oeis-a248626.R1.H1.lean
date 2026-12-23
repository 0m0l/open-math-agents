import OMAReductions.R_oeis_a248626_R1

/-! For each `n ≤ 71` a witness `m` with `p = prime(m + n)` dividing `2 ^ m - 1`.
The index of `p` is certified by counting primes below `p` in the kernel: trial division by the
primes below 811, in blocks of 1024 checked against a table of prime counts. -/

namespace OMA.A248626H1

def L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809]

def td (n : ℕ) (l : List ℕ) : Bool :=
  List.rec true (fun q _ r => cond (Nat.blt n (Nat.mul q q)) true (cond (Nat.beq (Nat.mod n q) 0) false r)) l

def fp (n : ℕ) : Bool := cond (Nat.blt n 2) false (td n L)

def cr (a b : ℕ) : ℕ := Nat.rec 0 (fun k r => cond (fp (Nat.add a k)) (Nat.succ r) r) b

/-- `C[j]` is the number of primes below `1024 * j`. -/
def C : List ℕ := [0,172,309,439,564,685,801,916,1028,1142,1254,1362,1469,1580,1681,1794,1900,2002,2110,2205,2312,2413,2517,2618,2725,2818,2918,3016,3124,3221,3314,3414,3512,3619,3716,3808,3908,4006,4098,4197,4288,4391,4495,4583,4678,4767,4858,4956,5051,5152,5239,5339,5432,5520,5616,5711,5814,5908,6003,6094,6179,6270,6363,6453,6542,6636,6734,6820,6906,6999,7095,7190,7281,7371,7465,7550,7649,7733,7824,7915,8009,8103,8187,8277,8363,8453,8548,8630,8727,8812,8899,9000,9087,9180,9271,9357,9439,9533,9618,9708,9805,9886,9971,10062,10151,10236,10324,10416,10499,10585,10674,10761,10846,10930,11021,11110,11196,11282,11371,11462,11554,11641,11729,11816,11900,11987,12079,12163,12251,12333,12425,12507,12589,12680,12777,12861,12941,13032,13125,13212,13289,13372,13452,13546,13631,13712,13807,13894,13982,14072,14159,14242,14327,14407,14497,14577,14662,14750,14835,14915,14999,15086,15167,15247,15334,15408,15495,15585,15670,15758,15843,15925,16003,16097,16173,16264,16357,16433,16519,16601,16690,16775,16869,16954,17032,17119,17200,17282,17369,17457,17536,17623,17704,17789,17877,17957,18038,18118,18205,18285,18367,18450,18535,18624,18710,18798,18889,18974,19045,19130,19213,19290,19370,19453,19541,19628,19709,19797,19876,19960,20043,20126,20206,20288,20379,20476,20552,20632,20709,20787,20870,20946,21022,21109,21191,21272,21359,21446,21527,21613,21695,21776,21859,21950,22031,22106,22196,22276,22358,22435,22525,22599,22678,22765,22845,22925,23000,23079,23168,23247,23332,23413,23509,23589,23672,23755,23841,23918,23992,24075,24162,24240,24318,24397,24477,24564,24651,24729,24812,24897,24973,25045,25120,25208,25293,25373,25454,25524,25607,25684,25768,25844,25919,26000,26086,26167,26248,26334,26424,26503,26588,26661,26741,26820,26899,26979,27063,27150,27223,27307,27393,27480,27566,27651,27730,27813,27891,27970,28057,28137,28223,28302,28384,28466,28546,28624,28709,28785,28865,28948,29032,29111,29181,29265,29343,29422,29504,29587,29664,29748,29828,29909,29990,30071,30152,30234,30317,30401,30480,30551,30632,30721,30789,30862,30948,31022,31107,31190,31269,31352,31431,31497,31577,31647,31725,31806,31884,31977,32055,32134,32206,32291,32366,32445,32520,32603,32683,32765,32844,32913,32995,33078,33163,33243,33335,33416,33498,33569,33647,33726,33807,33890,33961,34036,34111,34191,34262,34340,34414,34499,34579,34662,34741,34826,34891,34976,35060,35135,35213,35296,35381,35458,35531,35611,35693,35776,35851,35925,36005,36076,36168,36247,36329,36415,36493,36581,36663,36739,36809,36883,36964,37047,37126,37214,37297,37375,37450,37521,37591,37668,37757,37837,37914,37980,38057,38139,38219,38299,38368,38446,38516,38593,38666,38744,38827,38909,38980,39065,39151,39223,39311,39393,39464,39548,39627,39720,39792,39865,39949,40026,40108,40182,40264,40343,40406,40479,40558,40647,40724,40803,40883,40955,41035,41115,41202,41279,41357,41432,41519,41596,41674,41745,41817,41894,41983,42058,42132,42208,42288,42362,42445,42518,42596,42674,42745,42833,42919,42997,43073,43152,43237,43310,43390,43464,43548,43631,43703,43781,43860,43934,44011,44090,44164,44235,44319,44397,44474,44549,44622,44699,44778,44858,44930,45005,45078,45158,45235,45316,45393,45472,45544,45626,45704,45768,45858,45926,46002,46085,46170,46228,46320,46385,46463,46543,46614,46694,46769,46846,46932,47007,47088,47165,47239,47320,47401,47476,47555,47627,47711,47785,47869,47938,48018,48100,48192,48269,48340,48413,48482,48560,48640,48719,48800,48880,48954,49029,49101,49182,49258,49340,49414,49493,49569,49649,49719,49803,49878,49956,50037,50111,50185,50260,50345,50432,50505,50574,50653,50728,50805,50872,50958,51035,51101,51176,51245,51319,51392,51470,51552,51626,51709,51786,51863,51943,51999,52074,52151,52224,52297,52367,52458,52529,52609,52691,52763,52843]

def B (j : ℕ) : Prop := C.getD (j + 1) 0 = Nat.add (C.getD j 0) (cr (Nat.mul 1024 j) 1024)

theorem B0 : ∀ j < 32, B (32 * 0 + j) := by
  unfold B; decide +kernel

theorem B1 : ∀ j < 32, B (32 * 1 + j) := by
  unfold B; decide +kernel

theorem B2 : ∀ j < 32, B (32 * 2 + j) := by
  unfold B; decide +kernel

theorem B3 : ∀ j < 32, B (32 * 3 + j) := by
  unfold B; decide +kernel

theorem B4 : ∀ j < 32, B (32 * 4 + j) := by
  unfold B; decide +kernel

theorem B5 : ∀ j < 32, B (32 * 5 + j) := by
  unfold B; decide +kernel

theorem B6 : ∀ j < 32, B (32 * 6 + j) := by
  unfold B; decide +kernel

theorem B7 : ∀ j < 32, B (32 * 7 + j) := by
  unfold B; decide +kernel

theorem B8 : ∀ j < 32, B (32 * 8 + j) := by
  unfold B; decide +kernel

theorem B9 : ∀ j < 32, B (32 * 9 + j) := by
  unfold B; decide +kernel

theorem B10 : ∀ j < 32, B (32 * 10 + j) := by
  unfold B; decide +kernel

theorem B11 : ∀ j < 32, B (32 * 11 + j) := by
  unfold B; decide +kernel

theorem B12 : ∀ j < 32, B (32 * 12 + j) := by
  unfold B; decide +kernel

theorem B13 : ∀ j < 32, B (32 * 13 + j) := by
  unfold B; decide +kernel

theorem B14 : ∀ j < 32, B (32 * 14 + j) := by
  unfold B; decide +kernel

theorem B15 : ∀ j < 32, B (32 * 15 + j) := by
  unfold B; decide +kernel

theorem B16 : ∀ j < 32, B (32 * 16 + j) := by
  unfold B; decide +kernel

theorem B17 : ∀ j < 32, B (32 * 17 + j) := by
  unfold B; decide +kernel

theorem B18 : ∀ j < 32, B (32 * 18 + j) := by
  unfold B; decide +kernel

theorem B19 : ∀ j < 27, B (32 * 19 + j) := by
  unfold B; decide +kernel

def W : List (ℕ × ℕ × ℕ) := [(1, 3, 7), (2, 22, 89), (3, 18, 73), (4, 50, 251), (5, 48, 241), (6, 5, 31), (7, 48, 257), (8, 121, 727), (9, 390, 2731), (10, 21, 127), (11, 37, 223), (12, 9, 73), (13, 11, 89), (14, 110, 683), (15, 672, 5153), (16, 11628, 123931), (17, 14, 127), (18, 286, 2003), (19, 1000, 8101), (20, 329, 2351), (21, 15, 151), (22, 29, 233), (23, 32, 257), (24, 7, 127), (25, 90, 631), (26, 42, 337), (27, 1001, 8191), (28, 816, 6529), (29, 24, 241), (30, 408, 3061), (31, 806, 6449), (32, 6219, 62191), (33, 761, 6089), (34, 44, 397), (35, 75, 601), (36, 88, 683), (37, 30, 331), (38, 711, 5689), (39, 16, 257), (40, 43, 431), (41, 2202, 19819), (42, 110, 881), (43, 6112, 61121), (44, 624, 4993), (45, 12206, 131071), (46, 590, 4721), (47, 21, 337), (48, 156, 1249), (49, 551, 4409), (50, 525, 4201), (51, 194, 1553), (52, 64, 641), (53, 201, 1609), (54, 225, 1801), (55, 261, 2089), (56, 1132, 9623), (57, 305, 2441), (58, 66, 683), (59, 500, 4051), (60, 50, 601), (61, 338, 2731), (62, 12189, 131071), (63, 2022, 18199), (64, 2042, 18379), (65, 91, 911), (66, 795, 6679), (67, 282, 2351), (68, 6380, 64439), (69, 116, 1103), (70, 45, 631), (71, 52731, 649657)]

theorem td_cons (n q : ℕ) (l : List ℕ) : td n (q :: l) =
    cond (Nat.blt n (Nat.mul q q)) true (cond (Nat.beq (Nat.mod n q) 0) false (td n l)) := rfl

theorem td_true {n : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → td n l = true →
    ∀ q ∈ l, q * q ≤ n → ¬ q ∣ n
  | [], _, _ => by simp
  | q :: l, hs, h => by
    rw [List.pairwise_cons] at hs
    rw [td_cons] at h
    simp only [Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq, Nat.mul_eq] at h
    intro r hr hrn hrd
    by_cases h1 : n < q * q
    · rcases List.mem_cons.1 hr with rfl | hr
      · omega
      · have := hs.1 r hr; nlinarith
    · rw [if_neg h1] at h
      by_cases h2 : Nat.mod n q = 0
      · rw [if_pos h2] at h; exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases List.mem_cons.1 hr with rfl | hr
        · exact h2 (Nat.mod_eq_zero_of_dvd hrd)
        · exact td_true hs.2 h r hr hrn hrd

theorem td_false {n : ℕ} : ∀ {l : List ℕ}, td n l = false → ∃ q ∈ l, q * q ≤ n ∧ q ∣ n
  | [], h => absurd (h.symm.trans (show td n [] = true from rfl)) Bool.false_ne_true
  | q :: l, h => by
    rw [td_cons] at h
    simp only [Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq, Nat.mul_eq] at h
    by_cases h1 : n < q * q
    · rw [if_pos h1] at h; exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : Nat.mod n q = 0
      · exact ⟨q, List.mem_cons_self .., by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · rw [if_neg h2] at h
        obtain ⟨r, hr, h3⟩ := td_false h
        exact ⟨r, List.mem_cons_of_mem _ hr, h3⟩

theorem fp_iff {n : ℕ} (hn : n < 811 * 811) : fp n = true ↔ n.Prime := by
  have hL : ∀ q < 811, q ∈ L ∨ q < 2 ∨ ∃ d < 29, 2 ≤ d ∧ d < q ∧ q % d = 0 := by decide +kernel
  have hs : L.Pairwise (· < ·) := by decide +kernel
  have h2 : ∀ q ∈ L, 2 ≤ q := by decide +kernel
  by_cases h : n < 2
  · have hb : Nat.blt n 2 = true := by simp [Nat.blt_eq, h]
    constructor
    · intro hf; simp [fp, hb] at hf
    · intro hp; have := hp.two_le; omega
  have hb : Nat.blt n 2 = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h
  rw [show fp n = td n L by simp [fp, hb]]
  constructor
  · intro ht
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hlt : n.minFac < 811 := by nlinarith
    rcases hL _ hlt with hq | hq | ⟨d, hd, hd2, hdq, hdm⟩
    · exact td_true hs ht _ hq (by nlinarith) (Nat.minFac_dvd n)
    · have := hm.two_le; omega
    · exact (Nat.Prime.eq_one_or_self_of_dvd hm d (Nat.dvd_of_mod_eq_zero hdm)).elim (by omega) (by omega)
  · intro hp
    cases ht : td n L
    · obtain ⟨q, hq, hqn, hqd⟩ := td_false ht
      have := h2 q hq
      rcases hp.eq_one_or_self_of_dvd q hqd with rfl | rfl
      · omega
      · nlinarith
    · rfl

theorem count_cr (a : ℕ) : ∀ b, a + b ≤ 811 * 811 →
    Nat.count Nat.Prime (a + b) = Nat.count Nat.Prime a + cr a b
  | 0, _ => rfl
  | b + 1, h => by
    rw [← Nat.add_assoc, Nat.count_succ, count_cr a b (by omega)]
    show _ = _ + cond (fp (Nat.add a b)) (Nat.succ (cr a b)) (cr a b)
    have := fp_iff (n := a + b) (by omega)
    by_cases hp : (a + b).Prime
    · rw [if_pos hp, show fp (Nat.add a b) = true from this.2 hp]; rfl
    · rw [if_neg hp, show fp (Nat.add a b) = false by simpa [Nat.add_eq] using mt this.1 hp]; rfl

theorem count_C : ∀ j ≤ 635, Nat.count Nat.Prime (1024 * j) = C.getD j 0
  | 0, _ => rfl
  | j + 1, h => by
    have hb : B j := by
      have := Nat.div_add_mod j 32
      have h5 : j / 32 < 20 := by omega
      interval_cases hq : j / 32
      · have hb := B0 (j % 32) (by omega)
        rwa [show 32 * 0 + j % 32 = j by omega] at hb
      · have hb := B1 (j % 32) (by omega)
        rwa [show 32 * 1 + j % 32 = j by omega] at hb
      · have hb := B2 (j % 32) (by omega)
        rwa [show 32 * 2 + j % 32 = j by omega] at hb
      · have hb := B3 (j % 32) (by omega)
        rwa [show 32 * 3 + j % 32 = j by omega] at hb
      · have hb := B4 (j % 32) (by omega)
        rwa [show 32 * 4 + j % 32 = j by omega] at hb
      · have hb := B5 (j % 32) (by omega)
        rwa [show 32 * 5 + j % 32 = j by omega] at hb
      · have hb := B6 (j % 32) (by omega)
        rwa [show 32 * 6 + j % 32 = j by omega] at hb
      · have hb := B7 (j % 32) (by omega)
        rwa [show 32 * 7 + j % 32 = j by omega] at hb
      · have hb := B8 (j % 32) (by omega)
        rwa [show 32 * 8 + j % 32 = j by omega] at hb
      · have hb := B9 (j % 32) (by omega)
        rwa [show 32 * 9 + j % 32 = j by omega] at hb
      · have hb := B10 (j % 32) (by omega)
        rwa [show 32 * 10 + j % 32 = j by omega] at hb
      · have hb := B11 (j % 32) (by omega)
        rwa [show 32 * 11 + j % 32 = j by omega] at hb
      · have hb := B12 (j % 32) (by omega)
        rwa [show 32 * 12 + j % 32 = j by omega] at hb
      · have hb := B13 (j % 32) (by omega)
        rwa [show 32 * 13 + j % 32 = j by omega] at hb
      · have hb := B14 (j % 32) (by omega)
        rwa [show 32 * 14 + j % 32 = j by omega] at hb
      · have hb := B15 (j % 32) (by omega)
        rwa [show 32 * 15 + j % 32 = j by omega] at hb
      · have hb := B16 (j % 32) (by omega)
        rwa [show 32 * 16 + j % 32 = j by omega] at hb
      · have hb := B17 (j % 32) (by omega)
        rwa [show 32 * 17 + j % 32 = j by omega] at hb
      · have hb := B18 (j % 32) (by omega)
        rwa [show 32 * 18 + j % 32 = j by omega] at hb
      · have hb := B19 (j % 32) (by omega)
        rwa [show 32 * 19 + j % 32 = j by omega] at hb
    rw [show 1024 * (j + 1) = 1024 * j + 1024 by ring, count_cr _ _ (by omega), count_C j (by omega), hb]
    rfl

end OMA.A248626H1

open OMA.A248626H1 in
theorem OMA.solution : OMA.R_oeis_a248626_R1.H1 := by
  have H : ∀ n < 72, 1 ≤ n → ∃ x ∈ W, x.1 = n ∧ 1 ≤ x.2.1 ∧ x.2.2 < 649700 ∧ fp x.2.2 = true ∧
      C.getD (x.2.2 / 1024) 0 + cr (1024 * (x.2.2 / 1024)) (x.2.2 % 1024) + 1 = x.2.1 + n ∧
      (2 ^ x.2.1 - 1) % x.2.2 = 0 := by
    decide +kernel
  intro n h1 h2
  obtain ⟨⟨k, m, p⟩, -, rfl, hm, hp, hf, hc, hd⟩ := H n (by omega) h1
  dsimp only at hm hp hf hc hd
  refine ⟨m, hm, ?_⟩
  have e1 := count_C (p / 1024) (by omega)
  have e2 := count_cr (1024 * (p / 1024)) (p % 1024) (by omega)
  rw [Nat.div_add_mod] at e2
  have hcount : Nat.count Nat.Prime p = m + k - 1 := by omega
  unfold OMA.S_oeis_a248626.nthPrime
  rw [← hcount, Nat.nth_count ((fp_iff (by omega)).1 hf)]
  exact Nat.dvd_of_mod_eq_zero hd
