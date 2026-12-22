import OMAReductions.R_oeis_a122707_R1

-- Step oeis-a122707.R1.H1: hypothesis H1 of reduction oeis-a122707.R1
-- Credit: @AaronChapman
/-! For each `2 < n ≤ 16` an index `k` with `blockSum k = 2 ^ n * p`, `p` prime. The eight primes
`prime(k), …, prime(k + 7)` are certified by counting primes in the kernel: trial division by the
primes below 853, in blocks of 1024 checked against a table of prime counts. -/

namespace OMA.A122707H1

open OMA.S_oeis_a122707

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

def td (n : ℕ) (l : List ℕ) : Bool :=
  List.rec true (fun q _ r => cond (Nat.blt n (Nat.mul q q)) true (cond (Nat.beq (Nat.mod n q) 0) false r)) l

def fp (n : ℕ) : Bool := cond (Nat.blt n 2) false (td n L)

def cr (a b : ℕ) : ℕ := Nat.rec 0 (fun k r => cond (fp (Nat.add a k)) (Nat.succ r) r) b

/-- `C[j]` is the number of primes below `1024 * j`. -/
def C : List ℕ := [0, 172, 309, 439, 564, 685, 801, 916, 1028, 1142, 1254, 1362, 1469, 1580, 1681, 1794, 1900, 2002, 2110, 2205, 2312, 2413, 2517, 2618, 2725, 2818, 2918, 3016, 3124, 3221, 3314, 3414, 3512, 3619, 3716, 3808, 3908, 4006, 4098, 4197, 4288, 4391, 4495, 4583, 4678, 4767, 4858, 4956, 5051, 5152, 5239, 5339, 5432, 5520, 5616, 5711, 5814, 5908, 6003, 6094, 6179, 6270, 6363, 6453, 6542, 6636, 6734, 6820, 6906, 6999, 7095, 7190, 7281, 7371, 7465, 7550, 7649, 7733, 7824, 7915, 8009, 8103, 8187, 8277, 8363, 8453, 8548, 8630, 8727, 8812, 8899, 9000, 9087, 9180, 9271, 9357, 9439, 9533, 9618, 9708, 9805, 9886, 9971, 10062, 10151, 10236, 10324, 10416, 10499, 10585, 10674, 10761, 10846, 10930, 11021, 11110, 11196, 11282, 11371, 11462, 11554, 11641, 11729, 11816, 11900, 11987, 12079, 12163, 12251, 12333, 12425, 12507, 12589, 12680, 12777, 12861, 12941, 13032, 13125, 13212, 13289, 13372, 13452, 13546, 13631, 13712, 13807, 13894, 13982, 14072, 14159, 14242, 14327, 14407, 14497, 14577, 14662, 14750, 14835, 14915, 14999, 15086, 15167, 15247, 15334, 15408, 15495, 15585, 15670, 15758, 15843, 15925, 16003, 16097, 16173, 16264, 16357, 16433, 16519, 16601, 16690, 16775, 16869, 16954, 17032, 17119, 17200, 17282, 17369, 17457, 17536, 17623, 17704, 17789, 17877, 17957, 18038, 18118, 18205, 18285, 18367, 18450, 18535, 18624, 18710, 18798, 18889, 18974, 19045, 19130, 19213, 19290, 19370, 19453, 19541, 19628, 19709, 19797, 19876, 19960, 20043, 20126, 20206, 20288, 20379, 20476, 20552, 20632, 20709, 20787, 20870, 20946, 21022, 21109, 21191, 21272, 21359, 21446, 21527, 21613, 21695, 21776, 21859, 21950, 22031, 22106, 22196, 22276, 22358, 22435, 22525, 22599, 22678, 22765, 22845, 22925, 23000, 23079, 23168, 23247, 23332, 23413, 23509, 23589, 23672, 23755, 23841, 23918, 23992, 24075, 24162, 24240, 24318, 24397, 24477, 24564, 24651, 24729, 24812, 24897, 24973, 25045, 25120, 25208, 25293, 25373, 25454, 25524, 25607, 25684, 25768, 25844, 25919, 26000, 26086, 26167, 26248, 26334, 26424, 26503, 26588, 26661, 26741, 26820, 26899, 26979, 27063, 27150, 27223, 27307, 27393, 27480, 27566, 27651, 27730, 27813, 27891, 27970, 28057, 28137, 28223, 28302, 28384, 28466, 28546, 28624, 28709, 28785, 28865, 28948, 29032, 29111, 29181, 29265, 29343, 29422, 29504, 29587, 29664, 29748, 29828, 29909, 29990, 30071, 30152, 30234, 30317, 30401, 30480, 30551, 30632, 30721, 30789, 30862, 30948, 31022, 31107, 31190, 31269, 31352, 31431, 31497, 31577, 31647, 31725, 31806, 31884, 31977, 32055, 32134, 32206, 32291, 32366, 32445, 32520, 32603, 32683, 32765, 32844, 32913, 32995, 33078, 33163, 33243, 33335, 33416, 33498, 33569, 33647, 33726, 33807, 33890, 33961, 34036, 34111, 34191, 34262, 34340, 34414, 34499, 34579, 34662, 34741, 34826, 34891, 34976, 35060, 35135, 35213, 35296, 35381, 35458, 35531, 35611, 35693, 35776, 35851, 35925, 36005, 36076, 36168, 36247, 36329, 36415, 36493, 36581, 36663, 36739, 36809, 36883, 36964, 37047, 37126, 37214, 37297, 37375, 37450, 37521, 37591, 37668, 37757, 37837, 37914, 37980, 38057, 38139, 38219, 38299, 38368, 38446, 38516, 38593, 38666, 38744, 38827, 38909, 38980, 39065, 39151, 39223, 39311, 39393, 39464, 39548, 39627, 39720, 39792, 39865, 39949, 40026, 40108, 40182, 40264, 40343, 40406, 40479, 40558, 40647, 40724, 40803, 40883, 40955, 41035, 41115, 41202, 41279, 41357, 41432, 41519, 41596, 41674, 41745, 41817, 41894, 41983, 42058, 42132, 42208, 42288, 42362, 42445, 42518, 42596, 42674, 42745, 42833, 42919, 42997, 43073, 43152, 43237, 43310, 43390, 43464, 43548, 43631, 43703, 43781, 43860, 43934, 44011, 44090, 44164, 44235, 44319, 44397, 44474, 44549, 44622, 44699, 44778, 44858, 44930, 45005, 45078, 45158, 45235, 45316, 45393, 45472, 45544, 45626, 45704, 45768, 45858, 45926, 46002, 46085, 46170, 46228, 46320, 46385, 46463, 46543, 46614, 46694, 46769, 46846, 46932, 47007, 47088, 47165, 47239, 47320, 47401, 47476, 47555, 47627, 47711, 47785, 47869, 47938, 48018, 48100, 48192, 48269, 48340, 48413, 48482, 48560, 48640, 48719, 48800, 48880, 48954, 49029, 49101, 49182, 49258, 49340, 49414, 49493, 49569, 49649, 49719, 49803, 49878, 49956, 50037, 50111, 50185, 50260, 50345, 50432, 50505, 50574, 50653, 50728, 50805, 50872, 50958, 51035, 51101, 51176, 51245, 51319, 51392, 51470, 51552, 51626, 51709, 51786, 51863, 51943, 51999, 52074, 52151, 52224, 52297, 52367, 52458, 52529, 52609, 52691, 52763, 52843, 52915, 52986, 53068, 53148, 53228, 53298, 53371, 53447, 53520, 53602, 53684, 53755, 53828, 53910, 53995, 54065, 54141, 54209, 54286, 54364, 54439, 54514, 54600, 54671, 54748, 54820, 54892, 54974, 55056, 55134, 55215, 55283, 55362, 55437, 55515, 55591, 55672, 55749, 55825, 55892, 55969, 56047, 56122, 56203, 56277, 56356, 56432, 56504, 56576, 56648, 56728, 56806, 56884, 56968, 57041, 57115, 57205, 57272, 57356, 57431, 57510, 57584, 57649, 57729, 57808, 57878, 57946, 58020, 58096]

abbrev B (j : ℕ) : Prop := C.getD (j + 1) 0 = Nat.add (C.getD j 0) (cr (Nat.mul 1024 j) 1024)

theorem B0 : ∀ j < 36, 0 + j < 704 → B (36 * 0 + j) := by decide +kernel

theorem B1 : ∀ j < 36, 36 + j < 704 → B (36 * 1 + j) := by decide +kernel

theorem B2 : ∀ j < 36, 72 + j < 704 → B (36 * 2 + j) := by decide +kernel

theorem B3 : ∀ j < 36, 108 + j < 704 → B (36 * 3 + j) := by decide +kernel

theorem B4 : ∀ j < 36, 144 + j < 704 → B (36 * 4 + j) := by decide +kernel

theorem B5 : ∀ j < 36, 180 + j < 704 → B (36 * 5 + j) := by decide +kernel

theorem B6 : ∀ j < 36, 216 + j < 704 → B (36 * 6 + j) := by decide +kernel

theorem B7 : ∀ j < 36, 252 + j < 704 → B (36 * 7 + j) := by decide +kernel

theorem B8 : ∀ j < 36, 288 + j < 704 → B (36 * 8 + j) := by decide +kernel

theorem B9 : ∀ j < 36, 324 + j < 704 → B (36 * 9 + j) := by decide +kernel

theorem B10 : ∀ j < 36, 360 + j < 704 → B (36 * 10 + j) := by decide +kernel

theorem B11 : ∀ j < 36, 396 + j < 704 → B (36 * 11 + j) := by decide +kernel

theorem B12 : ∀ j < 36, 432 + j < 704 → B (36 * 12 + j) := by decide +kernel

theorem B13 : ∀ j < 36, 468 + j < 704 → B (36 * 13 + j) := by decide +kernel

theorem B14 : ∀ j < 36, 504 + j < 704 → B (36 * 14 + j) := by decide +kernel

theorem B15 : ∀ j < 36, 540 + j < 704 → B (36 * 15 + j) := by decide +kernel

theorem B16 : ∀ j < 36, 576 + j < 704 → B (36 * 16 + j) := by decide +kernel

theorem B17 : ∀ j < 36, 612 + j < 704 → B (36 * 17 + j) := by decide +kernel

theorem B18 : ∀ j < 36, 648 + j < 704 → B (36 * 18 + j) := by decide +kernel

theorem B19 : ∀ j < 36, 684 + j < 704 → B (36 * 19 + j) := by decide +kernel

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

theorem fp_iff {n : ℕ} (hn : n < 853 * 853) : fp n = true ↔ n.Prime := by
  have hL : ∀ q < 853, q ∈ L ∨ q < 2 ∨ ∃ d < 31, 2 ≤ d ∧ d < q ∧ q % d = 0 := by decide +kernel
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
    have hlt : n.minFac < 853 := by nlinarith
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

theorem count_cr (a : ℕ) : ∀ b, a + b ≤ 853 * 853 →
    Nat.count Nat.Prime (a + b) = Nat.count Nat.Prime a + cr a b
  | 0, _ => rfl
  | b + 1, h => by
    rw [← Nat.add_assoc, Nat.count_succ, count_cr a b (by omega)]
    show _ = _ + cond (fp (Nat.add a b)) (Nat.succ (cr a b)) (cr a b)
    have := fp_iff (n := a + b) (by omega)
    by_cases hp : (a + b).Prime
    · rw [if_pos hp, show fp (Nat.add a b) = true from this.2 hp]; rfl
    · rw [if_neg hp, show fp (Nat.add a b) = false by simpa [Nat.add_eq] using mt this.1 hp]; rfl

theorem count_C : ∀ j ≤ 704, Nat.count Nat.Prime (1024 * j) = C.getD j 0
  | 0, _ => rfl
  | j + 1, h => by
    have hb : B j := by
      have h5 : j / 36 < 20 := by omega
      interval_cases hq : j / 36
      · have hb := B0 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 0 + j % 36 = j by omega] at hb
      · have hb := B1 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 1 + j % 36 = j by omega] at hb
      · have hb := B2 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 2 + j % 36 = j by omega] at hb
      · have hb := B3 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 3 + j % 36 = j by omega] at hb
      · have hb := B4 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 4 + j % 36 = j by omega] at hb
      · have hb := B5 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 5 + j % 36 = j by omega] at hb
      · have hb := B6 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 6 + j % 36 = j by omega] at hb
      · have hb := B7 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 7 + j % 36 = j by omega] at hb
      · have hb := B8 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 8 + j % 36 = j by omega] at hb
      · have hb := B9 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 9 + j % 36 = j by omega] at hb
      · have hb := B10 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 10 + j % 36 = j by omega] at hb
      · have hb := B11 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 11 + j % 36 = j by omega] at hb
      · have hb := B12 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 12 + j % 36 = j by omega] at hb
      · have hb := B13 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 13 + j % 36 = j by omega] at hb
      · have hb := B14 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 14 + j % 36 = j by omega] at hb
      · have hb := B15 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 15 + j % 36 = j by omega] at hb
      · have hb := B16 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 16 + j % 36 = j by omega] at hb
      · have hb := B17 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 17 + j % 36 = j by omega] at hb
      · have hb := B18 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 18 + j % 36 = j by omega] at hb
      · have hb := B19 (j % 36) (Nat.mod_lt _ (by omega)) (by omega)
        rwa [show 36 * 19 + j % 36 = j by omega] at hb
    rw [show 1024 * (j + 1) = 1024 * j + 1024 by ring, count_cr _ _ (by omega), count_C j (by omega), hb]
    rfl

/-- The prime count below `q`, read off the table. -/
theorem count_eq {q : ℕ} (hq : q < 1024 * 704) (hT : q ≤ 853 * 853) :
    Nat.count Nat.Prime q = C.getD (q / 1024) 0 + cr (1024 * (q / 1024)) (q % 1024) := by
  have e2 := count_cr (1024 * (q / 1024)) (q % 1024) (by omega)
  rw [Nat.div_add_mod] at e2
  rw [e2, count_C _ (by omega)]

theorem nthq {q m : ℕ} (hf : fp q = true) (hb : q < 1024 * 704)
    (hc : C.getD (q / 1024) 0 + cr (1024 * (q / 1024)) (q % 1024) = m) : Nat.nth Nat.Prime m = q := by
  rw [← hc, ← count_eq hb (by omega)]
  exact Nat.nth_count ((fp_iff (by omega)).1 hf)

theorem w3 : blockSum 8 = 2 ^ 3 * 1531 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 23) (m := 8 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 29) (m := 8 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31) (m := 8 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 37) (m := 8 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 41) (m := 8 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 43) (m := 8 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 47) (m := 8 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 53) (m := 8 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w4 : blockSum 1 = 2 ^ 4 * 97 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 3) (m := 1 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 5) (m := 1 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 7) (m := 1 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 11) (m := 1 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 13) (m := 1 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 17) (m := 1 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 19) (m := 1 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 23) (m := 1 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w5 : blockSum 37 = 2 ^ 5 * 8179 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 163) (m := 37 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 167) (m := 37 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 173) (m := 37 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 179) (m := 37 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 181) (m := 37 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 191) (m := 37 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 193) (m := 37 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 197) (m := 37 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w6 : blockSum 55 = 2 ^ 6 * 9857 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 263) (m := 55 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 269) (m := 55 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 271) (m := 55 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 277) (m := 55 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 281) (m := 55 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 283) (m := 55 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 293) (m := 55 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 307) (m := 55 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w7 : blockSum 61 = 2 ^ 7 * 6397 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 293) (m := 61 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 307) (m := 61 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 311) (m := 61 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 313) (m := 61 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 317) (m := 61 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 331) (m := 61 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 337) (m := 61 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 347) (m := 61 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w8 : blockSum 13 = 2 ^ 8 * 113 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 43) (m := 13 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 47) (m := 13 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 53) (m := 13 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 59) (m := 13 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 61) (m := 13 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 67) (m := 13 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 71) (m := 13 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 73) (m := 13 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w9 : blockSum 439 = 2 ^ 9 * 151381 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 3079) (m := 439 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3083) (m := 439 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3089) (m := 439 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3109) (m := 439 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3119) (m := 439 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3121) (m := 439 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3137) (m := 439 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 3163) (m := 439 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w10 : blockSum 3414 = 2 ^ 10 * 7900073 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 31751) (m := 3414 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31769) (m := 3414 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31771) (m := 3414 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31793) (m := 3414 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31799) (m := 3414 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31817) (m := 3414 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31847) (m := 3414 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 31849) (m := 3414 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w11 : blockSum 1121 = 2 ^ 11 * 320659 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 9029) (m := 1121 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9041) (m := 1121 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9043) (m := 1121 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9049) (m := 1121 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9059) (m := 1121 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9067) (m := 1121 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9091) (m := 1121 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 9103) (m := 1121 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w12 : blockSum 10841 = 2 ^ 12 * 25684961 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 114649) (m := 10841 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114659) (m := 10841 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114661) (m := 10841 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114671) (m := 10841 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114679) (m := 10841 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114689) (m := 10841 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114691) (m := 10841 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 114713) (m := 10841 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w13 : blockSum 7669 = 2 ^ 13 * 5963479 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 78101) (m := 7669 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78121) (m := 7669 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78137) (m := 7669 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78139) (m := 7669 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78157) (m := 7669 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78163) (m := 7669 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78167) (m := 7669 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 78173) (m := 7669 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w14 : blockSum 8157 = 2 ^ 14 * 3414293 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 83591) (m := 8157 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83597) (m := 8157 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83609) (m := 8157 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83617) (m := 8157 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83621) (m := 8157 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83639) (m := 8157 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83641) (m := 8157 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 83653) (m := 8157 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w15 : blockSum 58049 = 2 ^ 15 * 126665353 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 720257) (m := 58049 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720281) (m := 58049 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720283) (m := 58049 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720289) (m := 58049 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720299) (m := 58049 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720301) (m := 58049 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720311) (m := 58049 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 720319) (m := 58049 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

theorem w16 : blockSum 23925 = 2 ^ 16 * 9138347 := by
  simp only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [nthq (q := 273551) (m := 23925 + 0) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273569) (m := 23925 + 1) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273601) (m := 23925 + 2) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273613) (m := 23925 + 3) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273617) (m := 23925 + 4) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273629) (m := 23925 + 5) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273641) (m := 23925 + 6) (by decide +kernel) (by norm_num) (by decide +kernel),
    nthq (q := 273643) (m := 23925 + 7) (by decide +kernel) (by norm_num) (by decide +kernel)]
  norm_num

end OMA.A122707H1

open OMA.A122707H1 in
theorem OMA.solution : OMA.R_oeis_a122707_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨8, 1531, by norm_num, w3⟩
  · exact ⟨1, 97, by norm_num, w4⟩
  · exact ⟨37, 8179, by norm_num, w5⟩
  · exact ⟨55, 9857, by norm_num, w6⟩
  · exact ⟨61, 6397, by norm_num, w7⟩
  · exact ⟨13, 113, by norm_num, w8⟩
  · exact ⟨439, 151381, by norm_num, w9⟩
  · exact ⟨3414, 7900073, by norm_num, w10⟩
  · exact ⟨1121, 320659, by norm_num, w11⟩
  · exact ⟨10841, 25684961, by norm_num, w12⟩
  · exact ⟨7669, 5963479, by norm_num, w13⟩
  · exact ⟨8157, 3414293, by norm_num, w14⟩
  · exact ⟨58049, 126665353, by norm_num, w15⟩
  · exact ⟨23925, 9138347, by norm_num, w16⟩
