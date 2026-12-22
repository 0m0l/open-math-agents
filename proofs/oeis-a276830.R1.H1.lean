import OMAReductions.R_oeis_a276830_R1

open OMA.S_oeis_a276830

private def cover (mask : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | r :: rs =>
    let tail := cover mask rs
    let bits := mask <<< (r ^ 2)
    (bits ||| tail.1, (bits &&& tail.1) ||| tail.2)

private def hits (mask n r : ℕ) : Prop :=
  r ^ 2 ≤ n ∧ mask.testBit (n - r ^ 2) = true

private theorem shift_hit {mask n r : ℕ}
    (h : (mask <<< (r ^ 2)).testBit n = true) : hits mask n r := by
  simpa [hits, Nat.testBit_shiftLeft] using h

private theorem single_sound {mask n : ℕ} (roots : List ℕ)
    (h : (cover mask roots).1.testBit n = true) :
    ∃ r ∈ roots, hits mask n r := by
  induction roots with
  | nil => simp [cover] at h
  | cons r rs ih =>
    simp only [cover, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with head | tail
    · exact ⟨r, List.mem_cons_self, shift_hit head⟩
    · obtain ⟨s, hs, sh⟩ := ih tail
      exact ⟨s, List.mem_cons_of_mem _ hs, sh⟩

private theorem double_sound {mask n : ℕ} (roots : List ℕ) (nd : roots.Nodup)
    (h : (cover mask roots).2.testBit n = true) :
    ∃ r ∈ roots, ∃ s ∈ roots, r ≠ s ∧ hits mask n r ∧ hits mask n s := by
  induction roots with
  | nil => simp [cover] at h
  | cons r rs ih =>
    obtain ⟨fresh, tailNodup⟩ := List.nodup_cons.mp nd
    simp only [cover, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true,
      Bool.and_eq_true] at h
    rcases h with ⟨head, tail⟩ | tail
    · obtain ⟨s, hs, sh⟩ := single_sound rs tail
      exact ⟨r, List.mem_cons_self, s, List.mem_cons_of_mem _ hs,
        fun e => fresh (e ▸ hs), shift_hit head, sh⟩
    · obtain ⟨s, hs, t, ht, distinct, sh, th⟩ := ih tailNodup tail
      exact ⟨s, List.mem_cons_of_mem _ hs, t, List.mem_cons_of_mem _ ht, distinct, sh, th⟩

private theorem witness {mask n r : ℕ} (prime : (2 * r + 1).Prime)
    (good : ∀ m, mask.testBit m = true → 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2)
    (hit : hits mask n r) : P n (2 * r + 1) (n - r ^ 2) := by
  obtain ⟨bound, bit⟩ := hit
  obtain ⟨pos, fac⟩ := good _ bit
  refine ⟨prime, ⟨r, by omega⟩, ?_, pos, fac⟩
  have he : (2 * r + 1 - 1) / 2 = r := by omega
  rw [he, Nat.add_sub_of_le bound]

private theorem representations_finite (n : ℕ) :
    {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Finset.range (2 * n + 3)) ×ˢ (Finset.range (n + 1))).finite_toSet.subset
  rintro ⟨p, m⟩ hp
  change P n p m at hp
  rcases hp with ⟨_, _, he, _, _⟩
  change (p, m) ∈ (Finset.range (2 * n + 3)) ×ˢ (Finset.range (n + 1))
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have hsq : (p - 1) / 2 ≤ ((p - 1) / 2) ^ 2 := by
    exact Nat.le_pow (by decide)
  omega

private theorem cover_bounds {mask n : ℕ} {roots : List ℕ}
    (good : ∀ m, mask.testBit m = true → 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2)
    (primes : ∀ r ∈ roots, (2 * r + 1).Prime)
    (nd : roots.Nodup) :
    ((cover mask roots).1.testBit n = true → 0 < a n) ∧
    ((cover mask roots).2.testBit n = true → 1 < a n) := by
  have finite := representations_finite n
  constructor
  · intro h
    obtain ⟨r, hr, hit⟩ := single_sound roots h
    exact (Set.ncard_pos finite).mpr ⟨(2 * r + 1, n - r ^ 2), witness (primes r hr) good hit⟩
  · intro h
    obtain ⟨r, hr, s, hs, hne, hitr, hits⟩ := double_sound roots nd h
    refine (Set.one_lt_ncard finite).mpr
      ⟨(2 * r + 1, n - r ^ 2), witness (primes r hr) good hitr,
       (2 * s + 1, n - s ^ 2), witness (primes s hs) good hits, ?_⟩
    intro eq
    have fst := congrArg Prod.fst eq
    simp only at fst
    exact hne (by omega)

private def remainderMask : List ℕ → ℕ
  | [] => 0
  | m :: ms => (1 <<< m) ||| remainderMask ms

private theorem remainderMask_sound {n : ℕ} (ms : List ℕ)
    (h : (remainderMask ms).testBit n = true) : n ∈ ms := by
  induction ms with
  | nil => simp [remainderMask] at h
  | cons m ms ih =>
    simp only [remainderMask, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with head | tail
    · have he : n = m := by
        simp [Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero] at head
        omega
      subst n
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail)

private theorem checkedRemainders {mask : ℕ} {ms : List ℕ}
    (exactMask : mask = remainderMask ms)
    (good : ∀ m ∈ ms, 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2) :
    ∀ m, mask.testBit m = true → 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2 := by
  intro m hm
  rw [exactMask] at hm
  exact good m (remainderMask_sound ms hm)

private def exceptions : List ℕ :=
  [2, 3, 4, 9, 17, 21, 25, 33, 49, 109, 169, 189, 361, 841, 961, 12769, 19321]

private def required : ℕ := ((1 <<< 99999) - 1) <<< 2

private theorem required_bit {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 100000) :
    required.testBit n = true := by
  have lowBits (k j : ℕ) :
      ((1 <<< k) - 1).testBit j = decide (j < k) := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  rw [required, Nat.testBit_shiftLeft, lowBits]
  simp [lo, show n - 2 < 99999 by omega]

private theorem a_one : a 1 = 0 := by
  have empty : {t : ℕ × ℕ | P 1 t.1 t.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨p, m⟩ hp
    change P 1 p m at hp
    obtain ⟨prime, ⟨r, hr⟩, he, hm, _⟩ := hp
    have hp2 := prime.two_le
    have hsq : (p - 1) / 2 ≤ ((p - 1) / 2) ^ 2 := Nat.le_pow (by decide)
    omega
  unfold a
  rw [empty, Set.ncard_empty]

private theorem bound_from_certificate {mask : ℕ} {roots : List ℕ}
    (good : ∀ m, mask.testBit m = true → 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2)
    (primes : ∀ r ∈ roots, (2 * r + 1).Prime)
    (nd : roots.Nodup)
    (one : (cover mask roots).1 &&& required = required)
    (two : ((cover mask roots).2 ||| remainderMask exceptions) &&& required = required) :
    OMA.R_oeis_a276830_R1.H1 := by
  intro n pos hi
  by_cases hn : n = 1
  · subst n
    simp [a_one]
  have lo : 2 ≤ n := by omega
  have want := required_bit lo hi
  have fst := congrArg (fun m : ℕ => m.testBit n) one
  have snd := congrArg (fun m : ℕ => m.testBit n) two
  simp only [Nat.testBit_land, Nat.testBit_lor, want, Bool.and_true,
    Bool.or_eq_true] at fst snd
  obtain ⟨positive, double⟩ := cover_bounds (n := n) good primes nd
  refine ⟨fun _ => positive fst, ?_⟩
  intro eq
  rcases snd with twoHits | exception
  · have := double twoHits
    omega
  · have listed := remainderMask_sound exceptions exception
    simpa [exceptions, List.mem_cons, Finset.mem_insert, Finset.mem_singleton] using listed

private def smallProduct (B : ℕ) : ℕ :=
  ∏ k ∈ (Finset.range (B + 1)).filter Nat.Prime, k

private def testedPrime (B P n : ℕ) : Bool :=
  if n ≤ B then decide n.Prime else n.gcd P == 1

private theorem testedPrime_eq {B P n : ℕ} (hB : 0 < B) (hP : P = smallProduct B)
    (bound : n < (B + 1) ^ 2) : testedPrime B P n = decide n.Prime := by
  unfold testedPrime
  split
  · rfl
  next above =>
    subst P
    by_cases hp : n.Prime
    · have hc : n.Coprime (smallProduct B) := by
        unfold smallProduct
        apply Nat.Coprime.prod_right
        intro k hk
        have hle : k ≤ B := by
          simpa using (Finset.mem_filter.mp hk).1
        exact hp.coprime_iff_not_dvd.mpr fun h =>
          (not_le_of_gt (by omega : k < n))
            (Nat.le_of_dvd (Finset.mem_filter.mp hk).2.pos h)
      simp [hp, show n.gcd (smallProduct B) = 1 from hc]
    · have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hle : n.minFac ≤ B := by
        by_contra! h
        have hm : (B + 1) ^ 2 ≤ n.minFac ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      have hprime := Nat.minFac_prime (by omega : n ≠ 1)
      have hd : n.minFac ∣ smallProduct B := by
        unfold smallProduct
        exact Finset.dvd_prod_of_mem id
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hprime⟩)
      have hn : n.gcd (smallProduct B) ≠ 1 := by
        intro e
        have h := Nat.dvd_gcd (Nat.minFac_dvd n) hd
        rw [e] at h
        exact hprime.ne_one (Nat.dvd_one.mp h)
      simp [hp, hn]

private def certifiedPrime (p n : ℕ) : Bool :=
  decide (n < 317 ^ 2) && testedPrime 316 p n

private theorem certifiedPrime_sound {p n : ℕ} (prod : p = smallProduct 316)
    (h : certifiedPrime p n = true) : n.Prime := by
  obtain ⟨bound, primality⟩ := Bool.and_eq_true_iff.mp h
  rw [testedPrime_eq (by decide : 0 < 316) prod (of_decide_eq_true bound)] at primality
  exact of_decide_eq_true primality

private def recordRemainder (record : ℕ) : ℕ := record / 128

private def checkRecord (prod : ℕ) (factors : List ℕ) (record : ℕ) : Bool :=
  let m := recordRemainder record
  let label := record % 128
  if label = 0 then m == 1
  else if label = 1 then certifiedPrime prod m
  else
    let p := factors[label - 2]?.getD 0
    certifiedPrime prod p && certifiedPrime prod (m / p) && (p * (m / p) == m)

private theorem checkedRecord_sound {prod record : ℕ} {factors : List ℕ}
    (exactProd : prod = smallProduct 316) (h : checkRecord prod factors record = true) :
    0 < recordRemainder record ∧ (Nat.primeFactorsList (recordRemainder record)).length ≤ 2 := by
  unfold checkRecord at h
  dsimp only at h
  split at h
  · have eq := beq_iff_eq.mp h
    simp [eq]
  next =>
    split at h
    · have hp := certifiedPrime_sound exactProd h
      exact ⟨hp.pos, by simp [Nat.primeFactorsList_prime hp]⟩
    · obtain ⟨checks, eq⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp checks
      have hp := certifiedPrime_sound exactProd left
      have hq := certifiedPrime_sound exactProd right
      rw [← beq_iff_eq.mp eq]
      refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
      rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq]
      simp [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]

private def validMask (mask : ℕ) : Prop :=
  ∀ m, mask.testBit m = true → 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2

private theorem checkedBlock_sound {prod : ℕ} {factors records : List ℕ}
    (exactProd : prod = smallProduct 316) (ok : records.all (checkRecord prod factors) = true) :
    validMask (remainderMask (records.map recordRemainder)) := by
  apply checkedRemainders rfl
  intro m hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  exact checkedRecord_sound exactProd (List.all_eq_true.mp ok r hr)

private theorem validMask_union {a b : ℕ} (ha : validMask a) (hb : validMask b) :
    validMask (a ||| b) := by
  intro m hm
  simp only [Nat.testBit_lor, Bool.or_eq_true] at hm
  exact hm.elim (ha m) (hb m)

private def roots : List ℕ := [
  1, 2, 30, 3, 5, 6, 14, 15, 18, 11, 20, 9, 35, 26, 63, 78, 83, 140, 21, 54, 8, 23, 90, 135, 44,
  53, 33, 168, 98, 95, 39, 36, 114, 153, 158, 48, 105, 210, 176, 68, 89, 138, 165, 50, 56, 99,
  119, 120, 228
]
private def factors : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313
]
private def primeProduct : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exactProduct :
    primeProduct = smallProduct 316 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootChecks :
    roots.all (fun r => certifiedPrime primeProduct (2 * r + 1)) = true := by
  decide +kernel

private theorem rootsPrime : ∀ r ∈ roots, (2 * r + 1).Prime :=
  fun r hr => certifiedPrime_sound exactProduct (List.all_eq_true.mp rootChecks r hr)

private def records0 : List ℕ := [
  128, 257, 385, 514, 641, 770, 897, 1155, 1282, 1409, 1665, 1923, 2177, 2433, 2691, 2818, 2945,
  3204, 3713, 3969, 4227, 4354, 4484, 4737, 4995, 5249, 5505, 6017, 6277, 6531, 6785, 7044, 7299,
  7426, 7553, 7809, 7938, 8324, 8577, 9089, 9345, 9861, 10113, 10625, 10884, 11139, 11393, 11653,
  11907, 12164, 12417, 12929, 13185, 13697, 13953, 14211, 14465, 14724, 15106, 15237, 15494,
  15747, 16257, 16515, 16769, 17029, 17537, 17793, 18051, 18178, 18310, 18564, 18690, 19073,
  19329, 19844, 20097, 20226, 20355, 20613, 20865, 21377, 22659, 22786, 22913, 23169, 23427,
  23684, 23942, 24449, 25217, 25473, 25731, 25858, 25989, 26244, 27009, 27267, 27906, 28295,
  29057, 29313, 30084, 30339, 30593, 30849, 31623, 31875, 32129, 32390, 32897, 33157, 33665,
  33924, 34179, 34433, 34689, 35457, 35969, 36225, 36741, 37000, 37251, 37505, 37764, 38279,
  38533, 38787, 39044, 39297, 39809, 40065, 40194, 40577, 40838, 41091, 41352, 41859, 42369,
  43137, 43395, 43654, 44673, 45185, 45444, 45826, 45953, 46217, 46338, 46724, 47493, 47745,
  48263, 48898, 49793, 50056, 50307, 50564, 51591, 52102, 52353, 52611, 52869, 53379, 53889,
  54661, 55169, 55425, 55945, 56193, 56705, 56964, 57219, 57473, 57734, 58626, 59777, 60037,
  60291, 60550, 61313, 61575, 62084, 62595, 62849, 63621, 64131, 64385, 64644, 65413, 65794, 65924
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked0 :
    records0.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask0 : ℕ := remainderMask (records0.map recordRemainder)
private theorem valid0 : validMask mask0 :=
  checkedBlock_sound exactProduct checked0

private def records1 : List ℕ := [
  66182, 66689, 66945, 67464, 67722, 68231, 68484, 68739, 68866, 69249, 69507, 69764, 70017,
  70537, 70789, 71297, 71559, 72324, 73089, 74115, 74630, 75401, 76419, 76673, 76929, 78465,
  79233, 79618, 79749, 80520, 81027, 81284, 82049, 83078, 83585, 83844, 84353, 84609, 85386,
  85635, 85894, 86145, 86657, 86917, 87171, 87939, 88199, 88449, 89224, 89346, 89729, 89993,
  90370, 91274, 91779, 91906, 92293, 92547, 93954, 94342, 94593, 95105, 95364, 96129, 96387,
  96644, 96897, 97409, 97669, 98050, 98691, 98945, 99721, 99974, 100484, 100737, 101253, 101634,
  102017, 102658, 102790, 103299, 103553, 103809, 104324, 105089, 105345, 105857, 106113, 106371,
  106884, 107266, 107907, 108938, 109697, 109953, 110465, 110724, 111238, 111495, 112257, 112515,
  112769, 113025, 113537, 113797, 114313, 114564, 115083, 115336, 115844, 116609, 116870, 117381,
  117633, 117891, 118913, 119427, 119937, 120449, 120714, 121479, 121985, 122244, 122626, 122757,
  123020, 123524, 124289, 124549, 124674, 125057, 126602, 126849, 127364, 127617, 128392, 129411,
  130689, 131463, 131969, 132744, 133251, 133509, 134019, 134529, 135044, 135555, 136582, 136833,
  137859, 138119, 138378, 139137, 139649, 139905, 140677, 140931, 142214, 142724, 143497, 144513,
  145539, 146053, 146828, 147075, 147329, 148361, 149124, 149637, 149889, 150662, 152203, 152964,
  153346, 153478, 153729, 154244, 154504, 155013, 155265, 156545, 156930, 157059, 157313, 157569,
  158466, 158856, 159873, 160389, 160899, 161153
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked1 :
    records1.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask1 : ℕ := remainderMask (records1.map recordRemainder) ||| mask0
private theorem valid1 : validMask mask1 :=
  validMask_union (checkedBlock_sound exactProduct checked1) valid0

private def records2 : List ℕ := [
  161415, 162181, 162700, 163457, 163713, 164484, 164993, 166017, 166529, 167170, 168071, 168833,
  169089, 169857, 171912, 172164, 172419, 172933, 173706, 174209, 174850, 175245, 176517, 176769,
  177027, 177284, 177545, 177795, 178055, 179331, 180353, 180616, 181124, 181383, 181506, 182145,
  182657, 183939, 184454, 185217, 185729, 186508, 186753, 187524, 188039, 188289, 188547, 189061,
  190337, 190593, 191105, 191619, 191873, 192902, 193155, 193672, 195718, 196747, 197258, 197505,
  198273, 199044, 199813, 200067, 201089, 201865, 202113, 202625, 204034, 204929, 205953, 206465,
  207489, 207747, 208257, 208773, 210178, 210316, 210690, 211844, 213377, 213633, 214149, 215182,
  215684, 215941, 216195, 216457, 217217, 217991, 218499, 218753, 219019, 219784, 220289, 220930,
  222084, 222605, 223364, 224136, 225153, 226050, 226443, 227457, 227975, 228225, 229510, 230277,
  230529, 231809, 233091, 234124, 234884, 235142, 235913, 236417, 237192, 237699, 237826, 238724,
  239745, 240513, 241029, 242060, 242307, 242434, 242821, 243329, 243590, 244362, 245641, 246670,
  246915, 247425, 247943, 248197, 248451, 248715, 250505, 250755, 251021, 251271, 252038, 253059,
  253573, 253827, 254084, 254854, 255617, 255873, 256644, 259457, 259971, 260233, 260993, 261764,
  262026, 262275, 262533, 263938, 265097, 265868, 266625, 267137, 268164, 269058, 271750, 273537,
  275077, 275585, 275844, 276099, 277124, 278158, 279171, 279437, 280834, 280964, 281985, 282497,
  282768, 283265, 283524, 283779, 284037, 284289, 285064, 285578, 286337, 286593, 287105, 288129
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked2 :
    records2.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask2 : ℕ := remainderMask (records2.map recordRemainder) ||| mask1
private theorem valid2 : validMask mask2 :=
  validMask_union (checkedBlock_sound exactProduct checked2) valid1

private def records3 : List ℕ := [
  288909, 289026, 290177, 292227, 292484, 295044, 295299, 295809, 296324, 296581, 297094, 297354,
  298884, 299393, 299778, 300417, 301191, 301957, 302211, 302472, 303242, 304769, 305793, 306051,
  306305, 306564, 308609, 309646, 310659, 310917, 311427, 311684, 311937, 312449, 312709, 313090,
  313217, 313484, 314753, 315018, 316035, 317325, 317571, 317831, 318339, 318601, 319364, 320385,
  321159, 321669, 321924, 324232, 324751, 325505, 326273, 327297, 327555, 328070, 328584, 329859,
  330113, 331143, 331649, 333193, 333444, 334724, 334977, 335489, 335759, 336269, 336518, 336771,
  337025, 337666, 339075, 339334, 339589, 340353, 340611, 340865, 341640, 341889, 342657, 343173,
  343425, 343937, 345473, 346244, 347009, 347265, 348291, 349313, 349827, 350084, 350849, 351111,
  351630, 351873, 353414, 354696, 354960, 355717, 356484, 356739, 356993, 357249, 359301, 360324,
  360833, 361347, 363137, 363651, 364164, 364929, 365444, 365697, 365955, 366469, 366850, 368513,
  369284, 369537, 370817, 371079, 371331, 372867, 373898, 374157, 375171, 375684, 376456, 377475,
  377735, 379524, 380289, 382347, 383364, 383873, 384644, 385674, 386433, 387459, 387719, 387973,
  388484, 388737, 389512, 390273, 391809, 393864, 395393, 395654, 395907, 396164, 396425, 396675,
  396933, 397703, 397953, 398470, 400780, 401031, 402178, 403338, 405377, 407937, 408716, 409226,
  409477, 409985, 410753, 411524, 411777, 414084, 414606, 414853, 414978, 415624, 417153, 417411,
  418437, 418689, 419074, 419715, 420745, 421764, 422273, 423555, 425345, 426369, 427152, 428680
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked3 :
    records3.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask3 : ℕ := remainderMask (records3.map recordRemainder) ||| mask2
private theorem valid3 : validMask mask3 :=
  validMask_union (checkedBlock_sound exactProduct checked3) valid2

private def records4 : List ℕ := [
  428931, 429953, 430209, 431235, 431489, 432262, 433284, 433539, 434831, 435337, 435598, 436097,
  436865, 437894, 438666, 439184, 440201, 441473, 442244, 443265, 443777, 444033, 446595, 446849,
  448644, 449409, 450177, 450693, 453507, 455297, 455553, 457089, 457986, 459405, 460690, 461187,
  462218, 462977, 463618, 464521, 466821, 469124, 469635, 470145, 470919, 472449, 472707, 472964,
  475011, 475280, 476033, 476307, 477057, 479113, 479619, 480644, 481409, 482433, 483977, 484484,
  484741, 485256, 486017, 487044, 487821, 488582, 489871, 490625, 491139, 491398, 491658, 492417,
  492675, 493185, 493960, 494724, 495249, 498051, 498312, 499077, 499344, 499587, 501377, 501891,
  503169, 503948, 506002, 506499, 506765, 507016, 507267, 508555, 509571, 510855, 512129, 513161,
  515457, 516742, 516997, 517511, 517764, 518529, 519044, 519426, 521345, 522113, 522627, 523155,
  523649, 523905, 524931, 525444, 525570, 525957, 526209, 526724, 527495, 529284, 529793, 530062,
  530564, 534274, 536210, 536964, 539270, 540033, 540558, 541313, 541569, 543105, 546435, 546945,
  548225, 548610, 548739, 548993, 549764, 550275, 551564, 552324, 553857, 555393, 555651, 555919,
  556937, 557187, 557826, 558465, 558982, 559240, 559745, 560259, 560523, 560775, 561550, 562314,
  562817, 563089, 563844, 564614, 565124, 565381, 565889, 566145, 566665, 566927, 567684, 569475,
  570003, 572046, 572296, 573315, 573569, 575619, 576133, 576897, 577415, 578177, 579717, 580227,
  580354, 580743, 582017, 582273, 582795, 583044, 583568, 583809, 584577, 584835, 585093, 585474
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked4 :
    records4.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask4 : ℕ := remainderMask (records4.map recordRemainder) ||| mask3
private theorem valid4 : validMask mask4 :=
  validMask_union (checkedBlock_sound exactProduct checked4) valid3

private def records5 : List ℕ := [
  585866, 586121, 586625, 587649, 587907, 588164, 589185, 589958, 590469, 591618, 592261, 593038,
  593793, 594305, 594564, 595073, 596355, 596626, 596865, 597383, 598145, 598786, 599684, 599951,
  601485, 601731, 602244, 602760, 603013, 603394, 604289, 604545, 605313, 606084, 606854, 606978,
  608129, 608916, 609670, 610441, 610695, 611973, 612225, 612610, 612737, 612993, 613505, 615816,
  616577, 616851, 617091, 618118, 618369, 618884, 619141, 619395, 619664, 621194, 621444, 621699,
  622209, 622988, 623489, 623750, 624257, 625793, 626068, 626434, 627585, 628101, 628353, 629124,
  631425, 631554, 634497, 635269, 635777, 636033, 637319, 637576, 639105, 639625, 640385, 642187,
  642945, 643462, 644229, 644993, 645764, 646796, 647553, 648083, 648845, 649857, 650115, 651137,
  651397, 651651, 652419, 653444, 654217, 654465, 655233, 656259, 656522, 656773, 657542, 658065,
  658317, 659585, 659844, 660615, 661124, 661635, 663445, 664193, 666510, 668040, 671364, 672644,
  672901, 673155, 673409, 673673, 674945, 675713, 675969, 677524, 679553, 679824, 681345, 681861,
  682134, 684164, 684417, 684675, 685201, 685962, 686211, 686476, 686979, 689029, 689537, 690305,
  691073, 691334, 692613, 693633, 694018, 694931, 695169, 696449, 697473, 698244, 698769, 700035,
  700289, 700551, 701057, 701698, 702598, 703626, 704129, 704770, 704897, 705157, 705677, 705924,
  706433, 706689, 707457, 709003, 709251, 709764, 712065, 712585, 712833, 714369, 714884, 715149,
  715649, 716678, 716931, 717973, 718220, 718724, 719235, 720519, 720771, 721039, 721539, 721793
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked5 :
    records5.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask5 : ℕ := remainderMask (records5.map recordRemainder) ||| mask4
private theorem valid5 : validMask mask5 :=
  validMask_union (checkedBlock_sound exactProduct checked5) valid4

private def records6 : List ℕ := [
  722049, 722564, 722817, 723329, 724353, 724869, 725905, 729486, 729729, 731009, 732562, 733320,
  734595, 735621, 735873, 736390, 736644, 737924, 738198, 738954, 739713, 740997, 741249, 742275,
  743297, 743565, 748419, 750209, 751233, 752513, 752769, 755080, 755585, 756361, 756618, 757395,
  759432, 759939, 760193, 761734, 762770, 763011, 763284, 764293, 765315, 765569, 766337, 766609,
  767877, 768644, 769155, 769669, 770182, 771713, 772737, 774017, 774531, 774785, 775574, 776324,
  778113, 778371, 779139, 781708, 781966, 783489, 784262, 784769, 785797, 786305, 786564, 787844,
  788355, 788627, 790145, 791684, 792195, 794757, 796289, 797063, 797313, 799107, 799364, 799617,
  799875, 801158, 801411, 802179, 802433, 802689, 803974, 804243, 804737, 805001, 805764, 806019,
  806273, 807809, 808577, 810113, 810375, 811137, 811395, 812422, 812677, 813185, 813953, 814977,
  815498, 816261, 817539, 818564, 818817, 819341, 819970, 820111, 820611, 821124, 822657, 822915,
  823429, 823950, 824208, 824712, 824964, 826244, 826502, 826755, 829569, 829827, 830343, 831119,
  831892, 832770, 835475, 835713, 836739, 836999, 838017, 840065, 841089, 841857, 842369, 844164,
  844673, 845058, 845444, 846214, 846472, 846983, 847491, 848130, 848517, 848777, 849537, 849795,
  851091, 852867, 853893, 858505, 858753, 861315, 862337, 862602, 864907, 865409, 866196, 866437,
  866951, 867586, 867713, 868742, 869249, 869505, 870279, 870785, 871299, 871558, 872584, 873097,
  873345, 875397, 875649, 876430, 878211, 878724, 880515, 882051, 882946, 883844, 884609, 884876
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked6 :
    records6.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask6 : ℕ := remainderMask (records6.map recordRemainder) ||| mask5
private theorem valid6 : validMask mask6 :=
  validMask_union (checkedBlock_sound exactProduct checked6) valid5

private def records7 : List ℕ := [
  886659, 887427, 887941, 892553, 895875, 896129, 896400, 898433, 900748, 901505, 903426, 904069,
  904833, 905091, 905350, 905986, 906113, 906390, 907145, 907653, 908034, 908684, 910467, 910982,
  911489, 912771, 913284, 915075, 917124, 918915, 920705, 920964, 923265, 923781, 924556, 925573,
  926337, 927617, 927878, 928131, 930694, 933005, 933258, 933764, 934804, 935297, 935553, 935811,
  936085, 937347, 939651, 939909, 941701, 942216, 942477, 943766, 944528, 945560, 946057, 946823,
  947590, 947844, 949377, 949506, 951171, 952964, 953995, 954497, 955272, 955524, 956300, 957569,
  957829, 958593, 962454, 965249, 965513, 966273, 967044, 967809, 969345, 970625, 971393, 971907,
  972034, 972437, 973697, 973957, 974474, 974724, 974979, 975241, 976515, 978819, 981633, 981891,
  983937, 985231, 985473, 987014, 988293, 988545, 990339, 991635, 992897, 993153, 993669, 993924,
  996239, 996743, 997505, 997764, 998539, 999830, 1000071, 1003144, 1003649, 1004688, 1004931,
  1006977, 1007496, 1008257, 1009410, 1013124, 1016200, 1016451, 1018518, 1019788, 1021059,
  1021186, 1023105, 1023622, 1024401, 1024644, 1025794, 1026695, 1027971, 1028484, 1030275,
  1031301, 1031811, 1032324, 1035393, 1035905, 1036929, 1037444, 1038209, 1038977, 1039242,
  1039745, 1040518, 1040784, 1041795, 1042312, 1042817, 1047684, 1047939, 1048201, 1048449,
  1049221, 1052547, 1055894, 1056906, 1057414, 1057665, 1058945, 1060484, 1061249, 1062531,
  1063557, 1064324, 1064577, 1065862, 1066631, 1067404, 1069185, 1069715, 1070465, 1070979,
  1073048, 1073537, 1073793, 1075085, 1075340, 1075587, 1076101, 1076355, 1078913, 1079554,
  1084557, 1085331, 1086084
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked7 :
    records7.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask7 : ℕ := remainderMask (records7.map recordRemainder) ||| mask6
private theorem valid7 : validMask mask7 :=
  validMask_union (checkedBlock_sound exactProduct checked7) valid6

private def records8 : List ℕ := [
  1086599, 1086853, 1088390, 1089172, 1089411, 1089665, 1090437, 1090818, 1091715, 1093764,
  1093890, 1094296, 1095311, 1096583, 1097091, 1097345, 1098122, 1099911, 1100417, 1100673,
  1101189, 1102231, 1102724, 1103501, 1105809, 1107342, 1108357, 1108611, 1109124, 1110657,
  1111433, 1114244, 1114755, 1115265, 1115394, 1116930, 1117569, 1118337, 1119617, 1120131,
  1120385, 1121924, 1123971, 1124225, 1126785, 1128579, 1131778, 1133955, 1135491, 1136519,
  1137284, 1138305, 1138434, 1139078, 1139595, 1140370, 1141389, 1141894, 1142679, 1142913,
  1143425, 1143684, 1144197, 1144449, 1144964, 1145729, 1147650, 1148289, 1151873, 1152129,
  1152387, 1152644, 1152897, 1153409, 1153794, 1155974, 1156741, 1157505, 1158790, 1159044,
  1159299, 1159553, 1160577, 1160835, 1162117, 1162636, 1163649, 1164422, 1165185, 1165701,
  1166724, 1167493, 1167747, 1169025, 1171077, 1172097, 1173401, 1174145, 1175169, 1175427,
  1175937, 1177224, 1177473, 1179783, 1181318, 1182339, 1182593, 1183621, 1183875, 1185682,
  1186179, 1186710, 1187586, 1188225, 1188749, 1190280, 1190549, 1192084, 1194884, 1195905,
  1197444, 1198467, 1198724, 1199489, 1200536, 1201806, 1202049, 1203585, 1203970, 1204106,
  1205633, 1205889, 1207169, 1207425, 1207937, 1208193, 1208964, 1211009, 1211265, 1213577,
  1214595, 1215617, 1216131, 1217165, 1218188, 1218306, 1218689, 1219719, 1220484, 1221507,
  1224324, 1225347, 1225875, 1227407, 1232259, 1232513, 1234305, 1235073, 1235331, 1235844,
  1236359, 1237897, 1238152, 1238657, 1240193, 1246593, 1246978, 1247105, 1247364, 1247873,
  1248387, 1248644, 1250691, 1253249, 1254042, 1254286, 1255809, 1258625, 1261202, 1263489,
  1266819, 1267587, 1268097, 1270145, 1270913, 1272066, 1274499, 1275013, 1278084, 1278339,
  1278597, 1279107
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked8 :
    records8.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask8 : ℕ := remainderMask (records8.map recordRemainder) ||| mask7
private theorem valid8 : validMask mask8 :=
  validMask_union (checkedBlock_sound exactProduct checked8) valid7

private def records9 : List ℕ := [
  1279364, 1281153, 1281924, 1282447, 1283469, 1283715, 1283973, 1284247, 1284737, 1287044,
  1288833, 1290376, 1290627, 1294996, 1295235, 1297284, 1298838, 1300101, 1301379, 1302147,
  1302657, 1303432, 1304202, 1307784, 1309329, 1311885, 1313924, 1315471, 1317262, 1317634,
  1318529, 1320065, 1322754, 1323778, 1324164, 1324695, 1325697, 1326215, 1326479, 1327233,
  1327491, 1328773, 1329027, 1330434, 1331331, 1331844, 1333124, 1333382, 1333896, 1335425,
  1337228, 1337733, 1338753, 1339138, 1340547, 1341584, 1343109, 1345665, 1346183, 1347713,
  1349272, 1349890, 1350033, 1350803, 1351044, 1351553, 1356929, 1358465, 1359747, 1360769,
  1361542, 1362051, 1362690, 1363082, 1364097, 1365891, 1367174, 1367684, 1369479, 1370244,
  1371009, 1371524, 1372309, 1373825, 1374593, 1374858, 1376908, 1377924, 1379715, 1382273,
  1382533, 1383323, 1383817, 1384844, 1385091, 1387137, 1387395, 1387661, 1387909, 1388417,
  1389185, 1391768, 1394307, 1394564, 1394824, 1395585, 1396611, 1398915, 1399176, 1400716,
  1401744, 1403782, 1405313, 1406859, 1407880, 1409667, 1409924, 1410435, 1411726, 1412484,
  1415297, 1417089, 1418373, 1419399, 1419651, 1420678, 1420936, 1421444, 1422977, 1423233,
  1426055, 1429889, 1430917, 1431441, 1432212, 1432964, 1434758, 1435265, 1440129, 1440897,
  1441409, 1444227, 1446273, 1446531, 1447567, 1451139, 1452164, 1452929, 1453185, 1454470,
  1455233, 1456268, 1456515, 1459073, 1459335, 1459844, 1460609, 1460891, 1462145, 1463684,
  1464456, 1465217, 1466757, 1467267, 1469066, 1470084, 1470593, 1470849, 1471875, 1474702,
  1477251, 1478273, 1478529, 1480076, 1482381, 1483668, 1483905, 1484677, 1486216, 1488771,
  1490053, 1492097, 1492377, 1492893, 1496193, 1497473, 1498244, 1498506, 1500553, 1501325,
  1502866, 1503105
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked9 :
    records9.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask9 : ℕ := remainderMask (records9.map recordRemainder) ||| mask8
private theorem valid9 : validMask mask9 :=
  validMask_union (checkedBlock_sound exactProduct checked9) valid8

private def records10 : List ℕ := [
  1503624, 1504644, 1504899, 1506711, 1507457, 1507713, 1508225, 1508993, 1509255, 1509507,
  1514115, 1515393, 1516933, 1517717, 1518219, 1518465, 1521284, 1522817, 1523331, 1523585,
  1523844, 1525384, 1526935, 1528964, 1529985, 1531269, 1532033, 1535124, 1535364, 1538195,
  1538691, 1538950, 1539722, 1542021, 1542273, 1543299, 1543426, 1544067, 1544582, 1546884,
  1547010, 1549697, 1550724, 1553030, 1554819, 1555587, 1556609, 1557647, 1557891, 1559175,
  1560470, 1561217, 1562244, 1562763, 1564035, 1565831, 1566593, 1568129, 1569665, 1570947,
  1571715, 1572245, 1576606, 1576858, 1577345, 1580689, 1583000, 1584771, 1585284, 1585799,
  1586049, 1587075, 1587329, 1587607, 1589379, 1589638, 1591180, 1592197, 1593490, 1594755,
  1595016, 1596291, 1600385, 1601157, 1601409, 1603330, 1603457, 1603971, 1606914, 1607307,
  1608833, 1609095, 1609857, 1611393, 1613701, 1615751, 1616776, 1618049, 1618817, 1619844,
  1621393, 1621889, 1623430, 1624707, 1625735, 1625985, 1626773, 1628547, 1629315, 1630352,
  1630593, 1631364, 1633026, 1633413, 1636227, 1637249, 1642638, 1643405, 1643649, 1646979,
  1647240, 1649031, 1649793, 1650051, 1650305, 1651458, 1652609, 1653633, 1654917, 1655188,
  1656449, 1657482, 1662854, 1664129, 1665153, 1666179, 1666699, 1669505, 1669764, 1670019,
  1671302, 1672598, 1672837, 1674396, 1675905, 1678213, 1678983, 1679235, 1682178, 1683589,
  1684353, 1686147, 1687937, 1688451, 1691014, 1691286, 1693595, 1696395, 1698435, 1698698,
  1700484, 1701249, 1701764, 1702801, 1705347, 1707393, 1707910, 1708677, 1709444, 1710220,
  1711491, 1712520, 1713542, 1714053, 1715073, 1716609, 1717124, 1717377, 1717506, 1718156,
  1719684, 1720217, 1720707, 1722497, 1722767, 1723265, 1723524, 1724033, 1724297, 1724674,
  1727364, 1730181
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked10 :
    records10.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask10 : ℕ := remainderMask (records10.map recordRemainder) ||| mask9
private theorem valid10 : validMask mask10 :=
  validMask_union (checkedBlock_sound exactProduct checked10) valid9

private def records11 : List ℕ := [
  1731973, 1732484, 1732995, 1736324, 1736835, 1741964, 1743505, 1745802, 1746564, 1746819,
  1747073, 1747844, 1749633, 1752449, 1754005, 1754244, 1754753, 1755394, 1758598, 1758978,
  1759364, 1759634, 1759875, 1761924, 1763466, 1765511, 1766273, 1766541, 1767297, 1767813,
  1768590, 1769354, 1770369, 1770884, 1774467, 1777284, 1780865, 1781379, 1781644, 1782915,
  1783425, 1784964, 1785219, 1785733, 1786244, 1786504, 1789317, 1790357, 1791617, 1793153,
  1793409, 1793924, 1794435, 1794693, 1794957, 1796225, 1796739, 1797019, 1798022, 1799560,
  1801089, 1804946, 1807237, 1807755, 1808775, 1813124, 1813388, 1815431, 1817217, 1817734,
  1818759, 1819524, 1820050, 1821070, 1822346, 1824644, 1825026, 1825415, 1826182, 1826949,
  1827742, 1829260, 1830785, 1831044, 1831566, 1833857, 1835399, 1838979, 1840515, 1842317,
  1842819, 1843329, 1844097, 1845633, 1846018, 1846530, 1850010, 1851009, 1852299, 1854593,
  1855107, 1857674, 1859974, 1860737, 1862529, 1863297, 1864581, 1870467, 1870992, 1871489,
  1872257, 1872513, 1873025, 1874842, 1877250, 1877379, 1878663, 1879185, 1879945, 1880205,
  1880709, 1881473, 1881747, 1883024, 1883265, 1884545, 1885059, 1886849, 1887114, 1887617,
  1890177, 1891461, 1891713, 1892484, 1893253, 1893507, 1894017, 1895811, 1898115, 1898369,
  1900164, 1900684, 1900929, 1902977, 1903491, 1906321, 1909381, 1910145, 1912193, 1913729,
  1916033, 1917064, 1918341, 1919364, 1919619, 1920133, 1920644, 1921416, 1922968, 1924354,
  1924742, 1926030, 1929345, 1929857, 1930625, 1931415, 1932164, 1932428, 1933190, 1933963,
  1934724, 1936261, 1937537, 1939358, 1939714, 1941250, 1942145, 1942927, 1943684, 1945473,
  1946244, 1948300, 1948551, 1950849, 1952389, 1953411, 1954689, 1956737, 1957518, 1958146,
  1959044, 1959297
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked11 :
    records11.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask11 : ℕ := remainderMask (records11.map recordRemainder) ||| mask10
private theorem valid11 : validMask mask11 :=
  validMask_union (checkedBlock_sound exactProduct checked11) valid10

private def records12 : List ℕ := [
  1959827, 1960065, 1962884, 1964290, 1964444, 1965699, 1965953, 1970049, 1970564, 1971329,
  1971606, 1973893, 1975951, 1976193, 1976705, 1976964, 1977477, 1978114, 1983617, 1984397,
  1985159, 1985667, 1986306, 1987457, 1987729, 1988739, 1989006, 1989764, 1990529, 1991312,
  1992833, 1993869, 1994369, 1994625, 1995916, 1996681, 1997444, 1997697, 1999233, 2003590,
  2004609, 2005889, 2006149, 2007425, 2008707, 2009222, 2009475, 2010762, 2011011, 2012038,
  2013825, 2016137, 2016901, 2017409, 2018177, 2018439, 2019983, 2020227, 2020737, 2023553,
  2026884, 2027408, 2028164, 2030475, 2030850, 2031506, 2033029, 2035844, 2036097, 2036355,
  2037382, 2040457, 2040733, 2042753, 2043014, 2043781, 2044545, 2045063, 2046849, 2048897,
  2049157, 2049684, 2050456, 2053007, 2053764, 2055809, 2058117, 2058375, 2059649, 2062209,
  2063754, 2066049, 2067595, 2068611, 2068738, 2070661, 2071425, 2071937, 2072705, 2078595,
  2078878, 2079117, 2079873, 2080131, 2080899, 2081173, 2081924, 2083470, 2085507, 2085634,
  2085764, 2086031, 2086529, 2087568, 2089097, 2090115, 2090373, 2090754, 2091393, 2092673,
  2093444, 2093702, 2094209, 2100371, 2100609, 2101377, 2101506, 2102657, 2103171, 2103425,
  2103939, 2106501, 2108047, 2109569, 2110598, 2111364, 2111877, 2112139, 2112387, 2114691,
  2115330, 2115987, 2118785, 2119563, 2121110, 2122130, 2122371, 2122498, 2123409, 2123664,
  2124164, 2125960, 2127233, 2127494, 2128263, 2129154, 2131073, 2131329, 2131844, 2133655,
  2134919, 2135173, 2136705, 2137234, 2138370, 2140549, 2141835, 2142084, 2143107, 2145153,
  2146446, 2146947, 2148737, 2149020, 2149509, 2149764, 2150545, 2154369, 2155167, 2157193,
  2157444, 2160513, 2164365, 2165637, 2165889, 2166018, 2167937, 2168199, 2168964, 2169987,
  2170244, 2170508
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked12 :
    records12.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask12 : ℕ := remainderMask (records12.map recordRemainder) ||| mask11
private theorem valid12 : validMask mask12 :=
  validMask_union (checkedBlock_sound exactProduct checked12) valid11

private def records13 : List ℕ := [
  2172291, 2173569, 2175897, 2176899, 2178955, 2180484, 2180998, 2181249, 2183309, 2183557,
  2185103, 2185857, 2186630, 2187905, 2189187, 2189697, 2194823, 2195592, 2196738, 2197377,
  2198926, 2201756, 2202753, 2203011, 2203269, 2204052, 2206342, 2207364, 2207619, 2209422,
  2209683, 2210188, 2211725, 2212098, 2212484, 2213249, 2215044, 2215561, 2216324, 2218884,
  2219397, 2220164, 2223747, 2225025, 2225793, 2227104, 2227329, 2229891, 2230923, 2232705,
  2233238, 2233996, 2235017, 2236289, 2237571, 2237825, 2239364, 2241688, 2242433, 2242693,
  2243464, 2244249, 2246019, 2247816, 2248582, 2249345, 2250113, 2250884, 2252931, 2253953,
  2254214, 2257284, 2258307, 2258821, 2261124, 2261633, 2261902, 2263425, 2263946, 2264964,
  2266497, 2267033, 2267265, 2270084, 2271873, 2275722, 2277249, 2278533, 2278793, 2280080,
  2281109, 2282632, 2283137, 2283909, 2284679, 2285701, 2286225, 2286850, 2286984, 2290049,
  2293124, 2296193, 2297249, 2299011, 2299524, 2301057, 2303746, 2304258, 2306191, 2306691,
  2306964, 2308484, 2308744, 2309249, 2310017, 2310789, 2311553, 2312324, 2313096, 2313857,
  2316546, 2316938, 2317705, 2319489, 2320515, 2320769, 2321541, 2322051, 2322305, 2323333,
  2323844, 2326152, 2329228, 2331524, 2333062, 2333313, 2336385, 2336514, 2342529, 2343809,
  2344065, 2344837, 2347395, 2348421, 2349185, 2349958, 2350724, 2350977, 2351874, 2355075,
  2356366, 2358657, 2360193, 2362497, 2363009, 2363277, 2366084, 2366595, 2367105, 2367879,
  2369437, 2370435, 2371717, 2372993, 2373764, 2378625, 2379137, 2379651, 2382977, 2384519,
  2386053, 2386827, 2387594, 2388867, 2389124, 2390913, 2394769, 2397075, 2398597, 2399105,
  2402466, 2402945, 2403973, 2404995, 2405634, 2406278, 2407557, 2410121, 2412164, 2412432,
  2412933, 2414471
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked13 :
    records13.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask13 : ℕ := remainderMask (records13.map recordRemainder) ||| mask12
private theorem valid13 : validMask mask13 :=
  validMask_union (checkedBlock_sound exactProduct checked13) valid12

private def records14 : List ℕ := [
  2415874, 2419342, 2420609, 2420865, 2422176, 2422922, 2425217, 2425477, 2425731, 2425990,
  2429838, 2432920, 2433411, 2434698, 2435473, 2435715, 2436737, 2437538, 2440070, 2440833,
  2443656, 2444693, 2445058, 2445189, 2445978, 2447235, 2448268, 2449539, 2449793, 2452865,
  2455169, 2455941, 2459009, 2459265, 2463109, 2464644, 2465924, 2466177, 2466693, 2467469,
  2467719, 2468993, 2470810, 2471553, 2479237, 2479745, 2480513, 2481537, 2483844, 2484359,
  2485635, 2486145, 2486913, 2488197, 2488707, 2492289, 2492547, 2495131, 2497438, 2498949,
  2500484, 2501505, 2502022, 2502303, 2510470, 2510724, 2512265, 2512788, 2514051, 2514564,
  2515343, 2515587, 2515844, 2516226, 2516355, 2517250, 2518172, 2518918, 2519937, 2522499,
  2525571, 2526084, 2526593, 2526857, 2530449, 2530696, 2532246, 2532752, 2535814, 2536833,
  2537091, 2538135, 2538884, 2539905, 2541699, 2541957, 2543500, 2544540, 2545042, 2546049,
  2547333, 2548367, 2548611, 2549633, 2551177, 2551937, 2553473, 2555009, 2557059, 2557313,
  2559105, 2559617, 2560408, 2561924, 2562306, 2562435, 2565003, 2569864, 2569986, 2570383,
  2571925, 2572699, 2573444, 2574977, 2576513, 2578305, 2580226, 2580361, 2581898, 2584199,
  2584467, 2585225, 2589569, 2589825, 2592644, 2592912, 2593409, 2596227, 2596995, 2598289,
  2598807, 2600582, 2601857, 2602123, 2604417, 2604944, 2605314, 2605697, 2606469, 2607233,
  2607747, 2612355, 2613637, 2615169, 2616705, 2618244, 2619524, 2620035, 2621571, 2621825,
  2623875, 2626689, 2627463, 2629890, 2631044, 2631315, 2632852, 2633091, 2634374, 2635395,
  2637190, 2638993, 2640257, 2641284, 2641793, 2642564, 2644865, 2647810, 2649219, 2649760,
  2651043, 2652291, 2653321, 2653569, 2654466, 2656131, 2657924, 2660229, 2660484, 2662021,
  2663297, 2665104
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked14 :
    records14.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask14 : ℕ := remainderMask (records14.map recordRemainder) ||| mask13
private theorem valid14 : validMask mask14 :=
  validMask_union (checkedBlock_sound exactProduct checked14) valid13

private def records15 : List ℕ := [
  2666381, 2667156, 2667913, 2668673, 2670476, 2671745, 2673027, 2674055, 2675073, 2675585,
  2676614, 2677383, 2678664, 2681994, 2682753, 2683265, 2684308, 2685062, 2685569, 2687109,
  2688901, 2691720, 2691969, 2692995, 2693265, 2694797, 2695553, 2697097, 2697351, 2697861,
  2698371, 2699393, 2700929, 2701200, 2702979, 2703489, 2704515, 2705154, 2705793, 2707335,
  2709395, 2710156, 2711186, 2712705, 2714499, 2716289, 2718854, 2720151, 2720401, 2721157,
  2723975, 2724225, 2725011, 2725764, 2727555, 2729859, 2731649, 2733217, 2733444, 2734467,
  2736513, 2737539, 2739592, 2741633, 2742018, 2744964, 2745737, 2745987, 2746511, 2748037,
  2748574, 2749569, 2750337, 2750849, 2752385, 2754177, 2754689, 2756243, 2757255, 2759297,
  2759938, 2760065, 2762115, 2762373, 2762655, 2763137, 2766209, 2768527, 2768794, 2772738,
  2773895, 2774274, 2774673, 2775425, 2775684, 2775939, 2776478, 2776964, 2777223, 2777729,
  2778760, 2779011, 2779265, 2781315, 2781580, 2782851, 2784897, 2786050, 2786945, 2788484,
  2790273, 2790785, 2793089, 2793379, 2794136, 2796421, 2797702, 2797953, 2798724, 2799489,
  2801047, 2801551, 2802051, 2804872, 2805642, 2805891, 2807937, 2808461, 2809488, 2810244,
  2810757, 2811267, 2811782, 2812320, 2813057, 2814084, 2814210, 2815875, 2817665, 2820230,
  2822019, 2822529, 2822787, 2823815, 2824843, 2826113, 2827143, 2828425, 2830724, 2830984,
  2832513, 2834817, 2836877, 2837637, 2838915, 2839429, 2841764, 2843290, 2845313, 2846084,
  2846858, 2849153, 2850945, 2851457, 2851713, 2853004, 2856081, 2856324, 2856838, 2857218,
  2861719, 2862977, 2863491, 2864259, 2864769, 2865555, 2866049, 2867599, 2867844, 2869124,
  2869387, 2870918, 2871171, 2872201, 2874504, 2875011, 2875269, 2875524, 2878367, 2879619,
  2880129, 2881409
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked15 :
    records15.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask15 : ℕ := remainderMask (records15.map recordRemainder) ||| mask14
private theorem valid15 : validMask mask15 :=
  validMask_union (checkedBlock_sound exactProduct checked15) valid14

private def records16 : List ℕ := [
  2882437, 2882691, 2882971, 2883719, 2883969, 2886021, 2886531, 2886793, 2888577, 2889089,
  2890132, 2892434, 2893189, 2894465, 2894724, 2897031, 2897537, 2898051, 2902659, 2902913,
  2903427, 2906370, 2908035, 2910084, 2912901, 2913158, 2914179, 2914693, 2914947, 2917514,
  2920841, 2922125, 2922884, 2924694, 2925953, 2926983, 2927489, 2928257, 2930054, 2930821,
  2931329, 2931597, 2932870, 2933379, 2935937, 2937746, 2938502, 2941318, 2942084, 2946689,
  2947457, 2948993, 2949507, 2951553, 2951811, 2955137, 2957955, 2959753, 2960539, 2962070,
  2963331, 2965635, 2966145, 2967684, 2968964, 2969729, 2971299, 2973057, 2973575, 2973829,
  2975364, 2975892, 2976129, 2978691, 2980484, 2982017, 2982789, 2984194, 2984324, 2984581,
  2986625, 2987393, 2987656, 2990724, 2990979, 2991233, 2992796, 2993044, 2994340, 2998162,
  2998917, 3002244, 3002753, 3003788, 3004035, 3005329, 3009669, 3009924, 3011461, 3012737,
  3013511, 3015555, 3016065, 3019660, 3020421, 3021058, 3021185, 3023235, 3024771, 3027075,
  3027714, 3028370, 3033987, 3034533, 3042177, 3042694, 3042945, 3043074, 3043971, 3044993,
  3045764, 3046033, 3047811, 3053187, 3055233, 3056513, 3057795, 3058826, 3061124, 3062160,
  3062913, 3064473, 3064964, 3065992, 3067524, 3068038, 3069315, 3072129, 3073794, 3074945,
  3076227, 3078273, 3078531, 3081089, 3082884, 3085953, 3086979, 3087489, 3088266, 3089025,
  3089537, 3092355, 3094913, 3095169, 3097985, 3099795, 3101061, 3102853, 3103617, 3105673,
  3107715, 3108229, 3108772, 3110537, 3111044, 3112856, 3114113, 3114627, 3115910, 3116931,
  3118216, 3119235, 3121284, 3123335, 3125633, 3126663, 3127174, 3127941, 3128451, 3131027,
  3131791, 3133569, 3136258, 3137440, 3137924, 3141009, 3141764, 3142529, 3142799, 3143566,
  3145089, 3145347
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked16 :
    records16.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask16 : ℕ := remainderMask (records16.map recordRemainder) ||| mask15
private theorem valid16 : validMask mask16 :=
  validMask_union (checkedBlock_sound exactProduct checked16) valid15

private def records17 : List ℕ := [
  3146384, 3147146, 3148164, 3150501, 3151004, 3151237, 3152259, 3152518, 3152769, 3153557,
  3154062, 3155844, 3156353, 3157384, 3159684, 3160197, 3160707, 3161736, 3163271, 3164041,
  3167873, 3168644, 3170949, 3171733, 3172484, 3172995, 3178117, 3178633, 3178884, 3179649,
  3181195, 3183239, 3187341, 3188619, 3190938, 3191427, 3191684, 3193985, 3194758, 3198868,
  3200770, 3202464, 3202721, 3205527, 3205764, 3206285, 3207044, 3208581, 3210498, 3212681,
  3213570, 3213699, 3214209, 3214977, 3217038, 3217802, 3218060, 3218817, 3219333, 3219585,
  3220611, 3221633, 3221889, 3223425, 3223961, 3224193, 3227813, 3232644, 3233409, 3234976,
  3237253, 3238030, 3240837, 3242115, 3243393, 3247745, 3248526, 3249553, 3250049, 3250434,
  3251078, 3251331, 3253894, 3254145, 3255684, 3256193, 3258497, 3258757, 3261592, 3262613,
  3264133, 3264387, 3265434, 3267330, 3268484, 3268995, 3270283, 3271571, 3271809, 3272324,
  3274371, 3275393, 3277707, 3278469, 3280515, 3281793, 3283079, 3284870, 3288195, 3289221,
  3289985, 3290768, 3291013, 3292035, 3294849, 3296134, 3300765, 3302146, 3304088, 3305218,
  3306375, 3306884, 3307141, 3308417, 3309961, 3310214, 3311235, 3312517, 3313539, 3314056,
  3314564, 3316101, 3316865, 3318147, 3320964, 3322626, 3323015, 3323269, 3325336, 3326595,
  3327873, 3328899, 3329164, 3330177, 3331464, 3332999, 3333764, 3337881, 3338115, 3338374,
  3338625, 3339145, 3340419, 3344773, 3345554, 3345795, 3346822, 3347844, 3349410, 3350149,
  3350928, 3351684, 3352193, 3352454, 3353985, 3354518, 3355011, 3355906, 3357576, 3358978,
  3360129, 3362462, 3366658, 3367044, 3367553, 3367832, 3369350, 3369861, 3371139, 3372935,
  3373697, 3374724, 3375237, 3377537, 3378305, 3379336, 3380355, 3381377, 3381643, 3381891,
  3382145, 3384066
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked17 :
    records17.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask17 : ℕ := remainderMask (records17.map recordRemainder) ||| mask16
private theorem valid17 : validMask mask17 :=
  validMask_union (checkedBlock_sound exactProduct checked17) valid16

private def records18 : List ℕ := [
  3384482, 3385233, 3385473, 3385989, 3386753, 3387024, 3387267, 3388316, 3388554, 3391107,
  3392903, 3394179, 3394442, 3395983, 3398019, 3398307, 3401345, 3402117, 3404692, 3404931,
  3406724, 3407493, 3407767, 3408257, 3409800, 3410049, 3412611, 3413924, 3414915, 3415937,
  3417473, 3418504, 3422337, 3424644, 3425153, 3427731, 3430048, 3430275, 3430529, 3431302,
  3432065, 3432839, 3433089, 3433347, 3434373, 3436934, 3437187, 3437725, 3438465, 3438996,
  3440898, 3443085, 3443458, 3443585, 3443844, 3444373, 3444616, 3445382, 3446657, 3447684,
  3449985, 3450501, 3454626, 3456387, 3456927, 3458691, 3459749, 3459969, 3462278, 3462791,
  3465474, 3467649, 3468942, 3469697, 3471501, 3472515, 3472775, 3475844, 3478155, 3483784,
  3484549, 3486593, 3488514, 3488922, 3492225, 3492743, 3495555, 3496594, 3497369, 3498405,
  3500677, 3501444, 3504771, 3505410, 3507075, 3508611, 3509637, 3513473, 3517313, 3518861,
  3519628, 3520258, 3520644, 3521924, 3524230, 3524484, 3525507, 3526802, 3530625, 3532546,
  3532933, 3534594, 3535754, 3536769, 3537284, 3537547, 3539087, 3540360, 3541398, 3545991,
  3546524, 3547779, 3548297, 3551873, 3554050, 3554691, 3555713, 3557249, 3559553, 3560324,
  3560577, 3561345, 3561857, 3562120, 3562371, 3563654, 3564675, 3567504, 3569832, 3571329,
  3575427, 3576449, 3577481, 3577985, 3581825, 3582599, 3583617, 3585411, 3586433, 3586947,
  3590277, 3591814, 3592450, 3593364, 3595137, 3595911, 3596417, 3597222, 3598209, 3599745,
  3600771, 3601029, 3601801, 3602077, 3602821, 3610244, 3611289, 3612033, 3614084, 3615123,
  3615632, 3616393, 3617426, 3617924, 3618696, 3620484, 3620993, 3621257, 3623297, 3627151,
  3628290, 3628673, 3629701, 3630231, 3635077, 3635331, 3636994, 3637124, 3637914, 3638159,
  3643524, 3644309
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked18 :
    records18.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask18 : ℕ := remainderMask (records18.map recordRemainder) ||| mask17
private theorem valid18 : validMask mask18 :=
  validMask_union (checkedBlock_sound exactProduct checked18) valid17

private def records19 : List ℕ := [
  3644547, 3646851, 3647105, 3648644, 3648907, 3651996, 3652227, 3655553, 3655938, 3659649,
  3660675, 3662979, 3663233, 3668865, 3671298, 3671684, 3672709, 3672834, 3673478, 3675009,
  3675524, 3677313, 3678862, 3680129, 3680385, 3680932, 3681411, 3684993, 3686284, 3686552,
  3691685, 3691905, 3693953, 3694977, 3695235, 3695489, 3695751, 3695874, 3698088, 3699329,
  3699589, 3700130, 3701124, 3703945, 3705473, 3706244, 3707800, 3709590, 3716739, 3717013,
  3718792, 3720450, 3720846, 3723651, 3725444, 3725703, 3726223, 3727618, 3727745, 3730817,
  3732867, 3736449, 3737729, 3738753, 3740051, 3741062, 3741569, 3743878, 3745671, 3748484,
  3748737, 3749510, 3750017, 3750296, 3750785, 3753857, 3754147, 3754625, 3754884, 3755907,
  3756417, 3757708, 3760267, 3761025, 3761537, 3761793, 3763073, 3764101, 3765386, 3769731,
  3773825, 3774339, 3774605, 3775875, 3776129, 3777670, 3778437, 3778705, 3779969, 3780229,
  3780737, 3782279, 3786118, 3787137, 3787680, 3787931, 3790209, 3790467, 3791497, 3792130,
  3794049, 3795075, 3796611, 3797889, 3802515, 3803279, 3805575, 3806466, 3807653, 3808385,
  3810693, 3812739, 3814536, 3815310, 3819137, 3819409, 3819910, 3820290, 3820681, 3820929,
  3824513, 3827331, 3827592, 3828613, 3829635, 3830953, 3833747, 3838374, 3840137, 3842691,
  3842949, 3846017, 3846309, 3847044, 3847553, 3847818, 3848605, 3851649, 3852417, 3854465,
  3856272, 3857025, 3857793, 3858564, 3860113, 3863298, 3863427, 3863684, 3863937, 3864734,
  3865217, 3865985, 3867524, 3868545, 3870084, 3870849, 3872919, 3873153, 3873681, 3873924,
  3874689, 3875715, 3876997, 3877505, 3878286, 3880833, 3881345, 3882119, 3882884, 3885216,
  3885957, 3888520, 3890049, 3890564, 3890847, 3893641, 3893899, 3895942, 3897473, 3897987,
  3899032, 3900033
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked19 :
    records19.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask19 : ℕ := remainderMask (records19.map recordRemainder) ||| mask18
private theorem valid19 : validMask mask19 :=
  validMask_union (checkedBlock_sound exactProduct checked19) valid18

private def records20 : List ℕ := [
  3901059, 3903617, 3906177, 3906698, 3907713, 3907971, 3908233, 3908993, 3909253, 3910562,
  3910785, 3912071, 3913857, 3916546, 3916685, 3917444, 3918213, 3918984, 3920130, 3922305,
  3922825, 3923073, 3925124, 3926657, 3926918, 3927443, 3928193, 3932418, 3933315, 3933591,
  3933846, 3935125, 3935898, 3938050, 3938182, 3939459, 3939969, 3941262, 3942785, 3943814,
  3944324, 3944835, 3946113, 3947649, 3948929, 3949953, 3950469, 3955335, 3956108, 3959169,
  3960195, 3963817, 3965825, 3966084, 3966210, 3968923, 3969411, 3969924, 3970433, 3971715,
  3972993, 3973517, 3978369, 3978884, 3981959, 3983489, 3983745, 3984517, 3985063, 3985793,
  3987329, 3988101, 3990147, 3991169, 3992193, 3993477, 3996545, 3997569, 3998084, 4002689,
  4002950, 4006275, 4007297, 4007585, 4008324, 4011137, 4014214, 4015491, 4016259, 4016513,
  4016773, 4017284, 4021895, 4022929, 4023684, 4024228, 4024458, 4026114, 4027011, 4029833,
  4032644, 4034955, 4036354, 4037505, 4042625, 4042884, 4043404, 4044929, 4045697, 4045974,
  4046491, 4046724, 4048784, 4049544, 4049803, 4050305, 4050564, 4052865, 4053377, 4055175,
  4059017, 4060289, 4062849, 4064902, 4067987, 4069505, 4071044, 4072848, 4073730, 4075395,
  4075656, 4075909, 4076673, 4077953, 4078982, 4079874, 4080533, 4082049, 4082564, 4084097,
  4085650, 4087430, 4089487, 4089753, 4089987, 4091020, 4092037, 4094084, 4094595, 4095878,
  4097153, 4103297, 4103811, 4104833, 4105095, 4105347, 4108673, 4109444, 4110472, 4111233,
  4113154, 4113284, 4115079, 4116619, 4118274, 4118666, 4118917, 4121475, 4122370, 4123265,
  4124293, 4125608, 4132760, 4133519, 4134017, 4134273, 4135831, 4139907, 4140421, 4142724,
  4143233, 4144257, 4144769, 4148609, 4151975, 4157313, 4159107, 4160133, 4161411, 4162444,
  4162696, 4163969
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked20 :
    records20.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask20 : ℕ := remainderMask (records20.map recordRemainder) ||| mask19
private theorem valid20 : validMask mask20 :=
  validMask_union (checkedBlock_sound exactProduct checked20) valid19

private def records21 : List ℕ := [
  4165509, 4167555, 4168065, 4168587, 4170113, 4172931, 4173058, 4173185, 4173444, 4173953,
  4176532, 4178053, 4178564, 4179356, 4182147, 4183937, 4186497, 4188930, 4191138, 4191873,
  4192389, 4193924, 4195478, 4198017, 4198529, 4198785, 4200324, 4200579, 4201098, 4203141,
  4204701, 4205444, 4206216, 4211112, 4213635, 4218114, 4222598, 4228484, 4228866, 4230021,
  4231559, 4233089, 4234121, 4235649, 4236951, 4237570, 4237983, 4239494, 4239618, 4240773,
  4244871, 4245384, 4247684, 4249985, 4250499, 4251009, 4252323, 4254607, 4256142, 4257175,
  4257411, 4257924, 4259485, 4259715, 4260248, 4263044, 4263809, 4264069, 4268673, 4268931,
  4269185, 4269953, 4272898, 4273410, 4274564, 4277642, 4280721, 4280964, 4281219, 4283294,
  4284033, 4285573, 4286877, 4287907, 4288644, 4289667, 4290689, 4291463, 4291713, 4292225,
  4294533, 4297857, 4300164, 4301701, 4302465, 4303618, 4304513, 4305795, 4307606, 4308622,
  4308738, 4309124, 4309409, 4311684, 4312210, 4314509, 4316289, 4317067, 4317315, 4318978,
  4320129, 4320897, 4321026, 4322433, 4325249, 4326658, 4327044, 4328581, 4329100, 4331663,
  4331778, 4332929, 4334211, 4335874, 4337793, 4338305, 4339844, 4340110, 4341661, 4343169,
  4343427, 4345731, 4346763, 4347138, 4347267, 4349075, 4349832, 4350210, 4351617, 4352908,
  4354818, 4355969, 4356763, 4356993, 4358787, 4359297, 4359426, 4359555, 4363670, 4363932,
  4364421, 4366724, 4367745, 4368257, 4372097, 4372353, 4373124, 4373889, 4374915, 4375425,
  4377219, 4377478, 4377738, 4378244, 4380041, 4383883, 4384385, 4385153, 4386177, 4388225,
  4388484, 4391558, 4391811, 4392065, 4392324, 4394115, 4394374, 4395402, 4395651, 4396164,
  4396929, 4398209, 4398977, 4399233, 4405124, 4407429, 4409475, 4409744, 4412547, 4413066,
  4414851, 4415364
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked21 :
    records21.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask21 : ℕ := remainderMask (records21.map recordRemainder) ||| mask20
private theorem valid21 : validMask mask21 :=
  validMask_union (checkedBlock_sound exactProduct checked21) valid20

private def records22 : List ℕ := [
  4417665, 4419973, 4421255, 4421505, 4422058, 4422814, 4424583, 4425131, 4426149, 4426371,
  4428933, 4429185, 4429697, 4432769, 4434178, 4435073, 4435329, 4436872, 4441477, 4445840,
  4446084, 4446593, 4448394, 4453510, 4455297, 4456589, 4458884, 4459905, 4460417, 4460931,
  4461444, 4461958, 4462229, 4462338, 4464257, 4465025, 4465410, 4465827, 4467075, 4467336,
  4468357, 4469633, 4470673, 4471175, 4471467, 4473733, 4474503, 4475009, 4475650, 4477569,
  4478084, 4478354, 4478854, 4479234, 4480644, 4481159, 4481446, 4482693, 4483457, 4487302,
  4488579, 4489096, 4490625, 4491143, 4492164, 4492419, 4492673, 4496513, 4497550, 4498821,
  4500353, 4500613, 4504455, 4504707, 4504964, 4505235, 4507274, 4507524, 4509315, 4511111,
  4511490, 4514949, 4515713, 4518278, 4518799, 4520194, 4523266, 4523666, 4525701, 4527263,
  4528264, 4528769, 4530564, 4533633, 4533891, 4535174, 4537473, 4539787, 4540553, 4541320,
  4541571, 4542849, 4543107, 4544897, 4546179, 4546689, 4546818, 4547457, 4548737, 4548997,
  4549505, 4550550, 4552581, 4555145, 4555395, 4555649, 4559530, 4561284, 4561830, 4562059,
  4564611, 4568217, 4569483, 4569737, 4570755, 4571285, 4573313, 4574876, 4575877, 4576644,
  4577414, 4579971, 4580230, 4581253, 4581764, 4582017, 4582529, 4586369, 4587393, 4591233,
  4592513, 4592785, 4594057, 4596388, 4596609, 4597896, 4599684, 4600480, 4600578, 4600707,
  4602022, 4602510, 4603265, 4603524, 4604295, 4604674, 4607105, 4612227, 4612484, 4615581,
  4616324, 4618498, 4623747, 4626320, 4627714, 4629394, 4630163, 4633221, 4635524, 4636035,
  4638084, 4641924, 4644769, 4644998, 4646273, 4646787, 4647814, 4649349, 4649859, 4651649,
  4653185, 4654215, 4655501, 4655745, 4656262, 4656517, 4658824, 4659602, 4660871, 4662678,
  4662915, 4663176
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked22 :
    records22.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask22 : ℕ := remainderMask (records22.map recordRemainder) ||| mask21
private theorem valid22 : validMask mask22 :=
  validMask_union (checkedBlock_sound exactProduct checked22) valid21

private def records23 : List ℕ := [
  4663554, 4663960, 4667777, 4668033, 4668291, 4673158, 4673419, 4674706, 4675457, 4675713,
  4676484, 4677764, 4678529, 4678790, 4681986, 4683137, 4683397, 4683651, 4685955, 4686220,
  4686594, 4686981, 4687761, 4688513, 4691844, 4692357, 4692627, 4693124, 4693389, 4695425,
  4696201, 4698753, 4700054, 4700289, 4701578, 4701854, 4703364, 4704644, 4705155, 4708995,
  4709634, 4711553, 4712582, 4716943, 4718508, 4718979, 4721410, 4721805, 4723329, 4723587,
  4724994, 4725633, 4726913, 4729217, 4729989, 4731018, 4731781, 4732294, 4733084, 4738689,
  4739715, 4740993, 4741251, 4744071, 4746117, 4746374, 4746884, 4749967, 4752541, 4753539,
  4757889, 4758147, 4759950, 4761473, 4761987, 4763040, 4765580, 4766346, 4766595, 4766888,
  4768385, 4769667, 4771457, 4771718, 4772234, 4773273, 4773764, 4776065, 4777895, 4778373,
  4779393, 4779933, 4781187, 4782209, 4783491, 4785284, 4786083, 4787108, 4789635, 4789898,
  4791684, 4792964, 4794501, 4794768, 4795265, 4797062, 4799105, 4799364, 4801155, 4801794,
  4802440, 4802982, 4803713, 4804737, 4806273, 4806531, 4807809, 4810113, 4820355, 4821381,
  4821667, 4825473, 4826499, 4829323, 4829571, 4830599, 4831617, 4832133, 4833171, 4837509,
  4841374, 4842627, 4843174, 4843395, 4844677, 4846724, 4850053, 4850817, 4851365, 4852392,
  4852876, 4853124, 4855954, 4856451, 4856713, 4857090, 4857729, 4858755, 4859265, 4861351,
  4862849, 4865667, 4865924, 4866306, 4868246, 4869278, 4870535, 4870785, 4871557, 4874625,
  4875141, 4875406, 4875651, 4876684, 4876933, 4877444, 4881795, 4882063, 4883073, 4884358,
  4884620, 4884738, 4884867, 4885377, 4886162, 4889217, 4890503, 4895364, 4896916, 4897688,
  4898691, 4899739, 4899969, 4902021, 4902273, 4905089, 4908164, 4908929, 4909189, 4909977,
  4911489, 4912773
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked23 :
    records23.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask23 : ℕ := remainderMask (records23.map recordRemainder) ||| mask22
private theorem valid23 : validMask mask23 :=
  validMask_union (checkedBlock_sound exactProduct checked23) valid22

private def records24 : List ℕ := [
  4915334, 4917660, 4919684, 4920455, 4921985, 4922753, 4924035, 4927746, 4930306, 4933000,
  4935555, 4936577, 4938382, 4940423, 4945029, 4945284, 4945793, 4946821, 4947329, 4949633,
  4950915, 4951184, 4951451, 4953219, 4957313, 4957827, 4959490, 4960131, 4960899, 4962435,
  4965249, 4965764, 4966022, 4967333, 4967598, 4968838, 4969347, 4971157, 4972290, 4974209,
  4974470, 4976259, 4976520, 4977549, 4980648, 4981889, 4983939, 4984202, 4984453, 4984964,
  4985734, 4987280, 4988289, 4990343, 4990624, 4992905, 4993155, 4993413, 4994691, 4995459,
  4996764, 4998017, 4999938, 5001113, 5001358, 5002113, 5002884, 5004675, 5005185, 5008798,
  5010564, 5011078, 5011714, 5014159, 5017473, 5019039, 5021825, 5025924, 5027974, 5030019,
  5030529, 5032577, 5033218, 5033859, 5034132, 5034381, 5034884, 5038467, 5039745, 5041284,
  5042946, 5045124, 5045633, 5045911, 5046681, 5049500, 5050114, 5051009, 5051795, 5052549,
  5054341, 5057667, 5061249, 5062275, 5063301, 5065093, 5070469, 5071233, 5071745, 5072522,
  5072769, 5073284, 5073666, 5075331, 5076099, 5076616, 5078170, 5079298, 5080457, 5082514,
  5083301, 5084418, 5085057, 5085588, 5086359, 5087619, 5090433, 5091973, 5093511, 5094024,
  5095822, 5096324, 5097349, 5097857, 5099393, 5100933, 5102465, 5103874, 5105823, 5106051,
  5107080, 5112454, 5112722, 5114764, 5115033, 5117061, 5117313, 5119107, 5120902, 5121665,
  5122179, 5128840, 5129350, 5130884, 5131137, 5131905, 5132931, 5136513, 5137044, 5138307,
  5138825, 5139329, 5139585, 5140357, 5143178, 5143941, 5145219, 5145491, 5145733, 5146508,
  5151109, 5151490, 5151878, 5152385, 5153184, 5153667, 5153924, 5155457, 5156225, 5156993,
  5157263, 5157764, 5158798, 5164710, 5164929, 5166507, 5168548, 5169537, 5170316, 5171590,
  5171844, 5174657
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked24 :
    records24.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask24 : ℕ := remainderMask (records24.map recordRemainder) ||| mask23
private theorem valid24 : validMask mask24 :=
  validMask_union (checkedBlock_sound exactProduct checked24) valid23

private def records25 : List ℕ := [
  5175171, 5175684, 5176964, 5177222, 5179524, 5180289, 5181064, 5181573, 5182337, 5184155,
  5184644, 5185416, 5188995, 5190023, 5193351, 5194625, 5194884, 5195405, 5196417, 5196934,
  5197193, 5197701, 5199269, 5200782, 5201537, 5202330, 5202690, 5204355, 5207176, 5208453,
  5211394, 5211906, 5214593, 5214881, 5216129, 5217153, 5218450, 5218689, 5219975, 5220610,
  5221251, 5222278, 5222529, 5223044, 5227395, 5229185, 5229699, 5230219, 5231498, 5231749,
  5232771, 5234817, 5235075, 5236358, 5237925, 5241473, 5242501, 5243009, 5245327, 5246344,
  5247877, 5249409, 5251461, 5252993, 5253507, 5257108, 5257347, 5258369, 5259179, 5259651,
  5260164, 5261058, 5261444, 5264259, 5264769, 5265027, 5266305, 5267589, 5267844, 5268609,
  5269895, 5271425, 5271939, 5272193, 5272456, 5274521, 5277057, 5280387, 5282691, 5282980,
  5283586, 5285286, 5286812, 5287579, 5289093, 5290625, 5291412, 5291649, 5292164, 5292457,
  5294979, 5295494, 5296769, 5297537, 5298819, 5302154, 5305515, 5305985, 5307013, 5307524,
  5308319, 5310849, 5311624, 5312144, 5314306, 5314947, 5316238, 5316758, 5317505, 5317890,
  5320622, 5320838, 5321349, 5322113, 5323905, 5324680, 5325185, 5325953, 5329799, 5330564,
  5331075, 5333893, 5335446, 5336745, 5338755, 5339025, 5340291, 5340550, 5343646, 5343896,
  5345026, 5345153, 5345409, 5346689, 5346957, 5347726, 5351553, 5352065, 5352324, 5353095,
  5353893, 5356164, 5358222, 5358465, 5362087, 5362434, 5362817, 5363585, 5366657, 5367433,
  5369217, 5370753, 5374851, 5376154, 5377665, 5379459, 5380354, 5381256, 5381505, 5382277,
  5388164, 5390474, 5390724, 5391510, 5391618, 5392284, 5395347, 5395844, 5396097, 5399937,
  5401217, 5401481, 5404289, 5405057, 5405862, 5407107, 5407875, 5409157, 5409411, 5410447,
  5411969, 5412999
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked25 :
    records25.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask25 : ℕ := remainderMask (records25.map recordRemainder) ||| mask24
private theorem valid25 : validMask mask25 :=
  validMask_union (checkedBlock_sound exactProduct checked25) valid24

private def records26 : List ℕ := [
  5414533, 5415297, 5416859, 5417091, 5417345, 5418117, 5418369, 5422214, 5422983, 5423493,
  5423874, 5424513, 5428353, 5430915, 5434497, 5434755, 5435777, 5436037, 5437341, 5439110,
  5439234, 5439873, 5440644, 5442435, 5442715, 5444866, 5446914, 5447297, 5448324, 5448833,
  5451393, 5451651, 5453444, 5457284, 5457541, 5460867, 5464964, 5465985, 5466501, 5466753,
  5467524, 5471619, 5472129, 5472387, 5476010, 5478017, 5480324, 5480592, 5481887, 5484421,
  5487271, 5491329, 5491844, 5493381, 5493672, 5494145, 5495173, 5496458, 5496705, 5497483,
  5497985, 5499267, 5501062, 5501571, 5502084, 5502593, 5502855, 5504133, 5504385, 5504907,
  5505166, 5506433, 5509251, 5509764, 5510273, 5510529, 5512065, 5512577, 5513353, 5518217,
  5518724, 5521025, 5522564, 5522823, 5523590, 5524611, 5525379, 5527179, 5527945, 5528193,
  5529479, 5529858, 5531287, 5533827, 5534084, 5535634, 5537195, 5538689, 5542791, 5543811,
  5547401, 5547651, 5547929, 5550492, 5551750, 5552517, 5553284, 5553551, 5554309, 5555073,
  5555585, 5555844, 5556376, 5556609, 5557382, 5558185, 5561993, 5562759, 5567364, 5567873,
  5569681, 5570177, 5570965, 5571995, 5574021, 5574810, 5575567, 5576585, 5578638, 5579649,
  5580164, 5580675, 5581697, 5584515, 5585025, 5586313, 5587073, 5587329, 5587844, 5589383,
  5589891, 5590786, 5591684, 5592449, 5594244, 5595009, 5596289, 5597078, 5597317, 5597851,
  5598084, 5601153, 5603457, 5603715, 5605505, 5606277, 5610126, 5610385, 5611653, 5613971,
  5614218, 5615497, 5615766, 5617793, 5619599, 5620865, 5621645, 5622018, 5623953, 5625729,
  5626527, 5627009, 5628033, 5628545, 5630337, 5630849, 5631234, 5632407, 5633414, 5634689,
  5637008, 5639303, 5640099, 5640864, 5643137, 5644419, 5647233, 5648769, 5649154, 5650849,
  5651844, 5652353
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked26 :
    records26.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask26 : ℕ := remainderMask (records26.map recordRemainder) ||| mask25
private theorem valid26 : validMask mask26 :=
  validMask_union (checkedBlock_sound exactProduct checked26) valid25

private def records27 : List ℕ := [
  5656964, 5657729, 5658758, 5660037, 5663141, 5665413, 5666945, 5670284, 5670531, 5672194,
  5672324, 5672706, 5674138, 5676675, 5677697, 5677957, 5679239, 5684633, 5687949, 5688457,
  5689473, 5691049, 5692293, 5693079, 5693321, 5693571, 5694600, 5694849, 5695107, 5697669,
  5699461, 5700737, 5700998, 5701505, 5703304, 5704837, 5708700, 5710977, 5712519, 5713025,
  5717641, 5720451, 5721729, 5724549, 5728385, 5729416, 5730201, 5731457, 5732098, 5732739,
  5732993, 5733264, 5736078, 5736833, 5741187, 5741444, 5744513, 5748634, 5750657, 5750954,
  5752066, 5753475, 5754753, 5755265, 5756077, 5757070, 5764484, 5766531, 5766785, 5767044,
  5767809, 5768324, 5769095, 5771398, 5771907, 5773711, 5778564, 5784449, 5786244, 5786769,
  5788558, 5790466, 5791364, 5791875, 5793153, 5794947, 5795465, 5796993, 5797505, 5797764,
  5798553, 5798787, 5800577, 5800833, 5801091, 5801363, 5802113, 5804450, 5805972, 5806209,
  5807506, 5808257, 5811585, 5812611, 5813379, 5815211, 5815425, 5815941, 5816193, 5817219,
  5818244, 5820046, 5820557, 5821569, 5824385, 5826186, 5827473, 5827718, 5828225, 5829764,
  5831297, 5834115, 5835137, 5835393, 5836673, 5838216, 5840540, 5842311, 5842821, 5843605,
  5845124, 5845377, 5845918, 5846145, 5848449, 5852547, 5853062, 5854609, 5855878, 5856644,
  5857665, 5860484, 5862658, 5863044, 5863827, 5864577, 5865089, 5865345, 5866371, 5867402,
  5867649, 5872263, 5873410, 5873822, 5874305, 5875374, 5875844, 5876620, 5881222, 5881473,
  5885829, 5886593, 5887364, 5887621, 5892745, 5892997, 5893764, 5894273, 5896086, 5896842,
  5898627, 5900428, 5902215, 5903005, 5903106, 5903235, 5903496, 5904301, 5904551, 5904771,
  5905025, 5906178, 5906817, 5908364, 5910675, 5911169, 5913987, 5917954, 5918595, 5919137,
  5921409, 5922689
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked27 :
    records27.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask27 : ℕ := remainderMask (records27.map recordRemainder) ||| mask26
private theorem valid27 : validMask mask27 :=
  validMask_union (checkedBlock_sound exactProduct checked27) valid26

private def records28 : List ℕ := [
  5922945, 5923971, 5926036, 5926529, 5930397, 5930629, 5932929, 5933733, 5935023, 5936521,
  5937542, 5939331, 5939844, 5941124, 5941635, 5942664, 5945217, 5947524, 5950851, 5951873,
  5952258, 5952897, 5953709, 5959044, 5960577, 5961093, 5961345, 5961872, 5962637, 5963393,
  5963649, 5964424, 5965984, 5966469, 5966724, 5967747, 5968261, 5971587, 5971714, 5974150,
  5975169, 5975684, 5978499, 5978759, 5979524, 5981336, 5982466, 5983107, 5983875, 5984389,
  5986433, 5990787, 5992833, 5994369, 5994754, 5995939, 5997699, 5998209, 6001793, 6004371,
  6005633, 6005893, 6006147, 6009739, 6010244, 6011796, 6012573, 6013574, 6013827, 6015887,
  6016131, 6017163, 6019745, 6020229, 6021000, 6022275, 6023297, 6024324, 6025898, 6028164,
  6029444, 6031618, 6031745, 6034305, 6034817, 6035073, 6035844, 6036357, 6037124, 6037403,
  6037903, 6038918, 6039684, 6040462, 6041346, 6043011, 6043779, 6044042, 6044289, 6045860,
  6047490, 6047619, 6049026, 6051975, 6053505, 6054531, 6054785, 6055044, 6055553, 6056324,
  6060447, 6061314, 6062465, 6062724, 6064386, 6065537, 6066051, 6069633, 6070160, 6070927,
  6072449, 6073224, 6073731, 6073989, 6074244, 6074753, 6075781, 6076301, 6077102, 6077335,
  6077698, 6077852, 6078084, 6082818, 6084741, 6085026, 6085505, 6087855, 6089859, 6092673,
  6093227, 6093953, 6094224, 6095493, 6096130, 6096771, 6100097, 6100353, 6101124, 6101250,
  6101379, 6104220, 6104964, 6105473, 6107009, 6110849, 6111105, 6113413, 6115457, 6115713,
  6116245, 6116997, 6119811, 6122373, 6123398, 6123905, 6124958, 6125697, 6126474, 6127013,
  6127233, 6128259, 6130320, 6131585, 6132362, 6134662, 6135684, 6136193, 6136492, 6136578,
  6138114, 6138799, 6141831, 6142605, 6143110, 6144138, 6144387, 6144915, 6146177, 6146945,
  6149253, 6150795
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked28 :
    records28.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask28 : ℕ := remainderMask (records28.map recordRemainder) ||| mask27
private theorem valid28 : validMask mask28 :=
  validMask_union (checkedBlock_sound exactProduct checked28) valid27

private def records29 : List ℕ := [
  6151815, 6154113, 6154629, 6155649, 6156164, 6156956, 6157718, 6157953, 6159489, 6162564,
  6163714, 6165891, 6166913, 6169510, 6169731, 6170370, 6171021, 6171524, 6171783, 6172289,
  6178689, 6180241, 6180766, 6181251, 6181509, 6183044, 6184065, 6184585, 6187649, 6188677,
  6189965, 6192261, 6193025, 6193284, 6195339, 6200964, 6201735, 6206084, 6206337, 6206849,
  6207234, 6209443, 6211719, 6214275, 6215811, 6217868, 6220682, 6221444, 6222505, 6223233,
  6225544, 6227331, 6229124, 6232235, 6232964, 6233740, 6234772, 6235524, 6235906, 6239127,
  6239364, 6239619, 6241155, 6241409, 6242437, 6243713, 6244098, 6245522, 6246021, 6246531,
  6246797, 6247553, 6249089, 6250640, 6251397, 6252934, 6258311, 6262943, 6263208, 6263941,
  6265217, 6266244, 6266793, 6268295, 6269317, 6270593, 6274433, 6275462, 6275969, 6279829,
  6282120, 6282884, 6283653, 6283910, 6284427, 6287489, 6288263, 6288534, 6290307, 6292912,
  6293124, 6296705, 6296964, 6300418, 6300545, 6301827, 6302353, 6304131, 6304644, 6306699,
  6306949, 6308484, 6309002, 6310275, 6310800, 6311297, 6313885, 6315393, 6317187, 6318215,
  6323077, 6323616, 6324609, 6325506, 6325910, 6326150, 6327171, 6327684, 6328707, 6331650,
  6333057, 6333315, 6337684, 6339713, 6339969, 6340484, 6342017, 6342273, 6342789, 6343553,
  6345097, 6347139, 6347400, 6353793, 6356355, 6356625, 6361479, 6361731, 6362758, 6363800,
  6364293, 6366593, 6367364, 6368514, 6369669, 6370709, 6372225, 6372737, 6376094, 6377091,
  6378754, 6378884, 6381699, 6382992, 6383489, 6386049, 6387075, 6388363, 6389633, 6390657,
  6391937, 6392578, 6397605, 6398849, 6399105, 6401167, 6405764, 6406529, 6409347, 6409857,
  6410387, 6411905, 6413721, 6413955, 6414209, 6415233, 6420353, 6420636, 6424964, 6426003,
  6427300, 6430342
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked29 :
    records29.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask29 : ℕ := remainderMask (records29.map recordRemainder) ||| mask28
private theorem valid29 : validMask mask29 :=
  validMask_union (checkedBlock_sound exactProduct checked29) valid28

private def records30 : List ℕ := [
  6430597, 6431902, 6432907, 6433409, 6434440, 6436737, 6436995, 6437634, 6439044, 6439557,
  6441874, 6442113, 6443778, 6446211, 6448792, 6449806, 6450564, 6451335, 6452609, 6453377,
  6453664, 6454145, 6454960, 6456449, 6457235, 6457991, 6458626, 6459524, 6460035, 6460302,
  6462339, 6463364, 6463617, 6464134, 6464904, 6465924, 6467457, 6467715, 6468762, 6470529,
  6472851, 6474125, 6475905, 6477189, 6478594, 6480257, 6481539, 6482817, 6484357, 6484875,
  6485124, 6485379, 6487425, 6490244, 6490497, 6492545, 6494367, 6494849, 6495628, 6498945,
  6500993, 6503811, 6504324, 6506374, 6507911, 6508164, 6508976, 6510251, 6512536, 6513284,
  6514305, 6515082, 6515970, 6518688, 6518913, 6519939, 6521223, 6522785, 6523011, 6524289,
  6525315, 6530471, 6531969, 6532227, 6534017, 6534793, 6535044, 6537350, 6538371, 6538634,
  6539139, 6539657, 6543747, 6544769, 6545798, 6546051, 6547077, 6548614, 6548869, 6549385,
  6553473, 6553985, 6554766, 6555524, 6557062, 6557571, 6558849, 6560145, 6560413, 6561665,
  6563472, 6565764, 6569091, 6570884, 6571649, 6572290, 6572417, 6572931, 6575504, 6576556,
  6577410, 6580097, 6581889, 6584964, 6585738, 6587009, 6588545, 6589313, 6592644, 6593161,
  6593409, 6593924, 6596235, 6596993, 6600324, 6601095, 6601347, 6602629, 6603905, 6604673,
  6604934, 6605444, 6605955, 6607491, 6608520, 6608769, 6609666, 6610817, 6611844, 6615425,
  6616707, 6617224, 6618020, 6618507, 6619524, 6619779, 6628484, 6631580, 6633355, 6633857,
  6636451, 6636937, 6637953, 6639747, 6643073, 6644097, 6645637, 6647174, 6648449, 6649990,
  6650244, 6651267, 6651814, 6652289, 6655364, 6655875, 6658689, 6658947, 6659973, 6661525,
  6662529, 6662787, 6665859, 6666121, 6666369, 6669185, 6671489, 6672771, 6673284, 6675585,
  6676367, 6676611
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked30 :
    records30.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask30 : ℕ := remainderMask (records30.map recordRemainder) ||| mask29
private theorem valid30 : validMask mask30 :=
  validMask_union (checkedBlock_sound exactProduct checked30) valid29

private def records31 : List ℕ := [
  6678915, 6680193, 6681477, 6681729, 6683269, 6684545, 6685323, 6686466, 6692484, 6695305,
  6696065, 6696863, 6698115, 6699397, 6701314, 6702465, 6703768, 6705284, 6706049, 6708357,
  6708616, 6708867, 6710684, 6711171, 6714114, 6715274, 6719109, 6719364, 6720644, 6722443,
  6723330, 6724354, 6727299, 6735515, 6736769, 6739844, 6740102, 6740613, 6741377, 6743203,
  6745217, 6745509, 6745989, 6746499, 6746753, 6749332, 6750339, 6750855, 6751617, 6752897,
  6753157, 6754433, 6754719, 6756741, 6757764, 6760065, 6762378, 6763665, 6763909, 6764290,
  6765953, 6767235, 6768513, 6769025, 6771585, 6775182, 6775439, 6775937, 6777479, 6778626,
  6779056, 6781059, 6781324, 6783873, 6786952, 6787721, 6788267, 6788997, 6789507, 6790275,
  6792324, 6792833, 6793857, 6794373, 6795137, 6795393, 6798249, 6798977, 6799749, 6801795,
  6802054, 6803073, 6808193, 6812293, 6815619, 6815877, 6816644, 6816905, 6820484, 6822273,
  6823553, 6824324, 6825345, 6827266, 6827662, 6828940, 6829185, 6829953, 6832769, 6833410,
  6839684, 6841090, 6843138, 6845313, 6846617, 6853509, 6853764, 6855044, 6858145, 6859395,
  6859649, 6860417, 6862977, 6865025, 6865793, 6866178, 6866307, 6866564, 6867335, 6870147,
  6873346, 6873473, 6874511, 6875013, 6876033, 6876556, 6877059, 6877319, 6877827, 6879153,
  6879637, 6881667, 6881924, 6882435, 6883457, 6887170, 6888833, 6889117, 6889865, 6890369,
  6891141, 6893444, 6895260, 6895491, 6895752, 6896259, 6898049, 6900867, 6901893, 6903171,
  6903430, 6904193, 6904707, 6904964, 6907779, 6909578, 6910599, 6911878, 6913409, 6914437,
  6914969, 6915989, 6921864, 6922625, 6924432, 6924929, 6927618, 6927747, 6928287, 6929025,
  6929154, 6929551, 6929793, 6931844, 6932108, 6932622, 6935298, 6935427, 6935684, 6935941,
  6939777, 6941571
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked31 :
    records31.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask31 : ℕ := remainderMask (records31.map recordRemainder) ||| mask30
private theorem valid31 : validMask mask31 :=
  validMask_union (checkedBlock_sound exactProduct checked31) valid30

private def records32 : List ℕ := [
  6942084, 6942854, 6944434, 6947457, 6948610, 6948737, 6949505, 6950277, 6952069, 6952833,
  6954884, 6955156, 6957699, 6958467, 6958977, 6959489, 6960257, 6960771, 6962307, 6963585,
  6964110, 6966018, 6966915, 6968705, 6969473, 6969736, 6970244, 6972033, 6973186, 6973350,
  6976899, 6978949, 6980234, 6981507, 6981764, 6982914, 6983553, 6984065, 6986369, 6990234,
  6990977, 6992513, 6993027, 6994817, 6997377, 6998274, 6998913, 6999939, 7001240, 7001475,
  7001737, 7001990, 7002546, 7003265, 7004037, 7004289, 7004418, 7005619, 7005954, 7006368,
  7007364, 7007889, 7008129, 7008387, 7008904, 7010691, 7011979, 7014789, 7015299, 7015826,
  7021193, 7021702, 7022211, 7023501, 7024769, 7025541, 7029891, 7032195, 7033226, 7033473,
  7034026, 7035138, 7036674, 7038339, 7038598, 7040391, 7040916, 7044752, 7045513, 7047555,
  7048593, 7048837, 7050498, 7052931, 7053953, 7054213, 7056257, 7057031, 7057284, 7057797,
  7058068, 7060105, 7060359, 7060738, 7064243, 7065729, 7069574, 7070861, 7071873, 7074697,
  7074956, 7076242, 7076999, 7077249, 7078536, 7078795, 7082115, 7082625, 7083137, 7083393,
  7084677, 7084929, 7087240, 7087491, 7089562, 7090311, 7091073, 7092609, 7093124, 7093926,
  7094918, 7096193, 7096449, 7098764, 7099524, 7100033, 7101186, 7101315, 7102597, 7105409,
  7106450, 7107330, 7109890, 7110017, 7110806, 7111557, 7111814, 7112324, 7112835, 7114884,
  7115393, 7115658, 7116164, 7117185, 7117953, 7119233, 7123078, 7123844, 7124101, 7124355,
  7124865, 7126919, 7127169, 7128449, 7131777, 7134853, 7135875, 7136174, 7136416, 7136903,
  7141505, 7141764, 7142273, 7142542, 7143044, 7143297, 7144065, 7144577, 7148422, 7149444,
  7149976, 7150724, 7153284, 7155329, 7159554, 7161473, 7162502, 7164593, 7166337, 7169431,
  7171727, 7172258
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked32 :
    records32.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask32 : ℕ := remainderMask (records32.map recordRemainder) ||| mask31
private theorem valid32 : validMask mask32 :=
  validMask_union (checkedBlock_sound exactProduct checked32) valid31

private def records33 : List ℕ := [
  7172739, 7174030, 7175307, 7177347, 7179137, 7182214, 7182465, 7183237, 7184769, 7185558,
  7185795, 7188099, 7189377, 7190662, 7192834, 7195524, 7197315, 7199110, 7199619, 7199873,
  7200135, 7200644, 7201440, 7202177, 7202433, 7203752, 7206273, 7207558, 7210625, 7211409,
  7211676, 7212941, 7213953, 7215233, 7215493, 7216515, 7217025, 7218564, 7219329, 7221377,
  7222018, 7223169, 7223684, 7223937, 7225232, 7227041, 7231364, 7232129, 7233153, 7234699,
  7235457, 7235969, 7237505, 7239044, 7239306, 7240581, 7241859, 7243157, 7243649, 7245699,
  7247749, 7248513, 7250055, 7251627, 7255937, 7258501, 7260577, 7262595, 7263146, 7265420,
  7265924, 7267461, 7267713, 7270551, 7271170, 7271553, 7273218, 7273857, 7275142, 7275423,
  7275905, 7276164, 7276963, 7284353, 7285124, 7285635, 7286913, 7291265, 7292038, 7293106,
  7293577, 7293825, 7298441, 7299330, 7299459, 7300995, 7301249, 7302017, 7302802, 7303553,
  7307393, 7310724, 7312769, 7315587, 7316865, 7318145, 7318913, 7319216, 7319684, 7321221,
  7322499, 7323524, 7324289, 7325349, 7326084, 7327107, 7328129, 7328389, 7328908, 7329705,
  7333010, 7335857, 7338113, 7339141, 7340417, 7341444, 7342977, 7344299, 7346817, 7347970,
  7350147, 7351447, 7352213, 7352964, 7355777, 7357363, 7358084, 7359879, 7360258, 7363457,
  7364229, 7365031, 7365254, 7365507, 7366275, 7371137, 7371905, 7372725, 7372929, 7374225,
  7375270, 7377284, 7378049, 7378824, 7379073, 7379585, 7381377, 7383437, 7385217, 7385733,
  7389831, 7391364, 7392644, 7393680, 7394945, 7395459, 7398785, 7399553, 7400706, 7403393,
  7405712, 7405953, 7406850, 7408769, 7409029, 7409565, 7411329, 7411587, 7412613, 7412875,
  7414145, 7416455, 7417512, 7418499, 7419044, 7421325, 7422849, 7423875, 7429024, 7430533,
  7432838, 7434117
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked33 :
    records33.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask33 : ℕ := remainderMask (records33.map recordRemainder) ||| mask32
private theorem valid33 : validMask mask33 :=
  validMask_union (checkedBlock_sound exactProduct checked33) valid32

private def records34 : List ℕ := [
  7435147, 7435654, 7437444, 7441539, 7442065, 7442817, 7443329, 7444361, 7446147, 7447190,
  7447448, 7447948, 7448193, 7448705, 7450755, 7451777, 7459719, 7459971, 7462275, 7462789,
  7463343, 7467918, 7470216, 7470977, 7471491, 7475585, 7479171, 7480193, 7480964, 7481475,
  7484293, 7485876, 7486210, 7486602, 7487364, 7490215, 7490691, 7490959, 7491741, 7497474,
  7499406, 7499655, 7499907, 7500164, 7501724, 7502465, 7503747, 7507121, 7507844, 7508870,
  7509639, 7510154, 7510659, 7510913, 7511937, 7513239, 7513473, 7514757, 7516295, 7517571,
  7517825, 7518629, 7520398, 7523983, 7524235, 7525251, 7528582, 7529218, 7529362, 7531144,
  7532290, 7533235, 7533973, 7534214, 7535496, 7535775, 7537793, 7539329, 7540097, 7540353,
  7540865, 7541124, 7541889, 7544705, 7544964, 7548552, 7549313, 7549827, 7552258, 7553153,
  7554181, 7556484, 7557007, 7560065, 7560324, 7560833, 7561097, 7563651, 7564933, 7566215,
  7568517, 7571073, 7571844, 7572628, 7573124, 7573377, 7576964, 7578006, 7578497, 7579779,
  7580289, 7583105, 7583914, 7584387, 7584902, 7585026, 7586945, 7588995, 7589296, 7592324,
  7593350, 7594371, 7596929, 7597953, 7599495, 7601537, 7602305, 7603587, 7604097, 7605377,
  7606932, 7607196, 7608195, 7608449, 7610765, 7611034, 7614084, 7617665, 7617924, 7620993,
  7621510, 7623809, 7624577, 7625358, 7626119, 7626369, 7626627, 7628931, 7630724, 7633284,
  7633802, 7637124, 7637379, 7637889, 7640197, 7640964, 7641778, 7642244, 7642497, 7646854,
  7649415, 7649538, 7649924, 7650689, 7653764, 7654017, 7655811, 7658754, 7660419, 7663009,
  7665537, 7665795, 7671446, 7671684, 7672198, 7672453, 7673729, 7674024, 7676289, 7676547,
  7678385, 7679112, 7679873, 7680906, 7681413, 7681665, 7682989, 7683330, 7684227, 7687044,
  7690625, 7691393
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked34 :
    records34.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask34 : ℕ := remainderMask (records34.map recordRemainder) ||| mask33
private theorem valid34 : validMask mask34 :=
  validMask_union (checkedBlock_sound exactProduct checked34) valid33

private def records35 : List ℕ := [
  7693697, 7698051, 7700609, 7700872, 7701377, 7701633, 7702917, 7706244, 7710610, 7711364,
  7711622, 7712409, 7713669, 7719303, 7721091, 7723395, 7723672, 7723905, 7725185, 7726724,
  7727235, 7727510, 7729025, 7730081, 7730817, 7732865, 7736451, 7740040, 7741580, 7741698,
  7742084, 7742341, 7743105, 7743899, 7745153, 7745414, 7746306, 7746435, 7746955, 7748993,
  7749764, 7750060, 7750275, 7752085, 7752845, 7754379, 7755151, 7758977, 7760130, 7761537,
  7762690, 7763073, 7768193, 7775364, 7775619, 7778945, 7779713, 7780484, 7780761, 7782311,
  7784324, 7785863, 7786656, 7788437, 7789705, 7789953, 7790211, 7791499, 7794051, 7794309,
  7795073, 7796616, 7796865, 7797633, 7801234, 7801477, 7802768, 7805831, 7807875, 7809924,
  7812229, 7813251, 7815044, 7815426, 7816114, 7816873, 7819649, 7821699, 7822218, 7823753,
  7825799, 7827329, 7828106, 7829379, 7830915, 7831213, 7831941, 7833219, 7833481, 7834244,
  7834522, 7836291, 7839882, 7841158, 7841924, 7842222, 7842693, 7843074, 7843467, 7844225,
  7845032, 7845249, 7846546, 7849861, 7851160, 7852684, 7852937, 7854223, 7854465, 7858054,
  7859079, 7863171, 7865475, 7868033, 7871897, 7872644, 7874226, 7874691, 7875459, 7878017,
  7878291, 7879553, 7879809, 7881098, 7885570, 7886465, 7887106, 7887247, 7887493, 7889154,
  7889809, 7893656, 7895169, 7895937, 7897985, 7899524, 7899906, 7901313, 7902084, 7902978,
  7904129, 7906737, 7907495, 7907715, 7907969, 7912065, 7912833, 7916426, 7917190, 7917957,
  7918983, 7921033, 7921839, 7925897, 7927990, 7928709, 7931009, 7932044, 7934849, 7935120,
  7939461, 7942534, 7942785, 7943603, 7944324, 7945089, 7945866, 7949058, 7950506, 7951491,
  7955081, 7956099, 7958167, 7958919, 7959430, 7960193, 7960449, 7966851, 7967490, 7970945,
  7971987, 7972484
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked35 :
    records35.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask35 : ℕ := remainderMask (records35.map recordRemainder) ||| mask34
private theorem valid35 : validMask mask35 :=
  validMask_union (checkedBlock_sound exactProduct checked35) valid34

private def records36 : List ℕ := [
  7973288, 7975559, 7976067, 7976603, 7976835, 7978150, 7979660, 7980929, 7982338, 7982724,
  7986564, 7988104, 7988871, 7989891, 7990145, 7990659, 7991684, 7991947, 7996330, 7999234,
  7999617, 8000897, 8001160, 8002716, 8003468, 8003973, 8007830, 8008065, 8010884, 8013986,
  8014977, 8015495, 8018178, 8020101, 8020611, 8020913, 8022274, 8024451, 8026244, 8026518,
  8027014, 8029569, 8030084, 8030853, 8033178, 8033924, 8034702, 8036229, 8036610, 8036739,
  8037005, 8037249, 8038791, 8039339, 8040074, 8040833, 8041094, 8042633, 8043148, 8044680,
  8046477, 8047233, 8049542, 8049795, 8050067, 8050334, 8050817, 8051084, 8051585, 8056707,
  8058534, 8059287, 8060033, 8060289, 8062593, 8064901, 8067713, 8067969, 8068227, 8070531,
  8071817, 8072324, 8073106, 8076034, 8076164, 8076953, 8078001, 8078465, 8082356, 8084130,
  8086150, 8088711, 8089731, 8090244, 8093066, 8094084, 8094598, 8094849, 8095617, 8096399,
  8098179, 8098469, 8099969, 8101764, 8102787, 8103809, 8105091, 8105730, 8107674, 8107909,
  8109444, 8113078, 8116353, 8116869, 8117889, 8120964, 8121492, 8121757, 8124291, 8124545,
  8126084, 8127105, 8129924, 8130979, 8131457, 8132225, 8135553, 8135811, 8136072, 8137125,
  8138115, 8139393, 8139913, 8140929, 8142209, 8143263, 8144513, 8145541, 8147073, 8148867,
  8149889, 8151439, 8152834, 8155524, 8158851, 8159105, 8162945, 8166273, 8166785, 8169097,
  8170371, 8172675, 8172948, 8176262, 8177069, 8179844, 8180097, 8180994, 8182170, 8182913,
  8183173, 8184195, 8184463, 8185731, 8189057, 8189346, 8190611, 8190873, 8191617, 8194306,
  8194947, 8197000, 8197251, 8197764, 8199301, 8202369, 8205191, 8205444, 8206227, 8206724,
  8208130, 8208261, 8208519, 8209539, 8209804, 8211714, 8213889, 8215175, 8215937, 8216451,
  8217487, 8217987
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked36 :
    records36.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask36 : ℕ := remainderMask (records36.map recordRemainder) ||| mask35
private theorem valid36 : validMask mask36 :=
  validMask_union (checkedBlock_sound exactProduct checked36) valid35

private def records37 : List ℕ := [
  8219013, 8220068, 8220291, 8221318, 8223630, 8224899, 8225159, 8225924, 8228225, 8230047,
  8231557, 8232833, 8234625, 8237731, 8238471, 8239020, 8239250, 8242309, 8243073, 8243585,
  8244363, 8244622, 8245389, 8246154, 8246921, 8248964, 8252294, 8252547, 8253315, 8253825,
  8254354, 8254593, 8257420, 8257665, 8257794, 8258975, 8259753, 8260742, 8262021, 8262280,
  8262531, 8264577, 8265356, 8265857, 8266884, 8268164, 8268423, 8271489, 8276609, 8277377,
  8277638, 8278149, 8280195, 8280454, 8283047, 8284562, 8285571, 8289411, 8289924, 8290179,
  8291969, 8294019, 8295347, 8296577, 8298375, 8298884, 8300931, 8301975, 8302724, 8303489,
  8306049, 8307329, 8309124, 8309633, 8311179, 8312731, 8313219, 8313501, 8316033, 8317355,
  8317827, 8318343, 8321409, 8321924, 8322199, 8322435, 8324225, 8324999, 8325293, 8326027,
  8328065, 8332673, 8334983, 8336513, 8339590, 8342661, 8345222, 8346542, 8347011, 8347265,
  8349065, 8351364, 8353413, 8354433, 8354951, 8355723, 8359170, 8359862, 8360324, 8360835,
  8361112, 8361345, 8363441, 8365185, 8365697, 8365957, 8366503, 8372355, 8375186, 8377217,
  8379524, 8379784, 8382871, 8383364, 8385182, 8385924, 8386179, 8386433, 8386947, 8388993,
  8389764, 8390529, 8390787, 8395395, 8396673, 8399536, 8401284, 8401797, 8402307, 8404097,
  8404871, 8405658, 8406915, 8409729, 8411265, 8411777, 8413569, 8414084, 8415115, 8417161,
  8420262, 8420739, 8420993, 8421764, 8424324, 8425093, 8426369, 8434053, 8435073, 8437387,
  8437889, 8439429, 8441221, 8441729, 8442011, 8442497, 8442773, 8444547, 8448135, 8450181,
  8450461, 8450972, 8451330, 8451973, 8454017, 8456577, 8457089, 8457349, 8457862, 8458371,
  8458625, 8459907, 8460164, 8461953, 8462211, 8462472, 8463494, 8466564, 8467083, 8467352,
  8468609, 8469408
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked37 :
    records37.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask37 : ℕ := remainderMask (records37.map recordRemainder) ||| mask36
private theorem valid37 : validMask mask37 :=
  validMask_union (checkedBlock_sound exactProduct checked37) valid36

private def records38 : List ℕ := [
  8470145, 8472195, 8472449, 8473233, 8474037, 8474244, 8476035, 8476289, 8476560, 8478853,
  8481193, 8482947, 8483715, 8484743, 8485764, 8489355, 8490121, 8493953, 8495500, 8496257,
  8496898, 8498055, 8499075, 8500102, 8503169, 8503436, 8505473, 8506244, 8506755, 8508039,
  8508550, 8509059, 8509577, 8510084, 8511627, 8513153, 8513458, 8514945, 8515477, 8518023,
  8518547, 8519579, 8520324, 8520579, 8523137, 8526226, 8529549, 8530076, 8530305, 8531844,
  8534163, 8535425, 8535939, 8536456, 8538370, 8540066, 8542342, 8542593, 8542851, 8544129,
  8546442, 8550292, 8550790, 8551553, 8551829, 8552835, 8553089, 8553864, 8554117, 8560257,
  8560784, 8561025, 8561584, 8561793, 8562341, 8565891, 8566145, 8568066, 8571019, 8571816,
  8574084, 8574599, 8576385, 8579482, 8579715, 8579976, 8580225, 8582273, 8582537, 8583809,
  8584111, 8586113, 8588034, 8588680, 8588931, 8589185, 8590214, 8594307, 8595585, 8596097,
  8596880, 8598274, 8599937, 8601858, 8602244, 8606857, 8607110, 8607617, 8609409, 8611721,
  8612484, 8613253, 8614275, 8615297, 8616088, 8619905, 8620164, 8621741, 8623769, 8628099,
  8628353, 8629889, 8630657, 8632200, 8633217, 8633741, 8635270, 8636318, 8638593, 8639105,
  8640258, 8641409, 8644354, 8644866, 8646017, 8646284, 8647553, 8647815, 8648577, 8649350,
  8650633, 8651393, 8651704, 8651907, 8652929, 8655106, 8655233, 8655497, 8656261, 8656515,
  8660614, 8663684, 8665731, 8666007, 8666753, 8668035, 8669825, 8670849, 8672129, 8672389,
  8673665, 8673924, 8675457, 8678529, 8682113, 8682884, 8683690, 8684290, 8685699, 8687508,
  8688898, 8689025, 8689284, 8690049, 8691329, 8693379, 8695950, 8696193, 8697987, 8698244,
  8699009, 8700571, 8701606, 8705168, 8706743, 8706945, 8708229, 8710021, 8710536, 8711938,
  8712847, 8713089
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked38 :
    records38.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask38 : ℕ := remainderMask (records38.map recordRemainder) ||| mask37
private theorem valid38 : validMask mask38 :=
  validMask_union (checkedBlock_sound exactProduct checked38) valid37

private def records39 : List ℕ := [
  8716164, 8718209, 8718594, 8720259, 8721284, 8722049, 8724867, 8725124, 8725382, 8725889,
  8726679, 8728198, 8729232, 8729733, 8732033, 8732296, 8732547, 8733057, 8734593, 8735109,
  8735364, 8735907, 8736387, 8736514, 8738484, 8739713, 8739969, 8741516, 8742824, 8743299,
  8743576, 8747405, 8748164, 8748929, 8749704, 8754564, 8755350, 8757388, 8758926, 8759427,
  8759684, 8760473, 8763524, 8763781, 8764545, 8765057, 8765825, 8766084, 8766849, 8768897,
  8769157, 8770438, 8770689, 8772741, 8774279, 8775044, 8775555, 8776876, 8778369, 8779165,
  8779679, 8780715, 8782209, 8783493, 8784263, 8784771, 8785025, 8785793, 8786564, 8788353,
  8789903, 8790661, 8791209, 8791425, 8791937, 8793473, 8795009, 8796037, 8797313, 8801667,
  8802689, 8805249, 8806789, 8808324, 8808833, 8810115, 8810373, 8811919, 8814215, 8814984,
  8817795, 8818310, 8818817, 8819073, 8819844, 8820353, 8820642, 8821635, 8824066, 8826001,
  8827265, 8829315, 8829574, 8830372, 8832933, 8833155, 8833409, 8834183, 8834433, 8834954,
  8835713, 8840067, 8842371, 8844943, 8845193, 8847747, 8849552, 8851073, 8851844, 8852865,
  8855173, 8856449, 8858757, 8859785, 8860289, 8861069, 8862856, 8866705, 8869764, 8870019,
  8870541, 8870658, 8872860, 8876428, 8876931, 8877233, 8877967, 8878724, 8879785, 8881025,
  8881284, 8881793, 8882307, 8882564, 8885894, 8886915, 8889485, 8890497, 8891013, 8891265,
  8894849, 8896131, 8898697, 8898957, 8900993, 8902024, 8903297, 8904071, 8906660, 8909444,
  8909955, 8910991, 8911238, 8912810, 8914309, 8914872, 8915844, 8916609, 8918657, 8919171,
  8920449, 8921744, 8926593, 8927881, 8928387, 8929409, 8929665, 8930177, 8933275, 8934321,
  8935299, 8937089, 8937730, 8938113, 8938884, 8939696, 8940938, 8941697, 8942473, 8943262,
  8946051, 8950913
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked39 :
    records39.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask39 : ℕ := remainderMask (records39.map recordRemainder) ||| mask38
private theorem valid39 : validMask mask39 :=
  validMask_union (checkedBlock_sound exactProduct checked39) valid38

private def records40 : List ℕ := [
  8951427, 8952449, 8952714, 8953247, 8953991, 8955267, 8956294, 8958084, 8960385, 8961681,
  8962179, 8964993, 8965764, 8965890, 8966277, 8968069, 8969091, 8969367, 8970113, 8973190,
  8973570, 8974977, 8976521, 8977793, 8978564, 8980360, 8981904, 8982657, 8983943, 8985219,
  8985473, 8988545, 8991873, 8992131, 8992423, 8992644, 8994949, 8995718, 8996484, 8996993,
  8998017, 9000065, 9000706, 9002643, 9003149, 9003651, 9007239, 9008259, 9008513, 9010063,
  9010305, 9011594, 9013635, 9014145, 9014661, 9014913, 9015684, 9018753, 9019276, 9021829,
  9022337, 9024129, 9026213, 9027459, 9027713, 9030273, 9031822, 9034151, 9035670, 9037697,
  9038211, 9038518, 9039489, 9041793, 9044097, 9045377, 9045640, 9045891, 9046155, 9049222,
  9049731, 9051020, 9051524, 9052930, 9053085, 9053313, 9053831, 9056163, 9057924, 9059715,
  9059981, 9060610, 9061003, 9062019, 9062555, 9063555, 9064073, 9065345, 9065859, 9066413,
  9067905, 9069970, 9071235, 9071874, 9077889, 9079173, 9083014, 9085313, 9086341, 9089160,
  9089409, 9089667, 9092484, 9092993, 9093257, 9095301, 9095811, 9096106, 9098636, 9099393,
  9101444, 9103233, 9103751, 9107585, 9108358, 9109889, 9110172, 9111429, 9112248, 9113735,
  9113990, 9114370, 9114753, 9115524, 9116308, 9117063, 9118337, 9118851, 9119873, 9120143,
  9122181, 9123719, 9126040, 9126531, 9128835, 9130625, 9132417, 9132933, 9133953, 9134979,
  9135524, 9136290, 9139334, 9139587, 9139844, 9141384, 9143187, 9144195, 9144705, 9145229,
  9146626, 9147524, 9149061, 9149313, 9149571, 9151107, 9152160, 9152385, 9152770, 9153167,
  9156999, 9157378, 9158273, 9158529, 9161091, 9162124, 9164034, 9164417, 9165444, 9165699,
  9166724, 9168536, 9169284, 9169813, 9171362, 9172129, 9177733, 9178244, 9179265, 9181059,
  9181574, 9181827
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked40 :
    records40.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask40 : ℕ := remainderMask (records40.map recordRemainder) ||| mask39
private theorem valid40 : validMask mask40 :=
  validMask_union (checkedBlock_sound exactProduct checked40) valid39

private def records41 : List ℕ := [
  9182084, 9182346, 9183623, 9185174, 9186191, 9186693, 9186951, 9188739, 9190537, 9191553,
  9193218, 9194398, 9196164, 9199758, 9203591, 9204613, 9205377, 9208449, 9208964, 9209217,
  9214337, 9214637, 9216153, 9216644, 9217437, 9218433, 9218949, 9219969, 9222017, 9227139,
  9227393, 9228164, 9228424, 9229953, 9231246, 9231493, 9233793, 9234819, 9235338, 9235844,
  9239427, 9239684, 9240453, 9240710, 9242791, 9243009, 9243267, 9244545, 9245313, 9245571,
  9247875, 9249158, 9250689, 9250947, 9253251, 9254536, 9257091, 9257356, 9257859, 9258149,
  9258373, 9259395, 9260422, 9261957, 9264294, 9266054, 9266564, 9267075, 9267592, 9273987,
  9275316, 9277569, 9279105, 9280899, 9281924, 9289857, 9290629, 9291147, 9291398, 9291651,
  9291955, 9295259, 9296530, 9299073, 9300609, 9301124, 9301635, 9302145, 9303684, 9304486,
  9305251, 9306497, 9307524, 9307779, 9308033, 9309057, 9310341, 9310593, 9310851, 9311882,
  9312644, 9314177, 9316484, 9317509, 9318800, 9319816, 9322132, 9323658, 9325953, 9332097,
  9332994, 9334145, 9334964, 9335937, 9338244, 9339524, 9340303, 9340545, 9342597, 9344141,
  9344389, 9344902, 9345153, 9345411, 9347973, 9348271, 9352065, 9353859, 9354113, 9354397,
  9355649, 9356679, 9357058, 9359235, 9362178, 9362564, 9363628, 9364388, 9365641, 9365893,
  9366147, 9367430, 9367975, 9368964, 9370505, 9371050, 9371269, 9371394, 9371824, 9377153,
  9378694, 9378960, 9380484, 9381016, 9382538, 9383303, 9388686, 9390209, 9392513, 9394825,
  9396357, 9398938, 9400578, 9404289, 9405825, 9406351, 9407109, 9407619, 9407746, 9407892,
  9408140, 9408901, 9410945, 9413255, 9413559, 9415809, 9416324, 9418371, 9419010, 9421697,
  9425537, 9425840, 9427088, 9427844, 9432705, 9433223, 9433473, 9433989, 9435014, 9435267,
  9437320, 9438084
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked41 :
    records41.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask41 : ℕ := remainderMask (records41.map recordRemainder) ||| mask40
private theorem valid41 : validMask mask41 :=
  validMask_union (checkedBlock_sound exactProduct checked41) valid40

private def records42 : List ℕ := [
  9438601, 9440514, 9441672, 9443715, 9443993, 9446278, 9449345, 9450884, 9451152, 9453444,
  9454977, 9456257, 9456519, 9457805, 9458057, 9459641, 9460097, 9460358, 9461677, 9466503,
  9469608, 9470084, 9470858, 9471123, 9473159, 9475330, 9475457, 9475971, 9478017, 9478275,
  9478529, 9479324, 9479564, 9480070, 9481089, 9481347, 9483651, 9484673, 9484929, 9485444,
  9485702, 9488259, 9488769, 9491073, 9491595, 9491844, 9492609, 9493377, 9494657, 9497475,
  9497985, 9498501, 9501569, 9503619, 9504644, 9507586, 9507986, 9510017, 9510316, 9510531,
  9510804, 9511561, 9514165, 9515415, 9515656, 9515778, 9516164, 9517697, 9518465, 9519494,
  9520515, 9520769, 9521558, 9523458, 9525381, 9526969, 9527684, 9529985, 9530244, 9531267,
  9532549, 9534084, 9534887, 9536897, 9538447, 9538689, 9540745, 9541025, 9542304, 9542529,
  9543301, 9544577, 9547137, 9547654, 9547930, 9548417, 9548677, 9549203, 9549953, 9550209,
  9551509, 9551745, 9552525, 9553031, 9554053, 9555337, 9556359, 9556910, 9558673, 9559937,
  9560964, 9561473, 9565313, 9566084, 9566343, 9567617, 9567880, 9568131, 9568644, 9568899,
  9569153, 9570689, 9571713, 9572484, 9573259, 9578115, 9578369, 9578630, 9581697, 9581955,
  9582479, 9583233, 9583745, 9584898, 9587585, 9588618, 9591171, 9591425, 9591939, 9592226,
  9593782, 9595269, 9597594, 9599113, 9600170, 9601409, 9602177, 9604995, 9606790, 9607568,
  9607813, 9608324, 9609901, 9610113, 9610884, 9611667, 9612675, 9614211, 9615238, 9619073,
  9620609, 9621377, 9621891, 9622919, 9623169, 9624456, 9625227, 9630593, 9630868, 9632385,
  9633411, 9633924, 9634433, 9634693, 9637251, 9639044, 9639297, 9642113, 9642389, 9642627,
  9643137, 9643922, 9646467, 9648527, 9649284, 9649410, 9651329, 9652097, 9653124, 9653649,
  9655169, 9659781
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked42 :
    records42.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask42 : ℕ := remainderMask (records42.map recordRemainder) ||| mask41
private theorem valid42 : validMask mask42 :=
  validMask_union (checkedBlock_sound exactProduct checked42) valid41

private def records43 : List ℕ := [
  9662595, 9663624, 9664644, 9664899, 9666949, 9667457, 9668225, 9668484, 9670028, 9670275,
  9672839, 9673089, 9674625, 9675169, 9675450, 9676680, 9677444, 9678209, 9679618, 9680785,
  9682324, 9683585, 9685900, 9686913, 9687425, 9687684, 9690370, 9693315, 9694353, 9698177,
  9698440, 9700227, 9700737, 9701634, 9703824, 9707435, 9708438, 9713025, 9713798, 9716355,
  9716994, 9718154, 9718659, 9719169, 9720449, 9721257, 9722021, 9722759, 9724293, 9725062,
  9728129, 9730441, 9730694, 9731715, 9731969, 9734546, 9735305, 9735818, 9736837, 9739142,
  9739649, 9740673, 9740931, 9743235, 9743527, 9744513, 9745033, 9745284, 9746055, 9747387,
  9748097, 9749124, 9751173, 9752711, 9753482, 9753771, 9754244, 9755265, 9757324, 9757569,
  9758341, 9759625, 9762435, 9762695, 9767586, 9768872, 9772164, 9773444, 9773707, 9774977,
  9775233, 9775491, 9776513, 9777284, 9777537, 9777795, 9778327, 9779081, 9782145, 9782922,
  9783684, 9784198, 9785991, 9788289, 9789569, 9790337, 9791105, 9793673, 9794433, 9796484,
  9797249, 9798030, 9798278, 9798797, 9800586, 9801094, 9803692, 9807533, 9809833, 9810309,
  9811844, 9815174, 9816465, 9820296, 9820566, 9821571, 9823364, 9825170, 9826179, 9826689,
  9829000, 9831044, 9831555, 9836417, 9837189, 9841025, 9841284, 9843075, 9843334, 9844097,
  9845124, 9845633, 9846915, 9847177, 9848208, 9848705, 9850510, 9854849, 9856385, 9857414,
  9858693, 9861249, 9862535, 9862795, 9863609, 9864324, 9864833, 9866115, 9869955, 9870594,
  9871796, 9872802, 9875331, 9877377, 9877889, 9878195, 9881475, 9882503, 9882758, 9883265,
  9884045, 9888644, 9889665, 9891459, 9891998, 9892995, 9893249, 9893517, 9894794, 9896067,
  9897873, 9898884, 9899393, 9901212, 9904515, 9905799, 9908655, 9913486, 9914763, 9920137,
  9922947, 9927044
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked43 :
    records43.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask43 : ℕ := remainderMask (records43.map recordRemainder) ||| mask42
private theorem valid43 : validMask mask43 :=
  validMask_union (checkedBlock_sound exactProduct checked43) valid42

private def records44 : List ℕ := [
  9930122, 9933570, 9935235, 9936262, 9937035, 9938817, 9941379, 9942697, 9946755, 9947009,
  9948545, 9949954, 9952644, 9953409, 9956225, 9957021, 9957253, 9957764, 9958275, 9960065,
  9960579, 9961905, 9962629, 9963196, 9966465, 9969557, 9970835, 9971073, 9972099, 9973124,
  9973381, 9973908, 9975425, 9976707, 9977729, 9980033, 9981579, 9981825, 9982632, 9983114,
  9989249, 9989890, 9991553, 9996164, 9996427, 9996929, 9997961, 9999747, 10002311, 10002564,
  10003080, 10004355, 10005377, 10006786, 10008449, 10009221, 10009985, 10011524, 10014084,
  10014597, 10014849, 10019586, 10024085, 10025091, 10025218, 10026627, 10027395, 10027942,
  10028688, 10029699, 10029984, 10034108, 10034822, 10036873, 10037506, 10038147, 10039197,
  10040720, 10042626, 10043020, 10045575, 10045827, 10047882, 10049153, 10050740, 10051465,
  10051971, 10052993, 10054275, 10054785, 10058625, 10059161, 10060952, 10063745, 10064259,
  10066057, 10066305, 10067073, 10067585, 10069124, 10069925, 10072199, 10073733, 10075011,
  10075265, 10076081, 10077839, 10079619, 10079878, 10080901, 10082482, 10083713, 10084995,
  10085249, 10086785, 10087553, 10087825, 10088634, 10089345, 10096515, 10097793, 10099329,
  10100613, 10102659, 10103684, 10103981, 10105222, 10105479, 10107069, 10107267, 10108581,
  10109313, 10109833, 10111746, 10113157, 10115463, 10116232, 10117378, 10120584, 10121091,
  10123683, 10126005, 10126724, 10128276, 10130059, 10132353, 10132611, 10134915, 10137219,
  10140037, 10140291, 10141313, 10142849, 10145153, 10146435, 10146696, 10146945, 10147713,
  10148225, 10149261, 10150529, 10151317, 10151553, 10153866, 10155778, 10155910, 10156419,
  10156673, 10156950, 10158473, 10159267, 10160259, 10160807, 10161284, 10163643, 10164609,
  10167425, 10167939, 10168456, 10169233, 10170501, 10171779, 10172039, 10172293, 10173569,
  10174363, 10176644, 10177418, 10178438, 10180995, 10183553, 10184324
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked44 :
    records44.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask44 : ℕ := remainderMask (records44.map recordRemainder) ||| mask43
private theorem valid44 : validMask mask44 :=
  validMask_union (checkedBlock_sound exactProduct checked44) valid43

private def records45 : List ℕ := [
  10184631, 10185351, 10186629, 10188929, 10189194, 10190465, 10190979, 10195082, 10195714,
  10199173, 10199684, 10200449, 10200834, 10201217, 10201991, 10203031, 10204035, 10204299,
  10205075, 10208133, 10208514, 10209168, 10210433, 10212230, 10213764, 10214319, 10215809,
  10218113, 10219147, 10220417, 10221200, 10221959, 10222977, 10224261, 10224771, 10225793,
  10227075, 10227329, 10228366, 10230147, 10231188, 10232193, 10232451, 10233736, 10234244,
  10234626, 10238862, 10239144, 10240899, 10241161, 10242689, 10243756, 10244263, 10245507,
  10246529, 10247811, 10249474, 10249857, 10250115, 10250390, 10252419, 10252933, 10254209,
  10254470, 10255007, 10255239, 10256818, 10257795, 10258049, 10259331, 10259585, 10260373,
  10260617, 10261124, 10261635, 10263810, 10264707, 10268418, 10272129, 10272904, 10273432,
  10274182, 10274945, 10275713, 10276737, 10277256, 10278021, 10279044, 10279553, 10281360,
  10281730, 10282371, 10282884, 10283649, 10284164, 10285314, 10286724, 10288262, 10288386,
  10288773, 10291078, 10292890, 10294149, 10295684, 10296195, 10297473, 10299267, 10299796,
  10300545, 10301066, 10302084, 10302593, 10303643, 10306693, 10311815, 10314121, 10314627,
  10315143, 10315395, 10317185, 10317988, 10320257, 10321029, 10322054, 10323329, 10325889,
  10326147, 10326657, 10326915, 10328197, 10329858, 10330755, 10331265, 10331394, 10334905,
  10335111, 10343305, 10343553, 10344833, 10345095, 10345889, 10346369, 10347398, 10349955,
  10350214, 10352259, 10353552, 10354058, 10354817, 10356609, 10357124, 10359684, 10362761,
  10363011, 10363265, 10363524, 10365315, 10365584, 10368129, 10369665, 10370177, 10370433,
  10370945, 10374531, 10374789, 10375836, 10378137, 10380929, 10382475, 10384515, 10386564,
  10387333, 10387714, 10388668, 10389250, 10389386, 10390145, 10391427, 10391945, 10393217,
  10393473, 10393985, 10395015, 10395830, 10400140, 10400429, 10401162, 10401924, 10402708,
  10402947, 10404747, 10407816
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked45 :
    records45.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask45 : ℕ := remainderMask (records45.map recordRemainder) ||| mask44
private theorem valid45 : validMask mask45 :=
  validMask_union (checkedBlock_sound exactProduct checked45) valid44

private def records46 : List ℕ := [
  10409091, 10409350, 10409859, 10413953, 10417050, 10417410, 10418095, 10420353, 10421639,
  10422915, 10424714, 10427265, 10428088, 10429330, 10430857, 10433153, 10433421, 10434177,
  10434694, 10434951, 10438529, 10440833, 10443416, 10444164, 10445058, 10446209, 10446984,
  10449027, 10449537, 10450313, 10450817, 10451073, 10452365, 10453124, 10456193, 10456834,
  10459779, 10462597, 10463364, 10463873, 10465409, 10466433, 10469273, 10475393, 10482309,
  10483844, 10484101, 10484635, 10486913, 10489985, 10491014, 10492289, 10492545, 10493334,
  10497153, 10497665, 10500229, 10500993, 10503308, 10504098, 10506160, 10506884, 10507676,
  10508931, 10509444, 10510981, 10517124, 10520451, 10521479, 10522497, 10526084, 10526849,
  10529924, 10537218, 10539924, 10542474, 10542988, 10543491, 10545284, 10547593, 10547844,
  10551684, 10551939, 10552707, 10555011, 10555524, 10559873, 10565266, 10569862, 10570371,
  10573701, 10575747, 10577802, 10579077, 10579587, 10581383, 10583942, 10584453, 10584711,
  10588289, 10593153, 10593538, 10599044, 10602373, 10602627, 10604417, 10604931, 10606724,
  10607017, 10607749, 10608298, 10612102, 10612865, 10613694, 10615200, 10615477, 10617734,
  10618755, 10619018, 10624385, 10626707, 10626945, 10628239, 10628866, 10631303, 10631553,
  10632837, 10633347, 10633857, 10635651, 10636164, 10637187, 10637710, 10639247, 10644615,
  10645124, 10648458, 10649985, 10650757, 10651011, 10651779, 10652033, 10652289, 10655105,
  10655619, 10656644, 10658177, 10659717, 10660484, 10660749, 10662790, 10665093, 10666122,
  10667139, 10668422, 10669697, 10669964, 10670469, 10670724, 10671747, 10672515, 10672815,
  10674329, 10675329, 10676355, 10676870, 10681473, 10681731, 10682753, 10683524, 10684289,
  10684551, 10685571, 10685836, 10686597, 10687364, 10689924, 10691973, 10693027, 10693251,
  10693513, 10695809, 10703489, 10704310, 10705030, 10705793, 10706049, 10707338, 10710662,
  10710915, 10711953, 10713987
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked46 :
    records46.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask46 : ℕ := remainderMask (records46.map recordRemainder) ||| mask45
private theorem valid46 : validMask mask46 :=
  validMask_union (checkedBlock_sound exactProduct checked46) valid45

private def records47 : List ℕ := [
  10714244, 10715269, 10715777, 10718084, 10720131, 10722697, 10724229, 10725249, 10725764,
  10726827, 10727170, 10728065, 10728324, 10728855, 10729347, 10730115, 10730374, 10732949,
  10733697, 10734981, 10737027, 10737572, 10739331, 10740609, 10742920, 10743684, 10745475,
  10747650, 10748033, 10749602, 10750337, 10753675, 10754966, 10757260, 10757555, 10758277,
  10758785, 10759553, 10762136, 10762371, 10763907, 10766006, 10769798, 10771844, 10773384,
  10774913, 10777473, 10778781, 10779524, 10781857, 10782867, 10783107, 10784169, 10785157,
  10785411, 10785665, 10788027, 10788741, 10789251, 10790019, 10790533, 10792833, 10795909,
  10796673, 10797826, 10798338, 10799235, 10799779, 10799874, 10801793, 10802564, 10808705,
  10809987, 10817153, 10818225, 10818689, 10819499, 10820225, 10823302, 10825098, 10827191,
  10827915, 10828684, 10828934, 10829187, 10830256, 10830508, 10831245, 10832513, 10832769,
  10833284, 10836353, 10836738, 10837938, 10839684, 10839939, 10842501, 10844033, 10845101,
  10845569, 10846619, 10847877, 10849409, 10850460, 10850951, 10853505, 10855170, 10856324,
  10858126, 10858371, 10858629, 10859407, 10861697, 10863874, 10864776, 10865542, 10866051,
  10866314, 10868142, 10868994, 10869891, 10870530, 10871684, 10873217, 10873990, 10875777,
  10876674, 10878605, 10879622, 10880133, 10881153, 10881701, 10882306, 10883978, 10884737,
  10885052, 10887044, 10888632, 10888858, 10889398, 10890148, 10892677, 10893185, 10894594,
  10897284, 10897801, 10898053, 10898564, 10899334, 10900353, 10900611, 10900871, 10901905,
  10902665, 10902915, 10906755, 10909313, 10909827, 10910084, 10911617, 10913153, 10913924,
  10914709, 10915002, 10915473, 10915741, 10916098, 10920579, 10921862, 10922369, 10922625,
  10923651, 10923916, 10924678, 10925704, 10929284, 10932609, 10933893, 10934657, 10935171,
  10935437, 10936193, 10937729, 10937985, 10939524, 10940033, 10941061, 10941846, 10942609,
  10943917, 10944909, 10945460
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked47 :
    records47.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask47 : ℕ := remainderMask (records47.map recordRemainder) ||| mask46
private theorem valid47 : validMask mask47 :=
  validMask_union (checkedBlock_sound exactProduct checked47) valid46

private def records48 : List ℕ := [
  10946945, 10947969, 10948354, 10948484, 10950531, 10950791, 10951572, 10953857, 10954884,
  10956929, 10958724, 10959747, 10961033, 10962305, 10964609, 10964872, 10965377, 10966149,
  10966918, 10967684, 10967941, 10968449, 10969487, 10969985, 10971267, 10976129, 10977699,
  10978947, 10980743, 10981764, 10985091, 10986113, 10987905, 10991503, 10993793, 10995585,
  10997124, 10998915, 11000964, 11003028, 11005344, 11005827, 11006595, 11012274, 11012484,
  11014023, 11014790, 11015566, 11015811, 11018625, 11019651, 11022209, 11022465, 11023765,
  11024527, 11027611, 11027844, 11031425, 11032964, 11033729, 11038360, 11040134, 11040387,
  11041413, 11043459, 11044484, 11046320, 11046789, 11053314, 11054484, 11055233, 11057030,
  11061657, 11065090, 11065985, 11066244, 11067009, 11067524, 11071364, 11072394, 11073411,
  11074700, 11076742, 11076993, 11080583, 11082884, 11083681, 11083911, 11085190, 11085444,
  11086008, 11086213, 11089038, 11089539, 11089797, 11090058, 11092361, 11093638, 11094657,
  11098244, 11099009, 11099270, 11099784, 11102880, 11103665, 11103879, 11104385, 11105179,
  11105667, 11106689, 11107971, 11109010, 11112065, 11114380, 11117314, 11118209, 11118469,
  11121027, 11121284, 11125124, 11125896, 11127684, 11127939, 11128193, 11129221, 11130503,
  11130753, 11133062, 11139723, 11142841, 11144067, 11148164, 11148675, 11153559, 11155329,
  11155844, 11158913, 11159937, 11160195, 11162765, 11163783, 11165571, 11167364, 11168129,
  11168897, 11169670, 11170734, 11174273, 11174787, 11175813, 11176577, 11180703, 11181444,
  11186307, 11187585, 11188611, 11192451, 11192705, 11192964, 11194755, 11195014, 11197317,
  11197569, 11198849, 11202177, 11202435, 11203719, 11204739, 11204993, 11205249, 11206539,
  11206785, 11207297, 11209347, 11209861, 11211137, 11211393, 11213187, 11216259, 11218049,
  11221387, 11224964, 11226547, 11229315, 11232644, 11235982, 11239299, 11239612, 11240610,
  11241356, 11243400, 11244164
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked48 :
    records48.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask48 : ℕ := remainderMask (records48.map recordRemainder) ||| mask47
private theorem valid48 : validMask mask48 :=
  validMask_union (checkedBlock_sound exactProduct checked48) valid47

private def records49 : List ℕ := [
  11246724, 11249834, 11250051, 11250311, 11251458, 11251844, 11252355, 11252609, 11254150,
  11254530, 11255169, 11260545, 11261057, 11261571, 11263875, 11264129, 11264897, 11266179,
  11266433, 11268737, 11269764, 11270572, 11274373, 11275395, 11275682, 11276678, 11277193,
  11278977, 11279494, 11279749, 11281809, 11282859, 11284611, 11285379, 11285901, 11287463,
  11288203, 11291009, 11291785, 11293336, 11294337, 11295127, 11297409, 11298435, 11298716,
  11300484, 11300993, 11301253, 11301764, 11303559, 11303811, 11305089, 11305857, 11306629,
  11309732, 11311241, 11315102, 11317899, 11318657, 11318918, 11320199, 11322030, 11322757,
  11325833, 11326341, 11326621, 11327105, 11328387, 11331717, 11332017, 11333261, 11334017,
  11336588, 11337093, 11337354, 11338174, 11338371, 11339907, 11340425, 11341697, 11341953,
  11344825, 11345043, 11345573, 11347078, 11347329, 11350933, 11351684, 11353221, 11353731,
  11354013, 11356035, 11357849, 11358084, 11359107, 11359364, 11361158, 11362689, 11364745,
  11367044, 11367297, 11367809, 11369349, 11370119, 11370416, 11370754, 11375531, 11376517,
  11379585, 11381633, 11381893, 11384715, 11386244, 11387016, 11388033, 11390853, 11391617,
  11392385, 11393153, 11394177, 11395488, 11395720, 11400833, 11403137, 11404929, 11405697,
  11412647, 11413898, 11414274, 11416964, 11417985, 11418753, 11419265, 11420294, 11421057,
  11422337, 11424644, 11425155, 11425409, 11427459, 11430277, 11432324, 11434113, 11434662,
  11435406, 11437190, 11438465, 11438979, 11441813, 11442305, 11443844, 11444355, 11445377,
  11446193, 11447944, 11449473, 11450244, 11450753, 11453839, 11454849, 11455628, 11457665,
  11464065, 11467163, 11467909, 11469444, 11470209, 11470724, 11471106, 11474056, 11474564,
  11475341, 11476869, 11477889, 11481481, 11482526, 11487112, 11487621, 11488131, 11488385,
  11491464, 11492484, 11493255, 11493764, 11494553, 11495308, 11496833, 11500937, 11501444,
  11502218, 11506817, 11507073
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked49 :
    records49.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask49 : ℕ := remainderMask (records49.map recordRemainder) ||| mask48
private theorem valid49 : validMask mask49 :=
  validMask_union (checkedBlock_sound exactProduct checked49) valid48

private def records50 : List ℕ := [
  11507844, 11509377, 11509895, 11511459, 11513475, 11513791, 11514753, 11515265, 11515650,
  11516038, 11516674, 11517057, 11519116, 11520129, 11521409, 11522177, 11522945, 11523758,
  11524995, 11526033, 11526280, 11526785, 11528324, 11529089, 11531139, 11531393, 11532934,
  11533697, 11537546, 11540121, 11540619, 11540865, 11542659, 11542924, 11543937, 11544449,
  11545217, 11545473, 11547524, 11549057, 11551364, 11552133, 11556993, 11557509, 11557764,
  11558278, 11559044, 11559555, 11560589, 11561358, 11561859, 11562396, 11563395, 11565185,
  11565699, 11565953, 11566986, 11567489, 11568261, 11570817, 11572874, 11573637, 11574668,
  11575174, 11575429, 11576740, 11579013, 11582084, 11582856, 11584899, 11585409, 11586945,
  11589005, 11589507, 11590808, 11591811, 11594421, 11597444, 11599751, 11601284, 11602049,
  11603844, 11605397, 11605635, 11605893, 11606274, 11606657, 11609985, 11611269, 11611524,
  11612547, 11618959, 11619459, 11621287, 11624067, 11627649, 11628164, 11628944, 11629314,
  11630465, 11632265, 11632515, 11633818, 11634310, 11636609, 11637891, 11640195, 11641217,
  11641500, 11642758, 11643015, 11644289, 11645837, 11647617, 11648901, 11649671, 11650693,
  11650947, 11654277, 11655822, 11656069, 11658113, 11658369, 11659159, 11660931, 11662250,
  11662724, 11663807, 11665793, 11669379, 11671956, 11674755, 11676041, 11680644, 11681924,
  11682717, 11683725, 11684225, 11688096, 11688849, 11691172, 11692164, 11692712, 11694977,
  11696898, 11698305, 11701894, 11704211, 11705225, 11707265, 11708547, 11711105, 11712141,
  11712903, 11714953, 11715713, 11717249, 11719044, 11719559, 11720324, 11721089, 11725723,
  11726979, 11727489, 11729039, 11730335, 11731085, 11732355, 11734659, 11735176, 11737232,
  11737501, 11738370, 11739790, 11740293, 11740930, 11741825, 11743626, 11744385, 11744897,
  11745669, 11745924, 11748793, 11750529, 11751297, 11752065, 11753345, 11754401, 11754884,
  11755649, 11757196, 11762564
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked50 :
    records50.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask50 : ℕ := remainderMask (records50.map recordRemainder) ||| mask49
private theorem valid50 : validMask mask50 :=
  validMask_union (checkedBlock_sound exactProduct checked50) valid49

private def records51 : List ℕ := [
  11764118, 11764611, 11764893, 11768193, 11768705, 11771278, 11774084, 11775617, 11777153,
  11778954, 11781004, 11781378, 11783301, 11784079, 11784842, 11787651, 11788940, 11794053,
  11796390, 11800193, 11800964, 11801346, 11804289, 11806597, 11808129, 11808644, 11810433,
  11812484, 11812995, 11813262, 11815044, 11815557, 11816835, 11818144, 11819907, 11820417,
  11821697, 11823233, 11827073, 11829633, 11831169, 11833261, 11833731, 11834753, 11838339,
  11840180, 11847297, 11851665, 11853444, 11853958, 11854467, 11854724, 11859335, 11862663,
  11863941, 11865473, 11873538, 11878037, 11883954, 11884419, 11886209, 11886465, 11890305,
  11892369, 11892867, 11893124, 11895684, 11900044, 11902337, 11903903, 11905680, 11907980,
  11913094, 11915393, 11916417, 11916675, 11917185, 11917960, 11920266, 11925413, 11926913,
  11927937, 11929473, 11930776, 11931016, 11932310, 11934593, 11938697, 11940737, 11940997,
  11946113, 11947137, 11947660, 11947962, 11948732, 11949444, 11950467, 11952257, 11954067,
  11957916, 11963017, 11965059, 11966849, 11967105, 11969794, 11976324, 11976579, 11976837,
  11978115, 11986310, 11988099, 11988374, 11989381, 11989635, 11990687, 11992201, 11993729,
  11993985, 11995524, 11997065, 11998593, 11998851, 11999364, 12002190, 12003459, 12003717,
  12006531, 12007553, 12009857, 12013216, 12014724, 12020102, 12021891, 12022145, 12026499,
  12027524, 12028289, 12028550, 12032897, 12033153, 12033924, 12036354, 12037542, 12039297,
  12040606, 12042113, 12050828, 12052611, 12054915, 12055433, 12059015, 12061313, 12063639,
  12065409, 12069764, 12073089, 12075905, 12082054, 12087171, 12089995, 12093597, 12093825,
  12095364, 12095889, 12098444, 12100995, 12102794, 12103553, 12104582, 12106625, 12108417,
  12109185, 12110465, 12112809, 12114051, 12115073, 12121478, 12121731, 12126640, 12129157,
  12130458, 12134288, 12135809, 12136593, 12137091, 12144535, 12144771, 12145077, 12149506,
  12149638, 12149898, 12150915
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked51 :
    records51.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask51 : ℕ := remainderMask (records51.map recordRemainder) ||| mask50
private theorem valid51 : validMask mask51 :=
  validMask_union (checkedBlock_sound exactProduct checked51) valid50

private def records52 : List ℕ := [
  12151186, 12151971, 12153219, 12153729, 12156291, 12160131, 12160644, 12162689, 12164997,
  12165378, 12167305, 12167811, 12169089, 12170625, 12171905, 12174209, 12174514, 12179844,
  12180367, 12180867, 12181635, 12182657, 12182917, 12183171, 12183298, 12184193, 12185346,
  12188033, 12189825, 12190369, 12192644, 12194177, 12194945, 12197253, 12199596, 12200067,
  12202119, 12203668, 12204164, 12205958, 12207233, 12210946, 12211844, 12215173, 12215554,
  12215684, 12216449, 12217484, 12217731, 12218001, 12221120, 12221825, 12224399, 12229509,
  12230273, 12234118, 12237444, 12239489, 12244923, 12245899, 12246147, 12247810, 12248198,
  12248964, 12249729, 12252291, 12253569, 12254337, 12255124, 12255617, 12260484, 12264833,
  12266387, 12268933, 12270989, 12271233, 12271745, 12272386, 12272517, 12275458, 12275595,
  12275844, 12276358, 12277377, 12278145, 12278913, 12280461, 12283269, 12284547, 12287880,
  12291459, 12294021, 12294785, 12295044, 12296324, 12296584, 12297098, 12299139, 12300936,
  12306690, 12307844, 12310659, 12310913, 12312195, 12313992, 12314499, 12317571, 12317825,
  12319875, 12320139, 12321665, 12325505, 12328194, 12330369, 12332931, 12333185, 12333699,
  12333992, 12334724, 12335494, 12337823, 12338062, 12339329, 12339620, 12341633, 12342147,
  12342915, 12344964, 12350864, 12354745, 12357001, 12361146, 12362369, 12363393, 12363909,
  12364164, 12364683, 12367249, 12368789, 12371077, 12371593, 12372609, 12373889, 12374204,
  12376204, 12377217, 12377985, 12378778, 12381569, 12384140, 12384387, 12386691, 12388227,
  12389634, 12390789, 12392194, 12393089, 12393857, 12394125, 12397194, 12398471, 12402305,
  12405641, 12406172, 12410753, 12411138, 12411267, 12412545, 12413069, 12413571, 12422914,
  12423555, 12425345, 12426884, 12427144, 12427671, 12429699, 12430213, 12432771, 12433797,
  12434564, 12436097, 12445318, 12447628, 12450736, 12451481, 12453051, 12456074, 12456324,
  12458115, 12459398, 12459969
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked52 :
    records52.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask52 : ℕ := remainderMask (records52.map recordRemainder) ||| mask51
private theorem valid52 : validMask mask52 :=
  validMask_union (checkedBlock_sound exactProduct checked52) valid51

private def records53 : List ℕ := [
  12461314, 12464513, 12466053, 12466817, 12467331, 12476043, 12482463, 12483720, 12483973,
  12484484, 12485276, 12492424, 12492675, 12494211, 12494465, 12497049, 12500627, 12500896,
  12513411, 12514437, 12517764, 12519312, 12520194, 12525444, 12525953, 12528513, 12532105,
  12534657, 12545924, 12549764, 12551811, 12552893, 12554115, 12562305, 12566153, 12568484,
  12570497, 12582017, 12582273, 12583044, 12584577, 12587139, 12587663, 12588934, 12594051,
  12594323, 12595077, 12595587, 12596609, 12599224, 12599977, 12601985, 12603014, 12607364,
  12607875, 12610179, 12612784, 12613764, 12616065, 12616581, 12618373, 12618884, 12619201,
  12621957, 12624257, 12625284, 12628358, 12631174, 12631431, 12633753, 12635009, 12635777,
  12640131, 12642238, 12642945, 12643713, 12650378, 12651930, 12653826, 12655233, 12672644,
  12678285, 12680324, 12686469, 12687233, 12690819, 12701076, 12703875, 12705672, 12709516,
  12713730, 12717206, 12718338, 12728193, 12728764, 12729734, 12733827, 12734337, 12760193,
  12767879, 12771743
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked53 :
    records53.all (checkRecord primeProduct factors) = true := by
  decide +kernel
private def mask53 : ℕ := remainderMask (records53.map recordRemainder) ||| mask52
private theorem valid53 : validMask mask53 :=
  validMask_union (checkedBlock_sound exactProduct checked53) valid52

private def mask : ℕ := 0x8000000200000000000000200000000000000000000000000000000000000000000000000880000000808800000000000000000040200000040000000200000008002000008000000000000000000080000008200000000000200020000000000200000000000000000000000000000000020040008008000000000000820800080000000208020000a00000800000808000200000a20008800020200002000088000000020200020800008088280000000008022000020020a00000000000000000000008000800020000000800000000000000080202000200000008000000000000000000000800008000000800008800000000040800800000202000000000000000000000000a000000200002800a0000000000000208a00800000000000200000000000000002208008000004008802000a00000200208000008000200000000000000000200208080000880008a002000840000000000000000022200c8000000008800000200000008020000028204008040080080002800008000020820200028020220000800800008a20200800000008000200000008000000000020002088000a00a0000820a28000080004000020000000800a00028000008800200a000008040000000000200080008a00a0800008000000800000200800002002082022c00000c2280008000080080000000200000000088208020000208240028080000000002000200000080000002080000000008000082000002a020c800000204000000200800220020002200008000208008000220008000040206a0208880000000002800020080080220004800020002200000008000088020a02c00000000a800000000000002208008000000200800008000000002800000000000202008000200820008000808200080000800008800a0000002000008000000000800000000000800002000000800000002000800020000800000088000200080000000000000000800802000804000082800000002820200000000a00080000000002002000000800020200000a008000022800800800a0020020280a0008000000000000000802a0000000000004000028002000200000000020000000800200080820a20200000000028000800000008000200a008008080080000000008000208a020000800000000080002000800800020000000080000a200020000000a0008800000000002000000004000000000000000800802000000800000000a22000800000002000000000000020008000000808800080080000800000020020088002008022000a200020008800800020000048200000008000200000000020080000208200048000800200200200000800008800000288008000000000200208808020820008000028220800204220040a00022000080208020022008000000008208800200208000820200002008000808000200000020040008000220200008200000008808200800000000802000008000080000008000808802000828000a002000000a02080200080080280280800020080002200a0008048220000002000008002200000000000080a0080000024a80080020800800020000020000202008800080088000820000020000802880820002000020880a200080888202208a20000000008200008008000a0880a000a2000020000000820028000820022808020820802020002424880a000200220020a00000000208800000008008208820200000288800000000808000000808008220000048820020800000800000000000200020808000008820020008202200220000088020008220008000800002000288000200820220808000048020000000000000820008000200000000028020208208000020208008000028000800000808000000004a08008a00008000800800280a0008000a200208000000a00228000028022002828800008200a000000802288000008200080282000008000000200200000208200a0008a2000a020000820200208000020800882000808000a2000880a02000000082020000a00828000222000000000084800a2402a000002000020800082028000002000000800000200000800800000080000020008000008002802200022802a0200a000000802800028002a000000080802000000000820000000208088000000808208200080020200002808000008800200000000088000000080200000200000000000020000a0080a800208000000280000a0400000800020000020200808822820000022820000002020080002a200000a28028200008000000a00020080808000000220a04000000800000000800208040000000000008800202000202800200000000208008000000a00000208028000080800002820800a00000000002088000200020002000800800200008000000800202000000808002008008000000002008808a08208a0000802008080020002020000828000c80800880802082022002800828820080000020000002020a028802000000004a2820800800a2000020000000a080a808228800004008800008228008000a080042202202000408002080080420408002882040002000082a00080400200002202002008088080080000a0008048000008a008280a820800080020000020822020000000000000200800000000000820006204402080000080002208820000a8080a0200008200800008008008000800000020002002800008220a0000802000000820024000200082000080200088000802080000a088a048088080080000800080002202800080a000000802820820000000000000020000a80800080000820a0282080a0000000022020200282028a00802020200008000a0800800808800002a0a0800800000220000000000800880880022200a00004200a00008000000000280800028008208000000220a00088002800000200000000004800000000200000028800008002200800080008000002200000000200000000008000000022000082800000028000200088800008000040000000000000200000208000000808080000020000000000020022008208000820000820000220000000828020200000200008a00200000000000008000000000008000020200220800002000004200000208028822000208040820000200008000000a20a0000800802080000800200802000084800000800000008a008000008002820828000000020808a0088020c204820002000200200000800020280000008a2002000028002a800000800008800208802000280000808828028000000000000000a000000620400200a2800008020208000208002888000200000000020000020220220880020088008020008000260020040220884800220208808208220800000040000002040002228280280800a280220002a4002008080220200280028000000048802808080020280202200808208020200008008800800200848000008280808248220000004200000002200a00008020a08000080000808200008200a80200822200000808000222020800a8c00080002820080882a0080002002028000020000800028000200080082000080000880000040208000200400088200a0028028080008020020080000000000000820a0800a008020020280020008280200200008200220a000880000200088000000220080882002008000a000024000800808420002080000000a020882006020000000040000000028800008008208004008080228000080020228000000008004200000000000220a00200008080200228080a00800000800000220802200088a0800002080000400800a00000002008000080020808004000000800000800000008000020000000000802000000000800002008000002000880800200802a02200080800000000822808000002880008000080804200000008022082802000020080800800000002000880a008808280028000000208000000002200020000880800200080a00000008020000008008800020000000800008800228208000820000208200800020008820800000822a080a802802000000802000000000a000008020a00020228200200020208020a2028000280880002022080000a028000200000208008208200888042000020800000000808000000800040880028000000202000004000028808000200800804008208028800a00002800a088000a0202000008000000008008808200060800080000822a00000a00080000a22020028000000000208028088200200000008080080820a0022820008000020802020020000800800a2800008080000402208a000002a00000000082080800a8a8028200000008808020008808020220a00a08a28800008020a00a00028008000820020080a0000820020004000828080820026802000020aa00024000008080008000008880000200820a20000880000a28080002808a0a80008c000200028220000020000000008028800a00a00800800028008000008000280008040008820002808a20000000008200a00000008000042000220000a0000800082e208800800000040020000200200008000200200000000008200220028008000000000268800808802a0082024000008000480802a0008000000280000a8a00200028200800020208040800000000000800020020000808020200008008202a0080a8080208200222200200002008000002a8820000000000000008080020020000802000000000000888800200008008080a8a0000200800028008020000a0802a00028280000008880800028020028280000000008000808808220028000000000a2000002080800000020000002000804002020008002880800802a8800202200000000002080088200080a0240008080000a04800000024a02002a002040088808002002a0000020880808800200080002200008008000a02200820824a0020802800820000000880020002080000a200028800002a0000080800020000000802000000000004200800080088802202202428002000800022c0088022000002a802000080002028800080080002002000028020002000880000880000082888000802800a020000002220004200020220820000aa000000800000a008020800800208020020048000008280800260800002200800020008080208a02200000000080000208208020824200080808000008a02200800000000200802200020808800800a02200000800008200808000a00002008000000a2020000202000000a228020208288000000800062800000800000020008220200008020000808200200080000a00002000080000000208a0a800008280008020004000080a20a2200000820000800a008800800800008080000000200808008008a20800800208288200800808820020088200200028028000828220a0000020a2002000208000000002082080000002880200280200062288008a8000220200208a80000208080048000800000a04008800200a0020000002020020a000a0000200020082c00800200420820000002000002002802802020008020a00020000020000000282c000202a08020828028044000008040220000808008808008200280000000200020028000000208080820800020008a0000000024000800400822008000000080a840008000a00a0002a80000080022000082000004000a000000228a20000000000028280a08800000020000802a00008004000888020000800a200000080000080000a0808800008800a00200222220088200028000008080804208008000000208000000808082000800020000a8002820a000208200a200000202a000a00a228800008000848a00020000002000a2880020022000080800000000000000802080000828800000800080880022002000008020820008880020000080200000000282080008a820008800000a00008000800002000000000008a20008000a888400000082202000200008002880200002000002000002002000080000000080008282000a88000008880200002880080088002008000082080800088002008020002000a200000008080080000a0002282000000000200000280202208000a8020208068000028882800000200020820a0882000002882000002000802002000800020a00800020280808808820080004000a02c008828000020000020022800084000020a00a00000080280a08040a0000082000000a00008020000880000020000000a00000080000400800808002002020080802022008080a800000208808000020200280000a20000020220000008000000800a0004200808080020028002082880800002202000020002000800000022020c000008220080002a00000800020000a08200080000000008a2a800020800200220028208800ac8008208000208800008a0008000400a200040000220200000200000a0000000882002802400000800000002808a0208008000000240080200200a2200008220200000042000000000000a088200020200000020200400000208208280000080000000280000202000082000200000002080008082080000008200000002a080000804082004800800082002000000084002c204000000008028028000082200208000000200002000080000000808000000a00a00200800000200a08248a08020000002000a0a008280080208008000800880008000020848002020000800080008000008028000000828008280000802a00800208008000800a082000000a0000000000000200000000024020040200000008200208002a080008c0a00820a6002000000200000020002080800a200200a80002000800000000008020a08000000020000008028a00002000000008000208000000800002048028808208002800028028a00000000002800008000080040000080028000008260000200000000a208200008a00000088000080020000a8208200008800000a00000020000028000280a0020088020800080080800008080800000a000200062208000022008808000000a20820000200008020080000a28000008800020204000088200000028000020a2820020002802820402000c200000080a00000020008280200200a0080a22080820000008020800aa0004000000000020a200000824800800002208080000008000000088200008000000008880002800000000000000202000228a020008088220000000200088080200008008000000000808008000220202000080280a0008a00040a000080000402080000022008080200200000002200080008002282080008080282080000000020a82080000048002080080000208200800040200002008008080202000080000200000082280808202080802002282008020000080008000002000000082082800c0800000000a20208000000020088200000000000000828a00840024200000a00220000880008000800008000000020020020800080008802008028008008820020208000000020008028804200020800880a00808028200000200800008028208a880020008000040002008020000a0800828000008002000200802220000800000800200020200040000000200020000208808000000220a28a0000000022a0200000200000080280008a8200000008020808a2000222820c0000408080000200c02208000280202088008208000a0000a00a22000000a00a08028000020200800000020020000004a00028a08000a02000040028080008200000008800280040040228080002000000008200802220000000000888000020080022a20248068208aa008084080000800220020800000020000884028020080008000000c020008a0800204000880200220888200002800082000820c020000020020880020000000ac0000228000a608c00002200082000000000008088080080202000800002882802020000080022a000800020882800400000020228000880228880880c0000020000082c820002000020a00800000802800000000000020080004000400800000000000420000082802400080820080020000002828000002000000020000000002028000820800002822022000208822080000080000a000240200228000000800008802008004a00800020000808000a00a00822020000288a00020008228000008020000000000000002000004040800200a00000008040000088002a0000820020080400080200820800002000000000004020802002802008000282000088020000800002a0000028080080a0000088000008880a00200800800808000002000808800008800200000200000000000000002808822008000000808040a02002228200802820000008200008a2000000820020082000002000800004080800008c208002000000800020008028020088008208800000008a0020280808000000088a020000a08002800800000000080802800802028000040820208000200828008000880000200020000008220008000a000008000a880080200800400802000802000080020280080822808000a204208200208a08020820200002000040028000220042800020220200a0000020080800000002800000000080a80020022200000820000000020002802000000000420080802008080000880200000c002020000008800808040208000220202800000000280000800000000000280008008228008a000200000000a0040000080880a4080880000000020200080080000888022002800088002200c000000a00000028000080028200000228208000200000008808000000200808008808020a0000000020000000000800820020020a2200480202800a8000004820208200000200080020000820208000020002002000020000800048a000000008200000000002000282000080202000002202002888008000000000002288428000080800040200000200282088088000202002000082008a0220800000840068808000208020002028820808808000080000208a00020000a000000080088200000e0a00000084200a08800002000200008a0004000000002ca08808a8820020880000008804002804080000000822a0200200000400c002002a080040820808a0882880000c0002008000200202020082200002028000a02080088000000a8020000200000022000804800800080000000200022084020008280000220200006000000880a20020a082288008000000000208480800000200008000080880220008080080208000280000002200020280200008840000000800002200008008402a82e0800200080020800220a00000000028208000000028000000008220224020000000028080a20824000200000808200800880000000800028a00208800200008008028080000200200228020008000020220008080a2800208080000020802800800020aa000a0a20022000802204000800220008000000000020000000008002200008220a8000800000000000002020880200402800080000000800000a000000008200000a84200820200000008000020080000200000000220020000800000020020008a00800200002a02a08020020220000008000000000200a0200002004c002800000200200008000008020208000000008808004800800002008000208200008000200808048800220220800200048200800200028028000200a000000082000a0000800000a28200820008204088008a08022000008088808000808208000808220008800000000820000000820a28820a0820080000a80000008080000000800800800a000020048028200082020a00200008800000000208800a22000008028a00a22200080220a00808a002200000002000008000080280002000200000028800000008288080000000800000280000002000a00002202400040002800208600080280a0000002000020000000848820000000a0a800820020200202802080208200000a00800000028800000860a00008000000000020a04080020020080000000800800208000008248000000a00020000820a2000000082802c02800000a00a000200800800002208000000208820008228000048220084000220800008220220000008000002008200880000a28200200208008004280002000000800008000a88008020a008028800002408882028000000880080008008008080002202000000200200a0002028022200080000000228084200a00808028000044000008020000080048208008008a20228020000008080000008220008220820000a00888000028020808000800a00000000000808a0820028822480000000082a008200000828880220000002020a00220000000000002208002000a00028000a000000000080a0004008008008008808800220020020000080208840208000804020022080048a08820000000000800202020000002000000800208204200000828800040020020080000008a8420002200020002000000020000080080000020000422000800000088002082804000802008200a80002800080800822a00020080000080a000a00040200088028028800002002084002200000002000a80200008808a00000000200020008080000800004000040000002008200208000800020000200800828200000200000a000280808200200000000080200000208e80202800000002280a880000082802020004a00000800800088084a200000a202208000002000200a20080000002000000008088080a00000808000000280800000000000000000008000200a0020208842000a00020008a00200800280000808200080202008808800200008808a000802002a08000080880080028000000020200002000002280008000028020200000000002088202080002008400a0024000088008000000020200042000000088020028028020000208000a2880000020824a0000a8040000028200828200a000000000a800000024a800200820000a2802020020008800808802800002000000080008800020000020800400800008000000000400020800000a0000000002000048282200e0800200a0000802802000000080800000022880a00002082020020002202802000000200002880020000000a800008000808a00862008002802820800020000802800000800220200200024000004008800008200000048002000a0002a80000002800802020000000a808800880200000008200a20048a20004220800028808020280248200068888808000200800200000000020008a00000000800000000800a04008000008a00002808800208a0080002000088002200000a00020000800000000002820082280a000aa000002800080822000000080022a000880820a000000088080002280000000e2000a080400080200482000c8080002800800a00220004002008060000220024008000020060804002820008000220000a602000802040208008000200000080002282020208080200208000a80000080000080440000082a00000000282000008a0022808008000200888000200008800000008060024200800808008008048000000000020000000040000000080000800000000208200200022800a2000020020022080004000080000800200000822002000022e000008008880008008028080202000800000000020000008000000220220000880000000800a20800000000000008020204080000a4002002000c000820208000002a02200000000000200802200020202a00020008008008800840808020a80040800200200200000200020000200800000020008800028a08000a2820022800000000080400800020000080000204002882020000000022a080200000200000828080000028000000008808000008020202000208008220a0020000022000000000880200888800006800080000008080000082000000000880802002008880800802200c00020802a040000000208a0020002880004020820c0000200080280282a0220000200002020202200200028000028800800008200008208800008220080828a00020800808008220ac000002002082080020002080000082882800000a00002000800000000800002008080a000008000000a48a00000008200080008000208040800020800000000802002020004202800028808000000200228028200280288000000080000000200808028820000200880a28000008a20a0000080020000880802020080000008000800000c008a0008000024002000a000000000000020008008200200000808a0080006a808000a0000000002802000000222802002000880086024000080000000000a000080800000048000002800000a00280002820000000000a0c002800000000220240200000008000a200082202088080008202000000000000008282808008082208002042002000000880800202080000002202020000000200200008000020200a8828200008008084000200000022008800000000808020028808040024000800000020080a0000802420800800000020000000808008004200000082000080820200000880000024000800082000000000020000800000a020008200800040000220000a02000880020000000220000808020a2c8000400088228000080a82082a0000800008800020000000808008080802000028008a0800280000820000028000800a0080020000280a822824000aa02020208000220208002008800a24000000020000804008004088800a208208008080a0800000002008aa0000000208008020280802008000a40020000080208008880802028008028804020004008000000008020000080a082020000008002008020002080002020002280200880400080a0020200000a00008800a00002848808200000000802008000020800020020800000000200000028800a020288282000208c080004000800822800002800400080000000820000a200008020000000200020020a20000000002208200008200000008200202220000808800220a80a200008082028008282080000088040000200082000022088080002000200020200808022008002200088800080008200080200080000280000800002208220200000200080000a000200804002000008022002022002080800020200802000200000000008002820206880000000000000088000000000084200008008000c208000000880008200800a00000000802808800000208000000200a002a000002820002c008200200080000a20028800200208020022000080200208002000008000002800088008200000000208000020800200002200a20800208808020008200800000200002880a0000080008004000008a000000002220000a00820000808800288000a0a80802200800002a2000080a0028028008822088020000000048a00000200a20008000208200020020000880208000800020028000200808020202880020000200080060208888820220002820000088800820a00800020a0000880020020402000200a0002a02288a8248040000000a00008000008a8000c200020200220008008820220022820000048000800080800080a00200080002000820a00000828020000200080020020208000800842022000a00202228008200280a00000800200220808820000008020808808080200800208208020008020028000200080040a020080220040000080002088080200080020200a002804000082000008000a002200800800800802000000002208248800028020008802080000228000028000000020a0000800c0008002002002082002600000000080000c800822000a0002002002080080a020080880800a000808202808000008800a000000288800000800008082040ca822008800a00000000000000028808008008000200002800000088020880220000808220000000000000020800200a08a0080080000002800000820000800000a00808020c8080000208000082028200880000080000002a8000208028020000004008008a00020000200842020220000008800800020000000800280208200200200000088800000000208020080800822200000a20000800800020080000040a0820808000082802000000000006000002800800020000020000880a20a02000824000020820820822800a20004400002002200080800000800000800000c220208220020200a00800800000020008000028800808800a20000880800000a0200020820820008002082820000800a008020208800202000028020802000000208800008220008248008a000a02000082a0200000800840208000000000880200820800a0002880080008080002008002a020a00068020000000800000a00020800000020a28002200800080a00800040220028020008a00040828020008a068080082000008420000a8820200200200002288060a0000000000022820084a02002022e00020020a0a0a80000000000208820006020020000800800008028000200020800008228000800220828000a00000202a000008008480002088000002000008a00282208000200080a00a2008028020200000000800a08200a2020020820a028042208200000000004228a00020000a0880000000a00c008000028a04208000802020020000a00020800208204004800200800820828208220000008024008008222808020200008008000820000020000088000a2000a000080022820a00800008a000880280282282200c0000800228222000000000008020800208000200002200008020200000044800822200080080000008008000228008008208248000200808820220008000a0000000080880002000000080080080a200a88a002008080000288a002200a200000020000080000008808208828200020020002a480000042280080000200082a0800020020000000002200000088800200000800004a28a0008880086880080880808020820880008000080882000a0002000008000280000880020008200400000a08000200200280200a8000022020200800000000020200a008080402a0800280000028200000000008080000240020a02080020a02008008800808200808000800020020a0024000008c000a0800000008028020080800a000a80a22000800020000008a000000008820080080082000802202080200a020208002000080800006000088602800020a200000a0000020802020002002002a200200000a20800802000000002a08a08002808a00208000a08020000008a00020080000800828020000800a02000020000080a202000880082080080282280000a0208028202000000202800080000220800000000220008208808000000200000a002280a020080020000082008a00080800800800080800a00008082a000020000208aa0002808828000080020200028200208820800220080020242208080200200000000008a0c2002002200002002020048088002002280220400a00a0a202240400002002048002002000200002002000000208220802008008000a00000000a002000800022a80882000a2a0000022000040208000882000000800020000200000800a0800008000a22c8000000000002002280088a0800280000000020022020000080820260202202020000a00020a2802800c800a0080828080080800002002800884088800280a020020000a008a02080202000200a080882080880280aa00820800048aa8000000840008228a2822020886020808008000400000200080000a000200288020840062200000820022808008000208808a200082880202600020482a0800a208200000000042000028a8028800088220008208028202008200200a20200000080000020aa0000000008880a08a082202200000222020008802040282200060080200028000008000000402088000a0220000028020a08800028a00802000a00800a008000a000008000200aa28026208020020820a00000800000020a00828220200080060028208808200a2000a0000802a8808a000080000a8020808220000a0008002000200088022200084882c2a0840008200008000a80000020000000022080028204080080022000828000a2028882880c228220000a020000280000000080800200a0a4222824880022080800080a0280000408208a00000a8028a2280088c2280802088082280a0a0020800a828a00a82802a8002820020000220020028802880882002800008280020828802020022220802828080a80800a200020a08800028020200080000000028080a00820a00a28080208008028000000808808a2a2a0088a02808a20028800022800828a2c22020422a008820200a0480802820880008a822a00028800a00020028200aa8020000008008000208002220a00a20a808282020a80a0208820208208820008220028028820000060000828804a00228822a002a8a02a0800022ca00a08208060820a04a22800a04208a8022882084022080a808a4a828a28026200208822000280a00022000828a28820a2082a22884280a8008008200882c8022000000800a08820000820004000000228800208a62028888200048828a008000202008020200aa2000208022000a828000022082282a208020820208a2002020808800082828000a800822200008000204208088020040800a0008000022082000a000028808200808820208a200a020a0280a0020808002008808084a02800868800028208a208000080008040280002282aaa00200020020828a8082020880800082000a020880a02002a00a080048a8822200088808000aa0828020028a0a202028208008a20a0a82a0042a8a2802800880a0088a0208220000a2080828a80202802ca2a280808000aa020020a820848800a288a0000280008060808a0882aa2880c00a020202a2002000800004080882080400aa08288000020a082a2020aa000aa22808020a26808820206208828202008028200a20240808208804220a8820aa2022800804c0088a0220204008a080a0820a2020002280a228022a20a08822008868a0200aaa80242208a8000828204220220a0882a220240ac8028a2c820020a2080a82202020880282882a02808888a208820080828a0026822ca20a22202a28228a28aa0a28a080848a8a08a8c248a28284a2a828a400a6204a60a82a2a828a2020a20c82002a020880820a28aa6a28a2c82a20a2282a8040aa8a288222a880aa0422826ca202a088aa68aa8aa8a20aa8a2a82a82824282ea08aae008ae8a6ea2a8acaa8a2aaa8a28a6eaa8aaea2eaaefe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mask_eq : mask = mask53 := by decide +kernel

private theorem maskValid : validMask mask := by
  rw [mask_eq]
  exact valid53

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem onceCovers :
    (cover mask roots).1 &&& required = required := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem twiceCovers :
    ((cover mask roots).2 ||| remainderMask exceptions) &&& required = required := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a276830_R1.H1 :=
  bound_from_certificate maskValid rootsPrime (by decide) onceCovers twiceCovers

