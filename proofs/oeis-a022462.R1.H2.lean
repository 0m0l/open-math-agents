import OMAReductions.R_oeis_a022462_R1

/-!
# Gap product bound for consecutive primes below 396738

Proves `OMA.R_oeis_a022462_R1.H2`: for all `k ≠ 2, 7` with `Nat.nth Nat.Prime k < 396738`,
`(q - p) * (r - q) < q`, where `p, q, r` are the `k`-th, `(k+1)`-th, `(k+2)`-th primes.

Credit: @jwr404.
-/

open OMA.R_oeis_a022462_R1

private def smallPrimes33 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private def divPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]

private def fastIsPrime (n : ℕ) : Bool :=
  2 ≤ n && divPrimes.all fun d => decide (n < d * d) || decide (n % d ≠ 0)

private def chainHead : ℕ := 127

private def chainTail : List ℕ := [
  137, 139, 149, 157, 167, 179, 191, 199, 211, 223, 233, 241, 251, 263, 277,
  293, 307, 317, 331, 349, 367, 383, 401, 421, 439, 457, 467, 487, 509, 523,
  541, 563, 577, 601, 619, 643, 661, 683, 709, 733, 757, 773, 797, 823, 839,
  863, 887, 911, 941, 971, 997, 1021, 1051, 1069, 1097, 1129, 1153, 1181, 1213, 1237,
  1259, 1291, 1321, 1327, 1361, 1381, 1409, 1439, 1471, 1499, 1531, 1567, 1601, 1637, 1669,
  1709, 1747, 1787, 1823, 1861, 1901, 1933, 1973, 2017, 2053, 2089, 2131, 2161, 2207, 2251,
  2297, 2341, 2389, 2437, 2477, 2521, 2557, 2593, 2633, 2683, 2731, 2777, 2819, 2861, 2909,
  2957, 3011, 3061, 3109, 3163, 3217, 3271, 3323, 3373, 3413, 3469, 3527, 3583, 3637, 3697,
  3739, 3797, 3853, 3911, 3967, 4027, 4079, 4139, 4201, 4261, 4297, 4357, 4423, 4483, 4549,
  4603, 4663, 4729, 4793, 4861, 4919, 4987, 5051, 5119, 5189, 5261, 5333, 5399, 5471, 5531,
  5591, 5659, 5717, 5791, 5867, 5939, 6011, 6079, 6151, 6229, 6301, 6379, 6451, 6529, 6607,
  6679, 6737, 6803, 6883, 6961, 7043, 7121, 7193, 7253, 7333, 7417, 7499, 7583, 7669, 7753,
  7841, 7927, 8011, 8093, 8179, 8269, 8353, 8443, 8527, 8609, 8699, 8783, 8867, 8951, 9043,
  9137, 9227, 9323, 9419, 9511, 9601, 9697, 9791, 9887, 9973, 10069, 10169, 10267, 10357, 10457,
  10559, 10657, 10753, 10853, 10957, 11059, 11161, 11261, 11353, 11447, 11551, 11657, 11743, 11839, 11941,
  12049, 12157, 12263, 12373, 12479, 12589, 12697, 12809, 12919, 13009, 13121, 13229, 13339, 13451, 13553,
  13669, 13781, 13883, 13999, 14107, 14221, 14327, 14437, 14557, 14669, 14783, 14897, 15017, 15139, 15259,
  15377, 15497, 15619, 15739, 15859, 15973, 16097, 16223, 16349, 16453, 16573, 16699, 16823, 16943, 17053,
  17183, 17299, 17419, 17539, 17669, 17791, 17923, 18049, 18181, 18313, 18443, 18553, 18679, 18803, 18919,
  19051, 19183, 19319, 19457, 19583, 19717, 19853, 19993, 20129, 20269, 20411, 20551, 20693, 20809, 20947,
  21089, 21227, 21347, 21493, 21617, 21757, 21893, 22039, 22171, 22307, 22453, 22573, 22721, 22871, 23021,
  23167, 23311, 23459, 23609, 23761, 23911, 24061, 24203, 24337, 24481, 24631, 24781, 24923, 25073, 25229,
  25373, 25523, 25679, 25819, 25969, 26119, 26267, 26423, 26573, 26731, 26893, 27043, 27197, 27361, 27509,
  27673, 27827, 27983, 28123, 28289, 28447, 28607, 28771, 28933, 29101, 29269, 29437, 29599, 29761, 29927,
  30097, 30269, 30431, 30593, 30763, 30937, 31091, 31267, 31397, 31573, 31741, 31907, 32083, 32261, 32429,
  32609, 32789, 32969, 33149, 33331, 33503, 33679, 33857, 34039, 34217, 34381, 34549, 34729, 34913, 35099,
  35281, 35461, 35617, 35803, 35983, 36161, 36343, 36529, 36713, 36901, 37087, 37277, 37463, 37649, 37831,
  38011, 38201, 38393, 38569, 38749, 38933, 39119, 39313, 39511, 39709, 39901, 40099, 40289, 40487, 40639,
  40829, 41023, 41221, 41413, 41611, 41813, 42017, 42221, 42409, 42611, 42797, 43003, 43207, 43411, 43613,
  43801, 43997, 44203, 44389, 44587, 44797, 45007, 45197, 45403, 45613, 45823, 46027, 46237, 46451, 46663,
  46877, 47093, 47309, 47521, 47737, 47951, 48163, 48371, 48589, 48809, 49019, 49223, 49433, 49639, 49853,
  50069, 50291, 50513, 50723, 50929, 51151, 51361, 51581, 51803, 52027, 52253, 52457, 52673, 52901, 53129,
  53359, 53569, 53791, 54013, 54217, 54449, 54679, 54907, 55127, 55351, 55579, 55813, 56041, 56269, 56503,
  56737, 56963, 57193, 57427, 57653, 57881, 58111, 58337, 58573, 58789, 59029, 59263, 59497, 59729, 59971,
  60209, 60449, 60689, 60923, 61169, 61409, 61651, 61879, 62119, 62351, 62597, 62827, 63073, 63317, 63559,
  63809, 64037, 64283, 64513, 64763, 65011, 65257, 65497, 65731, 65983, 66239, 66491, 66739, 66977, 67231,
  67489, 67741, 67993, 68239, 68491, 68749, 69011, 69263, 69499, 69761, 70019, 70271, 70529, 70793, 71059,
  71317, 71569, 71821, 72077, 72341, 72577, 72823, 73091, 73361, 73613, 73883, 74149, 74419, 74687, 74959,
  75227, 75479, 75743, 76003, 76261, 76537, 76801, 77069, 77339, 77617, 77893, 78167, 78439, 78713, 78989,
  79259, 79537, 79817, 80077, 80347, 80629, 80911, 81181, 81463, 81737, 82021, 82307, 82591, 82847, 83117,
  83401, 83689, 83969, 84247, 84533, 84811, 85093, 85381, 85669, 85933, 86209, 86501, 86783, 87071, 87359,
  87649, 87943, 88237, 88523, 88819, 89113, 89399, 89689, 89983, 90281, 90547, 90847, 91141, 91433, 91733,
  92033, 92333, 92627, 92927, 93229, 93529, 93827, 94121, 94427, 94727, 95027, 95327, 95633, 95929, 96233,
  96527, 96827, 97127, 97429, 97729, 98041, 98347, 98641, 98953, 99259, 99571, 99881, 100193, 100501, 100811,
  101119, 101429, 101747, 102061, 102367, 102679, 102983, 103291, 103591, 103903, 104207, 104527, 104849, 105167, 105491,
  105769, 106087, 106411, 106727, 107053, 107377, 107699, 108023, 108347, 108649, 108971, 109297, 109621, 109943, 110273,
  110603, 110933, 111263, 111593, 111919, 112253, 112583, 112913, 113233, 113567, 113903, 114229, 114553, 114889, 115223,
  115561, 115891, 116201, 116539, 116867, 117203, 117541, 117883, 118219, 118549, 118891, 119233, 119569, 119891, 120233,
  120577, 120919, 121259, 121607, 121951, 122299, 122611, 122957, 123307, 123653, 124001, 124351, 124703, 125053, 125399,
  125753, 126107, 126461, 126781, 127133, 127487, 127843, 128189, 128521, 128879, 129229, 129587, 129937, 130279, 130639,
  130987, 131321, 131671, 132019, 132371, 132721, 133073, 133417, 133781, 134129, 134489, 134851, 135211, 135571, 135937,
  136303, 136657, 136999, 137369, 137737, 138107, 138469, 138841, 139201, 139571, 139943, 140317, 140689, 141061, 141413,
  141773, 142123, 142469, 142841, 143197, 143573, 143947, 144323, 144701, 145069, 145441, 145819, 146197, 146563, 146941,
  147319, 147689, 148073, 148457, 148829, 149213, 149579, 149953, 150329, 150707, 151091, 151477, 151849, 152231, 152617,
  153001, 153379, 153763, 154153, 154543, 154933, 155317, 155707, 156089, 156467, 156841, 157231, 157627, 158017, 158407,
  158803, 159199, 159589, 159979, 160373, 160757, 161149, 161543, 161923, 162293, 162691, 163063, 163433, 163819, 164209,
  164599, 165001, 165397, 165799, 166189, 166571, 166979, 167381, 167779, 168151, 168559, 168943, 169343, 169753, 170141,
  170551, 170957, 171341, 171733, 172147, 172561, 172973, 173359, 173773, 174169, 174583, 174991, 175403, 175811, 176227,
  176641, 177043, 177433, 177841, 178261, 178681, 179099, 179519, 179939, 180361, 180779, 181201, 181619, 182041, 182467,
  182893, 183319, 183713, 184133, 184559, 184969, 185371, 185797, 186227, 186653, 187081, 187513, 187931, 188359, 188791,
  189223, 189653, 190063, 190471, 190901, 191299, 191717, 192149, 192587, 193013, 193451, 193883, 194323, 194749, 195163,
  195599, 196039, 196477, 196919, 197359, 197803, 198241, 198673, 199109, 199523, 199967, 200407, 200843, 201287, 201731,
  202129, 202577, 203023, 203461, 203911, 204361, 204803, 205253, 205703, 206153, 206603, 207041, 207491, 207941, 208393,
  208843, 209299, 209743, 210193, 210643, 211097, 211543, 211997, 212453, 212909, 213361, 213821, 214283, 214741, 215197,
  215659, 216119, 216577, 217033, 217489, 217937, 218401, 218857, 219313, 219767, 220217, 220681, 221101, 221567, 222029,
  222499, 222967, 223439, 223903, 224363, 224831, 225299, 225769, 226241, 226697, 227167, 227629, 228103, 228577, 229037,
  229507, 229981, 230453, 230933, 231409, 231877, 232357, 232823, 233297, 233777, 234259, 234743, 235211, 235679, 236153,
  236627, 237091, 237571, 238039, 238519, 238991, 239461, 239947, 240433, 240913, 241393, 241883, 242371, 242863, 243343,
  243829, 244313, 244787, 245279, 245771, 246251, 246739, 247229, 247717, 248203, 248701, 249199, 249677, 250169, 250643,
  251143, 251639, 252139, 252641, 253133, 253633, 254119, 254623, 255127, 255617, 256121, 256609, 257107, 257611, 258113,
  258617, 259123, 259631, 260137, 260647, 261127, 261637, 262147, 262657, 263167, 263677, 264179, 264659, 265169, 265621,
  266129, 266641, 267143, 267649, 268153, 268661, 269179, 269683, 270191, 270709, 271217, 271729, 272249, 272761, 273283,
  273803, 274301, 274817, 275339, 275837, 276359, 276883, 277373, 277897, 278413, 278917, 279443, 279967, 280487, 280997,
  281527, 282053, 282577, 283099, 283631, 284161, 284689, 285221, 285749, 286249, 286777, 287297, 287821, 288349, 288877,
  289397, 289897, 290429, 290963, 291491, 292027, 292561, 293099, 293639, 294179, 294703, 295237, 295777, 296299, 296843,
  297377, 297911, 298451, 298993, 299539, 300073, 300593, 301141, 301681, 302227, 302767, 303313, 303859, 304393, 304943,
  305489, 306041, 306589, 307129, 307669, 308219, 308773, 309317, 309857, 310397, 310949, 311473, 312031, 312589, 313147,
  313699, 314257, 314813, 315373, 315907, 316469, 317029, 317591, 318137, 318701, 319259, 319819, 320377, 320941, 321469,
  322013, 322573, 323137, 323699, 324251, 324811, 325379, 325943, 326503, 327071, 327629, 328177, 328721, 329293, 329863,
  330433, 330997, 331553, 332117, 332687, 333253, 333821, 334393, 334963, 335539, 336113, 336689, 337261, 337837, 338413,
  338993, 339557, 340129, 340709, 341287, 341863, 342421, 342989, 343561, 344117, 344693, 345271, 345853, 346441, 347003,
  347591, 348163, 348739, 349313, 349903, 350459, 351047, 351599, 352181, 352771, 353359, 353939, 354533, 355127, 355721,
  356311, 356893, 357473, 358069, 358667, 359263, 359851, 360439, 361033, 361577, 362177, 362759, 363361, 363959, 364543,
  365137, 365699, 366293, 366889, 367469, 368059, 368653, 369253, 369851, 370451, 371057, 371663, 372271, 372881, 373489,
  374093, 374701, 375311, 375923, 376531, 377137, 377749, 378361, 378967, 379579, 380189, 380803, 381419, 382021, 382631,
  383221, 383839, 384437, 385057, 385663, 386279, 386891, 387509, 388117, 388727, 389303, 389923, 390539, 391163, 391757,
  392363, 392983, 393593, 394211, 394837, 395459, 396079, 396703, 397303, 397921
]

private def checkChain : ℕ → List ℕ → Bool
  | a, [] => fastIsPrime a && decide (a < 631 * 631)
  | a, b :: rest =>
      fastIsPrime a && decide (a < 631 * 631) &&
      decide (a < b) && decide ((b - a) ^ 2 < a) &&
      checkChain b rest

private lemma small_primes_spec :
    ∀ m : ℕ, m < 138 → (m.Prime ↔ m ∈ smallPrimes33) := by
  decide +kernel

private lemma small_primes_lt : ∀ m ∈ smallPrimes33, m < 138 := by
  decide

private lemma small_primes_sorted : smallPrimes33.Pairwise (· < ·) := by
  decide

private lemma small_primes_len : smallPrimes33.length = 33 := by
  decide

private lemma small_primes_zero : smallPrimes33[0]'(by rw [small_primes_len]; omega) = 2 := by
  decide

private lemma small_primes_thirty : smallPrimes33[30]'(by rw [small_primes_len]; omega) = 127 := by
  decide

private lemma small_primes_bound :
    ∀ i : Fin 31, i.val ≠ 2 → i.val ≠ 7 →
      (smallPrimes33[i.val + 1]'(by rw [small_primes_len]; omega) -
        smallPrimes33[i.val]'(by rw [small_primes_len]; omega)) *
        (smallPrimes33[i.val + 2]'(by rw [small_primes_len]; omega) -
          smallPrimes33[i.val + 1]'(by rw [small_primes_len]; omega)) <
      smallPrimes33[i.val + 1]'(by rw [small_primes_len]; omega) := by
  decide

private lemma nth_prime_small (i : ℕ) (hi : i < 33) :
    Nat.nth Nat.Prime i = smallPrimes33[i]'(by rw [small_primes_len]; exact hi) := by
  induction i with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two, small_primes_zero]
  | succ i ih =>
    have hi' : i < 33 := Nat.lt_of_succ_lt hi
    have hi_len : i < smallPrimes33.length := by rw [small_primes_len]; exact hi'
    have hsi_len : i + 1 < smallPrimes33.length := by rw [small_primes_len]; exact hi
    have hprev := ih hi'
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hlt_ab : smallPrimes33[i]'hi_len < smallPrimes33[i + 1]'hsi_len :=
      (List.pairwise_iff_getElem.mp small_primes_sorted) i (i + 1) hi_len hsi_len (Nat.lt_succ_self i)
    have hb_mem : smallPrimes33[i + 1]'hsi_len ∈ smallPrimes33 := List.getElem_mem hsi_len
    have hb_prime : (smallPrimes33[i + 1]'hsi_len).Prime :=
      (small_primes_spec _ (small_primes_lt _ hb_mem)).mpr hb_mem
    have hle : Nat.nth Nat.Prime (i + 1) ≤ smallPrimes33[i + 1]'hsi_len :=
      next_prime_le hb_prime (hprev ▸ hlt_ab)
    have hq_gt : smallPrimes33[i]'hi_len < Nat.nth Nat.Prime (i + 1) := hprev ▸ hmono
    have hq_lt138 : Nat.nth Nat.Prime (i + 1) < 138 :=
      lt_of_le_of_lt hle (small_primes_lt _ hb_mem)
    have hq_mem : Nat.nth Nat.Prime (i + 1) ∈ smallPrimes33 :=
      (small_primes_spec _ hq_lt138).mp (Nat.prime_nth_prime (i + 1))
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hq_mem
    have hij : i < j := by
      by_contra hji
      have hle_ji : smallPrimes33[j]'hj ≤ smallPrimes33[i]'hi_len := by
        rcases eq_or_lt_of_le (Nat.not_lt.mp hji) with rfl | hlt_ji
        · exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp small_primes_sorted) j i hj hi_len hlt_ji).le
      omega
    have hj_ge : i + 1 ≤ j := hij
    have hge_b : smallPrimes33[i + 1]'hsi_len ≤ smallPrimes33[j]'hj := by
      rcases eq_or_lt_of_le hj_ge with rfl | hlt_ij
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.mp small_primes_sorted) (i + 1) j hsi_len hj hlt_ij).le
    omega

private lemma div_primes_complete :
    ∀ d : ℕ, d ≤ 630 → d.Prime → d ∈ divPrimes := by
  decide +kernel

private lemma prime_of_fastIsPrime {n : ℕ} (hbound : n < 631 * 631) (h : fastIsPrime n = true) :
    n.Prime := by
  simp only [fastIsPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, ne_eq] at h
  rcases h with ⟨hn2, hall⟩
  by_contra hnp
  let d := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_sq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le630 : d ≤ 630 := by nlinarith only [hd_sq, hbound]
  have hd_mem : d ∈ divPrimes := div_primes_complete d hd_le630 hd_prime
  have hchk := hall d hd_mem
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hchk with hlt | hne
  · rw [pow_two] at hd_sq; omega
  · exact hne hmod

private lemma checkChain_ok : checkChain chainHead chainTail = true := by
  decide +kernel

private lemma chain_anchor_ok : Nat.Prime 397303 ∧ 396738 ≤ 397303 ∧ 397303 < 397921 := by
  exact ⟨prime_of_fastIsPrime (by decide) (by decide +kernel), by decide, by decide⟩

private lemma chain_last_mem : 397921 ∈ chainHead :: chainTail := by
  decide +kernel

private lemma checkChain_head_prime {a : ℕ} {l : List ℕ} (h : checkChain a l = true) :
    a.Prime := by
  cases l with
  | nil =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact prime_of_fastIsPrime h.2 h.1
  | cons b rest =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact prime_of_fastIsPrime h.1.1.1.2 h.1.1.1.1

private lemma chain_cover :
    ∀ (l : List ℕ) (a : ℕ), checkChain a l = true →
      ∀ x q : ℕ, x.Prime → a ≤ x → (∃ z ∈ a :: l, x < z) →
      x < q → (∀ s : ℕ, s.Prime → x < s → q ≤ s) →
      (q - x) ^ 2 < q := by
  intro l
  induction l with
  | nil =>
    intro a _ x q _ hax ⟨z, hz, hxz⟩ _ _
    simp only [List.mem_singleton] at hz
    subst hz
    omega
  | cons b rest ih =>
    intro a hchk x q hxp hax ⟨z, hz, hxz⟩ hxq hnext
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, _⟩, hab⟩, hgap⟩, hrest⟩
    by_cases hxb : x < b
    · have hb_prime : b.Prime := checkChain_head_prime hrest
      have hqb : q ≤ b := hnext b hb_prime hxb
      have hsub : q - x ≤ b - a := by omega
      have hsq : (q - x) ^ 2 ≤ (b - a) ^ 2 := Nat.pow_le_pow_left hsub 2
      omega
    · have hz' : ∃ z ∈ b :: rest, x < z := by
        rcases List.mem_cons.mp hz with rfl | hz_tail
        · omega
        · exact ⟨z, hz_tail, hxz⟩
      exact ih b hrest x q hxp (by omega) hz' hxq hnext

theorem OMA.solution : OMA.R_oeis_a022462_R1.H2 := by
  intro k hk2 hk7 p q r hp_lt
  by_cases hk31 : k < 31
  · have hp_eq : p = smallPrimes33[k]'(by rw [small_primes_len]; omega) := nth_prime_small k (by omega)
    have hq_eq : q = smallPrimes33[k + 1]'(by rw [small_primes_len]; omega) := nth_prime_small (k + 1) (by omega)
    have hr_eq : r = smallPrimes33[k + 2]'(by rw [small_primes_len]; omega) := nth_prime_small (k + 2) (by omega)
    rw [hp_eq, hq_eq, hr_eq]
    exact small_primes_bound ⟨k, hk31⟩ (by simpa using hk2) (by simpa using hk7)
  · have hk_ge : 31 ≤ k := by omega
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hp_ge : 127 ≤ p := by
      have h30 : Nat.nth Nat.Prime 30 = 127 := by
        rw [nth_prime_small 30 (by omega), small_primes_thirty]
      have hlt : Nat.nth Nat.Prime 30 < Nat.nth Nat.Prime k := hmono (by omega)
      change Nat.nth Nat.Prime 30 < p at hlt
      omega
    have hanchor := chain_anchor_ok
    have hq_le_anchor : q ≤ 397303 :=
      next_prime_le hanchor.1 (lt_of_lt_of_le hp_lt hanchor.2.1)
    have hp_z : ∃ z ∈ chainHead :: chainTail, p < z :=
      ⟨397921, chain_last_mem, lt_of_lt_of_le hp_lt (hanchor.2.1.trans hanchor.2.2.le)⟩
    have hq_z : ∃ z ∈ chainHead :: chainTail, q < z :=
      ⟨397921, chain_last_mem, lt_of_le_of_lt hq_le_anchor hanchor.2.2⟩
    have hpq : p < q := hmono (Nat.lt_succ_self k)
    have hqr : q < r := hmono (Nat.lt_succ_self (k + 1))
    have hleft : (q - p) ^ 2 < q :=
      chain_cover chainTail chainHead checkChain_ok p q (Nat.prime_nth_prime k) hp_ge hp_z hpq
        (fun s hs hps => next_prime_le hs hps)
    have hright : (r - q) ^ 2 < r :=
      chain_cover chainTail chainHead checkChain_ok q r (Nat.prime_nth_prime (k + 1))
        (hp_ge.trans hpq.le) hq_z hqr (fun s hs hqs => next_prime_le hs hqs)
    exact product_lt_of_square_bounds hqr hleft hright
