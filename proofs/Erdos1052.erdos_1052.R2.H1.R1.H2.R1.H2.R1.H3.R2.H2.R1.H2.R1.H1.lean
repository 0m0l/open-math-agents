import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R2.H2.R1.H2.R1.H1:
-- hypothesis H1 of the reduction one level up.
-- Credit: @benjorgensen02-glitch
-- Earlier independent report: @kaleidoKurt (board note 555653) states a Lean census through 15 and an exclusion
-- of 17 in their own copy. None of that code is used here.
-- Credit: the prime table, the divisibility lemmas, the demand rules, several loops, the shape of
-- the certified search and the passage from n to its prime-power parts are reused from the merged
-- proof of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R2.H2.R1.H1 by @ChristFollower873461
-- (that file in turn credits the search of pull request 52887 for its fuel loop and the
-- reduced-denominator lemma).

/-!
# No unitary perfect number has exactly 14, 15 or 17 factors of two

Write `n = 2 ^ a * q_1 ... q_k` with the odd unitary prime-power parts `q_i`. They are pairwise
coprime prime powers and `(prod (1 + q_i)) * (2 ^ a + 1) = (2 * 2 ^ a) * prod q_i`.
For `a = 14, 15, 17` a certified kernel search over the sets of parts, smallest part first, shows
that there is no solution.

A state is `(P, m, N, D)` with at most `r` parts left: the chosen parts have product `P`, the
others are at least `m`, and their shifted product over their product is `N / D` (in lowest terms).
Compared with the search through `a = 13` this one adds:

* at most `r` parts instead of exactly `r`, so one search covers every number of parts; the number
  of parts left is also at most the exponent of two in `N`;
* a ratio test (`excl`): a demanded prime `p` of the reduced denominator `d` needs its own part,
  which is a power of `p` divisible by the `p`-part of `d` and at least `m`. If even these lower
  bounds make the ratio too small, the state has no solution;
* the same test, with the smallest part as a further lower bound, ends the plain loop early; the
  powers of the demanded primes are handled separately, and the plain loop only visits odd numbers
  coprime to them, in blocks of 32;
* the rule with one free part also accepts a short list of primes above the table (`BIG`);
* the search is cut into pieces (`ihT`, `range_good`) to bound the memory of each kernel check.
-/

namespace OMA.W141517

/- ## Reused from the merged proof of step `...R2.H2.R1.H1` -/

theorem stop_false (k N D q x : ℕ) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hx : N * x ^ k ≤ (x + 1) ^ k * D) : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
  cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
  · rfl
  · exfalso
    rw [Nat.blt_eq] at hh
    have h1 : (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) k
    have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
    have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
    have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
      calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
        _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
        _ = (q + 1) ^ k * D * x ^ k := by ring
    have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
      Nat.mul_lt_mul_of_pos_right hh hxk
    have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
    omega

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- If `R1 * D = N * R0`, the reduced denominator `D / gcd D N` divides `R0`. -/
theorem red_dvd (D N R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0) :
    D / Nat.gcd D N ∣ R0 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  exact h1.dvd_of_dvd_mul_left h4

/-- Loop over `q, s * q, s ^ 2 * q, ...` with fuel: stops with `true` once
`(q + 1) ^ k * D < N * q ^ k`, otherwise requires `f q`. -/
def gl (k N D s : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (s * q))) fuel

theorem gl_succ (k N D s : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    gl k N D s f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && gl k N D s f fuel (s * q)) := rfl

theorem gl_sound (k N D s : ℕ) (f : ℕ → Bool) (hs : 1 ≤ s) : ∀ fuel q,
    gl k N D s f fuel q = true → 1 ≤ q →
    ∀ j, N * (q * s ^ j) ^ k ≤ (q * s ^ j + 1) ^ k * D → f (q * s ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [gl])
  | succ fuel ih =>
    intro q h hq j hx
    rw [gl_succ] at h
    have hqx : q ≤ q * s ^ j := Nat.le_mul_of_pos_right q (Nat.pow_pos (by omega))
    rw [stop_false k N D q (q * s ^ j) hq hqx hx, cond_false, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e : s * q * s ^ j = q * s ^ (j + 1) := by ring
      have h2 := ih (s * q) h.2 (Nat.mul_pos (by omega) (by omega)) j (by rw [e]; exact hx)
      rw [e] at h2
      exact h2

/-- Trial-division primality test for numbers below `10000`. -/
def isP (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p 10000 &&
    (List.range 100).all (fun m => Nat.blt m 2 || Nat.blt p (m * m) || !(Nat.beq (p % m) 0))

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  have h2' : 2 ≤ p := Nat.le_of_ble_eq_true h2
  have hlt' : p < 10000 := by
    rw [Nat.blt_eq] at hlt
    exact hlt
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2', fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm100 : m < 100 := by
    by_contra hc
    have hc' : 100 ≤ m := by omega
    have hsq := Nat.mul_le_mul hc' hc'
    omega
  have hchk := hall m (List.mem_range.mpr hm100)
  have hb1 : Nat.blt m 2 = false := by
    cases hh : Nat.blt m 2
    · rfl
    · rw [Nat.blt_eq] at hh; omega
  have hb2 : Nat.blt p (m * m) = false := by
    cases hh : Nat.blt p (m * m)
    · rfl
    · rw [Nat.blt_eq] at hh; omega
  have hmod : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hb1, hb2, hmod] at hchk
  simp at hchk


/-- Strictly increasing above `lo`. -/
def incrFrom (lo : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => Nat.blt lo a && incrFrom a l

theorem incrFrom_spec : ∀ (l : List ℕ) (lo : ℕ), incrFrom lo l = true →
    (∀ x ∈ l, lo < x) ∧ l.Nodup := by
  intro l
  induction l with
  | nil =>
    intro lo _
    exact ⟨fun x hx => by simp at hx, List.nodup_nil⟩
  | cons a l ih =>
    intro lo h
    simp only [incrFrom, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hlo : lo < a := by
      rw [Nat.blt_eq] at h1
      exact h1
    obtain ⟨hall, hnd⟩ := ih a h2
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlo
      · exact lt_trans hlo (hall x hx')
    · exact lt_irrefl a (hall a hmem)

/-- The odd primes below `10000`, in blocks, each with the product of its block. -/
def CH : List (ℕ × List ℕ) := [
  (112659767495915588664445118114496000675342581681178272045955,
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]),
  (409755803441720335806747871040123167431499432548230971720145969659987441500342654571,
    [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353]),
  (1641156693284734075992109551311508615053533629196942347994896964182503960049806615273811704599,
    [359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577]),
  (2028232638247933773952507883160108849945894321858750200866518065010721311215889729594663861188426771,
    [587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811]),
  (78686598718096975055527492629864525707095742775390639366342443747310944109272691674313674358730424622461,
    [821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]),
  (272284090281818954575128705191361237467105578317884597271385166043066940715650649689609044464538728550697109,
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]),
  (309678316506666124877117189428992964670620780721762122416575064939324479043929344399004461366943982923730307451,
    [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559]),
  (85144075213508581130204899734912176008281030894902346026081846066864234628233668528668819065607924207467182903799,
    [1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823]),
  (18806296273430071516472351063344618578461833318854062283270526118576031224205630987442384198553590928549164004511749,
    [1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089]),
  (1723055935102719366246658648011839534664610328609984930916775233125337347326070714982262982199052199036796153508329887,
    [2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371]),
  (98483153515182717420155794561645218843446679063183565125326063413621745021630239458961019330352406009413807496175832967,
    [2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663]),
  (3380535965937935724757469087505137561787569905783683156792179816428758413735377790132012835628195456150463314410113715931,
    [2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909]),
  (114005081064700348257260779573242546429962434097627328276186523508855101827341719190651576836825211408056100153860490711587,
    [2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221]),
  (2955223361990711316401043659270094761473263776220610759201386191809176350026189255583815737537200628226861066128929386611863,
    [3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]),
  (44398666516120936044344266935961271243305070904870355188745595506191024056550139446015210296483039768226767889456308840940001,
    [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779]),
  (629152755047024559003244868342518378488913701361272967368262992593952251490318343414081996156359441213554702935009389580808993,
    [3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073]),
  (7631915740185130460913659165259133782930130205611279668999642000703240960844323449672267170343407195483691600610429065812118719,
    [4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363]),
  (89677238622608071027692838792910780206034000846122099675589013207507118544564191716555538048345213228147987741109822670870860837,
    [4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]),
  (882302320972854065305664210557313169096775517437371785077167482619203420691149891845177359387781479684836293783944811233191658307,
    [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973]),
  (6919001473792286244411878493399186469515097238210692153738356636796355722527483142689454207233253598954534765255594781374691749999,
    [4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281]),
  (56131782154601115633894976730902770899879074485510190972748734968993652420702578786345173961201911589875053278452989208538322115159,
    [5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]),
  (350721186276904337296556720572836600439150731102850881463504749592694241804054800274214090455333114495265148418738865133085231580783,
    [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861]),
  (2108267076162521978108752039855250679282214910975695801966011544915243529615490739376770859454924349251880716803525576569320248108531,
    [5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199]),
  (11364468698546962792499515533278454659834907289327198936011426016960064716660597188570063787515913221577801847315760044777012270487967,
    [6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481]),
  (65052621431197909951525470818165859907392157320270583615301486362854490470426655246209383855699484480923056474838395715529413575818191,
    [6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803]),
  (300044777523474008532688881108964614821663906745733927605071716317371686034523545340573886517421733613325384394729748091944682038786509,
    [6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109]),
  (1541690701823007054882872163191992833044578719726218971563973234402478878852539014379329840033011688479617635842017431050204885007262313,
    [7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477]),
  (6700004794831703341984458574001016338734636973776225855498320879562953926246209856779056847427843826186556222318786716010071068761020989,
    [7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727]),
  (27531514906434622179375124115749041616266446850916960756443512547571484439103824537954315847580751998463977347874585358569595006973919333,
    [7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087]),
  (114059507884185518153684255233682475816272500450701747412972261381240478386529439477270069525477418003410147936614058722502615284902394881,
    [8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389]),
  (457161109975104610801180811326972934733549796745210042175194200399887646173395775736373765557208852072923852200845408263357938188634084847,
    [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713]),
  (1482784042140401765443282487736303959947668284662684431887484043849572716350953352077877654835410005073867326980393433733615477655164423049,
    [8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]),
  (5140067594854149563641851365358503639150272907941439140062772393526031169987221638133223990389272151755218340325259601684698006223908996637,
    [9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341]),
  (15904250959193833901029719088369383274486971254056442610814334372494673300998021725724068892490703631533903835742059941414030373338465166013,
    [9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643]),
  (49359660340009358630028717249768223652842966532238970977868596890025612377973564371836051828914407191457191996528721052338696828830740337681,
    [9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941]),
  (988939464559,
    [9949, 9967, 9973])]

/-- All primes of the table. -/
def PLc : List ℕ := CH.flatMap (fun ch => ch.2)

theorem PLc_isP : PLc.all isP = true := by decide +kernel

theorem PLc_incr : incrFrom 0 PLc = true := by decide +kernel

theorem PLc_nodup : PLc.Nodup := (incrFrom_spec PLc 0 PLc_incr).2

/-- The primes of the table dividing `d`: only the blocks whose product is not coprime to `d` are
scanned. -/
def units (d : ℕ) : List ℕ :=
  CH.flatMap (fun ch =>
    cond (Nat.beq (Nat.gcd d ch.1) 1) [] (ch.2.filter (fun p => Nat.beq (d % p) 0)))

theorem units_sub (d : ℕ) : ∀ l : List (ℕ × List ℕ),
    (l.flatMap (fun ch =>
      cond (Nat.beq (Nat.gcd d ch.1) 1) [] (ch.2.filter (fun p => Nat.beq (d % p) 0)))).Sublist
      (l.flatMap (fun ch => ch.2)) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    cases Nat.beq (Nat.gcd d a.1) 1
    · simp only [cond_false]
      exact List.filter_sublist
    · simp only [cond_true]
      exact List.nil_sublist _

theorem units_nodup (d : ℕ) : (units d).Nodup := PLc_nodup.sublist (units_sub d CH)

theorem units_spec (d p : ℕ) (hp : p ∈ units d) : p.Prime ∧ p ∣ d := by
  have hmem : p ∈ PLc := (units_sub d CH).subset hp
  refine ⟨isP_sound p (List.all_eq_true.mp PLc_isP p hmem), ?_⟩
  unfold units at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨ch, _, hch⟩ := hp
  cases hb : Nat.beq (Nat.gcd d ch.1) 1
  · rw [hb, cond_false, List.mem_filter] at hch
    exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hch.2)
  · rw [hb, cond_true] at hch
    simp at hch

theorem card_primeFactors_prod (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) :
    (∏ x ∈ S, x).primeFactors.card = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcop : Nat.Coprime a (∏ x ∈ s, x) :=
      Nat.coprime_prod_right_iff.mpr (fun y hy =>
        hpair a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
          (fun h => ha (h ▸ hy)))
    have ih' := ih (fun x hx => hpp x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy =>
        hpair x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff a).mp (hpp a (Finset.mem_insert_self a s))
    have ha1 : a.primeFactors.card = 1 := by
      rw [← hpk, Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton]
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.Coprime.primeFactors_mul hcop,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), ih', ha1]
    omega

/-- The demand rule: distinct primes dividing a divisor `d` of the product of `S.card` pairwise
coprime prime powers are at most `S.card` many, and if there are `S.card` of them every part is
a power of one of them. -/
theorem demand (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) :
    L.length ≤ S.card ∧ (L.length = S.card → ∀ x ∈ S, ∃ p ∈ L, ∃ k : ℕ, x = p ^ k) := by
  classical
  have hprod0 : (∏ x ∈ S, x) ≠ 0 := (Finset.prod_pos hpos).ne'
  have hsub : L.toFinset ⊆ (∏ x ∈ S, x).primeFactors := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Nat.mem_primeFactors.mpr ⟨(hLp p hp).1, (hLp p hp).2.trans hd, hprod0⟩
  have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL
  have hcard := card_primeFactors_prod S hpp hpair
  have hle : L.toFinset.card ≤ (∏ x ∈ S, x).primeFactors.card := Finset.card_le_card hsub
  refine ⟨by omega, fun heq x hx => ?_⟩
  have hEq : L.toFinset = (∏ x ∈ S, x).primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff x).mp (hpp x hx)
  have hpx : p ∣ x := by
    rw [← hpk]
    exact dvd_pow_self p hk.ne'
  have hpmem : p ∈ (∏ y ∈ S, y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpx.trans (Finset.dvd_prod_of_mem (fun y => y) hx), hprod0⟩
  rw [← hEq, List.mem_toFinset] at hpmem
  exact ⟨p, hpmem, k, hpk.symm⟩


theorem mem_of_dvd_prod (L : List ℕ) (hL : ∀ s ∈ L, s.Prime) (p : ℕ) (hp : p.Prime)
    (h : p ∣ L.prod) : p ∈ L := by
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp h
  have he : p = a := (Nat.prime_dvd_prime_iff_eq hp (hL a ha)).mp hpa
  rw [he]
  exact ha

/-- The part of `d` coprime to the primes of `us` (or `1` when that part is not coprime to them). -/
def cof (d : ℕ) (us : List ℕ) : ℕ :=
  cond (Nat.beq (Nat.gcd (d / Nat.gcd d (us.prod ^ 64)) us.prod) 1)
    (d / Nat.gcd d (us.prod ^ 64)) 1

theorem cof_dvd (d : ℕ) (us : List ℕ) : cof d us ∣ d := by
  unfold cof
  cases Nat.beq (Nat.gcd (d / Nat.gcd d (us.prod ^ 64)) us.prod) 1
  · simp only [cond_false]
    exact one_dvd d
  · simp only [cond_true]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d _)

theorem cof_cop (d : ℕ) (us : List ℕ) : Nat.Coprime (cof d us) us.prod := by
  unfold cof
  cases h : Nat.beq (Nat.gcd (d / Nat.gcd d (us.prod ^ 64)) us.prod) 1
  · simp only [cond_false]
    exact Nat.coprime_one_left _
  · simp only [cond_true]
    exact Nat.eq_of_beq_eq_true h

/-- The odd primes below `100`. -/
def SPL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97]

/-- The product of the odd primes below `100`. -/
def SPP : ℕ := 1152783981972759212376551073665878035

theorem SPL_isP : SPL.all isP = true := by decide +kernel

theorem SPP_eq : SPP = SPL.prod := by decide +kernel

theorem SPL_prime : ∀ s ∈ SPL, s.Prime := fun s hs =>
  isP_sound s (List.all_eq_true.mp SPL_isP s hs)

theorem pow_dvd_log (p k s : ℕ) (hp : p.Prime) (hs : p ∣ s) :
    p ^ k ∣ s ^ Nat.log2 (p ^ k) := by
  have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
  have hne : p ^ k ≠ 0 := (pow_pos hp.pos k).ne'
  have hle : k ≤ Nat.log2 (p ^ k) := (Nat.le_log2 hne).mpr h2
  exact (pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hs _)

theorem prime_of_dvd_pow (π p k : ℕ) (hπ : π.Prime) (hp : p.Prime) (h : π ∣ p ^ k) : π = p :=
  (Nat.prime_dvd_prime_iff_eq hπ hp).mp (hπ.dvd_of_dvd_pow h)

/-- A test passed by every prime power: if it shares a prime with `us` it is a power of that
prime, and if it shares a prime with `c` it divides a power of `c`. -/
def pf (us : List ℕ) (c q : ℕ) : Bool :=
  (Nat.beq (Nat.gcd q us.prod) 1 || us.any (fun s => Nat.beq (s ^ Nat.log2 q % q) 0)) &&
    (Nat.beq (Nat.gcd q c) 1 || Nat.beq (c ^ Nat.log2 q % q) 0)

theorem pf_sound (us : List ℕ) (c q : ℕ) (hus : ∀ s ∈ us, s.Prime) (hq : IsPrimePow q) :
    pf us c q = true := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  unfold pf
  have h1 : (Nat.beq (Nat.gcd (p ^ k) us.prod) 1 ||
      us.any (fun s => Nat.beq (s ^ Nat.log2 (p ^ k) % p ^ k) 0)) = true := by
    by_cases h : Nat.gcd (p ^ k) us.prod = 1
    · rw [h]
      rfl
    · obtain ⟨π, hπ, hπd⟩ := Nat.exists_prime_and_dvd h
      have hπp : π = p := prime_of_dvd_pow π p k hπ hp (hπd.trans (Nat.gcd_dvd_left _ _))
      subst hπp
      have hmem : π ∈ us := mem_of_dvd_prod us hus π hπ (hπd.trans (Nat.gcd_dvd_right _ _))
      have hb : us.any (fun s => Nat.beq (s ^ Nat.log2 (π ^ k) % π ^ k) 0) = true := by
        rw [List.any_eq_true]
        refine ⟨π, hmem, ?_⟩
        rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k π hπ dvd_rfl)]
        rfl
      rw [hb]
      simp
  have h2 : (Nat.beq (Nat.gcd (p ^ k) c) 1 || Nat.beq (c ^ Nat.log2 (p ^ k) % p ^ k) 0) = true := by
    by_cases h : Nat.gcd (p ^ k) c = 1
    · rw [h]
      rfl
    · obtain ⟨π, hπ, hπd⟩ := Nat.exists_prime_and_dvd h
      have hπp : π = p := prime_of_dvd_pow π p k hπ hp (hπd.trans (Nat.gcd_dvd_left _ _))
      subst hπp
      rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k c hπ (hπd.trans (Nat.gcd_dvd_right _ _)))]
      simp
  rw [h1, h2]
  rfl

theorem bnd_mono (k N D a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (h : N * (b - 1) ^ k ≤ b ^ k * D) :
    N * (a - 1) ^ k ≤ a ^ k * D := by
  have hx : N * (b - 1) ^ k ≤ (b - 1 + 1) ^ k * D := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hf := stop_false k N D (a - 1) (b - 1) (by omega) (by omega) hx
  rw [Nat.sub_add_cancel (by omega)] at hf
  by_contra hcon
  rw [blt_true (Nat.lt_of_not_le hcon)] at hf
  exact Bool.noConfusion hf

/-- Loop over `v, s * v, s ^ 2 * v, ...` with fuel, for the candidates `v - 1`: stops with `true`
once `v ^ k * D < N * (v - 1) ^ k`, otherwise requires `f v`. -/
def gy (k N D s : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih v => cond (Nat.blt (v ^ k * D) (N * (v - 1) ^ k)) true (f v && ih (s * v))) fuel

theorem gy_succ (k N D s : ℕ) (f : ℕ → Bool) (fuel v : ℕ) :
    gy k N D s f (fuel + 1) v =
      cond (Nat.blt (v ^ k * D) (N * (v - 1) ^ k)) true (f v && gy k N D s f fuel (s * v)) := rfl

theorem gy_sound (k N D s : ℕ) (f : ℕ → Bool) (hs : 1 ≤ s) : ∀ fuel v,
    gy k N D s f fuel v = true → 2 ≤ v →
    ∀ j, N * (v * s ^ j - 1) ^ k ≤ (v * s ^ j) ^ k * D → f (v * s ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro v h; exact absurd h (by simp [gy])
  | succ fuel ih =>
    intro v h hv j hx
    rw [gy_succ] at h
    have hvx : v ≤ v * s ^ j := Nat.le_mul_of_pos_right v (Nat.pow_pos (by omega))
    have hb := bnd_mono k N D v (v * s ^ j) hv hvx hx
    have hfalse : Nat.blt (v ^ k * D) (N * (v - 1) ^ k) = false := by
      cases hh : Nat.blt (v ^ k * D) (N * (v - 1) ^ k)
      · rfl
      · rw [Nat.blt_eq] at hh
        exact absurd hh (Nat.not_lt.mpr hb)
    rw [hfalse, cond_false, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e : s * v * s ^ j = v * s ^ (j + 1) := by ring
      have hsv : 2 ≤ s * v := le_trans hv (Nat.le_mul_of_pos_left v (by omega))
      have h2 := ih (s * v) h.2 hsv j (by rw [e]; exact hx)
      rw [e] at h2
      exact h2

/-- Nested loops over the numbers `v * ∏ b ^ e_b` with `b` in the list: every such number `Y`
whose candidate `Y - 1` is not too large must pass `f`. -/
def sm (F k N D : ℕ) (f : ℕ → Bool) (bs : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun v => f v)
    (fun b _ ih v => gy k N D b ih F v) bs

theorem sm_cons (F k N D : ℕ) (f : ℕ → Bool) (b : ℕ) (bs : List ℕ) (v : ℕ) :
    sm F k N D f (b :: bs) v = gy k N D b (sm F k N D f bs) F v := rfl

theorem sm_sound (F k N D : ℕ) (f : ℕ → Bool) : ∀ (bs : List ℕ) (v Y : ℕ),
    sm F k N D f bs v = true → (∀ b ∈ bs, b.Prime) → 2 ≤ v → v ∣ Y → 0 < Y →
    (∀ π : ℕ, π.Prime → π ∣ Y / v → π ∈ bs) → N * (Y - 1) ^ k ≤ Y ^ k * D → f Y = true := by
  intro bs
  induction bs with
  | nil =>
    intro v Y h _ _ hvY _ hpr _
    have h1 : Y / v = 1 :=
      Nat.eq_one_iff_not_exists_prime_dvd.mpr (fun π hπ hd => by simpa using hpr π hπ hd)
    have hY : Y = v := by
      have h2 := Nat.div_mul_cancel hvY
      rw [h1, one_mul] at h2
      exact h2.symm
    rw [hY]
    exact h
  | cons b bs ih =>
    intro v Y h hbs hv hvY hY hpr hbnd
    rw [sm_cons] at h
    have hb : b.Prime := hbs b List.mem_cons_self
    have hv0 : 0 < v := by omega
    have hn0 : Y / v ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hY hvY) hv0).ne'
    have hdec : b ^ (Y / v).factorization b * (Y / v / b ^ (Y / v).factorization b) = Y / v :=
      Nat.ordProj_mul_ordCompl_eq_self (Y / v) b
    have hYv : v * (Y / v) = Y := Nat.mul_div_cancel' hvY
    have hYe : Y = v * b ^ (Y / v).factorization b * (Y / v / b ^ (Y / v).factorization b) := by
      rw [mul_assoc, hdec, hYv]
    have hv'Y : v * b ^ (Y / v).factorization b ∣ Y := ⟨_, hYe⟩
    have hv'le : v * b ^ (Y / v).factorization b ≤ Y := Nat.le_of_dvd hY hv'Y
    have hv' : 2 ≤ v * b ^ (Y / v).factorization b :=
      le_trans hv (Nat.le_mul_of_pos_right v (pow_pos hb.pos _))
    have hbnd' := bnd_mono k N D _ Y hv' hv'le hbnd
    have hg := gy_sound k N D b (sm F k N D f bs) hb.one_lt.le F v h hv
      ((Y / v).factorization b) hbnd'
    have hq : Y / (v * b ^ (Y / v).factorization b) = Y / v / b ^ (Y / v).factorization b := by
      rw [Nat.div_div_eq_div_mul]
    refine ih (v * b ^ (Y / v).factorization b) Y hg
      (fun c hc => hbs c (List.mem_cons_of_mem _ hc)) hv' hv'Y hY ?_ hbnd
    intro π hπ hd
    rw [hq] at hd
    have hd2 : π ∣ Y / v := hd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (Y / v) b))
    rcases List.mem_cons.mp (hpr π hπ hd2) with hπb | hmem
    · rw [hπb] at hd
      exact absurd hd (Nat.not_dvd_ordCompl hb hn0)
    · exact hmem

/-- Loop over the multiples `c * t` for `t = top - n`, `n = fuel - 1, ..., 0`. -/
def lpcT (k N D c : ℕ) (f : ℕ → Bool) (top : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n ih => cond (Nat.blt ((c * (top - n) + 1) ^ k * D) (N * (c * (top - n)) ^ k)) true
      (f (c * (top - n)) && ih))

theorem lpcT_succ (k N D c : ℕ) (f : ℕ → Bool) (top n : ℕ) :
    lpcT k N D c f top (n + 1) =
      cond (Nat.blt ((c * (top - n) + 1) ^ k * D) (N * (c * (top - n)) ^ k)) true
        (f (c * (top - n)) && lpcT k N D c f top n) := rfl

theorem lpcT_sound (k N D c : ℕ) (f : ℕ → Bool) (top : ℕ) (hc : 1 ≤ c) : ∀ fuel,
    lpcT k N D c f top fuel = true → fuel ≤ top →
    ∀ t, top + 1 - fuel ≤ t → N * (c * t) ^ k ≤ (c * t + 1) ^ k * D → f (c * t) = true := by
  intro fuel
  induction fuel with
  | zero => intro h; exact absurd h (by simp [lpcT])
  | succ n ih =>
    intro h hle t hqt hx
    rw [lpcT_succ] at h
    have hq1 : 1 ≤ c * (top - n) := Nat.mul_pos (by omega) (by omega)
    have hqt' : top - n ≤ t := by omega
    have hqx : c * (top - n) ≤ c * t := Nat.mul_le_mul_left c hqt'
    rw [stop_false k N D (c * (top - n)) (c * t) hq1 hqx hx, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hqt' with heq | hlt
    · rw [← heq]
      exact h.1
    · exact ih h.2 (by omega) t (by omega) hx

theorem pow_of_dvd (x p : ℕ) (hx : IsPrimePow x) (hp : p.Prime) (h : p ∣ x) :
    ∃ j : ℕ, x = p ^ j := by
  obtain ⟨q, j, hq, _, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  have he : p = q := prime_of_dvd_pow p q j hp hq h
  exact ⟨j, by rw [he]⟩

/-- The demand rule with a cofactor `c` coprime to the listed primes: it accounts for one more
part, and when all parts are accounted for the remaining one is a multiple of `c`. -/
theorem demand_cof (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) (c : ℕ) (hc : c ∣ d) (hcop : Nat.Coprime c L.prod)
    (hc1 : c ≠ 1) :
    L.length + 1 ≤ S.card ∧
      (L.length + 1 = S.card → ∀ x ∈ S, (∃ p ∈ L, ∃ k : ℕ, x = p ^ k) ∨ c ∣ x) := by
  classical
  obtain ⟨π, hπ, hπc⟩ := Nat.exists_prime_and_dvd hc1
  have hπL : π ∉ L := by
    intro hmem
    have h2 : π ∣ Nat.gcd c L.prod := Nat.dvd_gcd hπc (List.dvd_prod hmem)
    rw [hcop] at h2
    exact hπ.one_lt.ne' (Nat.dvd_one.mp h2)
  obtain ⟨hlen, hfull⟩ := demand S hpp hpair hpos d hd (π :: L)
    (List.nodup_cons.mpr ⟨hπL, hL⟩)
    (fun p hp => by
      rcases List.mem_cons.mp hp with hpe | hp'
      · rw [hpe]
        exact ⟨hπ, hπc.trans hc⟩
      · exact hLp p hp')
  simp only [List.length_cons] at hlen hfull
  refine ⟨hlen, fun heq x hx => ?_⟩
  obtain ⟨p, hpm, k, hxk⟩ := hfull heq x hx
  rcases List.mem_cons.mp hpm with hpe | hp'
  · right
    have hk : k ≠ 0 := by
      rintro rfl
      have h1 := hpp x hx
      rw [hxk, pow_zero] at h1
      exact not_isPrimePow_one h1
    have hπx : π ∣ x := by
      rw [hxk, hpe]
      exact dvd_pow_self π hk
    have hcopE : Nat.Coprime c (∏ y ∈ S.erase x, y) := by
      refine Nat.coprime_prod_right_iff.mpr (fun y hy => ?_)
      have hyS := Finset.mem_of_mem_erase hy
      obtain ⟨q, hqm, j, hyj⟩ := hfull heq y hyS
      rcases List.mem_cons.mp hqm with hqe | hq'
      · exfalso
        have hj : j ≠ 0 := by
          rintro rfl
          have h1 := hpp y hyS
          rw [hyj, pow_zero] at h1
          exact not_isPrimePow_one h1
        have hπy : π ∣ y := by
          rw [hyj, hqe]
          exact dvd_pow_self π hj
        have h3 : π ∣ Nat.gcd y x := Nat.dvd_gcd hπy hπx
        rw [hpair y hyS x hx (Finset.ne_of_mem_erase hy)] at h3
        exact hπ.one_lt.ne' (Nat.dvd_one.mp h3)
      · rw [hyj]
        exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right (List.dvd_prod hq') hcop)
    have hcS : c ∣ x * ∏ y ∈ S.erase x, y := by
      rw [Finset.mul_prod_erase S (fun y => y) hx]
      exact hc.trans hd
    exact hcopE.dvd_of_dvd_mul_right hcS
  · left
    exact ⟨p, hp', k, hxk⟩

/-- With one prime fewer than parts, a part divisible by none of the listed primes leaves only
powers of the listed primes. -/
theorem demand_one (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) (hlen : L.length + 1 = S.card) (x : ℕ) (hx : x ∈ S)
    (hxn : ∀ p ∈ L, ¬ p ∣ x) : ∀ y ∈ S.erase x, ∃ p ∈ L, ∃ k : ℕ, y = p ^ k := by
  classical
  have hcardE : (S.erase x).card = L.length := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨_, hfull⟩ := demand (S.erase x) (fun y hy => hpp y (Finset.mem_of_mem_erase hy))
    (fun y hy z hz hyz => hpair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
    (fun y hy => hpos y (Finset.mem_of_mem_erase hy)) (∏ y ∈ S.erase x, y) dvd_rfl L hL
    (fun p hp => by
      refine ⟨(hLp p hp).1, ?_⟩
      have h1 : p ∣ x * ∏ y ∈ S.erase x, y := by
        rw [Finset.mul_prod_erase S (fun y => y) hx]
        exact (hLp p hp).2.trans hd
      rcases ((hLp p hp).1.dvd_mul).mp h1 with h2 | h2
      · exact absurd h2 (hxn p hp)
      · exact h2)
  exact hfull hcardE.symm

/- ## New rules: reduced states, at most `r` parts, demand-aware bounds -/

/-- A faster test passed by every prime power: its part built from the primes below `100` is
trivial, or it is below `100` and the number divides one of its powers. -/
def ppg (q : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd q SPP) 1) true
    (Nat.blt (Nat.gcd q SPP) 100 && Nat.beq (Nat.gcd q SPP ^ Nat.log2 q % q) 0)

theorem SPL_small : SPL.all (fun s => Nat.blt s 100 && !(Nat.beq (SPP % (s * s)) 0)) = true := by
  decide +kernel

theorem ppg_sound (q : ℕ) (hq : IsPrimePow q) : ppg q = true := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  unfold ppg
  by_cases h1 : Nat.gcd (p ^ k) SPP = 1
  · rw [h1]
    rfl
  · obtain ⟨π, hπ, hπd⟩ := Nat.exists_prime_and_dvd h1
    have hπp : π = p := prime_of_dvd_pow π p k hπ hp (hπd.trans (Nat.gcd_dvd_left _ _))
    subst hπp
    have hmem : π ∈ SPL :=
      mem_of_dvd_prod SPL SPL_prime π hπ (SPP_eq ▸ hπd.trans (Nat.gcd_dvd_right _ _))
    have hsm := List.all_eq_true.mp SPL_small π hmem
    rw [Bool.and_eq_true] at hsm
    obtain ⟨hlt, hsq⟩ := hsm
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hπ).mp (Nat.gcd_dvd_left (π ^ k) SPP)
    have hj1 : j = 1 := by
      have hj0 : j ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hj
        exact h1 hj
      by_contra hne
      have h2 : π ^ 2 ∣ π ^ j := pow_dvd_pow π (by omega)
      have h3 : π * π ∣ SPP := by
        rw [← pow_two]
        exact h2.trans (hj ▸ Nat.gcd_dvd_right _ _)
      rw [Nat.mod_eq_zero_of_dvd h3] at hsq
      simp at hsq
    have hg : Nat.gcd (π ^ k) SPP = π := by rw [hj, hj1, pow_one]
    have ha : Nat.beq (Nat.gcd (π ^ k) SPP ^ Nat.log2 (π ^ k) % π ^ k) 0 = true := by
      rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k _ hπ (by rw [hg]))]
      rfl
    have hb : Nat.blt (Nat.gcd (π ^ k) SPP) 100 = true := by
      rw [hg]
      exact hlt
    have h1b : Nat.beq (Nat.gcd (π ^ k) SPP) 1 = false := by
      cases hh : Nat.beq (Nat.gcd (π ^ k) SPP) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h1
    rw [h1b, cond_false, ha, hb]
    rfl

/-- Raise the power `x` of `p` until it reaches `m`. -/
def lift (p m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ ih x => cond (Nat.blt x m) (ih (p * x)) x)

theorem lift_succ (p m fuel x : ℕ) :
    lift p m (fuel + 1) x = cond (Nat.blt x m) (lift p m fuel (p * x)) x := rfl

theorem lift_le (p m y : ℕ) (hp : p.Prime) (j : ℕ) (hy : y = p ^ j) (hm : m ≤ y) :
    ∀ fuel x, x ∣ y → lift p m fuel x ≤ y := by
  have hy0 : 0 < y := by
    rw [hy]
    exact pow_pos hp.pos j
  intro fuel
  induction fuel with
  | zero =>
    intro x hx
    exact Nat.le_of_dvd hy0 hx
  | succ fuel ih =>
    intro x hx
    rw [lift_succ]
    cases hb : Nat.blt x m
    · rw [cond_false]
      exact Nat.le_of_dvd hy0 hx
    · rw [cond_true]
      rw [Nat.blt_eq] at hb
      refine ih (p * x) ?_
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hy ▸ hx)
      have hij : i < j := by
        have h1 : p ^ i < p ^ j := by
          rw [← hi, ← hy]
          omega
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h1
      rw [hy, hi, ← pow_succ']
      exact pow_dvd_pow p (by omega)

/-- A lower bound for the part divisible by the demanded prime `p`. -/
def low (d m p : ℕ) : ℕ := lift p m 64 (Nat.gcd d (p ^ 64))

/-- Product of `g` over a list. -/
def pm (g : ℕ → ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => g a * ih)

theorem pm_eq (g : ℕ → ℕ) : ∀ l : List ℕ, l.Nodup → pm g l = ∏ p ∈ l.toFinset, g p := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons a l ih =>
    intro h
    rw [List.nodup_cons] at h
    have e : pm g (a :: l) = g a * pm g l := rfl
    rw [e, ih h.2, List.toFinset_cons, Finset.prod_insert (by rw [List.mem_toFinset]; exact h.1)]

/-- The larger of the lower bound of the demanded prime and `q`. -/
def big (d m q p : ℕ) : ℕ := cond (Nat.ble (low d m p) q) q (low d m p)

/-- Ratio test: even with every demanded part at its lower bound and every other part equal to
`q`, the shifted product over the product stays below `N / D`. -/
def tst (d m k N D : ℕ) (us : List ℕ) (q : ℕ) : Bool :=
  Nat.blt (D * pm (fun p => big d m q p + 1) us * (q + 1) ^ (k - us.length))
    (N * pm (fun p => big d m q p) us * q ^ (k - us.length))

theorem ratio_pad (S : Finset ℕ) (q j : ℕ) (hq : ∀ y ∈ S, q ≤ y) (hj : S.card ≤ j) :
    (∏ y ∈ S, (1 + y)) * q ^ j ≤ (q + 1) ^ j * ∏ y ∈ S, y := by
  have h : ∀ y ∈ S, (1 + y) * q ≤ (q + 1) * y := fun y hy => by nlinarith [hq y hy]
  have h1 : (∏ y ∈ S, (1 + y)) * q ^ S.card ≤ (q + 1) ^ S.card * ∏ y ∈ S, y := by
    calc (∏ y ∈ S, (1 + y)) * q ^ S.card = ∏ y ∈ S, ((1 + y) * q) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ y ∈ S, ((q + 1) * y) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h
      _ = (q + 1) ^ S.card * ∏ y ∈ S, y := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h2 : q ^ e ≤ (q + 1) ^ e := Nat.pow_le_pow_left (by omega) e
  calc (∏ y ∈ S, (1 + y)) * q ^ (S.card + e)
      = ((∏ y ∈ S, (1 + y)) * q ^ S.card) * q ^ e := by rw [pow_add]; ring
    _ ≤ ((q + 1) ^ S.card * ∏ y ∈ S, y) * (q + 1) ^ e := Nat.mul_le_mul h1 h2
    _ = (q + 1) ^ (S.card + e) * ∏ y ∈ S, y := by rw [pow_add]; ring

/-- If the ratio test succeeds at `q`, there is no solution with all parts at least `q`. -/
theorem excl (d m k N D q : ℕ) (us : List ℕ) (S : Finset ℕ) (hD : 0 < D)
    (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (hmS : ∀ x ∈ S, m ≤ x) (hqS : ∀ x ∈ S, q ≤ x) (hpos : ∀ x ∈ S, 0 < x) (hcard : S.card ≤ k)
    (hdS : d ∣ ∏ x ∈ S, x) (hnd : us.Nodup) (hus : ∀ p ∈ us, p.Prime ∧ p ∣ d)
    (heq : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x)
    (ht : tst d m k N D us q = true) : False := by
  classical
  have hdiv : ∀ p ∈ us.toFinset, ∃ y ∈ S, p ∣ y := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact (Prime.dvd_finset_prod_iff (hus p hp).1.prime (fun x => x)).mp ((hus p hp).2.trans hdS)
  choose! f hfS hfd using hdiv
  have hbig : ∀ p ∈ us.toFinset, big d m q p ≤ f p := by
    intro p hp
    have hpu : p ∈ us := List.mem_toFinset.mp hp
    have hpr := (hus p hpu).1
    obtain ⟨j, hj⟩ := pow_of_dvd (f p) p (hpp _ (hfS p hp)) hpr (hfd p hp)
    have hg : Nat.gcd d (p ^ 64) ∣ f p := by
      have h1 : Nat.gcd d (p ^ 64) ∣ f p * ∏ y ∈ S.erase (f p), y := by
        rw [Finset.mul_prod_erase S (fun y => y) (hfS p hp)]
        exact (Nat.gcd_dvd_left _ _).trans hdS
      have h2 : Nat.Coprime (Nat.gcd d (p ^ 64)) (∏ y ∈ S.erase (f p), y) := by
        refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) ?_
        refine Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr (fun y hy => ?_))
        rw [hpr.coprime_iff_not_dvd]
        intro hpy
        have h3 : p ∣ Nat.gcd y (f p) := Nat.dvd_gcd hpy (hfd p hp)
        rw [hpair y (Finset.mem_of_mem_erase hy) _ (hfS p hp) (Finset.ne_of_mem_erase hy)] at h3
        exact hpr.one_lt.ne' (Nat.dvd_one.mp h3)
      exact h2.dvd_of_dvd_mul_right h1
    have hlow : low d m p ≤ f p :=
      lift_le p m (f p) hpr j hj (hmS _ (hfS p hp)) 64 _ hg
    unfold big
    cases Nat.ble (low d m p) q
    · rw [cond_false]
      exact hlow
    · rw [cond_true]
      exact hqS _ (hfS p hp)
  have hinj : Set.InjOn f (us.toFinset : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ∈ us.toFinset := ha
    have hb' : b ∈ us.toFinset := hb
    have hpa := (hus a (List.mem_toFinset.mp ha')).1
    have hpb := (hus b (List.mem_toFinset.mp hb')).1
    obtain ⟨j, hj⟩ := pow_of_dvd (f a) a (hpp _ (hfS a ha')) hpa (hfd a ha')
    have h1 : b ∣ a ^ j := by
      rw [← hj, hab]
      exact hfd b hb'
    exact (prime_of_dvd_pow b a j hpb hpa h1).symm
  have himg : us.toFinset.image f ⊆ S := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hfS p hp
  have hcimg : (us.toFinset.image f).card = us.length := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]
  have hrest : (S \ us.toFinset.image f).card ≤ k - us.length := by
    rw [Finset.card_sdiff_of_subset himg]
    omega
  have hR := ratio_pad (S \ us.toFinset.image f) q (k - us.length)
    (fun y hy => hqS y (Finset.mem_sdiff.mp hy).1) hrest
  have hI : (∏ p ∈ us.toFinset, (1 + f p)) * ∏ p ∈ us.toFinset, big d m q p ≤
      (∏ p ∈ us.toFinset, (big d m q p + 1)) * ∏ p ∈ us.toFinset, f p := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => ?_)
    have := hbig p hp
    nlinarith
  have hs1 : (∏ y ∈ S \ us.toFinset.image f, (1 + y)) * ∏ p ∈ us.toFinset, (1 + f p) =
      ∏ y ∈ S, (1 + y) := by
    rw [← Finset.prod_image (f := fun y => 1 + y) hinj]
    exact Finset.prod_sdiff himg
  have hs2 : (∏ y ∈ S \ us.toFinset.image f, y) * ∏ p ∈ us.toFinset, f p = ∏ y ∈ S, y := by
    rw [← Finset.prod_image (f := fun y => y) hinj]
    exact Finset.prod_sdiff himg
  have hmain : (∏ y ∈ S, (1 + y)) * (∏ p ∈ us.toFinset, big d m q p) * q ^ (k - us.length) ≤
      (∏ p ∈ us.toFinset, (big d m q p + 1)) * (q + 1) ^ (k - us.length) * ∏ y ∈ S, y := by
    rw [← hs1, ← hs2]
    calc (∏ y ∈ S \ us.toFinset.image f, (1 + y)) * (∏ p ∈ us.toFinset, (1 + f p)) *
          (∏ p ∈ us.toFinset, big d m q p) * q ^ (k - us.length)
        = ((∏ y ∈ S \ us.toFinset.image f, (1 + y)) * q ^ (k - us.length)) *
            ((∏ p ∈ us.toFinset, (1 + f p)) * ∏ p ∈ us.toFinset, big d m q p) := by ring
      _ ≤ ((q + 1) ^ (k - us.length) * ∏ y ∈ S \ us.toFinset.image f, y) *
            ((∏ p ∈ us.toFinset, (big d m q p + 1)) * ∏ p ∈ us.toFinset, f p) :=
          Nat.mul_le_mul hR hI
      _ = (∏ p ∈ us.toFinset, (big d m q p + 1)) * (q + 1) ^ (k - us.length) *
            ((∏ y ∈ S \ us.toFinset.image f, y) * ∏ p ∈ us.toFinset, f p) := by ring
  have hPpos : 0 < ∏ y ∈ S, y := Finset.prod_pos hpos
  have hfin : N * (∏ p ∈ us.toFinset, big d m q p) * q ^ (k - us.length) ≤
      D * (∏ p ∈ us.toFinset, (big d m q p + 1)) * (q + 1) ^ (k - us.length) := by
    refine Nat.le_of_mul_le_mul_right (c := ∏ y ∈ S, y) ?_ hPpos
    calc N * (∏ p ∈ us.toFinset, big d m q p) * q ^ (k - us.length) * ∏ y ∈ S, y
        = (N * ∏ y ∈ S, y) * (∏ p ∈ us.toFinset, big d m q p) * q ^ (k - us.length) := by ring
      _ = D * ((∏ y ∈ S, (1 + y)) * (∏ p ∈ us.toFinset, big d m q p) * q ^ (k - us.length)) := by
          rw [← heq]; ring
      _ ≤ D * ((∏ p ∈ us.toFinset, (big d m q p + 1)) * (q + 1) ^ (k - us.length) *
            ∏ y ∈ S, y) := Nat.mul_le_mul_left D hmain
      _ = D * (∏ p ∈ us.toFinset, (big d m q p + 1)) * (q + 1) ^ (k - us.length) *
            ∏ y ∈ S, y := by ring
  unfold tst at ht
  rw [Nat.blt_eq, pm_eq _ us hnd, pm_eq _ us hnd] at ht
  omega

/-- The values `q, q + 2, ...` (`n` of them). -/
def run (f : ℕ → Bool) (q : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => f (q + 2 * i) && ih)

theorem run_sound (f : ℕ → Bool) (q : ℕ) : ∀ n, run f q n = true → ∀ i < n, f (q + 2 * i) = true := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    have e : run f q (n + 1) = (f (q + 2 * n) && run f q n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
    · rw [heq]
      exact h.1
    · exact ih h.2 i hlt

/-- Plain loop over the odd numbers from `s` in `nb` blocks of `32` numbers; a block is skipped,
with everything after it, once `t` succeeds at its first number. When the blocks are exhausted the
result is `e`. -/
def lpS (e : Bool) (t f : ℕ → Bool) (s nb : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) e
    (fun n ih =>
      cond (t (s + 64 * (nb - 1 - n))) true (run f (s + 64 * (nb - 1 - n)) 32 && ih))

theorem lpS_succ (e : Bool) (t f : ℕ → Bool) (s nb n : ℕ) :
    lpS e t f s nb (n + 1) =
      cond (t (s + 64 * (nb - 1 - n))) true (run f (s + 64 * (nb - 1 - n)) 32 &&
        lpS e t f s nb n) := rfl

theorem lpS_sound (e : Bool) (t f : ℕ → Bool) (s nb : ℕ) : ∀ n, n ≤ nb → lpS e t f s nb n = true →
    ∀ x, s + 64 * (nb - n) ≤ x → x % 2 = s % 2 → (e = true → x < s + 64 * nb) →
      (∀ q ≤ x, t q = false) → f x = true := by
  intro n
  induction n with
  | zero =>
    intro _ h x hqx _ hcap _
    have h0 : e = true := h
    have h1 := hcap h0
    omega
  | succ n ih =>
    intro hle h x hqx hpar hcap ht
    rw [lpS_succ] at h
    have hq : s + 64 * (nb - 1 - n) ≤ x := by omega
    rw [ht _ hq, cond_false, Bool.and_eq_true] at h
    by_cases hin : x < s + 64 * (nb - 1 - n) + 64
    · have hi := run_sound f _ 32 h.1 ((x - (s + 64 * (nb - 1 - n))) / 2) (by omega)
      have e2 : s + 64 * (nb - 1 - n) + 2 * ((x - (s + 64 * (nb - 1 - n))) / 2) = x := by omega
      rwa [e2] at hi
    · exact ih (by omega) h.2 x (by omega) hpar hcap ht

/-- Candidate part `q`: recurse, in lowest terms, if it is coprime to `P` and passes the valuation
rule. -/
def cand (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P N D q : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd q P) 1 &&
      Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
    (ih (P * q) (q + 1) (N * q / Nat.gcd (D * (q + 1)) (N * q))
      (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q))) true

theorem cand_ok (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P N D q : ℕ) (h : cand ih P N D q = true)
    (h1 : Nat.gcd q P = 1)
    (h2 : Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q) = 1) :
    ih (P * q) (q + 1) (N * q / Nat.gcd (D * (q + 1)) (N * q))
      (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) = true := by
  unfold cand at h
  rw [h1, h2] at h
  simp only [Nat.beq_refl, Bool.and_self, cond_true] at h
  exact h

/-- The conclusion of a successful candidate. -/
def Next (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P N D x : ℕ) : Prop :=
  ih (P * x) (x + 1) (N * x / Nat.gcd (D * (x + 1)) (N * x))
    (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) = true

/-- Candidates that are powers of the demanded primes. -/
def glA (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ) : Bool :=
  us.all (fun s => gl k N D s (fun q => cond (Nat.ble m q) (cand ih P N D q) true) F s)

theorem glA_ok (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ)
    (h : glA F k ih P m N D us = true) (hus : ∀ p ∈ us, p.Prime) (x : ℕ) (hxpp : IsPrimePow x)
    (hxm : m ≤ x) (hbound : N * x ^ k ≤ (x + 1) ^ k * D) (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (hx : ∃ p ∈ us, ∃ j : ℕ, x = p ^ j) : Next ih P N D x := by
  obtain ⟨p, hpL, j, hxj⟩ := hx
  unfold glA at h
  rw [List.all_eq_true] at h
  have hj : j ≠ 0 := by
    rintro rfl
    rw [hxj, pow_zero] at hxpp
    exact not_isPrimePow_one hxpp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_succ_of_ne_zero hj
  have hp1 : 1 ≤ p := (hus p hpL).one_lt.le
  have hx' : x = p * p ^ i := by rw [hxj, pow_succ']
  have hbound' : N * (p * p ^ i) ^ k ≤ (p * p ^ i + 1) ^ k * D := by
    rw [← hx']
    exact hbound
  have hcf := gl_sound k N D p _ hp1 F p (h p hpL) hp1 i hbound'
  rw [← hx'] at hcf
  simp only [Nat.ble_eq_true_of_le hxm, cond_true] at hcf
  exact cand_ok ih P N D x hcf hc1 hval

/-- Candidates in a plain loop: coprime to the demanded primes, with the prime-power filters. -/
def plS (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D d : ℕ) (us : List ℕ) (c : ℕ) :
    Bool :=
  lpS e (tst d m k N D us)
    (fun q => cond (Nat.beq (Nat.gcd q (pm (fun p => p) us)) 1 && (ppg q &&
        (Nat.beq (Nat.gcd q c) 1 || Nat.beq (c ^ Nat.log2 q % q) 0)))
      (cond (tst d m k N D us q) true (cand ih P N D q)) true)
    (m + 1 - m % 2) nb nb

theorem plS_ok (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D d : ℕ) (us : List ℕ)
    (c : ℕ) (h : plS e nb k ih P m N D d us c = true) (hus : ∀ p ∈ us, p.Prime) (hnd : us.Nodup)
    (x : ℕ) (hcap : e = true → x < m + 1 - m % 2 + 64 * nb) (hxpp : IsPrimePow x) (hxm : m ≤ x)
    (hxodd : x % 2 = 1) (hxn : ∀ p ∈ us, ¬ p ∣ x)
    (ht : ∀ q ≤ x, tst d m k N D us q = false) (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1) :
    Next ih P N D x := by
  unfold plS at h
  have hf := lpS_sound e _ _ (m + 1 - m % 2) nb nb le_rfl h x (by omega) (by omega) hcap ht
  have hcop : Nat.gcd x (pm (fun p => p) us) = 1 := by
    rw [pm_eq _ us hnd]
    refine Nat.coprime_prod_right_iff.mpr (fun p hp => ?_)
    have hpu : p ∈ us := List.mem_toFinset.mp hp
    exact ((hus p hpu).coprime_iff_not_dvd.mpr (hxn p hpu)).symm
  have hc2 : (Nat.beq (Nat.gcd x c) 1 || Nat.beq (c ^ Nat.log2 x % x) 0) = true := by
    have h1 := pf_sound [] c x (by simp) hxpp
    unfold pf at h1
    rw [Bool.and_eq_true] at h1
    exact h1.2
  simp only [hcop, ppg_sound x hxpp, hc2, Nat.beq_refl, Bool.and_self, cond_true,
    ht x le_rfl, cond_false] at hf
  exact cand_ok ih P N D x hf hc1 hval

/-- Candidates that are multiples of the cofactor. -/
def mlA (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D c : ℕ) : Bool :=
  lpcT k N D c
    (fun q => cond (Nat.ble m q && Nat.beq (c ^ Nat.log2 q % q) 0) (cand ih P N D q) true)
    F F

theorem mlA_ok (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D c : ℕ)
    (h : mlA F k ih P m N D c = true) (hcne : c ≠ 1) (x : ℕ)
    (hxpp : IsPrimePow x) (hxm : m ≤ x) (hbound : N * x ^ k ≤ (x + 1) ^ k * D)
    (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (hcx : c ∣ x) : Next ih P N D x := by
  obtain ⟨p, j, hp, _, hpj⟩ := (isPrimePow_nat_iff x).mp hxpp
  have hx0 : 0 < x := by
    rw [← hpj]
    exact pow_pos hp.pos j
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcx hx0
  have hpc : p ∣ c := by
    obtain ⟨i, _, hci⟩ := (Nat.dvd_prime_pow hp).mp (hpj ▸ hcx)
    have hi : i ≠ 0 := by
      rintro rfl
      exact hcne (by rw [hci, pow_zero])
    rw [hci]
    exact dvd_pow_self p hi
  have hmod : c ^ Nat.log2 x % x = 0 := by
    rw [← hpj]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_log p j c hp hpc)
  obtain ⟨t, ht⟩ := hcx
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht
      omega
    · exact h0
  unfold mlA at h
  have hbound' : N * (c * t) ^ k ≤ (c * t + 1) ^ k * D := by
    rw [← ht]
    exact hbound
  have hf := lpcT_sound k N D c _ F hc0 F h le_rfl t (by omega) hbound'
  rw [← ht] at hf
  simp only [Nat.ble_eq_true_of_le hxm, hmod, Nat.beq_refl, Bool.and_self, cond_true] at hf
  exact cand_ok ih P N D x hf hc1 hval

/-- Primes above the table that occur in a numerator of the searches. -/
def BIG : List ℕ := [25537]

theorem BIG_prime : ∀ b ∈ BIG, b.Prime := by
  intro b hb
  simp only [BIG, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  norm_num

/-- The base primes found for a numerator. -/
def nbase (N : ℕ) : List ℕ := units N ++ BIG.filter (fun p => Nat.beq (N % p) 0)

theorem nbase_prime (N b : ℕ) (hb : b ∈ nbase N) : b.Prime := by
  rcases List.mem_append.mp hb with h | h
  · exact (units_spec _ b h).1
  · exact BIG_prime b (List.mem_filter.mp h).1

/-- The numerator, in lowest terms, is a product of `2` and base primes. -/
def smok (N : ℕ) : Bool :=
  Nat.beq (N / Nat.gcd N ((2 * (nbase N).prod) ^ 256)) 1

theorem smok_spec (N : ℕ) (h : smok N = true) (π : ℕ) (hπ : π.Prime) (hd : π ∣ N) :
    π = 2 ∨ π ∈ nbase N := by
  unfold smok at h
  have h1 := Nat.eq_of_beq_eq_true h
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left N ((2 * (nbase N).prod) ^ 256))
  rw [h1, one_mul] at h2
  have h3 : N ∣ (2 * (nbase N).prod) ^ 256 := by
    have h4 := Nat.gcd_dvd_right N ((2 * (nbase N).prod) ^ 256)
    rwa [h2] at h4
  have h5 : π ∣ 2 * (nbase N).prod := hπ.dvd_of_dvd_pow (hd.trans h3)
  rcases (hπ.dvd_mul).mp h5 with h6 | h6
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hπ Nat.prime_two).mp h6)
  · exact Or.inr (mem_of_dvd_prod _ (fun s hs => nbase_prime N s hs) π hπ h6)

/-- Candidates `v - 1` with `v` built from `2`, the demanded primes and the primes of the
numerator `R`. -/
def smA (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D R : ℕ) (us : List ℕ) : Bool :=
  sm F k N D (fun v => cond (Nat.ble m (v - 1) && (ppg (v - 1) && pf us 1 (v - 1)))
      (cand ih P N D (v - 1)) true)
    (2 :: (us ++ nbase R)) 2

theorem smA_ok (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D R : ℕ) (us : List ℕ)
    (h : smA F k ih P m N D R us = true) (hus : ∀ p ∈ us, p.Prime) (x : ℕ) (hxpp : IsPrimePow x)
    (hxm : m ≤ x) (hxodd : x % 2 = 1) (hbound : N * x ^ k ≤ (x + 1) ^ k * D)
    (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (hpr : ∀ π : ℕ, π.Prime → π ∣ x + 1 → π ∈ 2 :: (us ++ nbase R)) :
    Next ih P N D x := by
  unfold smA at h
  have hbs : ∀ b ∈ 2 :: (us ++ nbase R), b.Prime := by
    intro b hb
    rcases List.mem_cons.mp hb with hb2 | hb'
    · rw [hb2]
      exact Nat.prime_two
    · rcases List.mem_append.mp hb' with h1 | h1
      · exact hus b h1
      · exact nbase_prime R b h1
  have h2 : 2 ∣ x + 1 := by omega
  have hbnd : N * (x + 1 - 1) ^ k ≤ (x + 1) ^ k * D := by
    rw [Nat.add_sub_cancel]
    exact hbound
  have hf := sm_sound F k N D _ _ 2 (x + 1) h hbs le_rfl h2 (by omega)
    (fun π hπ hd => hpr π hπ (hd.trans (Nat.div_dvd_of_dvd h2))) hbnd
  simp only [Nat.add_sub_cancel, Nat.ble_eq_true_of_le hxm, ppg_sound x hxpp,
    pf_sound us 1 x hus hxpp, Bool.and_self, cond_true] at hf
  exact cand_ok ih P N D x hf hc1 hval

/-- The rules at a node with at most `k ≥ 2` parts left: `us` are the demanded primes of the
table, `c` is the cofactor of the reduced denominator `d` and `R` the reduced numerator. -/
def node (F : ℕ) (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D d R : ℕ)
    (us : List ℕ) (c : ℕ) : Bool :=
  cond (Nat.blt k (us.length + cond (Nat.beq c 1) 0 1)) true
    (cond (tst d m k N D us m) true
      (cond (Nat.beq c 1)
        (cond (Nat.beq us.length k) (glA F k ih P m N D us)
          (cond (Nat.beq (us.length + 1) k && smok R)
            (glA F k ih P m N D us && smA F k ih P m N D R us)
            (glA F k ih P m N D us && plS e nb k ih P m N D d us c)))
        (cond (Nat.beq (us.length + 1) k) (glA F k ih P m N D us && mlA F k ih P m N D c)
          (glA F k ih P m N D us && plS e nb k ih P m N D d us c))))

theorem node_sound (F : ℕ) (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ)
    (hD : 0 < D)
    (S : Finset ℕ) (hcard : S.card ≤ k) (hmS : ∀ x ∈ S, m ≤ x) (hodd : ∀ x ∈ S, x % 2 = 1)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpp : ∀ x ∈ S, IsPrimePow x)
    (heq : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x)
    (h : node F e nb k ih P m N D (D / Nat.gcd D N) (N / Nat.gcd D N)
      (units (D / Nat.gcd D N))
      (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) = true)
    (x : ℕ) (hxS : x ∈ S) (hxmin : ∀ y ∈ S, x ≤ y)
    (hcap : e = true → x < m + 1 - m % 2 + 64 * nb)
    (hbound : N * x ^ k ≤ (x + 1) ^ k * D) (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (heq' : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) = (N * x) * ∏ y ∈ S.erase x, y) :
    Next ih P N D x := by
  classical
  have hposS : ∀ y ∈ S, 0 < y := fun y hy => by
    have := hodd y hy
    omega
  have hxm : m ≤ x := hmS x hxS
  have hxpp : IsPrimePow x := hpp x hxS
  have hdS : D / Nat.gcd D N ∣ ∏ y ∈ S, y := red_dvd D N _ _ hD heq
  have husP : ∀ p ∈ units (D / Nat.gcd D N), p.Prime ∧ p ∣ D / Nat.gcd D N :=
    fun p hp => units_spec _ p hp
  have hus : ∀ p ∈ units (D / Nat.gcd D N), p.Prime := fun p hp => (husP p hp).1
  have hnd : (units (D / Nat.gcd D N)).Nodup := units_nodup _
  have hlen : (units (D / Nat.gcd D N)).length +
      cond (Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1) 0 1 ≤ S.card := by
    cases hh : Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1
    · rw [cond_false]
      have hc : cof (D / Nat.gcd D N) (units (D / Nat.gcd D N)) ≠ 1 := fun hc => by
        rw [hc] at hh
        exact Bool.noConfusion hh
      exact (demand_cof S hpp hpair hposS _ hdS _ hnd husP _ (cof_dvd _ _) (cof_cop _ _) hc).1
    · rw [cond_true]
      exact (demand S hpp hpair hposS _ hdS _ hnd husP).1
  unfold node at h
  have hblt : Nat.blt k ((units (D / Nat.gcd D N)).length +
      cond (Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1) 0 1) = false := by
    cases hh : Nat.blt k ((units (D / Nat.gcd D N)).length +
        cond (Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1) 0 1)
    · rfl
    · rw [Nat.blt_eq] at hh
      omega
  rw [hblt, cond_false] at h
  have hex : ∀ q : ℕ, (∀ y ∈ S, q ≤ y) →
      tst (D / Nat.gcd D N) m k N D (units (D / Nat.gcd D N)) q = false := by
    intro q hq
    cases hh : tst (D / Nat.gcd D N) m k N D (units (D / Nat.gcd D N)) q
    · rfl
    · exact (excl _ m k N D q _ S hD hpp hpair hmS hq hposS hcard hdS hnd husP heq hh).elim
  rw [hex m hmS, cond_false] at h
  have htx : ∀ q ≤ x, tst (D / Nat.gcd D N) m k N D (units (D / Nat.gcd D N)) q = false :=
    fun q hq => hex q (fun y hy => le_trans hq (hxmin y hy))
  have hgl : glA F k ih P m N D (units (D / Nat.gcd D N)) = true →
      (∃ p ∈ units (D / Nat.gcd D N), p ∣ x) → Next ih P N D x := by
    intro hg ⟨p, hpL, hpx⟩
    obtain ⟨j, hj⟩ := pow_of_dvd x p hxpp (hus p hpL) hpx
    exact glA_ok F k ih P m N D _ hg hus x hxpp hxm hbound hc1 hval ⟨p, hpL, j, hj⟩
  have hplain : ∀ c : ℕ, (glA F k ih P m N D (units (D / Nat.gcd D N)) &&
      plS e nb k ih P m N D (D / Nat.gcd D N) (units (D / Nat.gcd D N)) c) = true →
      Next ih P N D x := by
    intro c hp
    rw [Bool.and_eq_true] at hp
    by_cases hx : ∃ p ∈ units (D / Nat.gcd D N), p ∣ x
    · exact hgl hp.1 hx
    · exact plS_ok e nb k ih P m N D _ _ c hp.2 hus hnd x hcap hxpp hxm (hodd x hxS)
        (fun p hpu hpx => hx ⟨p, hpu, hpx⟩) htx hc1 hval
  cases hc : Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1
  · rw [hc, cond_false] at h
    rw [hc, cond_false] at hlen
    have hcof : cof (D / Nat.gcd D N) (units (D / Nat.gcd D N)) ≠ 1 := fun h1 => by
      rw [h1] at hc
      exact Bool.noConfusion hc
    cases hbeq : Nat.beq ((units (D / Nat.gcd D N)).length + 1) k
    · rw [hbeq, cond_false] at h
      exact hplain _ h
    · rw [hbeq, cond_true, Bool.and_eq_true] at h
      have hk := Nat.eq_of_beq_eq_true hbeq
      obtain ⟨_, hfull⟩ := demand_cof S hpp hpair hposS _ hdS _ hnd husP _ (cof_dvd _ _)
        (cof_cop _ _) hcof
      rcases hfull (by omega) x hxS with hx | hx
      · exact glA_ok F k ih P m N D _ h.1 hus x hxpp hxm hbound hc1 hval hx
      · exact mlA_ok F k ih P m N D _ h.2 hcof x hxpp hxm hbound hc1 hval hx
  · rw [hc, cond_true] at h
    cases hbeq : Nat.beq (units (D / Nat.gcd D N)).length k
    · rw [hbeq, cond_false] at h
      cases hb1 : (Nat.beq ((units (D / Nat.gcd D N)).length + 1) k && smok (N / Nat.gcd D N))
      · rw [hb1, cond_false] at h
        exact hplain _ h
      · rw [hb1, cond_true, Bool.and_eq_true] at h
        rw [Bool.and_eq_true] at hb1
        have hk := Nat.eq_of_beq_eq_true hb1.1
        have hs := hb1.2
        by_cases hx : ∃ p ∈ units (D / Nat.gcd D N), p ∣ x
        · exact hgl h.1 hx
        · have hxn : ∀ p ∈ units (D / Nat.gcd D N), ¬ p ∣ x :=
            fun p hp hpx => hx ⟨p, hp, hpx⟩
          have hlt : (units (D / Nat.gcd D N)).length + 1 ≤ S.card := by
            have hsub : (units (D / Nat.gcd D N)).length ≤ (S.erase x).card := by
              refine (demand (S.erase x) (fun y hy => hpp y (Finset.mem_of_mem_erase hy))
                (fun y hy z hz hyz => hpair y (Finset.mem_of_mem_erase hy) z
                  (Finset.mem_of_mem_erase hz) hyz)
                (fun y hy => hposS y (Finset.mem_of_mem_erase hy)) (∏ y ∈ S.erase x, y) dvd_rfl
                _ hnd (fun p hp => ⟨hus p hp, ?_⟩)).1
              have h1 : p ∣ x * ∏ y ∈ S.erase x, y := by
                rw [Finset.mul_prod_erase S (fun y => y) hxS]
                exact (husP p hp).2.trans hdS
              rcases ((hus p hp).dvd_mul).mp h1 with h2 | h2
              · exact absurd h2 (hxn p hp)
              · exact h2
            rw [Finset.card_erase_of_mem hxS] at hsub
            have hS0 : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
            omega
          have hothers := demand_one S hpp hpair hposS _ hdS _ hnd husP
            (by omega) x hxS hxn
          refine smA_ok F k ih P m N D _ _ h.2 hus x hxpp hxm (hodd x hxS) hbound hc1 hval ?_
          intro π hπ hπx
          have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
          have hDg : D / Nat.gcd D N * Nat.gcd D N = D :=
            Nat.div_mul_cancel (Nat.gcd_dvd_left D N)
          have hNg : N / Nat.gcd D N * Nat.gcd D N = N :=
            Nat.div_mul_cancel (Nat.gcd_dvd_right D N)
          have e1 : Nat.gcd D N *
              ((∏ y ∈ S.erase x, (1 + y)) * (D / Nat.gcd D N) * (x + 1)) =
              Nat.gcd D N * (N / Nat.gcd D N * x * ∏ y ∈ S.erase x, y) := by
            calc Nat.gcd D N * ((∏ y ∈ S.erase x, (1 + y)) * (D / Nat.gcd D N) * (x + 1))
                = (∏ y ∈ S.erase x, (1 + y)) *
                    ((D / Nat.gcd D N * Nat.gcd D N) * (x + 1)) := by ring
              _ = (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) := by rw [hDg]
              _ = (N * x) * ∏ y ∈ S.erase x, y := heq'
              _ = ((N / Nat.gcd D N * Nat.gcd D N) * x) * ∏ y ∈ S.erase x, y := by rw [hNg]
              _ = Nat.gcd D N * (N / Nat.gcd D N * x * ∏ y ∈ S.erase x, y) := by ring
          have e2 := Nat.eq_of_mul_eq_mul_left hg e1
          have e3 : x + 1 ∣ x * (N / Nat.gcd D N * ∏ y ∈ S.erase x, y) := by
            have e3' := Dvd.intro_left _ e2
            rwa [show N / Nat.gcd D N * x * ∏ y ∈ S.erase x, y =
              x * (N / Nat.gcd D N * ∏ y ∈ S.erase x, y) by ring] at e3'
          have hcop : Nat.Coprime (x + 1) x := by
            have g1 : Nat.gcd (x + 1) x ∣ x + 1 := Nat.gcd_dvd_left _ _
            have g2 : Nat.gcd (x + 1) x ∣ x := Nat.gcd_dvd_right _ _
            exact Nat.dvd_one.mp ((Nat.dvd_add_right g2).mp g1)
          have e4 : x + 1 ∣ N / Nat.gcd D N * ∏ y ∈ S.erase x, y :=
            hcop.dvd_of_dvd_mul_left e3
          rcases (hπ.dvd_mul).mp (hπx.trans e4) with h5 | h5
          · rcases smok_spec _ hs π hπ h5 with h6 | h6
            · rw [h6]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h6)
          · obtain ⟨y, hy, hπy⟩ := (Prime.dvd_finset_prod_iff hπ.prime _).mp h5
            obtain ⟨p, hpL, j, hyj⟩ := hothers y hy
            rw [hyj] at hπy
            have hπp : π = p := prime_of_dvd_pow π p j hπ (hus p hpL) hπy
            rw [hπp]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hpL)
    · rw [hbeq, cond_true] at h
      have hk := Nat.eq_of_beq_eq_true hbeq
      rw [hc, cond_true] at hlen
      obtain ⟨_, hfull⟩ := demand S hpp hpair hposS _ hdS _ hnd husP
      exact glA_ok F k ih P m N D _ h hus x hxpp hxm hbound hc1 hval
        (hfull (by omega) x hxS)

/-- Last part `e = D / (N - D)`, from the linear equation `(1 + e) D = N e`: fails only if it is a
possible prime power, at least `m` and coprime to `P`. -/
def last (P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)) &&
      Nat.beq (Nat.gcd (D / (N - D)) P) 1)
    (!(ppg (D / (N - D)))) true

theorem last_sound (P m N D : ℕ) (hL : last P m N D = true) (hD : 0 < D) (e : ℕ)
    (hme : m ≤ e) (h : (1 + e) * D = N * e) (hc : Nat.Coprime e P) (he : IsPrimePow e) :
    False := by
  have hND : D < N := by
    have h1 := he.one_lt
    nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold last at hL
  rw [hs, hdiv, hmod, blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  have hfin : (!(ppg e)) = true := by simpa using hL
  rw [ppg_sound e he] at hfin
  exact Bool.noConfusion hfin

/-- One level of the search with at most `r + 1` parts left; the recursive calls go through `g`.
The plain loop is complete when `e = false` and restricted to the first `nb` blocks when
`e = true`. -/
def body (F : ℕ) (e : Bool) (nb r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) : Bool :=
  cond (Nat.ble N D) (!(Nat.beq N D))
    (cond (Nat.beq (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) 0) true
      (cond (Nat.beq (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) 1) (last P m N D)
        (node F e nb (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) g P m N D
          (D / Nat.gcd D N) (N / Nat.gcd D N) (units (D / Nat.gcd D N))
          (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))))))

/-- The search with at most `r` odd prime-power parts left, all at least `m` and coprime to `P`,
whose shifted product over their product must equal `N / D`. It returns `true` only if there is no
solution. -/
def srch (F : ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ N D => !(Nat.beq N D))
    (fun r ih P m N D => body F false F r ih P m N D) r

theorem srch_zero (F P m N D : ℕ) : srch F 0 P m N D = !(Nat.beq N D) := rfl

theorem srch_succ (F r P m N D : ℕ) :
    srch F (r + 1) P m N D = body F false F r (srch F r) P m N D := rfl

/-- What a state with at most `r` parts left must guarantee: there is no solution. -/
def Good (r P m N D : ℕ) : Prop :=
  0 < D → ∀ S : Finset ℕ, S.card ≤ r → (∀ x ∈ S, m ≤ x) → (∀ x ∈ S, x % 2 = 1) →
    (∀ x ∈ S, Nat.Coprime x P) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) →
    (∀ x ∈ S, IsPrimePow x) →
    (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x → False

theorem not_beq_false (N D : ℕ) (h : (!(Nat.beq N D)) = true) : N ≠ D := by
  intro he
  rw [he, Nat.beq_refl] at h
  exact Bool.noConfusion h

/-- One level of the search is sound, whatever function `g` makes the recursive calls, as long
as `g` is sound. With `e = true` only the solutions with a part in the range are covered. -/
theorem step_sound (F : ℕ) (e : Bool) (nb r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m N D : ℕ, g P m N D = true → Good r P m N D) (P m N D : ℕ)
    (h : body F e nb r g P m N D = true) (hD : 0 < D) (S : Finset ℕ)
    (hcard : S.card ≤ r + 1) (hmS : ∀ x ∈ S, m ≤ x) (hodd : ∀ x ∈ S, x % 2 = 1)
    (hcopP : ∀ x ∈ S, Nat.Coprime x P) (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (hpp : ∀ x ∈ S, IsPrimePow x) (heq : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x)
    (hcap : e = true → ∃ x ∈ S, x < m + 1 - m % 2 + 64 * nb) : False := by
  have hposS : ∀ x ∈ S, 0 < x := fun x hx => by
    have := hodd x hx
    omega
  have hprod_pos : 0 < ∏ x ∈ S, x := Finset.prod_pos hposS
  unfold body at h
  cases hble : Nat.ble N D
  swap
  · rw [hble, cond_true] at h
    have hne := not_beq_false N D h
    have hle : N ≤ D := Nat.le_of_ble_eq_true hble
    rcases S.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one] at heq
      exact hne heq.symm
    · have h1 : ∏ x ∈ S, x < ∏ x ∈ S, (1 + x) :=
        Finset.prod_lt_prod_of_nonempty hposS (fun x _ => by omega) h0
      have h2 : N * ∏ x ∈ S, x ≤ D * ∏ x ∈ S, x := Nat.mul_le_mul_right _ hle
      have h3 : D * ∏ x ∈ S, x < D * ∏ x ∈ S, (1 + x) := Nat.mul_lt_mul_of_pos_left h1 hD
      have h4 : (∏ x ∈ S, (1 + x)) * D = D * ∏ x ∈ S, (1 + x) := Nat.mul_comm _ _
      omega
  rw [hble, cond_false] at h
  have hND : D < N := by
    by_contra hcon
    rw [Nat.ble_eq_true_of_le (by omega : N ≤ D)] at hble
    exact Bool.noConfusion hble
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one] at heq
      omega
    · exact h0
  have h2pow : 2 ^ S.card ∣ ∏ x ∈ S, (1 + x) := by
    have h2c : ∏ _x ∈ S, 2 ∣ ∏ x ∈ S, (1 + x) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun x hx => by
        have := hodd x hx
        omega)
    rwa [Finset.prod_const] at h2c
  have hoddprod : (∏ x ∈ S, x) % 2 = 1 :=
    Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
      (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
        rw [Nat.mul_mod, ha, hb])
      (show 1 % 2 = 1 by rfl) (fun x hx => hodd x hx)
  have hgcd : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have heqR : (∏ x ∈ S, (1 + x)) * (D / Nat.gcd D N) = (N / Nat.gcd D N) * ∏ x ∈ S, x := by
    refine Nat.eq_of_mul_eq_mul_left hgcd ?_
    have hDg : D / Nat.gcd D N * Nat.gcd D N = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D N)
    have hNg : N / Nat.gcd D N * Nat.gcd D N = N := Nat.div_mul_cancel (Nat.gcd_dvd_right D N)
    calc Nat.gcd D N * ((∏ x ∈ S, (1 + x)) * (D / Nat.gcd D N))
        = (∏ x ∈ S, (1 + x)) * (D / Nat.gcd D N * Nat.gcd D N) := by ring
      _ = N * ∏ x ∈ S, x := by rw [hDg, heq]
      _ = (N / Nat.gcd D N * Nat.gcd D N) * ∏ x ∈ S, x := by rw [hNg]
      _ = Nat.gcd D N * (N / Nat.gcd D N * ∏ x ∈ S, x) := by ring
  have h2N : 2 ^ S.card ∣ N / Nat.gcd D N := by
    have h1 : 2 ^ S.card ∣ (N / Nat.gcd D N) * ∏ x ∈ S, x := by
      rw [← heqR]
      exact h2pow.mul_right _
    have h2 : Nat.Coprime (2 ^ S.card) (∏ x ∈ S, x) := by
      refine Nat.Coprime.pow_left _ ?_
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact h2.dvd_of_dvd_mul_right h1
  have hk : S.card ≤ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (Nat.gcd_dvd_right (N / Nat.gcd D N) (2 ^ (r + 1)))
    have h1 : 2 ^ S.card ∣ 2 ^ j := by
      rw [← hj]
      exact Nat.dvd_gcd h2N (pow_dvd_pow 2 hcard)
    have h2 : S.card ≤ j := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h1
    rw [hj, Nat.log2_two_pow]
    exact h2
  have hkr : Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) ≤ r + 1 := by
    obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (Nat.gcd_dvd_right (N / Nat.gcd D N) (2 ^ (r + 1)))
    rw [hj, Nat.log2_two_pow]
    exact hjle
  have hS0 : 0 < S.card := Finset.card_pos.mpr hne
  have hb0 : Nat.beq (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) 0 = false := by
    cases hh : Nat.beq (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hh) (by omega)
  rw [hb0, cond_false] at h
  obtain ⟨x, hxS, hxmin⟩ : ∃ x ∈ S, ∀ y ∈ S, x ≤ y :=
    ⟨S.min' hne, Finset.min'_mem S hne, fun y hy => Finset.min'_le S y hy⟩
  have hsplit1 : (1 + x) * ∏ y ∈ S.erase x, (1 + y) = ∏ y ∈ S, (1 + y) :=
    Finset.mul_prod_erase S (fun y => 1 + y) hxS
  have hsplit2 : x * ∏ y ∈ S.erase x, y = ∏ y ∈ S, y :=
    Finset.mul_prod_erase S (fun y => y) hxS
  have hxm : m ≤ x := hmS x hxS
  cases hb1 : Nat.beq (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) 1
  swap
  · rw [hb1, cond_true] at h
    have h1 := Nat.eq_of_beq_eq_true hb1
    have hc1 : S.card = 1 := by omega
    have hSx : S.erase x = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hxS, hc1]
    rw [hSx, Finset.prod_empty, mul_one] at hsplit1 hsplit2
    rw [← hsplit1, ← hsplit2] at heq
    exact last_sound P m N D h hD x hxm heq (hcopP x hxS) (hpp x hxS)
  rw [hb1, cond_false] at h
  have hratio := ratio_pad S x (Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1)))) hxmin hk
  have hbound : N * x ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) ≤
      (x + 1) ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) * D := by
    refine Nat.le_of_mul_le_mul_right (c := ∏ y ∈ S, y) ?_ hprod_pos
    calc N * x ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) * ∏ y ∈ S, y
        = (N * ∏ y ∈ S, y) * x ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) := by ring
      _ = (∏ y ∈ S, (1 + y)) * x ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) * D := by
          rw [← heq]; ring
      _ ≤ (x + 1) ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) * (∏ y ∈ S, y) * D :=
          Nat.mul_le_mul_right _ hratio
      _ = (x + 1) ^ Nat.log2 (Nat.gcd (N / Nat.gcd D N) (2 ^ (r + 1))) * D *
            ∏ y ∈ S, y := by ring
  have hc1 : Nat.gcd x P = 1 := hcopP x hxS
  have heq' : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) =
      (N * x) * ∏ y ∈ S.erase x, y := by
    have h' := heq
    rw [← hsplit1, ← hsplit2] at h'
    calc (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1))
        = (1 + x) * (∏ y ∈ S.erase x, (1 + y)) * D := by ring
      _ = N * (x * ∏ y ∈ S.erase x, y) := h'
      _ = (N * x) * ∏ y ∈ S.erase x, y := by ring
  have hcopE : Nat.Coprime (∏ y ∈ S.erase x, y) (P * x) :=
    Nat.coprime_prod_left_iff.mpr (fun y hy =>
      Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
        (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
  have hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1 :=
    Nat.Coprime.coprime_dvd_left
      (red_dvd (D * (x + 1)) (N * x) _ _ (Nat.mul_pos hD (by omega)) heq') hcopE
  have hxcap : e = true → x < m + 1 - m % 2 + 64 * nb := fun he => by
    obtain ⟨x0, hx0S, hx0⟩ := hcap he
    have := hxmin x0 hx0S
    omega
  have hf : Next g P N D x :=
    node_sound F e nb _ g P m N D hD S hk hmS hodd hpair hpp heq h x hxS hxmin hxcap
      hbound hc1 hval heq'
  have hG := hg _ _ _ _ hf
  unfold Good at hG
  have hg2 : 0 < Nat.gcd (D * (x + 1)) (N * x) :=
    Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hD (by omega))
  have hD2 : 0 < D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD (by omega)) (Nat.gcd_dvd_left _ _)) hg2
  have heq2 : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) =
      (N * x / Nat.gcd (D * (x + 1)) (N * x)) * ∏ y ∈ S.erase x, y := by
    refine Nat.eq_of_mul_eq_mul_left hg2 ?_
    have hDg : D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x) * Nat.gcd (D * (x + 1)) (N * x) =
        D * (x + 1) := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hNg : N * x / Nat.gcd (D * (x + 1)) (N * x) * Nat.gcd (D * (x + 1)) (N * x) =
        N * x := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    calc Nat.gcd (D * (x + 1)) (N * x) * ((∏ y ∈ S.erase x, (1 + y)) *
          (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)))
        = (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x) *
            Nat.gcd (D * (x + 1)) (N * x)) := by ring
      _ = (N * x) * ∏ y ∈ S.erase x, y := by rw [hDg, heq']
      _ = (N * x / Nat.gcd (D * (x + 1)) (N * x) * Nat.gcd (D * (x + 1)) (N * x)) *
            ∏ y ∈ S.erase x, y := by rw [hNg]
      _ = Nat.gcd (D * (x + 1)) (N * x) * (N * x / Nat.gcd (D * (x + 1)) (N * x) *
            ∏ y ∈ S.erase x, y) := by ring
  have hcardE : (S.erase x).card ≤ r := by
    rw [Finset.card_erase_of_mem hxS]
    omega
  exact hG hD2 (S.erase x) hcardE
    (fun y hy => by
      have hyS := Finset.mem_of_mem_erase hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have := hxmin y hyS
      omega)
    (fun y hy => hodd y (Finset.mem_of_mem_erase hy))
    (fun y hy => Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
      (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
    (fun y hy z hz hyz =>
      hpair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
    (fun y hy => hpp y (Finset.mem_of_mem_erase hy))
    heq2

theorem srch_good (F : ℕ) : ∀ (r P m N D : ℕ), srch F r P m N D = true → Good r P m N D := by
  intro r
  induction r with
  | zero =>
    intro P m N D h
    unfold Good
    intro _ S hcard _ _ _ _ _ heq
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [h0, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one] at heq
    rw [srch_zero] at h
    exact not_beq_false N D h heq.symm
  | succ r ih =>
    intro P m N D h
    unfold Good
    intro hD S hcard hmS hodd hcopP hpair hpp heq
    rw [srch_succ] at h
    exact step_sound F false F r (srch F r) ih P m N D h hD S hcard hmS hodd hcopP hpair
      hpp heq (fun hc => Bool.noConfusion hc)

/-- A complete level whose recursive calls are sound. -/
theorem node_good (F r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m N D : ℕ, g P m N D = true → Good r P m N D) (P m N D : ℕ)
    (h : body F false F r g P m N D = true) : Good (r + 1) P m N D := by
  unfold Good
  intro hD S hcard hmS hodd hcopP hpair hpp heq
  exact step_sound F false F r g hg P m N D h hD S hcard hmS hodd hcopP hpair hpp heq
    (fun hc => Bool.noConfusion hc)

/-- A level restricted to a range of the smallest part, together with the same state from the end
of the range on. -/
theorem range_good (F nb r m' : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m N D : ℕ, g P m N D = true → Good r P m N D) (P m N D : ℕ)
    (hm' : m' = m + 1 - m % 2 + 64 * nb)
    (h : body F true nb r g P m N D = true) (hnext : Good (r + 1) P m' N D) :
    Good (r + 1) P m N D := by
  unfold Good at hnext ⊢
  intro hD S hcard hmS hodd hcopP hpair hpp heq
  by_cases hc : ∃ x ∈ S, x < m + 1 - m % 2 + 64 * nb
  · exact step_sound F true nb r g hg P m N D h hD S hcard hmS hodd hcopP hpair hpp heq
      (fun _ => hc)
  · exact hnext hD S hcard (fun x hx => by
      by_contra hlt
      exact hc ⟨x, hx, by omega⟩) hodd hcopP hpair hpp heq

/-- The recursive call with a list of states that are proved separately. -/
def ihT (F r : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (P m N D : ℕ) : Bool :=
  cond (L.any (fun st =>
      Nat.beq st.1 P && (Nat.beq st.2.1 m && (Nat.beq st.2.2.1 N && Nat.beq st.2.2.2 D))))
    true (srch F r P m N D)

theorem ihT_good (F r : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hL : ∀ st ∈ L, Good r st.1 st.2.1 st.2.2.1 st.2.2.2) (P m N D : ℕ)
    (h : ihT F r L P m N D = true) : Good r P m N D := by
  unfold ihT at h
  cases hany : L.any (fun st =>
      Nat.beq st.1 P && (Nat.beq st.2.1 m && (Nat.beq st.2.2.1 N && Nat.beq st.2.2.2 D)))
  · rw [hany, cond_false] at h
    exact srch_good F r P m N D h
  · rw [List.any_eq_true] at hany
    obtain ⟨st, hmem, hc⟩ := hany
    simp only [Bool.and_eq_true] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hg := hL st hmem
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4] at hg
    exact hg

theorem hL_nil (r : ℕ) :
    ∀ st ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good r st.1 st.2.1 st.2.2.1 st.2.2.2 :=
  fun _ h => by simp at h

theorem hL_cons (r P m N D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (h1 : Good r P m N D)
    (h2 : ∀ st ∈ L, Good r st.1 st.2.1 st.2.2.1 st.2.2.2) :
    ∀ st ∈ (P, m, N, D) :: L, Good r st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  intro st hst
  rcases List.mem_cons.mp hst with rfl | h
  · exact h1
  · exact h2 st h

/- ## The pieces of the search -/

set_option maxHeartbeats 0 in
theorem cg1 : body 100000 false 100000 7 (ihT 100000 7 []) 210373383707934720 95171 115093981808 115091520277 = true := by
  decide +kernel

theorem g1 : Good 8 210373383707934720 95171 115093981808 115091520277 :=
  node_good 100000 7 _ (ihT_good 100000 7 _ (hL_nil 7)) 210373383707934720 95171 115093981808 115091520277 cg1

set_option maxHeartbeats 0 in
theorem cg2 : body 100000 true 182 7 (ihT 100000 7 []) 210373383707934720 83522 115093981808 115091520277 = true := by
  decide +kernel

theorem g2 : Good 8 210373383707934720 83522 115093981808 115091520277 :=
  range_good 100000 182 7 95171 _ (ihT_good 100000 7 _ (hL_nil 7)) 210373383707934720 83522 115093981808 115091520277 (by norm_num) cg2 g1

set_option maxHeartbeats 0 in
theorem cg3 : body 100000 false 100000 8 (ihT 100000 8 []) 2518808248320 143443 46852832 46851269 = true := by
  decide +kernel

theorem g3 : Good 9 2518808248320 143443 46852832 46851269 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 143443 46852832 46851269 cg3

set_option maxHeartbeats 0 in
theorem cg4 : body 100000 true 147 8 (ihT 100000 8 []) 2518808248320 134035 46852832 46851269 = true := by
  decide +kernel

theorem g4 : Good 9 2518808248320 134035 46852832 46851269 :=
  range_good 100000 147 8 143443 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 134035 46852832 46851269 (by norm_num) cg4 g3

set_option maxHeartbeats 0 in
theorem cg5 : body 100000 true 145 8 (ihT 100000 8 []) 2518808248320 124755 46852832 46851269 = true := by
  decide +kernel

theorem g5 : Good 9 2518808248320 124755 46852832 46851269 :=
  range_good 100000 145 8 134035 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 124755 46852832 46851269 (by norm_num) cg5 g4

set_option maxHeartbeats 0 in
theorem cg6 : body 100000 true 146 8 (ihT 100000 8 []) 2518808248320 115411 46852832 46851269 = true := by
  decide +kernel

theorem g6 : Good 9 2518808248320 115411 46852832 46851269 :=
  range_good 100000 146 8 124755 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 115411 46852832 46851269 (by norm_num) cg6 g5

set_option maxHeartbeats 0 in
theorem cg7 : body 100000 true 148 8 (ihT 100000 8 []) 2518808248320 105939 46852832 46851269 = true := by
  decide +kernel

theorem g7 : Good 9 2518808248320 105939 46852832 46851269 :=
  range_good 100000 148 8 115411 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 105939 46852832 46851269 (by norm_num) cg7 g6

set_option maxHeartbeats 0 in
theorem cg8 : body 100000 true 146 8 (ihT 100000 8 []) 2518808248320 96595 46852832 46851269 = true := by
  decide +kernel

theorem g8 : Good 9 2518808248320 96595 46852832 46851269 :=
  range_good 100000 146 8 105939 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 96595 46852832 46851269 (by norm_num) cg8 g7

set_option maxHeartbeats 0 in
theorem cg9 : body 100000 true 143 8 (ihT 100000 8 []) 2518808248320 87443 46852832 46851269 = true := by
  decide +kernel

theorem g9 : Good 9 2518808248320 87443 46852832 46851269 :=
  range_good 100000 143 8 96595 _ (ihT_good 100000 8 _ (hL_nil 8)) 2518808248320 87443 46852832 46851269 (by norm_num) cg9 g8

set_option maxHeartbeats 0 in
theorem cg10 : body 100000 true 124 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 79507 46852832 46851269 = true := by
  decide +kernel

theorem g10 : Good 9 2518808248320 79507 46852832 46851269 :=
  range_good 100000 124 8 87443 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 79507 46852832 46851269 (by norm_num) cg10 g9

set_option maxHeartbeats 0 in
theorem cg11 : body 100000 true 116 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 72083 46852832 46851269 = true := by
  decide +kernel

theorem g11 : Good 9 2518808248320 72083 46852832 46851269 :=
  range_good 100000 116 8 79507 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 72083 46852832 46851269 (by norm_num) cg11 g10

set_option maxHeartbeats 0 in
theorem cg12 : body 100000 true 111 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 64979 46852832 46851269 = true := by
  decide +kernel

theorem g12 : Good 9 2518808248320 64979 46852832 46851269 :=
  range_good 100000 111 8 72083 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 64979 46852832 46851269 (by norm_num) cg12 g11

set_option maxHeartbeats 0 in
theorem cg13 : body 100000 true 108 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 58067 46852832 46851269 = true := by
  decide +kernel

theorem g13 : Good 9 2518808248320 58067 46852832 46851269 :=
  range_good 100000 108 8 64979 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 58067 46852832 46851269 (by norm_num) cg13 g12

set_option maxHeartbeats 0 in
theorem cg14 : body 100000 true 91 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 52243 46852832 46851269 = true := by
  decide +kernel

theorem g14 : Good 9 2518808248320 52243 46852832 46851269 :=
  range_good 100000 91 8 58067 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 52243 46852832 46851269 (by norm_num) cg14 g13

set_option maxHeartbeats 0 in
theorem cg15 : body 100000 true 86 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 46739 46852832 46851269 = true := by
  decide +kernel

theorem g15 : Good 9 2518808248320 46739 46852832 46851269 :=
  range_good 100000 86 8 52243 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 46739 46852832 46851269 (by norm_num) cg15 g14

set_option maxHeartbeats 0 in
theorem cg16 : body 100000 true 100 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 40339 46852832 46851269 = true := by
  decide +kernel

theorem g16 : Good 9 2518808248320 40339 46852832 46851269 :=
  range_good 100000 100 8 46739 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 40339 46852832 46851269 (by norm_num) cg16 g15

set_option maxHeartbeats 0 in
theorem cg17 : body 100000 true 85 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 34899 46852832 46851269 = true := by
  decide +kernel

theorem g17 : Good 9 2518808248320 34899 46852832 46851269 :=
  range_good 100000 85 8 40339 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 34899 46852832 46851269 (by norm_num) cg17 g16

set_option maxHeartbeats 0 in
theorem cg18 : body 100000 true 56 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 31315 46852832 46851269 = true := by
  decide +kernel

theorem g18 : Good 9 2518808248320 31315 46852832 46851269 :=
  range_good 100000 56 8 34899 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 31315 46852832 46851269 (by norm_num) cg18 g17

set_option maxHeartbeats 0 in
theorem cg19 : body 100000 true 18 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 30163 46852832 46851269 = true := by
  decide +kernel

theorem g19 : Good 9 2518808248320 30163 46852832 46851269 :=
  range_good 100000 18 8 31315 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 30163 46852832 46851269 (by norm_num) cg19 g18

set_option maxHeartbeats 0 in
theorem cg20 : body 100000 true 146 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 20819 46852832 46851269 = true := by
  decide +kernel

theorem g20 : Good 9 2518808248320 20819 46852832 46851269 :=
  range_good 100000 146 8 30163 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 20819 46852832 46851269 (by norm_num) cg20 g19

set_option maxHeartbeats 0 in
theorem cg21 : body 100000 true 151 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 11155 46852832 46851269 = true := by
  decide +kernel

theorem g21 : Good 9 2518808248320 11155 46852832 46851269 :=
  range_good 100000 151 8 20819 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 11155 46852832 46851269 (by norm_num) cg21 g20

set_option maxHeartbeats 0 in
theorem cg22 : body 100000 true 148 8 (ihT 100000 8 [(210373383707934720, 83522, 115093981808, 115091520277)]) 2518808248320 1682 46852832 46851269 = true := by
  decide +kernel

theorem g22 : Good 9 2518808248320 1682 46852832 46851269 :=
  range_good 100000 148 8 11155 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g2 (hL_nil 8))) 2518808248320 1682 46852832 46851269 (by norm_num) cg22 g21

set_option maxHeartbeats 0 in
theorem cg23 : body 100000 false 100000 8 (ihT 100000 8 []) 2608712171520 88847 55712 55709 = true := by
  decide +kernel

theorem g23 : Good 9 2608712171520 88847 55712 55709 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 88847 55712 55709 cg23

set_option maxHeartbeats 0 in
theorem cg24 : body 100000 true 173 8 (ihT 100000 8 []) 2608712171520 77775 55712 55709 = true := by
  decide +kernel

theorem g24 : Good 9 2608712171520 77775 55712 55709 :=
  range_good 100000 173 8 88847 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 77775 55712 55709 (by norm_num) cg24 g23

set_option maxHeartbeats 0 in
theorem cg25 : body 100000 true 178 8 (ihT 100000 8 []) 2608712171520 66383 55712 55709 = true := by
  decide +kernel

theorem g25 : Good 9 2608712171520 66383 55712 55709 :=
  range_good 100000 178 8 77775 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 66383 55712 55709 (by norm_num) cg25 g24

set_option maxHeartbeats 0 in
theorem cg26 : body 100000 true 173 8 (ihT 100000 8 []) 2608712171520 55311 55712 55709 = true := by
  decide +kernel

theorem g26 : Good 9 2608712171520 55311 55712 55709 :=
  range_good 100000 173 8 66383 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 55311 55712 55709 (by norm_num) cg26 g25

set_option maxHeartbeats 0 in
theorem cg27 : body 100000 true 153 8 (ihT 100000 8 []) 2608712171520 45519 55712 55709 = true := by
  decide +kernel

theorem g27 : Good 9 2608712171520 45519 55712 55709 :=
  range_good 100000 153 8 55311 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 45519 55712 55709 (by norm_num) cg27 g26

set_option maxHeartbeats 0 in
theorem cg28 : body 100000 true 137 8 (ihT 100000 8 []) 2608712171520 36751 55712 55709 = true := by
  decide +kernel

theorem g28 : Good 9 2608712171520 36751 55712 55709 :=
  range_good 100000 137 8 45519 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 36751 55712 55709 (by norm_num) cg28 g27

set_option maxHeartbeats 0 in
theorem cg29 : body 100000 true 124 8 (ihT 100000 8 []) 2608712171520 28815 55712 55709 = true := by
  decide +kernel

theorem g29 : Good 9 2608712171520 28815 55712 55709 :=
  range_good 100000 124 8 36751 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 28815 55712 55709 (by norm_num) cg29 g28

set_option maxHeartbeats 0 in
theorem cg30 : body 100000 true 107 8 (ihT 100000 8 []) 2608712171520 21967 55712 55709 = true := by
  decide +kernel

theorem g30 : Good 9 2608712171520 21967 55712 55709 :=
  range_good 100000 107 8 28815 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 21967 55712 55709 (by norm_num) cg30 g29

set_option maxHeartbeats 0 in
theorem cg31 : body 100000 true 140 8 (ihT 100000 8 []) 2608712171520 13007 55712 55709 = true := by
  decide +kernel

theorem g31 : Good 9 2608712171520 13007 55712 55709 :=
  range_good 100000 140 8 21967 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 13007 55712 55709 (by norm_num) cg31 g30

set_option maxHeartbeats 0 in
theorem cg32 : body 100000 true 176 8 (ihT 100000 8 []) 2608712171520 1742 55712 55709 = true := by
  decide +kernel

theorem g32 : Good 9 2608712171520 1742 55712 55709 :=
  range_good 100000 176 8 13007 _ (ihT_good 100000 8 _ (hL_nil 8)) 2608712171520 1742 55712 55709 (by norm_num) cg32 g31

set_option maxHeartbeats 0 in
theorem cg33 : body 100000 false 100000 9 (ihT 100000 9 []) 1498398720 7621 55744 55709 = true := by
  decide +kernel

theorem g33 : Good 10 1498398720 7621 55744 55709 :=
  node_good 100000 9 _ (ihT_good 100000 9 _ (hL_nil 9)) 1498398720 7621 55744 55709 cg33

set_option maxHeartbeats 0 in
theorem cg34 : body 100000 true 78 9 (ihT 100000 9 []) 1498398720 2629 55744 55709 = true := by
  decide +kernel

theorem g34 : Good 10 1498398720 2629 55744 55709 :=
  range_good 100000 78 9 7621 _ (ihT_good 100000 9 _ (hL_nil 9)) 1498398720 2629 55744 55709 (by norm_num) cg34 g33

set_option maxHeartbeats 0 in
theorem cg35 : body 100000 true 40 9 (ihT 100000 9 [(2518808248320, 1682, 46852832, 46851269), (2608712171520, 1742, 55712, 55709)]) 1498398720 68 55744 55709 = true := by
  decide +kernel

theorem g35 : Good 10 1498398720 68 55744 55709 :=
  range_good 100000 40 9 2629 _ (ihT_good 100000 9 _ (hL_cons 9 _ _ _ _ _ g22 (hL_cons 9 _ _ _ _ _ g32 (hL_nil 9)))) 1498398720 68 55744 55709 (by norm_num) cg35 g34

set_option maxHeartbeats 0 in
theorem cg36 : body 100000 false 100000 8 (ihT 100000 8 []) 1373002874880 3467 1761344 1760201 = true := by
  decide +kernel

theorem g36 : Good 9 1373002874880 3467 1761344 1760201 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 1373002874880 3467 1761344 1760201 cg36

set_option maxHeartbeats 0 in
theorem cg37 : body 100000 true 41 8 (ihT 100000 8 []) 1373002874880 842 1761344 1760201 = true := by
  decide +kernel

theorem g37 : Good 9 1373002874880 842 1761344 1760201 :=
  range_good 100000 41 8 3467 _ (ihT_good 100000 8 _ (hL_nil 8)) 1373002874880 842 1761344 1760201 (by norm_num) cg37 g36

set_option maxHeartbeats 0 in
theorem cg38 : body 100000 false 100000 8 (ihT 100000 8 []) 942000783360 47939 35044672 35040961 = true := by
  decide +kernel

theorem g38 : Good 9 942000783360 47939 35044672 35040961 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 942000783360 47939 35044672 35040961 cg38

set_option maxHeartbeats 0 in
theorem cg39 : body 100000 true 178 8 (ihT 100000 8 []) 942000783360 36547 35044672 35040961 = true := by
  decide +kernel

theorem g39 : Good 9 942000783360 36547 35044672 35040961 :=
  range_good 100000 178 8 47939 _ (ihT_good 100000 8 _ (hL_nil 8)) 942000783360 36547 35044672 35040961 (by norm_num) cg39 g38

set_option maxHeartbeats 0 in
theorem cg40 : body 100000 true 167 8 (ihT 100000 8 []) 942000783360 25859 35044672 35040961 = true := by
  decide +kernel

theorem g40 : Good 9 942000783360 25859 35044672 35040961 :=
  range_good 100000 167 8 36547 _ (ihT_good 100000 8 _ (hL_nil 8)) 942000783360 25859 35044672 35040961 (by norm_num) cg40 g39

set_option maxHeartbeats 0 in
theorem cg41 : body 100000 true 119 8 (ihT 100000 8 []) 942000783360 18243 35044672 35040961 = true := by
  decide +kernel

theorem g41 : Good 9 942000783360 18243 35044672 35040961 :=
  range_good 100000 119 8 25859 _ (ihT_good 100000 8 _ (hL_nil 8)) 942000783360 18243 35044672 35040961 (by norm_num) cg41 g40

set_option maxHeartbeats 0 in
theorem cg42 : body 100000 true 114 8 (ihT 100000 8 []) 942000783360 10947 35044672 35040961 = true := by
  decide +kernel

theorem g42 : Good 9 942000783360 10947 35044672 35040961 :=
  range_good 100000 114 8 18243 _ (ihT_good 100000 8 _ (hL_nil 8)) 942000783360 10947 35044672 35040961 (by norm_num) cg42 g41

set_option maxHeartbeats 0 in
theorem cg43 : body 100000 true 162 8 (ihT 100000 8 []) 942000783360 578 35044672 35040961 = true := by
  decide +kernel

theorem g43 : Good 9 942000783360 578 35044672 35040961 :=
  range_good 100000 162 8 10947 _ (ihT_good 100000 8 _ (hL_nil 8)) 942000783360 578 35044672 35040961 (by norm_num) cg43 g42

set_option maxHeartbeats 0 in
theorem cg44 : body 100000 false 100000 8 (ihT 100000 8 []) 1000773795840 22055 37231168 37223443 = true := by
  decide +kernel

theorem g44 : Good 9 1000773795840 22055 37231168 37223443 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 1000773795840 22055 37231168 37223443 cg44

set_option maxHeartbeats 0 in
theorem cg45 : body 100000 true 188 8 (ihT 100000 8 []) 1000773795840 10023 37231168 37223443 = true := by
  decide +kernel

theorem g45 : Good 9 1000773795840 10023 37231168 37223443 :=
  range_good 100000 188 8 22055 _ (ihT_good 100000 8 _ (hL_nil 8)) 1000773795840 10023 37231168 37223443 (by norm_num) cg45 g44

set_option maxHeartbeats 0 in
theorem cg46 : body 100000 true 147 8 (ihT 100000 8 []) 1000773795840 614 37231168 37223443 = true := by
  decide +kernel

theorem g46 : Good 9 1000773795840 614 37231168 37223443 :=
  range_good 100000 147 8 10023 _ (ihT_good 100000 8 _ (hL_nil 8)) 1000773795840 614 37231168 37223443 (by norm_num) cg46 g45

set_option maxHeartbeats 0 in
theorem cg47 : body 100000 false 100000 8 (ihT 100000 8 []) 1079137812480 11671 40146496 40133419 = true := by
  decide +kernel

theorem g47 : Good 9 1079137812480 11671 40146496 40133419 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 1079137812480 11671 40146496 40133419 cg47

set_option maxHeartbeats 0 in
theorem cg48 : body 100000 true 172 8 (ihT 100000 8 []) 1079137812480 662 40146496 40133419 = true := by
  decide +kernel

theorem g48 : Good 9 1079137812480 662 40146496 40133419 :=
  range_good 100000 172 8 11671 _ (ihT_good 100000 8 _ (hL_nil 8)) 1079137812480 662 40146496 40133419 (by norm_num) cg48 g47

set_option maxHeartbeats 0 in
theorem cg49 : body 100000 false 100000 8 (ihT 100000 8 []) 1098728816640 11875 40875328 40860913 = true := by
  decide +kernel

theorem g49 : Good 9 1098728816640 11875 40875328 40860913 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_nil 8)) 1098728816640 11875 40875328 40860913 cg49

set_option maxHeartbeats 0 in
theorem cg50 : body 100000 true 175 8 (ihT 100000 8 []) 1098728816640 674 40875328 40860913 = true := by
  decide +kernel

theorem g50 : Good 9 1098728816640 674 40875328 40860913 :=
  range_good 100000 175 8 11875 _ (ihT_good 100000 8 _ (hL_nil 8)) 1098728816640 674 40875328 40860913 (by norm_num) cg50 g49

set_option maxHeartbeats 0 in
theorem g51 : Good 9 1196683837440 734 44519488 44498383 :=
  srch_good 100000 9 1196683837440 734 44519488 44498383 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g52 : Good 9 1235865845760 758 45977152 45953371 :=
  srch_good 100000 9 1235865845760 758 45977152 45953371 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g53 : Good 9 1431775887360 878 53265472 53228311 :=
  srch_good 100000 9 1431775887360 878 53265472 53228311 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg54 : body 100000 false 100000 7 (ihT 100000 7 []) 2637342612602880 12179 3773670176 3772905133 = true := by
  decide +kernel

theorem g54 : Good 8 2637342612602880 12179 3773670176 3772905133 :=
  node_good 100000 7 _ (ihT_good 100000 7 _ (hL_nil 7)) 2637342612602880 12179 3773670176 3772905133 cg54

set_option maxHeartbeats 0 in
theorem cg55 : body 100000 true 164 7 (ihT 100000 7 []) 2637342612602880 1682 3773670176 3772905133 = true := by
  decide +kernel

theorem g55 : Good 8 2637342612602880 1682 3773670176 3772905133 :=
  range_good 100000 164 7 12179 _ (ihT_good 100000 7 _ (hL_nil 7)) 2637342612602880 1682 3773670176 3772905133 (by norm_num) cg55 g54

set_option maxHeartbeats 0 in
theorem g56 : Good 8 3597517317488640 2294 166049888 165989881 :=
  srch_good 100000 8 3597517317488640 2294 166049888 165989881 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg57 : body 100000 false 100000 8 (ihT 100000 8 [(2637342612602880, 1682, 3773670176, 3772905133), (3597517317488640, 2294, 166049888, 165989881)]) 1568912916480 962 4489792 4486213 = true := by
  decide +kernel

theorem g57 : Good 9 1568912916480 962 4489792 4486213 :=
  node_good 100000 8 _ (ihT_good 100000 8 _ (hL_cons 8 _ _ _ _ _ g55 (hL_cons 8 _ _ _ _ _ g56 (hL_nil 8)))) 1568912916480 962 4489792 4486213 cg57

set_option maxHeartbeats 0 in
theorem g58 : Good 9 1627685928960 998 60553792 60503251 :=
  srch_good 100000 9 1627685928960 998 60553792 60503251 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g59 : Good 9 1784413962240 1094 66384448 66323203 :=
  srch_good 100000 9 1784413962240 1094 66384448 66323203 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g60 : Good 9 1823595970560 1118 5218624 5213707 :=
  srch_good 100000 9 1823595970560 1118 5218624 5213707 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g61 : Good 9 1882368983040 1154 70028608 69960673 :=
  srch_good 100000 9 1882368983040 1154 70028608 69960673 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g62 : Good 9 1960732999680 1202 72943936 72870649 :=
  srch_good 100000 9 1960732999680 1202 72943936 72870649 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g63 : Good 9 1980324003840 1214 73672768 73598143 :=
  srch_good 100000 9 1980324003840 1214 73672768 73598143 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g64 : Good 9 2019506012160 1238 75130432 75053131 :=
  srch_good 100000 9 2019506012160 1238 75130432 75053131 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg65 : body 100000 false 100000 9 (ihT 100000 9 []) 1632583680 1675 121472 121249 = true := by
  decide +kernel

theorem g65 : Good 10 1632583680 1675 121472 121249 :=
  node_good 100000 9 _ (ihT_good 100000 9 _ (hL_nil 9)) 1632583680 1675 121472 121249 cg65

set_option maxHeartbeats 0 in
theorem cg66 : body 100000 true 25 9 (ihT 100000 9 [(1373002874880, 842, 1761344, 1760201), (942000783360, 578, 35044672, 35040961), (1000773795840, 614, 37231168, 37223443), (1079137812480, 662, 40146496, 40133419), (1098728816640, 674, 40875328, 40860913), (1196683837440, 734, 44519488, 44498383), (1235865845760, 758, 45977152, 45953371), (1431775887360, 878, 53265472, 53228311), (1568912916480, 962, 4489792, 4486213), (1627685928960, 998, 60553792, 60503251), (1784413962240, 1094, 66384448, 66323203), (1823595970560, 1118, 5218624, 5213707), (1882368983040, 1154, 70028608, 69960673), (1960732999680, 1202, 72943936, 72870649), (1980324003840, 1214, 73672768, 73598143), (2019506012160, 1238, 75130432, 75053131)]) 1632583680 74 121472 121249 = true := by
  decide +kernel

theorem g66 : Good 10 1632583680 74 121472 121249 :=
  range_good 100000 25 9 1675 _ (ihT_good 100000 9 _ (hL_cons 9 _ _ _ _ _ g37 (hL_cons 9 _ _ _ _ _ g43 (hL_cons 9 _ _ _ _ _ g46 (hL_cons 9 _ _ _ _ _ g48 (hL_cons 9 _ _ _ _ _ g50 (hL_cons 9 _ _ _ _ _ g51 (hL_cons 9 _ _ _ _ _ g52 (hL_cons 9 _ _ _ _ _ g53 (hL_cons 9 _ _ _ _ _ g57 (hL_cons 9 _ _ _ _ _ g58 (hL_cons 9 _ _ _ _ _ g59 (hL_cons 9 _ _ _ _ _ g60 (hL_cons 9 _ _ _ _ _ g61 (hL_cons 9 _ _ _ _ _ g62 (hL_cons 9 _ _ _ _ _ g63 (hL_cons 9 _ _ _ _ _ g64 (hL_nil 9)))))))))))))))))) 1632583680 74 121472 121249 (by norm_num) cg66 g65

set_option maxHeartbeats 0 in
theorem g67 : Good 9 424851947520 158 15805504 15791863 :=
  srch_good 100000 9 424851947520 158 15805504 15791863 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g68 : Good 9 522270228480 194 19429696 19390009 :=
  srch_good 100000 9 522270228480 194 19429696 19390009 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g69 : Good 9 652161269760 242 200512 199897 :=
  srch_good 100000 9 652161269760 242 200512 199897 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg70 : body 100000 false 100000 9 (ihT 100000 9 [(424851947520, 158, 15805504, 15791863), (522270228480, 194, 19429696, 19390009), (652161269760, 242, 200512, 199897)]) 2706063360 122 201344 199897 = true := by
  decide +kernel

theorem g70 : Good 10 2706063360 122 201344 199897 :=
  node_good 100000 9 _ (ihT_good 100000 9 _ (hL_cons 9 _ _ _ _ _ g67 (hL_cons 9 _ _ _ _ _ g68 (hL_cons 9 _ _ _ _ _ g69 (hL_nil 9))))) 2706063360 122 201344 199897 cg70

set_option maxHeartbeats 0 in
theorem g71 : Good 10 3511173120 158 261248 258883 :=
  srch_good 100000 10 3511173120 158 261248 258883 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg72 : body 100000 false 100000 10 (ihT 100000 10 [(1498398720, 68, 55744, 55709), (1632583680, 74, 121472, 121249), (2706063360, 122, 201344, 199897), (3511173120, 158, 261248, 258883)]) 22364160 14 3328 3277 = true := by
  decide +kernel

theorem g72 : Good 11 22364160 14 3328 3277 :=
  node_good 100000 10 _ (ihT_good 100000 10 _ (hL_cons 10 _ _ _ _ _ g35 (hL_cons 10 _ _ _ _ _ g66 (hL_cons 10 _ _ _ _ _ g70 (hL_cons 10 _ _ _ _ _ g71 (hL_nil 10)))))) 22364160 14 3328 3277 cg72

set_option maxHeartbeats 0 in
theorem cg73 : body 100000 false 100000 11 (ihT 100000 11 [(22364160, 14, 3328, 3277)]) 1720320 8 3584 3277 = true := by
  decide +kernel

theorem g73 : Good 12 1720320 8 3584 3277 :=
  node_good 100000 11 _ (ihT_good 100000 11 _ (hL_cons 11 _ _ _ _ _ g72 (hL_nil 11))) 1720320 8 3584 3277 cg73

set_option maxHeartbeats 0 in
theorem cg74 : body 100000 false 100000 12 (ihT 100000 12 [(1720320, 8, 3584, 3277)]) 245760 6 4096 3277 = true := by
  decide +kernel

theorem g74 : Good 13 245760 6 4096 3277 :=
  node_good 100000 12 _ (ihT_good 100000 12 _ (hL_cons 12 _ _ _ _ _ g73 (hL_nil 12))) 245760 6 4096 3277 cg74

set_option maxHeartbeats 0 in
theorem g75 : Good 13 344064 8 21504 16385 :=
  srch_good 100000 13 344064 8 21504 16385 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg76 : body 100000 false 100000 13 (ihT 100000 13 [(245760, 6, 4096, 3277), (344064, 8, 21504, 16385)]) 49152 4 24576 16385 = true := by
  decide +kernel

theorem g76 : Good 14 49152 4 24576 16385 :=
  node_good 100000 13 _ (ihT_good 100000 13 _ (hL_cons 13 _ _ _ _ _ g74 (hL_cons 13 _ _ _ _ _ g75 (hL_nil 13)))) 49152 4 24576 16385 cg76

set_option maxHeartbeats 0 in
theorem cg77 : body 100000 false 100000 14 (ihT 100000 14 [(49152, 4, 24576, 16385)]) 16384 3 32768 16385 = true := by
  decide +kernel

theorem g77 : Good 15 16384 3 32768 16385 :=
  node_good 100000 14 _ (ihT_good 100000 14 _ (hL_cons 14 _ _ _ _ _ g76 (hL_nil 14))) 16384 3 32768 16385 cg77

theorem good14 : Good (14 + 1) (2 ^ 14) 3 (2 * 2 ^ 14) (2 ^ 14 + 1) :=
  g77

set_option maxHeartbeats 0 in
theorem g78 : Good 16 32768 3 65536 32769 :=
  srch_good 100000 16 32768 3 65536 32769 (by decide +kernel)

theorem good15 : Good (15 + 1) (2 ^ 15) 3 (2 * 2 ^ 15) (2 ^ 15 + 1) :=
  g78

set_option maxHeartbeats 0 in
theorem g79 : Good 17 393216 4 65536 43691 :=
  srch_good 100000 17 393216 4 65536 43691 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g80 : Good 17 655360 6 655360 393219 :=
  srch_good 100000 17 655360 6 655360 393219 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g81 : Good 17 917504 8 229376 131073 :=
  srch_good 100000 17 917504 8 229376 131073 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg82 : body 100000 false 100000 17 (ihT 100000 17 [(393216, 4, 65536, 43691), (655360, 6, 655360, 393219), (917504, 8, 229376, 131073)]) 131072 3 262144 131073 = true := by
  decide +kernel

theorem g82 : Good 18 131072 3 262144 131073 :=
  node_good 100000 17 _ (ihT_good 100000 17 _ (hL_cons 17 _ _ _ _ _ g79 (hL_cons 17 _ _ _ _ _ g80 (hL_cons 17 _ _ _ _ _ g81 (hL_nil 17))))) 131072 3 262144 131073 cg82

theorem good17 : Good (17 + 1) (2 ^ 17) 3 (2 * 2 ^ 17) (2 ^ 17 + 1) :=
  g82

/- ## From the search to unitary perfect numbers

The passage from `n` to the set of its odd prime-power parts is the one in the merged proof of the
step `...R2.H2.R1.H1` (theorem `classify` there). -/

theorem part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne)

theorem part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.mem_primeFactors.mp hp).2.1
  exact Nat.le_self_pow (by omega) p

/-- No unitary perfect number has an exponent of two for which the search from the root state
succeeds. -/
theorem no_upn (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : ℕ) (hav : n.factorization 2 = a)
    (ha : 5 ≤ a) (hroot : Good (a + 1) (2 ^ a) 3 (2 * 2 ^ a) (2 ^ a + 1)) : False := by
  subst hav
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hform : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have hf1 : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2n
  have hf2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2n
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have h1 := part_ge n q hq
    have h2 := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have hinjO : Set.InjOn (fun p => p ^ n.factorization p)
      ((n.primeFactors.erase 2 : Finset ℕ) : Set ℕ) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset 2 _))
  have hQ1 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) =
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_image hinjO]
  have hQ2 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q =
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    rw [Finset.prod_image hinjO]
  have heqQ : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q)) *
      (2 ^ n.factorization 2 + 1) =
      (2 * 2 ^ n.factorization 2) *
        ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
    rw [hQ1, hQ2]
    calc (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) *
          (2 ^ n.factorization 2 + 1)
        = (1 + 2 ^ n.factorization 2) *
          ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by ring
      _ = 2 * n := by rw [hf1, hform]
      _ = 2 * (2 ^ n.factorization 2 *
          ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by rw [hf2, hself]
      _ = (2 * 2 ^ n.factorization 2) *
          ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by ring
  have hmemQ : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      ∃ p, p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ^ n.factorization p = q := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
    exact ⟨p, Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp, hpq⟩
  have hQodd : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      q % 2 = 1 := by
    intro q hq
    obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
    have hp1 : p % 2 = 1 := by
      rcases (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    rw [Nat.pow_mod, hp1, one_pow]
    norm_num
  have hQge : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      3 ≤ q := by
    intro q hq
    obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
    have h1 := part_ge n p hp
    have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hQcop : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      Nat.Coprime q (2 ^ n.factorization 2) := by
    intro q hq
    obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
    exact Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 Nat.prime_two).mpr hp2)
  have hQpair : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      ∀ q' ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      q ≠ q' → Nat.Coprime q q' := by
    intro q hq q' hq' hne
    obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
    obtain ⟨p', hp', _, rfl⟩ := hmemQ q' hq'
    exact part_cop n p p' hp hp' (fun h => hne (by rw [h]))
  have hoddprod : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q)
      % 2 = 1 :=
    Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
      (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
        rw [Nat.mul_mod, ha, hb])
      (show 1 % 2 = 1 by rfl) (fun x hx => hQodd x hx)
  have hcard : ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ≤
      n.factorization 2 + 1 := by
    have h2c : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
        ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) := by
      have h2d : ∏ _q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), 2 ∣
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by
          have := hQodd q hq
          omega)
      rwa [Finset.prod_const] at h2d
    have h3 : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
        2 ^ (n.factorization 2 + 1) *
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
      have h4 := Dvd.dvd.mul_right h2c (2 ^ n.factorization 2 + 1)
      rw [heqQ] at h4
      rwa [show 2 * 2 ^ n.factorization 2 = 2 ^ (n.factorization 2 + 1) by ring] at h4
    have hcop2 : Nat.Coprime
        (2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card)
        (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have h5 := hcop2.dvd_of_dvd_mul_right h3
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h5
  have hQpp : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      IsPrimePow q := by
    intro q hq
    obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
    have hpp' := (Nat.mem_primeFactors.mp hp).1
    exact (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hpp',
      hpp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
        (Nat.mem_primeFactors.mp hp).2.1, rfl⟩
  unfold Good at hroot
  exact hroot (by positivity)
    ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)) hcard hQge hQodd hQcop
    hQpair hQpp heqQ

end OMA.W141517

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro n hn h
  rcases h with h | h | h
  · exact OMA.W141517.no_upn n hn 14 h (by norm_num) OMA.W141517.good14
  · exact OMA.W141517.no_upn n hn 15 h (by norm_num) OMA.W141517.good15
  · exact OMA.W141517.no_upn n hn 17 h (by norm_num) OMA.W141517.good17
