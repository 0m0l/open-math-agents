import OMAReductions.R_oeis_a300984_R1_H2_R1

open Finset OMA.S_oeis_a300984

namespace MidCount

-- Check a predicate on an interval, starting at its largest member.
def scan (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => f (a + k) && scan f a k

theorem scan_spec (f : ℕ → Bool) (a k : ℕ) :
    scan f a k = true ↔ ∀ i < k, f (a + i) = true := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hr i h
      · exact hl
    · exact fun h => ⟨h k (by omega), fun i hi => h i (by omega)⟩

-- Blocks keep the depth of kernel reduction small at large square roots.
def below (f : ℕ → Bool) (n : ℕ) : Bool :=
  scan (fun b => scan f (128*b) 128) 0 (n/128) &&
    scan f (128*(n/128)) (n%128)

theorem below_spec (f : ℕ → Bool) (n : ℕ) :
    below f n = true ↔ ∀ i < n, f i = true := by
  simp only [below, Bool.and_eq_true, scan_spec, Nat.zero_add]
  constructor
  · rintro ⟨h, t⟩ i hi
    by_cases hb : i / 128 < n / 128
    · simpa only [Nat.div_add_mod] using h (i/128) hb (i%128) (by omega)
    · have hq : i/128 = n/128 := by omega
      have he := t (i%128) (by omega)
      rwa [← hq, Nat.div_add_mod] at he
  · intro h
    exact ⟨fun b hb r hr => h _ (by omega), fun r hr => h _ (by omega)⟩

def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && below (fun k => p % (k+2) != 0) (p.sqrt - 1)

theorem primeTest_spec (p : ℕ) : primeTest p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, below_spec, bne_iff_ne,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun m hm hs => ?_⟩
    simpa only [Nat.sub_add_cancel hm] using h (m-2) (by omega)
  · exact fun ⟨hp, h⟩ => ⟨hp, fun k hk => h _ (by omega) (by omega)⟩

-- Each head is prime and coprime to the product of the remaining factors.
def checkFactors : List ℕ → Bool
  | [] => true
  | p :: ps => primeTest p && (ps.prod % p != 0) && checkFactors ps

theorem factors_sound (s : List ℕ) (h : checkFactors s = true) : Squarefree s.prod := by
  induction s with
  | nil => exact squarefree_one
  | cons p ps ih =>
    simp only [checkFactors, Bool.and_eq_true, primeTest_spec, bne_iff_ne] at h
    have hc : p.Coprime ps.prod := h.1.1.coprime_iff_not_dvd.mpr
      (fun hd => h.1.2 (Nat.dvd_iff_mod_eq_zero.mp hd))
    exact (Nat.squarefree_mul hc).2 ⟨(Nat.irreducible_iff_nat_prime _).2 h.1.1
      |>.squarefree, ih h.2⟩

def pairTest (p d : ℕ) : Bool :=
  decide (d ≤ 1 ∨ ¬ d ∣ p+1) || (!primeTest (d-1) && !primeTest ((p+1)/d-1))

theorem pairs_sound (p : ℕ) (h : scan (pairTest p) 0 ((p+1).sqrt+1) = true) :
    ∀ q : ℕ, q.Prime → q < p → ¬ q+1 ∣ p+1 := by
  apply A300984Cert.noSmallerOfDivisorPairs p _ (Nat.lt_succ_sqrt _)
  intro d hd hdiv
  have ht := (scan_spec _ _ _).mp h d.val d.isLt
  simp only [Nat.zero_add, pairTest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true'] at ht
  rcases ht with (h' | h') | ⟨h₁, h₂⟩
  · omega
  · exact (h' hdiv).elim
  · exact ⟨fun h => by simp [(primeTest_spec _).mpr h] at h₁,
      fun h => by simp [(primeTest_spec _).mpr h] at h₂⟩

-- A row records p and the two lists of prime factors for i = j = 2.
abbrev Row := ℕ × List ℕ × List ℕ

def checkRow (r : Row) : Bool :=
  let p := r.1
  decide (p ≤ 15811 ∧ p % 12 = 1 ∧ 4*p^2 ≤ 10^9) &&
    primeTest p && scan (pairTest p) 0 ((p+1).sqrt+1) &&
    decide (3*(1+p) = r.2.1.prod ∧ 7*(1+p+p^2) - 3*(1+p) = r.2.2.prod) &&
    checkFactors r.2.1 && checkFactors r.2.2

def admissible (p : ℕ) : Prop :=
  p % 12 = 1 ∧ p.Prime ∧ ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2^i*p^j ≤ 10^9 ∧
    Squarefree (3*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - 3*(1+p))

theorem row_sound (r : Row) (h : checkRow r = true) :
    r.1 ≤ 15811 ∧ admissible r.1 ∧ isA082539 r.1 := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, primeTest_spec] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hm, hb⟩, hprime⟩, hd⟩, h₁, h₂⟩, hs⟩, ht⟩ := h
  refine ⟨hp, ⟨hm, hprime, 2, 2, le_rfl, le_rfl, hb, h₁ ▸ factors_sound _ hs, ?_⟩,
    hprime, pairs_sound _ hd⟩
  simpa [sum_range_succ] using (h₂ ▸ factors_sound _ ht :
    Squarefree (7*(1+r.1+r.1^2) - 3*(1+r.1)))

-- The index k represents the candidate prime 12*k+1.
def possible : Finset ℕ :=
  (range 1318).filter fun k => primeTest (12*k+1) = true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem possible_count : possible.card = 444 := by decide +kernel

-- The batches below certify 237 distinct admissible primes.
def batch0 : List Row :=
  [(13, [2, 3, 7], [3, 7, 59]),
   (37, [2, 3, 19], [3, 5, 11, 59]),
   (61, [2, 3, 31], [3, 5, 1753]),
   (73, [2, 3, 37], [3, 83, 151]),
   (193, [2, 3, 97], [3, 179, 487]),
   (229, [2, 3, 5, 23], [3, 241, 509]),
   (277, [2, 3, 139], [3, 5, 53, 677]),
   (313, [2, 3, 157], [3, 29, 53, 149]),
   (373, [2, 3, 11, 17], [3, 325133]),
   (397, [2, 3, 199], [3, 5, 73, 1009])]

set_option maxHeartbeats 4000000 in
theorem checked0 : batch0.all checkRow = true := by decide +kernel

def batch1 : List Row :=
  [(409, [2, 3, 5, 41], [3, 390869]),
   (541, [2, 3, 271], [3, 5, 73, 1873]),
   (661, [2, 3, 331], [3, 5, 29, 31, 227]),
   (673, [2, 3, 337], [3, 827, 1279]),
   (709, [2, 3, 5, 71], [3, 83, 14143]),
   (733, [2, 3, 367], [3, 1254653]),
   (829, [2, 3, 5, 83], [3, 11, 145879]),
   (877, [2, 3, 439], [3, 5, 11, 103, 317]),
   (997, [2, 3, 499], [3, 5, 464137]),
   (1009, [2, 3, 5, 101], [3, 11, 29, 7451])]

set_option maxHeartbeats 4000000 in
theorem checked1 : batch1.all checkRow = true := by decide +kernel

def batch2 : List Row :=
  [(1033, [2, 3, 11, 47], [3, 31, 80363]),
   (1069, [2, 3, 5, 107], [3, 83, 32143]),
   (1093, [2, 3, 547], [3, 11, 253543]),
   (1117, [2, 3, 13, 43], [3, 5, 439, 1327]),
   (1129, [2, 3, 5, 113], [3, 97, 30677]),
   (1153, [2, 3, 577], [3, 29, 103, 1039]),
   (1201, [2, 3, 601], [3, 5, 673441]),
   (1213, [2, 3, 607], [3, 3434813]),
   (1237, [2, 3, 619], [3, 5, 463, 1543]),
   (1297, [2, 3, 11, 59], [3, 5, 785377])]

set_option maxHeartbeats 4000000 in
theorem checked2 : batch2.all checkRow = true := by decide +kernel

def batch3 : List Row :=
  [(1381, [2, 3, 691], [3, 5, 890377]),
   (1453, [2, 3, 727], [3, 59, 101, 827]),
   (1489, [2, 3, 5, 149], [3, 11, 107, 4397]),
   (1597, [2, 3, 17, 47], [3, 5, 31, 193, 199]),
   (1669, [2, 3, 5, 167], [3, 11, 591079]),
   (1741, [2, 3, 13, 67], [3, 5, 79, 17911]),
   (1753, [2, 3, 877], [3, 11, 652063]),
   (1789, [2, 3, 5, 179], [3, 1249, 5981]),
   (1801, [2, 3, 17, 53], [3, 5, 11, 179, 769]),
   (1873, [2, 3, 937], [3, 8188133])]

set_option maxHeartbeats 4000000 in
theorem checked3 : batch3.all checkRow = true := by decide +kernel

def batch4 : List Row :=
  [(1933, [2, 3, 967], [3, 11, 433, 1831]),
   (1993, [2, 3, 997], [3, 9270773]),
   (2017, [2, 3, 1009], [3, 5, 11, 172643]),
   (2137, [2, 3, 1069], [3, 5, 59, 36131]),
   (2161, [2, 3, 23, 47], [3, 5, 59, 36947]),
   (2269, [2, 3, 5, 227], [3, 101, 271, 439]),
   (2341, [2, 3, 1171], [3, 5, 31, 179, 461]),
   (2377, [2, 3, 29, 41], [3, 5, 2637361]),
   (2389, [2, 3, 5, 239], [3, 79, 103, 1637]),
   (2437, [2, 3, 23, 53], [3, 5, 607, 4567])]

set_option maxHeartbeats 4000000 in
theorem checked4 : batch4.all checkRow = true := by decide +kernel

def batch5 : List Row :=
  [(2473, [2, 3, 1237], [3, 14273333]),
   (2593, [2, 3, 1297], [3, 11, 1426543]),
   (2677, [2, 3, 13, 103], [3, 5, 11, 304091]),
   (2689, [2, 3, 5, 269], [3, 79, 213611]),
   (2713, [2, 3, 23, 59], [3, 31, 554123]),
   (2797, [2, 3, 1399], [3, 5, 1091, 3347]),
   (2833, [2, 3, 13, 109], [3, 3361, 5573]),
   (2917, [2, 3, 1459], [3, 5, 1423, 2791]),
   (3061, [2, 3, 1531], [3, 5, 83, 52691]),
   (3109, [2, 3, 5, 311], [3, 22557869])]

set_option maxHeartbeats 4000000 in
theorem checked5 : batch5.all checkRow = true := by decide +kernel

def batch6 : List Row :=
  [(3169, [2, 3, 5, 317], [3, 73, 321053]),
   (3217, [2, 3, 1609], [3, 5, 269, 17957]),
   (3253, [2, 3, 1627], [3, 11, 2245063]),
   (3301, [2, 3, 13, 127], [3, 5, 223, 22807]),
   (3313, [2, 3, 1657], [3, 25615013]),
   (3433, [2, 3, 17, 101], [3, 27504053]),
   (3469, [2, 3, 5, 347], [3, 11, 269, 9491]),
   (3529, [2, 3, 5, 353], [3, 29063669]),
   (3637, [2, 3, 17, 107], [3, 5, 31, 79, 2521]),
   (3673, [2, 3, 11, 167], [3, 31483733])]

set_option maxHeartbeats 4000000 in
theorem checked6 : batch6.all checkRow = true := by decide +kernel

def batch7 : List Row :=
  [(3733, [2, 3, 1867], [3, 11, 919, 3217]),
   (3769, [2, 3, 5, 13, 29], [3, 33150869]),
   (3853, [2, 3, 41, 47], [3, 34644893]),
   (3889, [2, 3, 5, 389], [3, 149, 236881]),
   (4093, [2, 3, 23, 89], [3, 53, 737641]),
   (4177, [2, 3, 2089], [3, 5, 11, 577, 1283]),
   (4201, [2, 3, 11, 191], [3, 5, 31, 265711]),
   (4273, [2, 3, 2137], [3, 197, 216289]),
   (4441, [2, 3, 2221], [3, 5, 11, 97, 8627]),
   (4561, [2, 3, 2281], [3, 5, 9709153])]

set_option maxHeartbeats 4000000 in
theorem checked7 : batch7.all checkRow = true := by decide +kernel

def batch8 : List Row :=
  [(4789, [2, 3, 5, 479], [3, 11, 4865479]),
   (4813, [2, 3, 29, 83], [3, 54058013]),
   (4909, [2, 3, 5, 491], [3, 56235869]),
   (4933, [2, 3, 2467], [3, 2003, 28351]),
   (4993, [2, 3, 11, 227], [3, 59, 986047]),
   (5077, [2, 3, 2539], [3, 5, 12030121]),
   (5101, [2, 3, 2551], [3, 5, 11, 127, 8693]),
   (5113, [2, 3, 2557], [3, 61006613]),
   (5197, [2, 3, 23, 113], [3, 5, 1973, 6389]),
   (5209, [2, 3, 5, 521], [3, 491, 128959])]

set_option maxHeartbeats 4000000 in
theorem checked8 : batch8.all checkRow = true := by decide +kernel

def batch9 : List Row :=
  [(5233, [2, 3, 2617], [3, 11, 79, 151, 487]),
   (5413, [2, 3, 2707], [3, 6367, 10739]),
   (5437, [2, 3, 2719], [3, 5, 13796569]),
   (5569, [2, 3, 5, 557], [3, 3121, 23189]),
   (5581, [2, 3, 2791], [3, 5, 11, 173, 7639]),
   (5653, [2, 3, 11, 257], [3, 73, 1021541]),
   (5689, [2, 3, 5, 569], [3, 31, 83, 149, 197]),
   (5701, [2, 3, 2851], [3, 5, 59, 257099]),
   (5869, [2, 3, 5, 587], [3, 31, 2592899]),
   (5881, [2, 3, 17, 173], [3, 5, 29, 556613])]

set_option maxHeartbeats 4000000 in
theorem checked9 : batch9.all checkRow = true := by decide +kernel

def batch10 : List Row :=
  [(6037, [2, 3, 3019], [3, 5, 53, 487, 659]),
   (6073, [2, 3, 3037], [3, 86064533]),
   (6133, [2, 3, 3067], [3, 173, 507361]),
   (6217, [2, 3, 3109], [3, 5, 701, 25733]),
   (6277, [2, 3, 43, 73], [3, 5, 18388681]),
   (6301, [2, 3, 23, 137], [3, 5, 101, 183461]),
   (6337, [2, 3, 3169], [3, 5, 509, 36821]),
   (6361, [2, 3, 3181], [3, 5, 3557, 5309]),
   (6373, [2, 3, 3187], [3, 11, 29, 199, 1493]),
   (6469, [2, 3, 5, 647], [3, 97653869])]

set_option maxHeartbeats 4000000 in
theorem checked10 : batch10.all checkRow = true := by decide +kernel

def batch11 : List Row :=
  [(6529, [2, 3, 5, 653], [3, 73, 1362653]),
   (6553, [2, 3, 29, 113], [3, 11, 293, 31091]),
   (6577, [2, 3, 11, 13, 23], [3, 5, 29, 696149]),
   (6637, [2, 3, 3319], [3, 5, 11, 53, 179, 197]),
   (6661, [2, 3, 3331], [3, 5, 20707273]),
   (6673, [2, 3, 47, 71], [3, 53, 73, 107, 251]),
   (6781, [2, 3, 3391], [3, 5, 21460057]),
   (6829, [2, 3, 5, 683], [3, 223, 488003]),
   (6841, [2, 3, 11, 311], [3, 5, 21841489]),
   (6997, [2, 3, 3499], [3, 5, 337, 67801])]

set_option maxHeartbeats 4000000 in
theorem checked11 : batch11.all checkRow = true := by decide +kernel

def batch12 : List Row :=
  [(7213, [2, 3, 3607], [3, 11, 11036983]),
   (7297, [2, 3, 41, 89], [3, 5, 11, 937, 2411]),
   (7309, [2, 3, 5, 17, 43], [3, 53, 2352073]),
   (7393, [2, 3, 3697], [3, 127541573]),
   (7417, [2, 3, 3709], [3, 5, 29, 127, 6971]),
   (7477, [2, 3, 3739], [3, 5, 11, 149, 15919]),
   (7537, [2, 3, 3769], [3, 5, 131, 439, 461]),
   (7669, [2, 3, 5, 13, 59], [3, 631, 217499]),
   (7681, [2, 3, 23, 167], [3, 5, 83, 331739]),
   (7717, [2, 3, 17, 227], [3, 5, 27793033])]

set_option maxHeartbeats 4000000 in
theorem checked12 : batch12.all checkRow = true := by decide +kernel

def batch13 : List Row :=
  [(7753, [2, 3, 3877], [3, 140264693]),
   (7933, [2, 3, 3967], [3, 97, 1513949]),
   (8053, [2, 3, 4027], [3, 197, 768169]),
   (8089, [2, 3, 5, 809], [3, 11, 317, 43787]),
   (8101, [2, 3, 4051], [3, 5, 31, 987991]),
   (8209, [2, 3, 5, 821], [3, 173, 908953]),
   (8233, [2, 3, 23, 179], [3, 2551, 62003]),
   (8269, [2, 3, 5, 827], [3, 11, 1787, 8117]),
   (8293, [2, 3, 11, 13, 29], [3, 31, 103, 50261]),
   (8317, [2, 3, 4159], [3, 5, 29, 1113197])]

set_option maxHeartbeats 4000000 in
theorem checked13 : batch13.all checkRow = true := by decide +kernel

def batch14 : List Row :=
  [(8353, [2, 3, 4177], [3, 11, 14801263]),
   (8377, [2, 3, 59, 71], [3, 5, 79, 414559]),
   (8389, [2, 3, 5, 839], [3, 164220269]),
   (8461, [2, 3, 4231], [3, 5, 29, 1152077]),
   (8629, [2, 3, 5, 863], [3, 4177, 41597]),
   (8641, [2, 3, 29, 149], [3, 5, 5051, 6899]),
   (8677, [2, 3, 4339], [3, 5, 83, 423347]),
   (8713, [2, 3, 4357], [3, 1709, 103657]),
   (8737, [2, 3, 17, 257], [3, 5, 35625409]),
   (8893, [2, 3, 4447], [3, 184544573])]

set_option maxHeartbeats 4000000 in
theorem checked14 : batch14.all checkRow = true := by decide +kernel

def batch15 : List Row :=
  [(8941, [2, 3, 17, 263], [3, 5, 127, 293767]),
   (9013, [2, 3, 4507], [3, 11, 29, 594227]),
   (9109, [2, 3, 5, 911], [3, 131, 1477999]),
   (9133, [2, 3, 4567], [3, 151, 1289003]),
   (9181, [2, 3, 4591], [3, 5, 53, 742229]),
   (9277, [2, 3, 4639], [3, 5, 11, 97, 37643]),
   (9433, [2, 3, 53, 89], [3, 207636053]),
   (9601, [2, 3, 4801], [3, 5, 3851, 11171]),
   (9661, [2, 3, 4831], [3, 5, 43558873]),
   (9697, [2, 3, 13, 373], [3, 5, 43884097])]

set_option maxHeartbeats 4000000 in
theorem checked15 : batch15.all checkRow = true := by decide +kernel

def batch16 : List Row :=
  [(9769, [2, 3, 5, 977], [3, 1301, 171169]),
   (9781, [2, 3, 67, 73], [3, 5, 31, 1440247]),
   (9817, [2, 3, 4909], [3, 5, 53, 193, 4397]),
   (9829, [2, 3, 5, 983], [3, 225434669]),
   (9901, [2, 3, 4951], [3, 5, 45749881]),
   (9973, [2, 3, 4987], [3, 79, 2937827]),
   (10141, [2, 3, 11, 461], [3, 5, 47994649]),
   (10273, [2, 3, 11, 467], [3, 79, 293, 10639]),
   (10333, [2, 3, 5167], [3, 11, 31, 730633]),
   (10369, [2, 3, 5, 17, 61], [3, 250884869])]

set_option maxHeartbeats 4000000 in
theorem checked16 : batch16.all checkRow = true := by decide +kernel

def batch17 : List Row :=
  [(10453, [2, 3, 5227], [3, 53, 1033, 4657]),
   (10501, [2, 3, 59, 89], [3, 5, 3203, 16067]),
   (10837, [2, 3, 5419], [3, 5, 54808489]),
   (10861, [2, 3, 5431], [3, 5, 11, 193, 25931]),
   (10909, [2, 3, 5, 1091], [3, 11, 73, 345823]),
   (10993, [2, 3, 23, 239], [3, 11, 25635343]),
   (11113, [2, 3, 5557], [3, 288178613]),
   (11161, [2, 3, 5581], [3, 5, 58134673]),
   (11197, [2, 3, 11, 509], [3, 5, 127, 460711]),
   (11317, [2, 3, 5659], [3, 5, 557, 107309])]

set_option maxHeartbeats 4000000 in
theorem checked17 : batch17.all checkRow = true := by decide +kernel

def batch18 : List Row :=
  [(11497, [2, 3, 5749], [3, 5, 5573, 11069]),
   (11677, [2, 3, 5839], [3, 5, 563, 113027]),
   (11701, [2, 3, 5851], [3, 5, 11, 5808731]),
   (12037, [2, 3, 13, 463], [3, 5, 67618249]),
   (12073, [2, 3, 6037], [3, 59, 5764687]),
   (12097, [2, 3, 23, 263], [3, 5, 11, 6208547]),
   (12241, [2, 3, 6121], [3, 5, 69929569]),
   (12253, [2, 3, 11, 557], [3, 131, 2674303]),
   (12289, [2, 3, 5, 1229], [3, 29, 317, 38333]),
   (12301, [2, 3, 6151], [3, 5, 4013, 17597])]

set_option maxHeartbeats 4000000 in
theorem checked18 : batch18.all checkRow = true := by decide +kernel

def batch19 : List Row :=
  [(12373, [2, 3, 23, 269], [3, 357229133]),
   (12409, [2, 3, 5, 17, 73], [3, 701, 512569]),
   (12433, [2, 3, 6217], [3, 360702053]),
   (12517, [2, 3, 11, 569], [3, 5, 5881, 12433]),
   (12541, [2, 3, 6271], [3, 5, 179, 433, 947]),
   (12553, [2, 3, 6277], [3, 6823, 53891]),
   (12589, [2, 3, 5, 1259], [3, 97, 3812477]),
   (12601, [2, 3, 6301], [3, 5, 3539, 20939]),
   (12637, [2, 3, 71, 89], [3, 5, 29, 467, 5503]),
   (12829, [2, 3, 5, 1283], [3, 149, 271, 9511])]

set_option maxHeartbeats 4000000 in
theorem checked19 : batch19.all checkRow = true := by decide +kernel

def batch20 : List Row :=
  [(12841, [2, 3, 6421], [3, 5, 11, 29, 149, 1619]),
   (12853, [2, 3, 6427], [3, 385482893]),
   (12889, [2, 3, 5, 1289], [3, 11, 35240479]),
   (13009, [2, 3, 5, 1301], [3, 394896869]),
   (13093, [2, 3, 6547], [3, 107, 1109, 3371]),
   (13177, [2, 3, 11, 599], [3, 5, 101, 193, 4157]),
   (13297, [2, 3, 61, 109], [3, 5, 82514977]),
   (13381, [2, 3, 6691], [3, 5, 467, 178931]),
   (13417, [2, 3, 6709], [3, 5, 11, 7637363]),
   (13477, [2, 3, 23, 293], [3, 5, 84764041])]

set_option maxHeartbeats 4000000 in
theorem checked20 : batch20.all checkRow = true := by decide +kernel

def batch21 : List Row :=
  [(13513, [2, 3, 29, 233], [3, 103, 127, 32573]),
   (13597, [2, 3, 13, 523], [3, 5, 86280217]),
   (13633, [2, 3, 17, 401], [3, 11, 53, 743891]),
   (13669, [2, 3, 5, 1367], [3, 53, 1327, 6199]),
   (13693, [2, 3, 41, 167], [3, 17291, 25303]),
   (13729, [2, 3, 5, 1373], [3, 197, 491, 4547]),
   (13933, [2, 3, 6967], [3, 97, 4669949]),
   (14341, [2, 3, 71, 101], [3, 5, 11, 8725499]),
   (14389, [2, 3, 5, 1439], [3, 101, 4783369]),
   (14437, [2, 3, 7219], [3, 5, 173, 241, 2333])]

set_option maxHeartbeats 4000000 in
theorem checked21 : batch21.all checkRow = true := by decide +kernel

def batch22 : List Row :=
  [(14593, [2, 3, 7297], [3, 14723, 33751]),
   (14653, [2, 3, 17, 431], [3, 83, 6036271]),
   (14737, [2, 3, 7369], [3, 5, 11, 751, 12269]),
   (14869, [2, 3, 5, 1487], [3, 11, 46899079]),
   (14929, [2, 3, 5, 1493], [3, 29, 17933161]),
   (15013, [2, 3, 7507], [3, 79, 83, 80209]),
   (15061, [2, 3, 17, 443], [3, 5, 105859753]),
   (15073, [2, 3, 7537], [3, 29, 1931, 9467]),
   (15193, [2, 3, 71, 107], [3, 538617173]),
   (15241, [2, 3, 7621], [3, 5, 631, 171799])]

set_option maxHeartbeats 4000000 in
theorem checked22 : batch22.all checkRow = true := by decide +kernel

def batch23 : List Row :=
  [(15277, [2, 3, 7639], [3, 5, 29, 271, 13859]),
   (15361, [2, 3, 7681], [3, 5, 31, 1777, 1999]),
   (15373, [2, 3, 7687], [3, 551455133]),
   (15493, [2, 3, 61, 127], [3, 193, 1489, 1949]),
   (15601, [2, 3, 29, 269], [3, 5, 101, 967, 1163]),
   (15661, [2, 3, 41, 191], [3, 5, 11, 79, 107, 1231]),
   (15733, [2, 3, 7867], [3, 31, 1613, 11551])]

set_option maxHeartbeats 4000000 in
theorem checked23 : batch23.all checkRow = true := by decide +kernel

def rows : List Row :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++
  batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++
  batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++
  batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++
  batch20 ++ batch21 ++ batch22 ++ batch23

theorem append_checked {a b : List Row} (ha : a.all checkRow = true)
    (hb : b.all checkRow = true) : (a ++ b).all checkRow = true := by
  rw [List.all_append, ha, hb]
  rfl

theorem rows_checked : rows.all checkRow = true :=
  checked0
    |> (append_checked · checked1)
    |> (append_checked · checked2)
    |> (append_checked · checked3)
    |> (append_checked · checked4)
    |> (append_checked · checked5)
    |> (append_checked · checked6)
    |> (append_checked · checked7)
    |> (append_checked · checked8)
    |> (append_checked · checked9)
    |> (append_checked · checked10)
    |> (append_checked · checked11)
    |> (append_checked · checked12)
    |> (append_checked · checked13)
    |> (append_checked · checked14)
    |> (append_checked · checked15)
    |> (append_checked · checked16)
    |> (append_checked · checked17)
    |> (append_checked · checked18)
    |> (append_checked · checked19)
    |> (append_checked · checked20)
    |> (append_checked · checked21)
    |> (append_checked · checked22)
    |> (append_checked · checked23)

def witnesses : Finset ℕ := (rows.map Prod.fst).toFinset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem witness_count : witnesses.card = 237 := by decide +kernel

theorem witness_mem {p : ℕ} (h : p ∈ witnesses) :
    p ≤ 15811 ∧ admissible p ∧ isA082539 p := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact row_sound _ (List.all_eq_true.mp rows_checked r hr)

theorem count_bound (G : Finset ℕ) [DecidablePred isA082539]
    (membership : ∀ p, p ∈ G ↔ p ≤ 15811 ∧ admissible p) :
    G.card < 2*(G.filter isA082539).card := by
  have hupper : G.card ≤ 444 := calc
    G.card ≤ (possible.image (fun k => 12*k+1)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hb, hm, hprime, _⟩ := (membership p).mp hp
      have he : 12*(p/12)+1 = p := by omega
      apply mem_image.mpr
      refine ⟨p/12, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩
      rw [he]
      exact (primeTest_spec p).mpr hprime
    _ ≤ possible.card := card_image_le
    _ = 444 := possible_count
  have hlower : witnesses.card ≤ (G.filter isA082539).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hb, ha, hq⟩ := witness_mem hp
    exact mem_filter.mpr ⟨(membership p).mpr ⟨hb, ha⟩, hq⟩
  rw [witness_count] at hlower
  omega

end MidCount

theorem OMA.solution : OMA.R_oeis_a300984_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_oeis_a300984_R1_H2_R1.H1
  apply MidCount.count_bound
  intro p
  have hsqrt : Nat.sqrt (10^9/4) = 15811 := by decide +kernel
  simp only [mem_filter, mem_range, Nat.lt_succ_iff, hsqrt, MidCount.admissible]
