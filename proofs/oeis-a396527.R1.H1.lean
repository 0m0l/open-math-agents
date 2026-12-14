import OMAReductions.R_oeis_a396527_R1
import Mathlib

/-! # A396527 for n ≤ 100

For each `n = 1, …, 100` the number `m = mlist[n-1]` (the least such number, at most 82502)
is a sum of two distinct upper twin primes in exactly `n` ways.

* `cmask Dlist` is a bit mask whose set bits below 82503 are exactly the composite numbers
  there. For every prime `p < 288` it contains the multiples `2p, 3p, …`, built by repeated
  shift-and-or in `rep`. Since `288² > 82502` every composite up to 82502 has such a factor.
* `qm` turns it into the mask of upper twin primes `x ≤ 82502` (`x` and `x - 2` both prime).
  The kernel checks that this mask equals the mask of the explicit list `Ulist` (1038 entries).
* For `m ≤ 82502` the representations of `m` are the pairs `(u, m - u)` with `u ∈ Ulist`,
  `u < m - u` and `m - u` in the mask. The kernel counts them for all 100 values of `m`.
-/

namespace OMA.Proof_oeis_a396527_R1_H1

open OMA.S_oeis_a396527

/-- Trial division of `n` by `d, d + 1, …`, with fuel. -/
def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else tdiv n fuel (d + 1)

/-- A primality test by trial division. -/
def prB (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n n 2

theorem tdiv_iff (n : ℕ) (hn : 2 ≤ n) : ∀ fuel d, 2 ≤ d → n < fuel + d →
    (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) → (tdiv n fuel d = true ↔ n.Prime) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hf hno
    exact absurd (dvd_refl n) (hno n hn (by omega))
  | succ f ih =>
    intro d hd hf hno
    simp only [tdiv]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      simp only [true_iff]
      by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hlt : n.minFac < d := by
        by_contra hc
        replace hc := not_lt.mp hc
        have : d * d ≤ n.minFac ^ 2 := by nlinarith
        omega
      exact hno _ h2 hlt (Nat.minFac_dvd n)
    · rw [if_neg h1]
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        simp only [Bool.false_eq_true, false_iff]
        intro hp
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
        · omega
        · subst h
          have : d < d * d := by nlinarith
          omega
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) (by omega)
        intro e he1 he2
        rcases Nat.lt_succ_iff_lt_or_eq.mp he2 with h | h
        · exact hno e he1 h
        · subst h
          exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')

theorem prB_iff (n : ℕ) : prB n = true ↔ n.Prime := by
  unfold prB
  by_cases hn : 2 ≤ n
  · simp only [hn, decide_true, Bool.true_and]
    exact tdiv_iff n hn n 2 le_rfl (by omega) (fun e h1 h2 => by omega)
  · simp only [hn, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun hp => hn hp.two_le

/-- The bit mask of a list of natural numbers. -/
def bitsOf : List ℕ → ℕ
  | [] => 0
  | u :: us => 2 ^ u ||| bitsOf us

theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons u us ih =>
    simp only [bitsOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr_left eq_comm

/-- Check `f` on `[lo, lo + 2 ^ k)` by binary splitting. -/
def chkB (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k + 1 => chkB f lo k && chkB f (lo + 2 ^ k) k

theorem chkB_sound (f : ℕ → Bool) : ∀ k lo, chkB f lo k = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ k → f x = true := by
  intro k
  induction k with
  | zero =>
    intro lo h x h1 h2
    simp only [chkB] at h
    have : x = lo := by simp at h2; omega
    subst this
    exact h
  | succ k ih =>
    intro lo h x h1 h2
    simp only [chkB, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hx
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by rw [pow_succ] at h2; omega)


/-- The multiples `m, m + p, …, m + (2^k - 1) p` as a bit mask, by doubling. -/
def rep (p m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m
  | k + 1 => let r := rep p m k; r ||| (r <<< (p * 2 ^ k))

theorem testBit_rep (p m : ℕ) : ∀ k x, (rep p m k).testBit x = true ↔
    ∃ j, j < 2 ^ k ∧ x = m + j * p := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [rep, Nat.testBit_two_pow, decide_eq_true_eq, pow_zero]
    constructor
    · rintro rfl
      exact ⟨0, by norm_num, by simp⟩
    · rintro ⟨j, hj, hx⟩
      have : j = 0 := by omega
      subst this
      simp at hx
      omega
  | succ k ih =>
    intro x
    simp only [rep, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j, hj, hx⟩ | ⟨hle, j, hj, hx⟩)
      · exact ⟨j, by rw [pow_succ]; omega, hx⟩
      · refine ⟨2 ^ k + j, by rw [pow_succ]; omega, ?_⟩
        have h2 : (2 ^ k + j) * p = p * 2 ^ k + j * p := by ring
        rw [h2]
        omega
    · rintro ⟨j, hj, hx⟩
      by_cases h : j < 2 ^ k
      · exact Or.inl ⟨j, h, hx⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 ^ k + i := ⟨j - 2 ^ k, by omega⟩
        have h2 : (2 ^ k + i) * p = p * 2 ^ k + i * p := by ring
        rw [h2] at hx
        rw [pow_succ] at hj
        exact Or.inr ⟨by omega, i, by omega, by omega⟩

/-- The union of the multiple masks of a list of (prime, doublings) pairs. -/
def cmask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pk :: rest => rep pk.1 (2 * pk.1) pk.2 ||| cmask rest

theorem testBit_cmask (x : ℕ) : ∀ D : List (ℕ × ℕ), (cmask D).testBit x = true ↔
    ∃ pk ∈ D, ∃ j, j < 2 ^ pk.2 ∧ x = 2 * pk.1 + j * pk.1 := by
  intro D
  induction D with
  | nil => simp [cmask]
  | cons pk rest ih =>
    simp only [cmask, Nat.testBit_or, Bool.or_eq_true, testBit_rep, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨pk, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, hq | hq, h⟩
      · subst hq
        exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

/-- Bits `2, …, N`. -/
def amask (N : ℕ) : ℕ := (2 ^ (N - 1) - 1) <<< 2

/-- The numbers in `[2, N]` outside `C`. -/
def qQ (N C : ℕ) : ℕ := amask N ^^^ (C &&& amask N)

/-- The numbers `x` with `x` and `x - 2` in `qQ N C`. -/
def qm (N C : ℕ) : ℕ := qQ N C &&& (qQ N C <<< 2)

theorem testBit_qQ (N C x : ℕ) : (qQ N C).testBit x =
    (decide (x ≥ 2) && decide (x - 2 < N - 1) && !C.testBit x) := by
  simp only [qQ, amask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  cases decide (x ≥ 2) <;> cases decide (x - 2 < N - 1) <;> cases C.testBit x <;> rfl

theorem testBit_qm (N C x : ℕ) : (qm N C).testBit x =
    ((qQ N C).testBit x && (decide (x ≥ 2) && (qQ N C).testBit (x - 2))) := by
  simp only [qm, Nat.testBit_and, Nat.testBit_shiftLeft]

/-- `true` when the list is strictly increasing. -/
def incr : List ℕ → Bool
  | a :: b :: l => decide (a < b) && incr (b :: l)
  | _ => true

theorem incr_head : ∀ (l : List ℕ) (a : ℕ), incr (a :: l) = true → ∀ y ∈ l, a < y := by
  intro l
  induction l with
  | nil => intro a _ y hy; simp at hy
  | cons b l ih =>
    intro a h y hy
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 y hy)

theorem incr_tail (a : ℕ) (l : List ℕ) (h : incr (a :: l) = true) : incr l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [incr, Bool.and_eq_true] at h
    exact h.2

theorem incr_nodup : ∀ l : List ℕ, incr l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
    intro h
    exact List.nodup_cons.mpr ⟨fun hm => lt_irrefl a (incr_head l a h a hm), ih (incr_tail a l h)⟩

/-- The upper twin primes up to 82502, in increasing order. -/
def Ulist : List ℕ :=
  [5, 7, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 181, 193, 199, 229,
  241, 271, 283, 313, 349, 421, 433, 463, 523, 571, 601, 619, 643, 661, 811, 823,
  829, 859, 883, 1021, 1033, 1051, 1063, 1093, 1153, 1231, 1279, 1291, 1303, 1321, 1429, 1453,
  1483, 1489, 1609, 1621, 1669, 1699, 1723, 1789, 1873, 1879, 1933, 1951, 1999, 2029, 2083, 2089,
  2113, 2131, 2143, 2239, 2269, 2311, 2341, 2383, 2551, 2593, 2659, 2689, 2713, 2731, 2791, 2803,
  2971, 3001, 3121, 3169, 3253, 3259, 3301, 3331, 3361, 3373, 3391, 3463, 3469, 3529, 3541, 3559,
  3583, 3673, 3769, 3823, 3853, 3919, 3931, 4003, 4021, 4051, 4093, 4129, 4159, 4219, 4231, 4243,
  4261, 4273, 4339, 4423, 4483, 4519, 4549, 4639, 4651, 4723, 4789, 4801, 4933, 4969, 5011, 5023,
  5101, 5233, 5281, 5419, 5443, 5479, 5503, 5521, 5641, 5653, 5659, 5743, 5851, 5869, 5881, 6091,
  6133, 6199, 6271, 6301, 6361, 6451, 6553, 6571, 6661, 6691, 6703, 6763, 6781, 6793, 6829, 6871,
  6949, 6961, 7129, 7213, 7309, 7333, 7351, 7459, 7489, 7549, 7561, 7591, 7759, 7879, 7951, 8011,
  8089, 8221, 8233, 8293, 8389, 8431, 8539, 8599, 8629, 8821, 8839, 8863, 8971, 9001, 9013, 9043,
  9241, 9283, 9343, 9421, 9433, 9439, 9463, 9631, 9679, 9721, 9769, 9859, 9931, 10009, 10039, 10069,
  10093, 10141, 10273, 10303, 10333, 10429, 10459, 10501, 10531, 10711, 10861, 10891, 10939, 11059, 11071, 11119,
  11161, 11173, 11353, 11491, 11551, 11701, 11719, 11779, 11833, 11941, 11971, 12043, 12073, 12109, 12163, 12241,
  12253, 12379, 12541, 12613, 12823, 12919, 13003, 13009, 13219, 13339, 13399, 13681, 13693, 13711, 13723, 13759,
  13831, 13879, 13903, 13933, 13999, 14011, 14083, 14251, 14323, 14389, 14449, 14551, 14563, 14593, 14629, 14869,
  15139, 15271, 15289, 15331, 15361, 15583, 15643, 15649, 15733, 15739, 15889, 15973, 16063, 16069, 16141, 16189,
  16231, 16363, 16453, 16633, 16651, 16693, 16831, 16903, 16981, 17029, 17191, 17209, 17293, 17389, 17419, 17491,
  17581, 17599, 17659, 17683, 17749, 17791, 17839, 17911, 17923, 17959, 17989, 18043, 18049, 18061, 18121, 18133,
  18253, 18289, 18313, 18523, 18541, 18913, 18919, 19081, 19141, 19183, 19213, 19381, 19423, 19429, 19471, 19543,
  19699, 19753, 19843, 19891, 19963, 19993, 20023, 20149, 20233, 20359, 20443, 20479, 20509, 20551, 20641, 20719,
  20749, 20773, 20809, 20899, 20983, 21013, 21019, 21061, 21193, 21319, 21379, 21493, 21523, 21559, 21589, 21601,
  21613, 21649, 21739, 21841, 22039, 22093, 22111, 22159, 22273, 22279, 22369, 22483, 22543, 22573, 22621, 22639,
  22699, 22741, 22861, 22963, 23029, 23041, 23059, 23203, 23293, 23371, 23539, 23563, 23629, 23671, 23689, 23743,
  23833, 23911, 24109, 24181, 24373, 24421, 24919, 24979, 25033, 25171, 25303, 25309, 25411, 25471, 25579, 25603,
  25801, 25849, 25933, 25999, 26113, 26251, 26263, 26683, 26701, 26713, 26731, 26863, 26881, 26893, 26953, 27061,
  27109, 27241, 27283, 27409, 27481, 27529, 27541, 27583, 27691, 27739, 27751, 27793, 27919, 27943, 28099, 28111,
  28183, 28279, 28309, 28351, 28411, 28549, 28573, 28621, 28663, 28753, 29023, 29131, 29209, 29389, 29401, 29569,
  29671, 29761, 29881, 30013, 30091, 30139, 30271, 30391, 30469, 30493, 30559, 30841, 30853, 30871, 31081, 31123,
  31153, 31183, 31249, 31321, 31393, 31513, 31543, 31723, 31729, 31771, 31849, 32029, 32059, 32119, 32143, 32191,
  32299, 32323, 32371, 32413, 32443, 32533, 32563, 32611, 32719, 32803, 32833, 32911, 32941, 32971, 33073, 33151,
  33181, 33289, 33331, 33349, 33589, 33601, 33619, 33751, 33769, 33811, 33829, 34033, 34129, 34159, 34213, 34261,
  34303, 34369, 34471, 34501, 34513, 34591, 34651, 34759, 34843, 34849, 34963, 35053, 35083, 35281, 35449, 35509,
  35533, 35593, 35731, 35803, 35839, 35899, 36013, 36109, 36343, 36469, 36529, 36781, 36793, 36901, 36931, 37021,
  37201, 37309, 37339, 37363, 37549, 37573, 37591, 37693, 37783, 37813, 37993, 38239, 38329, 38449, 38461, 38569,
  38611, 38653, 38671, 38713, 38749, 38923, 39043, 39163, 39229, 39241, 39343, 39373, 39511, 39829, 39841, 40039,
  40129, 40153, 40429, 40531, 40639, 40699, 40849, 41143, 41179, 41203, 41233, 41389, 41413, 41521, 41611, 41761,
  41851, 41959, 41983, 42019, 42073, 42181, 42223, 42283, 42409, 42463, 42571, 42643, 42703, 42841, 42901, 43051,
  43321, 43399, 43543, 43579, 43609, 43651, 43783, 43789, 43891, 43963, 44029, 44089, 44131, 44203, 44269, 44281,
  44383, 44533, 44623, 44701, 44773, 45121, 45139, 45181, 45319, 45343, 45589, 45823, 46051, 46093, 46183, 46273,
  46309, 46351, 46441, 46591, 46681, 46771, 46819, 46831, 47059, 47149, 47353, 47389, 47419, 47659, 47701, 47713,
  47743, 47779, 47809, 48121, 48313, 48409, 48481, 48541, 48649, 48679, 48733, 48781, 48823, 48859, 48871, 48991,
  49033, 49123, 49171, 49201, 49279, 49333, 49369, 49393, 49411, 49531, 49549, 49669, 49741, 49789, 49921, 49939,
  49993, 50023, 50053, 50131, 50263, 50461, 50551, 50593, 50893, 50971, 51061, 51133, 51199, 51241, 51343, 51349,
  51421, 51439, 51481, 51721, 51769, 51829, 51871, 51973, 52069, 52183, 52291, 52363, 52543, 52711, 52861, 52903,
  53089, 53149, 53173, 53233, 53269, 53281, 53551, 53593, 53611, 53719, 53899, 54013, 54403, 54421, 54499, 54541,
  54583, 54631, 54919, 55051, 55219, 55333, 55339, 55441, 55621, 55633, 55663, 55819, 55903, 55933, 56041, 56101,
  56209, 56239, 56269, 56479, 56503, 56533, 56599, 56713, 56809, 56893, 56911, 56923, 57193, 57223, 57271, 57331,
  57349, 57529, 57559, 57793, 57901, 58111, 58153, 58171, 58231, 58369, 58393, 58441, 58453, 58603, 58789, 58909,
  59011, 59023, 59053, 59209, 59221, 59359, 59419, 59443, 59473, 59629, 59671, 60091, 60103, 60169, 60259, 60649,
  60661, 60763, 60889, 60901, 60919, 61153, 61333, 61381, 61471, 61561, 61981, 62131, 62143, 62191, 62299, 62929,
  62971, 62983, 62989, 63031, 63199, 63313, 63391, 63421, 63589, 63601, 63649, 63691, 63841, 64153, 64189, 64303,
  64453, 64579, 64663, 64783, 64879, 64921, 65029, 65101, 65173, 65269, 65449, 65521, 65539, 65581, 65701, 65719,
  65731, 65839, 65929, 65983, 66109, 66361, 66571, 66751, 66853, 66949, 67141, 67189, 67213, 67219, 67273, 67411,
  67429, 67579, 67759, 67933, 68113, 68209, 68281, 68449, 68491, 68713, 68821, 68881, 68899, 69031, 69151, 69193,
  69259, 69403, 69493, 69499, 69739, 69763, 69829, 69859, 69931, 70003, 70123, 70141, 70183, 70201, 70381, 70459,
  70489, 70573, 70621, 70843, 70879, 70921, 70951, 70981, 70999, 71263, 71329, 71341, 71389, 71413, 71473, 71551,
  71713, 71809, 71881, 72091, 72103, 72169, 72223, 72229, 72253, 72271, 72469, 72649, 72673, 72871, 73039, 73063,
  73363, 73609, 73681, 73849, 74101, 74161, 74203, 74383, 74413, 74509, 74611, 74719, 74731, 74761, 75013, 75169,
  75211, 75391, 75403, 75541, 75619, 75709, 75991, 76003, 76081, 76159, 76261, 76369, 76423, 76543, 76651, 76831,
  76873, 76963, 77239, 77263, 77269, 77419, 77479, 77491, 77551, 77689, 77713, 78139, 78193, 78439, 78511, 78541,
  78571, 78781, 78889, 78979, 79153, 79231, 79399, 79561, 79633, 79693, 79699, 79813, 79843, 79903, 79999, 80149,
  80209, 80233, 80449, 80473, 80491, 80629, 80671, 80683, 80749, 80779, 80833, 80911, 81019, 81043, 81049, 81199,
  81283, 81373, 81553, 81649, 81703, 81901, 81931, 81973, 82009, 82039, 82141, 82219, 82351, 82471]

/-- Entry `n - 1` is the least number with exactly `n` representations, for `n = 1, …, 100`. -/
def mlist : List ℕ :=
  [12, 50, 116, 242, 290, 212, 704, 662, 1292, 1334,
  2072, 1892, 2342, 3722, 3614, 2312, 3542, 4790, 4412, 6122,
  4202, 3572, 5702, 5252, 6722, 5852, 6512, 8402, 10892, 8192,
  6932, 10952, 10292, 11972, 10922, 14282, 11552, 16382, 17252, 17222,
  18062, 16172, 18482, 13862, 20132, 17852, 16592, 23102, 22472, 28382,
  24992, 29822, 28562, 21212, 32342, 34232, 27722, 34202, 22682, 27302,
  33812, 33392, 35072, 43682, 38810, 30032, 44312, 47462, 34412, 37622,
  46412, 40952, 43472, 50822, 56492, 36962, 52292, 54602, 39272, 46202,
  51482, 63002, 68252, 51872, 43892, 59672, 77282, 79802, 71402, 66572,
  61712, 70382, 72932, 67652, 55862, 64262, 71192, 82502, 74342, 78962]

/-- The primes below 288 with the number of doublings that covers their multiples up to 82502. -/
def Dlist : List (ℕ × ℕ) :=
  [(2, 16), (3, 15), (5, 15), (7, 14), (11, 13), (13, 13), (17, 13), (19, 13),
  (23, 12), (29, 12), (31, 12), (37, 12), (41, 11), (43, 11), (47, 11), (53, 11),
  (59, 11), (61, 11), (67, 11), (71, 11), (73, 11), (79, 11), (83, 10), (89, 10),
  (97, 10), (101, 10), (103, 10), (107, 10), (109, 10), (113, 10), (127, 10), (131, 10),
  (137, 10), (139, 10), (149, 10), (151, 10), (157, 10), (163, 9), (167, 9), (173, 9),
  (179, 9), (181, 9), (191, 9), (193, 9), (197, 9), (199, 9), (211, 9), (223, 9),
  (227, 9), (229, 9), (233, 9), (239, 9), (241, 9), (251, 9), (257, 9), (263, 9),
  (269, 9), (271, 9), (277, 9), (281, 9), (283, 9)]

/-- The number of pairs `(u, m - u)` with `u ∈ Ulist`, `u < m - u` and `m - u` in the mask. -/
def cnt (m : ℕ) : ℕ :=
  (Ulist.filter (fun u => decide (u < m - u) && (bitsOf Ulist).testBit (m - u))).length

set_option maxRecDepth 100000 in
theorem dlist_ok : Dlist.all (fun pk => decide (2 ≤ pk.1) && decide (82502 / pk.1 < 2 ^ pk.2 + 2))
    = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dlist_primes : (List.range 288).all (fun p => !prB p || (Dlist.map Prod.fst).contains p)
    = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The sieve: the upper twin primes up to 82502 are exactly the entries of `Ulist`. -/
theorem mask_ok : qm 82502 (cmask Dlist) = bitsOf Ulist := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ulist_ok : incr Ulist = true ∧ Ulist.all (fun u => decide (u ≤ 82502)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The counts for all 100 values. -/
theorem counts_ok : chkB (fun n => decide (n = 0) || decide (100 < n) ||
    (cnt (mlist.getD (n - 1) 0) == n && decide (mlist.getD (n - 1) 0 ≤ 82502))) 0 7 = true := by
  decide +kernel

theorem prime_iff (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 82502) :
    x.Prime ↔ (cmask Dlist).testBit x = false := by
  have hD := List.all_eq_true.mp dlist_ok
  constructor
  · intro hp
    by_contra hb
    rw [Bool.not_eq_false, testBit_cmask] at hb
    obtain ⟨pk, hmem, j, -, hxe⟩ := hb
    have h1 := hD pk hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have e : x = (j + 2) * pk.1 := by rw [hxe]; ring
    rw [e] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
  · intro hb
    by_contra hp
    have hpp : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
    have hlt : x.minFac < 288 := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : 288 * 288 ≤ x.minFac ^ 2 := by nlinarith
      omega
    have hin : x.minFac ∈ Dlist.map Prod.fst := by
      have := List.all_eq_true.mp dlist_primes x.minFac (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
      rcases this with h | h
      · exact absurd ((prB_iff _).mpr hpp) (by rw [h]; decide)
      · exact h
    obtain ⟨pk, hmem, hpk⟩ := List.mem_map.mp hin
    have h1 := hD pk hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    set p := x.minFac with hp_def
    have hdvd : p ∣ x := Nat.minFac_dvd x
    have hq : x = p * (x / p) := (Nat.mul_div_cancel' hdvd).symm
    have hpq : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hqN : x / p ≤ 82502 / p := Nat.div_le_div_right hx
    rw [hpk] at h1
    have hbit : (cmask Dlist).testBit x = true := by
      rw [testBit_cmask]
      refine ⟨pk, hmem, x / p - 2, by omega, ?_⟩
      rw [hpk]
      have e : 2 * p + (x / p - 2) * p = (x / p) * p := by
        have : 2 ≤ x / p := by omega
        rw [Nat.sub_mul]
        have : 2 * p ≤ x / p * p := Nat.mul_le_mul_right p this
        omega
      rw [e, mul_comm]
      exact hq
    rw [hb] at hbit
    exact absurd hbit (by decide)

theorem ut_iff (x : ℕ) (hx : x ≤ 82502) :
    IsUpperTwinPrime x ↔ (bitsOf Ulist).testBit x = true := by
  rw [← mask_ok, testBit_qm, testBit_qQ, testBit_qQ]
  unfold IsUpperTwinPrime
  by_cases h4 : 4 ≤ x
  · rw [prime_iff x (by omega) hx, prime_iff (x - 2) (by omega) (by omega),
      decide_eq_true (show x ≥ 2 by omega), decide_eq_true (show x - 2 < 82502 - 1 by omega),
      decide_eq_true (show x - 2 ≥ 2 by omega), decide_eq_true (show x - 2 - 2 < 82502 - 1 by omega)]
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
  · have hn : ¬ (x - 2).Prime := by
      have : x - 2 ≤ 1 := by omega
      interval_cases h : x - 2 <;> norm_num
    rw [decide_eq_false (show ¬ x - 2 ≥ 2 by omega)]
    simp [hn]

theorem ways_eq (m : ℕ) (hm : m ≤ 82502) : ways m = cnt m := by
  have hle : ∀ u ∈ Ulist, u ≤ 82502 := by
    intro u hu
    have := List.all_eq_true.mp ulist_ok.2 u hu
    simpa using this
  have hset : {pq : ℕ × ℕ | pq.1 < pq.2 ∧ IsUpperTwinPrime pq.1 ∧ IsUpperTwinPrime pq.2 ∧
      pq.1 + pq.2 = m} = ((Ulist.filter (fun u => decide (u < m - u) &&
        (bitsOf Ulist).testBit (m - u))).toFinset.image (fun u => (u, m - u)) :
          Set (ℕ × ℕ)) := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, List.coe_toFinset, Set.mem_image,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, hp, hq, hs⟩
      have hq' : m - p = q := by omega
      refine ⟨p, ⟨(testBit_bitsOf _ _).1 ((ut_iff p (by omega)).1 hp), by omega, ?_⟩, rfl, hq'⟩
      rw [hq']
      exact (ut_iff q (by omega)).1 hq
    · rintro ⟨u, ⟨hu, hlt, hb⟩, rfl, rfl⟩
      exact ⟨hlt, (ut_iff u (hle u hu)).2 ((testBit_bitsOf _ _).2 hu),
        (ut_iff _ (by omega)).2 hb, by omega⟩
  unfold ways cnt
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b h => (Prod.mk.inj h).1),
    List.toFinset_card_of_nodup ((incr_nodup _ ulist_ok.1).filter _)]

theorem main_proof : ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ m : ℕ, ways m = n := by
  intro n hn h1
  have h := chkB_sound _ 7 0 counts_ok n (Nat.zero_le _) (by norm_num; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | ⟨hc, hle⟩
  · omega
  · omega
  · exact ⟨_, (ways_eq _ hle).trans hc⟩

end OMA.Proof_oeis_a396527_R1_H1

theorem OMA.solution : OMA.R_oeis_a396527_R1.H1 :=
  OMA.Proof_oeis_a396527_R1_H1.main_proof
