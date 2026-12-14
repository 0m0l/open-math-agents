import OMAReductions.R_oeis_a188672_R1
import Mathlib.NumberTheory.Chebyshev

/-!
Strict prime-power windows for A188672. The bounded range is checked by
overlapping intervals, each certified by one explicit prime power. Above
1,319,007 the two estimates of Rosser and Schoenfeld (1975), Theorem 6,
give a prime in (x, 1.01 x]. The interval is strictly shorter than x/56.
-/

namespace OMA.R_oeis_a188672_R1_H1_R1

/-- Rosser and Schoenfeld (1975), Theorem 6, upper estimate. -/
def H1 : Prop := ∀ x : ℝ, 0 < x → Chebyshev.theta x < (1001102 / 1000000 : ℝ) * x

/-- Rosser and Schoenfeld (1975), Theorem 6, lower estimate. -/
def H2 : Prop := ∀ x : ℝ, 1319007 ≤ x → (998684 / 1000000 : ℝ) * x < Chebyshev.theta x

section

private def checkCover (lo hi scale stop : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], a => decide (stop ≤ a)
  | (p,k)::tail, a =>
    let w := scale * p^k
    decide ((2≤p ∧ p.minFac=p) ∧ 0 < k ∧ lo*a < w ∧ w < hi*a) &&
      checkCover lo hi scale stop tail ((w-1)/lo+1)

private theorem cover_sound {lo hi scale stop : ℕ} (hlo : 0<lo) :
    ∀ (rows : List (ℕ × ℕ)) (a : ℕ), checkCover lo hi scale stop rows a = true →
    ∀ x : ℕ, a≤x → x<stop →
      ∃ q : ℕ, IsPrimePow q ∧ lo*x < scale*q ∧ scale*q < hi*x := by
  intro rows
  induction rows with
  | nil =>
    intro a h x ha hb
    simp only [checkCover,decide_eq_true_eq] at h
    omega
  | cons row rows ih =>
    obtain ⟨p,k⟩ := row
    intro a h x ha hb
    simp only [checkCover,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hP,hk,hstart,hhi⟩,rest⟩ := h
    have hp := Nat.prime_def_minFac.mpr hP
    let w := scale*p^k
    by_cases hs : x ≤ (w-1)/lo
    · have hm : x*lo ≤ w-1 := (Nat.le_div_iff_mul_le hlo).mp hs
      have hw : 0 < w := (Nat.zero_le _).trans_lt hstart
      have low : lo*x < w := by
        rw [Nat.mul_comm]
        omega
      have high : w < hi*x := hhi.trans_le (Nat.mul_le_mul_left hi ha)
      exact ⟨p^k,⟨p,k,hp.prime,hk,rfl⟩,low,high⟩
    · exact ih ((w-1)/lo+1) rest x (by omega) hb

/-- A jump of the Chebyshev theta function supplies a prime with the correct endpoints. -/
private theorem prime_of_theta_rise {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hrise : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ y := by
  classical
  by_contra hnone
  have heq : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊y⌋₊ := by
    ext p
    constructor
    · exact fun hp => Nat.primesLE_mono (Nat.floor_le_floor hxy) hp
    · intro hp
      obtain ⟨hp_le,hp_prime⟩ := Nat.mem_primesLE.mp hp
      have hpy := (Nat.le_floor_iff (hx.trans hxy)).mp hp_le
      have hpx : (p : ℝ) ≤ x := le_of_not_gt fun h => hnone ⟨p,hp_prime,h,hpy⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx).mpr hpx,hp_prime⟩
  rw [Chebyshev.theta_eq_sum_primesLE x,Chebyshev.theta_eq_sum_primesLE y,heq] at hrise
  exact (lt_irrefl _ hrise)

private theorem tail_prime (hu : H1) (hl : H2) (x : ℕ) (hx : 1319007 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ 56*q < 57*x := by
  let y : ℝ := (101 / 100 : ℝ)*x
  have xpos : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hxy : (x:ℝ)≤y := by dsimp [y]; linarith
  have ylarge : (1319007:ℝ)≤y := (by exact_mod_cast hx : (1319007:ℝ)≤x).trans hxy
  have upper := hu x xpos
  have lower := hl y ylarge
  have hrise : Chebyshev.theta x < Chebyshev.theta y := by dsimp [y] at lower; linarith
  obtain ⟨q,hq,hxq,hqy⟩ := prime_of_theta_rise xpos.le hxy hrise
  have hshort : (56:ℝ)*q < 57*x := by dsimp [y] at hqy; linarith
  exact ⟨q,hq,by exact_mod_cast hxq,by exact_mod_cast hshort⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u00 (x : ℕ) (hx : 1338≤x) (hx' : x<1889) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 1889)
    (by decide)
    [(1361,1), (1381,1), (1399,1), (1423,1), (1447,1), (1471,1), (1493,1), (1511,1), (1531,1),
    (1553,1), (1579,1), (1607,1), (1627,1), (1637,1), (1663,1), (41,2), (1709,1), (1733,1),
    (1759,1), (1789,1), (1811,1), (1831,1), (1861,1), (1889,1)]
    1338 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u01 (x : ℕ) (hx : 1889≤x) (hx' : x<2633) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 2633)
    (by decide)
    [(1913,1), (1933,1), (1951,1), (1979,1), (2011,1), (2039,1), (2069,1), (2099,1), (2131,1),
    (2161,1), (13,3), (2221,1), (2251,1), (2287,1), (2311,1), (2351,1), (2389,1), (2423,1),
    (2459,1), (2477,1), (2521,1), (2557,1), (2593,1), (2633,1)]
    1889 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u02 (x : ℕ) (hx : 2633≤x) (hx' : x<3863) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 3863)
    (by decide)
    [(2677,1), (2719,1), (2767,1), (53,2), (2857,1), (2903,1), (2953,1), (3001,1), (3049,1),
    (3089,1), (3137,1), (3191,1), (3229,1), (3271,1), (3329,1), (3373,1), (3433,1), (3491,1),
    (3547,1), (3607,1), (3671,1), (3733,1), (3797,1), (3863,1)]
    2633 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u03 (x : ℕ) (hx : 3863≤x) (hx' : x<5749) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 5749)
    (by decide)
    [(3931,1), (4001,1), (4057,1), (4129,1), (4201,1), (4273,1), (4349,1), (4423,1), (4493,1),
    (4567,1), (4643,1), (4723,1), (4801,1), (4877,1), (4957,1), (71,2), (5119,1), (5209,1),
    (5297,1), (5387,1), (5483,1), (5573,1), (5669,1), (5749,1)]
    3863 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u04 (x : ℕ) (hx : 5749≤x) (hx' : x<8609) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 8609)
    (by decide)
    [(5851,1), (5953,1), (6053,1), (6151,1), (6257,1), (6367,1), (6473,1), (6581,1), (6691,1),
    (6803,1), (6917,1), (7039,1), (7159,1), (7283,1), (7411,1), (7541,1), (7673,1), (7793,1),
    (7927,1), (8059,1), (2,13), (8329,1), (8467,1), (8609,1)]
    5749 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u05 (x : ℕ) (hx : 8609≤x) (hx' : x<12923) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 12923)
    (by decide)
    [(8761,1), (8893,1), (9049,1), (9209,1), (9371,1), (9533,1), (9697,1), (9859,1), (10009,1),
    (10181,1), (10357,1), (10531,1), (10711,1), (10891,1), (11083,1), (11279,1), (11471,1), (11657,1),
    (11863,1), (12073,1), (12281,1), (12497,1), (12713,1), (12923,1)]
    8609 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u06 (x : ℕ) (hx : 12923≤x) (hx' : x<19507) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 19507)
    (by decide)
    [(13151,1), (13381,1), (13619,1), (13859,1), (14087,1), (14327,1), (14563,1), (14821,1), (15083,1),
    (15349,1), (15619,1), (15889,1), (16141,1), (16427,1), (16703,1), (16993,1), (17293,1), (17599,1),
    (17911,1), (18229,1), (18553,1), (18869,1), (19183,1), (19507,1)]
    12923 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u07 (x : ℕ) (hx : 19507≤x) (hx' : x<29611) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 29611)
    (by decide)
    [(19853,1), (20201,1), (20551,1), (20903,1), (21269,1), (21647,1), (22031,1), (22409,1), (22807,1),
    (23209,1), (23623,1), (24043,1), (24469,1), (24889,1), (25321,1), (25771,1), (26227,1), (26693,1),
    (27143,1), (27617,1), (28109,1), (28607,1), (29101,1), (29611,1)]
    19507 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u08 (x : ℕ) (hx : 29611≤x) (hx' : x<45083) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 45083)
    (by decide)
    [(30139,1), (30677,1), (31223,1), (31771,1), (32327,1), (32887,1), (33469,1), (34061,1), (34667,1),
    (35281,1), (35911,1), (36551,1), (37201,1), (37861,1), (38501,1), (39181,1), (39877,1), (40583,1),
    (41299,1), (42023,1), (42773,1), (43517,1), (44293,1), (45083,1)]
    29611 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u09 (x : ℕ) (hx : 45083≤x) (hx' : x<68749) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 68749)
    (by decide)
    [(45887,1), (46703,1), (47533,1), (48371,1), (49223,1), (50101,1), (50993,1), (51899,1), (52817,1),
    (53759,1), (54713,1), (55681,1), (56671,1), (57679,1), (58699,1), (59747,1), (60811,1), (61879,1),
    (62983,1), (64091,1), (65213,1), (66377,1), (67559,1), (68749,1)]
    45083 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u10 (x : ℕ) (hx : 68749≤x) (hx' : x<104831) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 104831)
    (by decide)
    [(69959,1), (71191,1), (72461,1), (73751,1), (75041,1), (76379,1), (77731,1), (79111,1), (80513,1),
    (81943,1), (83401,1), (84871,1), (86381,1), (87917,1), (89477,1), (91033,1), (92657,1), (94309,1),
    (95989,1), (97687,1), (99431,1), (101203,1), (103007,1), (104831,1)]
    68749 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u11 (x : ℕ) (hx : 104831≤x) (hx' : x<160019) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 160019)
    (by decide)
    [(106699,1), (108587,1), (110503,1), (112459,1), (114467,1), (116507,1), (118583,1), (120691,1), (122839,1),
    (125029,1), (127261,1), (129533,1), (131839,1), (134191,1), (136573,1), (138977,1), (141443,1), (143953,1),
    (146521,1), (149119,1), (151771,1), (154459,1), (157217,1), (160019,1)]
    104831 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u12 (x : ℕ) (hx : 160019≤x) (hx' : x<244423) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 244423)
    (by decide)
    [(162859,1), (165749,1), (168697,1), (171707,1), (174773,1), (177893,1), (181063,1), (184291,1), (187573,1),
    (190921,1), (194323,1), (197779,1), (201307,1), (204887,1), (208529,1), (212243,1), (216023,1), (219871,1),
    (223781,1), (227743,1), (231809,1), (235927,1), (240139,1), (244423,1)]
    160019 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u13 (x : ℕ) (hx : 244423≤x) (hx' : x<373273) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 373273)
    (by decide)
    [(248783,1), (253159,1), (257671,1), (262271,1), (266953,1), (271703,1), (276553,1), (281431,1), (286453,1),
    (291563,1), (296767,1), (302053,1), (307423,1), (312899,1), (318473,1), (324151,1), (329899,1), (335771,1),
    (341749,1), (347849,1), (354047,1), (360337,1), (366733,1), (373273,1)]
    244423 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u14 (x : ℕ) (hx : 373273≤x) (hx' : x<570499) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 570499)
    (by decide)
    [(379931,1), (386713,1), (393611,1), (400619,1), (407747,1), (415013,1), (422407,1), (429943,1), (437587,1),
    (445363,1), (453311,1), (461393,1), (469631,1), (478001,1), (486527,1), (495211,1), (504047,1), (513047,1),
    (522199,1), (531521,1), (541007,1), (550663,1), (560491,1), (570499,1)]
    373273 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u15 (x : ℕ) (hx : 570499≤x) (hx' : x<872017) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 872017)
    (by decide)
    [(580673,1), (591023,1), (601543,1), (612263,1), (623171,1), (634279,1), (645599,1), (657127,1), (668851,1),
    (680783,1), (692933,1), (705293,1), (717887,1), (730679,1), (743711,1), (756971,1), (770459,1), (784213,1),
    (798199,1), (812443,1), (826939,1), (841697,1), (856721,1), (872017,1)]
    570499 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem u16 (x : ℕ) (hx : 872017≤x) (hx' : x<1319007) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 56) (stop := 1319007)
    (by decide)
    [(887581,1), (903421,1), (919531,1), (935903,1), (952597,1), (969599,1), (986903,1), (1004501,1), (1022429,1),
    (1040671,1), (1059251,1), (1078163,1), (1097413,1), (1117009,1), (1136951,1), (1157251,1), (1177901,1), (1198927,1),
    (1220333,1), (1242121,1), (1264301,1), (1286843,1), (1309817,1), (1333193,1)]
    872017 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s02 (x : ℕ) (hx : 2≤x) (hx' : x<669) :
    ∃ q : ℕ, IsPrimePow q ∧ 2*x < 1*q ∧ 1*q < 3*x :=
  cover_sound (lo := 2) (hi := 3) (scale := 1) (stop := 669)
    (by decide)
    [(5,1), (2,3), (11,1), (17,1), (5,2), (37,1), (53,1), (79,1), (113,1),
    (13,2), (251,1), (373,1), (557,1), (829,1), (1237,1), (43,2)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s03 (x : ℕ) (hx : 2≤x) (hx' : x<446) :
    ∃ q : ℕ, IsPrimePow q ∧ 3*x < 1*q ∧ 1*q < 4*x :=
  cover_sound (lo := 3) (hi := 4) (scale := 1) (stop := 446)
    (by decide)
    [(7,1), (11,1), (13,1), (19,1), (3,3), (2,5), (43,1), (59,1), (79,1),
    (107,1), (139,1), (181,1), (3,5), (317,1), (421,1), (563,1), (751,1), (997,1),
    (11,3), (1759,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s04 (x : ℕ) (hx : 2≤x) (hx' : x<335) :
    ∃ q : ℕ, IsPrimePow q ∧ 4*x < 1*q ∧ 1*q < 5*x :=
  cover_sound (lo := 4) (hi := 5) (scale := 1) (stop := 335)
    (by decide)
    [(3,2), (13,1), (19,1), (23,1), (29,1), (37,1), (7,2), (2,6), (79,1),
    (97,1), (11,2), (151,1), (181,1), (229,1), (17,2), (19,2), (449,1), (563,1),
    (701,1), (877,1), (1097,1), (1373,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s05 (x : ℕ) (hx : 2≤x) (hx' : x<268) :
    ∃ q : ℕ, IsPrimePow q ∧ 5*x < 1*q ∧ 1*q < 6*x :=
  cover_sound (lo := 5) (hi := 6) (scale := 1) (stop := 268)
    (by decide)
    [(11,1), (17,1), (23,1), (29,1), (2,5), (41,1), (53,1), (2,6), (73,1),
    (89,1), (107,1), (131,1), (157,1), (191,1), (233,1), (281,1), (337,1), (401,1),
    (479,1), (571,1), (683,1), (821,1), (983,1), (1181,1), (1409,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s06 (x : ℕ) (hx : 2≤x) (hx' : x<223) :
    ∃ q : ℕ, IsPrimePow q ∧ 6*x < 1*q ∧ 1*q < 7*x :=
  cover_sound (lo := 6) (hi := 7) (scale := 1) (stop := 223)
    (by decide)
    [(13,1), (19,1), (3,3), (2,5), (41,1), (47,1), (53,1), (61,1), (73,1),
    (89,1), (103,1), (5,3), (139,1), (167,1), (193,1), (229,1), (271,1), (317,1),
    (367,1), (433,1), (509,1), (593,1), (691,1), (811,1), (947,1), (1103,1), (1283,1),
    (1493,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s09 (x : ℕ) (hx : 2≤x) (hx' : x<149) :
    ∃ q : ℕ, IsPrimePow q ∧ 9*x < 1*q ∧ 1*q < 10*x :=
  cover_sound (lo := 9) (hi := 10) (scale := 1) (stop := 149)
    (by decide)
    [(19,1), (29,1), (37,1), (7,2), (59,1), (67,1), (79,1), (89,1), (97,1),
    (109,1), (2,7), (149,1), (13,2), (181,1), (199,1), (229,1), (257,1), (17,2),
    (317,1), (359,1), (397,1), (449,1), (499,1), (557,1), (619,1), (683,1), (757,1),
    (29,2), (937,1), (1049,1), (1163,1), (1297,1), (1447,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s12 (x : ℕ) (hx : 2≤x) (hx' : x<112) :
    ∃ q : ℕ, IsPrimePow q ∧ 12*x < 1*q ∧ 1*q < 13*x :=
  cover_sound (lo := 12) (hi := 13) (scale := 1) (stop := 112)
    (by decide)
    [(5,2), (37,1), (7,2), (2,6), (73,1), (89,1), (103,1), (113,1), (2,7),
    (139,1), (151,1), (167,1), (181,1), (199,1), (211,1), (233,1), (257,1), (283,1),
    (311,1), (337,1), (373,1), (409,1), (449,1), (491,1), (23,2), (577,1), (631,1),
    (683,1), (739,1), (797,1), (863,1), (929,1), (1013,1), (1103,1), (1193,1), (1297,1),
    (1409,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s13 (x : ℕ) (hx : 2≤x) (hx' : x<103) :
    ∃ q : ℕ, IsPrimePow q ∧ 13*x < 1*q ∧ 1*q < 14*x :=
  cover_sound (lo := 13) (hi := 14) (scale := 1) (stop := 103)
    (by decide)
    [(3,3), (41,1), (53,1), (67,1), (83,1), (97,1), (109,1), (5,3), (139,1),
    (151,1), (167,1), (181,1), (193,1), (199,1), (223,1), (251,1), (277,1), (307,1),
    (331,1), (19,2), (389,1), (419,1), (461,1), (503,1), (541,1), (587,1), (643,1),
    (691,1), (751,1), (811,1), (881,1), (947,1), (1021,1), (1103,1), (1187,1), (1283,1),
    (1381,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s14 (x : ℕ) (hx : 2≤x) (hx' : x<96) :
    ∃ q : ℕ, IsPrimePow q ∧ 14*x < 1*q ∧ 1*q < 15*x :=
  cover_sound (lo := 14) (hi := 15) (scale := 1) (stop := 96)
    (by decide)
    [(29,1), (43,1), (59,1), (73,1), (89,1), (103,1), (113,1), (131,1), (149,1),
    (163,1), (179,1), (193,1), (199,1), (223,1), (239,1), (269,1), (293,1), (313,1),
    (7,3), (373,1), (401,1), (433,1), (463,1), (509,1), (547,1), (599,1), (643,1),
    (683,1), (733,1), (787,1), (853,1), (911,1), (983,1), (1063,1), (1129,1), (1213,1),
    (1303,1), (1409,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s24 (x : ℕ) (hx : 2≤x) (hx' : x<56) :
    ∃ q : ℕ, IsPrimePow q ∧ 24*x < 1*q ∧ 1*q < 25*x :=
  cover_sound (lo := 24) (hi := 25) (scale := 1) (stop := 56)
    (by decide)
    [(7,2), (73,1), (97,1), (11,2), (149,1), (173,1), (199,1), (223,1), (3,5),
    (271,1), (293,1), (317,1), (349,1), (373,1), (397,1), (421,1), (449,1), (467,1),
    (499,1), (523,1), (547,1), (571,1), (599,1), (619,1), (647,1), (673,1), (719,1),
    (743,1), (773,1), (823,1), (863,1), (887,1), (919,1), (971,1), (2,10), (1069,1),
    (1123,1), (1171,1), (1223,1), (1259,1), (1321,1)]
    2 (by decide +kernel) x hx hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s56 (x : ℕ) (hx : 2≤x) (hx' : x<24) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 1*q ∧ 1*q < 57*x :=
  cover_sound (lo := 56) (hi := 57) (scale := 1) (stop := 24)
    (by decide)
    [(113,1), (13,2), (227,1), (283,1), (337,1), (397,1), (449,1), (2,9), (569,1),
    (5,4), (683,1), (739,1), (797,1), (853,1), (911,1), (967,1), (2,10), (1069,1),
    (1129,1), (1193,1), (1249,1), (1307,1)]
    2 (by decide +kernel) x hx hx'

private theorem uniform_finite (x : ℕ) (hx : 1338≤x) (hx' : x<1319007) :
    ∃ q : ℕ, IsPrimePow q ∧ 56*x < 56*q ∧ 56*q < 57*x := by
  by_cases h0 : x < 1889
  · exact u00 x (by omega) h0
  by_cases h1 : x < 2633
  · exact u01 x (by omega) h1
  by_cases h2 : x < 3863
  · exact u02 x (by omega) h2
  by_cases h3 : x < 5749
  · exact u03 x (by omega) h3
  by_cases h4 : x < 8609
  · exact u04 x (by omega) h4
  by_cases h5 : x < 12923
  · exact u05 x (by omega) h5
  by_cases h6 : x < 19507
  · exact u06 x (by omega) h6
  by_cases h7 : x < 29611
  · exact u07 x (by omega) h7
  by_cases h8 : x < 45083
  · exact u08 x (by omega) h8
  by_cases h9 : x < 68749
  · exact u09 x (by omega) h9
  by_cases h10 : x < 104831
  · exact u10 x (by omega) h10
  by_cases h11 : x < 160019
  · exact u11 x (by omega) h11
  by_cases h12 : x < 244423
  · exact u12 x (by omega) h12
  by_cases h13 : x < 373273
  · exact u13 x (by omega) h13
  by_cases h14 : x < 570499
  · exact u14 x (by omega) h14
  by_cases h15 : x < 872017
  · exact u15 x (by omega) h15
  exact u16 x (by omega) hx'

private theorem small_finite (n : ℕ)
    (hn : n ∈ ({2,3,4,5,6,9,12,13,14,24,56} : Finset ℕ)) (r : ℕ) (hr : 2≤r) (hs : r*n<1338) :
    ∃ q : ℕ, IsPrimePow q ∧ n*r<1*q ∧ 1*q<(n+1)*r := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s02 r hr (by omega)
  · exact s03 r hr (by omega)
  · exact s04 r hr (by omega)
  · exact s05 r hr (by omega)
  · exact s06 r hr (by omega)
  · exact s09 r hr (by omega)
  · exact s12 r hr (by omega)
  · exact s13 r hr (by omega)
  · exact s14 r hr (by omega)
  · exact s24 r hr (by omega)
  · exact s56 r hr (by omega)

private theorem uniform_cover (hu : H1) (hl : H2) {x : ℕ} (hx : 1338 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ 56*q < 57*x := by
  by_cases hcut : x < 1319007
  · obtain ⟨q,pp,h1,h2⟩ := uniform_finite x hx hcut
    exact ⟨q,pp,by omega,h2⟩
  · obtain ⟨q,hq,h1,h2⟩ := tail_prime hu hl x (by omega)
    exact ⟨q,hq.isPrimePow,h1,h2⟩

theorem main : H1 → H2 → OMA.R_oeis_a188672_R1.H1 := by
  intro hu hl n hn r hr
  by_cases hs : r*n < 1338
  · obtain ⟨q,hq,h1,h2⟩ := small_finite n hn r (by omega) hs
    exact ⟨q,hq,by simpa only [one_mul,Nat.mul_comm] using h1,
      by simpa only [one_mul,Nat.mul_comm] using h2⟩
  · obtain ⟨q,hq,h1,h2⟩ := uniform_cover hu hl (show 1338≤r*n by omega)
    have hn56 : n ≤ 56 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hn
      omega
    have hwr : r*n ≤ 56*r := by
      simpa only [Nat.mul_comm r 56] using Nat.mul_le_mul_left r hn56
    rw [Nat.mul_add,Nat.mul_one]
    exact ⟨q,hq,h1,by omega⟩

end

end OMA.R_oeis_a188672_R1_H1_R1
