import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1
import Mathlib

theorem pick {p : ℕ} (hp : p.Prime) {a b : ℕ} (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  (Nat.Prime.dvd_mul hp).mp h

theorem eqp {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p ∣ r ^ k) : p = r :=
  (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1.H1 := by
  intro p q e hp hpr hq hpe he u hu j hj hodd heq
  rcases he with rfl | rfl
  all_goals interval_cases j
  all_goals (try (exfalso; revert hodd; decide))
  · have hD : (((4 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((4)) * hu + ((1) * u ^ 7) * heq
    have hdvd : p ∣ 2 ^ 2 := by
      have := (ZMod.natCast_eq_zero_iff 4 p).mp hD
      norm_num; exact this
    have key : p = 2 := by
      exact eqp hpr (by norm_num) hdvd
    rcases key with rfl
    · omega
  · have hD : (((3298 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-240) * u ^ 5 + (311) * u ^ 4 + (-136) * u ^ 3 + (-608) * u ^ 2 + (328) * u + (3298)) * hu + ((240) * u ^ 7 + (-311) * u ^ 6 + (616) * u ^ 5 + (466) * u ^ 4 + (42) * u ^ 3 + (-343) * u ^ 2 + (-222) * u + (164)) * heq
    have hdvd : p ∣ 2 ^ 1 * (17 ^ 1 * (97 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 3298 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 17 ∨ p = 97 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · omega
  · have hD : (((34 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-6) * u ^ 9 + (-4) * u ^ 8 + (3) * u ^ 7 + (2) * u ^ 6 + (2) * u ^ 5 + (19) * u ^ 4 + (7) * u ^ 3 + (-18) * u ^ 2 + (16) * u + (34)) * hu + ((6) * u ^ 7 + (4) * u ^ 6 + (-3) * u ^ 5 + (-2) * u ^ 4 + (10) * u ^ 3 + (1) * u ^ 2 + (-5) * u + (8)) * heq
    have hdvd : p ∣ 2 ^ 1 * (17 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 34 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 17 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((14 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-2) * u ^ 13 + (1) * u ^ 12 + (-1) * u ^ 8 + (2) * u ^ 7 + (-1) * u ^ 4 + (2) * u ^ 2 + (4) * u + (14)) * hu + ((2) * u ^ 7 + (-1) * u ^ 6 + (1) * u ^ 2 + (2) * u + (2)) * heq
    have hdvd : p ∣ 2 ^ 1 * (7 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 14 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 7 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((4 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((1) * u ^ 16 + (-3) * u ^ 8 + (-2) * u ^ 7 + (4)) * hu + ((-1) * u ^ 6) * heq
    have hdvd : p ∣ 2 ^ 2 := by
      have := (ZMod.natCast_eq_zero_iff 4 p).mp hD
      norm_num; exact this
    have key : p = 2 := by
      exact eqp hpr (by norm_num) hdvd
    rcases key with rfl
    · omega
  · have hD : (((3298 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-616) * u ^ 21 + (343) * u ^ 20 + (240) * u ^ 19 + (466) * u ^ 18 + (-222) * u ^ 17 + (311) * u ^ 16 + (-42) * u ^ 15 + (-164) * u ^ 14 + (616) * u ^ 13 + (-343) * u ^ 12 + (992) * u ^ 11 + (80) * u ^ 10 + (-944) * u ^ 9 + (-1723) * u ^ 8 + (-446) * u ^ 7 + (-14) * u ^ 6 + (-1154) * u ^ 5 + (755) * u ^ 4 + (-664) * u ^ 3 + (-80) * u ^ 2 + (328) * u + (3298)) * hu + ((616) * u ^ 7 + (-343) * u ^ 6 + (-240) * u ^ 5 + (-466) * u ^ 4 + (222) * u ^ 3 + (-311) * u ^ 2 + (42) * u + (164)) * heq
    have hdvd : p ∣ 2 ^ 1 * (17 ^ 1 * (97 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 3298 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 17 ∨ p = 97 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · omega
  · have hD : (((34 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-10) * u ^ 25 + (4) * u ^ 24 + (-5) * u ^ 23 + (2) * u ^ 22 + (6) * u ^ 21 + (1) * u ^ 20 + (3) * u ^ 19 + (-8) * u ^ 18 + (10) * u ^ 17 + (-4) * u ^ 16 + (5) * u ^ 15 + (-2) * u ^ 14 + (14) * u ^ 13 + (11) * u ^ 12 + (-1) * u ^ 11 + (14) * u ^ 10 + (-26) * u ^ 9 + (-10) * u ^ 8 + (-13) * u ^ 7 + (12) * u ^ 6 + (2) * u ^ 5 + (-11) * u ^ 4 + (1) * u ^ 3 + (-14) * u ^ 2 + (16) * u + (34)) * hu + ((10) * u ^ 7 + (-4) * u ^ 6 + (5) * u ^ 5 + (-2) * u ^ 4 + (-6) * u ^ 3 + (-1) * u ^ 2 + (-3) * u + (8)) * heq
    have hdvd : p ∣ 2 ^ 1 * (17 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 34 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 17 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((62 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-6) * u ^ 29 + (9) * u ^ 28 + (-8) * u ^ 27 + (8) * u ^ 25 + (-9) * u ^ 24 + (6) * u ^ 23 + (10) * u ^ 22 + (6) * u ^ 21 + (-9) * u ^ 20 + (8) * u ^ 19 + (-8) * u ^ 17 + (9) * u ^ 16 + (6) * u ^ 15 + (-16) * u ^ 14 + (-8) * u ^ 13 + (25) * u ^ 12 + (-24) * u ^ 11 + (2) * u ^ 10 + (14) * u ^ 9 + (-41) * u ^ 8 + (-26) * u ^ 7 + (16) * u ^ 6 + (8) * u ^ 5 + (-25) * u ^ 4 + (24) * u ^ 3 + (-2) * u ^ 2 + (-20) * u + (62)) * hu + ((6) * u ^ 7 + (-9) * u ^ 6 + (8) * u ^ 5 + (-8) * u ^ 3 + (9) * u ^ 2 + (-6) * u + (-10)) * heq
    have hdvd : p ∣ 2 ^ 1 * (31 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 62 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 31 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((4 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((4)) * hu + ((1) * u ^ 15) * heq
    have hdvd : p ∣ 2 ^ 2 := by
      have := (ZMod.natCast_eq_zero_iff 4 p).mp hD
      norm_num; exact this
    have key : p = 2 := by
      exact eqp hpr (by norm_num) hdvd
    rcases key with rfl
    · omega
  · have hD : (((123689666 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-14352994) * u ^ 5 + (9416829) * u ^ 4 + (8255258) * u ^ 3 + (-7573182) * u ^ 2 + (8491900) * u + (123689666)) * hu + ((14352994) * u ^ 15 + (-9416829) * u ^ 14 + (20450730) * u ^ 13 + (17445512) * u ^ 12 + (-777092) * u ^ 11 + (-9774365) * u ^ 10 + (-5947548) * u ^ 9 + (2353034) * u ^ 8 + (4224290) * u ^ 7 + (1031153) * u ^ 6 + (-446534) * u ^ 5 + (-3737244) * u ^ 4 + (1651016) * u ^ 3 + (-950129) * u ^ 2 + (-1663616) * u + (4245950)) * heq
    have hdvd : p ∣ 2 ^ 1 * (61844833 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 123689666 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 61844833 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · have hq' : q = 1932651 := by omega
      subst hq'; norm_num at hq
  · have hD : (((4743554 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-619180) * u ^ 9 + (520079) * u ^ 8 + (-298508) * u ^ 7 + (67648) * u ^ 6 + (706004) * u ^ 5 + (-518096) * u ^ 4 + (-323084) * u ^ 3 + (566216) * u ^ 2 + (6240) * u + (4743554)) * hu + ((619180) * u ^ 15 + (-520079) * u ^ 14 + (298508) * u ^ 13 + (-67648) * u ^ 12 + (532356) * u ^ 11 + (716298) * u ^ 10 + (-120058) * u ^ 9 + (-104496) * u ^ 8 + (303996) * u ^ 7 + (-487807) * u ^ 6 + (-146186) * u ^ 5 + (215556) * u ^ 4 + (-268652) * u ^ 3 + (-19208) * u ^ 2 + (284668) * u + (3120)) * heq
    have hdvd : p ∣ 2 ^ 1 * (193 ^ 1 * (12289 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 4743554 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 193 ∨ p = 12289 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · have hq' : q = 384 := by omega
      subst hq'; norm_num at hq
  · have hD : (((67174274 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-7942536) * u ^ 13 + (4715821) * u ^ 12 + (-6014282) * u ^ 11 + (2885054) * u ^ 10 + (1978794) * u ^ 9 + (1690561) * u ^ 8 + (4705128) * u ^ 7 + (-2442990) * u ^ 6 + (5152446) * u ^ 5 + (8683545) * u ^ 4 + (-10077174) * u ^ 3 + (-10480656) * u ^ 2 + (9904784) * u + (67174274)) * hu + ((7942536) * u ^ 15 + (-4715821) * u ^ 14 + (6014282) * u ^ 13 + (-2885054) * u ^ 12 + (-1978794) * u ^ 11 + (-1690561) * u ^ 10 + (11179944) * u ^ 9 + (8896420) * u ^ 8 + (-2555524) * u ^ 7 + (-2425089) * u ^ 6 + (349478) * u ^ 5 + (3141946) * u ^ 4 + (1131446) * u ^ 3 + (-6420653) * u ^ 2 + (-2764132) * u + (4952392)) * heq
    have hdvd : p ∣ 2 ^ 1 * (2657 ^ 1 * (12641 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 67174274 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 2657 ∨ p = 12641 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · constructor <;> omega
    · have hq' : q = 395 := by omega
      subst hq'; norm_num at hq
  · have hD : (((514 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-136) * u ^ 17 + (16) * u ^ 16 + (-17) * u ^ 15 + (2) * u ^ 14 + (30) * u ^ 13 + (-64) * u ^ 12 + (68) * u ^ 11 + (-8) * u ^ 10 + (152) * u ^ 9 + (239) * u ^ 8 + (-13) * u ^ 7 + (62) * u ^ 6 + (-98) * u ^ 5 + (72) * u ^ 4 + (52) * u ^ 3 + (-248) * u ^ 2 + (256) * u + (514)) * hu + ((136) * u ^ 15 + (-16) * u ^ 14 + (17) * u ^ 13 + (-2) * u ^ 12 + (-30) * u ^ 11 + (64) * u ^ 10 + (-68) * u ^ 9 + (8) * u ^ 8 + (120) * u ^ 7 + (1) * u ^ 6 + (15) * u ^ 5 + (-32) * u ^ 4 + (34) * u ^ 3 + (-4) * u ^ 2 + (-60) * u + (128)) * heq
    have hdvd : p ∣ 2 ^ 1 * (257 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 514 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 257 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((123689666 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-20450730) * u ^ 21 + (9774365) * u ^ 20 + (-4224290) * u ^ 19 + (3737244) * u ^ 18 + (1663616) * u ^ 17 + (-9416829) * u ^ 16 + (-777092) * u ^ 15 + (2353034) * u ^ 14 + (-446534) * u ^ 13 + (-950129) * u ^ 12 + (26548466) * u ^ 11 + (3907218) * u ^ 10 + (-5152602) * u ^ 9 + (-57061) * u ^ 8 + (-12452736) * u ^ 7 + (11260476) * u ^ 6 + (40838572) * u ^ 5 + (-12926249) * u ^ 4 + (411290) * u ^ 3 + (-943918) * u ^ 2 + (8491900) * u + (123689666)) * hu + ((20450730) * u ^ 15 + (-9774365) * u ^ 14 + (4224290) * u ^ 13 + (-3737244) * u ^ 12 + (-1663616) * u ^ 11 + (9416829) * u ^ 10 + (777092) * u ^ 9 + (-2353034) * u ^ 8 + (446534) * u ^ 7 + (950129) * u ^ 6 + (14352994) * u ^ 5 + (17445512) * u ^ 4 + (-5947548) * u ^ 3 + (1031153) * u ^ 2 + (1651016) * u + (4245950)) * heq
    have hdvd : p ∣ 2 ^ 1 * (61844833 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 123689666 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 61844833 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · have hq' : q = 1932651 := by omega
      subst hq'; norm_num at hq
  · have hD : (((4743554 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-532356) * u ^ 25 + (487807) * u ^ 24 + (-284668) * u ^ 23 + (-67648) * u ^ 22 + (303996) * u ^ 21 + (-19208) * u ^ 20 + (-298508) * u ^ 19 + (104496) * u ^ 18 + (268652) * u ^ 17 + (-520079) * u ^ 16 + (-120058) * u ^ 15 + (215556) * u ^ 14 + (445532) * u ^ 13 + (-627200) * u ^ 12 + (-260092) * u ^ 11 + (701512) * u ^ 10 + (59660) * u ^ 9 + (-1057383) * u ^ 8 + (920100) * u ^ 7 + (455672) * u ^ 6 + (-1050292) * u ^ 5 + (522062) * u ^ 4 + (1578782) * u ^ 3 + (-295492) * u ^ 2 + (6240) * u + (4743554)) * hu + ((532356) * u ^ 15 + (-487807) * u ^ 14 + (284668) * u ^ 13 + (67648) * u ^ 12 + (-303996) * u ^ 11 + (19208) * u ^ 10 + (298508) * u ^ 9 + (-104496) * u ^ 8 + (-268652) * u ^ 7 + (520079) * u ^ 6 + (120058) * u ^ 5 + (-215556) * u ^ 4 + (619180) * u ^ 3 + (716298) * u ^ 2 + (-146186) * u + (3120)) * heq
    have hdvd : p ∣ 2 ^ 1 * (193 ^ 1 * (12289 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 4743554 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 193 ∨ p = 12289 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · have hq' : q = 384 := by omega
      subst hq'; norm_num at hq
  · have hD : (((194 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-28) * u ^ 29 + (13) * u ^ 28 + (-2) * u ^ 27 + (-2) * u ^ 26 + (2) * u ^ 25 + (-1) * u ^ 24 + (1) * u ^ 20 + (2) * u ^ 19 + (2) * u ^ 18 + (-2) * u ^ 17 + (-13) * u ^ 16 + (28) * u ^ 15 + (2) * u ^ 14 + (6) * u ^ 13 + (-5) * u ^ 12 + (2) * u ^ 11 + (1) * u ^ 8 + (-2) * u ^ 6 + (-6) * u ^ 5 + (-9) * u ^ 4 + (-2) * u ^ 3 + (28) * u ^ 2 + (56) * u + (194)) * hu + ((28) * u ^ 15 + (-13) * u ^ 14 + (2) * u ^ 13 + (2) * u ^ 12 + (-2) * u ^ 11 + (1) * u ^ 10 + (-1) * u ^ 6 + (-2) * u ^ 5 + (-2) * u ^ 4 + (2) * u ^ 3 + (13) * u ^ 2 + (28) * u + (28)) * heq
    have hdvd : p ∣ 2 ^ 1 * (97 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 194 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 97 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((4 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((1) * u ^ 32 + (-3) * u ^ 16 + (-2) * u ^ 15 + (4)) * hu + ((-1) * u ^ 14) * heq
    have hdvd : p ∣ 2 ^ 2 := by
      have := (ZMod.natCast_eq_zero_iff 4 p).mp hD
      norm_num; exact this
    have key : p = 2 := by
      exact eqp hpr (by norm_num) hdvd
    rcases key with rfl
    · omega
  · have hD : (((20478274 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-4428350) * u ^ 37 + (3173437) * u ^ 36 + (805302) * u ^ 35 + (2929792) * u ^ 34 + (-748324) * u ^ 33 + (977949) * u ^ 32 + (1178636) * u ^ 31 + (-1778438) * u ^ 30 + (2294738) * u ^ 29 + (-1274993) * u ^ 28 + (-255338) * u ^ 27 + (2096220) * u ^ 26 + (-2790952) * u ^ 25 + (2182705) * u ^ 24 + (-905184) * u ^ 23 + (-1390402) * u ^ 22 + (4428350) * u ^ 21 + (-3173437) * u ^ 20 + (8051398) * u ^ 19 + (-419966) * u ^ 18 + (-7209154) * u ^ 17 + (-8448137) * u ^ 16 + (-5541572) * u ^ 15 + (1319188) * u ^ 14 + (-6607908) * u ^ 13 + (2474597) * u ^ 12 + (-777262) * u ^ 11 + (-4135710) * u ^ 10 + (5851614) * u ^ 9 + (-5864469) * u ^ 8 + (2294648) * u ^ 7 + (2606896) * u ^ 6 + (-6983392) * u ^ 5 + (7764609) * u ^ 4 + (-5270594) * u ^ 3 + (419966) * u ^ 2 + (2780804) * u + (20478274)) * hu + ((4428350) * u ^ 15 + (-3173437) * u ^ 14 + (-805302) * u ^ 13 + (-2929792) * u ^ 12 + (748324) * u ^ 11 + (-977949) * u ^ 10 + (-1178636) * u ^ 9 + (1778438) * u ^ 8 + (-2294738) * u ^ 7 + (1274993) * u ^ 6 + (255338) * u ^ 5 + (-2096220) * u ^ 4 + (2790952) * u ^ 3 + (-2182705) * u ^ 2 + (905184) * u + (1390402)) * heq
    have hdvd : p ∣ 2 ^ 1 * (257 ^ 1 * (39841 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 20478274 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 257 ∨ p = 39841 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · have hq' : q = 1245 := by omega
      subst hq'; norm_num at hq
  · have hD : (((5308034 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-639380) * u ^ 41 + (519151) * u ^ 40 + (-309484) * u ^ 39 + (-76352) * u ^ 38 + (726076) * u ^ 37 + (753146) * u ^ 36 + (-131354) * u ^ 35 + (-104304) * u ^ 34 + (-211652) * u ^ 33 + (551679) * u ^ 32 + (104202) * u ^ 31 + (-71300) * u ^ 30 + (-246868) * u ^ 29 + (18952) * u ^ 28 + (325884) * u ^ 27 + (-224208) * u ^ 26 + (639380) * u ^ 25 + (-519151) * u ^ 24 + (309484) * u ^ 23 + (76352) * u ^ 22 + (552684) * u ^ 21 + (-512688) * u ^ 20 + (-287980) * u ^ 19 + (875976) * u ^ 18 + (-1087796) * u ^ 17 + (-3510123) * u ^ 16 + (-1347786) * u ^ 15 + (542616) * u ^ 14 + (878780) * u ^ 13 + (-699006) * u ^ 12 + (-1637646) * u ^ 11 + (158404) * u ^ 10 + (-3044) * u ^ 9 + (974983) * u ^ 8 + (-999156) * u ^ 7 + (-279704) * u ^ 6 + (-104268) * u ^ 5 + (512688) * u ^ 4 + (287980) * u ^ 3 + (-875976) * u ^ 2 + (448416) * u + (5308034)) * hu + ((639380) * u ^ 15 + (-519151) * u ^ 14 + (309484) * u ^ 13 + (76352) * u ^ 12 + (-726076) * u ^ 11 + (-753146) * u ^ 10 + (131354) * u ^ 9 + (104304) * u ^ 8 + (211652) * u ^ 7 + (-551679) * u ^ 6 + (-104202) * u ^ 5 + (71300) * u ^ 4 + (246868) * u ^ 3 + (-18952) * u ^ 2 + (-325884) * u + (224208)) * heq
    have hdvd : p ∣ 2 ^ 1 * (97 ^ 1 * (27361 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 5308034 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 97 ∨ p = 27361 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · have hq' : q = 855 := by omega
      subst hq'; norm_num at hq
  · have hD : (((67174274 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-11179944) * u ^ 45 + (6420653) * u ^ 44 + (-1978794) * u ^ 43 + (3141946) * u ^ 42 + (-6014282) * u ^ 41 + (2425089) * u ^ 40 + (7942536) * u ^ 39 + (8896420) * u ^ 38 + (-2764132) * u ^ 37 + (1690561) * u ^ 36 + (-1131446) * u ^ 35 + (-2885054) * u ^ 34 + (349478) * u ^ 33 + (4715821) * u ^ 32 + (2555524) * u ^ 31 + (-4952392) * u ^ 30 + (11179944) * u ^ 29 + (-6420653) * u ^ 28 + (1978794) * u ^ 27 + (-3141946) * u ^ 26 + (6014282) * u ^ 25 + (-2425089) * u ^ 24 + (14417352) * u ^ 23 + (622162) * u ^ 22 + (-6119586) * u ^ 21 + (-4016865) * u ^ 20 + (6876118) * u ^ 19 + (10063440) * u ^ 18 + (-21084728) * u ^ 17 + (-38393733) * u ^ 16 + (-14820100) * u ^ 15 + (7099534) * u ^ 14 + (-12298174) * u ^ 13 + (14453653) * u ^ 12 + (3092358) * u ^ 11 + (-6988652) * u ^ 10 + (-20556972) * u ^ 9 + (7218825) * u ^ 8 + (-4512568) * u ^ 7 + (-622162) * u ^ 6 + (6119586) * u ^ 5 + (4016865) * u ^ 4 + (-6876118) * u ^ 3 + (-10063440) * u ^ 2 + (9904784) * u + (67174274)) * hu + ((11179944) * u ^ 15 + (-6420653) * u ^ 14 + (1978794) * u ^ 13 + (-3141946) * u ^ 12 + (6014282) * u ^ 11 + (-2425089) * u ^ 10 + (-7942536) * u ^ 9 + (-8896420) * u ^ 8 + (2764132) * u ^ 7 + (-1690561) * u ^ 6 + (1131446) * u ^ 5 + (2885054) * u ^ 4 + (-349478) * u ^ 3 + (-4715821) * u ^ 2 + (-2555524) * u + (4952392)) * heq
    have hdvd : p ∣ 2 ^ 1 * (2657 ^ 1 * (12641 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 67174274 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 2657 ∨ p = 12641 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · constructor <;> omega
    · have hq' : q = 395 := by omega
      subst hq'; norm_num at hq
  · have hD : (((514 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-120) * u ^ 49 + (-16) * u ^ 48 + (15) * u ^ 47 + (2) * u ^ 46 + (-34) * u ^ 45 + (64) * u ^ 44 + (-60) * u ^ 43 + (-8) * u ^ 42 + (136) * u ^ 41 + (1) * u ^ 40 + (-17) * u ^ 39 + (32) * u ^ 38 + (-30) * u ^ 37 + (-4) * u ^ 36 + (68) * u ^ 35 + (-128) * u ^ 34 + (120) * u ^ 33 + (16) * u ^ 32 + (-15) * u ^ 31 + (-2) * u ^ 30 + (34) * u ^ 29 + (-64) * u ^ 28 + (60) * u ^ 27 + (8) * u ^ 26 + (104) * u ^ 25 + (271) * u ^ 24 + (19) * u ^ 23 + (-66) * u ^ 22 + (94) * u ^ 21 + (-56) * u ^ 20 + (-76) * u ^ 19 + (264) * u ^ 18 + (-376) * u ^ 17 + (-290) * u ^ 16 + (47) * u ^ 15 + (-28) * u ^ 14 + (-38) * u ^ 13 + (132) * u ^ 12 + (-188) * u ^ 11 + (112) * u ^ 10 + (152) * u ^ 9 + (-271) * u ^ 8 + (-19) * u ^ 7 + (66) * u ^ 6 + (-94) * u ^ 5 + (56) * u ^ 4 + (76) * u ^ 3 + (-264) * u ^ 2 + (256) * u + (514)) * hu + ((120) * u ^ 15 + (16) * u ^ 14 + (-15) * u ^ 13 + (-2) * u ^ 12 + (34) * u ^ 11 + (-64) * u ^ 10 + (60) * u ^ 9 + (8) * u ^ 8 + (-136) * u ^ 7 + (-1) * u ^ 6 + (17) * u ^ 5 + (-32) * u ^ 4 + (30) * u ^ 3 + (4) * u ^ 2 + (-68) * u + (128)) * heq
    have hdvd : p ∣ 2 ^ 1 * (257 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 514 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 257 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · omega
  · have hD : (((20478274 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-805302) * u ^ 53 + (977949) * u ^ 52 + (-2294738) * u ^ 51 + (2096220) * u ^ 50 + (905184) * u ^ 49 + (-3173437) * u ^ 48 + (-748324) * u ^ 47 + (1778438) * u ^ 46 + (-255338) * u ^ 45 + (-2182705) * u ^ 44 + (4428350) * u ^ 43 + (2929792) * u ^ 42 + (-1178636) * u ^ 41 + (-1274993) * u ^ 40 + (2790952) * u ^ 39 + (-1390402) * u ^ 38 + (805302) * u ^ 37 + (-977949) * u ^ 36 + (2294738) * u ^ 35 + (-2096220) * u ^ 34 + (-905184) * u ^ 33 + (3173437) * u ^ 32 + (748324) * u ^ 31 + (-1778438) * u ^ 30 + (255338) * u ^ 29 + (2182705) * u ^ 28 + (-2817746) * u ^ 27 + (-3275086) * u ^ 26 + (3812214) * u ^ 25 + (1672029) * u ^ 24 + (-8793760) * u ^ 23 + (5926908) * u ^ 22 + (7038220) * u ^ 21 + (-1082279) * u ^ 20 + (-5340938) * u ^ 19 + (6972306) * u ^ 18 + (-3586106) * u ^ 17 + (-17889721) * u ^ 16 + (-4250636) * u ^ 15 + (6685696) * u ^ 14 + (-3287256) * u ^ 13 + (-4983805) * u ^ 12 + (5598550) * u ^ 11 + (3275086) * u ^ 10 + (-3812214) * u ^ 9 + (-1672029) * u ^ 8 + (8793760) * u ^ 7 + (-5926908) * u ^ 6 + (-7038220) * u ^ 5 + (1082279) * u ^ 4 + (5340938) * u ^ 3 + (-6972306) * u ^ 2 + (2780804) * u + (20478274)) * hu + ((805302) * u ^ 15 + (-977949) * u ^ 14 + (2294738) * u ^ 13 + (-2096220) * u ^ 12 + (-905184) * u ^ 11 + (3173437) * u ^ 10 + (748324) * u ^ 9 + (-1778438) * u ^ 8 + (255338) * u ^ 7 + (2182705) * u ^ 6 + (-4428350) * u ^ 5 + (-2929792) * u ^ 4 + (1178636) * u ^ 3 + (1274993) * u ^ 2 + (-2790952) * u + (1390402)) * heq
    have hdvd : p ∣ 2 ^ 1 * (257 ^ 1 * (39841 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 20478274 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 257 ∨ p = 39841 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · have hq' : q = 1245 := by omega
      subst hq'; norm_num at hq
  · have hD : (((5308034 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-726076) * u ^ 57 + (551679) * u ^ 56 + (-325884) * u ^ 55 + (76352) * u ^ 54 + (-211652) * u ^ 53 + (-18952) * u ^ 52 + (309484) * u ^ 51 + (-104304) * u ^ 50 + (246868) * u ^ 49 + (-519151) * u ^ 48 + (-131354) * u ^ 47 + (71300) * u ^ 46 + (639380) * u ^ 45 + (753146) * u ^ 44 + (-104202) * u ^ 43 + (-224208) * u ^ 42 + (726076) * u ^ 41 + (-551679) * u ^ 40 + (325884) * u ^ 39 + (-76352) * u ^ 38 + (211652) * u ^ 37 + (18952) * u ^ 36 + (-309484) * u ^ 35 + (104304) * u ^ 34 + (-246868) * u ^ 33 + (519151) * u ^ 32 + (131354) * u ^ 31 + (-71300) * u ^ 30 + (812772) * u ^ 29 + (-404352) * u ^ 28 + (-347388) * u ^ 27 + (723272) * u ^ 26 + (-455476) * u ^ 25 + (1012887) * u ^ 24 + (-906948) * u ^ 23 + (-334008) * u ^ 22 + (-496780) * u ^ 21 + (525614) * u ^ 20 + (1610494) * u ^ 19 + (15804) * u ^ 18 + (-1174492) * u ^ 17 + (-3304203) * u ^ 16 + (-1429242) * u ^ 15 + (728120) * u ^ 14 + (-364356) * u ^ 13 + (404352) * u ^ 12 + (347388) * u ^ 11 + (-723272) * u ^ 10 + (455476) * u ^ 9 + (-1012887) * u ^ 8 + (906948) * u ^ 7 + (334008) * u ^ 6 + (496780) * u ^ 5 + (-525614) * u ^ 4 + (-1610494) * u ^ 3 + (-15804) * u ^ 2 + (448416) * u + (5308034)) * hu + ((726076) * u ^ 15 + (-551679) * u ^ 14 + (325884) * u ^ 13 + (-76352) * u ^ 12 + (211652) * u ^ 11 + (18952) * u ^ 10 + (-309484) * u ^ 9 + (104304) * u ^ 8 + (-246868) * u ^ 7 + (519151) * u ^ 6 + (131354) * u ^ 5 + (-71300) * u ^ 4 + (-639380) * u ^ 3 + (-753146) * u ^ 2 + (104202) * u + (224208)) * heq
    have hdvd : p ∣ 2 ^ 1 * (97 ^ 1 * (27361 ^ 1)) := by
      have := (ZMod.natCast_eq_zero_iff 5308034 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 97 ∨ p = 27361 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        rcases pick hpr h0 with h1 | h1
        · left; exact eqp hpr (by norm_num) h1
        · right
          exact eqp hpr (by norm_num) h1
    rcases key with rfl | rfl | rfl
    · omega
    · omega
    · have hq' : q = 855 := by omega
      subst hq'; norm_num at hq
  · have hD : (((2818 : ℕ)) : ZMod p) = 0 := by
      push_cast
      linear_combination ((-52) * u ^ 61 + (493) * u ^ 60 + (-690) * u ^ 59 + (314) * u ^ 58 + (286) * u ^ 57 + (-673) * u ^ 56 + (544) * u ^ 55 + (-544) * u ^ 53 + (673) * u ^ 52 + (-286) * u ^ 51 + (-314) * u ^ 50 + (690) * u ^ 49 + (-493) * u ^ 48 + (52) * u ^ 47 + (812) * u ^ 46 + (52) * u ^ 45 + (-493) * u ^ 44 + (690) * u ^ 43 + (-314) * u ^ 42 + (-286) * u ^ 41 + (673) * u ^ 40 + (-544) * u ^ 39 + (544) * u ^ 37 + (-673) * u ^ 36 + (286) * u ^ 35 + (314) * u ^ 34 + (-690) * u ^ 33 + (493) * u ^ 32 + (52) * u ^ 31 + (-1694) * u ^ 30 + (342) * u ^ 29 + (1245) * u ^ 28 + (-1890) * u ^ 27 + (1088) * u ^ 26 + (544) * u ^ 25 + (-1761) * u ^ 24 + (1632) * u ^ 23 + (-258) * u ^ 22 + (-1318) * u ^ 21 + (1873) * u ^ 20 + (-1038) * u ^ 19 + (-708) * u ^ 18 + (1572) * u ^ 17 + (-2221) * u ^ 16 + (-1676) * u ^ 15 + (1694) * u ^ 14 + (-342) * u ^ 13 + (-1245) * u ^ 12 + (1890) * u ^ 11 + (-1088) * u ^ 10 + (-544) * u ^ 9 + (1761) * u ^ 8 + (-1632) * u ^ 7 + (258) * u ^ 6 + (1318) * u ^ 5 + (-1873) * u ^ 4 + (1038) * u ^ 3 + (708) * u ^ 2 + (-1624) * u + (2818)) * hu + ((52) * u ^ 15 + (-493) * u ^ 14 + (690) * u ^ 13 + (-314) * u ^ 12 + (-286) * u ^ 11 + (673) * u ^ 10 + (-544) * u ^ 9 + (544) * u ^ 7 + (-673) * u ^ 6 + (286) * u ^ 5 + (314) * u ^ 4 + (-690) * u ^ 3 + (493) * u ^ 2 + (-52) * u + (-812)) * heq
    have hdvd : p ∣ 2 ^ 1 * (1409 ^ 1) := by
      have := (ZMod.natCast_eq_zero_iff 2818 p).mp hD
      norm_num; exact this
    have key : p = 2 ∨ p = 1409 := by
      rcases pick hpr hdvd with h0 | h0
      · left; exact eqp hpr (by norm_num) h0
      · right
        exact eqp hpr (by norm_num) h0
    rcases key with rfl | rfl
    · omega
    · have hq' : q = 44 := by omega
      subst hq'; norm_num at hq
