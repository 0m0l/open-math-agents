import OMAReductions.R_arxiv_2611_01282_R1
namespace CoverFast
def Covered (cs : List (ℕ × ℕ)) (a d : ℕ) : Prop :=
  ∀ x : ℕ, x % d = a % d → ∃ c ∈ cs, x % c.2 = c.1

lemma leaf {cs : List (ℕ × ℕ)} {a d : ℕ} (c : ℕ × ℕ)
    (hc : c ∈ cs) (hd : c.2 ∣ d) (ha : a % c.2 = c.1) : Covered cs a d := by
  intro x hx
  exact ⟨c, hc, by rw [← Nat.mod_mod_of_dvd x hd, hx, Nat.mod_mod_of_dvd a hd, ha]⟩

lemma split {cs : List (ℕ × ℕ)} {a d t : ℕ} (hd : 0 < d) (ht : 0 < t) (ha : a < d)
    (h : ∀ j < t, Covered cs (a+d*j) (d*t)) : Covered cs a d := by
  intro x hx
  let j := x / d % t
  have hj : j < t := Nat.mod_lt _ ht
  apply h j hj x
  have halt : a + d*j < d*t := by nlinarith
  rw [Nat.mod_mul, hx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt halt]

def cs : List (ℕ × ℕ) := [(3,8),(8,9),(6,10),(1,12),(2,14),(3,15),(7,16),(2,18),(0,20),(19,21),(9,24),(10,28),(12,30),(15,32),(34,35),(29,36),(10,40),(22,42),(23,45),(21,48),(46,56),(24,60),(28,63),(63,64),(14,70),(41,72),(77,80),(4,84),(32,90),(45,96),(13,105),(52,112),(30,120),(112,126),(54,140),(5,144),(61,160),(136,168),(104,180),(159,192),(202,210),(95,224),(189,240),(70,252),(74,280),(77,288),(239,315),(287,320),(220,336),(230,360),(414,420),(415,448),(285,480),(466,504),(18,560),(479,576),(448,630),(127,672),(365,720),(790,840),(95,960),(298,1008),(895,1120),(952,1260),(31,1344),(509,1440),(298,1680),(1183,2016),(671,2240),(1642,2520),(2399,2880),(1631,3360),(2527,4032),(802,5040),(2591,6720),(7871,10080),(6431,20160)]
lemma node0 : Covered cs 0 60 := by
  exact leaf (0,20) (by decide) (by decide) (by decide)

lemma node1 : Covered cs 30 120 := by
  exact leaf (30,120) (by decide) (by decide) (by decide)

lemma node2 : Covered cs 90 120 := by
  exact leaf (10,40) (by decide) (by decide) (by decide)

lemma node3 : Covered cs 30 60 := by
  apply split (d := 60) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node1 | exact node2

lemma node4 : Covered cs 0 30 := by
  apply split (d := 30) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node0 | exact node3

lemma node5 : Covered cs 6 30 := by
  exact leaf (6,10) (by decide) (by decide) (by decide)

lemma node6 : Covered cs 12 30 := by
  exact leaf (12,30) (by decide) (by decide) (by decide)

lemma node7 : Covered cs 18 30 := by
  exact leaf (3,15) (by decide) (by decide) (by decide)

lemma node8 : Covered cs 24 60 := by
  exact leaf (24,60) (by decide) (by decide) (by decide)

lemma node9 : Covered cs 54 420 := by
  exact leaf (54,140) (by decide) (by decide) (by decide)

lemma node10 : Covered cs 114 420 := by
  exact leaf (2,14) (by decide) (by decide) (by decide)

lemma node11 : Covered cs 174 420 := by
  exact leaf (34,35) (by decide) (by decide) (by decide)

lemma node12 : Covered cs 234 420 := by
  exact leaf (10,28) (by decide) (by decide) (by decide)

lemma node13 : Covered cs 294 420 := by
  exact leaf (14,70) (by decide) (by decide) (by decide)

lemma node14 : Covered cs 354 840 := by
  exact leaf (74,280) (by decide) (by decide) (by decide)

lemma node15 : Covered cs 774 840 := by
  exact leaf (46,56) (by decide) (by decide) (by decide)

lemma node16 : Covered cs 354 420 := by
  apply split (d := 420) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node14 | exact node15

lemma node17 : Covered cs 414 420 := by
  exact leaf (414,420) (by decide) (by decide) (by decide)

lemma node18 : Covered cs 54 60 := by
  apply split (d := 60) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node9 | exact node10 | exact node11 | exact node12 | exact node13 | exact node16 | exact node17

lemma node19 : Covered cs 24 30 := by
  apply split (d := 30) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node8 | exact node18

lemma node20 : Covered cs 0 6 := by
  apply split (d := 6) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node4 | exact node5 | exact node6 | exact node7 | exact node19

lemma node21 : Covered cs 2 18 := by
  exact leaf (2,18) (by decide) (by decide) (by decide)

lemma node22 : Covered cs 8 18 := by
  exact leaf (8,9) (by decide) (by decide) (by decide)

lemma node23 : Covered cs 14 1260 := by
  exact leaf (14,70) (by decide) (by decide) (by decide)

lemma node24 : Covered cs 194 1260 := by
  exact leaf (54,140) (by decide) (by decide) (by decide)

lemma node25 : Covered cs 374 1260 := by
  exact leaf (10,28) (by decide) (by decide) (by decide)

lemma node26 : Covered cs 554 1260 := by
  exact leaf (239,315) (by decide) (by decide) (by decide)

lemma node27 : Covered cs 734 1260 := by
  exact leaf (34,35) (by decide) (by decide) (by decide)

lemma node28 : Covered cs 914 2520 := by
  exact leaf (74,280) (by decide) (by decide) (by decide)

lemma node29 : Covered cs 2174 2520 := by
  exact leaf (46,56) (by decide) (by decide) (by decide)

lemma node30 : Covered cs 914 1260 := by
  apply split (d := 1260) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node28 | exact node29

lemma node31 : Covered cs 1094 1260 := by
  exact leaf (2,14) (by decide) (by decide) (by decide)

lemma node32 : Covered cs 14 180 := by
  apply split (d := 180) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node23 | exact node24 | exact node25 | exact node26 | exact node27 | exact node30 | exact node31

lemma node33 : Covered cs 104 180 := by
  exact leaf (104,180) (by decide) (by decide) (by decide)

lemma node34 : Covered cs 14 90 := by
  apply split (d := 90) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node32 | exact node33

lemma node35 : Covered cs 32 90 := by
  exact leaf (32,90) (by decide) (by decide) (by decide)

lemma node36 : Covered cs 50 360 := by
  exact leaf (10,40) (by decide) (by decide) (by decide)

lemma node37 : Covered cs 230 360 := by
  exact leaf (230,360) (by decide) (by decide) (by decide)

lemma node38 : Covered cs 50 180 := by
  apply split (d := 180) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node36 | exact node37

lemma node39 : Covered cs 140 180 := by
  exact leaf (0,20) (by decide) (by decide) (by decide)

lemma node40 : Covered cs 50 90 := by
  apply split (d := 90) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node38 | exact node39

lemma node41 : Covered cs 68 90 := by
  exact leaf (23,45) (by decide) (by decide) (by decide)

lemma node42 : Covered cs 86 90 := by
  exact leaf (6,10) (by decide) (by decide) (by decide)

lemma node43 : Covered cs 14 18 := by
  apply split (d := 18) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node34 | exact node35 | exact node40 | exact node41 | exact node42

lemma node44 : Covered cs 2 6 := by
  apply split (d := 6) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node21 | exact node22 | exact node43

lemma node45 : Covered cs 4 84 := by
  exact leaf (4,84) (by decide) (by decide) (by decide)

lemma node46 : Covered cs 46 168 := by
  exact leaf (46,56) (by decide) (by decide) (by decide)

lemma node47 : Covered cs 130 840 := by
  exact leaf (10,40) (by decide) (by decide) (by decide)

lemma node48 : Covered cs 298 1680 := by
  exact leaf (298,1680) (by decide) (by decide) (by decide)

lemma node49 : Covered cs 1138 1680 := by
  exact leaf (18,560) (by decide) (by decide) (by decide)

lemma node50 : Covered cs 298 840 := by
  apply split (d := 840) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node48 | exact node49

lemma node51 : Covered cs 466 840 := by
  exact leaf (6,10) (by decide) (by decide) (by decide)

lemma node52 : Covered cs 634 840 := by
  exact leaf (74,280) (by decide) (by decide) (by decide)

lemma node53 : Covered cs 802 5040 := by
  exact leaf (802,5040) (by decide) (by decide) (by decide)

lemma node54 : Covered cs 3322 5040 := by
  exact leaf (298,1008) (by decide) (by decide) (by decide)

lemma node55 : Covered cs 802 2520 := by
  apply split (d := 2520) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node53 | exact node54

lemma node56 : Covered cs 1642 2520 := by
  exact leaf (1642,2520) (by decide) (by decide) (by decide)

lemma node57 : Covered cs 2482 2520 := by
  exact leaf (466,504) (by decide) (by decide) (by decide)

lemma node58 : Covered cs 802 840 := by
  apply split (d := 840) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node55 | exact node56 | exact node57

lemma node59 : Covered cs 130 168 := by
  apply split (d := 168) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node47 | exact node50 | exact node51 | exact node52 | exact node58

lemma node60 : Covered cs 46 84 := by
  apply split (d := 84) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node46 | exact node59

lemma node61 : Covered cs 4 42 := by
  apply split (d := 42) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node45 | exact node60

lemma node62 : Covered cs 10 84 := by
  exact leaf (10,28) (by decide) (by decide) (by decide)

lemma node63 : Covered cs 52 336 := by
  exact leaf (52,112) (by decide) (by decide) (by decide)

lemma node64 : Covered cs 220 336 := by
  exact leaf (220,336) (by decide) (by decide) (by decide)

lemma node65 : Covered cs 52 168 := by
  apply split (d := 168) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node63 | exact node64

lemma node66 : Covered cs 136 168 := by
  exact leaf (136,168) (by decide) (by decide) (by decide)

lemma node67 : Covered cs 52 84 := by
  apply split (d := 84) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node65 | exact node66

lemma node68 : Covered cs 10 42 := by
  apply split (d := 42) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node62 | exact node67

lemma node69 : Covered cs 16 42 := by
  exact leaf (2,14) (by decide) (by decide) (by decide)

lemma node70 : Covered cs 22 42 := by
  exact leaf (22,42) (by decide) (by decide) (by decide)

lemma node71 : Covered cs 28 126 := by
  exact leaf (28,63) (by decide) (by decide) (by decide)

lemma node72 : Covered cs 70 252 := by
  exact leaf (70,252) (by decide) (by decide) (by decide)

lemma node73 : Covered cs 196 1260 := by
  exact leaf (6,10) (by decide) (by decide) (by decide)

lemma node74 : Covered cs 448 1260 := by
  exact leaf (448,630) (by decide) (by decide) (by decide)

lemma node75 : Covered cs 700 1260 := by
  exact leaf (0,20) (by decide) (by decide) (by decide)

lemma node76 : Covered cs 952 1260 := by
  exact leaf (952,1260) (by decide) (by decide) (by decide)

lemma node77 : Covered cs 1204 1260 := by
  exact leaf (14,70) (by decide) (by decide) (by decide)

lemma node78 : Covered cs 196 252 := by
  apply split (d := 252) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node73 | exact node74 | exact node75 | exact node76 | exact node77

lemma node79 : Covered cs 70 126 := by
  apply split (d := 126) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node72 | exact node78

lemma node80 : Covered cs 112 126 := by
  exact leaf (112,126) (by decide) (by decide) (by decide)

lemma node81 : Covered cs 28 42 := by
  apply split (d := 42) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node71 | exact node79 | exact node80

lemma node82 : Covered cs 34 210 := by
  exact leaf (34,35) (by decide) (by decide) (by decide)

lemma node83 : Covered cs 76 210 := by
  exact leaf (6,10) (by decide) (by decide) (by decide)

lemma node84 : Covered cs 118 210 := by
  exact leaf (13,105) (by decide) (by decide) (by decide)

lemma node85 : Covered cs 160 420 := by
  exact leaf (0,20) (by decide) (by decide) (by decide)

lemma node86 : Covered cs 370 840 := by
  exact leaf (10,40) (by decide) (by decide) (by decide)

lemma node87 : Covered cs 790 840 := by
  exact leaf (790,840) (by decide) (by decide) (by decide)

lemma node88 : Covered cs 370 420 := by
  apply split (d := 420) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node86 | exact node87

lemma node89 : Covered cs 160 210 := by
  apply split (d := 210) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node85 | exact node88

lemma node90 : Covered cs 202 210 := by
  exact leaf (202,210) (by decide) (by decide) (by decide)

lemma node91 : Covered cs 34 42 := by
  apply split (d := 42) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node82 | exact node83 | exact node84 | exact node89 | exact node90

lemma node92 : Covered cs 40 42 := by
  exact leaf (19,21) (by decide) (by decide) (by decide)

lemma node93 : Covered cs 4 6 := by
  apply split (d := 6) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node61 | exact node68 | exact node69 | exact node70 | exact node81 | exact node91 | exact node92

lemma node94 : Covered cs 0 2 := by
  apply split (d := 2) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node20 | exact node44 | exact node93

lemma node95 : Covered cs 1 12 := by
  exact leaf (1,12) (by decide) (by decide) (by decide)

lemma node96 : Covered cs 5 144 := by
  exact leaf (5,144) (by decide) (by decide) (by decide)

lemma node97 : Covered cs 77 288 := by
  exact leaf (77,288) (by decide) (by decide) (by decide)

lemma node98 : Covered cs 221 1440 := by
  exact leaf (61,160) (by decide) (by decide) (by decide)

lemma node99 : Covered cs 509 1440 := by
  exact leaf (509,1440) (by decide) (by decide) (by decide)

lemma node100 : Covered cs 797 1440 := by
  exact leaf (77,80) (by decide) (by decide) (by decide)

lemma node101 : Covered cs 1085 1440 := by
  exact leaf (365,720) (by decide) (by decide) (by decide)

lemma node102 : Covered cs 1373 1440 := by
  exact leaf (23,45) (by decide) (by decide) (by decide)

lemma node103 : Covered cs 221 288 := by
  apply split (d := 288) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node98 | exact node99 | exact node100 | exact node101 | exact node102

lemma node104 : Covered cs 77 144 := by
  apply split (d := 144) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node97 | exact node103

lemma node105 : Covered cs 5 72 := by
  apply split (d := 72) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node96 | exact node104

lemma node106 : Covered cs 41 72 := by
  exact leaf (41,72) (by decide) (by decide) (by decide)

lemma node107 : Covered cs 5 36 := by
  apply split (d := 36) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node105 | exact node106

lemma node108 : Covered cs 17 36 := by
  exact leaf (8,9) (by decide) (by decide) (by decide)

lemma node109 : Covered cs 29 36 := by
  exact leaf (29,36) (by decide) (by decide) (by decide)

lemma node110 : Covered cs 5 12 := by
  apply split (d := 12) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node107 | exact node108 | exact node109

lemma node111 : Covered cs 9 24 := by
  exact leaf (9,24) (by decide) (by decide) (by decide)

lemma node112 : Covered cs 21 48 := by
  exact leaf (21,48) (by decide) (by decide) (by decide)

lemma node113 : Covered cs 45 96 := by
  exact leaf (45,96) (by decide) (by decide) (by decide)

lemma node114 : Covered cs 93 480 := by
  exact leaf (3,15) (by decide) (by decide) (by decide)

lemma node115 : Covered cs 189 480 := by
  exact leaf (189,240) (by decide) (by decide) (by decide)

lemma node116 : Covered cs 285 480 := by
  exact leaf (285,480) (by decide) (by decide) (by decide)

lemma node117 : Covered cs 381 480 := by
  exact leaf (61,160) (by decide) (by decide) (by decide)

lemma node118 : Covered cs 477 480 := by
  exact leaf (77,80) (by decide) (by decide) (by decide)

lemma node119 : Covered cs 93 96 := by
  apply split (d := 96) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node114 | exact node115 | exact node116 | exact node117 | exact node118

lemma node120 : Covered cs 45 48 := by
  apply split (d := 48) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node113 | exact node119

lemma node121 : Covered cs 21 24 := by
  apply split (d := 24) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node112 | exact node120

lemma node122 : Covered cs 9 12 := by
  apply split (d := 12) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node111 | exact node121

lemma node123 : Covered cs 1 4 := by
  apply split (d := 4) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node95 | exact node110 | exact node122

lemma node124 : Covered cs 3 8 := by
  exact leaf (3,8) (by decide) (by decide) (by decide)

lemma node125 : Covered cs 7 16 := by
  exact leaf (7,16) (by decide) (by decide) (by decide)

lemma node126 : Covered cs 15 32 := by
  exact leaf (15,32) (by decide) (by decide) (by decide)

lemma node127 : Covered cs 31 1344 := by
  exact leaf (31,1344) (by decide) (by decide) (by decide)

lemma node128 : Covered cs 223 6720 := by
  exact leaf (13,105) (by decide) (by decide) (by decide)

lemma node129 : Covered cs 1567 6720 := by
  exact leaf (287,320) (by decide) (by decide) (by decide)

lemma node130 : Covered cs 2911 6720 := by
  exact leaf (671,2240) (by decide) (by decide) (by decide)

lemma node131 : Covered cs 4255 6720 := by
  exact leaf (895,1120) (by decide) (by decide) (by decide)

lemma node132 : Covered cs 5599 6720 := by
  exact leaf (34,35) (by decide) (by decide) (by decide)

lemma node133 : Covered cs 223 1344 := by
  apply split (d := 1344) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node128 | exact node129 | exact node130 | exact node131 | exact node132

lemma node134 : Covered cs 415 1344 := by
  exact leaf (415,448) (by decide) (by decide) (by decide)

lemma node135 : Covered cs 607 1344 := by
  exact leaf (19,21) (by decide) (by decide) (by decide)

lemma node136 : Covered cs 799 1344 := by
  exact leaf (127,672) (by decide) (by decide) (by decide)

lemma node137 : Covered cs 991 1344 := by
  exact leaf (95,224) (by decide) (by decide) (by decide)

lemma node138 : Covered cs 1183 4032 := by
  exact leaf (1183,2016) (by decide) (by decide) (by decide)

lemma node139 : Covered cs 2527 4032 := by
  exact leaf (2527,4032) (by decide) (by decide) (by decide)

lemma node140 : Covered cs 3871 4032 := by
  exact leaf (28,63) (by decide) (by decide) (by decide)

lemma node141 : Covered cs 1183 1344 := by
  apply split (d := 1344) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node138 | exact node139 | exact node140

lemma node142 : Covered cs 31 192 := by
  apply split (d := 192) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node127 | exact node133 | exact node134 | exact node135 | exact node136 | exact node137 | exact node141

lemma node143 : Covered cs 95 2880 := by
  exact leaf (95,960) (by decide) (by decide) (by decide)

lemma node144 : Covered cs 671 20160 := by
  exact leaf (671,2240) (by decide) (by decide) (by decide)

lemma node145 : Covered cs 3551 20160 := by
  exact leaf (415,448) (by decide) (by decide) (by decide)

lemma node146 : Covered cs 6431 20160 := by
  exact leaf (6431,20160) (by decide) (by decide) (by decide)

lemma node147 : Covered cs 9311 20160 := by
  exact leaf (2591,6720) (by decide) (by decide) (by decide)

lemma node148 : Covered cs 12191 20160 := by
  exact leaf (95,224) (by decide) (by decide) (by decide)

lemma node149 : Covered cs 15071 20160 := by
  exact leaf (1631,3360) (by decide) (by decide) (by decide)

lemma node150 : Covered cs 17951 20160 := by
  exact leaf (7871,10080) (by decide) (by decide) (by decide)

lemma node151 : Covered cs 671 2880 := by
  apply split (d := 2880) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node144 | exact node145 | exact node146 | exact node147 | exact node148 | exact node149 | exact node150

lemma node152 : Covered cs 1247 2880 := by
  exact leaf (287,320) (by decide) (by decide) (by decide)

lemma node153 : Covered cs 1823 2880 := by
  exact leaf (23,45) (by decide) (by decide) (by decide)

lemma node154 : Covered cs 2399 2880 := by
  exact leaf (2399,2880) (by decide) (by decide) (by decide)

lemma node155 : Covered cs 95 576 := by
  apply split (d := 576) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node143 | exact node151 | exact node152 | exact node153 | exact node154

lemma node156 : Covered cs 287 576 := by
  exact leaf (8,9) (by decide) (by decide) (by decide)

lemma node157 : Covered cs 479 576 := by
  exact leaf (479,576) (by decide) (by decide) (by decide)

lemma node158 : Covered cs 95 192 := by
  apply split (d := 192) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node155 | exact node156 | exact node157

lemma node159 : Covered cs 159 192 := by
  exact leaf (159,192) (by decide) (by decide) (by decide)

lemma node160 : Covered cs 31 64 := by
  apply split (d := 64) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node142 | exact node158 | exact node159

lemma node161 : Covered cs 63 64 := by
  exact leaf (63,64) (by decide) (by decide) (by decide)

lemma node162 : Covered cs 31 32 := by
  apply split (d := 32) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node160 | exact node161

lemma node163 : Covered cs 15 16 := by
  apply split (d := 16) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node126 | exact node162

lemma node164 : Covered cs 7 8 := by
  apply split (d := 8) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node125 | exact node163

lemma node165 : Covered cs 3 4 := by
  apply split (d := 4) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node124 | exact node164

lemma node166 : Covered cs 1 2 := by
  apply split (d := 2) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node123 | exact node165

lemma node167 : Covered cs 0 1 := by
  apply split (d := 1) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node94 | exact node166

lemma coverNat (x : ℕ) : ∃ c ∈ cs, x % c.2 = c.1 := node167 x (by omega)
end CoverFast

namespace CoverFinish
open CoverFast OMA.S_arxiv_2611_01282
def S : Finset (ℕ × ℕ) := cs.toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma props : ∀ c ∈ cs, 2 ≤ c.2 ∧ c.1 < c.2 ∧ c.2 ∣ 20160 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma unique : ∀ c ∈ cs, ∀ d ∈ cs, c.2 = d.2 → c = d := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma least : IsLeast (Prod.snd '' (S : Set (ℕ × ℕ))) 8 := by
  constructor
  · exact ⟨(3,8), by decide, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    have h : ∀ c ∈ cs, 8 ≤ c.2 := by decide
    exact h c (List.mem_toFinset.mp hc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma lcm_eq : S.lcm Prod.snd = 20160 := by decide
theorem result : IsDistinctCoveringSystem S ∧ HasMinModulusAndLcm S 8 20160 := by
  refine ⟨⟨?_, ?_, ?_⟩, least, lcm_eq⟩
  · intro c hc
    exact ⟨(props c (List.mem_toFinset.mp hc)).1, (props c (List.mem_toFinset.mp hc)).2.1⟩
  · intro c hc d hd he
    exact unique c (List.mem_toFinset.mp hc) d (List.mem_toFinset.mp hd) he
  · intro x
    let n := (x % 20160).toNat
    obtain ⟨c, hc, he⟩ := coverNat n
    refine ⟨c, List.mem_toFinset.mpr hc, ?_⟩
    have hd : (c.2 : ℤ) ∣ 20160 := by exact_mod_cast (props c hc).2.2
    have hn : (n : ℤ) = x % 20160 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    change x % (c.2 : ℤ) = (c.1 : ℤ) % (c.2 : ℤ)
    have he' : (n : ℤ) % (c.2 : ℤ) = (c.1 : ℤ) := by exact_mod_cast he
    have hc' : (c.1 : ℤ) < (c.2 : ℤ) := by exact_mod_cast (props c hc).2.1
    rw [hn, Int.emod_emod_of_dvd _ hd] at he'
    rw [Int.emod_eq_of_lt (by positivity) hc']
    exact he'
end CoverFinish

-- Step arxiv-2611.01282.R1.H1
-- Credit: @charlesbreeze
theorem OMA.solution : OMA.R_arxiv_2611_01282_R1.H1 := by
  exact ⟨CoverFinish.S, CoverFinish.result⟩
