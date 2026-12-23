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

def cs : List (ℕ × ℕ) := [(2,9),(0,10),(1,12),(7,14),(6,15),(3,16),(14,18),(12,20),(15,21),(7,24),(24,25),(26,27),(13,28),(16,30),(3,35),(5,36),(2,40),(9,42),(13,45),(43,48),(4,50),(44,54),(55,56),(48,60),(54,63),(45,70),(23,72),(19,75),(62,80),(81,84),(88,90),(64,100),(24,105),(17,108),(27,112),(22,120),(33,126),(116,135),(18,140),(59,144),(84,150),(39,168),(69,175),(28,180),(8,189),(114,200),(87,210),(71,216),(184,225),(102,240),(201,252),(8,270),(98,280),(34,300),(138,315),(123,336),(294,350),(118,360),(89,378),(214,400),(258,420),(395,432),(34,450),(327,504),(219,525),(89,540),(58,560),(214,600),(305,630),(494,675),(58,700),(658,720),(737,756),(798,840),(784,900),(332,945),(75,1008),(144,1050),(414,1200),(978,1260),(1034,1350),(198,1400),(359,1512),(1419,1575),(538,1680),(1278,1800),(683,1890),(618,2100),(1142,2160),(2458,2520),(359,2700),(338,2800),(1115,3024),(894,3150),(978,3600),(1817,3780),(1038,4200),(4679,4725),(4618,5040),(4814,5400),(6078,6300),(7487,7560),(6498,8400),(1439,9450),(1979,10800),(1878,12600),(3707,15120),(12239,18900),(16578,25200),(31679,37800)]
lemma node0 : Covered cs 0 30 := by
  exact leaf (0,10) (by decide) (by decide) (by decide)

lemma node1 : Covered cs 6 30 := by
  exact leaf (6,15) (by decide) (by decide) (by decide)

lemma node2 : Covered cs 12 60 := by
  exact leaf (12,20) (by decide) (by decide) (by decide)

lemma node3 : Covered cs 42 120 := by
  exact leaf (2,40) (by decide) (by decide) (by decide)

lemma node4 : Covered cs 102 240 := by
  exact leaf (102,240) (by decide) (by decide) (by decide)

lemma node5 : Covered cs 222 240 := by
  exact leaf (62,80) (by decide) (by decide) (by decide)

lemma node6 : Covered cs 102 120 := by
  apply split (d := 120) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node4 | exact node5

lemma node7 : Covered cs 42 60 := by
  apply split (d := 60) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node3 | exact node6

lemma node8 : Covered cs 12 30 := by
  apply split (d := 30) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node2 | exact node7

lemma node9 : Covered cs 18 420 := by
  exact leaf (18,140) (by decide) (by decide) (by decide)

lemma node10 : Covered cs 78 420 := by
  exact leaf (15,21) (by decide) (by decide) (by decide)

lemma node11 : Covered cs 138 1260 := by
  exact leaf (138,315) (by decide) (by decide) (by decide)

lemma node12 : Covered cs 558 1260 := by
  exact leaf (54,63) (by decide) (by decide) (by decide)

lemma node13 : Covered cs 978 1260 := by
  exact leaf (978,1260) (by decide) (by decide) (by decide)

lemma node14 : Covered cs 138 420 := by
  apply split (d := 420) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node11 | exact node12 | exact node13

lemma node15 : Covered cs 198 4200 := by
  exact leaf (198,1400) (by decide) (by decide) (by decide)

lemma node16 : Covered cs 1038 4200 := by
  exact leaf (1038,4200) (by decide) (by decide) (by decide)

lemma node17 : Covered cs 1878 12600 := by
  exact leaf (1878,12600) (by decide) (by decide) (by decide)

lemma node18 : Covered cs 6078 12600 := by
  exact leaf (6078,6300) (by decide) (by decide) (by decide)

lemma node19 : Covered cs 10278 12600 := by
  exact leaf (1278,1800) (by decide) (by decide) (by decide)

lemma node20 : Covered cs 1878 4200 := by
  apply split (d := 4200) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node17 | exact node18 | exact node19

lemma node21 : Covered cs 2718 4200 := by
  exact leaf (618,2100) (by decide) (by decide) (by decide)

lemma node22 : Covered cs 3558 4200 := by
  exact leaf (58,700) (by decide) (by decide) (by decide)

lemma node23 : Covered cs 198 840 := by
  apply split (d := 840) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node15 | exact node16 | exact node20 | exact node21 | exact node22

lemma node24 : Covered cs 618 1680 := by
  exact leaf (58,560) (by decide) (by decide) (by decide)

lemma node25 : Covered cs 1458 8400 := by
  exact leaf (58,700) (by decide) (by decide) (by decide)

lemma node26 : Covered cs 3138 8400 := by
  exact leaf (338,2800) (by decide) (by decide) (by decide)

lemma node27 : Covered cs 4818 8400 := by
  exact leaf (618,2100) (by decide) (by decide) (by decide)

lemma node28 : Covered cs 6498 8400 := by
  exact leaf (6498,8400) (by decide) (by decide) (by decide)

lemma node29 : Covered cs 8178 25200 := by
  exact leaf (978,3600) (by decide) (by decide) (by decide)

lemma node30 : Covered cs 16578 25200 := by
  exact leaf (16578,25200) (by decide) (by decide) (by decide)

lemma node31 : Covered cs 24978 25200 := by
  exact leaf (6078,6300) (by decide) (by decide) (by decide)

lemma node32 : Covered cs 8178 8400 := by
  apply split (d := 8400) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node29 | exact node30 | exact node31

lemma node33 : Covered cs 1458 1680 := by
  apply split (d := 1680) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node25 | exact node26 | exact node27 | exact node28 | exact node32

lemma node34 : Covered cs 618 840 := by
  apply split (d := 840) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node24 | exact node33

lemma node35 : Covered cs 198 420 := by
  apply split (d := 420) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node23 | exact node34

lemma node36 : Covered cs 258 420 := by
  exact leaf (258,420) (by decide) (by decide) (by decide)

lemma node37 : Covered cs 318 420 := by
  exact leaf (3,35) (by decide) (by decide) (by decide)

lemma node38 : Covered cs 378 840 := by
  exact leaf (98,280) (by decide) (by decide) (by decide)

lemma node39 : Covered cs 798 840 := by
  exact leaf (798,840) (by decide) (by decide) (by decide)

lemma node40 : Covered cs 378 420 := by
  apply split (d := 420) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node38 | exact node39

lemma node41 : Covered cs 18 60 := by
  apply split (d := 60) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node9 | exact node10 | exact node14 | exact node35 | exact node36 | exact node37 | exact node40

lemma node42 : Covered cs 48 60 := by
  exact leaf (48,60) (by decide) (by decide) (by decide)

lemma node43 : Covered cs 18 30 := by
  apply split (d := 30) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node41 | exact node42

lemma node44 : Covered cs 24 150 := by
  exact leaf (24,25) (by decide) (by decide) (by decide)

lemma node45 : Covered cs 54 150 := by
  exact leaf (4,50) (by decide) (by decide) (by decide)

lemma node46 : Covered cs 84 150 := by
  exact leaf (84,150) (by decide) (by decide) (by decide)

lemma node47 : Covered cs 114 600 := by
  exact leaf (114,200) (by decide) (by decide) (by decide)

lemma node48 : Covered cs 414 1200 := by
  exact leaf (414,1200) (by decide) (by decide) (by decide)

lemma node49 : Covered cs 1014 1200 := by
  exact leaf (214,400) (by decide) (by decide) (by decide)

lemma node50 : Covered cs 414 600 := by
  apply split (d := 600) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node48 | exact node49

lemma node51 : Covered cs 114 300 := by
  apply split (d := 300) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node47 | exact node50

lemma node52 : Covered cs 264 300 := by
  exact leaf (64,100) (by decide) (by decide) (by decide)

lemma node53 : Covered cs 114 150 := by
  apply split (d := 150) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node51 | exact node52

lemma node54 : Covered cs 144 1050 := by
  exact leaf (144,1050) (by decide) (by decide) (by decide)

lemma node55 : Covered cs 294 1050 := by
  exact leaf (294,350) (by decide) (by decide) (by decide)

lemma node56 : Covered cs 444 1050 := by
  exact leaf (24,105) (by decide) (by decide) (by decide)

lemma node57 : Covered cs 594 1050 := by
  exact leaf (69,175) (by decide) (by decide) (by decide)

lemma node58 : Covered cs 744 1050 := by
  exact leaf (219,525) (by decide) (by decide) (by decide)

lemma node59 : Covered cs 894 3150 := by
  exact leaf (894,3150) (by decide) (by decide) (by decide)

lemma node60 : Covered cs 1944 3150 := by
  exact leaf (54,63) (by decide) (by decide) (by decide)

lemma node61 : Covered cs 2994 3150 := by
  exact leaf (1419,1575) (by decide) (by decide) (by decide)

lemma node62 : Covered cs 894 1050 := by
  apply split (d := 1050) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node59 | exact node60 | exact node61

lemma node63 : Covered cs 1044 1050 := by
  exact leaf (15,21) (by decide) (by decide) (by decide)

lemma node64 : Covered cs 144 150 := by
  apply split (d := 150) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node54 | exact node55 | exact node56 | exact node57 | exact node58 | exact node62 | exact node63

lemma node65 : Covered cs 24 30 := by
  apply split (d := 30) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node44 | exact node45 | exact node46 | exact node53 | exact node64

lemma node66 : Covered cs 0 6 := by
  apply split (d := 6) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node0 | exact node1 | exact node8 | exact node43 | exact node65

lemma node67 : Covered cs 3 210 := by
  exact leaf (3,35) (by decide) (by decide) (by decide)

lemma node68 : Covered cs 45 210 := by
  exact leaf (45,70) (by decide) (by decide) (by decide)

lemma node69 : Covered cs 87 210 := by
  exact leaf (87,210) (by decide) (by decide) (by decide)

lemma node70 : Covered cs 129 210 := by
  exact leaf (24,105) (by decide) (by decide) (by decide)

lemma node71 : Covered cs 171 210 := by
  exact leaf (6,15) (by decide) (by decide) (by decide)

lemma node72 : Covered cs 3 42 := by
  apply split (d := 42) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node67 | exact node68 | exact node69 | exact node70 | exact node71

lemma node73 : Covered cs 9 42 := by
  exact leaf (9,42) (by decide) (by decide) (by decide)

lemma node74 : Covered cs 15 42 := by
  exact leaf (15,21) (by decide) (by decide) (by decide)

lemma node75 : Covered cs 21 42 := by
  exact leaf (7,14) (by decide) (by decide) (by decide)

lemma node76 : Covered cs 27 336 := by
  exact leaf (27,112) (by decide) (by decide) (by decide)

lemma node77 : Covered cs 195 336 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node78 : Covered cs 27 168 := by
  apply split (d := 168) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node76 | exact node77

lemma node79 : Covered cs 111 168 := by
  exact leaf (55,56) (by decide) (by decide) (by decide)

lemma node80 : Covered cs 27 84 := by
  apply split (d := 84) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node78 | exact node79

lemma node81 : Covered cs 69 84 := by
  exact leaf (13,28) (by decide) (by decide) (by decide)

lemma node82 : Covered cs 27 42 := by
  apply split (d := 42) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node80 | exact node81

lemma node83 : Covered cs 33 126 := by
  exact leaf (33,126) (by decide) (by decide) (by decide)

lemma node84 : Covered cs 75 1008 := by
  exact leaf (75,1008) (by decide) (by decide) (by decide)

lemma node85 : Covered cs 579 1008 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node86 : Covered cs 75 504 := by
  apply split (d := 504) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node84 | exact node85

lemma node87 : Covered cs 327 504 := by
  exact leaf (327,504) (by decide) (by decide) (by decide)

lemma node88 : Covered cs 75 252 := by
  apply split (d := 252) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node86 | exact node87

lemma node89 : Covered cs 201 252 := by
  exact leaf (201,252) (by decide) (by decide) (by decide)

lemma node90 : Covered cs 75 126 := by
  apply split (d := 126) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node88 | exact node89

lemma node91 : Covered cs 117 126 := by
  exact leaf (54,63) (by decide) (by decide) (by decide)

lemma node92 : Covered cs 33 42 := by
  apply split (d := 42) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node83 | exact node90 | exact node91

lemma node93 : Covered cs 39 168 := by
  exact leaf (39,168) (by decide) (by decide) (by decide)

lemma node94 : Covered cs 123 336 := by
  exact leaf (123,336) (by decide) (by decide) (by decide)

lemma node95 : Covered cs 291 336 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node96 : Covered cs 123 168 := by
  apply split (d := 168) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node94 | exact node95

lemma node97 : Covered cs 39 84 := by
  apply split (d := 84) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node93 | exact node96

lemma node98 : Covered cs 81 84 := by
  exact leaf (81,84) (by decide) (by decide) (by decide)

lemma node99 : Covered cs 39 42 := by
  apply split (d := 42) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node97 | exact node98

lemma node100 : Covered cs 3 6 := by
  apply split (d := 6) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node72 | exact node73 | exact node74 | exact node75 | exact node82 | exact node92 | exact node99

lemma node101 : Covered cs 0 3 := by
  apply split (d := 3) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node66 | exact node100

lemma node102 : Covered cs 1 12 := by
  exact leaf (1,12) (by decide) (by decide) (by decide)

lemma node103 : Covered cs 7 24 := by
  exact leaf (7,24) (by decide) (by decide) (by decide)

lemma node104 : Covered cs 19 48 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node105 : Covered cs 43 48 := by
  exact leaf (43,48) (by decide) (by decide) (by decide)

lemma node106 : Covered cs 19 24 := by
  apply split (d := 24) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node104 | exact node105

lemma node107 : Covered cs 7 12 := by
  apply split (d := 12) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node103 | exact node106

lemma node108 : Covered cs 1 6 := by
  apply split (d := 6) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node102 | exact node107

lemma node109 : Covered cs 4 150 := by
  exact leaf (4,50) (by decide) (by decide) (by decide)

lemma node110 : Covered cs 34 300 := by
  exact leaf (34,300) (by decide) (by decide) (by decide)

lemma node111 : Covered cs 184 900 := by
  exact leaf (184,225) (by decide) (by decide) (by decide)

lemma node112 : Covered cs 484 900 := by
  exact leaf (34,450) (by decide) (by decide) (by decide)

lemma node113 : Covered cs 784 900 := by
  exact leaf (784,900) (by decide) (by decide) (by decide)

lemma node114 : Covered cs 184 300 := by
  apply split (d := 300) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node111 | exact node112 | exact node113

lemma node115 : Covered cs 34 150 := by
  apply split (d := 150) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node110 | exact node114

lemma node116 : Covered cs 64 300 := by
  exact leaf (64,100) (by decide) (by decide) (by decide)

lemma node117 : Covered cs 214 600 := by
  exact leaf (214,600) (by decide) (by decide) (by decide)

lemma node118 : Covered cs 514 600 := by
  exact leaf (114,200) (by decide) (by decide) (by decide)

lemma node119 : Covered cs 214 300 := by
  apply split (d := 300) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node117 | exact node118

lemma node120 : Covered cs 64 150 := by
  apply split (d := 150) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node116 | exact node119

lemma node121 : Covered cs 94 150 := by
  exact leaf (19,75) (by decide) (by decide) (by decide)

lemma node122 : Covered cs 124 150 := by
  exact leaf (24,25) (by decide) (by decide) (by decide)

lemma node123 : Covered cs 4 30 := by
  apply split (d := 30) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node109 | exact node115 | exact node120 | exact node121 | exact node122

lemma node124 : Covered cs 10 30 := by
  exact leaf (0,10) (by decide) (by decide) (by decide)

lemma node125 : Covered cs 16 30 := by
  exact leaf (16,30) (by decide) (by decide) (by decide)

lemma node126 : Covered cs 22 120 := by
  exact leaf (22,120) (by decide) (by decide) (by decide)

lemma node127 : Covered cs 82 120 := by
  exact leaf (2,40) (by decide) (by decide) (by decide)

lemma node128 : Covered cs 22 60 := by
  apply split (d := 60) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node126 | exact node127

lemma node129 : Covered cs 52 60 := by
  exact leaf (12,20) (by decide) (by decide) (by decide)

lemma node130 : Covered cs 22 30 := by
  apply split (d := 30) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node128 | exact node129

lemma node131 : Covered cs 28 180 := by
  exact leaf (28,180) (by decide) (by decide) (by decide)

lemma node132 : Covered cs 118 360 := by
  exact leaf (118,360) (by decide) (by decide) (by decide)

lemma node133 : Covered cs 298 5040 := by
  exact leaf (18,140) (by decide) (by decide) (by decide)

lemma node134 : Covered cs 1018 5040 := by
  exact leaf (3,35) (by decide) (by decide) (by decide)

lemma node135 : Covered cs 1738 5040 := by
  exact leaf (58,560) (by decide) (by decide) (by decide)

lemma node136 : Covered cs 2458 5040 := by
  exact leaf (2458,2520) (by decide) (by decide) (by decide)

lemma node137 : Covered cs 3178 5040 := by
  exact leaf (98,280) (by decide) (by decide) (by decide)

lemma node138 : Covered cs 3898 5040 := by
  exact leaf (538,1680) (by decide) (by decide) (by decide)

lemma node139 : Covered cs 4618 5040 := by
  exact leaf (4618,5040) (by decide) (by decide) (by decide)

lemma node140 : Covered cs 298 720 := by
  apply split (d := 720) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node133 | exact node134 | exact node135 | exact node136 | exact node137 | exact node138 | exact node139

lemma node141 : Covered cs 658 720 := by
  exact leaf (658,720) (by decide) (by decide) (by decide)

lemma node142 : Covered cs 298 360 := by
  apply split (d := 360) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node140 | exact node141

lemma node143 : Covered cs 118 180 := by
  apply split (d := 180) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node132 | exact node142

lemma node144 : Covered cs 28 90 := by
  apply split (d := 90) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node131 | exact node143

lemma node145 : Covered cs 58 90 := by
  exact leaf (13,45) (by decide) (by decide) (by decide)

lemma node146 : Covered cs 88 90 := by
  exact leaf (88,90) (by decide) (by decide) (by decide)

lemma node147 : Covered cs 28 30 := by
  apply split (d := 30) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node144 | exact node145 | exact node146

lemma node148 : Covered cs 4 6 := by
  apply split (d := 6) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node123 | exact node124 | exact node125 | exact node130 | exact node147

lemma node149 : Covered cs 1 3 := by
  apply split (d := 3) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node108 | exact node148

lemma node150 : Covered cs 2 9 := by
  exact leaf (2,9) (by decide) (by decide) (by decide)

lemma node151 : Covered cs 5 36 := by
  exact leaf (5,36) (by decide) (by decide) (by decide)

lemma node152 : Covered cs 23 72 := by
  exact leaf (23,72) (by decide) (by decide) (by decide)

lemma node153 : Covered cs 59 144 := by
  exact leaf (59,144) (by decide) (by decide) (by decide)

lemma node154 : Covered cs 131 144 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node155 : Covered cs 59 72 := by
  apply split (d := 72) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node153 | exact node154

lemma node156 : Covered cs 23 36 := by
  apply split (d := 36) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node152 | exact node155

lemma node157 : Covered cs 5 18 := by
  apply split (d := 18) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node151 | exact node156

lemma node158 : Covered cs 14 18 := by
  exact leaf (14,18) (by decide) (by decide) (by decide)

lemma node159 : Covered cs 5 9 := by
  apply split (d := 9) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node157 | exact node158

lemma node160 : Covered cs 8 270 := by
  exact leaf (8,270) (by decide) (by decide) (by decide)

lemma node161 : Covered cs 62 2160 := by
  exact leaf (62,80) (by decide) (by decide) (by decide)

lemma node162 : Covered cs 1142 2160 := by
  exact leaf (1142,2160) (by decide) (by decide) (by decide)

lemma node163 : Covered cs 62 1080 := by
  apply split (d := 1080) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node161 | exact node162

lemma node164 : Covered cs 602 1080 := by
  exact leaf (2,40) (by decide) (by decide) (by decide)

lemma node165 : Covered cs 62 540 := by
  apply split (d := 540) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node163 | exact node164

lemma node166 : Covered cs 332 540 := by
  exact leaf (12,20) (by decide) (by decide) (by decide)

lemma node167 : Covered cs 62 270 := by
  apply split (d := 270) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node165 | exact node166

lemma node168 : Covered cs 116 270 := by
  exact leaf (116,135) (by decide) (by decide) (by decide)

lemma node169 : Covered cs 170 270 := by
  exact leaf (0,10) (by decide) (by decide) (by decide)

lemma node170 : Covered cs 224 1350 := by
  exact leaf (24,25) (by decide) (by decide) (by decide)

lemma node171 : Covered cs 494 1350 := by
  exact leaf (494,675) (by decide) (by decide) (by decide)

lemma node172 : Covered cs 764 2700 := by
  exact leaf (64,100) (by decide) (by decide) (by decide)

lemma node173 : Covered cs 2114 5400 := by
  exact leaf (114,200) (by decide) (by decide) (by decide)

lemma node174 : Covered cs 4814 5400 := by
  exact leaf (4814,5400) (by decide) (by decide) (by decide)

lemma node175 : Covered cs 2114 2700 := by
  apply split (d := 2700) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node173 | exact node174

lemma node176 : Covered cs 764 1350 := by
  apply split (d := 1350) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node172 | exact node175

lemma node177 : Covered cs 1034 1350 := by
  exact leaf (1034,1350) (by decide) (by decide) (by decide)

lemma node178 : Covered cs 1304 1350 := by
  exact leaf (4,50) (by decide) (by decide) (by decide)

lemma node179 : Covered cs 224 270 := by
  apply split (d := 270) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node170 | exact node171 | exact node176 | exact node177 | exact node178

lemma node180 : Covered cs 8 54 := by
  apply split (d := 54) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node160 | exact node167 | exact node168 | exact node169 | exact node179

lemma node181 : Covered cs 35 378 := by
  exact leaf (7,14) (by decide) (by decide) (by decide)

lemma node182 : Covered cs 89 378 := by
  exact leaf (89,378) (by decide) (by decide) (by decide)

lemma node183 : Covered cs 143 1890 := by
  exact leaf (3,35) (by decide) (by decide) (by decide)

lemma node184 : Covered cs 521 1890 := by
  exact leaf (116,135) (by decide) (by decide) (by decide)

lemma node185 : Covered cs 899 18900 := by
  exact leaf (24,25) (by decide) (by decide) (by decide)

lemma node186 : Covered cs 4679 18900 := by
  exact leaf (4679,4725) (by decide) (by decide) (by decide)

lemma node187 : Covered cs 8459 18900 := by
  exact leaf (359,2700) (by decide) (by decide) (by decide)

lemma node188 : Covered cs 12239 18900 := by
  exact leaf (12239,18900) (by decide) (by decide) (by decide)

lemma node189 : Covered cs 16019 18900 := by
  exact leaf (494,675) (by decide) (by decide) (by decide)

lemma node190 : Covered cs 899 3780 := by
  apply split (d := 3780) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node185 | exact node186 | exact node187 | exact node188 | exact node189

lemma node191 : Covered cs 2789 3780 := by
  exact leaf (89,540) (by decide) (by decide) (by decide)

lemma node192 : Covered cs 899 1890 := by
  apply split (d := 1890) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node190 | exact node191

lemma node193 : Covered cs 1277 1890 := by
  exact leaf (332,945) (by decide) (by decide) (by decide)

lemma node194 : Covered cs 1655 1890 := by
  exact leaf (45,70) (by decide) (by decide) (by decide)

lemma node195 : Covered cs 143 378 := by
  apply split (d := 378) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node183 | exact node184 | exact node192 | exact node193 | exact node194

lemma node196 : Covered cs 197 378 := by
  exact leaf (8,189) (by decide) (by decide) (by decide)

lemma node197 : Covered cs 251 3024 := by
  exact leaf (27,112) (by decide) (by decide) (by decide)

lemma node198 : Covered cs 1763 3024 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node199 : Covered cs 251 1512 := by
  apply split (d := 1512) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node197 | exact node198

lemma node200 : Covered cs 1007 1512 := by
  exact leaf (55,56) (by decide) (by decide) (by decide)

lemma node201 : Covered cs 251 756 := by
  apply split (d := 756) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node199 | exact node200

lemma node202 : Covered cs 629 756 := by
  exact leaf (13,28) (by decide) (by decide) (by decide)

lemma node203 : Covered cs 251 378 := by
  apply split (d := 378) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node201 | exact node202

lemma node204 : Covered cs 305 1890 := by
  exact leaf (305,630) (by decide) (by decide) (by decide)

lemma node205 : Covered cs 683 1890 := by
  exact leaf (683,1890) (by decide) (by decide) (by decide)

lemma node206 : Covered cs 1061 1890 := by
  exact leaf (116,135) (by decide) (by decide) (by decide)

lemma node207 : Covered cs 1439 18900 := by
  exact leaf (1439,9450) (by decide) (by decide) (by decide)

lemma node208 : Covered cs 5219 18900 := by
  exact leaf (494,675) (by decide) (by decide) (by decide)

lemma node209 : Covered cs 8999 18900 := by
  exact leaf (24,25) (by decide) (by decide) (by decide)

lemma node210 : Covered cs 12779 75600 := by
  exact leaf (1979,10800) (by decide) (by decide) (by decide)

lemma node211 : Covered cs 50579 75600 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node212 : Covered cs 12779 37800 := by
  apply split (d := 37800) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node210 | exact node211

lemma node213 : Covered cs 31679 37800 := by
  exact leaf (31679,37800) (by decide) (by decide) (by decide)

lemma node214 : Covered cs 12779 18900 := by
  apply split (d := 18900) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node212 | exact node213

lemma node215 : Covered cs 16559 18900 := by
  exact leaf (359,2700) (by decide) (by decide) (by decide)

lemma node216 : Covered cs 1439 3780 := by
  apply split (d := 3780) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node207 | exact node208 | exact node209 | exact node214 | exact node215

lemma node217 : Covered cs 3329 3780 := by
  exact leaf (89,540) (by decide) (by decide) (by decide)

lemma node218 : Covered cs 1439 1890 := by
  apply split (d := 1890) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node216 | exact node217

lemma node219 : Covered cs 1817 3780 := by
  exact leaf (1817,3780) (by decide) (by decide) (by decide)

lemma node220 : Covered cs 3707 15120 := by
  exact leaf (3707,15120) (by decide) (by decide) (by decide)

lemma node221 : Covered cs 11267 15120 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node222 : Covered cs 3707 7560 := by
  apply split (d := 7560) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node220 | exact node221

lemma node223 : Covered cs 7487 7560 := by
  exact leaf (7487,7560) (by decide) (by decide) (by decide)

lemma node224 : Covered cs 3707 3780 := by
  apply split (d := 3780) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node222 | exact node223

lemma node225 : Covered cs 1817 1890 := by
  apply split (d := 1890) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node219 | exact node224

lemma node226 : Covered cs 305 378 := by
  apply split (d := 378) (t := 5) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node204 | exact node205 | exact node206 | exact node218 | exact node225

lemma node227 : Covered cs 359 1512 := by
  exact leaf (359,1512) (by decide) (by decide) (by decide)

lemma node228 : Covered cs 1115 3024 := by
  exact leaf (1115,3024) (by decide) (by decide) (by decide)

lemma node229 : Covered cs 2627 3024 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node230 : Covered cs 1115 1512 := by
  apply split (d := 1512) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node228 | exact node229

lemma node231 : Covered cs 359 756 := by
  apply split (d := 756) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node227 | exact node230

lemma node232 : Covered cs 737 756 := by
  exact leaf (737,756) (by decide) (by decide) (by decide)

lemma node233 : Covered cs 359 378 := by
  apply split (d := 378) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node231 | exact node232

lemma node234 : Covered cs 35 54 := by
  apply split (d := 54) (t := 7) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node181 | exact node182 | exact node195 | exact node196 | exact node203 | exact node226 | exact node233

lemma node235 : Covered cs 8 27 := by
  apply split (d := 27) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node180 | exact node234

lemma node236 : Covered cs 17 108 := by
  exact leaf (17,108) (by decide) (by decide) (by decide)

lemma node237 : Covered cs 71 216 := by
  exact leaf (71,216) (by decide) (by decide) (by decide)

lemma node238 : Covered cs 179 432 := by
  exact leaf (3,16) (by decide) (by decide) (by decide)

lemma node239 : Covered cs 395 432 := by
  exact leaf (395,432) (by decide) (by decide) (by decide)

lemma node240 : Covered cs 179 216 := by
  apply split (d := 216) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node238 | exact node239

lemma node241 : Covered cs 71 108 := by
  apply split (d := 108) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node237 | exact node240

lemma node242 : Covered cs 17 54 := by
  apply split (d := 54) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node236 | exact node241

lemma node243 : Covered cs 44 54 := by
  exact leaf (44,54) (by decide) (by decide) (by decide)

lemma node244 : Covered cs 17 27 := by
  apply split (d := 27) (t := 2) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node242 | exact node243

lemma node245 : Covered cs 26 27 := by
  exact leaf (26,27) (by decide) (by decide) (by decide)

lemma node246 : Covered cs 8 9 := by
  apply split (d := 9) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node235 | exact node244 | exact node245

lemma node247 : Covered cs 2 3 := by
  apply split (d := 3) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node150 | exact node159 | exact node246

lemma node248 : Covered cs 0 1 := by
  apply split (d := 1) (t := 3) (by decide) (by decide) (by decide)
  intro j hj
  interval_cases j <;> first | exact node101 | exact node149 | exact node247

lemma coverNat (x : ℕ) : ∃ c ∈ cs, x % c.2 = c.1 := node248 x (by omega)
end CoverFast

namespace CoverFinish
open CoverFast OMA.S_arxiv_2611_01282
def S : Finset (ℕ × ℕ) := cs.toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma props : ∀ c ∈ cs, 2 ≤ c.2 ∧ c.1 < c.2 ∧ c.2 ∣ 75600 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma unique : ∀ c ∈ cs, ∀ d ∈ cs, c.2 = d.2 → c = d := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma least : IsLeast (Prod.snd '' (S : Set (ℕ × ℕ))) 9 := by
  constructor
  · exact ⟨(2,9), by decide, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    have h : ∀ c ∈ cs, 9 ≤ c.2 := by decide
    exact h c (List.mem_toFinset.mp hc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma lcm_eq : S.lcm Prod.snd = 75600 := by decide
theorem result : IsDistinctCoveringSystem S ∧ HasMinModulusAndLcm S 9 75600 := by
  refine ⟨⟨?_, ?_, ?_⟩, least, lcm_eq⟩
  · intro c hc
    exact ⟨(props c (List.mem_toFinset.mp hc)).1, (props c (List.mem_toFinset.mp hc)).2.1⟩
  · intro c hc d hd he
    exact unique c (List.mem_toFinset.mp hc) d (List.mem_toFinset.mp hd) he
  · intro x
    let n := (x % 75600).toNat
    obtain ⟨c, hc, he⟩ := coverNat n
    refine ⟨c, List.mem_toFinset.mpr hc, ?_⟩
    have hd : (c.2 : ℤ) ∣ 75600 := by exact_mod_cast (props c hc).2.2
    have hn : (n : ℤ) = x % 75600 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    change x % (c.2 : ℤ) = (c.1 : ℤ) % (c.2 : ℤ)
    have he' : (n : ℤ) % (c.2 : ℤ) = (c.1 : ℤ) := by exact_mod_cast he
    have hc' : (c.1 : ℤ) < (c.2 : ℤ) := by exact_mod_cast (props c hc).2.1
    rw [hn, Int.emod_emod_of_dvd _ hd] at he'
    rw [Int.emod_eq_of_lt (by positivity) hc']
    exact he'
end CoverFinish

-- Step arxiv-2611.01282.R1.H2
-- Credit: @charlesbreeze
theorem OMA.solution : OMA.R_arxiv_2611_01282_R1.H2 := by
  exact ⟨CoverFinish.S, CoverFinish.result⟩
