import OMAReductions.R_oeis_a249902_R1_H2_R1_H1_R1

namespace OMA.Proof_oeis_a249902_R1_H2_R1_H1_R1

def powMod (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m
termination_by e

theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add, Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [ih (e / 2) hlt]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add, Nat.mul_mod, Nat.mul_mod (a ^ (e / 2))]

def checkTriple (coeff step offset : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (M, s, q) := t
  if 1 < q && q < 10000000 && 0 < M then
    let b := powMod 3 step q
    let bm := powMod b M q
    let v := ((coeff % q) * powMod 3 offset q % q * powMod b s q) % q
    (bm == 1 || bm == q - 1) && (v == 1 || v == q - 1)
  else false

def witnesses : List (ℕ × ℕ × ℕ) :=
[
  (5,3,601), (7,6,43), (11,1,89), (11,5,23), (13,8,131), (14,8,113), (21,7,127), (23,16,47),
  (29,14,59), (29,16,233), (31,21,311), (32,31,257), (37,10,1777), (37,19,223), (37,28,1481), (41,38,83),
  (43,24,431), (44,0,353), (44,21,2113), (47,23,283), (47,24,4513), (53,25,107), (59,10,2833), (61,38,1831),
  (73,56,1753), (73,61,439), (74,42,593), (81,69,9721), (83,1,499), (83,43,167), (87,10,2089), (89,3,179),
  (89,9,2671), (107,41,643), (113,85,227), (121,36,727), (123,122,739), (131,51,1049), (131,91,263), (137,25,1097),
  (137,71,119191), (149,139,1193), (152,57,1217), (155,31,4651), (157,103,15073), (159,63,6679), (173,9,347), (173,137,4153),
  (178,139,7121), (179,34,359), (179,138,1433), (191,33,383), (193,64,6563), (194,145,1553), (201,140,9649), (209,88,6271),
  (217,33,5209), (221,41,443), (221,142,1327), (232,185,9281), (233,118,467), (233,220,1399), (236,192,1889), (237,212,1423),
  (239,4,5737), (239,57,479), (239,59,1913), (243,170,1459), (251,116,503), (263,4,1579), (271,136,1627), (281,50,563),
  (283,50,11321), (283,143,1699), (284,254,2273), (287,269,1723), (293,5,587), (299,145,599), (301,0,3011), (304,52,12161),
  (323,7,647), (325,121,663001), (328,153,13121), (329,301,659), (331,297,9931), (332,11,2657), (333,291,1999), (351,194,10531),
  (355,165,10651), (357,116,2143), (358,83,14321), (359,303,719), (363,252,8713), (367,38,2203), (371,220,2969), (371,250,743),
  (383,125,11491), (386,56,3089), (391,256,2347), (392,348,3137), (397,365,2383), (402,390,192961), (407,174,3257), (409,112,16361),
  (409,354,4091), (413,280,827), (419,278,839), (431,79,3449), (431,211,863), (433,142,17321), (434,87,62497), (443,139,887),
  (453,431,13591), (457,338,41131), (461,204,2767), (463,453,11113), (479,28,3833), (491,431,983), (509,352,1019), (527,477,4217),
  (536,440,4289), (543,201,3259), (551,120,4409), (551,167,1103), (557,150,4457), (557,191,3343), (569,377,10243), (571,230,27409),
  (577,260,3463), (581,452,1163), (593,408,1187), (601,15,3607), (603,510,217081), (613,468,6131), (616,462,29569), (617,79,4937),
  (629,439,1259), (633,577,15193), (641,65,1283), (653,180,1307), (657,256,3943), (659,521,1319), (662,27,5297), (667,406,12007),
  (683,587,1367), (694,689,166561), (713,19,1427), (713,47,64171), (719,16,34513), (719,354,1439), (736,6,176641), (743,634,1487),
  (753,432,4519), (761,75,4567), (777,189,4663), (782,655,37537), (783,390,187921), (793,30,4759), (793,51,31721), (794,403,6353),
  (803,404,24091), (803,622,1607), (806,353,6449), (817,655,8171), (821,18,6569), (833,109,199921), (836,581,6689), (841,608,33641),
  (856,587,205441), (871,42,15679), (874,109,34961), (891,196,5347), (893,10,1787), (895,32,644401), (897,704,21529), (899,59,21577),
  (903,705,5419), (923,748,1847), (931,404,67033), (994,843,39761), (1001,17,6007), (1001,627,2003), (1071,1034,6427), (1288,1,51521),
  (1316,458,6000961), (1771,1229,85009)
]

theorem witnesses_ok : witnesses.all (checkTriple 2 60 12) = true := by
  decide +kernel

theorem mod_pow_pm1 {a q : ℕ} (hq : 1 < q) (h : a % q = 1 ∨ a % q = q - 1) (t : ℕ) :
    a ^ t % q = 1 ∨ a ^ t % q = q - 1 := by
  induction t with
  | zero => left; simp [Nat.mod_eq_of_lt hq]
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h1 | h1 <;> rcases h with h2 | h2
    · left; rw [h1, h2, one_mul, Nat.mod_eq_of_lt hq]
    · right; rw [h1, h2, one_mul, Nat.mod_eq_of_lt (by omega)]
    · right; rw [h1, h2, mul_one, Nat.mod_eq_of_lt (by omega)]
    · left
      rw [h1, h2]
      have hsq : (q - 1) * (q - 1) = q * (q - 2) + 1 := by
        zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
      rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

theorem mul_pm1_mod {x y q : ℕ} (hq : 1 < q)
    (hx : x % q = 1 ∨ x % q = q - 1) (hy : y % q = 1 ∨ y % q = q - 1) :
    (x * y) % q = 1 ∨ (x * y) % q = q - 1 := by
  rw [Nat.mul_mod]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2
  · left; rw [h1, h2, one_mul, Nat.mod_eq_of_lt hq]
  · right; rw [h1, h2, one_mul, Nat.mod_eq_of_lt (by omega)]
  · right; rw [h1, h2, mul_one, Nat.mod_eq_of_lt (by omega)]
  · left
    rw [h1, h2]
    have hsq : (q - 1) * (q - 1) = q * (q - 2) + 1 := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
    rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

theorem not_both_prime {X q : ℕ} (hq1 : 1 < q) (hqX : q + 1 < X)
    (hmod : X % q = 1 ∨ X % q = q - 1) (hm : (X - 1).Prime) (hp : (X + 1).Prime) : False := by
  have hdiv := (Nat.div_add_mod X q).symm
  rcases hmod with h1 | h1
  · have hdvd : q ∣ X - 1 := ⟨X / q, by omega⟩
    rcases hm.eq_one_or_self_of_dvd q hdvd with hq | hq <;> omega
  · have hdvd : q ∣ X + 1 := ⟨X / q + 1, by rw [mul_add, mul_one]; omega⟩
    rcases hp.eq_one_or_self_of_dvd q hdvd with hq | hq <;> omega

theorem elim_triple {coeff step offset j M s q : ℕ}
    (hcheck : checkTriple coeff step offset (M, s, q) = true)
    (hmod : j % M = s) (hge : 10000000 < coeff * 3 ^ (step * j + offset))
    (hm : (coeff * 3 ^ (step * j + offset) - 1).Prime)
    (hp : (coeff * 3 ^ (step * j + offset) + 1).Prime) : False := by
  unfold checkTriple at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
    rcases hcond with ⟨⟨hq1, hqB⟩, hM0⟩
    rcases hcheck with ⟨hbm, hv⟩
    rw [powMod_eq, powMod_eq] at hbm
    rw [powMod_eq, powMod_eq, powMod_eq] at hv
    have hb_mod : (3 ^ step) ^ M % q = 1 ∨ (3 ^ step) ^ M % q = q - 1 := by
      rwa [← Nat.pow_mod] at hbm
    have hv_mod : (coeff * 3 ^ (step * s + offset)) % q = 1 ∨
        (coeff * 3 ^ (step * s + offset)) % q = q - 1 := by
      have heq : ((coeff % q) * (3 ^ offset % q) % q * ((3 ^ step % q) ^ s % q)) % q =
          (coeff * 3 ^ (step * s + offset)) % q := by
        rw [← Nat.pow_mod, ← pow_mul]
        rw [← Nat.mul_mod coeff (3 ^ offset) q]
        rw [← Nat.mul_mod (coeff * 3 ^ offset) (3 ^ (step * s)) q]
        rw [mul_assoc, ← pow_add, add_comm offset (step * s)]
      rwa [heq] at hv
    set t := j / M
    have hj_eq : j = M * t + s := by rw [← hmod]; exact (Nat.div_add_mod j M).symm
    have hX_eq : coeff * 3 ^ (step * j + offset) =
        ((3 ^ step) ^ M) ^ t * (coeff * 3 ^ (step * s + offset)) := by
      have hexp : step * j + offset = step * M * t + (step * s + offset) := by
        rw [hj_eq]; ring
      rw [hexp, pow_add, ← pow_mul, ← pow_mul, mul_assoc step M t, mul_left_comm]
    have hpow := mod_pow_pm1 hq1 hb_mod t
    have hX_mod := mul_pm1_mod hq1 hpow hv_mod
    rw [← hX_eq] at hX_mod
    exact not_both_prime hq1 (by omega) hX_mod hm hp

end OMA.Proof_oeis_a249902_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a249902_R1_H2_R1_H1_R1.H1 := by
  intro j ⟨c, hc, hmod⟩ hm hp
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hdvd : 353 ∣ 2 * 3 ^ (60 * 0 + 12) + 1 := ⟨3011, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 353 hdvd with h | h
    · omega
    · exact absurd h (by decide)
  have hc' : c ∈ OMA.Proof_oeis_a249902_R1_H2_R1_H1_R1.witnesses.map (fun t => (t.1, t.2.1)) := hc
  obtain ⟨⟨M, s, q⟩, hmem, hpair⟩ := List.mem_map.mp hc'
  have hcheck := List.all_eq_true.mp OMA.Proof_oeis_a249902_R1_H2_R1_H1_R1.witnesses_ok (M, s, q) hmem
  have hmod' : j % M = s := by cases hpair; exact hmod
  have hge : 10000000 < 2 * 3 ^ (60 * j + 12) := by
    have h1 : 3 ^ 16 ≤ 3 ^ (60 * j + 12) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 10000000 < 2 * 3 ^ 16 := by decide
    omega
  exact OMA.Proof_oeis_a249902_R1_H2_R1_H1_R1.elim_triple hcheck hmod' hge hm hp
