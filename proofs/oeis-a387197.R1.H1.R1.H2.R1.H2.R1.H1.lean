import OMAReductions.R_oeis_a387197_R1_H1_R1_H2_R1_H2_R1

namespace OMA.Proof_oeis_a387197_R1_H1_R1_H2_R1_H2_R1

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
  (3,2,19), (11,4,89), (11,5,23), (13,11,79), (14,4,113), (23,6,47), (27,0,2593), (29,18,233),
  (29,26,59), (32,1,257), (34,33,6529), (41,39,83), (43,17,431), (44,34,353), (47,25,4513), (49,13,491),
  (53,29,107), (61,9,2441), (71,67,5113), (73,21,439), (74,68,593), (77,1,617), (77,24,463), (81,22,487),
  (82,11,165313), (83,2,499), (83,56,167), (89,50,179), (89,77,4273), (107,31,643), (109,56,1091), (113,58,227),
  (118,105,4721), (119,73,239), (121,98,727), (131,9,263), (131,57,1049), (137,36,1097), (137,122,823), (149,3,1193),
  (151,95,907), (151,146,1511), (152,11,1217), (153,69,3673), (163,18,6521), (169,165,4057), (173,76,1039), (173,172,347),
  (177,94,1063), (179,79,359), (179,173,1433), (191,2,383), (193,125,6563), (194,73,1553), (209,112,419), (211,169,2111),
  (213,19,83071), (213,87,1279), (217,51,26041), (221,72,443), (233,68,1399), (233,81,467), (236,6,1889), (239,25,5737),
  (239,155,479), (239,205,1913), (251,60,503), (259,0,2591), (261,213,1567), (266,64,2129), (277,55,1663), (281,37,563),
  (283,167,6793), (284,12,2273), (293,32,587), (299,217,2393), (299,241,599), (323,72,647), (328,3,13121), (329,67,16451),
  (329,182,659), (331,37,1987), (332,169,2657), (337,144,566161), (342,100,16417), (346,152,13841), (347,136,2083), (359,280,719),
  (367,343,2203), (371,187,2969), (371,195,743), (386,118,3089), (389,303,9337), (392,342,3137), (397,131,2383), (407,149,3257),
  (411,217,2467), (413,259,827), (417,274,2503), (419,111,839), (419,169,20113), (431,112,3449), (431,395,863), (443,56,2659),
  (443,231,887), (447,235,2683), (449,323,107761), (463,372,11113), (467,23,70051), (469,455,14071), (473,299,947), (478,124,19121),
  (479,66,3833), (491,305,983), (509,491,1019), (524,517,104801), (527,160,4217), (532,183,25537), (536,106,4289), (551,66,4409),
  (551,139,1103), (557,138,3343), (557,227,4457), (559,379,5591), (563,507,50671), (569,136,10243), (581,72,1163), (593,519,1187),
  (597,150,3583), (601,580,3607), (601,594,6011), (602,190,4817), (607,493,3643), (613,228,14713), (617,540,4937), (629,77,1259),
  (631,348,6311), (641,39,19231), (641,134,1283), (649,475,19471), (653,369,1307), (653,399,58771), (659,289,1319), (662,459,5297),
  (674,272,5393), (674,656,161761), (677,359,32497), (683,109,1367), (693,619,4159), (707,595,4243), (711,601,12799), (713,120,21391),
  (713,242,1427), (719,165,34513), (719,706,1439), (721,225,4327), (728,220,145601), (733,137,7331), (739,639,17737), (743,4,1487),
  (749,631,1499), (757,191,18169), (761,491,6089), (761,537,36529), (761,716,1523), (773,203,4639), (779,112,1559), (787,552,4723),
  (787,662,113329), (793,751,31721), (794,287,6353), (803,30,1607), (806,501,6449), (817,52,98041), (836,39,6689), (838,33,33521),
  (869,263,20857), (931,174,67033), (931,399,111721), (942,852,135649), (1001,331,2003), (1029,661,49393), (1041,394,31231), (1067,77,8537),
  (1077,837,103393), (1113,637,400681), (1113,856,33391), (1165,214,104851), (1225,507,12251), (1330,882,319201)
]

theorem witnesses_ok : witnesses.all (checkTriple 32 12 4) = true := by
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

end OMA.Proof_oeis_a387197_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a387197_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro j hj ⟨c, hc, hmod⟩ hm hp
  have hc' : c ∈ OMA.Proof_oeis_a387197_R1_H1_R1_H2_R1_H2_R1.witnesses.map (fun t => (t.1, t.2.1)) := hc
  obtain ⟨⟨M, s, q⟩, hmem, hpair⟩ := List.mem_map.mp hc'
  have hcheck := List.all_eq_true.mp OMA.Proof_oeis_a387197_R1_H1_R1_H2_R1_H2_R1.witnesses_ok (M, s, q) hmem
  have hmod' : j % M = s := by cases hpair; exact hmod
  have hge : 10000000 < 32 * 3 ^ (12 * j + 4) := by
    have hj2 : 2 ≤ j := by omega
    have h1 : 3 ^ 16 ≤ 3 ^ (12 * j + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 10000000 < 32 * 3 ^ 16 := by decide
    omega
  exact OMA.Proof_oeis_a387197_R1_H1_R1_H2_R1_H2_R1.elim_triple hcheck hmod' hge hm hp
