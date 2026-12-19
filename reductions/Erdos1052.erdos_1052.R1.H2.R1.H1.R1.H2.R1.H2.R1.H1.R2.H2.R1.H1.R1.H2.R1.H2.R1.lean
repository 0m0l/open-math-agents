import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ruben-deev
/-!
Finite extension for the positive-multiplier branch of Erdős 1052.
Author of the new interval certificates: ruben-deev. The modular checker,
coverage argument and multiplier conversion follow kumagi (PR 78932).
The extraction argument is adapted from Denyven (PR 55540), retaining the
prime divisor. New gcd certificates eliminate the unit multiplier, giving
an unconditional bound on the height. Residue-prime extraction also follows
the work of Pixelstorm44 credited there. No primality oracle is trusted.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2200000 in
private theorem checked_data : ∀ q : ℕ, q.Prime → 20000 < q → q % 24 = 17 → q ≤ 25000 →
    ∃ k x : ℕ, x % 3 = 2 ∧ x ∣ (2^(2*q^k)+1)/5 ∧ k ≤ 146 ∧
      (∀ i ≤ k, Nat.gcd (4*q^i+1) x = 1) := by
  let modPower (m f a e : ℕ) : ℕ :=
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % m)
      (fun _ prev a e => (prev a (e / 16))^16 * a^(e % 16) % m) f) a e
  have modPower_eq (m f a e : ℕ) (h : e < 16 ^ f) : modPower m f a e = a^e % m := by
    induction f generalizing e with
    | zero =>
      have he : e = 0 := by simpa using h
      subst e
      rfl
    | succ f ih =>
      have hlt : e / 16 < 16 ^ f := by
        rw [pow_succ] at h
        omega
      change (modPower m f a (e / 16))^16 * a^(e % 16) % m = _
      rw [ih _ hlt]
      conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
  let witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
    (20129, 1, 161033, 4), (20177, 5, 1993100645156785019975573, 19), (20201, 2, 55498934537, 8), (20249, 26, 7702228812013904291537058252986455515851342606497920913649634457872476051485250989452977335866592803992580461952833, 94),
    (20297, 2, 16478728361, 8), (20369, 24, 728502468371010204346900315719294166192736987933776702426923979339487320274598988019233765344704577538589, 87), (20393, 27, 86252921871653527810675327620105479418142330069180194707040797396002521131905924438833154332637849568796708490519669661, 97), (20441, 8, 21336105288680313123630443802001824701, 29),
    (20681, 1, 165449, 4), (20753, 97, 1161746793070237238543740817906265170798353185307110203685651769490836031408247449304283371568995186220800431790428689733373046501850711310227271726919164378025767076986942911490904855980286375647368868088461307966018443778636432160374684820987826942891913296565542135668804627416583198727936555368049403119227943350980922502407945275394464892300921910020432463668478540147653781966307404154613851031584366429620893051475569, 349), (20849, 5, 31514914533644603033993, 19), (20873, 35, 306549459352086997911844368675093468377113726311066313289472459800649728947443051186111586119942404218175015182056535597890623775139637071320485401745141, 126),
    (20897, 4, 48817522620795617537, 15), (20921, 1, 3179993, 4), (21017, 8, 1522740101872617436749902315392857641, 29), (21089, 1, 168713, 4),
    (21377, 1, 427541, 4), (21401, 27, 106888203767574740757343928467849939451790166857392272411821917172314412826995580203913274730973718553259193208900838529, 98), (21521, 4, 24025244309935733873, 15), (21569, 1, 172553, 4),
    (21617, 4, 84725358630631407749, 15), (21713, 6, 75867812180428325378324396117, 22), (21737, 1, 956429, 4), (21881, 42, 56002037625637051631382538544537146238395057259341109770220407023935546316943324751067343494977722940492889455001630097420961651793706744191904993175680321961572113257738482742003229413, 152),
    (21929, 1, 2017469, 4), (21977, 2, 129440925773, 8), (22073, 26, 9763678448602560525268717383844809354405921751632372068868142328667802129152972395996908440879561396501736136345969, 95), (22193, 1, 2041757, 4),
    (22409, 7, 22701122030008090439316206174153, 26), (22433, 39, 28250084065708829085331872891019501337396515975849049706345075895391224414112709243204998999365718589070198234937398418265618819735680998264930919096193545271087018160850249, 142), (22481, 2, 165769678409, 8), (22697, 1, 1271033, 4),
    (22721, 2, 101183792837, 8), (22769, 1, 5100257, 4), (22817, 1, 182537, 4), (22937, 146, 3618004106462717882491625334262221741980734725387317533307919923777097925016751806624267699070601104566137256755019772739286137813037786817567398723529314338690173238825934141756794370808355387980067764683113487724649785310393468954344339219949595101965876930872693393924895785617484043836610292030577108874303514462588907427053406633585352669739518776519327542218434368688181117647723702082000130534092458462258823225208404554575133320113486361977964701294794012096511363832843917004796296582064422122428239107524154067455189248859452110007601061269283133331343065533899998967004094598998536724583461455891080138719823920517964631498362689, 529),
    (22961, 22, 927050588638347394708855634564964070728632179602612660897679026838727319359198475905131332179204261, 80), (23057, 8, 98089103068956861510842588865742273229, 30), (23081, 9, 59489671020607749137038072175133186755873, 33), (23201, 13, 383792130720202045600836418699760143867117659437301094688681, 48),
    (23297, 7, 2532846731900936800292239434844841, 26), (23321, 3, 83965232772165821, 12), (23369, 5, 724826365164081827696297, 19), (23417, 1, 1030349, 4),
    (23537, 1, 150166061, 4), (23561, 60, 5493677003875459425502845260637139229177054694117573124405764567218790440051931428140973563280501173437618258984916931930678953180786302699734264031388371117910488595999173629898349321403199196001630848280119552665368585397977962853670163842114543410337917441433857, 219), (23609, 1, 2455337, 4), (23633, 14, 678147181198398069326912493145773620142087079719129924174309161, 52),
    (23753, 4, 28012801711900727129, 15), (23801, 1, 190409, 4), (23873, 1, 477461, 4), (23993, 1, 2207357, 4),
    (24113, 1, 15239417, 4), (24137, 2, 23303790761, 8), (24281, 9, 621920656238598738766164183103327578691253, 34), (24329, 3, 3052872284217269, 12),
    (24473, 1, 8125037, 4), (24593, 1, 1082093, 4), (24809, 57, 143173645735831691128784758851153003464754558617531005098077509856519806548744300454152550952608901949453102920768902547634397195742052427526969398231887623650900374909050204226389395255626244068829002893212141231818942081631458055035878078484120121251677, 209), (24953, 10, 109312671642675830503162825040706489293485497233, 37),
    (24977, 2, 107302290989, 8)
  ]

  let cover : List (ℕ × ℕ) := [
    (0, 11), (1, 13), (2, 31), (3, 43),
    (4, 5), (5, 1), (6, 7), (7, 1),
    (8, 1), (9, 5), (10, 1), (11, 11),
    (12, 1), (13, 7), (14, 5), (15, 1),
    (16, 1), (17, 17), (18, 1), (19, 5),
    (20, 7), (21, 73), (22, 11), (23, 29),
    (24, 5), (25, 37), (26, 47), (27, 7),
    (28, 1), (29, 5), (30, 19), (31, 1),
    (32, 79), (33, 11), (34, 5), (35, 1),
    (36, 1), (37, 1), (38, 1), (39, 5),
    (40, 13), (41, 7), (42, 1), (43, 53),
    (44, 5), (45, 1), (46, 43), (47, 23),
    (48, 7), (49, 5), (50, 127), (51, 17),
    (52, 29), (53, 13), (54, 5), (55, 7),
    (56, 131), (57, 1), (58, 1), (59, 5),
    (60, 89), (61, 109), (62, 7), (63, 1),
    (64, 5), (65, 1), (66, 11), (67, 1),
    (68, 17), (69, 5), (70, 23), (71, 1),
    (72, 1), (73, 47), (74, 5), (75, 113),
    (76, 7), (77, 11), (78, 1), (79, 5),
    (80, 1), (81, 29), (82, 1), (83, 7),
    (84, 5), (85, 17), (86, 1), (87, 19),
    (88, 11), (89, 5), (90, 7), (91, 1),
    (92, 13), (93, 23), (94, 5), (95, 31),
    (96, 53), (97, 7), (98, 59), (99, 5),
    (100, 1), (101, 1), (102, 17), (103, 1),
    (104, 5), (105, 13), (106, 19), (107, 107),
    (108, 97), (109, 5), (110, 11), (111, 7),
    (112, 1), (113, 1), (114, 5), (115, 1),
    (116, 23), (117, 1), (118, 7), (119, 5),
    (120, 47), (121, 11), (122, 1), (123, 1),
    (124, 5), (125, 7), (126, 31), (127, 1),
    (128, 1), (129, 5), (130, 101), (131, 13),
    (132, 7), (133, 1), (134, 5), (135, 67),
    (136, 17), (137, 1), (138, 1), (139, 5),
    (140, 1), (141, 149), (142, 1), (143, 11),
    (144, 5), (145, 83), (146, 7), (147, 1),
    (148, 1), (149, 5), (150, 1), (151, 1),
    (152, 41), (153, 7), (154, 5), (155, 61),
    (156, 1), (157, 13), (158, 1), (159, 5),
    (160, 7), (161, 1), (162, 23), (163, 19),
    (164, 5), (165, 11), (166, 1), (167, 7),
    (168, 29), (169, 5), (170, 13), (171, 1),
    (172, 1), (173, 37), (174, 5), (175, 43),
    (176, 11), (177, 127), (178, 1), (179, 5),
    (180, 1), (181, 7), (182, 19), (183, 13),
    (184, 5), (185, 23), (186, 1), (187, 11),
    (188, 7), (189, 5), (190, 79), (191, 1),
    (192, 103), (193, 41), (194, 5), (195, 7),
    (196, 13), (197, 29), (198, 11), (199, 5),
    (200, 1), (201, 19), (202, 7), (203, 139),
    (204, 5), (205, 97), (206, 1), (207, 1)
  ]

  have witness_checks : witnesses.all (fun w =>
      w.2.2.1 % 3 == 2 && (decide (2 * w.1 ^ w.2.1 < 16 ^ w.2.2.2) &&
        (modPower (5 * w.2.2.1) w.2.2.2 2 (2 * w.1 ^ w.2.1) + 1) %
          (5 * w.2.2.1) == 0)) = true := by
    decide +kernel

  have cover_domain : cover.map Prod.fst = List.range 208 := by decide +kernel

  have interval_coverage : cover.all (fun w =>
      let q := 20009 + 24 * w.1
      (decide (1 < w.2 ∧ w.2 < q) && q % w.2 == 0) || witnesses.any (fun v => v.1 == q)) = true := by
    decide +kernel

  have exclusion_checks : witnesses.all (fun w =>
      decide (w.2.1 ≤ 146) && (List.range (w.2.1 + 1)).all (fun i =>
        Nat.gcd (4*w.1^i+1) w.2.2.1 == 1)) = true := by decide +kernel
  intro q hq hlo hmod hhi
  let j : Fin 208 := ⟨(q - 20009) / 24, by omega⟩
  have hqj : 20009 + 24 * j.val = q := by dsimp [j]; omega
  have hjmem : j.val ∈ cover.map Prod.fst := by
    rw [cover_domain]
    exact List.mem_range.mpr j.isLt
  obtain ⟨c, hc, hcj⟩ := List.mem_map.mp hjmem
  have hclass := List.all_eq_true.mp interval_coverage c hc
  dsimp only at hclass
  rw [hcj, hqj, Bool.or_eq_true] at hclass
  have found : witnesses.any (fun w => w.1 == q) = true := by
    rcases hclass with bad | good
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
      have he := (hq.dvd_iff_eq (ne_of_gt bad.1.1)).mp (Nat.dvd_of_mod_eq_zero bad.2)
      exact (bad.1.2.ne he.symm).elim
    · exact good
  obtain ⟨w, hw, he⟩ := List.any_eq_true.mp found
  have hwq : w.1 = q := beq_iff_eq.mp he
  have hcheck := List.all_eq_true.mp witness_checks w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hwq] at hcheck
  have hex := List.all_eq_true.mp exclusion_checks w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, hwq] at hex
  have hdiv := hcheck.2.2
  rw [modPower_eq _ _ _ _ hcheck.2.1, Nat.mod_add_mod] at hdiv
  refine ⟨w.2.1,w.2.2.1,hcheck.1,Nat.dvd_div_of_mul_dvd (Nat.dvd_of_mod_eq_zero hdiv),hex.1,?_⟩
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp hex.2 i (List.mem_range.mpr (by omega)))

private theorem order_descent {u n : ℕ} (hd : u ∣ 2*n) (hn : ¬ u∣n) :
    ∃ v : ℕ, u=2*v ∧ v∣n := by
  have he : 2 ∣ u := by
    by_contra! h
    exact hn ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
  obtain ⟨v,rfl⟩ := he
  exact ⟨v,rfl,(Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd)⟩

theorem full_two_part {q u k : ℕ} (hq : q.Prime) (hd : u ∣ 4*q^k) (hn : ¬ u ∣ 2*q^k) :
    ∃ j ≤ k, u=4*q^j := by
  have dbl : u ∣ 2*(2*q^k) := by rwa [show 2*(2*q^k)=4*q^k by ring]
  obtain ⟨v,he,vd⟩ := order_descent dbl hn
  have vh : ¬ v ∣ q^k := fun h => hn (he ▸ Nat.mul_dvd_mul_left 2 h)
  obtain ⟨w,fw,wd⟩ := order_descent vd vh
  obtain ⟨j,hj,hv⟩ := (Nat.dvd_prime_pow hq).mp wd
  exact ⟨j,hj,by rw [he,fw,hv]; ring⟩

private theorem seed_five {d : ℕ} (hodd : Odd d) (hfive : ¬5∣d) :
    5 ∣ 2^(2*d)+1 ∧ ¬5 ∣ (2^(2*d)+1)/5 := by
  let r := d%10
  have he : d=10*(d/10)+r := by dsimp [r]; omega
  have hdr : r=1 ∨ r=3 ∨ r=7 ∨ r=9 := by
    rw [Nat.odd_iff] at hodd
    rw [Nat.dvd_iff_mod_eq_zero] at hfive
    dsimp [r]
    omega
  have hmod : 4^d ≡ 4^r [MOD 25] := by
    calc
      4^d = 4^(10*(d/10)+r) := congrArg (4^·) he
      _ = (4^10)^(d/10)*4^r := by rw [pow_add,pow_mul]
      _ ≡ 1^(d/10)*4^r [MOD 25] :=
        ((show 4^10 ≡ 1 [MOD 25] by decide).pow _).mul_right _
      _ = 4^r := by simp
  have hh : (4^d+1)%25=(4^r+1)%25 := hmod.add_right 1
  have base : 2^(2*d) = 4^d := by rw [pow_mul]; norm_num
  rw [base]
  rcases hdr with h|h|h|h <;> rw [h] at hh <;> norm_num at hh <;>
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero] <;> omega

private theorem residue_prime {x : ℕ} (hx : x%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p%3=2 := by
  have aux (l : List ℕ) : l.prod%3=2 → ∃ p∈l, p%3=2 := by
    induction l with
    | nil => decide
    | cons a l ih =>
      simp only [List.prod_cons]
      intro h
      by_cases ha : a%3=2
      · exact ⟨a,List.mem_cons_self,ha⟩
      have hb : l.prod%3=2 := by
        by_contra hd
        rw [Nat.mul_mod] at h
        have ha0 : a%3=0 ∨ a%3=1 := by omega
        have hb0 : l.prod%3=0 ∨ l.prod%3=1 := by omega
        rcases ha0 with ha0|ha0 <;> rcases hb0 with hb0|hb0 <;> simp [ha0,hb0] at h
      obtain ⟨p,hin,hr⟩ := ih hb
      exact ⟨p,List.mem_cons_of_mem _ hin,hr⟩
  have hx0 : x≠0 := by omega
  obtain ⟨p,hp,hr⟩ := aux x.primeFactorsList (by rwa [Nat.prod_primeFactorsList hx0])
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp,
    (Nat.mem_primeFactorsList_iff_dvd hx0 (Nat.prime_of_mem_primeFactorsList hp)).mp hp,hr⟩

private theorem neg_one_of_divisor {r d : ℕ} (hd : r ∣ 2^(2*d)+1) :
    (2:ZMod r)^(2*d) = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  exact eq_neg_of_add_eq_zero_left z

private theorem divisor_of_neg_one {r d : ℕ} (h : (2:ZMod r)^(2*d) = -1) :
    r ∣ 2^(2*d)+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h,neg_add_cancel]

private theorem extracted_prime {q k x : ℕ} (hq : q.Prime) (q5 : 5<q)
    (hx : x%3=2) (hd : x ∣ (2^(2*q^k)+1)/5) :
    ∃ r j : ℕ, r.Prime ∧ 5<r ∧ r%3=2 ∧ 0<j ∧ j ≤ k ∧
       orderOf (2:ZMod r)=4*q^j ∧ 4*q^j ∣ r-1 ∧ r ∣ x := by
  have qodd : Odd q := hq.odd_of_ne_two (by omega)
  have qnf : ¬5∣q^k := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow h) |> fun e => by omega
  obtain ⟨five,nofive⟩ := seed_five (qodd.pow) qnf
  obtain ⟨r,hr,rx,rmod⟩ := residue_prime hx
  have rshort := rx.trans hd
  have rdiv := rshort.trans (Nat.div_dvd_of_dvd five)
  have r5 : r≠5 := by rintro rfl; exact nofive rshort
  have rodd : r≠2 := by
    rintro rfl
    have h := Nat.dvd_add_iff_right (n:=1) (dvd_pow_self 2 (by positivity : 2*q^k≠0))
    exact (by decide : ¬2∣1) (h.mpr rdiv)
  have rlarge : 5<r := by have h2 := hr.two_le; omega
  let : Fact r.Prime := ⟨hr⟩
  have nonzero : (2:ZMod r) ≠ 0 := by
    have h : ¬r∣2 := fun z => by have := Nat.le_of_dvd (by decide : 0<2) z; omega
    change (↑(2:ℕ):ZMod r) ≠ 0
    exact fun z => h ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have ne11 : (-1:ZMod r)≠1 := by
    intro h
    apply nonzero
    linear_combination -h
  have neg := neg_one_of_divisor rdiv
  have odp : orderOf (2:ZMod r) ∣ 4*q^k := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 4*q^k=(2*q^k)*2 by ring,pow_mul,neg]
    norm_num)
  have no : ¬orderOf (2:ZMod r) ∣ 2*q^k := fun h => ne11 (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨j,hj,eq⟩ := full_two_part hq odp no
  have oj : 0<j := by
    by_contra! hj0
    have ej : j=0 := by omega
    have ofour : orderOf (2:ZMod r)=4 := by simpa [ej] using eq
    have fourth : (2:ZMod r)^4=1 := by rw [← ofour, pow_orderOf_eq_one]
    have h15 : r∣15 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      norm_num at fourth ⊢
      linear_combination fourth
    have d35 : r∣3*5 := h15
    rcases hr.dvd_mul.mp d35 with a|a <;>
      have := Nat.le_of_dvd (by decide) a <;> omega
  exact ⟨r,j,hr,rlarge,rmod,oj,hj,eq,eq ▸ ZMod.orderOf_dvd_card_sub_one nonzero,rx⟩


private theorem parity_pow {q : ℕ} (hq : q%3=2) (j : ℕ) :
    q^j%3=if j%2=0 then 1 else 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod,ih,hq]
    by_cases h : j%2=0
    · have : (j+1)%2≠0 := by omega
      simp [h,this]
    · have : (j+1)%2=0 := by omega
      simp [h,this]

/-- Every eligible prime in the interval admits a multiplier greater than one
without any hypothesis about the primality of 4*q^(2*i)+1. -/
theorem checked_multiplier_interval {q : ℕ} (hp : q.Prime) (lo : 20000 < q)
    (hmod : q%24=17) (hi : q ≤ 25000) :
    ∃ j t : ℕ, 0 < j ∧ j ≤ 146 ∧
      let m := 3*t+(if j%2=0 then 1 else 2)
      let r := 4*m*q^j+1
      1 < m ∧ r.Prime ∧ orderOf (2:ZMod r)=4*q^j := by
  obtain ⟨k,x,hx,hd,hk,hgcd⟩ := checked_data q hp lo hmod hi
  obtain ⟨r,j,hr,hr5,hr3,hj,hjk,ho,hdiv,hrx⟩ := extracted_prime hp (by omega) hx hd
  obtain ⟨m,hm⟩ := hdiv
  have hmr : r=4*m*q^j+1 := by
    have he : 4*q^j*m=4*m*q^j := by ring
    omega
  have hq3 : q%3=2 := by omega
  have hm3 : m%3=if j%2=0 then 1 else 2 := by
    rw [hmr,Nat.add_mod,Nat.mul_mod,parity_pow hq3 j,Nat.mul_mod] at hr3
    by_cases e : j%2=0 <;> simp only [e,if_true,if_false] at * <;> omega
  have ht : 1 < m := by
    by_contra! hsmall
    have hmpos : 0 < m := by
      by_contra! hm0
      have : m=0 := by omega
      simp [this] at hmr
      omega
    have hm1 : m=1 := by omega
    have hbase : r = 4*q^j+1 := by simpa [hm1] using hmr
    have h := Nat.dvd_gcd (show r ∣ 4*q^j+1 by rw [←hbase]) hrx
    rw [hgcd j hjk] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  refine ⟨j,m/3,hj,by omega,?_⟩
  rw [show 3*(m/3)+(if j%2=0 then 1 else 2)=m by omega]
  change 1 < m ∧ (4*m*q^j+1).Prime ∧ orderOf (2:ZMod (4*m*q^j+1))=4*q^j
  rw [←hmr]
  exact ⟨ht,hr,ho⟩

private theorem positive_multiplier {q k x : ℕ} (hp : q.Prime) (lo : 5000 < q)
    (hmod : q%24=17) (nobase : ∀ j : ℕ, 0<j → ¬ (4*q^(2*j)+1).Prime)
    (hx : x%3=2) (hd : x∣(2^(2*q^k)+1)/5) :
    ∃ j t : ℕ, 0 < j ∧
      let m := 3*t+(if j%2=0 then 1 else 2)
      let r := 4*m*q^j+1
      1 < m ∧ r.Prime ∧ orderOf (2:ZMod r)=4*q^j := by
  obtain ⟨r,j,hr,hr5,hr3,hj,_,ho,hdiv,_⟩ := extracted_prime hp (by omega) hx hd
  obtain ⟨m,hm⟩ := hdiv
  have hmr : r=4*m*q^j+1 := by
    have he : 4*q^j*m=4*m*q^j := by ring
    omega
  have hq3 : q%3=2 := by omega
  have hm3 : m%3=if j%2=0 then 1 else 2 := by
    rw [hmr,Nat.add_mod,Nat.mul_mod,parity_pow hq3 j,Nat.mul_mod] at hr3
    by_cases e : j%2=0 <;> simp only [e,if_true,if_false] at * <;> omega
  have ht : 1 < m := by
    by_contra! hsmall
    by_cases he : j%2=0
    · have one : m=1 := by rw [if_pos he] at hm3; omega
      have je : 2*(j/2)=j := by omega
      apply nobase (j/2) (by omega)
      rw [je]
      simpa [hmr,one] using hr
    · rw [if_neg he] at hm3
      omega
  refine ⟨j,m/3,hj,?_⟩
  rw [show 3*(m/3)+(if j%2=0 then 1 else 2)=m by omega]
  change 1 < m ∧ (4*m*q^j+1).Prime ∧ orderOf (2:ZMod (4*m*q^j+1))=4*q^j
  rw [←hmr]
  exact ⟨ht,hr,ho⟩

private theorem first_multiplier {q : ℕ} (hp : q.Prime) (lo : 25000 < q)
    (hd : 8*q+1 ∣ 2^(2*q)+1) :
    orderOf (2:ZMod (8*q+1))=4*q := by
  let r := 8*q+1
  have hr5 : 5 < r := by dsimp [r]; omega
  have hneq : (2:ZMod r) ≠ 0 := by
    change (↑(2:ℕ):ZMod r) ≠ 0
    intro hz
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    omega
  have hneg : (-1:ZMod r) ≠ 1 := by
    intro hn
    apply hneq
    linear_combination -hn
  have hv := neg_one_of_divisor (r:=r) hd
  have hpow : orderOf (2:ZMod r) ∣ 4*q^1 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 4*q^1=(2*q)*2 by ring,pow_mul,hv]; norm_num)
  have hn : ¬ orderOf (2:ZMod r) ∣ 2*q^1 := by
    simpa only [pow_one] using
      (show ¬orderOf (2:ZMod r) ∣ 2*q from fun h => hneg (hv.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)))
  obtain ⟨j,hj,ho⟩ := full_two_part hp hpow hn
  have hj1 : j=1 := by
    by_contra h
    have hj0 : j=0 := by omega
    have oh : orderOf (2:ZMod r)=4 := by simpa [hj0] using ho
    have h4 : (2:ZMod r)^4 = 1 := by rw [←oh, pow_orderOf_eq_one]
    have h15 : r ∣ 15 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      norm_num at h4 ⊢
      linear_combination h4
    have := Nat.le_of_dvd (by decide : 0<15) h15
    dsimp [r] at this
    omega
  simpa [hj1,r] using ho

/-- Composite first candidate: find a divisor witness at some level. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 25000 < q → q % 24 = 17 →
    (∀ j : ℕ, 0 < j → ¬ (4*q^(2*j)+1).Prime) → ¬ (8*q+1).Prime →
    ∃ k x : ℕ, x % 3 = 2 ∧ x ∣ (2^(2*q^k)+1)/5

/-- Prime first candidate which fails the first-level modular test. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 25000 < q → q % 24 = 17 →
    (∀ j : ℕ, 0 < j → ¬ (4*q^(2*j)+1).Prime) → (8*q+1).Prime →
    ¬ (8*q+1 ∣ 2^(2*q)+1) → ∃ k x : ℕ, x % 3 = 2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro hc hpfirst q hp lo hmod hunit
  by_cases hi : q ≤ 25000
  · obtain ⟨j,t,hj,_,rest⟩ := checked_multiplier_interval hp lo hmod hi
    exact ⟨j,t,hj,rest⟩
  have hlo : 25000 < q := by omega
  by_cases hr : (8*q+1).Prime
  · by_cases hd : 8*q+1 ∣ 2^(2*q)+1
    · refine ⟨1,0,by decide,?_⟩
      change 1 < 2 ∧ (4*2*q^1+1).Prime ∧ orderOf (2:ZMod (4*2*q^1+1))=4*q^1
      rw [pow_one]
      exact
        (show 1 < 2 ∧ (8*q+1).Prime ∧ orderOf (2:ZMod (8*q+1))=4*q from
          ⟨by decide,hr,first_multiplier hp hlo hd⟩)
    · obtain ⟨k,x,hx,hdvd⟩ := hpfirst q hp hlo hmod hunit hr hd
      exact positive_multiplier hp (by omega) hmod hunit hx hdvd
  · obtain ⟨k,x,hx,hdvd⟩ := hc q hp hlo hmod hunit hr
    exact positive_multiplier hp (by omega) hmod hunit hx hdvd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
