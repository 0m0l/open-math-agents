import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3
/-!
# Incomparable orders among simple prime divisors of unitary perfect numbers

Credit: @OortCloudd. This reduction continues PR 67518. The mod-3
counting argument follows @JamesonII2 in PR 80315.

A simple prime has exponent exactly one in n. If the multiplicative
orders of two at the simple odd primes form a divisibility chain,
the complete list is 6, 60 and 90. Both the number of orders in the
chain and all repeated prime factors are unrestricted.

The tail estimate holds for arbitrary finite sets of odd primes. On a
band [b²,4b²), the primes of order at most 5b divide a single Mersenne
number. All the larger orders are multiples of their minimum and their
primes occupy one residue class. Splitting the latter band at 2b² and
summing over b, 2b, 4b, ... gives a bound of 1613/(960b).

Below 4096 the table certifies the order at every odd prime and a lower
bound on the product of (p²+1)/(p(p+1)) along every divisibility chain.
An entry contains the order, its bound in millionths, the minimum
predecessor bound, and the primes of that order. The kernel checks the
modular powers and divisors before using the bound. The argument for
the squared prime bases is the one in PR 67518.

For v₂(n) ≥ 8 the simple primes outside any chain contribute more than
1/40 in the sum of 1/(p+1). In particular, two incomparable orders
occur at simple primes below 40(v₂(n)+1). At a prime-power odd part of
v₂(n) this also forces a small prime outside the binary seed and all
orders dividing the binary part of 2v₂(n). The two remaining questions
ask for uniform bounds on the simple prime dyadic bands.
-/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R2

private noncomputable abbrev ordTwo (p : ℕ) := orderOf (2 : ZMod p)
private abbrev chain (S : Finset ℕ) :=
  ∀p∈S, ∀q∈S, ordTwo p ∣ ordTwo q ∨ ordTwo q ∣ ordTwo p

private lemma chain_sub {S T : Finset ℕ} (h : chain S) (sub : T⊆S) : chain T :=
  fun _ m _ n => h _ (sub m) _ (sub n)

private lemma ord_facts {p : ℕ} (pr : p.Prime) (p2 : p≠2) :
    0 < ordTwo p ∧ ordTwo p ∣ p-1 ∧ ∀m, ordTwo p ∣ m → p ∣ 2^m-1 := by
  have : Fact p.Prime := ⟨pr⟩
  have nz : (2:ZMod p)≠0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have d := ZMod.orderOf_dvd_card_sub_one nz
  refine ⟨Nat.pos_of_dvd_of_pos d (Nat.sub_pos_of_lt pr.one_lt),d,?_⟩
  intro m hm
  have e := orderOf_dvd_iff_pow_eq_one.mp hm
  have c : (2^m:ℕ) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using e)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n:=m))).mp c.symm

private lemma low_count (S : Finset ℕ) (b : ℕ) (h : chain S)
    (data : ∀p∈S, p.Prime ∧ 4096 ≤ p ∧ ordTwo p ≤ 5*b) : 12*S.card ≤ 5*b := by
  classical
  by_cases ne : S.Nonempty
  · let m := (S.image ordTwo).max' (ne.image _)
    obtain ⟨q,qm,eq⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image ordTwo) (ne.image ordTwo))
    change ordTwo q=m at eq
    have pos : 0 < m := eq ▸ (ord_facts (data q qm).1 (by have := (data q qm).2.1; omega)).1
    have dvd (p) (pm : p∈S) : p ∣ 2^m-1 := by
      obtain ⟨pr,lb,_⟩ := data p pm
      apply (ord_facts pr (by omega)).2.2
      rcases h p pm q qm with d|d
      · exact eq ▸ d
      · have le := Nat.le_of_dvd (ord_facts pr (by omega)).1 d
        have rev : ordTwo p ≤ m := Finset.le_max' _ _ (Finset.mem_image_of_mem _ pm)
        rw [eq] at le
        rw [le_antisymm rev le]
    have div := Finset.prod_primes_dvd (2^m-1) (fun p pm => (data p pm).1.prime) dvd
    have pow : 2^(12*S.card) ≤ 2^m := calc
      _ = ∏_p∈S,4096 := by rw [pow_mul,Finset.prod_const]; norm_num
      _ ≤ ∏p∈S,p := Finset.prod_le_prod' fun p pm => (data p pm).2.1
      _ ≤ 2^m-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow pos.ne')) div
      _ ≤ _ := Nat.sub_le .. 
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow).trans (eq ▸ (data q qm).2.2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private lemma progression_count (S : Finset ℕ) {x d : ℕ} (_dx : 0 < d)
    (band : ∀p∈S,x ≤ p ∧ p < 2*x ∧ 1 ≤ p ∧ d ∣ p-1) : S.card ≤ x/d+1 := by
  classical
  by_cases ne : S.Nonempty
  · let z := S.min' ne
    have zm : z∈S := Finset.min'_mem _ _
    let code := fun p : ℕ => (p-z)/d
    have recov (p) (m : p∈S) : z+d*code p=p := by
      have low : z ≤ p := Finset.min'_le _ _ m
      obtain ⟨_,_,zp,zd⟩ := band z zm
      obtain ⟨_,_,pp,pd⟩ := band p m
      have dd : d ∣ p-z := by simpa only [show p-z=(p-1)-(z-1) by omega] using Nat.dvd_sub pd zd
      change z+d*((p-z)/d)=p
      rw [Nat.mul_div_cancel' dd]; omega
    apply Finset.card_le_card_of_injOn (t:=Finset.range (x/d+1)) code ?_ ?_ |>.trans (by simp)
    · intro p m
      have := band p m; have := band z zm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p-z ≤ x)))
    · intro p pm q qm eq
      rw [←recov p pm,←recov q qm,eq]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private lemma progression_mass (S : Finset ℕ) {x d : ℕ} (xp : 0 < x) (dp : 0 < d)
    (band : ∀p∈S,x ≤ p ∧ p < 2*x ∧ 1 ≤ p ∧ d ∣ p-1) :
    (∑p∈S,(1:ℚ)/p) ≤ 1/(d:ℚ)+1/x := by
  have cnt := progression_count S dp band
  have lim : S.card*d ≤ x+d := (Nat.mul_le_mul_right d cnt).trans (by
    simp only [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) d)
  have rational : (S.card:ℚ)*d ≤ x+d := by exact_mod_cast lim
  calc
    _ ≤ ∑_p∈S, (1:ℚ)/x := Finset.sum_le_sum fun p pm => one_div_le_one_div_of_le
      (by exact_mod_cast xp) (by exact_mod_cast (band p pm).1)
    _ = (S.card:ℚ)/x := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      have dx : (0:ℚ) < d := by exact_mod_cast dp
      have xx : (0:ℚ) < x := by exact_mod_cast xp
      field_simp
      nlinarith only [rational]

set_option maxHeartbeats 1200000 in
private lemma chain_band (S : Finset ℕ) {b : ℕ} (bl : 64 ≤ b) (h : chain S)
    (data : ∀p∈S,p.Prime ∧ b^2 ≤ p ∧ p < 4*b^2) :
    (∑p∈S,(1:ℚ)/p) ≤ (1613/1920)/(b:ℚ) := by
  classical
  let L := S.filter (fun p => ordTwo p ≤ 5*b)
  let U := S.filter (fun p => ¬ordTwo p ≤ 5*b)
  let f := fun p : ℕ => (1:ℚ)/p
  have split : (∑p∈L,f p)+(∑p∈U,f p)=∑p∈S,f p := Finset.sum_filter_add_sum_filter_not .. 
  have bp : 0 < b := by omega
  have br : (64:ℚ) ≤ b := by exact_mod_cast bl
  have bs : 4096 ≤ b^2 := (show 4096=64^2 by decide) ▸ Nat.pow_le_pow_left bl 2
  have cnt := low_count L b (chain_sub h (Finset.filter_subset ..)) (fun p m =>
    ⟨(data p (Finset.mem_filter.mp m).1).1,bs.trans (data p (Finset.mem_filter.mp m).1).2.1,(Finset.mem_filter.mp m).2⟩)
  have cr : 12*(L.card:ℚ) ≤ 5*b := by exact_mod_cast cnt
  have lo : (∑p∈L,f p) ≤ (5/12)/(b:ℚ) := calc
    _ ≤ ∑_p∈L,(1:ℚ)/(b:ℚ)^2 := Finset.sum_le_sum fun p pm => one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast (data p (Finset.mem_filter.mp pm).1).2.1)
    _ = (L.card:ℚ)/(b:ℚ)^2 := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      have pb : (0:ℚ) < b := by positivity
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right cr pb.le,cr]
  have hi : (∑p∈U,f p) ≤ (2/5+3/128)/(b:ℚ) := by
    by_cases ne : U.Nonempty
    · let d := (U.image ordTwo).min' (ne.image _)
      obtain ⟨v,vm,ve⟩ := Finset.mem_image.mp (Finset.min'_mem (U.image ordTwo) (ne.image ordTwo))
      change ordTwo v=d at ve
      have dlt : 5*b < d := ve ▸ Nat.lt_of_not_ge (Finset.mem_filter.mp vm).2
      have dp : 0 < d := by omega
      have prog (p) (m : p∈U) : d ∣ p-1 := by
        obtain ⟨sm,_⟩ := Finset.mem_filter.mp m
        have ofp := ord_facts (data p sm).1 (by have := bs.trans (data p sm).2.1; omega)
        apply Dvd.dvd.trans _ ofp.2.1
        rcases h v (Finset.mem_filter.mp vm).1 p sm with a|a
        · exact ve ▸ a
        · have vp := (ord_facts (data v (Finset.mem_filter.mp vm).1).1 (by have := bs.trans (data v (Finset.mem_filter.mp vm).1).2.1; omega)).1
          have ab := Nat.le_of_dvd vp a
          have ba := Finset.min'_le (U.image ordTwo) _ (Finset.mem_image_of_mem _ m)
          change d ≤ ordTwo p at ba
          rw [ve] at ab
          rw [le_antisymm ab ba]
      let A := U.filter (fun p => p < 2*b^2)
      let B := U.filter (fun p => ¬p < 2*b^2)
      have ca := progression_mass A (pow_pos bp 2) dp (fun p m => by
        obtain ⟨um,small⟩ := Finset.mem_filter.mp m
        obtain ⟨pr,low,_⟩ := data p (Finset.mem_filter.mp um).1
        exact ⟨low,small,pr.pos,prog p um⟩)
      have cb := progression_mass B (by positivity : 0 < 2*b^2) dp (fun p m => by
        obtain ⟨um,small⟩ := Finset.mem_filter.mp m
        obtain ⟨pr,_,up⟩ := data p (Finset.mem_filter.mp um).1
        exact ⟨by omega,by omega,pr.pos,prog p um⟩)
      have dvd : (1:ℚ)/d ≤ 1/(5*(b:ℚ)) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast dlt.le)
      have ca' : (∑p∈A,f p) ≤ 1/(d:ℚ)+1/(b:ℚ)^2 := by simpa only [Nat.cast_pow] using ca
      have cb' : (∑p∈B,f p) ≤ 1/(d:ℚ)+1/(2*(b:ℚ)^2) := by simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using cb
      have bd := add_le_add ca' cb'
      change (∑p∈A,f p)+(∑p∈B,f p) ≤ _ at bd
      rw [show (∑p∈A,f p)+(∑p∈B,f p)=∑p∈U,f p from Finset.sum_filter_add_sum_filter_not ..] at bd
      apply bd.trans
      calc
        _ ≤ (1/(5*(b:ℚ))+1/(b:ℚ)^2)+(1/(5*(b:ℚ))+1/(2*(b:ℚ)^2))  := by linarith only [dvd]
        _ ≤ _ := by
          have pb : (0:ℚ) < b := by positivity
          field_simp
          nlinarith only [mul_le_mul_of_nonneg_right br pb.le,br]
    · simp only [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]; positivity
  change (∑p∈S,f p) ≤ _
  rw [←split]
  exact (add_le_add lo hi).trans_eq (by ring)

private lemma chain_tail_aux (k : ℕ) : ∀ (S : Finset ℕ) (b : ℕ), 64 ≤ b → chain S →
    (∀p∈S,p.Prime ∧ b^2 ≤ p ∧ p < (2^k*b)^2) →
    (∑p∈S,(1:ℚ)/p) ≤ (1613/960)/(b:ℚ) := by
  classical
  induction k with
  | zero =>
    intro S b bl h data
    have em : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p m => by
      have lim := data p m; simp only [pow_zero,one_mul] at lim; omega)
    simp only [em,Finset.sum_empty]; positivity
  | succ k ih =>
    intro S b bl h data
    let A := S.filter (fun p => p < 4*b^2)
    let B := S.filter (fun p => ¬p < 4*b^2)
    have a := chain_band A bl (chain_sub h (Finset.filter_subset ..)) (fun p m =>
      ⟨(data p (Finset.mem_filter.mp m).1).1,(data p (Finset.mem_filter.mp m).1).2.1,(Finset.mem_filter.mp m).2⟩)
    have bnd := ih B (2*b) (by omega) (chain_sub h (Finset.filter_subset ..)) (fun p m => by
      obtain ⟨sm,miss⟩ := Finset.mem_filter.mp m
      obtain ⟨pr,_,up⟩ := data p sm
      exact ⟨pr,by rw [mul_pow]; norm_num; omega,by simpa [pow_succ,mul_assoc] using up⟩)
    rw [←Finset.sum_filter_add_sum_filter_not S (fun p => p < 4*b^2) (fun p => (1:ℚ)/p)]
    exact (add_le_add a bnd).trans_eq (by push_cast; ring)

theorem reciprocal_tail_of_order_chain (S : Finset ℕ) (b : ℕ) (bl : 64 ≤ b)
    (primes : ∀p∈S,p.Prime ∧ b^2 ≤ p)
    (nested : ∀p∈S,∀q∈S,orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) :
    (∑p∈S,(1:ℚ)/p) ≤ (1613/960)/(b:ℚ) := by
  apply chain_tail_aux (S.sup id+1) S b bl nested
  intro p m
  have h := Finset.le_sup (f:=id) m
  change p ≤ S.sup id at h
  have v := Nat.lt_two_pow_self (n:=S.sup id+1)
  have bp : 0 < b := by omega
  have w := Nat.le_mul_of_pos_right (2^(S.sup id+1)) bp
  have z := Nat.le_self_pow (by decide : 2≠0) (2^(S.sup id+1)*b)
  exact ⟨(primes p m).1,(primes p m).2,by omega⟩

private def entryBlock0 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<8 then (if i<4 then (if i<2 then (if i<1 then (2,833333,1000000,[3]) else (3,892857,1000000,[7])) else (if i<3 then (4,722221,833333,[5]) else (5,969758,1000000,[31]))) else (if i<6 then (if i<5 then (7,992249,1000000,[127]) else (8,684457,722221,[17])) else (if i<7 then (9,880956,892857,[73]) else (10,770201,833333,[11])))) else (if i<12 then (if i<10 then (if i<9 then (11,949596,1000000,[23,89]) else (12,674602,722221,[13])) else (if i<11 then (14,814834,833333,[43]) else (15,887021,892857,[151]))) else (if i<14 then (if i<13 then (16,681814,684457,[257]) else (18,793859,833333,[19])) else (if i<15 then (20,705444,722221,[41]) else (21,890223,892857,[337])))))
private def entryBlock1 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<24 then (if i<20 then (if i<18 then (if i<17 then (22,832116,833333,[683]) else (23,979609,1000000,[47])) else (if i<19 then (24,671825,674602,[241]) else (25,967612,969758,[601,1801]))) else (if i<22 then (if i<21 then (26,833028,833333,[2731]) else (28,692899,722221,[29,113])) else (if i<23 then (29,994367,1000000,[233,1103,2089]) else (30,767888,770201,[331])))) else (if i<28 then (if i<26 then (if i<25 then (35,956478,969758,[71]) else (36,651408,674602,[37,109])) else (if i<27 then (37,995555,1000000,[223]) else (39,881837,892857,[79]))) else (if i<30 then (if i<29 then (43,997690,1000000,[431]) else (44,720070,722221,[397,2113])) else (if i<31 then (45,879564,880956,[631]) else (47,999575,1000000,[2351])))))
private def entryBlock2 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<40 then (if i<36 then (if i<34 then (if i<33 then (48,664055,671825,[97,673]) else (50,766967,770201,[251,4051])) else (if i<35 then (51,883942,892857,[103,2143]) else (52,704203,722221,[53,157,1613]))) else (if i<38 then (if i<37 then (55,948223,949596,[881,3191]) else (58,819679,833333,[59])) else (if i<39 then (60,663397,674602,[61,1321]) else (64,680753,681814,[641])))) else (if i<44 then (if i<42 then (if i<41 then (66,820061,832116,[67]) else (68,716274,722221,[137,953])) else (if i<43 then (70,767479,770201,[281]) else (72,649910,651408,[433]))) else (if i<46 then (if i<45 then (73,997732,1000000,[439]) else (74,832864,833333,[1777])) else (if i<47 then (76,717527,722221,[229,457]) else (79,999628,1000000,[2687])))))
private def entryBlock3 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<56 then (if i<52 then (if i<50 then (if i<49 then (81,880616,880956,[2593]) else (82,823531,833333,[83])) else (if i<51 then (83,994083,1000000,[167]) else (84,674130,674602,[1429]))) else (if i<54 then (if i<53 then (88,682528,684457,[353]) else (91,991162,992249,[911])) else (if i<55 then (92,718490,722221,[277,1013,1657]) else (94,830409,833333,[283])))) else (if i<60 then (if i<58 then (if i<57 then (95,964733,969758,[191]) else (96,660649,664055,[193])) else (if i<59 then (99,876573,880956,[199]) else (100,698596,705444,[101]))) else (if i<62 then (if i<61 then (102,830345,833333,[307,2857]) else (106,825689,833333,[107])) else (if i<63 then (110,769941,770201,[2971]) else (113,999705,1000000,[3391])))))
private def entryBlock4 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<72 then (if i<68 then (if i<66 then (if i<65 then (114,831878,833333,[571]) else (117,880017,880956,[937])) else (if i<67 then (118,833039,833333,[2833]) else (119,988131,992249,[239]))) else (if i<70 then (if i<69 then (121,948293,949596,[727]) else (130,764410,770201,[131])) else (if i<71 then (131,996226,1000000,[263]) else (135,876342,879564,[271])))) else (if i<76 then (if i<74 then (if i<73 then (138,827423,833333,[139]) else (144,648787,649910,[577])) else (if i<75 then (146,832858,833333,[1753]) else (148,716232,722221,[149,593]))) else (if i<78 then (if i<77 then (152,683895,684457,[1217]) else (153,879999,880956,[919])) else (if i<79 then (154,813517,814834,[617]) else (155,966659,969758,[311])))))
private def entryBlock5 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<88 then (if i<84 then (if i<82 then (if i<81 then (156,671707,674602,[313,1249,3121]) else (161,978850,979609,[1289])) else (if i<83 then (162,789048,793859,[163]) else (166,830643,833333,[499,1163,2657]))) else (if i<86 then (if i<85 then (168,671625,671825,[3361]) else (169,999753,1000000,[4057])) else (if i<87 then (172,718094,722221,[173]) else (178,828729,833333,[179])))) else (if i<92 then (if i<90 then (if i<89 then (179,996535,1000000,[359,1433]) else (180,647848,651408,[181])) else (if i<91 then (183,890437,892857,[367]) else (188,722029,722221,[3761]))) else (if i<94 then (if i<93 then (190,769863,770201,[2281]) else (191,997402,1000000,[383])) else (if i<95 then (194,831941,833333,[971,1553]) else (196,689417,692899,[197])))))
private def entryBlock6 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<104 then (if i<100 then (if i<98 then (if i<97 then (200,682758,684457,[401]) else (201,892302,892857,[1609])) else (if i<99 then (204,672740,674602,[409,3061]) else (210,763875,767479,[211]))) else (if i<102 then (if i<101 then (214,832041,833333,[643]) else (215,969195,969758,[1721])) else (if i<103 then (219,892630,892857,[3943]) else (221,999247,1000000,[1327])))) else (if i<108 then (if i<106 then (if i<105 then (222,832614,832864,[3331]) else (224,680049,681814,[449,2689])) else (if i<107 then (226,829694,833333,[227]) else (230,769089,770201,[691]))) else (if i<110 then (if i<109 then (231,888308,890223,[463]) else (233,999286,1000000,[1399])) else (if i<111 then (236,721406,722221,[1181,3541]) else (237,892230,892857,[1423])))))
private def entryBlock7 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<120 then (if i<116 then (if i<114 then (if i<113 then (239,997399,1000000,[479,1913]) else (243,878815,880616,[487])) else (if i<115 then (244,720816,722221,[733,1709]) else (245,955828,956478,[1471]))) else (if i<118 then (if i<117 then (246,822419,823531,[739]) else (251,998019,1000000,[503])) else (if i<119 then (258,832527,833333,[1033]) else (260,702856,704203,[521])))) else (if i<124 then (if i<122 then (if i<121 then (262,832540,833333,[1049]) else (268,719556,722221,[269])) else (if i<123 then (270,766943,767888,[811]) else (274,832574,833333,[1097]))) else (if i<126 then (if i<125 then (284,720956,722221,[569]) else (286,831700,832116,[2003])) else (if i<127 then (288,648225,648787,[1153]) else (292,719772,722221,[293])))))
private def entryBlock8 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<136 then (if i<132 then (if i<130 then (if i<129 then (298,832635,833333,[1193]) else (299,977979,979609,[599])) else (if i<131 then (300,662845,663397,[1201]) else (303,891390,892857,[607]))) else (if i<134 then (if i<133 then (305,968832,969758,[1831,2441]) else (316,719957,722221,[317])) else (if i<135 then (323,998459,1000000,[647]) else (332,721498,722221,[997])))) else (if i<140 then (if i<138 then (if i<137 then (333,880515,880956,[1999]) else (336,663726,664055,[2017])) else (if i<139 then (340,704754,705444,[1021]) else (346,830945,833333,[347]))) else (if i<142 then (if i<141 then (348,672680,674602,[349]) else (350,766238,766967,[1051])) else (if i<143 then (356,721546,722221,[1069]) else (359,998613,1000000,[719])))))
private def entryBlock9 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<152 then (if i<148 then (if i<146 then (if i<145 then (362,832873,833333,[1811]) else (364,692266,692899,[1093])) else (if i<147 then (370,769681,770201,[1481]) else (371,990583,992249,[743,2969]))) else (if i<150 then (if i<149 then (372,672803,674602,[373]) else (375,885843,887021,[751])) else (if i<151 then (378,791775,793859,[379]) else (380,704519,705444,[761])))) else (if i<156 then (if i<154 then (if i<153 then (381,892466,892857,[2287]) else (384,659792,660649,[769])) else (if i<155 then (388,720188,722221,[389,3881]) else (397,999580,1000000,[2383]))) else (if i<158 then (if i<157 then (400,681388,681814,[1601]) else (402,832919,833333,[2011])) else (if i<159 then (404,721330,722221,[809]) else (407,949304,949596,[3257])))))
private def entryBlock10 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<168 then (if i<164 then (if i<162 then (if i<161 then (411,891774,892857,[823]) else (418,830139,832116,[419])) else (if i<163 then (419,998810,1000000,[839]) else (420,661828,663397,[421]))) else (if i<166 then (if i<165 then (428,721380,722221,[857]) else (431,998554,1000000,[863,3449])) else (if i<167 then (442,831156,833028,[443]) else (443,998875,1000000,[887])))) else (if i<172 then (if i<170 then (if i<169 then (444,674385,674602,[3109]) else (445,969395,969758,[2671])) else (if i<171 then (460,703920,705444,[461]) else (461,999638,1000000,[2767]))) else (if i<174 then (if i<173 then (464,681081,681814,[929]) else (465,886703,887021,[2791])) else (if i<175 then (466,831556,833333,[467]) else (472,684095,684457,[1889])))))
private def entryBlock11 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<184 then (if i<180 then (if i<178 then (if i<177 then (476,692608,692899,[2381]) else (482,832987,833333,[2411])) else (if i<179 then (483,889304,890223,[967]) else (484,719857,720070,[3389]))) else (if i<182 then (if i<181 then (486,788507,789048,[1459]) else (488,683757,684457,[977])) else (if i<183 then (490,765922,767479,[491]) else (491,998984,1000000,[983])))) else (if i<188 then (if i<186 then (if i<185 then (492,674373,674602,[2953]) else (495,875690,876573,[991])) else (if i<187 then (504,649267,649910,[1009]) else (506,831910,832116,[4049]))) else (if i<190 then (if i<189 then (508,720807,722221,[509]) else (515,968819,969758,[1031])) else (if i<191 then (519,891999,892857,[1039]) else (522,792346,793859,[523])))))
private def entryBlock12 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<200 then (if i<196 then (if i<194 then (if i<193 then (526,832805,833333,[1579]) else (531,880128,880956,[1063])) else (if i<195 then (532,692140,692899,[1597,2129]) else (534,828507,828729,[3739]))) else (if i<198 then (if i<197 then (540,646654,647848,[541]) else (542,832821,833333,[1627])) else (if i<199 then (543,892037,892857,[1087]) else (545,969461,969758,[3271])))) else (if i<204 then (if i<202 then (if i<201 then (546,813349,814834,[547]) else (556,720929,722221,[557])) else (if i<203 then (557,999701,1000000,[3343]) else (562,831858,833333,[563]))) else (if i<206 then (if i<205 then (564,674005,674602,[1129]) else (566,832843,833333,[1699])) else (if i<207 then (568,684156,684457,[2273]) else (574,814361,814834,[1723])))))
private def entryBlock13 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<216 then (if i<212 then (if i<210 then (if i<209 then (575,966772,967612,[1151]) else (576,648037,648225,[3457])) else (if i<211 then (577,999711,1000000,[3463]) else (586,831918,833333,[587]))) else (if i<214 then (if i<213 then (596,721817,722221,[1789]) else (598,832680,833028,[2393])) else (if i<215 then (601,999722,1000000,[3607]) else (605,947961,948223,[3631])))) else (if i<220 then (if i<218 then (if i<217 then (611,998759,999575,[1223]) else (612,650348,651408,[613])) else (if i<219 then (615,886301,887021,[1231]) else (618,831654,833333,[619,2473]))) else (if i<222 then (if i<221 then (637,990902,991162,[3823]) else (639,880268,880956,[1279])) else (if i<223 then (644,692326,692899,[1933,3221]) else (648,649242,649910,[1297,3889])))))
private def entryBlock14 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<232 then (if i<228 then (if i<226 then (if i<225 then (650,764175,764410,[3251]) else (651,889540,890223,[1303])) else (if i<227 then (652,721118,722221,[653]) else (658,813601,814834,[659]))) else (if i<230 then (if i<229 then (659,999242,1000000,[1319]) else (660,662195,663397,[661,3301])) else (if i<231 then (676,703165,704203,[677]) else (680,683954,684457,[1361])))) else (if i<236 then (if i<234 then (if i<233 then (683,999269,1000000,[1367]) else (700,691913,692899,[701])) else (if i<235 then (704,680270,680753,[1409]) else (708,673653,674602,[709]))) else (if i<238 then (if i<237 then (719,999306,1000000,[1439]) else (723,892240,892857,[1447])) else (if i<239 then (726,819684,820061,[2179]) else (734,832955,833333,[2203])))))
private def entryBlock15 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<248 then (if i<244 then (if i<242 then (if i<241 then (743,999328,1000000,[1487]) else (744,671374,671825,[1489])) else (if i<243 then (750,766626,766967,[2251]) else (755,969117,969758,[1511]))) else (if i<246 then (if i<245 then (756,650549,651408,[757]) else (762,833059,833333,[3049])) else (if i<247 then (764,722032,722221,[3821]) else (771,892279,892857,[1543])))) else (if i<252 then (if i<250 then (if i<249 then (772,721055,722221,[773,3089]) else (779,999359,1000000,[1559])) else (if i<251 then (780,663113,663397,[2341]) else (782,832978,833333,[2347]))) else (if i<254 then (if i<253 then (783,880394,880956,[1567]) else (784,681596,681814,[3137])) else (if i<255 then (786,831484,832540,[787]) else (791,991622,992249,[1583])))))
private def entryBlock16 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<264 then (if i<260 then (if i<258 then (if i<257 then (796,721317,722221,[797]) else (803,949005,949596,[1607])) else (if i<259 then (804,674392,674602,[3217]) else (820,704586,705444,[821]))) else (if i<262 then (if i<261 then (826,813851,814834,[827]) else (828,650427,651408,[829,3313])) else (if i<263 then (831,892320,892857,[1663]) else (848,681412,681814,[1697])))) else (if i<268 then (if i<266 then (if i<265 then (852,673812,674602,[853]) else (858,819108,820061,[859])) else (if i<267 then (876,673834,674602,[877]) else (879,892349,892857,[1759]))) else (if i<270 then (if i<269 then (882,792737,793859,[883,3529]) else (891,876081,876573,[1783])) else (if i<271 then (906,832416,833333,[907]) else (911,999452,1000000,[1823])))))
private def entryBlock17 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<280 then (if i<276 then (if i<274 then (if i<273 then (916,721958,722221,[2749]) else (918,793642,793859,[3673])) else (if i<275 then (923,999459,1000000,[1847]) else (935,947716,948223,[1871]))) else (if i<278 then (if i<277 then (936,649563,649910,[1873]) else (939,892382,892857,[1879])) else (if i<279 then (940,704695,705444,[941]) else (946,831239,832116,[947])))) else (if i<284 then (if i<282 then (if i<281 then (958,833115,833333,[3833]) else (972,651184,651408,[2917])) else (if i<283 then (975,881385,881837,[1951]) else (996,674263,674602,[1993]))) else (if i<286 then (if i<285 then (1000,682587,682758,[4001]) else (1018,832516,833333,[1019])) else (if i<287 then (1019,999510,1000000,[2039]) else (1031,999515,1000000,[2063])))))
private def entryBlock18 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<296 then (if i<292 then (if i<290 then (if i<289 then (1040,681486,681814,[2081]) else (1043,991774,992249,[2087])) else (if i<291 then (1054,833069,833333,[3163]) else (1055,969299,969758,[2111]))) else (if i<294 then (if i<293 then (1060,704558,705444,[1061,3181]) else (1068,674286,674602,[2137])) else (if i<295 then (1076,721662,722221,[2153,3229]) else (1080,646355,646654,[2161])))) else (if i<300 then (if i<298 then (if i<297 then (1086,832617,832873,[3259]) else (1090,769496,770201,[1091])) else (if i<299 then (1103,999547,1000000,[2207]) else (1108,721570,722221,[1109]))) else (if i<302 then (if i<301 then (1116,650825,651408,[1117]) else (1119,892458,892857,[2239])) else (if i<303 then (1122,819332,820061,[1123]) else (1124,722007,722221,[3373])))))
private def entryBlock19 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<312 then (if i<308 then (if i<306 then (if i<305 then (1148,692597,692899,[2297]) else (1155,886637,887021,[2311])) else (if i<307 then (1170,763758,764410,[1171]) else (1186,832632,833333,[1187]))) else (if i<310 then (if i<309 then (1188,651134,651408,[2377]) else (1199,949200,949596,[2399])) else (if i<311 then (1208,684174,684457,[2417]) else (1211,991839,992249,[2423])))) else (if i<316 then (if i<314 then (if i<313 then (1212,674046,674602,[1213]) else (1223,999591,1000000,[2447])) else (if i<315 then (1228,721634,722221,[1229]) else (1236,674057,674602,[1237]))) else (if i<318 then (if i<317 then (1251,880604,880956,[2503]) else (1258,832203,832864,[1259])) else (if i<319 then (1260,647591,647848,[2521]) else (1271,999607,1000000,[2543])))))
private def entryBlock20 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<328 then (if i<324 then (if i<322 then (if i<321 then (1275,883595,883942,[2551]) else (1276,719507,720070,[1277])) else (if i<323 then (1282,832684,833333,[1283]) else (1290,767294,767888,[1291]))) else (if i<326 then (if i<325 then (1295,956109,956478,[2591]) else (1300,698059,698596,[1301])) else (if i<327 then (1304,684194,684457,[2609]) else (1306,832696,833333,[1307])))) else (if i<332 then (if i<330 then (if i<329 then (1308,674344,674602,[2617]) else (1316,692636,692899,[2633])) else (if i<331 then (1323,880623,880956,[2647]) else (1331,947937,948293,[2663]))) else (if i<334 then (if i<333 then (1342,831909,832116,[4027]) else (1355,969400,969758,[2711])) else (if i<335 then (1356,674353,674602,[2713]) else (1359,880632,880956,[2719])))))
private def entryBlock21 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<344 then (if i<340 then (if i<338 then (if i<337 then (1364,719806,720070,[2729]) else (1372,688915,689417,[1373])) else (if i<339 then (1376,681566,681814,[2753]) else (1380,662917,663397,[1381]))) else (if i<342 then (if i<341 then (1388,721961,722221,[2777]) else (1400,682514,682758,[2801])) else (if i<343 then (1426,832749,833333,[1427]) else (1439,999652,1000000,[2879])))) else (if i<348 then (if i<346 then (if i<345 then (1443,881531,881837,[2887]) else (1448,684220,684457,[2897])) else (if i<347 then (1450,766439,766967,[1451]) else (1451,999655,1000000,[2903]))) else (if i<350 then (if i<349 then (1452,674138,674602,[1453]) else (1463,949271,949596,[2927])) else (if i<351 then (1482,831317,831878,[1483]) else (1492,721737,722221,[1493])))))
private def entryBlock22 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<360 then (if i<356 then (if i<354 then (if i<353 then (1498,814291,814834,[1499]) else (1499,999666,1000000,[2999])) else (if i<355 then (1500,662624,662845,[3001]) else (1511,999669,1000000,[3023]))) else (if i<358 then (if i<357 then (1520,681589,681814,[3041]) else (1522,832786,833333,[1523])) else (if i<359 then (1530,767387,767888,[1531]) else (1539,880330,880616,[3079])))) else (if i<364 then (if i<362 then (if i<361 then (1548,650988,651408,[1549]) else (1559,999679,1000000,[3119])) else (if i<363 then (1570,769711,770201,[1571]) else (1583,999684,1000000,[3167]))) else (if i<366 then (if i<365 then (1584,648582,648787,[3169]) else (1604,721996,722221,[3209])) else (if i<367 then (1618,832818,833333,[1619]) else (1620,646255,646654,[1621])))))
private def entryBlock23 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<376 then (if i<372 then (if i<370 then (if i<369 then (1636,721780,722221,[1637]) else (1659,889954,890223,[3319])) else (if i<371 then (1664,680548,680753,[3329]) else (1666,814345,814834,[1667]))) else (if i<374 then (if i<373 then (1668,674198,674602,[1669]) else (1679,979317,979609,[3359])) else (if i<375 then (1692,651023,651408,[1693]) else (1703,995933,996226,[3407])))) else (if i<380 then (if i<378 then (if i<377 then (1716,671511,671707,[3433]) else (1732,721804,722221,[1733])) else (if i<379 then (1740,663016,663397,[1741]) else (1746,793405,793859,[1747]))) else (if i<382 then (if i<381 then (1755,876092,876342,[3511]) else (1763,997407,997690,[3527])) else (if i<383 then (1779,892606,892857,[3559]) else (1786,829944,830409,[1787])))))
private def entryBlock24 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<392 then (if i<388 then (if i<386 then (if i<385 then (1791,880710,880956,[3583]) else (1796,722020,722221,[3593])) else (if i<387 then (1808,681625,681814,[3617]) else (1811,999724,1000000,[3623]))) else (if i<390 then (if i<389 then (1835,969493,969758,[3671]) else (1848,671443,671625,[3697])) else (if i<391 then (1859,949340,949596,[3719]) else (1860,663040,663397,[1861])))) else (if i<396 then (if i<394 then (if i<393 then (1863,880379,880616,[3727]) else (1866,832887,833333,[1867])) else (if i<395 then (1876,692530,692899,[1877]) else (1883,991985,992249,[3767]))) else (if i<398 then (if i<397 then (1884,674423,674602,[3769]) else (1896,671647,671825,[3793])) else (if i<399 then (1900,698228,698596,[1901]) else (1906,832896,833333,[1907])))))
private def entryBlock25 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<408 then (if i<404 then (if i<402 then (if i<401 then (1923,892625,892857,[3847]) else (1930,769802,770201,[1931])) else (if i<403 then (1931,999741,1000000,[3863]) else (1948,721850,722221,[1949]))) else (if i<406 then (if i<405 then (1955,969510,969758,[3911]) else (1959,892629,892857,[3919])) else (if i<407 then (1964,722037,722221,[3929]) else (1972,715911,716274,[1973])))) else (if i<412 then (if i<410 then (if i<409 then (1978,832912,833333,[1979]) else (1983,892632,892857,[3967])) else (if i<411 then (1986,832914,833333,[1987]) else (1996,721859,722221,[1997]))) else (if i<414 then (if i<413 then (2003,999750,1000000,[4007]) else (2026,832922,833333,[2027])) else (if i<415 then (2028,671376,671707,[2029]) else (2036,722043,722221,[4073])))))
private def entryBlock26 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<424 then (if i<420 then (if i<418 then (if i<417 then (2039,999754,1000000,[4079]) else (2052,651091,651408,[2053])) else (if i<419 then (2068,719722,720070,[2069]) else (2082,832933,833333,[2083]))) else (if i<422 then (if i<421 then (2098,832936,833333,[2099]) else (2130,767527,767888,[2131])) else (if i<423 then (2140,705114,705444,[2141]) else (2212,692586,692899,[2213])))) else (if i<428 then (if i<426 then (if i<425 then (2220,663098,663397,[2221]) else (2236,703888,704203,[2237])) else (if i<427 then (2242,832667,833039,[2243]) else (2266,831749,832116,[2267]))) else (if i<430 then (if i<429 then (2268,650262,650549,[2269]) else (2292,674308,674602,[2293])) else (if i<431 then (2308,721908,722221,[2309]) else (2332,719761,720070,[2333])))))
private def entryBlock27 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<440 then (if i<436 then (if i<434 then (if i<433 then (2338,814485,814834,[2339]) else (2356,717222,717527,[2357])) else (if i<435 then (2370,767564,767888,[2371]) else (2388,674319,674602,[2389]))) else (if i<438 then (if i<437 then (2436,672404,672680,[2437]) else (2458,832994,833333,[2459])) else (if i<439 then (2466,793537,793859,[2467]) else (2476,721929,722221,[2477])))) else (if i<444 then (if i<442 then (if i<441 then (2530,768785,769089,[2531]) else (2538,793546,793859,[2539])) else (if i<443 then (2548,689146,689417,[2549]) else (2556,651153,651408,[2557]))) else (if i<446 then (if i<445 then (2578,833010,833333,[2579]) else (2620,705175,705444,[2621])) else (if i<447 then (2658,833019,833333,[2659]) else (2676,674350,674602,[2677])))))
private def entryBlock28 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<456 then (if i<452 then (if i<450 then (if i<449 then (2682,793563,793859,[2683]) else (2692,721953,722221,[2693])) else (if i<451 then (2698,833024,833333,[2699]) else (2706,819758,820061,[2707]))) else (if i<454 then (if i<453 then (2740,705186,705444,[2741]) else (2788,716017,716274,[2789])) else (if i<455 then (2796,674360,674602,[2797]) else (2802,833035,833333,[2803])))) else (if i<460 then (if i<458 then (if i<457 then (2818,833037,833333,[2819]) else (2836,721966,722221,[2837])) else (if i<459 then (2842,814547,814834,[2843]) else (2850,766698,766967,[2851]))) else (if i<462 then (if i<461 then (2860,702610,702856,[2861]) else (2908,721972,722221,[2909])) else (if i<463 then (2938,829411,829694,[2939]) else (2956,721976,722221,[2957])))))
private def entryBlock29 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<472 then (if i<468 then (if i<466 then (if i<465 then (2962,833051,833333,[2963]) else (3010,767224,767479,[3011])) else (if i<467 then (3018,833057,833333,[3019]) else (3036,674380,674602,[3037]))) else (if i<470 then (if i<469 then (3066,814568,814834,[3067]) else (3082,833062,833333,[3083])) else (if i<471 then (3186,793610,793859,[3187]) else (3202,833072,833333,[3203])))) else (if i<476 then (if i<474 then (if i<473 then (3252,674394,674602,[3253]) else (3298,831688,831941,[3299])) else (if i<475 then (3306,819431,819679,[3307]) else (3322,831865,832116,[3323]))) else (if i<478 then (if i<477 then (3346,814590,814834,[3347]) else (3370,769972,770201,[3371])) else (if i<479 then (3412,722009,722221,[3413]) else (3460,705240,705444,[3461])))))
private def entryBlock30 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<488 then (if i<484 then (if i<482 then (if i<481 then (3466,833092,833333,[3467]) else (3468,672546,672740,[3469])) else (if i<483 then (3490,769980,770201,[3491]) else (3498,819826,820061,[3499]))) else (if i<486 then (if i<485 then (3516,674410,674602,[3517]) else (3532,722016,722221,[3533])) else (if i<487 then (3538,819447,819679,[3539]) else (3546,793635,793859,[3547])))) else (if i<492 then (if i<490 then (if i<489 then (3556,692704,692899,[3557]) else (3570,763661,763875,[3571])) else (if i<491 then (3580,705247,705444,[3581]) else (3612,673943,674130,[3613]))) else (if i<494 then (if i<493 then (3636,651228,651408,[3637]) else (3642,833104,833333,[3643])) else (if i<495 then (3658,832811,833039,[3659]) else (3676,722024,722221,[3677])))))
private def entryBlock31 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<504 then (if i<500 then (if i<498 then (if i<497 then (3690,767680,767888,[3691]) else (3700,698407,698596,[3701])) else (if i<499 then (3708,651232,651408,[3709]) else (3732,674421,674602,[3733]))) else (if i<502 then (if i<501 then (3778,833112,833333,[3779]) else (3796,704017,704203,[3797])) else (if i<503 then (3802,833113,833333,[3803]) else (3850,766039,766238,[3851])))) else (if i<508 then (if i<506 then (if i<505 then (3852,651239,651408,[3853]) else (3876,672566,672740,[3877])) else (if i<507 then (3906,793655,793859,[3907]) else (3916,719886,720070,[3917]))) else (if i<510 then (if i<509 then (3922,825478,825689,[3923]) else (3930,767692,767888,[3931])) else (if i<511 then (3946,833121,833333,[3947]) else (3988,722040,722221,[3989])))))
private def entryBlock32 (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<515 then (if i<513 then (4002,819474,819679,[4003]) else (if i<514 then (4012,716095,716274,[4013]) else (4018,814158,814361,[4019]))) else (if i<516 then (4020,663232,663397,[4021]) else (if i<517 then (4090,770012,770201,[4091]) else (4092,672638,672803,[4093]))))
private def entry (i : ℕ) : ℕ × ℕ × ℕ × List ℕ := (if i<256 then (if i<128 then (if i<64 then (if i<32 then (if i<16 then entryBlock0 i else entryBlock1 i) else (if i<48 then entryBlock2 i else entryBlock3 i)) else (if i<96 then (if i<80 then entryBlock4 i else entryBlock5 i) else (if i<112 then entryBlock6 i else entryBlock7 i))) else (if i<192 then (if i<160 then (if i<144 then entryBlock8 i else entryBlock9 i) else (if i<176 then entryBlock10 i else entryBlock11 i)) else (if i<224 then (if i<208 then entryBlock12 i else entryBlock13 i) else (if i<240 then entryBlock14 i else entryBlock15 i)))) else (if i<384 then (if i<320 then (if i<288 then (if i<272 then entryBlock16 i else entryBlock17 i) else (if i<304 then entryBlock18 i else entryBlock19 i)) else (if i<352 then (if i<336 then entryBlock20 i else entryBlock21 i) else (if i<368 then entryBlock22 i else entryBlock23 i))) else (if i<448 then (if i<416 then (if i<400 then entryBlock24 i else entryBlock25 i) else (if i<432 then entryBlock26 i else entryBlock27 i)) else (if i<480 then (if i<464 then entryBlock28 i else entryBlock29 i) else (if i<496 then entryBlock30 i else (if i<512 then entryBlock31 i else entryBlock32 i))))))
private def primeSlotWordBlock0 (i : ℕ) : ℕ := (if i<8 then (if i<4 then (if i<2 then (if i<1 then 77480970939763963271242162240170701996136204221801607095966494373925354819216346580598652928 else 8343699359066055009392657370310451517453314070175866694889059529163804696383245123231208742912) else (if i<3 then 116811791026924935176317694946296081000733446992183603975790141752327768272930661318792071681024 else 65646667206091868683361874110392934459277322694619547149334086718458505943813737694625849)) else (if i<6 then (if i<5 then 270925940415872005702183505219096225545988278984168276748023988374379841636667508252131459084 else 193991308492227899035169382281994355067631454448762874471919562146264659816573734939047673987072) else (if i<7 then 330222712450152369238205838738178215281338893978599130032694771701826962397922512112451584 else 382962763772848632423843579225801122132614859482467348663799307291623426174926668986098647145))) else (if i<12 then (if i<10 then (if i<9 then 127555639463908648829960165439397470839950904985469302138457685338434587313298090892460032 else 56914127701925656735084450104818137496337116919782854114834452154889866495492358217) else (if i<11 then 474629382485935451690447039063727408577346014965945427516207434982598220759384146008306978855 else 293343454778401729281317099730661573143722727359838431182712286125492442557819776925696)) else (if i<14 then (if i<13 then 532183606293188903451975528058927047015368614603457304666285110094231231516119889802204020889 else 316822462483700110954607945517736248420733150656225984616936342419468618672770121728) else (if i<15 then 79649425086036031395052405397109281462673107684404046785864009028846712202491752087552 else 281677913223766281370837236005007012823244898109312067225549603453329466831284078481500012544))))
private def primeSlotWordBlock1 (i : ℕ) : ℕ := (if i<24 then (if i<20 then (if i<18 then (if i<17 then 413013118273769722963099900455647767883786895360565852180074209920630452420623090145962372366336 else 433872366671434860486488784065690601094035836904170063901797785667397877462625824966295252411392) else (if i<19 then 635555224616359659145445173205121637164011414022498647315698150011919334610041523478602973310 else 461643278136802909300586504136296950692959847146826059017758243300620915275197919568504194859084)) else (if i<22 then (if i<21 then 177719968491278458007203634728211694535114344432407782604180212664305664 else 206787997316996551494356785523191340721215354164567041805197254325691676707170287616) else (if i<23 then 239881356573149081844637415833988356833492144021626256904941643600104565496662801027099755806954 else 712166874539460374314284283749225883855029536034678094788486933925936222028505702662668288))) else (if i<28 then (if i<26 then (if i<25 then 395184979408890300736518450196964136691647155629771212350184500357926550781860798835317538816 else 546512308123730723292978126681626191041210331717575321487502760329357799603696788172302465368220) else (if i<27 then 411979849305418138341011456738160279628468377593844278073358675703134222981609544495778816 else 432613526691420855231467368287499102446043767724791879438010497163802664945322743313426546688)) else (if i<30 then (if i<29 then 519815699677587661554621850181119163088674598785114364133008212205305377938733006848 else 217578916651172962952501562753431642355593028319091370788436818575221935889733257265152) else (if i<31 then 811631522574809885110986893573905865420520497087314977774165092128658631334003719815561216 else 542581350758358622372672481953812989773383149686046189677528942945288126399542355968))))
private def primeSlotWordBlock2 (i : ℕ) : ℕ := (if i<40 then (if i<36 then (if i<34 then (if i<33 then 607004128372055502690502105634867710216103548504097468306128281133752081763526040319473419812864 else 521219884110095817012084905909284903120333735811176486765735708101200314397) else (if i<35 then 628729117059662796040669493996304746710514868409485048753436226017621882062532082680141220919296 else 590572138033522424764243132945314841901989234720807192491573921130310254564996534413312)) else (if i<38 then (if i<37 then 802207594289615549103770924885932537813103998407133773397835914331279104462028800 else 590009791057685228122507211533584269318094180893375670570783973733588595602872518656) else (if i<39 then 739713888599378027586068933292542566071421228204946299023944516108288 else 902406938124080246693098489758545922475489878152174035896304133059818339005599465137286152192))) else (if i<44 then (if i<42 then (if i<41 then 906481646664242959004585736043432011226259869747483121114676296728023855028864212909376405504 else 98039358672266620842613013420968053038466168320324801187544816220151247164822262397898995007488) else (if i<43 then 554073785563817623854381498006104147498877376080538969117196725536098931735496179074391343209 else 823811880035622742848416150703056673891606650881174478177601596510804444709202)) else (if i<46 then (if i<45 then 715472220039914217052238716806501273359293583409320909798036103846068109293484342252814318641152 else 919053340885285715305323763332802033590572399614478472734946648517779161555534157195509760) else (if i<47 then 688374477417200749662163899833014659918252616435395748850920651787472232546835149881344 else 930989098740682590038987363348707738005649466548135777548850881520243687996600111965094912))))
private def primeSlotWordBlock3 (i : ℕ) : ℕ := (if i<56 then (if i<52 then (if i<50 then (if i<49 then 141970647790068595005939037641473311017484724896339650488072561918562271232 else 68297803590466616209349150010362279291183046623607753473841439313694202147186409725) else (if i<51 then 589139597137918405466791290771811391418237713426626549797917287385643457863996355379682304 else 944914849222365814927884366107839922416988218088065093718073827059509392511912822544793600)) else (if i<54 then (if i<53 then 131777894345054239406792020540229978299587998371556101425591842047397994484711107548165229879666 else 320540367217245296701711818834585260976340732221349741889624583307060381073418846470144) else (if i<55 then 985925413266803549978319361396436798121064790597128062504129128174235844545561767088550314193 else 801993286098745179965128610029771694533362546282017710806410102507038803949396565173178132856832))) else (if i<60 then (if i<58 then (if i<57 then 980721423111614585177535749860481603834571669270966095860582933464755927512534194711429120 else 1014443916215494850342604600228840325315641270987435402608158640697777590921056068248507777024) else (if i<59 then 770046250669624849642600563948366592462456564409368731006705923917178074813686469361664 else 543947289823204519868007587399034689614451697817212765781009904887064564573879929393152)) else (if i<62 then (if i<61 then 394006895445827174729801475305378164663236522589240335407930070973185785856 else 853143259464504124706605349437701331383231696095452151200697243104089508818275572672070121154560) else (if i<63 then 660445258907253431315384674814360606232169329917618075797815344887457089106483904593788928 else 1054174074924879106230912911488556645399837196594561492296042607460470987245144792381012312064))))
private def primeSlotWord (i : ℕ) : ℕ := (if i<32 then (if i<16 then primeSlotWordBlock0 i else primeSlotWordBlock1 i) else (if i<48 then primeSlotWordBlock2 i else primeSlotWordBlock3 i))
private def primeSlot (i : ℕ) := (primeSlotWord (i/32) >>> ((i%32)*10))%1024
private def ordSlotWordBlock0 (i : ℕ) : ℕ := (if i<8 then (if i<4 then (if i<2 then (if i<1 then 1080555962632733422049022592514961297442071430988981201196215043495562879690683750061190406478342 else 1081565282163345433245409079099320369625155233323921775221958096030472748059947302075039729850886) else (if i<3 then 116924858564374637038228423681964188330491965641771545468086941296482119692027846928047465306151 else 1081565283095827391835514728802393623256810233318997267033379534577561648053731570017727423191097)) else (if i<6 then (if i<5 then 1081565282244104758477802081342667979409070007201109225307767763029029895579526423204180161731078 else 194179448039620939852513661958043828234984541031581865687309463491995672400685741874510001423878) else (if i<7 then 1080721124644263265926670098090557932599884919816284864492686484605878363830116860165923646478854 else 1081565283095066640476062894901631447095371247752754708238835462347246145339036974209462912424041))) else (if i<12 then (if i<10 then (if i<9 then 1080764727191716396080837882088724752970664257350431996860461533349845245037408453290322117007878 else 1081565282347899869142772942882544795749973912648031426581849193217812515915672453139298368624766) else (if i<11 then 1080797319798419747970600707269041034360112807433041686790012193260684840508396009645937198111238 else 1081564554301649123491369884675624082561771151443977068050517442254205263186226093796306511731206)) else (if i<14 then (if i<13 then 1081565283095148217392435036255398943173099303779487633677898861310886717417044159375373771479193 else 1081564588151988704873361896706712178731665100610987768242820244275176063370499613129708290972166) else (if i<15 then 1081565282431434631507873264388862671917811036979399753411841758195493063132162646041055403186694 else 1081565282454746044979696847731037813795909769411017412202112384171563906882335944560704189110790))))
private def ordSlotWordBlock1 (i : ℕ) : ℕ := (if i<24 then (if i<20 then (if i<18 then (if i<17 then 413415445196600238570857419562252005175769100087359915012565768898535104440051631241134483184134 else 434295064579568104251242492437153992658771122607424124046865306689633924287922204312208803044870) else (if i<19 then 1081564680340064863438255918472076472602608274503906962811349490637363497748305967644212948322513 else 462045012875875007739351335646330477502326890012327971964580110149292080660939475275441685142022)) else (if i<22 then (if i<21 then 1081565283095827392649678635186537165016398646518777621773217208095976942796155099350506486110726 else 1081565282542166758365345849974490986432326380991807633306667287336637074086428666658180066449926) else (if i<23 then 1080996950058430071031609738367672346253993316385071214690949114501812440912232840313826020169962 else 1081565282567420948184434539299301940330394737558207233431873953866822959381739205158920578931206))) else (if i<28 then (if i<26 then (if i<25 then 1081565282586848142886537164815816308809293712798918497308845623882126136848834305799570743368198 else 547568523616333488759166465776592766474729200846466848646688547099996214184361344089008644823558) else (if i<27 then 1081565283095826923923301402530578147099418712060029687221877796832385438357389402713392769669638 else 1081565283095355005389752652238628502909068942171434145168971972105453941398653763618126743214598)) else (if i<30 then (if i<29 then 1081565283095364491077702972768533023197040918202621214409148346501263319715000055746870014122502 else 1081080468533459784961146745112696197874332753472934142171409048221319677039879861569648643807750) else (if i<31 then 1081565283095827392649678635186537629877029269384556751980733788575698562513233774461911747271174 else 1081565283095386825055875066729130900216132453494086935146551838274322707328305615503508300634630))))
private def ordSlotWordBlock2 (i : ℕ) : ℕ := (if i<40 then (if i<36 then (if i<34 then (if i<33 then 607595900266224508041081766190197156516853734733245349067806191283162905640846318037303877442054 else 1081113061109081136738133033348264808265656854045012352360048909334394836342819514473075735796230) else (if i<35 then 628919592442992089886930918196023479859145766197944190959711975651153102607274873243413333416454 else 1081565282680096249713372614009772781816796223363418518879369564594741487379776540317074672065030)) else (if i<38 then (if i<37 then 1081565283095827392649678635186537629876704380330230013998555452572873477516974884893252886469126 else 1081565282695244893369667655358669877218025903800875480858965314513811624224111706746624757209606) else (if i<39 then 1081565283095827392649678635186537303668606284809867647417951514375480907976600660793072443464198 else 1081565282712745987638376955521450563572607916046146227726078983869154129382987564507495899077126))) else (if i<44 then (if i<42 then (if i<41 then 1081565282726719949265826167837108893217307955467047177417440119690521700483418431397889743264262 else 1081186394404229178237632704288493485245619190134344392584585700446138672052462418790205620754950) else (if i<43 then 1081565282744204323156821673350114732279248292146126609602979353951269839771414135852440901655046 else 1081565283095827392649365903256071855850693025727262085858989354909632643482937655436213240731986)) else (if i<46 then (if i<45 then 716528436136687485990373167823577063416336414024765409883459984541545759729995221753815393376774 else 1081565283095827392649678343587754477975709250266458401231975865135265018419373084703303322311174) else (if i<47 then 1081565282776916359078509462133870298936749507826505371093482141453672388966832496580464948550150 else 1081565283095827096221930187657077345535060915125006804711564711482417259181450096969901964532230))))
private def ordSlotWordBlock3 (i : ℕ) : ℕ := (if i<56 then (if i<52 then (if i<50 then (if i<49 then 1081565283095827392649678364292993518347400612570725988063068395413268168668310965942613713623558 else 1081565283095827392649678635186537629877029269159601106895198948957697844500329800814231416216070) else (if i<51 then 1081565283095827392649678635186537387229151646955150360493781009878949515215339947870869200050694 else 1081565283095544719148759071093210481611290300325235654097641905747447194578500595763770686970374)) else (if i<54 then (if i<53 then 1081565282816083072169173648974135115294442546828180046697576966899614904595929663562530143345010 else 1081565283095827392649678635186537401691826984608274455477910309697539784742252338668212087953926) else (if i<55 then 1081565283095565587662249777167214499268279489214560243275860383996276860583391300183119750502918 else 802051354567114299725354839002774281003441904510600364835655056071339575259714505907439164463622))) else (if i<60 then (if i<58 then (if i<57 then 1081565283095827392649678635186537629671454187358061571293226133329691870018000558040369244674566 else 1081565283095827392649450711915181218298513024007297745947985507970284485836406443146287069534726) else (if i<59 then 1081565282858588439874561793343227244180981446509806819891129241922138826959365851396709814901254 else 1081565283095827392649678635186537629876846902415530541662223271486904120086278797414480887683590)) else (if i<62 then (if i<61 then 1081565282872420470043719792030799510592324595121016795945531226473746898207223997429151015901702 else 854199475561277189850662743552532353198052045118838034972409834815521219788465224440964268431878) else (if i<63 then 1081565283095827392649678635186537629710686073397146542194736775032077197038788930953637492431366 else 1081565283095827392649678459192005621203034131122620713550144633654937548657390458223931781814790))))
private def ordSlotWordBlock4 (i : ℕ) : ℕ := (if i<72 then (if i<68 then (if i<66 then (if i<65 then 1081565283095827392649678635186537469183224843485866028240318188026369090843602679197050312595974 else 1081565283095827392649678635186537629876879084821888725328408304133968612763907421153410420316678) else (if i<67 then 1081565282909331178996008644378269286821822802279758534668261268440821771738156228512832691902982 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950)) else (if i<70 then (if i<69 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565282915159185672685831591027672542442011067149746404553499234607006866131001095180169779718) else (if i<71 then 1081565282920987023756081089271405521543558395137483132560737192057304984737158356397398900087302 else 1081565283095827392649678635186537486859543330334759059201901203779157718587835610918822175316486))) else (if i<76 then (if i<74 then (if i<73 then 1081565282926815199026040206016544443983383124507004187438991283793721663416617384677774354553350 else 1081565283095827392649678635186537493287295507370720161369749573143808128676647586049993426344454) else (if i<75 then 1081565283095827392649678635186537496501171595888700712453673757826133333721053573615579099044358 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950)) else (if i<78 then (if i<77 then 1081565283095827242583130983624748360929032698125365004598627295472458347926873183241808550304262 else 1081565283095827392649678635186537629877029269384893582436422413130962334709942656829622286031366) else (if i<79 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565282950127225732748954867577864737973987703452128318497940022776524428483044789492168268294))))
private def ordSlotWordBlock5 (i : ℕ) : ℕ := (if i<88 then (if i<84 then (if i<82 then (if i<81 then 1081565283095827392649678635186537629876915864714869506661008904462620220184314270892342930577926 else 1081565282954012563517200413009416910678912389199997883185721237091247037152962044767404296772102) else (if i<83 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565283095827262962538689392398641384924917266127223294836040402652839794995410146387938515462)) else (if i<86 then (if i<85 then 1081565283095827392649678635186537629876926592183655567883017412805610031533080002688556095511046 else 1081565283095827392649678635186537523819118348291535396667029327625897576598504467923057387248134) else (if i<87 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565283095827392649678635186537629876932722165819031438365775688188638969468233299360752343558))) else (if i<92 then (if i<90 then (if i<89 then 1081565283095827281489272967362989925225662961246095235237654510316769111330238789240417044404742 else 1081565283095827392649678635186537629877029269384893582436450326918873817943273636777888195287558) else (if i<91 then 1081565282985095265792812078144128301188088691706276392610555469431276035708784513330687632742918 else 1081565283095827288899966678551226530357426701600528145906621161728683963709906786497220359756294)) else (if i<94 then (if i<93 then 1081565283095827392649678635186537629876946514625686824438102963863395055994976936286471183669766 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950) else (if i<95 then 1081565282996751279146166452569645072629029805146130833644868306492869078955350010164090261477894 else 1081565283095827300016007245333581291020241262434567299820539689630178111497834851256880805190150))))
private def ordSlotWordBlock6 (i : ℕ) : ℕ := (if i<104 then (if i<100 then (if i<98 then (if i<97 then 1081565283095827392649678635186537629877029269384893582436527422080514463652718816914046060075526 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950) else (if i<99 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565283095827392649678635186537629876955709598932019771326221485326128223088358109519704234502)) else (if i<102 then (if i<101 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384467855878 else 1081565283095827392649678635186537555957879233471340907506271174449149627042564343578914093275654) else (if i<103 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565283095827312984721239912995178460191583407612979386777972126144657507042166477296336640518))) else (if i<108 then (if i<106 then (if i<105 then 1081565283095827392649678635186537629876964904572177215104476371567489030078190070544252805847558 else 1081565283095827392649678635186537629877029269384893582436527422090655668454544652126019685718534) else (if i<107 then 1081565283095827392649678635186537565599507499025282560758043728496125242175782306275671105083910 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950)) else (if i<110 then (if i<109 then 1081565283095827392649678635186537629877029269384893582436478240658614578367931899426398469102086 else 1081565283029776650314003846775275925045029626559051749908754678375699950124791282838022778264070) else (if i<111 then 1081565283095827335216802373477704699785771665218383578771103696356179867375258764377573089090054 else 1081565283041432663667358221200792696485926297628221080166175123483791236624887794134110005893638))))
private def ordSlotWordBlock7 (i : ℕ) : ℕ := (if i<120 then (if i<116 then (if i<114 then (if i<113 then 1081565283043375332559583950271712158392794258905548597782119655068830408000951641886843887688198 else 1081565283095827346332842940260059418668246115175983277037519155016176061703590616069518943328774) else (if i<115 then 1081565283051146008128486866555390006020088334532118225138328213123414043234429753391743844751878 else 1081565283056974014805164053768148357994859961813249659274280692525290128697840055611703335328262)) else (if i<118 then (if i<117 then 1081565283095827392649678635186537599345206428464078347139247667660539895142045175714320646412806 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950) else (if i<119 then 1081565283095827363006903790433591574124910354757954487786055777938880706085309657254145110317574 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950))) else (if i<124 then (if i<122 then (if i<121 then 1081565283095827392649678635186537629877029269384893582436508812931673595238257963266090044234246 else 1081565283095827392649678635186537629877029269384893582436527422142629343063902057573090865977862) else (if i<123 then 1081565283095827375975617785013005488882792103178426192677051425312162984215571831179008916593158 else 1081565283095827392649678635186537629877029269384893582436527422132488138262076222375410891495942)) else (if i<126 then (if i<125 then 1081565283095827392649678635186537618628462959571961653642792775754491125408481101107834670029318 else 1081565283095827392649678635186537625056209006625759292255201065591054009681194082247215868811782) else (if i<127 then 1081565283095827392649678635186537629877029269384893582436527422142629343063902057587384517138950 else 1081565283093884720052106050521499914415934230200238124292835773320879481391520465048959160162822))))
private def ordSlotWord (i : ℕ) : ℕ := (if i<64 then (if i<32 then (if i<16 then ordSlotWordBlock0 i else ordSlotWordBlock1 i) else (if i<48 then ordSlotWordBlock2 i else ordSlotWordBlock3 i)) else (if i<96 then (if i<80 then ordSlotWordBlock4 i else ordSlotWordBlock5 i) else (if i<112 then ordSlotWordBlock6 i else ordSlotWordBlock7 i)))
private def ordSlot (i : ℕ) := (ordSlotWord (i/32) >>> ((i%32)*10))%1024
private def orderFactorsBlock0 (i : ℕ) : List ℕ := (if i<8 then (if i<4 then (if i<2 then (if i<1 then [2] else [3]) else (if i<3 then [2,2] else [5])) else (if i<6 then (if i<5 then [7] else [2,2,2]) else (if i<7 then [3,3] else [2,5]))) else (if i<12 then (if i<10 then (if i<9 then [11] else [2,2,3]) else (if i<11 then [2,7] else [3,5])) else (if i<14 then (if i<13 then [2,2,2,2] else [2,3,3]) else (if i<15 then [2,2,5] else [3,7]))))
private def orderFactorsBlock1 (i : ℕ) : List ℕ := (if i<24 then (if i<20 then (if i<18 then (if i<17 then [2,11] else [23]) else (if i<19 then [2,2,2,3] else [5,5])) else (if i<22 then (if i<21 then [2,13] else [2,2,7]) else (if i<23 then [29] else [2,3,5]))) else (if i<28 then (if i<26 then (if i<25 then [5,7] else [2,2,3,3]) else (if i<27 then [37] else [3,13])) else (if i<30 then (if i<29 then [43] else [2,2,11]) else (if i<31 then [3,3,5] else [47]))))
private def orderFactorsBlock2 (i : ℕ) : List ℕ := (if i<40 then (if i<36 then (if i<34 then (if i<33 then [2,2,2,2,3] else [2,5,5]) else (if i<35 then [3,17] else [2,2,13])) else (if i<38 then (if i<37 then [5,11] else [2,29]) else (if i<39 then [2,2,3,5] else [2,2,2,2,2,2]))) else (if i<44 then (if i<42 then (if i<41 then [2,3,11] else [2,2,17]) else (if i<43 then [2,5,7] else [2,2,2,3,3])) else (if i<46 then (if i<45 then [73] else [2,37]) else (if i<47 then [2,2,19] else [79]))))
private def orderFactorsBlock3 (i : ℕ) : List ℕ := (if i<56 then (if i<52 then (if i<50 then (if i<49 then [3,3,3,3] else [2,41]) else (if i<51 then [83] else [2,2,3,7])) else (if i<54 then (if i<53 then [2,2,2,11] else [7,13]) else (if i<55 then [2,2,23] else [2,47]))) else (if i<60 then (if i<58 then (if i<57 then [5,19] else [2,2,2,2,2,3]) else (if i<59 then [3,3,11] else [2,2,5,5])) else (if i<62 then (if i<61 then [2,3,17] else [2,53]) else (if i<63 then [2,5,11] else [113]))))
private def orderFactorsBlock4 (i : ℕ) : List ℕ := (if i<72 then (if i<68 then (if i<66 then (if i<65 then [2,3,19] else [3,3,13]) else (if i<67 then [2,59] else [7,17])) else (if i<70 then (if i<69 then [11,11] else [2,5,13]) else (if i<71 then [131] else [3,3,3,5]))) else (if i<76 then (if i<74 then (if i<73 then [2,3,23] else [2,2,2,2,3,3]) else (if i<75 then [2,73] else [2,2,37])) else (if i<78 then (if i<77 then [2,2,2,19] else [3,3,17]) else (if i<79 then [2,7,11] else [5,31]))))
private def orderFactorsBlock5 (i : ℕ) : List ℕ := (if i<88 then (if i<84 then (if i<82 then (if i<81 then [2,2,3,13] else [7,23]) else (if i<83 then [2,3,3,3,3] else [2,83])) else (if i<86 then (if i<85 then [2,2,2,3,7] else [13,13]) else (if i<87 then [2,2,43] else [2,89]))) else (if i<92 then (if i<90 then (if i<89 then [179] else [2,2,3,3,5]) else (if i<91 then [3,61] else [2,2,47])) else (if i<94 then (if i<93 then [2,5,19] else [191]) else (if i<95 then [2,97] else [2,2,7,7]))))
private def orderFactorsBlock6 (i : ℕ) : List ℕ := (if i<104 then (if i<100 then (if i<98 then (if i<97 then [2,2,2,5,5] else [3,67]) else (if i<99 then [2,2,3,17] else [2,3,5,7])) else (if i<102 then (if i<101 then [2,107] else [5,43]) else (if i<103 then [3,73] else [13,17]))) else (if i<108 then (if i<106 then (if i<105 then [2,3,37] else [2,2,2,2,2,7]) else (if i<107 then [2,113] else [2,5,23])) else (if i<110 then (if i<109 then [3,7,11] else [233]) else (if i<111 then [2,2,59] else [3,79]))))
private def orderFactorsBlock7 (i : ℕ) : List ℕ := (if i<120 then (if i<116 then (if i<114 then (if i<113 then [239] else [3,3,3,3,3]) else (if i<115 then [2,2,61] else [5,7,7])) else (if i<118 then (if i<117 then [2,3,41] else [251]) else (if i<119 then [2,3,43] else [2,2,5,13]))) else (if i<124 then (if i<122 then (if i<121 then [2,131] else [2,2,67]) else (if i<123 then [2,3,3,3,5] else [2,137])) else (if i<126 then (if i<125 then [2,2,71] else [2,11,13]) else (if i<127 then [2,2,2,2,2,3,3] else [2,2,73]))))
private def orderFactorsBlock8 (i : ℕ) : List ℕ := (if i<136 then (if i<132 then (if i<130 then (if i<129 then [2,149] else [13,23]) else (if i<131 then [2,2,3,5,5] else [3,101])) else (if i<134 then (if i<133 then [5,61] else [2,2,79]) else (if i<135 then [17,19] else [2,2,83]))) else (if i<140 then (if i<138 then (if i<137 then [3,3,37] else [2,2,2,2,3,7]) else (if i<139 then [2,2,5,17] else [2,173])) else (if i<142 then (if i<141 then [2,2,3,29] else [2,5,5,7]) else (if i<143 then [2,2,89] else [359]))))
private def orderFactorsBlock9 (i : ℕ) : List ℕ := (if i<152 then (if i<148 then (if i<146 then (if i<145 then [2,181] else [2,2,7,13]) else (if i<147 then [2,5,37] else [7,53])) else (if i<150 then (if i<149 then [2,2,3,31] else [3,5,5,5]) else (if i<151 then [2,3,3,3,7] else [2,2,5,19]))) else (if i<156 then (if i<154 then (if i<153 then [3,127] else [2,2,2,2,2,2,2,3]) else (if i<155 then [2,2,97] else [397])) else (if i<158 then (if i<157 then [2,2,2,2,5,5] else [2,3,67]) else (if i<159 then [2,2,101] else [11,37]))))
private def orderFactorsBlock10 (i : ℕ) : List ℕ := (if i<168 then (if i<164 then (if i<162 then (if i<161 then [3,137] else [2,11,19]) else (if i<163 then [419] else [2,2,3,5,7])) else (if i<166 then (if i<165 then [2,2,107] else [431]) else (if i<167 then [2,13,17] else [443]))) else (if i<172 then (if i<170 then (if i<169 then [2,2,3,37] else [5,89]) else (if i<171 then [2,2,5,23] else [461])) else (if i<174 then (if i<173 then [2,2,2,2,29] else [3,5,31]) else (if i<175 then [2,233] else [2,2,2,59]))))
private def orderFactorsBlock11 (i : ℕ) : List ℕ := (if i<184 then (if i<180 then (if i<178 then (if i<177 then [2,2,7,17] else [2,241]) else (if i<179 then [3,7,23] else [2,2,11,11])) else (if i<182 then (if i<181 then [2,3,3,3,3,3] else [2,2,2,61]) else (if i<183 then [2,5,7,7] else [491]))) else (if i<188 then (if i<186 then (if i<185 then [2,2,3,41] else [3,3,5,11]) else (if i<187 then [2,2,2,3,3,7] else [2,11,23])) else (if i<190 then (if i<189 then [2,2,127] else [5,103]) else (if i<191 then [3,173] else [2,3,3,29]))))
private def orderFactorsBlock12 (i : ℕ) : List ℕ := (if i<200 then (if i<196 then (if i<194 then (if i<193 then [2,263] else [3,3,59]) else (if i<195 then [2,2,7,19] else [2,3,89])) else (if i<198 then (if i<197 then [2,2,3,3,3,5] else [2,271]) else (if i<199 then [3,181] else [5,109]))) else (if i<204 then (if i<202 then (if i<201 then [2,3,7,13] else [2,2,139]) else (if i<203 then [557] else [2,281])) else (if i<206 then (if i<205 then [2,2,3,47] else [2,283]) else (if i<207 then [2,2,2,71] else [2,7,41]))))
private def orderFactorsBlock13 (i : ℕ) : List ℕ := (if i<216 then (if i<212 then (if i<210 then (if i<209 then [5,5,23] else [2,2,2,2,2,2,3,3]) else (if i<211 then [577] else [2,293])) else (if i<214 then (if i<213 then [2,2,149] else [2,13,23]) else (if i<215 then [601] else [5,11,11]))) else (if i<220 then (if i<218 then (if i<217 then [13,47] else [2,2,3,3,17]) else (if i<219 then [3,5,41] else [2,3,103])) else (if i<222 then (if i<221 then [7,7,13] else [3,3,71]) else (if i<223 then [2,2,7,23] else [2,2,2,3,3,3,3]))))
private def orderFactorsBlock14 (i : ℕ) : List ℕ := (if i<232 then (if i<228 then (if i<226 then (if i<225 then [2,5,5,13] else [3,7,31]) else (if i<227 then [2,2,163] else [2,7,47])) else (if i<230 then (if i<229 then [659] else [2,2,3,5,11]) else (if i<231 then [2,2,13,13] else [2,2,2,5,17]))) else (if i<236 then (if i<234 then (if i<233 then [683] else [2,2,5,5,7]) else (if i<235 then [2,2,2,2,2,2,11] else [2,2,3,59])) else (if i<238 then (if i<237 then [719] else [3,241]) else (if i<239 then [2,3,11,11] else [2,367]))))
private def orderFactorsBlock15 (i : ℕ) : List ℕ := (if i<248 then (if i<244 then (if i<242 then (if i<241 then [743] else [2,2,2,3,31]) else (if i<243 then [2,3,5,5,5] else [5,151])) else (if i<246 then (if i<245 then [2,2,3,3,3,7] else [2,3,127]) else (if i<247 then [2,2,191] else [3,257]))) else (if i<252 then (if i<250 then (if i<249 then [2,2,193] else [19,41]) else (if i<251 then [2,2,3,5,13] else [2,17,23])) else (if i<254 then (if i<253 then [3,3,3,29] else [2,2,2,2,7,7]) else (if i<255 then [2,3,131] else [7,113]))))
private def orderFactorsBlock16 (i : ℕ) : List ℕ := (if i<264 then (if i<260 then (if i<258 then (if i<257 then [2,2,199] else [11,73]) else (if i<259 then [2,2,3,67] else [2,2,5,41])) else (if i<262 then (if i<261 then [2,7,59] else [2,2,3,3,23]) else (if i<263 then [3,277] else [2,2,2,2,53]))) else (if i<268 then (if i<266 then (if i<265 then [2,2,3,71] else [2,3,11,13]) else (if i<267 then [2,2,3,73] else [3,293])) else (if i<270 then (if i<269 then [2,3,3,7,7] else [3,3,3,3,11]) else (if i<271 then [2,3,151] else [911]))))
private def orderFactorsBlock17 (i : ℕ) : List ℕ := (if i<280 then (if i<276 then (if i<274 then (if i<273 then [2,2,229] else [2,3,3,3,17]) else (if i<275 then [13,71] else [5,11,17])) else (if i<278 then (if i<277 then [2,2,2,3,3,13] else [3,313]) else (if i<279 then [2,2,5,47] else [2,11,43]))) else (if i<284 then (if i<282 then (if i<281 then [2,479] else [2,2,3,3,3,3,3]) else (if i<283 then [3,5,5,13] else [2,2,3,83])) else (if i<286 then (if i<285 then [2,2,2,5,5,5] else [2,509]) else (if i<287 then [1019] else [1031]))))
private def orderFactorsBlock18 (i : ℕ) : List ℕ := (if i<296 then (if i<292 then (if i<290 then (if i<289 then [2,2,2,2,5,13] else [7,149]) else (if i<291 then [2,17,31] else [5,211])) else (if i<294 then (if i<293 then [2,2,5,53] else [2,2,3,89]) else (if i<295 then [2,2,269] else [2,2,2,3,3,3,5]))) else (if i<300 then (if i<298 then (if i<297 then [2,3,181] else [2,5,109]) else (if i<299 then [1103] else [2,2,277])) else (if i<302 then (if i<301 then [2,2,3,3,31] else [3,373]) else (if i<303 then [2,3,11,17] else [2,2,281]))))
private def orderFactorsBlock19 (i : ℕ) : List ℕ := (if i<312 then (if i<308 then (if i<306 then (if i<305 then [2,2,7,41] else [3,5,7,11]) else (if i<307 then [2,3,3,5,13] else [2,593])) else (if i<310 then (if i<309 then [2,2,3,3,3,11] else [11,109]) else (if i<311 then [2,2,2,151] else [7,173]))) else (if i<316 then (if i<314 then (if i<313 then [2,2,3,101] else [1223]) else (if i<315 then [2,2,307] else [2,2,3,103])) else (if i<318 then (if i<317 then [3,3,139] else [2,17,37]) else (if i<319 then [2,2,3,3,5,7] else [31,41]))))
private def orderFactorsBlock20 (i : ℕ) : List ℕ := (if i<328 then (if i<324 then (if i<322 then (if i<321 then [3,5,5,17] else [2,2,11,29]) else (if i<323 then [2,641] else [2,3,5,43])) else (if i<326 then (if i<325 then [5,7,37] else [2,2,5,5,13]) else (if i<327 then [2,2,2,163] else [2,653]))) else (if i<332 then (if i<330 then (if i<329 then [2,2,3,109] else [2,2,7,47]) else (if i<331 then [3,3,3,7,7] else [11,11,11])) else (if i<334 then (if i<333 then [2,11,61] else [5,271]) else (if i<335 then [2,2,3,113] else [3,3,151]))))
private def orderFactorsBlock21 (i : ℕ) : List ℕ := (if i<344 then (if i<340 then (if i<338 then (if i<337 then [2,2,11,31] else [2,2,7,7,7]) else (if i<339 then [2,2,2,2,2,43] else [2,2,3,5,23])) else (if i<342 then (if i<341 then [2,2,347] else [2,2,2,5,5,7]) else (if i<343 then [2,23,31] else [1439]))) else (if i<348 then (if i<346 then (if i<345 then [3,13,37] else [2,2,2,181]) else (if i<347 then [2,5,5,29] else [1451])) else (if i<350 then (if i<349 then [2,2,3,11,11] else [7,11,19]) else (if i<351 then [2,3,13,19] else [2,2,373]))))
private def orderFactorsBlock22 (i : ℕ) : List ℕ := (if i<360 then (if i<356 then (if i<354 then (if i<353 then [2,7,107] else [1499]) else (if i<355 then [2,2,3,5,5,5] else [1511])) else (if i<358 then (if i<357 then [2,2,2,2,5,19] else [2,761]) else (if i<359 then [2,3,3,5,17] else [3,3,3,3,19]))) else (if i<364 then (if i<362 then (if i<361 then [2,2,3,3,43] else [1559]) else (if i<363 then [2,5,157] else [1583])) else (if i<366 then (if i<365 then [2,2,2,2,3,3,11] else [2,2,401]) else (if i<367 then [2,809] else [2,2,3,3,3,3,5]))))
private def orderFactorsBlock23 (i : ℕ) : List ℕ := (if i<376 then (if i<372 then (if i<370 then (if i<369 then [2,2,409] else [3,7,79]) else (if i<371 then [2,2,2,2,2,2,2,13] else [2,7,7,17])) else (if i<374 then (if i<373 then [2,2,3,139] else [23,73]) else (if i<375 then [2,2,3,3,47] else [13,131]))) else (if i<380 then (if i<378 then (if i<377 then [2,2,3,11,13] else [2,2,433]) else (if i<379 then [2,2,3,5,29] else [2,3,3,97])) else (if i<382 then (if i<381 then [3,3,3,5,13] else [41,43]) else (if i<383 then [3,593] else [2,19,47]))))
private def orderFactorsBlock24 (i : ℕ) : List ℕ := (if i<392 then (if i<388 then (if i<386 then (if i<385 then [3,3,199] else [2,2,449]) else (if i<387 then [2,2,2,2,113] else [1811])) else (if i<390 then (if i<389 then [5,367] else [2,2,2,3,7,11]) else (if i<391 then [11,13,13] else [2,2,3,5,31]))) else (if i<396 then (if i<394 then (if i<393 then [3,3,3,3,23] else [2,3,311]) else (if i<395 then [2,2,7,67] else [7,269])) else (if i<398 then (if i<397 then [2,2,3,157] else [2,2,2,3,79]) else (if i<399 then [2,2,5,5,19] else [2,953]))))
private def orderFactorsBlock25 (i : ℕ) : List ℕ := (if i<408 then (if i<404 then (if i<402 then (if i<401 then [3,641] else [2,5,193]) else (if i<403 then [1931] else [2,2,487])) else (if i<406 then (if i<405 then [5,17,23] else [3,653]) else (if i<407 then [2,2,491] else [2,2,17,29]))) else (if i<412 then (if i<410 then (if i<409 then [2,23,43] else [3,661]) else (if i<411 then [2,3,331] else [2,2,499])) else (if i<414 then (if i<413 then [2003] else [2,1013]) else (if i<415 then [2,2,3,13,13] else [2,2,509]))))
private def orderFactorsBlock26 (i : ℕ) : List ℕ := (if i<424 then (if i<420 then (if i<418 then (if i<417 then [2039] else [2,2,3,3,3,19]) else (if i<419 then [2,2,11,47] else [2,3,347])) else (if i<422 then (if i<421 then [2,1049] else [2,3,5,71]) else (if i<423 then [2,2,5,107] else [2,2,7,79]))) else (if i<428 then (if i<426 then (if i<425 then [2,2,3,5,37] else [2,2,13,43]) else (if i<427 then [2,19,59] else [2,11,103])) else (if i<430 then (if i<429 then [2,2,3,3,3,3,7] else [2,2,3,191]) else (if i<431 then [2,2,577] else [2,2,11,53]))))
private def orderFactorsBlock27 (i : ℕ) : List ℕ := (if i<440 then (if i<436 then (if i<434 then (if i<433 then [2,7,167] else [2,2,19,31]) else (if i<435 then [2,3,5,79] else [2,2,3,199])) else (if i<438 then (if i<437 then [2,2,3,7,29] else [2,1229]) else (if i<439 then [2,3,3,137] else [2,2,619]))) else (if i<444 then (if i<442 then (if i<441 then [2,5,11,23] else [2,3,3,3,47]) else (if i<443 then [2,2,7,7,13] else [2,2,3,3,71])) else (if i<446 then (if i<445 then [2,1289] else [2,2,5,131]) else (if i<447 then [2,3,443] else [2,2,3,223]))))
private def orderFactorsBlock28 (i : ℕ) : List ℕ := (if i<456 then (if i<452 then (if i<450 then (if i<449 then [2,3,3,149] else [2,2,673]) else (if i<451 then [2,19,71] else [2,3,11,41])) else (if i<454 then (if i<453 then [2,2,5,137] else [2,2,17,41]) else (if i<455 then [2,2,3,233] else [2,3,467]))) else (if i<460 then (if i<458 then (if i<457 then [2,1409] else [2,2,709]) else (if i<459 then [2,7,7,29] else [2,3,5,5,19])) else (if i<462 then (if i<461 then [2,2,5,11,13] else [2,2,727]) else (if i<463 then [2,13,113] else [2,2,739]))))
private def orderFactorsBlock29 (i : ℕ) : List ℕ := (if i<472 then (if i<468 then (if i<466 then (if i<465 then [2,1481] else [2,5,7,43]) else (if i<467 then [2,3,503] else [2,2,3,11,23])) else (if i<470 then (if i<469 then [2,3,7,73] else [2,23,67]) else (if i<471 then [2,3,3,3,59] else [2,1601]))) else (if i<476 then (if i<474 then (if i<473 then [2,2,3,271] else [2,17,97]) else (if i<475 then [2,3,19,29] else [2,11,151])) else (if i<478 then (if i<477 then [2,7,239] else [2,5,337]) else (if i<479 then [2,2,853] else [2,2,5,173]))))
private def orderFactorsBlock30 (i : ℕ) : List ℕ := (if i<488 then (if i<484 then (if i<482 then (if i<481 then [2,1733] else [2,2,3,17,17]) else (if i<483 then [2,5,349] else [2,3,11,53])) else (if i<486 then (if i<485 then [2,2,3,293] else [2,2,883]) else (if i<487 then [2,29,61] else [2,3,3,197]))) else (if i<492 then (if i<490 then (if i<489 then [2,2,7,127] else [2,3,5,7,17]) else (if i<491 then [2,2,5,179] else [2,2,3,7,43])) else (if i<494 then (if i<493 then [2,2,3,3,101] else [2,3,607]) else (if i<495 then [2,31,59] else [2,2,919]))))
private def orderFactorsBlock31 (i : ℕ) : List ℕ := (if i<504 then (if i<500 then (if i<498 then (if i<497 then [2,3,3,5,41] else [2,2,5,5,37]) else (if i<499 then [2,2,3,3,103] else [2,2,3,311])) else (if i<502 then (if i<501 then [2,1889] else [2,2,13,73]) else (if i<503 then [2,1901] else [2,5,5,7,11]))) else (if i<508 then (if i<506 then (if i<505 then [2,2,3,3,107] else [2,2,3,17,19]) else (if i<507 then [2,3,3,7,31] else [2,2,11,89])) else (if i<510 then (if i<509 then [2,37,53] else [2,3,5,131]) else (if i<511 then [2,1973] else [2,2,997]))))
private def orderFactorsBlock32 (i : ℕ) : List ℕ := (if i<515 then (if i<513 then [2,3,23,29] else (if i<514 then [2,2,17,59] else [2,7,7,41])) else (if i<516 then [2,2,3,5,67] else (if i<517 then [2,5,409] else [2,2,3,11,31])))
private def orderFactors (i : ℕ) : List ℕ := (if i<256 then (if i<128 then (if i<64 then (if i<32 then (if i<16 then orderFactorsBlock0 i else orderFactorsBlock1 i) else (if i<48 then orderFactorsBlock2 i else orderFactorsBlock3 i)) else (if i<96 then (if i<80 then orderFactorsBlock4 i else orderFactorsBlock5 i) else (if i<112 then orderFactorsBlock6 i else orderFactorsBlock7 i))) else (if i<192 then (if i<160 then (if i<144 then orderFactorsBlock8 i else orderFactorsBlock9 i) else (if i<176 then orderFactorsBlock10 i else orderFactorsBlock11 i)) else (if i<224 then (if i<208 then orderFactorsBlock12 i else orderFactorsBlock13 i) else (if i<240 then orderFactorsBlock14 i else orderFactorsBlock15 i)))) else (if i<384 then (if i<320 then (if i<288 then (if i<272 then orderFactorsBlock16 i else orderFactorsBlock17 i) else (if i<304 then orderFactorsBlock18 i else orderFactorsBlock19 i)) else (if i<352 then (if i<336 then orderFactorsBlock20 i else orderFactorsBlock21 i) else (if i<368 then orderFactorsBlock22 i else orderFactorsBlock23 i))) else (if i<448 then (if i<416 then (if i<400 then orderFactorsBlock24 i else orderFactorsBlock25 i) else (if i<432 then orderFactorsBlock26 i else orderFactorsBlock27 i)) else (if i<480 then (if i<464 then orderFactorsBlock28 i else orderFactorsBlock29 i) else (if i<496 then orderFactorsBlock30 i else (if i<512 then orderFactorsBlock31 i else orderFactorsBlock32 i))))))
private def oddDivisorWordBlock0 (i : ℕ) : ℕ := (if i<8 then (if i<4 then (if i<2 then (if i<1 then 295796736389014861424921212953716132609292102131591155777 else 105818184840072135944161927440394671802470714721312190533) else (if i<3 then 102942487262056059908342888461264682571152512643687542851 else 311121738930967749799214958193966848544924865324007035073)) else (if i<6 then (if i<5 then 1080481572304926832704937684547485679733632353353305698753 else 102706027997711132609108599729023796531053692580069659715) else (if i<7 then 301926696812507757605722951130861822298872496267397959877 else 688164210420980566724435975004036107715816856678256882369))) else (if i<12 then (if i<10 then (if i<9 then 495020397083164882587647018234946088532852549893111984451 else 305087468682947241869640260315075398494180488795814392001) else (if i<11 then 1865125298923173026908957955864938282161615671396904742977 else 1279801785103785587860040100171252780027822055855355597251)) else (if i<14 then (if i<13 then 295796713005257666869433125854039701785061308773302538433 else 519590449214437214484368350452684116800910664894733627719) else (if i<15 then 691275608016057077659785457419084333849092551188335630147 else 295796736388887330407421951611514366200026160269892014303))))
private def oddDivisorWordBlock1 (i : ℕ) : ℕ := (if i<24 then (if i<20 then (if i<18 then (if i<17 then 105822709649765734135861461274313081881734932885806527301 else 103421392689475781688316411806641492408049429540806332483) else (if i<19 then 295940478363294720081995631151780267927371153484945346753 else 99691336139062781667090682997712831783114136352064812481)) else (if i<22 then (if i<21 then 1672266562637803298204456492921495757422016973792560828483 else 302453491424067575117095213236604485235970245811733606597) else (if i<23 then 118075904295444338129279720829250914955971400613156369473 else 495024138527354555019817089173158295650006894115287757123))) else (if i<28 then (if i<26 then (if i<25 then 295892704980547070366763001622003202474681919239008645341 else 115009404960837621130839160026312162362283687423422771649) else (if i<27 then 1083498685877506998149769866060363276636891601165435539523 else 295796714100982482001678849652022010736851479295188799687)) else (if i<30 then (if i<29 then 516538927357619395753780250627722764007874847025267487051 else 1868232184314494062829061063325151073120580583066537038531) else (if i<31 then 304991709634301489319432929800141865119572964714632990929 else 2263572619592444079407050421186632715543755760684573143109))))
private def oddDivisorWordBlock2 (i : ℕ) : ℕ := (if i<40 then (if i<36 then (if i<34 then (if i<33 then 102846707204190497837666303635255621339964383259343458755 else 357383936378849246249985884484306554126029443351711174849) else (if i<35 then 99686799652252918647699335630305898170478351352019038279 else 691419278416842318035544947489316312852652927917277073475)) else (if i<38 then (if i<37 then 302309854129841792196675608893114700230898758118222860485 else 1089678042184799561740987385863717047498592978487790022743) else (if i<39 then 496128612869842396088935532073301598952358237715045290307 else 295892493976248180749557604982593023210757861868178936011))) else (if i<44 then (if i<42 then (if i<41 then 4219032463390767684714484324325498511940826991864181961421 else 102703783128341762272419555703909810220635144430145026371) else (if i<43 then 296754592870109830346864778743158913526918365756280541377 else 534932650342416607722134148782848218617802201861606617409)) else (if i<46 then (if i<45 then 102801810670296569261208006964200238698940759717249314883 else 320316665591422816643895351668848599563682931094432534763) else (if i<47 then 3048205846783239945796449690539790959572582238359328666053 else 3633572760997367409242099314028773811631168264334893477955))))
private def oddDivisorWordBlock3 (i : ℕ) : ℕ := (if i<56 then (if i<52 then (if i<50 then (if i<49 then 314905321137742385876046380846441699521198881886693560519 else 721888840074883508346253716682154611055108302116740676289) else (if i<51 then 1279658113641125984309498303897903659601493008307811274819 else 301926697908636075788338951648717602821882990837314646213)) else (if i<54 then (if i<53 then 99686016307490580942429082952081617194986201926547550273 else 495164068554395659949753579562230768218050167851669434691) else (if i<55 then 295892494889697157515803655035361611831247134815013834945 else 99686694402146517834926433949927737529075980555589530439))) else (if i<60 then (if i<58 then (if i<57 then 691183567398519721615648826596430044408310548096342709315 else 296036200509155844539623562489521174258889373695327129833) else (if i<59 then 501198257931748553272072543772251922977801103300674990447 else 1083594465989598248626214455172580291970000727245610364995)) else (if i<62 then (if i<61 then 366435204187173941090018647503879978071899700527603405015 else 105820605088077053586089905723005888366463463382327767109) else (if i<63 then 2848935044065468598960357636891083081721956110780217545411 else 295797064130757033220186891435214342073353557642886033637))))
private def oddDivisorWord (i : ℕ) : ℕ := (if i<32 then (if i<16 then oddDivisorWordBlock0 i else oddDivisorWordBlock1 i) else (if i<48 then oddDivisorWordBlock2 i else oddDivisorWordBlock3 i))
private def oddDivisor (i : ℕ) := (oddDivisorWord (i/32) >>> ((i%32)*6))%64

private abbrev slots : ℕ := 518
private def powCheck (p _ e : ℕ) := ((1 : ℕ) <<< e) % p

private lemma powCheck_eq (p k e : ℕ) (_ : e < 2^k) : powCheck p k e = 2^e%p := by
  simp [powCheck, Nat.shiftLeft_eq]
private def scan (test : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => test (start+n) && scan test start n

private lemma scan_elim {test : ℕ → Bool} {start n i : ℕ}
    (ok : scan test start n = true) (lo : start ≤ i) (hi : i < start+n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨right,earlier⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : i = start+n
    · simpa [e] using right
    · exact ih earlier (by omega)

private abbrev rVal (i : ℕ) := (entry i).1
private abbrev score (i : ℕ) := (entry i).2.1
private abbrev predScore (i : ℕ) := (entry i).2.2.1
private abbrev row (i : ℕ) := (entry i).2.2.2.toFinset
private abbrev ix (p : ℕ) := primeSlot (p/2)
private def testPrime (p : ℕ) : Prop :=
  let i := ix p
  let r := rVal i
  i<slots ∧ p∈row i ∧ 0<r ∧ r<4096 ∧ powCheck p 12 r=1 ∧ ∀l∈r.primeFactors,powCheck p 12 (r/l)≠1
private instance (p : ℕ) : Decidable (testPrime p) := by unfold testPrime; infer_instance
private def testRow (i : ℕ) : Prop :=
  646200 ≤ score i ∧ predScore i≤1000000 ∧
  score i*(∏p∈row i,(p*(p+1))) ≤ predScore i*(∏p∈row i,(p^2+1)) ∧
  (∀j∈Finset.range i,rVal j<rVal i ∧ (rVal j∣rVal i → predScore i ≤ score j)) ∧
  (∀p∈row i,0<p) ∧ 0<rVal i
private instance (i : ℕ) : Decidable (testRow i) := by unfold testRow; infer_instance
private def quickPrime (p : ℕ) : Prop :=
  let i := ix p
  let r := rVal i
  let f := orderFactors i
  i < slots ∧ p ∈ row i ∧ 0 < r ∧ r < 4096 ∧
    powCheck p 12 r = 1 ∧ f.prod = r ∧
    (∀t ∈ f,t.Prime) ∧ ∀t ∈ f,powCheck p 12 (r/t) ≠ 1
private instance (p : ℕ) : Decidable (quickPrime p) := by unfold quickPrime; infer_instance

private def witness (p : ℕ) := if p%2 = 0 then 2 else oddDivisor (p/2)
private def quickCase (p : ℕ) : Prop :=
  p ≤ 2 ∨ (1 < witness p ∧ witness p < p ∧ witness p ∣ p) ∨ quickPrime p
private instance (p : ℕ) : Decidable (quickCase p) := by unfold quickCase; infer_instance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase0 : scan (fun i => decide (quickCase i)) 0 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase1 : scan (fun i => decide (quickCase i)) 64 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase2 : scan (fun i => decide (quickCase i)) 128 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase3 : scan (fun i => decide (quickCase i)) 192 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase4 : scan (fun i => decide (quickCase i)) 256 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase5 : scan (fun i => decide (quickCase i)) 320 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase6 : scan (fun i => decide (quickCase i)) 384 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase7 : scan (fun i => decide (quickCase i)) 448 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase8 : scan (fun i => decide (quickCase i)) 512 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase9 : scan (fun i => decide (quickCase i)) 576 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase10 : scan (fun i => decide (quickCase i)) 640 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase11 : scan (fun i => decide (quickCase i)) 704 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase12 : scan (fun i => decide (quickCase i)) 768 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase13 : scan (fun i => decide (quickCase i)) 832 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase14 : scan (fun i => decide (quickCase i)) 896 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase15 : scan (fun i => decide (quickCase i)) 960 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase16 : scan (fun i => decide (quickCase i)) 1024 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase17 : scan (fun i => decide (quickCase i)) 1088 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase18 : scan (fun i => decide (quickCase i)) 1152 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase19 : scan (fun i => decide (quickCase i)) 1216 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase20 : scan (fun i => decide (quickCase i)) 1280 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase21 : scan (fun i => decide (quickCase i)) 1344 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase22 : scan (fun i => decide (quickCase i)) 1408 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase23 : scan (fun i => decide (quickCase i)) 1472 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase24 : scan (fun i => decide (quickCase i)) 1536 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase25 : scan (fun i => decide (quickCase i)) 1600 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase26 : scan (fun i => decide (quickCase i)) 1664 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase27 : scan (fun i => decide (quickCase i)) 1728 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase28 : scan (fun i => decide (quickCase i)) 1792 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase29 : scan (fun i => decide (quickCase i)) 1856 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase30 : scan (fun i => decide (quickCase i)) 1920 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase31 : scan (fun i => decide (quickCase i)) 1984 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase32 : scan (fun i => decide (quickCase i)) 2048 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase33 : scan (fun i => decide (quickCase i)) 2112 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase34 : scan (fun i => decide (quickCase i)) 2176 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase35 : scan (fun i => decide (quickCase i)) 2240 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase36 : scan (fun i => decide (quickCase i)) 2304 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase37 : scan (fun i => decide (quickCase i)) 2368 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase38 : scan (fun i => decide (quickCase i)) 2432 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase39 : scan (fun i => decide (quickCase i)) 2496 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase40 : scan (fun i => decide (quickCase i)) 2560 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase41 : scan (fun i => decide (quickCase i)) 2624 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase42 : scan (fun i => decide (quickCase i)) 2688 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase43 : scan (fun i => decide (quickCase i)) 2752 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase44 : scan (fun i => decide (quickCase i)) 2816 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase45 : scan (fun i => decide (quickCase i)) 2880 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase46 : scan (fun i => decide (quickCase i)) 2944 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase47 : scan (fun i => decide (quickCase i)) 3008 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase48 : scan (fun i => decide (quickCase i)) 3072 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase49 : scan (fun i => decide (quickCase i)) 3136 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase50 : scan (fun i => decide (quickCase i)) 3200 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase51 : scan (fun i => decide (quickCase i)) 3264 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase52 : scan (fun i => decide (quickCase i)) 3328 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase53 : scan (fun i => decide (quickCase i)) 3392 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase54 : scan (fun i => decide (quickCase i)) 3456 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase55 : scan (fun i => decide (quickCase i)) 3520 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase56 : scan (fun i => decide (quickCase i)) 3584 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase57 : scan (fun i => decide (quickCase i)) 3648 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase58 : scan (fun i => decide (quickCase i)) 3712 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase59 : scan (fun i => decide (quickCase i)) 3776 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase60 : scan (fun i => decide (quickCase i)) 3840 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase61 : scan (fun i => decide (quickCase i)) 3904 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase62 : scan (fun i => decide (quickCase i)) 3968 64=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeCase63 : scan (fun i => decide (quickCase i)) 4032 64=true := by decide +kernel
private lemma primeCaseAll (i : ℕ) (bound : i<4096) : quickCase i := by
  by_cases cut32 : i<2048
  · by_cases cut16 : i<1024
    · by_cases cut8 : i<512
      · by_cases cut4 : i<256
        · by_cases cut2 : i<128
          · by_cases cut1 : i<64
            · exact of_decide_eq_true (scan_elim primeCase0 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase1 (by omega) (by omega))
          · by_cases cut3 : i<192
            · exact of_decide_eq_true (scan_elim primeCase2 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase3 (by omega) (by omega))
        · by_cases cut6 : i<384
          · by_cases cut5 : i<320
            · exact of_decide_eq_true (scan_elim primeCase4 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase5 (by omega) (by omega))
          · by_cases cut7 : i<448
            · exact of_decide_eq_true (scan_elim primeCase6 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase7 (by omega) (by omega))
      · by_cases cut12 : i<768
        · by_cases cut10 : i<640
          · by_cases cut9 : i<576
            · exact of_decide_eq_true (scan_elim primeCase8 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase9 (by omega) (by omega))
          · by_cases cut11 : i<704
            · exact of_decide_eq_true (scan_elim primeCase10 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase11 (by omega) (by omega))
        · by_cases cut14 : i<896
          · by_cases cut13 : i<832
            · exact of_decide_eq_true (scan_elim primeCase12 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase13 (by omega) (by omega))
          · by_cases cut15 : i<960
            · exact of_decide_eq_true (scan_elim primeCase14 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase15 (by omega) (by omega))
    · by_cases cut24 : i<1536
      · by_cases cut20 : i<1280
        · by_cases cut18 : i<1152
          · by_cases cut17 : i<1088
            · exact of_decide_eq_true (scan_elim primeCase16 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase17 (by omega) (by omega))
          · by_cases cut19 : i<1216
            · exact of_decide_eq_true (scan_elim primeCase18 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase19 (by omega) (by omega))
        · by_cases cut22 : i<1408
          · by_cases cut21 : i<1344
            · exact of_decide_eq_true (scan_elim primeCase20 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase21 (by omega) (by omega))
          · by_cases cut23 : i<1472
            · exact of_decide_eq_true (scan_elim primeCase22 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase23 (by omega) (by omega))
      · by_cases cut28 : i<1792
        · by_cases cut26 : i<1664
          · by_cases cut25 : i<1600
            · exact of_decide_eq_true (scan_elim primeCase24 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase25 (by omega) (by omega))
          · by_cases cut27 : i<1728
            · exact of_decide_eq_true (scan_elim primeCase26 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase27 (by omega) (by omega))
        · by_cases cut30 : i<1920
          · by_cases cut29 : i<1856
            · exact of_decide_eq_true (scan_elim primeCase28 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase29 (by omega) (by omega))
          · by_cases cut31 : i<1984
            · exact of_decide_eq_true (scan_elim primeCase30 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase31 (by omega) (by omega))
  · by_cases cut48 : i<3072
    · by_cases cut40 : i<2560
      · by_cases cut36 : i<2304
        · by_cases cut34 : i<2176
          · by_cases cut33 : i<2112
            · exact of_decide_eq_true (scan_elim primeCase32 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase33 (by omega) (by omega))
          · by_cases cut35 : i<2240
            · exact of_decide_eq_true (scan_elim primeCase34 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase35 (by omega) (by omega))
        · by_cases cut38 : i<2432
          · by_cases cut37 : i<2368
            · exact of_decide_eq_true (scan_elim primeCase36 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase37 (by omega) (by omega))
          · by_cases cut39 : i<2496
            · exact of_decide_eq_true (scan_elim primeCase38 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase39 (by omega) (by omega))
      · by_cases cut44 : i<2816
        · by_cases cut42 : i<2688
          · by_cases cut41 : i<2624
            · exact of_decide_eq_true (scan_elim primeCase40 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase41 (by omega) (by omega))
          · by_cases cut43 : i<2752
            · exact of_decide_eq_true (scan_elim primeCase42 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase43 (by omega) (by omega))
        · by_cases cut46 : i<2944
          · by_cases cut45 : i<2880
            · exact of_decide_eq_true (scan_elim primeCase44 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase45 (by omega) (by omega))
          · by_cases cut47 : i<3008
            · exact of_decide_eq_true (scan_elim primeCase46 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase47 (by omega) (by omega))
    · by_cases cut56 : i<3584
      · by_cases cut52 : i<3328
        · by_cases cut50 : i<3200
          · by_cases cut49 : i<3136
            · exact of_decide_eq_true (scan_elim primeCase48 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase49 (by omega) (by omega))
          · by_cases cut51 : i<3264
            · exact of_decide_eq_true (scan_elim primeCase50 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase51 (by omega) (by omega))
        · by_cases cut54 : i<3456
          · by_cases cut53 : i<3392
            · exact of_decide_eq_true (scan_elim primeCase52 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase53 (by omega) (by omega))
          · by_cases cut55 : i<3520
            · exact of_decide_eq_true (scan_elim primeCase54 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase55 (by omega) (by omega))
      · by_cases cut60 : i<3840
        · by_cases cut58 : i<3712
          · by_cases cut57 : i<3648
            · exact of_decide_eq_true (scan_elim primeCase56 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase57 (by omega) (by omega))
          · by_cases cut59 : i<3776
            · exact of_decide_eq_true (scan_elim primeCase58 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase59 (by omega) (by omega))
        · by_cases cut62 : i<3968
          · by_cases cut61 : i<3904
            · exact of_decide_eq_true (scan_elim primeCase60 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase61 (by omega) (by omega))
          · by_cases cut63 : i<4032
            · exact of_decide_eq_true (scan_elim primeCase62 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim primeCase63 (by omega) (by omega))
private lemma primeCertAll (p : ℕ) (small : p < 4096) (pp : p.Prime) (p2 : p ≠ 2) : testPrime p := by
  rcases primeCaseAll p small with low | ⟨lt,hi,dv⟩ | hb
  · have := pp.two_le
    omega
  · rcases (Nat.dvd_prime pp).1 dv with h | h <;> omega
  · obtain ⟨slot,mem,pos,ub,yes,fac,prime,cert⟩ := hb
    refine ⟨slot,mem,pos,ub,yes,?_⟩
    intro t hm
    obtain ⟨tp,dv,_⟩ := Nat.mem_primeFactors.mp hm
    apply cert
    exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp tp)
      (fun q h => Nat.prime_iff.mp (prime q h)) (fac.symm ▸ dv)
private def eligible (i e : ℕ) : Prop :=
  e < rVal i → ordSlot e < slots → predScore i ≤ score (ordSlot e)
private instance (i e : ℕ) : Decidable (eligible i e) := by unfold eligible; infer_instance
private def fastRow (i : ℕ) : Prop :=
  646200 ≤ score i ∧ predScore i ≤ 1000000 ∧
  score i*(∏p∈row i,(p*(p+1))) ≤ predScore i*(∏p∈row i,(p^2+1)) ∧
  (∀p∈row i,0 < p) ∧ 0 < rVal i ∧ rVal i < 4096 ∧ ordSlot (rVal i)=i ∧
  (i+1 < slots → rVal i < rVal (i+1)) ∧
  scan (fun d => decide (d ∣ rVal i → eligible i d ∧ eligible i (rVal i/d))) 1 64 = true
private instance (i : ℕ) : Decidable (fastRow i) := by unfold fastRow; infer_instance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert0 : scan (fun i => decide (fastRow i)) 0 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert1 : scan (fun i => decide (fastRow i)) 8 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert2 : scan (fun i => decide (fastRow i)) 16 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert3 : scan (fun i => decide (fastRow i)) 24 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert4 : scan (fun i => decide (fastRow i)) 32 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert5 : scan (fun i => decide (fastRow i)) 40 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert6 : scan (fun i => decide (fastRow i)) 48 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert7 : scan (fun i => decide (fastRow i)) 56 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert8 : scan (fun i => decide (fastRow i)) 64 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert9 : scan (fun i => decide (fastRow i)) 72 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert10 : scan (fun i => decide (fastRow i)) 80 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert11 : scan (fun i => decide (fastRow i)) 88 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert12 : scan (fun i => decide (fastRow i)) 96 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert13 : scan (fun i => decide (fastRow i)) 104 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert14 : scan (fun i => decide (fastRow i)) 112 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert15 : scan (fun i => decide (fastRow i)) 120 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert16 : scan (fun i => decide (fastRow i)) 128 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert17 : scan (fun i => decide (fastRow i)) 136 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert18 : scan (fun i => decide (fastRow i)) 144 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert19 : scan (fun i => decide (fastRow i)) 152 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert20 : scan (fun i => decide (fastRow i)) 160 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert21 : scan (fun i => decide (fastRow i)) 168 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert22 : scan (fun i => decide (fastRow i)) 176 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert23 : scan (fun i => decide (fastRow i)) 184 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert24 : scan (fun i => decide (fastRow i)) 192 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert25 : scan (fun i => decide (fastRow i)) 200 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert26 : scan (fun i => decide (fastRow i)) 208 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert27 : scan (fun i => decide (fastRow i)) 216 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert28 : scan (fun i => decide (fastRow i)) 224 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert29 : scan (fun i => decide (fastRow i)) 232 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert30 : scan (fun i => decide (fastRow i)) 240 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert31 : scan (fun i => decide (fastRow i)) 248 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert32 : scan (fun i => decide (fastRow i)) 256 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert33 : scan (fun i => decide (fastRow i)) 264 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert34 : scan (fun i => decide (fastRow i)) 272 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert35 : scan (fun i => decide (fastRow i)) 280 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert36 : scan (fun i => decide (fastRow i)) 288 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert37 : scan (fun i => decide (fastRow i)) 296 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert38 : scan (fun i => decide (fastRow i)) 304 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert39 : scan (fun i => decide (fastRow i)) 312 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert40 : scan (fun i => decide (fastRow i)) 320 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert41 : scan (fun i => decide (fastRow i)) 328 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert42 : scan (fun i => decide (fastRow i)) 336 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert43 : scan (fun i => decide (fastRow i)) 344 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert44 : scan (fun i => decide (fastRow i)) 352 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert45 : scan (fun i => decide (fastRow i)) 360 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert46 : scan (fun i => decide (fastRow i)) 368 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert47 : scan (fun i => decide (fastRow i)) 376 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert48 : scan (fun i => decide (fastRow i)) 384 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert49 : scan (fun i => decide (fastRow i)) 392 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert50 : scan (fun i => decide (fastRow i)) 400 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert51 : scan (fun i => decide (fastRow i)) 408 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert52 : scan (fun i => decide (fastRow i)) 416 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert53 : scan (fun i => decide (fastRow i)) 424 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert54 : scan (fun i => decide (fastRow i)) 432 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert55 : scan (fun i => decide (fastRow i)) 440 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert56 : scan (fun i => decide (fastRow i)) 448 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert57 : scan (fun i => decide (fastRow i)) 456 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert58 : scan (fun i => decide (fastRow i)) 464 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert59 : scan (fun i => decide (fastRow i)) 472 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert60 : scan (fun i => decide (fastRow i)) 480 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert61 : scan (fun i => decide (fastRow i)) 488 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert62 : scan (fun i => decide (fastRow i)) 496 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert63 : scan (fun i => decide (fastRow i)) 504 8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma fastRowCert64 : scan (fun i => decide (fastRow i)) 512 6=true := by decide +kernel
private lemma fastRowCertAll (i : ℕ) (bound : i<518) : fastRow i := by
  by_cases cut32 : i<256
  · by_cases cut16 : i<128
    · by_cases cut8 : i<64
      · by_cases cut4 : i<32
        · by_cases cut2 : i<16
          · by_cases cut1 : i<8
            · exact of_decide_eq_true (scan_elim fastRowCert0 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert1 (by omega) (by omega))
          · by_cases cut3 : i<24
            · exact of_decide_eq_true (scan_elim fastRowCert2 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert3 (by omega) (by omega))
        · by_cases cut6 : i<48
          · by_cases cut5 : i<40
            · exact of_decide_eq_true (scan_elim fastRowCert4 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert5 (by omega) (by omega))
          · by_cases cut7 : i<56
            · exact of_decide_eq_true (scan_elim fastRowCert6 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert7 (by omega) (by omega))
      · by_cases cut12 : i<96
        · by_cases cut10 : i<80
          · by_cases cut9 : i<72
            · exact of_decide_eq_true (scan_elim fastRowCert8 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert9 (by omega) (by omega))
          · by_cases cut11 : i<88
            · exact of_decide_eq_true (scan_elim fastRowCert10 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert11 (by omega) (by omega))
        · by_cases cut14 : i<112
          · by_cases cut13 : i<104
            · exact of_decide_eq_true (scan_elim fastRowCert12 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert13 (by omega) (by omega))
          · by_cases cut15 : i<120
            · exact of_decide_eq_true (scan_elim fastRowCert14 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert15 (by omega) (by omega))
    · by_cases cut24 : i<192
      · by_cases cut20 : i<160
        · by_cases cut18 : i<144
          · by_cases cut17 : i<136
            · exact of_decide_eq_true (scan_elim fastRowCert16 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert17 (by omega) (by omega))
          · by_cases cut19 : i<152
            · exact of_decide_eq_true (scan_elim fastRowCert18 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert19 (by omega) (by omega))
        · by_cases cut22 : i<176
          · by_cases cut21 : i<168
            · exact of_decide_eq_true (scan_elim fastRowCert20 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert21 (by omega) (by omega))
          · by_cases cut23 : i<184
            · exact of_decide_eq_true (scan_elim fastRowCert22 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert23 (by omega) (by omega))
      · by_cases cut28 : i<224
        · by_cases cut26 : i<208
          · by_cases cut25 : i<200
            · exact of_decide_eq_true (scan_elim fastRowCert24 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert25 (by omega) (by omega))
          · by_cases cut27 : i<216
            · exact of_decide_eq_true (scan_elim fastRowCert26 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert27 (by omega) (by omega))
        · by_cases cut30 : i<240
          · by_cases cut29 : i<232
            · exact of_decide_eq_true (scan_elim fastRowCert28 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert29 (by omega) (by omega))
          · by_cases cut31 : i<248
            · exact of_decide_eq_true (scan_elim fastRowCert30 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert31 (by omega) (by omega))
  · by_cases cut48 : i<384
    · by_cases cut40 : i<320
      · by_cases cut36 : i<288
        · by_cases cut34 : i<272
          · by_cases cut33 : i<264
            · exact of_decide_eq_true (scan_elim fastRowCert32 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert33 (by omega) (by omega))
          · by_cases cut35 : i<280
            · exact of_decide_eq_true (scan_elim fastRowCert34 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert35 (by omega) (by omega))
        · by_cases cut38 : i<304
          · by_cases cut37 : i<296
            · exact of_decide_eq_true (scan_elim fastRowCert36 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert37 (by omega) (by omega))
          · by_cases cut39 : i<312
            · exact of_decide_eq_true (scan_elim fastRowCert38 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert39 (by omega) (by omega))
      · by_cases cut44 : i<352
        · by_cases cut42 : i<336
          · by_cases cut41 : i<328
            · exact of_decide_eq_true (scan_elim fastRowCert40 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert41 (by omega) (by omega))
          · by_cases cut43 : i<344
            · exact of_decide_eq_true (scan_elim fastRowCert42 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert43 (by omega) (by omega))
        · by_cases cut46 : i<368
          · by_cases cut45 : i<360
            · exact of_decide_eq_true (scan_elim fastRowCert44 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert45 (by omega) (by omega))
          · by_cases cut47 : i<376
            · exact of_decide_eq_true (scan_elim fastRowCert46 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert47 (by omega) (by omega))
    · by_cases cut56 : i<448
      · by_cases cut52 : i<416
        · by_cases cut50 : i<400
          · by_cases cut49 : i<392
            · exact of_decide_eq_true (scan_elim fastRowCert48 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert49 (by omega) (by omega))
          · by_cases cut51 : i<408
            · exact of_decide_eq_true (scan_elim fastRowCert50 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert51 (by omega) (by omega))
        · by_cases cut54 : i<432
          · by_cases cut53 : i<424
            · exact of_decide_eq_true (scan_elim fastRowCert52 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert53 (by omega) (by omega))
          · by_cases cut55 : i<440
            · exact of_decide_eq_true (scan_elim fastRowCert54 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert55 (by omega) (by omega))
      · by_cases cut60 : i<480
        · by_cases cut58 : i<464
          · by_cases cut57 : i<456
            · exact of_decide_eq_true (scan_elim fastRowCert56 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert57 (by omega) (by omega))
          · by_cases cut59 : i<472
            · exact of_decide_eq_true (scan_elim fastRowCert58 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert59 (by omega) (by omega))
        · by_cases cut62 : i<496
          · by_cases cut61 : i<488
            · exact of_decide_eq_true (scan_elim fastRowCert60 (by omega) (by omega))
            · exact of_decide_eq_true (scan_elim fastRowCert61 (by omega) (by omega))
          · by_cases cut63 : i<504
            · exact of_decide_eq_true (scan_elim fastRowCert62 (by omega) (by omega))
            · by_cases cut64 : i<512
              · exact of_decide_eq_true (scan_elim fastRowCert63 (by omega) (by omega))
              · exact of_decide_eq_true (scan_elim fastRowCert64 (by omega) (by omega))
private lemma row_sorted {i j : ℕ} (ok : i < slots) (lt : j < i) : rVal j < rVal i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have step :=  (fastRowCertAll i (Nat.lt_trans (Nat.lt_succ_self i) ok)).2.2.2.2.2.2.2.1 ok
    by_cases eq : j=i
    · simpa [eq] using step
    · exact (ih (by omega) (by omega)).trans step

private lemma rowCertAll (i : ℕ) (ok : i < slots) : testRow i := by
  obtain ⟨lo,hi,prod,pos,rp,small,_,_,checks⟩ := fastRowCertAll i ok
  refine ⟨lo,hi,prod,?_,pos,rp⟩
  intro j jm
  have lt := Finset.mem_range.mp jm
  have jv : j < slots := by omega
  have jr := row_sorted ok lt
  refine ⟨jr,?_⟩
  intro div
  obtain ⟨_,_,_,_,jp,_,map,_,_⟩ := fastRowCertAll j jv
  have tested (d : ℕ) (ld : 0 < d) (hd : d ≤ 64) (dv : d ∣ rVal i) : eligible i d ∧ eligible i (rVal i/d) :=
    (of_decide_eq_true (scan_elim checks ld (by omega : d < 1+64))) dv
  have ed : eligible i (rVal j) := by
    by_cases low : rVal j ≤ 64
    · exact (tested _ jp low div).1
    · let d := rVal i / rVal j
      have eq : rVal j*d=rVal i := Nat.mul_div_cancel' div
      have dp : 0 < d := Nat.div_pos jr.le jp
      have dl : d ≤ 64 := by by_contra! large; nlinarith only [eq,small,Nat.mul_le_mul (by omega : 65 ≤ rVal j) large]
      have dv : d ∣ rVal i := eq ▸ dvd_mul_left _ _
      have back : rVal i/d=rVal j := by rw [←eq,Nat.mul_div_cancel _ dp]
      exact back ▸ (tested d dp dl dv).2
  unfold eligible at ed
  rw [map] at ed
  exact ed jr jv

private def adj (p : ℕ) : ℚ := ((p:ℚ)^2+1)/((p:ℚ)*((p:ℚ)+1))
private lemma adj_nonneg (p : ℕ) : 0 ≤ adj p := by dsimp [adj]; positivity
private lemma adj_le_one {p : ℕ} (hp : 1 ≤ p) : adj p ≤ 1 := by
  have h : (1:ℚ) ≤ p := by exact_mod_cast hp
  dsimp [adj]; apply (div_le_one (by positivity)).mpr; nlinarith

private lemma small_slot {p : ℕ} (pp : p.Prime) (p2 : p≠2) (small : p < 4096) :
    ix p < slots ∧ p∈row (ix p) ∧ ordTwo p=rVal (ix p) := by
  obtain ⟨valid,mem,rp,ub,yes,no⟩ := primeCertAll p small pp p2
  rw [powCheck_eq _ _ _ ub] at yes
  refine ⟨valid,mem,orderOf_eq_of_pow_and_pow_div_prime rp ?_ ?_⟩
  · have eq : 2^(rVal (ix p)) ≡ 1 [MOD p] := by change _=1%p; rw [Nat.mod_eq_of_lt pp.one_lt]; exact yes
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ p).mpr eq
  · intro l lp ld eq
    apply no l (Nat.mem_primeFactors.mpr ⟨lp,ld,rp.ne'⟩)
    rw [powCheck_eq _ _ _ (lt_of_le_of_lt (Nat.div_le_self ..) ub)]
    have eqn : (2^(rVal (ix p)/l):ℕ) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using eq)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt pp.one_lt] using eqn

private abbrev value (i : ℕ) : ℚ := (score i:ℚ)/1000000
private abbrev weight (i : ℕ) : ℚ := ∏p∈row i,adj p
private lemma step_bound {i : ℕ} (v : i < slots) :
    value i ≤ ((predScore i:ℚ)/1000000)*weight i := by
  obtain ⟨_,_,ct,_,pr,_⟩ := rowCertAll i v
  let N := ∏p∈row i,(p^2+1)
  let D := ∏p∈row i,(p*(p+1))
  have pos : 0 < D := Finset.prod_pos (fun p m => Nat.mul_pos (pr p m) (Nat.succ_pos p))
  have rr : weight i=(N:ℚ)/D := by simp only [weight,adj,N,D,Finset.prod_div_distrib,Nat.cast_prod,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_one]
  have bound : (score i:ℚ)*D ≤ (predScore i:ℚ)*N := by exact_mod_cast ct
  have dr : (0:ℚ) < D := by exact_mod_cast pos
  rw [rr]
  dsimp only [value]
  field_simp
  linarith only [bound]

private lemma chain_small_aux (T : Finset ℕ) (ok : ∀i∈T,i < slots)
    (c : ∀i∈T,∀j∈T,rVal i ∣ rVal j ∨ rVal j ∣ rVal i) (ne : T.Nonempty) :
    value (T.max' ne) ≤ ∏j∈T,weight j := by
  classical
  let i := T.max' ne
  have im : i∈T := Finset.max'_mem _ _
  have ci := rowCertAll i (ok i im)
  let U := T.erase i
  have sub : U⊆T := Finset.erase_subset ..
  have ws : 0 ≤ weight i := Finset.prod_nonneg fun p _ => adj_nonneg p
  change value i ≤ _
  rw [←Finset.mul_prod_erase T weight im,mul_comm (weight i)]
  apply (step_bound (ok i im)).trans
  apply mul_le_mul_of_nonneg_right _ ws
  by_cases un : U.Nonempty
  · let j := U.max' un
    have jm : j∈U := Finset.max'_mem _ _
    have less : j < i := lt_of_le_of_ne (Finset.le_max' T j (sub jm)) (Finset.mem_erase.mp jm).1
    obtain ⟨lt,step⟩ := ci.2.2.2.1 j (Finset.mem_range.mpr less)
    have pos : 0 < rVal j := (rowCertAll j (ok j (sub jm))).2.2.2.2.2
    have div := (c j (sub jm) i im).resolve_right (fun d => (not_le_of_gt lt) (Nat.le_of_dvd pos d))
    have le : (predScore i:ℚ)/1000000 ≤ value j := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast step div) (by norm_num)
    exact le.trans (chain_small_aux U (fun t m => ok t (sub m))
      (fun t m u n => c t (sub m) u (sub n)) un)
  · change _ ≤ ∏j∈U,weight j
    rw [Finset.not_nonempty_iff_eq_empty.mp un,Finset.prod_empty]
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast ci.2.1)
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem im

private lemma small_chain (S : Finset ℕ) (c : chain S)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ p < 4096) :
    (6462:ℚ)/10000 ≤ ∏p∈S,adj p := by
  classical
  let T := S.image ix
  have get (p) (m : p∈S) : ix p < slots ∧ p∈row (ix p) ∧ ordTwo p=rVal (ix p) := small_slot (data p m).1 (data p m).2.1 (data p m).2.2
  have ok : ∀i∈T,i < slots := by
    intro i im; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp im; exact (get p pm).1
  have nested : ∀i∈T,∀j∈T,rVal i ∣ rVal j ∨ rVal j ∣ rVal i := by
    intro i im j jm
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp im
    obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp jm
    rw [←(get p pm).2.2,←(get q qm).2.2]
    exact c p pm q qm
  have floor : (6462:ℚ)/10000 ≤ ∏j∈T,weight j := by
    by_cases ne : T.Nonempty
    · have l := (rowCertAll _ (ok _ (Finset.max'_mem T ne))).1
      have lr : (646200:ℚ) ≤ score (T.max' ne) := by exact_mod_cast l
      exact (show (6462:ℚ)/10000 ≤ value (T.max' ne) by dsimp [value]; linarith).trans
        (chain_small_aux T ok nested ne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.prod_empty]; norm_num
  apply floor.trans
  rw [←Finset.prod_fiberwise_of_maps_to (t:=T) (g:=ix) (fun p m => Finset.mem_image_of_mem ix m)]
  apply Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun p _ => adj_nonneg p)
  intro i im
  have sub : (S.filter (fun p => ix p=i))⊆row i := by
    intro p m
    obtain ⟨pm,eq⟩ := Finset.mem_filter.mp m
    exact eq ▸ (get p pm).2.1
  exact Finset.prod_le_prod_of_subset_of_le_one sub (fun p _ => adj_nonneg p)
    (fun p pm _ => adj_le_one ((rowCertAll i (ok i im)).2.2.2.2.1 p pm))

private lemma inverse_product_loss (S : Finset ℕ) (w : ℕ → ℕ) :
    1-(∑ p∈S,1/((w p:ℚ)+1)) ≤ ∏ p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S np ih =>
    rw [Finset.sum_insert np,Finset.prod_insert np]
    let s := ∑q∈S,1/((w q:ℚ)+1)
    have nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have z := mul_le_mul_of_nonneg_left ih (by positivity : 0≤(w p:ℚ)/((w p:ℚ)+1))
    have r : (w p:ℚ)/((w p:ℚ)+1)=1-1/((w p:ℚ)+1) := by field_simp; ring
    apply le_trans _ z
    rw [r]
    change 1-(1/((w p:ℚ)+1)+s)≤_
    nlinarith [mul_nonneg nn (by positivity : 0≤1/((w p:ℚ)+1))]

private lemma odd_square_loss (S : Finset ℕ) (w : ℕ → ℕ) {t : ℕ} (ht : 0<t)
    (odd : ∀ p ∈ S, Odd p) (cut : ∀ p ∈ S, 2*t+1≤p)
    (sq : ∀ p ∈ S, p^2≤w p) :
    (∑ p ∈ S, 1/((w p:ℚ)+1)) ≤ 1/(4*(t:ℚ)) := by
  classical
  let b := fun p : ℕ => p/2-t
  let u := fun i : ℕ => 1/(4*((t:ℚ)+i))
  have shape (p : ℕ) (sp : p∈S) : p=2*(t+b p)+1 := by
    obtain ⟨m,hm⟩ := odd p sp
    have := cut p sp
    dsimp [b]
    omega
  have inj : Set.InjOn b (S:Set ℕ) := by
    intro p hp q hq e
    rw [shape p hp,e,←shape q hq]
  have dec (i : ℕ) : 0≤u i-u (i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have point (p : ℕ) (sp : p∈S) : 1/((w p:ℚ)+1) ≤ u (b p)-u (b p+1) := by
    let v : ℚ := (t:ℚ)+b p
    have vp : 0<v := by dsimp [v]; positivity
    have q : (p:ℚ) = 2*v+1 := by dsimp [v]; exact_mod_cast shape p sp
    have le : (p:ℚ)^2≤w p := by exact_mod_cast sq p sp
    calc
      _ ≤ 1/(4*v*(v+1)) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [q,le])
      _ = _ := by
        change 1/(4*v*(v+1))=1/(4*v)-1/(4*((t:ℚ)+((b p+1:ℕ):ℚ)))
        rw [Nat.cast_add,Nat.cast_one,←add_assoc]
        change 1/(4*v*(v+1))=1/(4*v)-1/(4*(v+1))
        field_simp; ring
  let B := S.image b
  let m := B.sup id+1
  have sub : B ⊆ Finset.range m := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have tel (n : ℕ) : (∑ i ∈ Finset.range n, (u i-u (i+1)))=u 0-u n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  calc
    _ ≤ ∑ p ∈ S, (u (b p)-u (b p+1)) := Finset.sum_le_sum point
    _ = ∑ i ∈ B, (u i-u (i+1)) := (Finset.sum_image (f:=fun i => u i-u (i+1)) inj).symm
    _ ≤ ∑ i ∈ Finset.range m, (u i-u (i+1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => dec i)
    _ ≤ _ := by rw [tel]; have : 0≤u m := by dsimp [u]; positivity
                simpa [u] using sub_le_self (u 0) this

private lemma odd_inverse_product_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let w := fun p : ℕ => p^n.factorization p
    let V := ∏ p∈n.primeFactors.erase 2,(w p:ℚ)/((w p:ℚ)+1)
    V ≤ (1+1/(2:ℚ)^n.factorization 2)/2 ∧ V≤3/4 := by
  classical
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  let V := ∏ p∈n.primeFactors.erase 2,f p
  have num : (∏ p∈n.primeFactors,(w p:ℚ))=n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq h.2.ne'
  have den : (∏ p∈n.primeFactors,((w p:ℚ)+1))=2*n := by
    simpa only [add_comm] using (show (∏p∈n.primeFactors,(1+(w p:ℚ)))=2*n by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R4.balance_eq h)
  have bal : (∏ p∈n.primeFactors,f p)=1/2 := by
    rw [show (∏ p∈n.primeFactors,f p)=(∏ p∈n.primeFactors,(w p:ℚ))/(∏ p∈n.primeFactors,((w p:ℚ)+1)) from Finset.prod_div_distrib ..,num,den]
    have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
    field_simp
  change V ≤ _ ∧ V ≤ _
  by_cases h2 : 2∈n.primeFactors
  · have epos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors h2)
    have wn : 2 ≤ w 2 := Nat.le_self_pow (by omega) _
    have wr : (2:ℚ) ≤ w 2 := by exact_mod_cast wn
    have wp : (0:ℚ)<w 2 := by linarith
    rw [←Finset.mul_prod_erase _ _ h2] at bal
    change (w 2:ℚ)/((w 2:ℚ)+1)*V = 1/2 at bal
    have veq : V=(1+1/(w 2:ℚ))/2 := by
      field_simp at bal ⊢
      linarith
    rw [veq]
    exact ⟨by simp [w],by have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) wr; linarith⟩
  · have v : V=1/2 := by simpa [V,Finset.erase_eq_of_notMem h2] using bal
    rw [v]
    constructor
    · linarith [show 0≤1/(2:ℚ)^n.factorization 2 by positivity]
    · norm_num


private def squareInverse (p : ℕ) : ℚ := (p:ℚ)^2/((p:ℚ)^2+1)


private lemma square_inverse_lower (P : Finset ℕ) (odd : ∀ p∈P, p.Prime ∧ p≠2) :
    (8198:ℚ)/10000 ≤ ∏p∈P, squareInverse p := by
  classical
  let C := (Finset.range 101).filter (fun p => p.Prime ∧ p≠2)
  let A := P.filter (fun p => p<101)
  let B := P.filter (fun p => ¬p<101)
  have sub : A ⊆ C := fun p m => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp m).2,odd p (Finset.mem_filter.mp m).1⟩
  have le := Finset.prod_le_prod_of_subset_of_le_one (f:=squareInverse) sub
    (fun p _ => by dsimp [squareInverse]; positivity)
    (fun p _ _ => by dsimp [squareInverse]; apply (div_le_one (by positivity)).mpr; linarith)
  have tail := odd_square_loss B (fun p => p^2) (t:=50) (by decide)
    (fun p m => (odd p (Finset.mem_filter.mp m).1).1.odd_of_ne_two (odd p (Finset.mem_filter.mp m).1).2)
    (fun p m => by have := (Finset.mem_filter.mp m).2; omega) (fun _ _ => le_rfl)
  have inv := inverse_product_loss B (fun p => p^2)
  push_cast at inv tail
  have b : (199:ℚ)/200 ≤ ∏p∈B,squareInverse p := by dsimp [squareInverse]; linarith
  have cert : (8198:ℚ)/10000 ≤ (∏p∈C,squareInverse p)*(199/200) := by decide +kernel
  exact cert.trans ((mul_le_mul le b (by norm_num) (Finset.prod_nonneg (fun p _ => by dsimp [squareInverse]; positivity))).trans_eq
    (Finset.prod_filter_mul_prod_filter_not ..))

private abbrev simpleOddPrimes (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)

private lemma square_model_on (n : ℕ) (hn : n≠0) (O : Finset ℕ) (sub : O ⊆ n.primeFactors.erase 2) :
    (∏p∈O,squareInverse p)*(∏p∈O.filter (fun p => n.factorization p=1),adj p) ≤
      ∏p∈O,((p^n.factorization p:ℕ):ℚ)/(((p^n.factorization p:ℕ):ℚ)+1) := by
  classical
  let S := O.filter (fun p => n.factorization p=1)
  let w := fun p : ℕ => p^n.factorization p
  have odd (p : ℕ) (m : p∈O) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2,(Finset.mem_erase.mp (sub m)).1⟩
  have factor : (∏p∈O,squareInverse p)*(∏p∈S,adj p) ≤
      ∏p∈O,(w p:ℚ)/((w p:ℚ)+1) := by
    change _*(∏p∈O.filter _, _)≤_
    rw [Finset.prod_filter,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p m
      split_ifs <;> dsimp [squareInverse,adj] <;> positivity
    · intro p m
      have pp := (odd p m).1
      have pr : (0:ℚ)<p := by exact_mod_cast pp.pos
      by_cases e : n.factorization p=1
      · simp only [e,if_true,w,pow_one]
        dsimp [squareInverse,adj]
        apply le_of_eq; field_simp
      · simp only [e,if_false,mul_one]
        have ep := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2)
        have sq : (p:ℚ)^2≤w p := by exact_mod_cast (Nat.pow_le_pow_right pp.pos (by omega : 2≤n.factorization p))
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
  exact factor

private lemma square_model_le (n : ℕ) (hn : n≠0) :
    (∏p∈n.primeFactors.erase 2,squareInverse p)*(∏p∈simpleOddPrimes n,adj p) ≤
      ∏p∈n.primeFactors.erase 2,((p^n.factorization p:ℕ):ℚ)/(((p^n.factorization p:ℕ):ℚ)+1) :=
  square_model_on n hn _ (fun _ m => m)

private lemma adjustment_after_omission (U : Finset ℕ) (pos : ∀p∈U,0<p) :
    1-(∑p∈U,1/((p:ℚ)+1)) ≤ ∏p∈U,adj p := by
  apply (inverse_product_loss U id).trans
  apply Finset.prod_le_prod (fun p _ => by positivity)
  intro p m
  have pp : 0<(p:ℚ) := by exact_mod_cast pos p m
  apply (div_le_div_iff₀ (by positivity) (by positivity : (0:ℚ)<p*(p+1))).mpr
  simp only [id_eq]
  nlinarith


private lemma simple_data {n p : ℕ} (pm : p∈simpleOddPrimes n) : p.Prime ∧ p≠2 :=
  ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp pm).1).2,
   (Finset.mem_erase.mp (Finset.mem_filter.mp pm).1).1⟩

/-- A single divisibility chain of orders, of any length, supplies only
a bounded correction to the contribution of the squared prime bases. -/
theorem adjustment_of_order_chain (C : Finset ℕ)
    (data : ∀p∈C,p.Prime ∧ p≠2)
    (nested : ∀p∈C,∀q∈C,orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) :
    (6462:ℚ)/10000*(1-1613/61440) ≤ ∏p∈C,((p:ℚ)^2+1)/((p:ℚ)*(p+1)) := by
  classical
  let A := C.filter (fun p => p < 4096)
  let B := C.filter (fun p => ¬p < 4096)
  have lo := small_chain A (chain_sub nested (Finset.filter_subset ..)) (fun p m =>
    ⟨(data p (Finset.mem_filter.mp m).1).1,(data p (Finset.mem_filter.mp m).1).2,(Finset.mem_filter.mp m).2⟩)
  have high := reciprocal_tail_of_order_chain B 64 (by decide) (fun p m =>
    ⟨(data p (Finset.mem_filter.mp m).1).1,(by have := (Finset.mem_filter.mp m).2; norm_num; omega)⟩)
    (chain_sub nested (Finset.filter_subset ..))
  have le : (∑p∈B,1/((p:ℚ)+1)) ≤ ∑p∈B,(1:ℚ)/p := Finset.sum_le_sum fun p m =>
    one_div_le_one_div_of_le (by exact_mod_cast (data p (Finset.mem_filter.mp m).1).1.pos) (by linarith)
  have b := adjustment_after_omission B (fun p m => (data p (Finset.mem_filter.mp m).1).1.pos)
  have hb : 1-(1613:ℚ)/61440 ≤ ∏p∈B,adj p := by linarith only [b,le,high]
  change _ ≤ ∏p∈C,adj p
  rw [←Finset.prod_filter_mul_prod_filter_not C (fun p => p < 4096) adj]
  exact mul_le_mul lo hb (by norm_num) (Finset.prod_nonneg fun p _ => adj_nonneg p)

private lemma chain_comparison {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (C : Finset ℕ)
    (sub : C⊆simpleOddPrimes n) (nested : chain C) :
    ((8198:ℚ)/10000*(6462/10000*(1-1613/61440)))*
      (1-∑p∈simpleOddPrimes n\C,1/((p:ℚ)+1)) ≤ (1+1/(2:ℚ)^n.factorization 2)/2 := by
  classical
  let R := simpleOddPrimes n\C
  let O := n.primeFactors.erase 2
  have lo := adjustment_of_order_chain C (fun p m => simple_data (sub m)) nested
  change _ ≤ ∏p∈C,adj p at lo
  have other := adjustment_after_omission R (fun p m => (simple_data (Finset.mem_sdiff.mp m).1).1.pos)
  have base := square_inverse_lower O (fun p m =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp m).2,(Finset.mem_erase.mp m).1⟩)
  have rs : (∏p∈C,adj p)*(∏p∈R,adj p)=(∏p∈simpleOddPrimes n,adj p) := by
    simpa only [mul_comm] using (Finset.prod_sdiff sub (f:=adj))
  have nonneg : 0 ≤ ∏p∈R,adj p := Finset.prod_nonneg fun p _ => adj_nonneg p
  have inside := mul_le_mul lo (le_refl (∏p∈R,adj p)) nonneg (Finset.prod_nonneg fun p _ => adj_nonneg p)
  rw [rs] at inside
  have combine := mul_le_mul base inside (mul_nonneg (by norm_num) nonneg)
    (Finset.prod_nonneg fun p _ => by dsimp [squareInverse]; positivity)
  have cap := combine.trans ((square_model_le n h.2.ne').trans (odd_inverse_product_bounds h).1)
  calc
    _ ≤ ((8198:ℚ)/10000*(6462/10000*(1-1613/61440)))*(∏p∈R,adj p) :=
      mul_le_mul_of_nonneg_left other (by norm_num)
    _ ≤ _ := by linarith only [cap]

private lemma upper_at {a b : ℕ} (le : b ≤ a) :
    (1+1/(2:ℚ)^a)/2 ≤ (1+1/(2:ℚ)^b)/2 := by
  have u := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^b)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) le)
  linarith

/-- Above binary exponent seven, omitting any one chain of simple-prime
orders leaves more than one fortieth in reciprocal weight. -/
theorem mass_off_any_order_chain {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8 ≤ n.factorization 2) (C : Finset ℕ) (sub : C⊆simpleOddPrimes n)
    (nested : ∀p∈C,∀q∈C,orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) :
    (1:ℚ)/40<∑p∈simpleOddPrimes n\C,1/((p:ℚ)+1) := by
  have cap := (chain_comparison h C sub nested).trans (upper_at ha)
  norm_num at cap
  simp only [one_div]
  linarith only [cap]

private lemma mass_off_chain_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5 ≤ n.factorization 2) (C : Finset ℕ) (sub : C⊆simpleOddPrimes n) (nested : chain C) :
    (1:ℚ)/3000<∑p∈simpleOddPrimes n\C,1/((p:ℚ)+1) := by
  have cap := (chain_comparison h C sub nested).trans (upper_at ha)
  norm_num at cap
  simp only [one_div]
  linarith only [cap]

/-- All solutions whose odd primes of exponent one have pairwise
comparable multiplicative orders of two. Repeated prime factors are
unrestricted, as are the number and the sizes of the orders in the chain. -/
theorem classify_simple_order_chain {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (nested : ∀p∈simpleOddPrimes n,∀q∈simpleOddPrimes n,
      orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) :
    n=6 ∨ n=60 ∨ n=90 := by
  apply OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.classify_binary_exponent_at_most_four h
  by_contra! large
  have w := mass_off_chain_five h large (simpleOddPrimes n) (fun _ m => m) nested
  norm_num at w

theorem simple_order_chain_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      ∀p∈simpleOddPrimes n,∀q∈simpleOddPrimes n,
      orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) ↔
    n=6 ∨ n=60 ∨ n=90 := by
  constructor
  · rintro ⟨h,c⟩; exact classify_simple_order_chain h c
  · intro cases
    have good := ((OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.four_two_orders_iff n).mpr (by tauto : n=6 ∨ n=60 ∨ n=90 ∨ n=87360)).1
    refine ⟨good,?_⟩
    have sub : simpleOddPrimes n ⊆ ({3,5}:Finset ℕ) := by
      rcases cases with rfl|rfl|rfl <;> decide +kernel
    have tiny (p r : ℕ) (valid : 0<r ∧ (2:ZMod p)^r=1 ∧ ∀l∈r.primeFactors,(2:ZMod p)^(r/l)≠1) :
        ordTwo p=r := orderOf_eq_of_pow_and_pow_div_prime valid.1 valid.2.1
          (fun l pr dv => valid.2.2 l (Nat.mem_primeFactors.mpr ⟨pr,dv,valid.1.ne'⟩))
    have three := tiny 3 2 (by decide +kernel)
    have five := tiny 5 4 (by decide +kernel)
    intro p pm q qm
    have pc := sub pm; have qc := sub qm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pc qc
    change ordTwo p ∣ ordTwo q ∨ ordTwo q ∣ ordTwo p
    rcases pc with rfl|rfl <;> rcases qc with rfl|rfl <;> simp [three,five]

private lemma count_simple {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (simpleOddPrimes n).card ≤ n.factorization 2+1 := by
  have le := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have odd (p) (m : p∈simpleOddPrimes n) : 2 ∣ 1+p^n.factorization p := by
    obtain ⟨om,e⟩ := Finset.mem_filter.mp m
    obtain ⟨vp,p2⟩ := simple_data m
    have := vp.odd_of_ne_two p2
    obtain ⟨k,eq⟩ := this
    rw [e,pow_one]; omega
  have dvd : 2^(simpleOddPrimes n).card ∣ 2*n := by
    rw [←le,←Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ odd).trans (Finset.prod_dvd_prod_of_subset _ _ _
      ((Finset.filter_subset ..).trans (Finset.erase_subset ..)))
  have out := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) h.2.ne')).mp dvd
  rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization] at out
  simpa [add_comm] using out

private lemma find_pair {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (kp : 0 < k)
    (mass : ∀C⊆simpleOddPrimes n,chain C → (1:ℚ)/k<∑p∈simpleOddPrimes n\C,1/((p:ℚ)+1)) :
    let B := (simpleOddPrimes n).filter (fun p => p < k*(n.factorization 2+1))
    ∃p∈B,∃q∈B,¬ordTwo p ∣ ordTwo q ∧ ¬ordTwo q ∣ ordTwo p := by
  classical
  dsimp only
  let S := simpleOddPrimes n
  let B := S.filter (fun p => p < k*(n.factorization 2+1))
  by_contra! none
  have c : chain B := by
    intro p pm q qm
    by_cases d : ordTwo p ∣ ordTwo q
    · exact Or.inl d
    · exact Or.inr (none p pm q qm d)
  have big := mass B (Finset.filter_subset ..) c
  let R := S\B
  let a := n.factorization 2+1
  have kr : (0:ℚ) < k := by exact_mod_cast kp
  have ar : (0:ℚ) < a := by dsimp [a]; positivity
  have upper : (∑p∈R,1/((p:ℚ)+1)) ≤ (R.card:ℚ)/((k:ℚ)*a) := calc
    _ ≤ ∑_p∈R,1/((k:ℚ)*a) := Finset.sum_le_sum fun p m => by
      have sm := (Finset.mem_sdiff.mp m).1
      have miss := (Finset.mem_sdiff.mp m).2
      have low : k*a ≤ p := by
        by_contra! e
        exact miss (Finset.mem_filter.mpr ⟨sm,e⟩)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show k*a ≤ p+1 by omega)
    _ = _ := by simp [div_eq_mul_inv]
  have ct : R.card ≤ a := (Finset.card_le_card (Finset.sdiff_subset (s:=S) (t:=B))).trans (count_simple h)
  have cr : (R.card:ℚ) ≤ a := by exact_mod_cast ct
  have fin : (R.card:ℚ)/((k:ℚ)*a) ≤ 1/k := by apply (div_le_div_iff₀ (by positivity) kr).mpr; nlinarith only [mul_le_mul_of_nonneg_left cr kr.le]
  exact (not_lt_of_ge (upper.trans fin)) big

/-- Incomparable orders already occur on two distinct simple odd primes
below forty times one plus the binary exponent. -/
theorem small_incomparable_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 8 ≤ n.factorization 2) :
    let B := (simpleOddPrimes n).filter (fun p => p < 40*(n.factorization 2+1))
    ∃p∈B,∃q∈B,¬orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∧ ¬orderOf (2:ZMod q) ∣ orderOf (2:ZMod p) :=
  find_pair h (by decide : 0 < 40) (mass_off_any_order_chain h ha)

private lemma seed_order_index {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (ha : 0<a)
    (dv : p∣2^a+1) :
    (∃ c∈(ordCompl[2] a).divisors, ordTwo p=2*a/c) ∧
      2^(a.factorization 2+1)∣ordTwo p := by
  let r := ordTwo p
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left z
  have nn : (-1:ZMod p)≠1 := by
    intro eq
    have zero : (2:ZMod p)=0 := by linear_combination -eq
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have dr : r∣2*a := orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm,pow_mul,neg]; norm_num)
  have no : ¬r∣a := fun e => nn (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp e))
  obtain ⟨c,eq⟩ := dr
  have cp : 0<c := by by_contra! hc; have zero : c=0 := Nat.eq_zero_of_le_zero hc; simp [zero] at eq; omega
  have odd : ¬2∣c := by
    rintro ⟨j,hj⟩
    apply no
    exact ⟨j,by rw [hj] at eq; nlinarith only [eq]⟩
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have cd : c∣a := co.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left c r)
  have cm := Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd cd odd,(Nat.ordCompl_pos _ ha.ne').ne'⟩
  have binary : 2^(a.factorization 2+1)∣2*a := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd a 2)
  refine ⟨⟨c,cm,by change r=2*a/c; rw [eq,Nat.mul_div_cancel _ cp]⟩,?_⟩
  exact (co.pow_left _).dvd_of_dvd_mul_right (eq ▸ binary)

private lemma seed_chain_prime_power {a l e : ℕ} (apos : 0<a) (lp : l.Prime) (shape : ordCompl[2] a=l^e)
    (S : Finset ℕ) (data : ∀p∈S,p.Prime ∧ p≠2 ∧ p ∣ 2^a+1) : chain S := by
  intro p pm q qm
  obtain ⟨c,cm,cp⟩ := (seed_order_index (data p pm).1 (data p pm).2.1 apos (data p pm).2.2).1
  obtain ⟨d,dm,dq⟩ := (seed_order_index (data q qm).1 (data q qm).2.1 apos (data q qm).2.2).1
  have cd := (Nat.mem_divisors.mp cm).1
  have dd := (Nat.mem_divisors.mp dm).1
  have oa : ordCompl[2] a ∣ 2*a := (Nat.ordCompl_dvd a 2).trans (dvd_mul_left _ _)
  rw [cp,dq]
  obtain ⟨i,_,ci⟩ := (Nat.dvd_prime_pow lp).mp (shape ▸ cd)
  obtain ⟨j,_,dj⟩ := (Nat.dvd_prime_pow lp).mp (shape ▸ dd)
  rcases le_total i j with ij|ji
  · exact Or.inr (Nat.div_dvd_div_left (dd.trans oa) (by rw [ci,dj]; exact pow_dvd_pow _ ij))
  · exact Or.inl (Nat.div_dvd_div_left (cd.trans oa) (by rw [ci,dj]; exact pow_dvd_pow _ ji))

/-- If the odd part of the binary exponent is a prime power, the simple
prime divisors outside the entire binary seed have positive reciprocal
weight, uniformly in the prime and in both exponents. -/
theorem simple_mass_outside_prime_power_seed {n l e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (big : 8 ≤ n.factorization 2) (lp : l.Prime) (shape : ordCompl[2] (n.factorization 2)=l^e) :
    (1:ℚ)/40 < ∑p∈(simpleOddPrimes n).filter (fun p => ¬p ∣ 2^n.factorization 2+1),1/((p:ℚ)+1) := by
  classical
  let S := simpleOddPrimes n
  let C := S.filter (fun p => p ∣ 2^n.factorization 2+1)
  have c := seed_chain_prime_power (by omega : 0<n.factorization 2) lp shape C (fun p m =>
    ⟨(simple_data (Finset.mem_filter.mp m).1).1,(simple_data (Finset.mem_filter.mp m).1).2,(Finset.mem_filter.mp m).2⟩)
  have w := mass_off_any_order_chain h big C (Finset.filter_subset ..) c
  have same : S\C=S.filter (fun p => ¬p ∣ 2^n.factorization 2+1) := by ext p; simp [C]; tauto
  change _ < ∑p∈S\C,1/((p:ℚ)+1) at w
  simpa only [same] using w

private abbrev kept (a p : ℕ) := p ∣ 2^a+1 ∨ ordTwo p ∣ 2^(a.factorization 2+1)
private noncomputable instance (a p : ℕ) : Decidable (kept a p) := Classical.propDecidable _

private lemma extended_seed_chain {a l e : ℕ} (ap : 0<a) (lp : l.Prime) (shape : ordCompl[2] a=l^e)
    (S : Finset ℕ) (data : ∀p∈S,p.Prime ∧ p≠2 ∧ kept a p) : chain S := by
  classical
  let V := S.filter (fun p => p ∣ 2^a+1)
  have c := seed_chain_prime_power ap lp shape V (fun p m =>
    ⟨(data p (Finset.mem_filter.mp m).1).1,(data p (Finset.mem_filter.mp m).1).2.1,(Finset.mem_filter.mp m).2⟩)
  intro p pm q qm
  rcases (data p pm).2.2 with sp|op <;> rcases (data q qm).2.2 with sq|oq
  · exact c p (Finset.mem_filter.mpr ⟨pm,sp⟩) q (Finset.mem_filter.mpr ⟨qm,sq⟩)
  · exact Or.inr (oq.trans (seed_order_index (data p pm).1 (data p pm).2.1 ap sp).2)
  · exact Or.inl (op.trans (seed_order_index (data q qm).1 (data q qm).2.1 ap sq).2)
  · obtain ⟨i,_,ip⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp op
    obtain ⟨j,_,jq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp oq
    rw [ip,jq]
    rcases le_total i j with le|le
    · exact Or.inl (pow_dvd_pow _ le)
    · exact Or.inr (pow_dvd_pow _ le)

/-- The positive mass remains even after removing every prime whose order
divides the binary part of 2a, in addition to all the seed primes. -/
theorem simple_mass_outside_extended_seed {n l e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : 8 ≤ n.factorization 2) (lp : l.Prime) (shape : ordCompl[2] (n.factorization 2)=l^e) :
    (1:ℚ)/40 < ∑p∈(simpleOddPrimes n).filter (fun p => ¬kept (n.factorization 2) p),1/((p:ℚ)+1) := by
  classical
  let a := n.factorization 2
  let S := simpleOddPrimes n
  let C := S.filter (kept a)
  have c := extended_seed_chain (by omega : 0<n.factorization 2) lp shape C (fun p m =>
    ⟨(simple_data (Finset.mem_filter.mp m).1).1,(simple_data (Finset.mem_filter.mp m).1).2,(Finset.mem_filter.mp m).2⟩)
  have same : S\C=S.filter (fun p => ¬kept a p) := by ext p; simp [C]; tauto
  have w : _ < ∑p∈S\C,1/((p:ℚ)+1) := mass_off_any_order_chain h large C (Finset.filter_subset ..) c
  simpa only [same] using w

private lemma mod_three_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (simple : S⊆simpleOddPrimes n) (two : ∀p∈S,p%3=2) : S.card≤n.factorization 3 := by
  let f := fun p : ℕ => 1+p^n.factorization p
  have bal : (∑p∈n.primeFactors,(f p).factorization 3)=n.factorization 3 := by
    rw [←Nat.factorization_prod_apply (fun p _ => by dsimp [f]; omega : ∀p∈n.primeFactors,f p≠0)]
    rw [show (∏p∈n.primeFactors,f p)=2*n from OMA.R_Erdos1052_erdos_1052_R4.balance_eq h,
      Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization]
    simp
  have sub : S⊆n.primeFactors := simple.trans ((Finset.filter_subset ..).trans (Finset.erase_subset ..))
  calc
    _ = ∑_p∈S,1 := by simp
    _ ≤ ∑p∈S,(f p).factorization 3 := Finset.sum_le_sum fun p pm => by
      apply (by decide : Nat.Prime 3).factorization_pos_of_dvd (by dsimp [f]; omega)
      have mod3 := two p pm
      dsimp [f]; rw [(Finset.mem_filter.mp (simple pm)).2,pow_one]; omega
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans_eq bal

private lemma capped_sum (S : Finset ℕ) (k : ℕ) (cap : S.card≤k)
    (low : ∀p∈S,80*k≤p) : (∑p∈S,1/((p:ℚ)+1)) ≤ 1/80 := by
  by_cases zero : k=0
  · have em := Finset.card_eq_zero.mp (by omega : S.card=0)
    rw [em,Finset.sum_empty]; norm_num
  have kr : (0:ℚ)<k := by exact_mod_cast Nat.pos_of_ne_zero zero
  have c : (S.card:ℚ)≤k := by exact_mod_cast cap
  calc
    _ ≤ ∑_p∈S,1/(80*(k:ℚ)) := Finset.sum_le_sum fun p m => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 80*k≤p+1 from (low p m).trans (Nat.le_succ _))
    _ = (S.card:ℚ)/(80*k) := by simp [div_eq_mul_inv]
    _ ≤ _ := by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith

/-- Combining the chain bound with the 3-adic budget of PR 80315 finds an
ordinary off-seed prime. In the residue-two case its size is controlled
by v₃(n), independently of the binary exponent. -/
theorem small_outside_seed_by_residue {n l e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : 8 ≤ n.factorization 2) (lp : l.Prime) (shape : ordCompl[2] (n.factorization 2)=l^e) :
    ∃p∈simpleOddPrimes n, ¬kept (n.factorization 2) p ∧
      ((p%3=1 ∧ p<80*(n.factorization 2+1)) ∨ (p%3=2 ∧ p<80*n.factorization 3)) := by
  classical
  let a := n.factorization 2
  let T := (simpleOddPrimes n).filter (fun p => ¬kept a p)
  let A := T.filter (fun p => p%3=1)
  let B := T.filter (fun p => ¬p%3=1)
  have h3 : ordTwo 3=2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
    intro t pr dv
    have et := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv
    subst t; decide
  have rem (p) (m : p∈B) : p%3=2 := by
    obtain ⟨tm,mr⟩ := Finset.mem_filter.mp m
    obtain ⟨sm,nok⟩ := Finset.mem_filter.mp tm
    have neq : p≠3 := by
      rintro rfl
      apply nok
      right
      rw [h3]
      exact dvd_pow_self _ (Nat.succ_ne_zero _)
    have pr := (simple_data sm).1
    have nd : ¬3∣p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).not.mpr (Ne.symm neq)
    omega
  have m := simple_mass_outside_extended_seed h large lp shape
  change _ < ∑p∈T,1/((p:ℚ)+1) at m
  rw [←Finset.sum_filter_add_sum_filter_not T (fun p => p%3=1)] at m
  by_contra! no
  have aLow (p) (pm : p∈A) : 80*(a+1)≤p := by
    obtain ⟨tm,pr⟩ := Finset.mem_filter.mp pm
    obtain ⟨sm,nok⟩ := Finset.mem_filter.mp tm
    exact (no p sm (not_or.mp nok)).1 pr
  have bLow (p) (pm : p∈B) : 80*n.factorization 3≤p := by
    obtain ⟨sm,nok⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp pm).1
    exact (no p sm (not_or.mp nok)).2 (rem p pm)
  have aCap := capped_sum A (a+1) (((Finset.card_filter_le ..).trans (Finset.card_filter_le ..)).trans (count_simple h)) aLow
  have bCap := capped_sum B _ (mod_three_count h B ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) rem) bLow
  change _ < (∑p∈A,1/((p:ℚ)+1))+(∑p∈B,1/((p:ℚ)+1)) at m
  linarith only [aCap,bCap,m]


/-- The reciprocal tail for a union of k divisibility chains grows at
most linearly with the number of chains. The coloring assigns a prime
to one chain containing its order. -/
theorem reciprocal_tail_of_chain_cover {k : ℕ} (S : Finset ℕ) (b : ℕ) (bl : 64 ≤ b)
    (data : ∀p∈S,p.Prime ∧ b^2 ≤ p) (color : ℕ → Fin k)
    (within : ∀p∈S,∀q∈S,color p=color q →
      orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) :
    (∑p∈S,(1:ℚ)/p) ≤ k*((1613/960)/(b:ℚ)) := by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=Finset.univ) (g:=color) (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑_i : Fin k,(1613/960)/(b:ℚ) := Finset.sum_le_sum fun i _ =>
      reciprocal_tail_of_order_chain _ b bl (fun p m => data p (Finset.mem_filter.mp m).1)
        (fun p m q u => within p (Finset.mem_filter.mp m).1 q (Finset.mem_filter.mp u).1
          ((Finset.mem_filter.mp m).2.trans (Finset.mem_filter.mp u).2.symm))
    _ = _ := by simp

/-- If the simple odd primes can be covered by k order chains, two
incomparable orders already occur below (68k)^2, independently of the
binary exponent. -/
theorem incomparable_orders_below_chain_cover_bound {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : 8 ≤ n.factorization 2) (kp : 0 < k) (color : ℕ → Fin k)
    (within : ∀p∈simpleOddPrimes n,∀q∈simpleOddPrimes n,color p=color q →
      orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∨ orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) :
    let L := (simpleOddPrimes n).filter (fun p => p < (68*k)^2)
    ∃p∈L,∃q∈L,¬orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∧ ¬orderOf (2:ZMod q) ∣ orderOf (2:ZMod p) := by
  classical
  let S := simpleOddPrimes n
  let L := S.filter (fun p => p < (68*k)^2)
  let R := S\L
  dsimp only
  by_contra! none
  have nested : chain L := by
    intro p pm q qm
    by_cases d : ordTwo p ∣ ordTwo q
    · exact Or.inl d
    · exact Or.inr (none p pm q qm d)
  have lower := mass_off_any_order_chain h large L (Finset.filter_subset ..) nested
  have upper := reciprocal_tail_of_chain_cover R (68*k) (by omega) (fun p m => by
    obtain ⟨sm,miss⟩ := Finset.mem_sdiff.mp m
    refine ⟨(simple_data sm).1,?_⟩
    by_contra! lt
    exact miss (Finset.mem_filter.mpr ⟨sm,lt⟩)) color (fun p pm q qm => within p (Finset.mem_sdiff.mp pm).1 q (Finset.mem_sdiff.mp qm).1)
  have term : (∑p∈R,1/((p:ℚ)+1))≤∑p∈R,(1:ℚ)/p := Finset.sum_le_sum fun p m =>
    one_div_le_one_div_of_le (by exact_mod_cast (simple_data (Finset.mem_sdiff.mp m).1).1.pos) (by linarith)
  have kr : (0:ℚ)<k := by exact_mod_cast kp
  have lim : (k:ℚ)*((1613/960)/(68*k:ℕ)) ≤ 1/40 := by push_cast; field_simp; linarith
  exact (not_lt_of_ge ((term.trans upper).trans lim)) lower


/-- The prime-power case for the odd part of a. A simple prime outside the
seed and the initial powers-of-two orders has the indicated residue and
size. Bound the bands occupied by the simple primes in this family. -/
def H1 : Prop :=
  ∃K : ℕ, ∀n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.factorization 2 →
    (∃l e : ℕ,l.Prime ∧ ordCompl[2] (n.factorization 2)=l^e) →
    (∃p∈n.primeFactors,p≠2 ∧ n.factorization p=1 ∧ ¬p ∣ 2^n.factorization 2+1 ∧
      ¬orderOf (2:ZMod p) ∣ 2^((n.factorization 2).factorization 2+1) ∧
      ((p%3=1 ∧ p<80*(n.factorization 2+1)) ∨ (p%3=2 ∧ p<80*n.factorization 3))) →
    ((n.primeFactors.filter (fun p => n.factorization p=1)).image Nat.log2).card ≤ K

/-- The complementary binary exponents. Two simple odd primes below the
stated threshold have incomparable multiplicative orders of two. -/
def H2 : Prop :=
  ∃K : ℕ, ∀n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.factorization 2 →
    (¬∃l e : ℕ,l.Prime ∧ ordCompl[2] (n.factorization 2)=l^e) →
    (let B := ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).filter
      (fun p => p<40*(n.factorization 2+1))
     ∃p∈B,∃q∈B,¬orderOf (2:ZMod p) ∣ orderOf (2:ZMod q) ∧ ¬orderOf (2:ZMod q) ∣ orderOf (2:ZMod p)) →
    ((n.primeFactors.filter (fun p => n.factorization p=1)).image Nat.log2).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.H1 := by
  rintro ⟨k,one⟩ ⟨j,two⟩
  refine ⟨max 9 (max k j),fun n h => ?_⟩
  by_cases high : 8 ≤ n.factorization 2
  · by_cases shape : ∃l e : ℕ,l.Prime ∧ ordCompl[2] (n.factorization 2)=l^e
    · obtain ⟨l,e,lp,eq⟩ := shape
      obtain ⟨p,pm,nok,sz⟩ := small_outside_seed_by_residue h high lp eq
      obtain ⟨om,exp⟩ := Finset.mem_filter.mp pm
      obtain ⟨p2,pf⟩ := Finset.mem_erase.mp om
      exact (one n h high ⟨l,e,lp,eq⟩ ⟨p,pf,p2,exp,fun sd => nok (Or.inl sd),
        fun od => nok (Or.inr od),sz⟩).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (two n h high shape (small_incomparable_orders h high)).trans ((le_max_right ..).trans (le_max_right ..))
  · let S := n.primeFactors.filter (fun p => n.factorization p=1)
    have sub : S⊆insert 2 (simpleOddPrimes n) := by
      intro p m
      by_cases p2 : p=2
      · rw [p2]; exact Finset.mem_insert_self ..
      · obtain ⟨pf,exp⟩ := Finset.mem_filter.mp m
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,pf⟩,exp⟩)
    have lim := (Finset.card_image_le (f:=Nat.log2) (s:=S)).trans
      ((Finset.card_le_card sub).trans (Finset.card_insert_le ..))
    have := count_simple h
    change (S.image Nat.log2).card ≤ _
    exact (show (S.image Nat.log2).card ≤ 9 by omega).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R2
