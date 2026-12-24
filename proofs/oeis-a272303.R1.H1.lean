import OMAReductions.R_oeis_a272303_R1

-- Step oeis-a272303.R1.H1: hypothesis H1 of reduction oeis-a272303.R1
-- Credit: @oskarssarns
-- Source: https://oeis.org/A272303

-- Original submission for this step, with its source credits
-- Credit: @k-karthik-pai
-- Source: reductions/oeis-a271578.R1.lean by @vmancier (squares for sums 154 to 2000 and Latin patterns)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit lemmas)

/-!
# Semimagic squares with prime entries

For 136 through 296, check the squares directly. Each occupies 160 bits
in row order, 10 bits per entry, starting at the low bit.

For each remaining sum use four disjoint translates of a pattern of
four primes. Two orthogonal Latin squares place the sixteen primes so
each row and column uses every translate and every offset once.
We generalize the finite argument for A271578 to variable offsets.
Eleven short lists then cover the gap from 298 to 1016, and the long
list from A271578 covers the rest. No unproved hypotheses are used.
-/

namespace OMA.PrimeSemimagic
open OMA.S_oeis_a272303

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7ff3b209df3123ec249213dd98c86953d4ce39c/reductions/oeis-a271578.R2.lean (via LTS Wiki)
-- Credit: @StarrySky123123
-- Credit: @vmancier (the Latin squares and the initial 432 witnesses from R1)
-- Source: https://oeis.org/A271578
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f52d92faa2ffd86093056a2010762a0dadd454/reductions/oeis-a271578.R1.lean

/-- Trial primes up to k are encoded together by k factorial. -/
private theorem certified (k v : ℕ) (hk : 2≤k) (h :
    (if v≤k then decide v.Prime else decide (v<k^2 ∧ v.gcd (Nat.factorial k)=1)) = true) :
    v.Prime := by
  split at h
  · exact of_decide_eq_true h
  obtain ⟨hi,one⟩ := of_decide_eq_true h
  by_contra np
  have e := Nat.minFac_sq_le_self (by omega : 0 < v) np
  have lt : v.minFac < k := by
    by_contra! ge
    exact hi.not_ge ((Nat.pow_le_pow_left ge 2).trans e)
  have hp := Nat.minFac_prime (show v≠1 by omega)
  have z := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos lt.le)
  rw [one] at z
  exact hp.ne_one (Nat.eq_one_of_dvd_one z)

private def check (v : ℕ) :=
  if v ≤ 550 then decide v.Prime else decide (v < 550^2 ∧ v.gcd (Nat.factorial 550) = 1)

/-- A list of starts is admissible if all its translates are prime and
the differences of starts avoid the six differences of offsets. -/
private def valid (u v w : ℕ) (l : List ℕ) : Bool :=
  decide (0 < u ∧ u < v ∧ v < w) &&
  l.all (fun a => check (2*a+1) && check (2*(a+u)+1) &&
    check (2*(a+v)+1) && check (2*(a+w)+1)) &&
  decide (l.Pairwise (fun a b => a < b ∧ a+u ≠ b ∧ a+v ≠ b ∧ a+w ≠ b ∧
    a+v ≠ b+u ∧ a+w ≠ b+u ∧ a+w ≠ b+v))

set_option maxHeartbeats 1600000 in
private theorem arrange (a b c d u v w : ℕ) (l : List ℕ)
    (ok : valid u v w l = true) (sub : [a,b,c,d].Sublist l) :
    IsMagicSum (2*(a+b+c+d+(u+v+w+2))) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hu,hv,hw⟩,hp⟩,hg⟩ := ok
  let L1 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]]
  let L2 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 0, 3, 2], ![2, 3, 0, 1]]
  let offset : Fin 4 → ℕ := ![0,u,v,w]
  let base := ![a,b,c,d]
  let F := fun i j => 2*(base (L2 i j) + offset (L1 i j)) + 1
  have entry (i j : Fin 4) : (2*(base i + offset j)+1).Prime := by
    have mem : base i ∈ [a,b,c,d] := by fin_cases i <;> simp [base]
    have h := List.all_eq_true.mp hp _ (sub.subset mem)
    simp only [Bool.and_eq_true] at h
    apply certified 550 _ (by decide)
    fin_cases j
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have cross {i j : Fin 4} (h : i < j) (p q : Fin 4) :
      base i + offset p ≠ base j + offset q := by
    have e (r : Fin 4) : base r = ([a,b,c,d] : List ℕ).get r := by fin_cases r <;> rfl
    have g := List.pairwise_iff_get.mp (hg.sublist sub) i j h
    rw [← e, ← e] at g
    fin_cases p <;> fin_cases q <;> simp [offset] <;> omega
  have ortho : ∀ i j r s, L1 i j=L1 r s → L2 i j=L2 r s → i=r ∧ j=s := by
    decide +kernel
  have unique : Function.Injective offset := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [offset] <;> omega
  refine ⟨F, fun i j => entry _ _, ?_, ?_, ?_⟩
  · intro i j r s h
    have eq : base (L2 i j) + offset (L1 i j) = base (L2 r s) + offset (L1 r s) := by
      unfold F at h
      omega
    rcases lt_trichotomy (L2 i j) (L2 r s) with e|e|e
    · exact (cross e _ _ eq).elim
    · rw [e] at eq
      exact ortho i j r s (unique (Nat.add_left_cancel eq)) e
    · exact (cross e _ _ eq.symm).elim
  all_goals
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four, F, L1, L2, base, offset] <;> omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2700000 in
private theorem group_ok (a count code : ℕ) (even : a%2=0)
    (checked :
      let f (u : ℕ) (i j : Fin 4) := (code >>> (160*u+40*i.val+10*j.val)) &&& 1023
      let prime (v : ℕ) := if v≤32 then decide v.Prime else decide (v<32^2 ∧ v.gcd (Nat.factorial 32)=1)
      (List.range count).all (fun u =>
        (List.finRange 4).all (fun i => (List.finRange 4).all fun j => prime (f u i j)) &&
        decide (∀ i j r t : Fin 4, f u i j=f u r t → i=r ∧ j=t) &&
        decide (∀ i, ∑ j, f u i j = a+2*u) &&
        decide (∀ j, ∑ i, f u i j = a+2*u)) = true)
    (s : ℕ) (he : Even s) (l : a ≤ s) (r : s < a+2*count) : IsMagicSum s := by
  obtain ⟨j, hj⟩ := he
  have q := List.all_eq_true.mp checked ((s-a)/2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at q
  rw [show a+2*((s-a)/2)=s by omega] at q
  obtain ⟨⟨⟨hp,hne⟩,hr⟩,hc⟩ := q
  exact ⟨_,fun i j => certified 32 _ (by decide) (hp i j),hne,hr,hc⟩

/- The next 72 squares after the first nine come from @vmancier. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch0 (s : ℕ) (he : Even s) (l : 154 ≤ s) (r : s < 202) :
    IsMagicSum s := by
  exact group_ok 154 24
    0x4c2f0f44922c2901c0d07c6d0ac1102c031646105c1f1942b0a4670442501c0b10c711fc350340507c1d14c350bc5904c2902c1111c611ac3d05c0519c0510c130bc2b1840700c25044890a46d0341f0943b124170444f0744302c0d11c611fc2904c050742f11c2b0a44905c3501c0b14c591c43b034050ac3d044430940d1b41d19c070ec130146b00c490942913c1d04c5907c2f0440d0d4671c42b05c070ac2500c651ac1101c350142f1c413074530f40b02c031644f0ac67034171843b01c1307c111243d0741f13c29094530442b02c130f45919c2f05c0711c5304c050d407194110a43b02c430341d0bc5901c670742513c0d0f41707c1314c2b0ec2900c490741f11c2b0a44905c2501c0b10c591843b034050bc1d0943b02c170a4610f413164030d4650140d02c0d13c4300c6705c2914c070942b1242f07c1305c1f11c2b0a4490442501c0b10c53184350340516417094110140b13c4707c1d0bc3b0a46700c13094031c40b10c170343d0446107c130ac2901c4905c2511c1f074490442b01c0b0f45319c29034050942905c3b00c650ac0d1240b014470bc07164110ac5304c0d0940b13c1f1243d01c11014030d4610ac590340b014171841f10c07074350a4250443d0a407044591841d0141700c2f1241f034470ec0b
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch1 (s : ℕ) (he : Even s) (l : 202 ≤ s) (r : s < 250) :
    IsMagicSum s := by
  exact group_ok 202 24
    0x943d1fc1704c8307c4302c0d124972d42b044070bc171844f1246704435034251646b1c4530ac070a42b1943b0d46b0942f0340b164832245304407184290f42b03467164250d41f04c8b13c43124170ac1d1844710c6504c350442514c671c4490a40d05c291944911c670442f01c0b1ac7122453034050ac171844910c6704c2f0341f14c6d1c44f09407094171944911c6704c290341d14c6d1c44f07c0b074291943d0ec6705c2f034111647120c4704c0b0943d19c1d04c7107c430440d1247f2742b05c07094111944911c670342901c1d14c6d1c44f07c050942f164350a46505c3d0441314c6b20c3b07c050a413184430f4670442b0341f1246b1b44709407094171943d0ec6704c290341d11c6d1c44307c0b0ac2f11c3b0a4590943505c0b14c671c449074050943d194130446707c4301c0b1247f2742b03405094111943d0ec670342901c1d11c6d1c44307c0504c29194350bc6b0442b02c0714c712243b0340501c351b42b25c1d04c0d07c7f0941105c030bc8b0942913c350ac5907c2f05c1311c611ac3d0740d0a41f14c350bc590742b02c111246b1b44705c050941d07c6d2243d014030344910c3504c2b19c290741f19c290946b0442b02c130f4711fc2f05c070943b14c17044590744302c0d11c6b2242904c05
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch2 (s : ℕ) (he : Even s) (l : 250 ≤ s) (r : s < 298) :
    IsMagicSum s := by
  exact group_ok 250 24
    0xac1d25c4910c9d04c350341f164a32b44f094070a41d274430f4a3044350341f14ca72cc47094070a41f29c350bcad0742b02c11124bf3044705c050ac1725c4910c9d04c2f0341f14ca329c4f094070bc1f1fc5313c830443d02c2519c8925c590a4070bc1d1fc5313c830443b02c2519489254590a40705c2525c4910c9d04c290340b184a32d44f04407094172544911c970342f01c1d1649d29c4f07c050741f29c350bcad04c290341111cb32fc3b05c070d4251b44f3041f0ac0b0348910c3d04c490ec7f0ac172543d0d49d04c2f0341d11ca329c430940505c292244911c8b0442f01c0b1ac952b453034050944322c1d04c9507c490440d13ca331c2b05c070ac1d1fc470f48904c350441f14c8b254490a40704c1d29c350bcad0441f02c0711cb32fc3b03405094132543d0ec970342b01c1d1249d28c4307c05094112543d0ec9702c2b0141d1249d28c4307c030742920c3d0d48b05c2f0340b1649529c4704c050bc1f19c4f1246d0443d03425184711fc530ac070a4132243d0ec8b0442b01c1d1249525c4707c050bc35164430ec6107447034171ac712245307c050ac2f184430f46704c470341f1946d22449094070bc1d1844f1246705c3504c251646b1c4530ac0d074291845313c650443502c131c46b20c5905c07
    (by decide) (by decide +kernel) s he l r

/- A bit is set at t precisely when some k-element sublist sums to t.
The extraction below needs only the forward implication. -/
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem middle (n : ℕ) (he : Even n) (lower : 298 ≤ n) (upper : n ≤ 1000000) :
    IsMagicSum n := by
  let possible (l : List ℕ) : ℕ → ℕ :=
    l.foldr (fun a (f : ℕ → ℕ) k => match k with
      | 0 => 1
      | k+1 => f (k+1) ||| (f k <<< a)) (fun k => if k=0 then 1 else 0)
  have attain (l : List ℕ) (k t : ℕ) (h : (possible l k).testBit t = true) :
      ∃ u : List ℕ, u.Sublist l ∧ u.length=k ∧ u.sum=t := by
    induction l generalizing k t with
    | nil =>
      cases k with
      | zero =>
        change (1:ℕ).testBit t=true at h
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨[],by simp,rfl,h.symm⟩
      | succ k => simp [possible] at h
    | cons a l ih =>
      cases k with
      | zero =>
        change (1:ℕ).testBit t=true at h
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨[],by simp,rfl,h.symm⟩
      | succ k =>
        change (possible l (k+1) ||| (possible l k <<< a)).testBit t = true at h
        rw [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        · obtain ⟨s,p,e,f⟩ := ih _ _ h
          exact ⟨s,p.cons _,e,f⟩
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨s,p,e,f⟩ := ih _ _ h.2
        exact ⟨a::s,p.cons_cons _,by simp [e],by simp only [List.sum_cons,f];omega⟩
  let patterns : List (ℕ × ℕ × ℕ × List ℕ) :=
    [(6,15,21,[5,8,15,33,35,68,75,99,113,125,168,194,224,278,300]),
     (15,30,60,[3,5,14,21,26,39,53,75,116,138,189,278]),
     (9,27,42,[2,6,9,14,26,54,86,89,156]),
     (3,21,30,[5,18,20,33,53,65,75,135]),
     (3,45,63,[5,6,11,18,20,33,95]),
     (3,6,66,[3,15,20,30,48,50]),
     (3,12,66,[2,3,8,23,53]),
     (6,15,48,[3,15,33,35,90]),
     (3,6,63,[2,15,20,50]),
     (3,12,18,[2,3,36,78]),
     (3,24,63,[2,6,15,51]),
     (15,105,120,
    [8,11,14,15,20,33,36,53,63,74,99,176,
     216,273,293,323,371,404,411,414,438,470,495,624,
     726,774,818,935,998,1049,1065,1190,1218,1223,1236,1289,
     1349,1463,1505,1509,1544,1650,1716,1730,1749,1791,1796,1944,
     1958,2009,2010,2105,2126,2259,2295,2391,2478,2484,3168,3821,
     4613,5313,6105,6809,7616,8604,9590,10266,11018,11844,12804,13515,
     14204,15233,15908,16793,17459,18345,19346,20249,20984,21725,22526,23643,
     24324,25010,25736,26403,27060,27728,28481,29181,30198,30875,31683,32591,
     33261,33950,35055,35726,36758,37700,38480,39138,39800,40704,41529,42260,
     42951,43701,44436,45098,46071,46955,47601,48374,49214,49904,50646,52274,
     53093,53843,54678,55454,56378,57083,57761,58461,59343,60269,60981,61713,
     62615,63351,64155,65153,66099,67023,68066,69434,70209,70865,71744,72756,
     73854,74591,75480,76194,77040,78113,78918,79884,80546,81249,82104,83094,
     84018,84671,85511,86171,86930,87771,89643,90878,91544,92763,93948,94611,
     95271,96171,96923,98496,99344,100113,100790,102611,103650,104333,105158,106559,
     107265,107954,108848,109520,110535,111503,112566,113435,114441,115178,116190,117165,
     118353,119511,120483,121209,122196,122955,123890,124593,125354,126200,126984,127734,
     128570,129338,130100,130988,131646,132920,133614,134379,135149,136070,137106,138041,
     138773,139803,140474,141383,142118,143543,144411,145094,145823,146810,147561,148236,
     149241])]
  let test := fun p : ℕ × ℕ × ℕ × List ℕ => valid p.1 p.2.1 p.2.2.1 p.2.2.2
  let cover (ps : List (ℕ × ℕ × ℕ × List ℕ)) :=
    ps.foldr (fun p m => (possible p.2.2.2 4 <<< (p.1+p.2.1+p.2.2.1+2)) ||| m) 0
  have sound (ps : List (ℕ × ℕ × ℕ × List ℕ)) (t : ℕ) (ok : ps.all test = true) (hit : (cover ps).testBit t = true) :
      IsMagicSum (2*t) := by
    induction ps with
    | nil => simp [cover] at hit
    | cons p ps ih =>
      rcases p with ⟨u,v,w,l⟩
      rw [List.all_cons, Bool.and_eq_true] at ok
      change ((possible l 4 <<< (u+v+w+2)) ||| cover ps).testBit t = true at hit
      rw [Nat.testBit_or, Bool.or_eq_true] at hit
      rcases hit with h|h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨s,sub,len,sum⟩ := attain _ _ _ h.2
        obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
        simp only [List.sum_cons, List.sum_nil] at sum
        rw [show t = a+b+c+d+(u+v+w+2) by omega]
        exact arrange a b c d u v w l ok.1 sub
      · exact ih ok.2 h
  have ok : patterns.all test = true := by decide +kernel
  let mask (m : ℕ) := (1 <<< m)-1
  have coverage : (cover patterns >>> 149) &&& mask 499852 = mask 499852 := by
    decide +kernel
  obtain ⟨k,rfl⟩ := he
  have mask_bit (m j : ℕ) (hj : j < m) : (mask m).testBit j = true := by
    change (((1:ℕ) <<< m)-1).testBit j = true
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have bit := mask_bit 499852 (k-149) (by omega)
  have h := congrArg (fun m : ℕ => m.testBit (k-149)) coverage
  rw [Nat.testBit_and, Nat.testBit_shiftRight, bit, Bool.and_true] at h
  rw [show k+k=2*(149+(k-149)) by omega]
  exact sound patterns _ ok h

/- The nine additional witnesses, listed by rows.
136   3 7 19 107 | 73 17 41 5 | 37 59 29 11 | 23 53 47 13
138   3 5 23 107 | 71 31 29 7 | 17 43 67 11 | 47 59 19 13
140   3 11 47 79 | 97 31 7 5 | 23 37 67 13 | 17 61 19 43
142   3 7 19 113 | 37 83 17 5 | 61 23 47 11 | 41 29 59 13
144   3 5 23 113 | 17 47 73 7 | 83 31 19 11 | 41 61 29 13
146   3 5 29 109 | 11 61 67 7 | 59 43 31 13 | 73 37 19 17
148   3 7 29 109 | 13 83 47 5 | 101 17 19 11 | 31 41 53 23
150   3 5 29 113 | 11 89 43 7 | 53 37 47 13 | 83 19 31 17
152   3 5 41 103 | 97 7 31 17 | 23 79 37 13 | 29 61 43 19
-/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem firstNine (s : ℕ) (h : Even s) (a : 134 < s) (b : s ≤ 152) :
    IsMagicSum s := by
  have lo : 136 ≤ s := by obtain ⟨j,hj⟩ := h; omega
  exact group_ok 136 9
    0x4c2b0f41d0342513c170441f01c6119c29014030441f04c530342f0943501c2b1640b1c41d0140305c350a41f02c13044650142f14c0d1b41d01c0304413094490341f0ac3b01c430f40b1b41d014030341d0f42902c1307c5301c490bc111c417014030343b0742902c2f05c3d0141114c251c41301c030ac130f41103443094170140707c6113c2f02c03034130ec2f02c430ac1101c1d07c471ac17014030342f0d41702c1d0ec2501429044491ac1301c03
    (by decide) (by decide +kernel) s h lo (by omega)

end OMA.PrimeSemimagic

open OMA.PrimeSemimagic

theorem OMA.solution : OMA.R_oeis_a272303_R1.H1 := by
  intro n he lo hi
  by_cases h : n ≤ 152
  · exact firstNine n he lo h
  by_cases h0 : n < 202
  · have lower : 154 ≤ n := by obtain ⟨j,hj⟩ := he; omega
    exact batch0 n he lower h0
  by_cases h1 : n < 250
  · exact batch1 n he (by omega) h1
  by_cases h2 : n < 298
  · exact batch2 n he (by omega) h2
  exact middle n he (by omega) hi
