import OMAReductions.R_mo_501409_R1

-- Reduction mo-501409.R1.H2.R1 of step mo-501409.R1.H2
-- Credit: @StarrySky123123
-- Source: https://mathoverflow.net/questions/501409
-- Source: https://oeis.org/A387790
-- The primality and gap lemmas adapt the same author's certificate in
-- https://github.com/lefttosolve2/open-math-agents/pull/321749
/-!
# A finite sumset certificate and two counting estimates

For the first interval, pack the prime and prefix tables, verify successive
prime ranks, then compute a threefold sumset by shifted unions. No primality,
prefix sum, or coverage assertion in the data is assumed.

For the tail put r = floor(n^(1/4)) and m = n-r. The box used below
makes the only possible lifts of the residue r modulo m equal to r and n.
Thus a lower bound on a modular count and an upper bound on a much
smaller exact count would suffice. Both estimates remain open. Counts
use ordered triples and permit repetitions.
-/

namespace OMA.R_mo_501409_R1_H2_R1

open Finset OMA.S_mo_501409

/-- Trial division by all small primes is expressed as one gcd.
The two factorial thresholds cover every entry in the table. -/
private theorem recognizer (x : ℕ) (hx : x ≤ 104976) :
    (if x ≤ 18 then decide x.Prime else if x ≤ 324 then
      x.gcd (Nat.factorial 18) == 1 else x.gcd (Nat.factorial 324) == 1) = true ↔ x.Prime := by
  have test (m : ℕ) (hm : 1 ≤ m) (lt : m < x) (sq : x ≤ m^2) :
      (x.gcd (Nat.factorial m) == 1) = true ↔ x.Prime := by
    rw [beq_iff_eq]
    change x.Coprime m.factorial ↔ x.Prime
    refine ⟨fun co => ?_, fun hp => hp.coprime_factorial_of_lt lt⟩
    by_contra h
    have big := (Nat.coprime_factorial_iff (by omega : x≠1)).mp co
    have small := Nat.minFac_sq_le_self (by omega : 0<x) h
    nlinarith
  split_ifs with h g
  · simp
  · exact test 18 (by decide) (by omega) g
  · exact test 324 (by decide) (by omega) hx

private theorem gap_count {a b i : ℕ} (ha : Nat.count Nat.Prime (a+1) = i)
    (hab : a < b) (gap : ∀ d < b-a-1, ¬(a+1+d).Prime) :
    Nat.count Nat.Prime b = i := by
  have f (d : ℕ) (hd : d ≤ b-a-1) : Nat.count Nat.Prime (a+1+d) = i := by
    induction d with
    | zero => exact ha
    | succ d ih =>
      rw [← Nat.add_assoc, Nat.count_succ_eq_count_iff.mpr (gap d (by omega))]
      exact ih (by omega)
  simpa only [show a+1+(b-a-1) = b by omega] using f (b-a-1) le_rfl

/-- Prove that the encoded values are actual prime prefix sums. -/
private theorem table (K : ℕ) (P W : ℕ → ℕ) (p0 : P 0 = 1) (w0 : W 0 = 0)
    (hp : let ok := fun x : ℕ => if x ≤ 18 then decide x.Prime else if x ≤ 324 then
        x.gcd (Nat.factorial 18) == 1 else x.gcd (Nat.factorial 324) == 1
      (∀ i < K, P i < P (i+1) ∧ P (i+1) ≤ 104976 ∧ ok (P (i+1)) = true ∧
       (∀ j < P (i+1)-P i-1, ok (P i+1+j) = false) ∧ W (i+1) = W i + P (i+1))) :
    ∀ i ≤ K, W i = S i := by
  have h (i : ℕ) (hi : i ≤ K) : Nat.count Nat.Prime (P i+1) = i ∧ W i = S i := by
    induction i with
    | zero =>
      rw [w0, p0]
      exact ⟨by decide, by simp [S]⟩
    | succ i ih =>
      obtain ⟨rank,weight⟩ := ih (by omega)
      obtain ⟨inc,small,ok,skips,sw⟩ := hp i hi
      have pr := (recognizer _ small).mp ok
      have idx : Nat.count Nat.Prime (P (i+1)) = i := by
        refine gap_count rank inc ?_
        intro j hj primej
        have yes := (recognizer _ (show P i+1+j ≤ 104976 by omega)).mpr primej
        exact Bool.false_ne_true ((skips j hj).symm.trans yes)
      have eq : P (i+1) = Nat.nth Nat.Prime i := by
        simpa only [idx] using (Nat.nth_count pr).symm
      constructor
      · rw [Nat.count_succ_eq_succ_count_iff.mpr pr, idx]
      · rw [sw,weight,eq]
        exact (sum_range_succ _ _).symm
  exact fun i hi => (h i hi).2

/-- Read one summand from a set bit in the union of translates. -/
private theorem extract (a : List ℕ) (f : ℕ → ℕ) (b n : ℕ)
    (h : (a.foldr (fun s m => m ||| (b <<< f s)) 0).testBit n = true) :
    ∃ s ∈ a, ∃ t, b.testBit t = true ∧ n = t + f s := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨s,hs,u⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,u⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨x,by simp,n-f x,h.2,Nat.sub_add_cancel h.1 |>.symm⟩

private theorem from_bits (K N : ℕ) (W : ℕ → ℕ) (hw : ∀ i ≤ K, W i = S i)
    (bits :
      let a := (List.range K).map (fun i => W (i+1))
      let b := a.foldr (fun s m => m ||| ((1 : ℕ) <<< s)) 0
      let d := a.foldr (fun s m => m ||| (b <<< s)) 0
      let t := a.foldr (fun s m => m ||| (d <<< (2*s))) 0
      let mask := ((1 : ℕ) <<< (N-5339)) - 1
      ((t >>> 5340) &&& mask) = mask) :
    ∀ n, 5340 ≤ n → n ≤ N →
      ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k := by
  intro n lo hi
  let a := (List.range K).map (fun i => W (i+1))
  let b := a.foldr (fun s m => m ||| ((1 : ℕ) <<< s)) 0
  let d := a.foldr (fun s m => m ||| (b <<< s)) 0
  let t := a.foldr (fun s m => m ||| (d <<< (2*s))) 0
  let mask := ((1 : ℕ) <<< (N-5339)) - 1
  have hm : mask.testBit (n-5340) = true := by
    rw [show mask = 2^(N-5339)-1 by simp [mask,Nat.shiftLeft_eq],
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hit := congrArg (fun x : ℕ => x.testBit (n-5340)) bits
  change ((t >>> 5340) &&& mask).testBit (n-5340) = mask.testBit (n-5340) at hit
  rw [Nat.testBit_and,Nat.testBit_shiftRight,hm,Nat.add_sub_of_le lo,Bool.and_true] at hit
  obtain ⟨z,hz,u,hu,ez⟩ := extract a (fun s => 2*s) d n hit
  obtain ⟨y,hy,v,hv,ey⟩ := extract a id b u hu
  obtain ⟨x,hx,q,hq,ex⟩ := extract a id 1 v hv
  have q0 : q = 0 := by
    rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow] at hq
    simpa [eq_comm] using hq
  have lift (s : ℕ) (hs : s ∈ a) : ∃ i, 1 ≤ i ∧ s = S i := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact ⟨i+1,by omega,hw (i+1) (List.mem_range.mp hi)⟩
  obtain ⟨i,hi,rfl⟩ := lift x hx
  obtain ⟨j,hj,rfl⟩ := lift y hy
  obtain ⟨k,hk,rfl⟩ := lift z hz
  exact ⟨i,j,k,hi,hj,hk,by simp only [ez,ey,ex,q0,id_eq,zero_add]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- P uses 16-bit fields with a sentinel 1. W uses 24-bit fields starting
at zero. The low field comes first in both extractions. -/
theorem interval : ∀ n, 5340 ≤ n → n ≤ 4000000 →
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k := by
  let P := fun i : ℕ => (0x13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b00070005000300020001 >>> (16*i)) % 65536
  let W := fun i : ℕ => (0x18780d18642e185055183c801828bd18150218015317edb417da1717c68417b2f3179f68178be11778601764e5175178173e0f172aa817174b1703f416f0a516dd5c16ca1716b6d416a39d169070167d49166a3016572316441c16311f161e40160b6f15f8a215e5e115d32215c06915adb4159b011588521575bb15632c1550af153e36152bc31519521506f314f4a014e25914d01814bde114abb014998514875c14753914631a1450fd143ef0142cf5141b0014091113f72a13e55313d38213c1bd13affa139e4f138ca8137b031369621357c713463a1334b71323361311c713005e12eefb12dd9c12cc4312bafc12a9b712987e12875112762a12651512540a12430512320812211512102411ff3d11ee7411ddb311ccf811bc4711ab98119af3118a501179b311692011588f11480811378311270811168f11061c10f5b310e56210d52310c4e610b4ad10a48210945d10843c10741d10640e10540b10440e10341310242410143b1004620ff48f0fe4be0fd5030fc54e0fb59b0fa5ee0f96470f86a40f77030f676e0f57ef0f48840f391d0f29c20f1a690f0b160efbc70eec7a0edd330ecdf00ebebf0eaf960ea0710e915a0e824d0e73420e643b0e55420e46530e37660e288b0e19b60e0ae50dfc220ded690ddeb20dd0010dc1660db2d10da4420d95bb0d873e0d78c90d6a580d5bed0d4d900d3f370d30e00d22950d145a0d06250cf7f60ce9cf0cdbae0ccd910cbf7a0cb1710ca3720c95750c87820c799b0c6bb60c5ddb0c50060c42330c34660c269d0c18d60c0b190bfd620befb70be2140bd4870bc6fc0bb9750babf00b9e6f0b90f60b838d0b76380b68e90b5baa0b4e6d0b41400b34150b26f40b19d50b0cc20affb30af2b00ae5af0ad8b40acbbd0abecc0ab1e10aa4fc0a98190a8b520a7e970a71de0a65290a58760a4bd90a3f440a32b30a262a0a19a70a0d300a00bd09f45009e7ef09db9009cf3509c2f409b6c309aa94099e6f09925e098653097a4c096e5109625c095673094a92093eb50932e609271b091b58090f9f0903e808f84d08ecb408e12108d59408ca0b08be9008b32108a7bc089c5f0891080885b7087a70086f310864040858db084db808429d083788082c77082174081681080b900800a307f5bc07ead707dffe07d52f07ca6e07bfb107b4fc07aa51079fa8079509078a70077fd9077546076abb0760360755b5074b360740bb073646072bd707217007170d070cac07025506f80c06edcf06e39606d96506cf4406c52506bb1206b11506a71e069d2906933a06894f067f6c067593066bcc06621f065876064ed3064538063ba906322006289b061f240615b3060c480602e905f99005f03b05e6ec05dd9f05d45605cb1305c1de05b8af05af8405a65f059d3c05941f058b1805821305791a057025056736055e4d05556c054c8f0543b4053ae90532260529670520aa0517fd050f580506b904fe1e04f59b04ed2a04e4c104dc6204d40504cbac04c35904bb0804b2c704aa8804a255049a2c0492050489e20481c10479ac04719d0469980461a10459b40451c90449e804420d043a3a04326b042a9e0422d5041b12041357040ba204040303fc6603f4d903ed4e03e5d503de6203d6f503cf9403c83d03c0e803b99703b24803aafd03a3b8039c8103955a038e3b03872803801f037922037227036b3003643f035d60035687034fb40348e7034222033b670334ae032e0103275e0320bd031a2003139b030d1803069903002002f9bb02f36002ed0b02e6b802e06b02da2202d3db02cd9a02c75d02c12e02bb0302b4e002aec102a8aa02a299029c8c02968502908a028a970284b0027ed502790002732f026d600267950261cc025c0d02565a0250ad024b0202455b023fbc023a2302348e022efb02296c0223eb021e7402190f0213b2020e5b02090a0203db01feb201f98b01f47001ef5901ea4401e53301e02801db1f01d61c01d11d01cc2001c73501c25401bd7f01b8b001b3e301af1c01aa5b01a59e01a0ed019c440197a1019304018e710189e60185650180e6017c7d01781a0173bd016f68016b190166d001628b015e48015a090155dc0151b5014d9001497501455c01414d013d4401393d013540013145012d5001295f01257a01219b011dc40119f3011628011261010ea8010af501074801039f00fffe00fc6700f8d800f54d00f1d600ee6300eaf200e78500e42600e0cb00dd7200da1d00d6d600d39900d05e00cd2700c9f200c6c700c39e00c08100bd6e00ba6900b76800b46f00b17a00ae8b00aba400a8c100a5e400a30d00a03e009d79009abc00980900955e0092b9009018008d83008af00088630085dc0083590080d8007e61007bf600798d0077280074c9007270007019006dc8006b7d00693c0067010064c8006295006068005e45005c28005a1d00581400561700542000522d005042004e5b004c7c004aa90048da00470d0045440043830041c8004011003e60003cb1003b0c0039690037d000363f0034b200332d0031ae003033002ebe002d4f002be8002a8700292a0027cf00267e0025330023f60022bd002186002053001f2e001e13001cfa001be5001ad60019c90018c20017c10016c60015d50014e60013fd001318001235001156001083000fbc000ef7000e36000d77000cc2000c0f000b62000abb000a1800097b0008e400084f0007c400073b0006b80006390005c800055b0004f00004890004240003c300036a0003170002c800027f0002380001f50001b800017d0001480001190000ee0000c50000a000008100006400004d00003a00002900001c00001100000a000005000002000000 >>> (24*i)) % 16777216
  refine from_bits 680 4000000 W (table 680 P W rfl rfl ?_) ?_
  · decide +kernel
  · decide +kernel

private theorem index_bound (i : ℕ) : i ≤ S i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := (Nat.prime_nth_prime i).pos
    change i+1 ≤ ∑ k ∈ range (i+1), Nat.nth Nat.Prime k
    rw [sum_range_succ]
    exact Nat.add_le_add ih h

/-- Only two lifts can occur in the box. -/
private theorem lifts {m r t : ℕ} (h : t < 2*m) (e : t % m = r) :
    t = r ∨ t = m+r := by
  by_cases lt : t < m
  · exact Or.inl ((Nat.mod_eq_of_lt lt).symm.trans e)
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ t), Nat.mod_eq_of_lt (by omega : t-m < m)] at e
    omega

/-- A lower bound for a single residue of a threefold convolution.
All three indices range over the same explicit set. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000000 < n →
    let r := n.sqrt.sqrt
    let m := n-r
    let A := (Icc 1 n).filter fun i => 2*S i < m
    2*r.sqrt < ((A ×ˢ A ×ˢ A).filter fun (i,j,k) =>
      (S i + S j + 2*S k) % m = r).card

/-- An upper bound on the ordered representation function. No lower
bound, congruence, or restriction to the previous box occurs here. -/
def H2 : Prop :=
  ∀ t : ℕ,
    let I := Icc 1 t
    ((I ×ˢ I ×ˢ I).filter fun (i,j,k) =>
      S i + S j + 2*S k = t).card ≤ 2*t.sqrt

theorem main : H1 → H2 → OMA.R_mo_501409_R1.H2 := by
  intro lower upper n hn
  rcases le_or_gt n 4000000 with small | big
  · exact interval n (by omega) small
  let r := n.sqrt.sqrt
  let m := n-r
  let A := (Icc 1 n).filter fun i => 2*S i < m
  let I := Icc 1 r
  let C := (A ×ˢ A ×ˢ A).filter fun (i,j,k) => (S i + S j + 2*S k) % m = r
  let D := (I ×ˢ I ×ˢ I).filter fun (i,j,k) => S i + S j + 2*S k = r
  have more : D.card < C.card := lt_of_le_of_lt (upper r) (lower n big)
  obtain ⟨⟨i,j,k⟩,hit,miss⟩ := not_subset.mp (fun h : C ⊆ D =>
    (not_le.mpr more) (card_le_card h))
  simp only [C,A,mem_filter,mem_product,mem_Icc] at hit
  obtain ⟨⟨⟨⟨hi,_⟩,bi⟩,⟨⟨hj,_⟩,bj⟩,⟨⟨hk,_⟩,bk⟩⟩,modEq⟩ := hit
  rcases lifts (by omega : S i + S j + 2*S k < 2*m) modEq with low | high
  · exfalso
    apply miss
    simp only [D,I,mem_filter,mem_product,mem_Icc]
    have := index_bound i
    have := index_bound j
    have := index_bound k
    omega
  · have le : r ≤ n := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
    exact ⟨i,j,k,hi,hj,hk,by rw [high]; exact (Nat.sub_add_cancel le).symm⟩

end OMA.R_mo_501409_R1_H2_R1
