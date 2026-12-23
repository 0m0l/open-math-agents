import OMAStatements.S_oeis_a256558

/-! Exact prime-gap reduction for the two assertions in OEIS A256558. -/

namespace PrimeGapSquares
open Nat

/-- The offset appearing in the second OEIS assertion. -/
private def offset (m k : ℕ) : ℕ := (k^2-1)/m

private theorem walk_hits (f : ℕ → ℕ) (h0 : f 0 = 0) (N : ℕ)
    (hstep : ∀ j < N, f (j+1) ≤ f j + 1) :
    ∀ t ≤ f N, ∃ j ≤ N, f j = t := by
  induction N with
  | zero =>
    intro t ht
    exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    intro t ht
    by_cases h : t ≤ f N
    · obtain ⟨j, hj, he⟩ := ih (fun j hj => hstep j (by omega)) t h
      exact ⟨j, by omega, he⟩
    · have hs := hstep N (by omega)
      exact ⟨N+1, le_rfl, by omega⟩

private theorem offset_step {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k+1 ≤ m) :
    offset m (k+1) ≤ offset m k + 1 := by
  have hsq : 1 ≤ k^2 := Nat.pow_le_pow_left hk 2
  have hex : (k+1)^2 = k^2 + 2*k+1 := by ring
  have hle : (k+1)^2-1 ≤ (k^2-1)+m := by omega
  unfold offset
  have h := Nat.div_le_div_right (c := m) hle
  rwa [Nat.add_div_right _ (by omega : 0 < m)] at h

/-- Every offset up to floor((m-1)/4) occurs. -/
theorem initial_interval {m t : ℕ} (hm : 4 < m) (ht : t ≤ (m-1)/4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (m+1)/2 ∧ offset m k = t := by
  let K := (m+1)/2
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hmK : m ≤ 2*K := by dsimp [K]; omega
  have htm : 4*t+1 ≤ m := by omega
  have hp := Nat.pow_le_pow_left hmK 2
  have hmul := Nat.mul_le_mul_left m htm
  have hmt : m*t+1 ≤ K^2 := by nlinarith
  have htop : t ≤ offset m K := by
    unfold offset
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
    rw [mul_comm]
    omega
  let f : ℕ → ℕ := fun j => offset m (j+1)
  have h0 : f 0 = 0 := by simp [f, offset]
  have hs : ∀ j < K-1, f (j+1) ≤ f j+1 := by
    intro j hj
    have hineq : 2*(j+1)+1 ≤ m := by dsimp [K] at hj; omega
    exact offset_step (by omega) hineq
  have htop' : t ≤ f (K-1) := by
    dsimp [f]
    rwa [show K-1+1 = K by omega]
  obtain ⟨j, hj, he⟩ := walk_hits f h0 (K-1) hs t htop'
  exact ⟨j+1, by omega, by omega, he⟩

/-- The endpoint m/4 itself is missing whenever m is a positive multiple of four. -/
theorem missing_at_multiple_four {a k : ℕ} (ha : 0 < a) (hk : 1 ≤ k) :
    offset (4*a) k ≠ a := by
  have hpos : 0 < 4*a := by omega
  have hsq : 1 ≤ k^2 := Nat.pow_le_pow_left hk 2
  have hsub := Nat.sub_add_cancel hsq
  unfold offset
  rcases le_or_gt k (2*a) with h | h
  · have hh := Nat.pow_le_pow_left h 2
    have hlt : k^2-1 < a*(4*a) := by nlinarith
    exact _root_.ne_of_lt ((Nat.div_lt_iff_lt_mul hpos).mpr hlt)
  · have hh := Nat.pow_le_pow_left (show 2*a+1 ≤ k by omega) 2
    have hle : (a+1)*(4*a) ≤ k^2-1 := by nlinarith
    have hd := (Nat.le_div_iff_mul_le hpos).mpr hle
    omega

/-- A preceding prime within the guaranteed initial offset interval supplies a representation. -/
theorem represent_from_close_prime {n p m : ℕ} (hm : 4 < m) (hp : p.Prime)
    (hle : p ≤ n) (hgap : 4*(n-p) < m) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + (k^2-1)/m := by
  have hd : n-p ≤ (m-1)/4 := by omega
  obtain ⟨k, hk, _, he⟩ := initial_interval hm hd
  exact ⟨p, k, hp, hk, by unfold offset at he; omega⟩

/-- Unrepresented inputs must lie farther from every preceding prime. -/
theorem gap_necessary {n p m : ℕ} (hm : 4 < m) (hp : p.Prime) (hle : p ≤ n)
    (hne : ¬ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + (k^2-1)/m) :
    m ≤ 4*(n-p) := by
  by_contra! h
  exact hne (represent_from_close_prime hm hp hle h)

set_option maxRecDepth 20000 in
private theorem twelve_check :
    ∀ k : Fin 98, 1 ≤ k.val → ¬ Nat.Prime (800 - offset 12 k.val) := by decide

/-- The excluded denominator 12 really does fail, for example at n=800. -/
theorem twelve_counterexample :
    ¬ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ 800 = p + (k^2-1)/12 := by
  rintro ⟨p,k,hp,hk,he⟩
  have hpr := hp.two_le
  have hrem := Nat.div_add_mod (k^2-1) 12
  have hlt := Nat.mod_lt (k^2-1) (by decide : 0 < 12)
  have hsq : 1 ≤ k^2 := Nat.pow_le_pow_left hk 2
  have hklt : k < 98 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    norm_num at hh
    omega
  have h := twelve_check ⟨k, hklt⟩ hk
  have hpEq : p = 800 - offset 12 k := by unfold offset; omega
  exact h (hpEq ▸ hp)

-- The independent prime proofs are checked once. The small arithmetic blocks
-- then match each decoded witness to one of the verified primes.
private def trianglePrimes : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021
]

private def trianglePrime (i : ℕ) : ℕ := trianglePrimes[i]?.getD 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem triangle_prime (i : Fin 172) : (trianglePrime i.val).Prime := by
  fin_cases i
  · change Nat.Prime 2; norm_num
  · change Nat.Prime 3; norm_num
  · change Nat.Prime 5; norm_num
  · change Nat.Prime 7; norm_num
  · change Nat.Prime 11; norm_num
  · change Nat.Prime 13; norm_num
  · change Nat.Prime 17; norm_num
  · change Nat.Prime 19; norm_num
  · change Nat.Prime 23; norm_num
  · change Nat.Prime 29; norm_num
  · change Nat.Prime 31; norm_num
  · change Nat.Prime 37; norm_num
  · change Nat.Prime 41; norm_num
  · change Nat.Prime 43; norm_num
  · change Nat.Prime 47; norm_num
  · change Nat.Prime 53; norm_num
  · change Nat.Prime 59; norm_num
  · change Nat.Prime 61; norm_num
  · change Nat.Prime 67; norm_num
  · change Nat.Prime 71; norm_num
  · change Nat.Prime 73; norm_num
  · change Nat.Prime 79; norm_num
  · change Nat.Prime 83; norm_num
  · change Nat.Prime 89; norm_num
  · change Nat.Prime 97; norm_num
  · change Nat.Prime 101; norm_num
  · change Nat.Prime 103; norm_num
  · change Nat.Prime 107; norm_num
  · change Nat.Prime 109; norm_num
  · change Nat.Prime 113; norm_num
  · change Nat.Prime 127; norm_num
  · change Nat.Prime 131; norm_num
  · change Nat.Prime 137; norm_num
  · change Nat.Prime 139; norm_num
  · change Nat.Prime 149; norm_num
  · change Nat.Prime 151; norm_num
  · change Nat.Prime 157; norm_num
  · change Nat.Prime 163; norm_num
  · change Nat.Prime 167; norm_num
  · change Nat.Prime 173; norm_num
  · change Nat.Prime 179; norm_num
  · change Nat.Prime 181; norm_num
  · change Nat.Prime 191; norm_num
  · change Nat.Prime 193; norm_num
  · change Nat.Prime 197; norm_num
  · change Nat.Prime 199; norm_num
  · change Nat.Prime 211; norm_num
  · change Nat.Prime 223; norm_num
  · change Nat.Prime 227; norm_num
  · change Nat.Prime 229; norm_num
  · change Nat.Prime 233; norm_num
  · change Nat.Prime 239; norm_num
  · change Nat.Prime 241; norm_num
  · change Nat.Prime 251; norm_num
  · change Nat.Prime 257; norm_num
  · change Nat.Prime 263; norm_num
  · change Nat.Prime 269; norm_num
  · change Nat.Prime 271; norm_num
  · change Nat.Prime 277; norm_num
  · change Nat.Prime 281; norm_num
  · change Nat.Prime 283; norm_num
  · change Nat.Prime 293; norm_num
  · change Nat.Prime 307; norm_num
  · change Nat.Prime 311; norm_num
  · change Nat.Prime 313; norm_num
  · change Nat.Prime 317; norm_num
  · change Nat.Prime 331; norm_num
  · change Nat.Prime 337; norm_num
  · change Nat.Prime 347; norm_num
  · change Nat.Prime 349; norm_num
  · change Nat.Prime 353; norm_num
  · change Nat.Prime 359; norm_num
  · change Nat.Prime 367; norm_num
  · change Nat.Prime 373; norm_num
  · change Nat.Prime 379; norm_num
  · change Nat.Prime 383; norm_num
  · change Nat.Prime 389; norm_num
  · change Nat.Prime 397; norm_num
  · change Nat.Prime 401; norm_num
  · change Nat.Prime 409; norm_num
  · change Nat.Prime 419; norm_num
  · change Nat.Prime 421; norm_num
  · change Nat.Prime 431; norm_num
  · change Nat.Prime 433; norm_num
  · change Nat.Prime 439; norm_num
  · change Nat.Prime 443; norm_num
  · change Nat.Prime 449; norm_num
  · change Nat.Prime 457; norm_num
  · change Nat.Prime 461; norm_num
  · change Nat.Prime 463; norm_num
  · change Nat.Prime 467; norm_num
  · change Nat.Prime 479; norm_num
  · change Nat.Prime 487; norm_num
  · change Nat.Prime 491; norm_num
  · change Nat.Prime 499; norm_num
  · change Nat.Prime 503; norm_num
  · change Nat.Prime 509; norm_num
  · change Nat.Prime 521; norm_num
  · change Nat.Prime 523; norm_num
  · change Nat.Prime 541; norm_num
  · change Nat.Prime 547; norm_num
  · change Nat.Prime 557; norm_num
  · change Nat.Prime 563; norm_num
  · change Nat.Prime 569; norm_num
  · change Nat.Prime 571; norm_num
  · change Nat.Prime 577; norm_num
  · change Nat.Prime 587; norm_num
  · change Nat.Prime 593; norm_num
  · change Nat.Prime 599; norm_num
  · change Nat.Prime 601; norm_num
  · change Nat.Prime 607; norm_num
  · change Nat.Prime 613; norm_num
  · change Nat.Prime 617; norm_num
  · change Nat.Prime 619; norm_num
  · change Nat.Prime 631; norm_num
  · change Nat.Prime 641; norm_num
  · change Nat.Prime 643; norm_num
  · change Nat.Prime 647; norm_num
  · change Nat.Prime 653; norm_num
  · change Nat.Prime 659; norm_num
  · change Nat.Prime 661; norm_num
  · change Nat.Prime 673; norm_num
  · change Nat.Prime 677; norm_num
  · change Nat.Prime 683; norm_num
  · change Nat.Prime 691; norm_num
  · change Nat.Prime 701; norm_num
  · change Nat.Prime 709; norm_num
  · change Nat.Prime 719; norm_num
  · change Nat.Prime 727; norm_num
  · change Nat.Prime 733; norm_num
  · change Nat.Prime 739; norm_num
  · change Nat.Prime 743; norm_num
  · change Nat.Prime 751; norm_num
  · change Nat.Prime 757; norm_num
  · change Nat.Prime 761; norm_num
  · change Nat.Prime 769; norm_num
  · change Nat.Prime 773; norm_num
  · change Nat.Prime 787; norm_num
  · change Nat.Prime 797; norm_num
  · change Nat.Prime 809; norm_num
  · change Nat.Prime 811; norm_num
  · change Nat.Prime 821; norm_num
  · change Nat.Prime 823; norm_num
  · change Nat.Prime 827; norm_num
  · change Nat.Prime 829; norm_num
  · change Nat.Prime 839; norm_num
  · change Nat.Prime 853; norm_num
  · change Nat.Prime 857; norm_num
  · change Nat.Prime 859; norm_num
  · change Nat.Prime 863; norm_num
  · change Nat.Prime 877; norm_num
  · change Nat.Prime 881; norm_num
  · change Nat.Prime 883; norm_num
  · change Nat.Prime 887; norm_num
  · change Nat.Prime 907; norm_num
  · change Nat.Prime 911; norm_num
  · change Nat.Prime 919; norm_num
  · change Nat.Prime 929; norm_num
  · change Nat.Prime 937; norm_num
  · change Nat.Prime 941; norm_num
  · change Nat.Prime 947; norm_num
  · change Nat.Prime 953; norm_num
  · change Nat.Prime 967; norm_num
  · change Nat.Prime 971; norm_num
  · change Nat.Prime 977; norm_num
  · change Nat.Prime 983; norm_num
  · change Nat.Prime 991; norm_num
  · change Nat.Prime 997; norm_num
  · change Nat.Prime 1009; norm_num
  · change Nat.Prime 1013; norm_num
  · change Nat.Prime 1019; norm_num
  · change Nat.Prime 1021; norm_num

-- Each base-16384 digit packs six bits of k and the index of a verified prime.
-- The generator is pack_triangle.py.
private def triangleCodes : Array ℕ := #[
  28438065520339045073440458522003065021431004500916197787704341009942106581747059100064677516230354409069196396960163192789630315397120,
  42857334349234651472717477041064877746326595724375877709458621047879595436572598828892827885346619160360579846454541787714533546099330,
  57187536548672140952652307726421850800175726664745085996761254243752644772903103866745099826099068762845577651248570620143564608373827,
  85222904246016309072375649842044282810502523064003482057855827413682188450905759757552144818643769866828015097492522871543415296771525,
  96805688664284294856094269162575925201971886215262940620468286814951026640882931461651703113733590154424200398829175468802635155523458,
  119297780219467998567296471639595108217972674033588695136358208843368203411684734333204902674697217605235327439177091707847850532636931,
  133493004319031857974184671620795222469652736932581401466653124178439374997696772146371783404350400809344872071665632202278707584322178,
  147958848010316956152874332849880379610229981530863493638644659840657961689032338428269929601842252936795003592644306712248489674394562,
  164950981002346379685865040931355686356927279712783937941036487098066776559184145077738339915111496355827547204664710518216055232417092,
  151199403154727475005238866721318861880725310284575340337512385445775116811078858560541524388657871595002952026590503459432341330595588,
  190549824663423764132520157488458131767087620910035673057040750673581112495059312759073175841409655649414976670709533011844187584303171,
  212998227706716686221536733484266372970736862958371465817643910381890271802095698818971077811473246805605969007608048286971998895100227,
  221782914444827647612437427953277712315554310929053159789568880482152572963941471865285203675193795523895010776940127663779816279249602,
  235980020447780764464991591268371694154663244338807451333226736494741469049989299269021829060010125942569353955459010478676399969539013,
  258427405453144858893580993371489574816142780802331281248737912093702933666379321423337639575059717636357355193291678527350169573283140,
  242059616067114479356757171711521403190042109953122023643977164538660877484372291590398198924264089483928173724649972136596595064035010,
  275820162170010022085780272602587456782714593884154186474548772965196048269322054665983674458446626822797871376428582005969791757686787,
  287133523721568237918426604305423183677758243606386855950374039327907150495348898894365603626412057085031645562651282551638285288102083,
  312376777826450145327061326794124014727936035325429625151744807686550178930594149306324856657738218115435237398992494565689097295256068,
  318410976321863205983028280006900518510679021798629642508263114590199521253905488940432830744091596817295778257464361488613605290122114,
  340991958496055856842593945242680531475993910885882383837905757292271249004485981282984910451421418786335676534292086041403621217688522,
  330035905892747103355794978216101171035148476310424683803810984863675601391705452539803271625066439458191134182987115350094823036050066,
  349866732754834742011213305673184964918868716438705792977157701426745293023192644412679401164692490449377769874863868051540055995572035,
  377904840609160464116870365647155014363893188501828604385234208188057259600235751334205044184643697201653593756336081466642853827551299,
  369787151559298258279388895631115741141389536750036873087390200202903679416691326920130237985977570973146522681158810964267850448003461,
  400620278372523471902685295945968392966931373186545782762773141955435533941710848880199916419396395432876142374903925937297358526210691,
  423112870818242535859752650092277006153904559340331183728581354404359754696880757482022740604930413644557838983933256247265848362902531,
  429058346590633196638437615732120001318195812267921831610416558995911477434441698028674420586220636838921152212351466562263660382922050,
  420940489633712985490660361079882447735578315324093659363982913420735087746683916594107214236899640369985623097625548114859576391738699,
  451817803151758975982274085527062961133196850328828210653520433613292288599009243895346320738708043111135848005332703912887724081702413,
  471382456420648031019555294305339354953643232371012406007501552024170829383427497920568217340634918959939369017834441713833431217072197,
  480122943008057914199576747584594364295217453301457046558508592920833074702410655814503605052445914699885981082246851003939545886599554
]

private def triangleCode (n : ℕ) : ℕ :=
  ((triangleCodes[n/32]?.getD 0) / 16384^(n%32))%16384

private def triangleWitness (n : ℕ) : ℕ := triangleCode n % 64

private abbrev TriangleBlockOK (block : ℕ) : Prop :=
  ∀ i : Fin 32, let n := 32*block+i.val
    1 < n → 1 ≤ triangleWitness n ∧ triangleCode n / 64 < 172 ∧
      n-triangleWitness n*(triangleWitness n+1)/4 = trianglePrime (triangleCode n/64)

set_option maxRecDepth 8000 in
private theorem triangle_block_0 : TriangleBlockOK 0 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_1 : TriangleBlockOK 1 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_2 : TriangleBlockOK 2 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_3 : TriangleBlockOK 3 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_4 : TriangleBlockOK 4 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_5 : TriangleBlockOK 5 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_6 : TriangleBlockOK 6 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_7 : TriangleBlockOK 7 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_8 : TriangleBlockOK 8 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_9 : TriangleBlockOK 9 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_10 : TriangleBlockOK 10 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_11 : TriangleBlockOK 11 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_12 : TriangleBlockOK 12 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_13 : TriangleBlockOK 13 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_14 : TriangleBlockOK 14 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_15 : TriangleBlockOK 15 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_16 : TriangleBlockOK 16 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_17 : TriangleBlockOK 17 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_18 : TriangleBlockOK 18 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_19 : TriangleBlockOK 19 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_20 : TriangleBlockOK 20 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_21 : TriangleBlockOK 21 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_22 : TriangleBlockOK 22 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_23 : TriangleBlockOK 23 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_24 : TriangleBlockOK 24 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_25 : TriangleBlockOK 25 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_26 : TriangleBlockOK 26 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_27 : TriangleBlockOK 27 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_28 : TriangleBlockOK 28 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_29 : TriangleBlockOK 29 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_30 : TriangleBlockOK 30 := by decide

set_option maxRecDepth 8000 in
private theorem triangle_block_31 : TriangleBlockOK 31 := by decide

private theorem triangle_blocks (block : ℕ) (hb : block < 32) :
    TriangleBlockOK block := by
  interval_cases block
  · exact triangle_block_0
  · exact triangle_block_1
  · exact triangle_block_2
  · exact triangle_block_3
  · exact triangle_block_4
  · exact triangle_block_5
  · exact triangle_block_6
  · exact triangle_block_7
  · exact triangle_block_8
  · exact triangle_block_9
  · exact triangle_block_10
  · exact triangle_block_11
  · exact triangle_block_12
  · exact triangle_block_13
  · exact triangle_block_14
  · exact triangle_block_15
  · exact triangle_block_16
  · exact triangle_block_17
  · exact triangle_block_18
  · exact triangle_block_19
  · exact triangle_block_20
  · exact triangle_block_21
  · exact triangle_block_22
  · exact triangle_block_23
  · exact triangle_block_24
  · exact triangle_block_25
  · exact triangle_block_26
  · exact triangle_block_27
  · exact triangle_block_28
  · exact triangle_block_29
  · exact triangle_block_30
  · exact triangle_block_31

private theorem triangle_check (n : Fin 1001) (hn : 1 < n.val) :
    1 ≤ triangleWitness n.val ∧ triangleCode n.val/64 < 172 ∧
    n.val-triangleWitness n.val*(triangleWitness n.val+1)/4 = trianglePrime (triangleCode n.val/64) := by
  let block := n.val/32
  have hnlt := n.isLt
  have hb : block < 32 := by dsimp [block]; omega
  let i : Fin 32 := ⟨n.val%32, by omega⟩
  have heq : 32*block+i.val = n.val := by dsimp [i,block]; omega
  have h := triangle_blocks block hb i
  change (1 < 32*block+i.val → _) at h
  simp only [heq] at h
  exact h hn

/-- Each index in the initial triangular-offset range has a kernel-checked representation. -/
theorem triangle_small {n : ℕ} (hn : 1 < n) (hN : n ≤ 1000) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k*(k+1)/4 := by
  obtain ⟨hk, hi, he⟩ := triangle_check ⟨n, by omega⟩ hn
  let k := triangleWitness n
  let u := k*(k+1)/4
  have hu : n-u = trianglePrime (triangleCode n/64) := he
  have hp : (n-u).Prime := by
    rw [hu]
    exact triangle_prime ⟨triangleCode n/64, hi⟩
  have hle : u ≤ n := by
    have htwo := hp.two_le
    omega
  exact ⟨n-u, k, hp, hk, (Nat.sub_add_cancel hle).symm⟩

end PrimeGapSquares

namespace OMA.R_oeis_a256558_R1

open PrimeGapSquares

/-- The triangular-offset claim after the certified prefix and the first two offsets. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → ¬ n.Prime → ¬ (n-1).Prime →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k*(k+1)/4

/-- A square-offset representation remains to be found only when every preceding
prime lies beyond the verified initial consecutive offset interval. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 < m → m ≠ 12 → ∀ n : ℕ, 1 < n →
    (∀ p : ℕ, p.Prime → p ≤ n → m ≤ 4*(n-p)) →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + (k^2-1)/m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256558.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases hN : n ≤ 1000
    · exact triangle_small hn hN
    by_cases hp : n.Prime
    · exact ⟨n,1,hp,le_rfl,by simp⟩
    by_cases hprev : (n-1).Prime
    · exact ⟨n-1,2,hprev,by decide,by norm_num; omega⟩
    exact h1 n (by omega) hp hprev
  · intro m hm hm12 n hn
    by_cases hgap : ∀ p : ℕ, p.Prime → p ≤ n → m ≤ 4*(n-p)
    · exact h2 m hm hm12 n hn hgap
    · push Not at hgap
      obtain ⟨p, hp, hpn, hclose⟩ := hgap
      exact represent_from_close_prime hm hp hpn hclose

end OMA.R_oeis_a256558_R1
