import OMAReductions.R_oeis_a292876_R1
import Mathlib

-- The upper part is verified by reverse induction. Each start reaches
-- either a larger in-range value or an explicitly checked prime.
namespace OMA.P_oeis_a292876_R1_H1


open ArithmeticFunction

-- The trial-division proof for the small table is adapted from
-- @Falcury's proofs/oeis-a237712.R1.H1.lean.
private def scan (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d*d) then true
    else if Nat.beq (p % d) 0 then false else scan p fuel (d+1)

private theorem scan_spec (p fuel d : ℕ) : scan p fuel d = true ↔
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    simp only [scan, Nat.blt_eq, Nat.beq_eq]
    by_cases h : p < d*d
    · simp only [if_pos h, true_iff]
      intro m hdm _ hm
      have := Nat.mul_le_mul hdm hdm
      omega
    · simp only [if_neg h]
      by_cases hd : p % d = 0
      · simp only [if_pos hd, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · rw [if_neg hd, ih]
        constructor
        · intro tail m hm hb hsq
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact fun hz => hd (Nat.mod_eq_zero_of_dvd hz)
          · exact tail m hlt (by omega) hsq
        · intro hall m hm hb hsq
          exact hall m (by omega) (by omega) hsq

private def trialPrime (p : ℕ) : Bool := Nat.ble 2 p && scan p p 2

private theorem trialPrime_spec (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  rw [trialPrime, Bool.and_eq_true, Nat.ble_eq, scan_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun m hm hroot => h m hm ?_ (Nat.le_sqrt.mp hroot)⟩
    have := Nat.sqrt_le_self p
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun m hm _ hsq => h m hm (Nat.le_sqrt.mpr hsq)⟩

private def tiny : ℕ := 0x20808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
private theorem tiny_ok (p : Fin 1001) : tiny.testBit p.val = trialPrime p.val := by
  revert p
  decide +kernel

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

private def fac320 : ℕ := 0x72b20ce22e5616f923901a946b02b2ad0417882d9172d88c1940fec763b0cdf02ca5862cfa70e47fb8fd10615bf61187cd564a017355802212a526453e1fb9791014f070d77f8ff4dd54a6d1d58969293734e0b6bc22f3ceea788aa33be35eed4bdc1c8ceb94084399d98e13e69a2b9fa6c5583836a15798ba1a10edd81160a15662cdf587df6b816c570f9b11a466d1b4c328180f614e964f3a5ec61c3f2b759b21687a122f9faefc86fe69a3efd14829639596eb7f2de6eab6b444d06233d34d0651e6fed17db4d0025e58db7cad8824c3e93ed24df588a0a4530be2676e995f870172b9e765ec2886bce140000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16384 in
private theorem fac320_ok : fac320 = Nat.factorial 320 := by decide +kernel

private def fac600 : ℕ := 0x30fe96c5130d96281e30d034086d886a581c48f25c801401c65a7f276a61a378100b4d8b1606d2d04c2a652e28c4ce6652283afaddf53787cb701688f4ab70daf4cab53f93d7e71cf2e84d9725d6bffbe8bd4b8e93435ca19c8fffd60142abdd0b8ed5e9265087bebfb8be0623f7b35913e6b1d015766096ac55400a784f7801d406b01ca459b4bef2b3b5cd97e2442b63d69aee6e4a37532ec9a0737f3dd08790e5a5d4a537735f67bf86ff8c8000117d8c015db5a450fbb49778dc5ed9d9de8540065d3ae9e2226aff448176cfec2ce07de76b15ae8fc66881734dc65164a19f95ad25ba4b613ca891be9497c1dae216d7b16a21a11318db6b03246fc8874707556d87b1499de3e3ce7d80686b98de481b73c1081b9b23956965164461fc3e1910c698c34720308c4e66deb1fd9272cfc1c2c79b27da491937d00e063db8ec7b8b4d5c3bb68f6cac31352ff7ce78bbdd55a38e23c16ecc1faa7fc7b7f31e0d0c83bfe2e4202124d74892a07f4fa7c7422c9911c184e39e6128f69d7dc9aec52cabc36a9a5c8a58f90eb39c89481658f12e9678e8b4d81acc1fcb30ece429377b3fc31370003651c33a7b1b8b77a289c230bac4db3a78d4878a063f5d3cdd9c40c7d441fe27fca109b07daa2bd1fa4fba2db928b9c55efb921e4b92a6230a979024b639a36260cd4122fdf06ecfc8e3321bf63ff01098f55af625ab7d34300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16384 in
private theorem fac600_ok : fac600 = Nat.factorial 600 := by decide +kernel

private def fac1000 : ℕ := 0x2a2a773338969b740de6e2b291fd8dd6ee62a2b41525ab61cbe52489b6cf344c23231711b6d9f34e0f13ab50eaf1ad3dd92771ec26b4b9ea80411c866b1ccbd855f8326edab10832755e1682d3e7a91335e3670329bc1571b5208d72f7d6be81483a6e6708abf913b789f41838e9a73c1ba82e3a956570405a660a17e1125838bc810c8d2c63915481914ea202867a563a41b6aefef5feac300a78803a30eb995208842ebeba8729397a8cd9087e28fb155a3de0f18dd90e64a9293af6487a5aabdab855fa254fcbdc9f1116060bc2e2b4410e55e7368b844d9bf0aeca92deb017def69af777e8d4edb1f1b926ae01df3366abb9e4568fc08fe255b68bca0e48382a8e6df1c7b0ba33bc2225cc512b39176a26b13098e733e51417224be36fbd933a8a7d98a08f356cf010f0fc59b9f1e32d3fb43209a82fa0e7f69e302fcb0f20362b86cbbeb08b81b1ba07f08ab119ce5e092d09996b710588779327d91ee80eb679a99f0fdca7eb4a50ef174295e94d590e3cf8bf37d23e5b22dcd79a4ac2c1ea7d1d55170789fcd2fcbb3ea52ead4f7116f862578f5e22421c90cd0a7ee095903150631f27305191429a54cace66dd076c51a94034b31bebec406ee460181225e03a9a22c51e6a2a8db4a94fd352605115caf251b14df0cec523c48b79b58b0fc0676792d38a0d61523eb75f5cbc33ebda1b19933878ce7050356bd228ce9327a9916f9ff3bb5b6beedfe5382b861d6c4da52a9754b6feec8a99372b43afa7808836d281c5b2cdf791cf76d6c737aad32c5ed7475855fc15c3f45c4705dd0d6b4078656d027cfee6f37772e03c35c0dcbbdaa25ea64d6865c87cac0a9a999eb88d7a16515811a77192071189c353c1e72242a4f3106cef2bad1075549b4efd6885690f3f58c1f4686951cc543118428ec653e3c6fbdb427930f624680672c1e70c25db7e7b67016a95b30dba56d0083759eac93a8e4d0c54853aa43f197b96fd70696ae5750d7d1f0427b8dbcfafc8b9924d51340fbf71bc22780fba76525f5e5b91a2461983b60bf087dfdd89dcbc6f7892d9e4c5d55d106d45f77e4fc1c44a376d693bfb8b160f12ed1bdf5f4f1127e61d9dec2dc1bba43a6ff47d294de7a67cdf3ef90937667092517e985642d195031c6f5339c1cea607a699c55e75c5479cbd30ddaccab307472aa67a6a9a547d7e1eba123144193e6d2933556ddeb516151eacf0b48ce08892236abfb74bf0cee3a0e45997301027f2a53990697694f14de4fac0c908eeaeedf3dbb45c4ce9f744fef88ec1068c52056b16da099e1fb620bd90de25534b5e820b367a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16384 in
private theorem fac1000_ok : fac1000 = Nat.factorial 1000 := by decide +kernel

private def fac2100 : ℕ := 0x237a9e69e60770a3c5de81c7ceaf0ba8e969cfd72ce405327b718e33070a9b7254d048966b951201a9837ae5553b52d210619f5f964fe04e42a0d6bcf2bc150dfd0b0cf4896d8ef75012ac86c748bd81bf437bcb566d636af9107c56cdf576a64405bd0e766249f5f7140ded8da0bc78a5ec4e1f6bbcb975fcba65451f1779a7988028a7f81463824a4555c5f2cedbabc41f55b27c7ce0aeffa508eaae1d9f534cdde29312d91d5ed86aff444997880f1965ce03b492c0dafa3ef16b276f6666554a17c0a6385998c04289db5a8624e458a86ee1bc89f844bc0489e4e355e5f2c742a6541518dfd3baf9ef657e8cd377cc475870d82f1bd7efd8880a6468fc650cd354066b9003d4934839d8af14b62fb6291a420864d975d696c753eb18dc57716264bde7f6e8b11760324f05d7c8017d9b7b527510789ddaa8d6963ffdd605c793945aa57ae1ef8a5fb106675ab1c1f8c6c88d36c4a462676fdff4369229e647ac4155fbf7bf6449fdf5d2b9c307a1398bfd83e906a86376e03eb7108cfcc5fd87c4b65fe7cece71daaa00ddabb13885ee1afc3b99bccc0c3828ba4e29707d992221babcfcb851f6c74f973fbe844dded6e7504eee19b512acd7af3ed724058b6db3936a7caaf5301209b7ad98b992ffb01318a2f9027fb4ea1420328ca07cedadd4104c02d183788e04a4314eb792fa67a80d75f7af98fd2b38d56fdd1ffcc8e257aac23ddfdc51287b2d50a5d10d5668879f7af597ca1184870e65c52319e94f3264222f1c8318c91586d3d19eca58bb648ea5b99ec2f8fbf41ff6114f947d99ba255d96b29e97c9298a5d95716f96211a3c2c9daedc38457f871831354da6ad5f4e11ebb9ee0441b624a8ed14d7e218ed14a981df637a0ae26a16cd16f8710bb13e6de0ba5b7d318d31ad7787b51d099dd796160f3632cf88fd3ae86e73ad04c9685e1724eeeb12a1b3cc6c631b99be8524a4fa37755f251221a5c4c96d951d5e68dbafff502cf594b47ce2e29859b7c74864415033f8ae4975dc47aa9a185959c2de88159b560995d3742698cb6cc465922e48c852737721ed27c4f82be3ec919754f0b18227cef3196b5d45c74cc489d4db636da586b3f746a7295eb98106c908786862e2880631bb460eb34fbe396401b57683cb9be317c174849ca62fcc626609ff9450b780ddac81b522ca43ec33c38f48953f872b1c73dae8e0a7910593fcb8c70a5a4154b284eaad2070f842e19ace588005d7a5e78060e6c22735f0fcd8a42bacb1a8c1460dd73fe8e6f4b52fc362077e914cb01bf62c43d8c99af14d0ba6419ac551293d5851ec76e99625fca669592537469c1f6c87531daf20a7a7d36f14e39a10807cc55f8f0761f1eff02d1917a9476fd03fdf6e6317c6ef5ba5f0e17740ddeebe26b509fb5ffaeda557e352843ce7cde2f30c5f68544490cecbea0995f997030e1bab3c60d14603df3f7699c52af3fb0b845e7b274c6c22160a3c8b7f8187a6264a30a9f6c730521dc2f30f7c9c0cf0cff43684a717dc72319fdaa4ecb46613d2a199010adeab899beb4d2079ce521573f712cd202e22e4c532e26c382b47a256af90437dad706ce9ea0b7076ae4f16fe4c57b0041f8eded60eff9d9499b995561aecceccbb352b9082d4bf128fe6df6b3576031d3f6543010f5f6bd812f0f0cd9cd567bc21b428736867e50decd1f3599b694fe29eb7deece3303e5b46f7d6f83c0f9b3e811bccc8497be703dc2e67259684cce8ecdcebf11d0e5a7acd9665a831db5b35d86b1bcfb7b7829670204f22ea1928fdc8971d53dfa9a180adeb48b2a0645633bad8ebaa66b45392eb515eceeb8746229c3312dbe8f8e282dc38d9783b83f747f85853e42976a12faac19242b5b87fb0d7be3c2ed50fc192d4f9c22974a0f64c6ffe3edcde4fc08ea152847474b1ba656788907e4475ca4ad51511b20e56cf01e8670f907d7e368c85ab612f692aecd74be62a14514df09f0f6058974415284a55524aec13b6ed5095e469afa5909e6d460248e36c0f2c705fc56bea253f8b5e2212746aa3109d50747be24df6f0a13ed8d1aa9d691867318701bdb2c4b636dc38bc5394e7d9db0fd2c4d315d72929a3fb54526f5026d98c55a1f5cfa5c9c53357762a364039852cc24f75ccebfc3df68bec7754926f2cc7cc941e1968c9afec13f5b7b4b5258776c219d76282107f8898b01d302216bf24f40c612f677d349de97c56257cfb092fdc1b30fab71272ed75c81a32b0ea805215d53a5e0d2ceb8b25280438678ad61c7cfb9b2743938d247bb5025d1281de52df6fa14f4fa6524669c2f41f6c5b1c46d95b9e85bf34968c1b1099ee388fa68eb1a34c7266774c0d250ab3860dfa25be024403d9660935d87a23d3655531e7ef00b51915838189350dd6dac1b33c47b125e89235716ff1cdb1f5cfd561cd5009aa5452439c1e358fca00a0a1c500270467da34d024f0234debc36ba991101382583e668548668e596aa17695dd4b00bea5263931346fafb332b8009f79a2982eac7bf5148d2fc96823bc6d2746a9cac4e969ab8f77794c2b9b18f5df228980b1cad1e9d689917436da2f6bce55032f5b8ef8970e6ab8d28d1b063275398e94ce1d97f7f9eaa0f2ba0f19591dd2aff8d2f3f09dbe21ec1e49f9aaf1b4a1a8dade2138a6ee450e7604bb0697ed02d226d601bcbba7d1f64dbbbb8238a0ec4767c2ae4225661a0a50d877e241d2afb1d8c5d9dea8aea5f3841715996bf79ce60f1f876705b56c75761dbd235ca5208363f820fa5a65447283db5b70a3a52b963890184e81ab533aeffd4a129b9e4ea735a8b6e8eebcf3ccb773cd02d2f6213704ae87cd6ea2b448b2ed255e703a13d9e670cfb049dc61d057d477b5f7e47d18a0887f1ddc2a79622dda3d91e1624845dcad6a4035de2cebd76f548956169e0ad06daadc38c528e2c7f0c3c358475f72b675d4d733ee531e4368658ba274d04aab7859f7abc046b65ca83db26b0cac90da1458a0378a4c00bfbcbb37418c4be1b44655a652be8e9eb024bf88cd37eeea660de4d1a20ddd5dcd6b0f4be58e7c568dcd5731793497940e92f776821f505ef5c4e1f511e4abfb6f5fa16ffb865eaa7a4cf78b74421b7a7f41a91f86097ac857dacd816cfe1abe7d8f586e1828133edc99ada6b27df0e79821285011300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16384 in
private theorem fac2100_ok : fac2100 = Nat.factorial 2100 := by decide +kernel

private def fastOK (b v n : ℕ) : Bool :=
  decide (1 < n ∧ n ≤ b^2 ∧ Nat.gcd n v = 1)

private theorem fastOK_sound {b v n : ℕ} (h : fastOK b v n = true)
    (eq : v = Nat.factorial b) : n.Prime := by
  subst v
  exact primeOK_sound (b := b) h

private def prime (n : ℕ) : Bool :=
  if n ≤ 1000 then tiny.testBit n
  else if n ≤ 102400 then fastOK 320 fac320 n
  else if n ≤ 360000 then fastOK 600 fac600 n
  else if n ≤ 1000000 then fastOK 1000 fac1000 n
  else fastOK 2100 fac2100 n

private theorem prime_sound {n : ℕ} (h : prime n = true) : n.Prime := by
  unfold prime at h
  split at h
  · next hn => exact (trialPrime_spec n).mp ((tiny_ok ⟨n, by omega⟩).symm.trans h)
  · split_ifs at h
    · exact fastOK_sound h fac320_ok
    · exact fastOK_sound h fac600_ok
    · exact fastOK_sound h fac1000_ok
    · exact fastOK_sound h fac2100_ok

-- This is only a search heuristic. Each actual factor is checked below.
private def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => if n%p = 0 then p else firstDiv n ps

private def pick (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else
  if n % 3 = 0 then 3 else
  if n % 5 = 0 then 5 else
  if n % 7 = 0 then 7 else
  if n % 11 = 0 then 11 else
  if n % 13 = 0 then 13 else
  if n % 17 = 0 then 17 else
  if n % 19 = 0 then 19 else
  if n.gcd 331726556966322934846277 ≠ 1 then
    firstDiv n [23,29,31,37,41,43,47,53,59,61,67,71,73,79]
  else
  if n.gcd 70026230763209398641977360107 ≠ 1 then
    firstDiv n [83,89,97,101,103,107,109,113,127,131,137,139,149,151]
  else
  if n.gcd 84672049808161844349998944474309 ≠ 1 then
    firstDiv n [157,163,167,173,179,181,191,193,197,199,211,223,227,229]
  else
  if n.gcd 10228075803973194743700035502667943 ≠ 1 then
    firstDiv n [233,239,241,251,257,263,269,271,277,281,283,293,307,311]
  else
  if n.gcd 521240962681443999603450025479989737 ≠ 1 then
    firstDiv n [313,317,331,337,347,349,353,359,367,373,379,383,389,397]
  else
  if n.gcd 10287126109569431798751554482218383227 ≠ 1 then
    firstDiv n [401,409,419,421,431,433,439,443,449,457,461,463,467,479]
  else
  if n.gcd 144813332492501998464994127576367138533 ≠ 1 then
    firstDiv n [487,491,499,503,509,521,523,541,547,557,563,569,571,577]
  else
  if n.gcd 1289496910277200324837150304126112030409 ≠ 1 then
    firstDiv n [587,593,599,601,607,613,617,619,631,641,643,647,653,659]
  else
  if n.gcd 8448985040079836310845720403168245861147 ≠ 1 then
    firstDiv n [661,673,677,683,691,701,709,719,727,733,739,743,751,757]
  else
  if n.gcd 52891729284577635925751670752728831313407 ≠ 1 then
    firstDiv n [761,769,773,787,797,809,811,821,823,827,829,839,853,857]
  else
  if n.gcd 251821477723619370857943214691962982574121 ≠ 1 then
    firstDiv n [859,863,877,881,883,887,907,911,919,929,937,941,947,953]
  else
  if n.gcd 1099798590064677469549197885173027379611051 ≠ 1 then
    firstDiv n [967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049]
  else
  if n.gcd 3592687205835162577610426647234473738960007 ≠ 1 then
    firstDiv n [1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151]
  else
  if n.gcd 13309749895480639431028689832061295488332379 ≠ 1 then
    firstDiv n [1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249]
  else
  if n.gcd 39701500863663288496935465277118226244953289 ≠ 1 then
    firstDiv n [1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361]
  else
  if n.gcd 136077516351562367588454332613853588220277197 ≠ 1 then
    firstDiv n [1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459]
  else
  if n.gcd 326400234605087393163341659787802666761905591 ≠ 1 then
    firstDiv n [1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559]
  else
  if n.gcd 759975106770996719668998718127683450744109399 ≠ 1 then
    firstDiv n [1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657]
  else
  if n.gcd 1860212549357554993964169225885508671455125109 ≠ 1 then
    firstDiv n [1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759]
  else
  if n.gcd 4654941893511917033014074215547463939545099241 ≠ 1 then
    firstDiv n [1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877]
  else
  if n.gcd 10788122379848793975375320035882191773160551453 ≠ 1 then
    firstDiv n [1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997]
  else
  if n.gcd 22554626566205030443348553633674292962688612957 ≠ 1 then
    firstDiv n [1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089]
  else
  if n.gcd 2099 ≠ 1 then
    firstDiv n [2099]
  else
  0

-- Recover the full p-power block by taking a gcd with p^23. A failed
-- split yields zero and cannot furnish a step of the certificate.
private def calcSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n = 1 then 1 else
    if prime n then n+1 else
      let p := pick n
      let a := n.gcd (p^23)
      let b := n/a
      if prime p && decide (a*b = n ∧ a.gcd b = 1) then
        ((a*p-1)/(p-1)) * calcSum fuel b
      else 0

private theorem blockSum {a p : ℕ} (hp : p.Prime) (ha : a ∣ p^23) :
    (a*p-1)/(p-1) = sigma 1 a := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  rw [sigma_one_apply_prime_pow hp, ← pow_succ, ← geom_sum_mul_of_one_le hp.one_le]
  exact Nat.mul_div_cancel _ (by have := hp.two_le; omega : 0 < p-1)

private theorem sum_sound (fuel n : ℕ) (h : calcSum fuel n ≠ 0) :
    calcSum fuel n = sigma 1 n := by
  induction fuel generalizing n with
  | zero => simp [calcSum] at h
  | succ f ih =>
    rw [calcSum] at h ⊢
    split
    · next hn => subst n; simp
    · split
      · next hp =>
          rw [sigma_one_apply, (prime_sound hp).divisors, Finset.sum_pair (prime_sound hp).ne_one.symm]
          exact add_comm _ _
      · next hn hp =>
          simp only [hn, hp, Bool.false_eq_true, if_false] at h
          dsimp only
          split
          · next hc =>
              have hq := hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
              obtain ⟨hpp,he,hcop⟩ := hq
              rw [if_pos hc] at h
              have htail := right_ne_zero_of_mul h
              rw [ih _ htail, blockSum (prime_sound hpp) (Nat.gcd_dvd_right _ _),
                ← isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime _ _ from hcop), he]
          · next hc => rw [if_neg hc] at h; exact (h rfl).elim

-- The first step can use an increasing value inside the interval. The
-- remaining tails must terminate with an explicit prime check.
private def trail : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n => prime n || (decide (calcSum 8 n ≠ 0) && trail fuel (calcSum 8 n - 1))

private def cell (n : ℕ) : Bool :=
  prime n ||
    (let y := calcSum 8 n - 1
     decide (n < y) && (decide (y ≤ 100000) || trail 32 y))

private def run : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => cell n && run k (n+1)

private def advance (n : ℕ) := sigma 1 n - 1

private def reaches (n : ℕ) := ∃ j : ℕ, (advance^[j] n).Prime

private theorem prepend {n : ℕ} (h : reaches (advance n)) : reaches n := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj⟩

private theorem tail_sound (fuel n : ℕ) (h : trail fuel n = true) : reaches n := by
  induction fuel generalizing n with
  | zero => simp [trail] at h
  | succ k ih =>
    rw [trail,Bool.or_eq_true] at h
    rcases h with hp | ht
    · exact ⟨0, prime_sound hp⟩
    · rw [Bool.and_eq_true,decide_eq_true_eq] at ht
      apply prepend
      unfold advance
      rw [← sum_sound 8 n ht.1]
      exact ih _ ht.2

private theorem cell_sound (n : ℕ) (h : cell n = true)
    (ih : ∀ y : ℕ, n < y → y ≤ 100000 → reaches y) : reaches n := by
  unfold cell at h
  rw [Bool.or_eq_true] at h
  rcases h with hp|ht
  · exact ⟨0,prime_sound hp⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
    have hn : calcSum 8 n ≠ 0 := by omega
    apply prepend
    unfold advance
    rw [← sum_sound 8 n hn]
    exact ht.2.elim (ih _ ht.1) (tail_sound 32 _)

private theorem run_sound {k a n : ℕ} (h : run k a = true) (l : a ≤ n) (u : n < a+k) :
    cell n = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [run,Bool.and_eq_true] at h
    by_cases he : n = a
    · subst n; exact h.1
    · exact ih h.2 (by omega) (by omega)

private def Span (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n < b → cell n = true

private theorem combine {a b c : ℕ} (h : Span a b) (g : Span b c) : Span a c := by
  intro n lo hi
  rcases lt_or_ge n b with l|r
  · exact h n lo l
  · exact g n r hi

private theorem span_of_run (a k : ℕ) (h : run k a = true) : Span a (a+k) :=
  fun _ l u => run_sound h l u

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part201 : Span 201 2601 := span_of_run 201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part2601 : Span 2601 5001 := span_of_run 2601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part5001 : Span 5001 7401 := span_of_run 5001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part7401 : Span 7401 9801 := span_of_run 7401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part9801 : Span 9801 12201 := span_of_run 9801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part12201 : Span 12201 14601 := span_of_run 12201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part14601 : Span 14601 17001 := span_of_run 14601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part17001 : Span 17001 19401 := span_of_run 17001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part19401 : Span 19401 21801 := span_of_run 19401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part21801 : Span 21801 24201 := span_of_run 21801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part24201 : Span 24201 26601 := span_of_run 24201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part26601 : Span 26601 29001 := span_of_run 26601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part29001 : Span 29001 31401 := span_of_run 29001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part31401 : Span 31401 33801 := span_of_run 31401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part33801 : Span 33801 36201 := span_of_run 33801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part36201 : Span 36201 38601 := span_of_run 36201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part38601 : Span 38601 41001 := span_of_run 38601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part41001 : Span 41001 43401 := span_of_run 41001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part43401 : Span 43401 45801 := span_of_run 43401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part45801 : Span 45801 48201 := span_of_run 45801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part48201 : Span 48201 50601 := span_of_run 48201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part50601 : Span 50601 53001 := span_of_run 50601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part53001 : Span 53001 55401 := span_of_run 53001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part55401 : Span 55401 57801 := span_of_run 55401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part57801 : Span 57801 60201 := span_of_run 57801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part60201 : Span 60201 62601 := span_of_run 60201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part62601 : Span 62601 65001 := span_of_run 62601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part65001 : Span 65001 67401 := span_of_run 65001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part67401 : Span 67401 69801 := span_of_run 67401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part69801 : Span 69801 72201 := span_of_run 69801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part72201 : Span 72201 74601 := span_of_run 72201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part74601 : Span 74601 77001 := span_of_run 74601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part77001 : Span 77001 79401 := span_of_run 77001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part79401 : Span 79401 81801 := span_of_run 79401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part81801 : Span 81801 84201 := span_of_run 81801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part84201 : Span 84201 86601 := span_of_run 84201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part86601 : Span 86601 89001 := span_of_run 86601 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part89001 : Span 89001 91401 := span_of_run 89001 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part91401 : Span 91401 93801 := span_of_run 91401 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part93801 : Span 93801 96201 := span_of_run 93801 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part96201 : Span 96201 98601 := span_of_run 96201 2400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem part98601 : Span 98601 100001 := span_of_run 98601 1400 (by decide +kernel)

private theorem sector0 : Span 201 77001 :=
  (combine (combine (combine (combine (combine part201 part2601) (combine part5001 part7401)) (combine (combine part9801 part12201) (combine part14601 part17001))) (combine (combine (combine part19401 part21801) (combine part24201 part26601)) (combine (combine part29001 part31401) (combine part33801 part36201)))) (combine (combine (combine (combine part38601 part41001) (combine part43401 part45801)) (combine (combine part48201 part50601) (combine part53001 part55401))) (combine (combine (combine part57801 part60201) (combine part62601 part65001)) (combine (combine part67401 part69801) (combine part72201 part74601)))))

private theorem sector32 : Span 77001 100001 :=
  (combine (combine (combine part77001 part79401) (combine part81801 (combine part84201 part86601))) (combine (combine part89001 part91401) (combine part93801 (combine part96201 part98601))))

private theorem checked (n : ℕ) (hl : 200 < n) (hu : n ≤ 100000) : cell n = true :=
  (combine sector0 sector32) n hl (Nat.lt_succ_of_le hu)

private theorem all_reach (n : ℕ) (hl : 200 < n) (hu : n ≤ 100000) : reaches n := by
  suffices ∀ d k : ℕ, 100000-k = d → 200 < k → k ≤ 100000 → reaches k from
    this (100000-n) n rfl hl hu
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k eq lk uk
    apply cell_sound k (checked k lk uk)
    intro y hy uy
    exact ih (100000-y) (by omega) y rfl (by omega) uy

theorem result : OMA.R_oeis_a292876_R1.H1 := by
  intro n hl hu
  have he : advance = OMA.S_oeis_a292876.step := by
    funext x
    unfold advance OMA.S_oeis_a292876.step
    simp only [sigma_one_apply, id_eq]
  have h := all_reach n hl hu
  unfold reaches at h
  rw [he] at h
  exact h

end OMA.P_oeis_a292876_R1_H1

theorem OMA.solution : OMA.R_oeis_a292876_R1.H1 :=
  OMA.P_oeis_a292876_R1_H1.result
