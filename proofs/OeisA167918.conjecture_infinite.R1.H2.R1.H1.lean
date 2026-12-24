import OMAReductions.R_OeisA167918_conjecture_infinite_R1_H2_R1

-- Rank certificate adapted from @SkylerIreland, proofs/oeis-a246810.R1.H1.lean.
-- The second table need only give gaps. We recover the later index by counting.
open OeisA167918



def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | 5 => 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853
  | 6 => 0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63
  | 7 => 0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61
  | 8 => 0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59
  | 9 => 0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079
  | 10 => 0x297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297
  | 11 => 0x2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb
  | 12 => 0x31d66394c6f98d931ae6344c6398c1317262ccc5698a7313a626cc47988530fe61f4c3b987130ce6154c269849308660ecc1b9835303a604cc0397ff2fea5fccbf497e12faa5f2cbe497bf2f725eccbd2979f2f365e54bc6977b2eee5d8cbae97412e665c9cb91970f2e125be4b7b96ed2dd65b94b7096db
  | 13 => 0x36766cdcd989b2f364a6c8cd829aff35f66bccd719ad735aa6b3cd649ab935626ab4d559aa735266a24d439a7d34f669acd349a51349a68fcd1a9a2f345a688cd109a1734226814d0199fd33da676cce799c7336a66c4cd599a933466664ccb9993330265e4cad995132926514c99993132366454c7e98f5
  | 14 => 0x3b12761cebe9d7b3aea75c4eb49d633aba754cea59d413a7e74e4e9a9d233a42746ce849cf939e67384e649cb7396a7294e519c99391a722ce409c7338aa713ce259c45387a70cce169c2b384e7064e099c0937ee6fbcdec9bd737a26f14ddf9ba7373a6e44dc19b7f36e66dacdb29b5936aa6d3cda39b41
  | 15 => 0x3fc27f4cfdd9fb53f5e7e94fce9f993f2e7e44fc29f7b3eea7d9cfa89f4b3e927ce4f8d9f0f3e1a7c04f7e9ef73dde7b8cf6e9ecb3d8e7b14f609ebb3d5a7a84f4a9e8f3d1279c4f369e4f3c9a7924f1e9e2f3c567894f0b9e133c16781cf009df93bea7784eed9dd73b8a76dced99da73b4a767cecc9d95
  | 16 => 0x4436883d104a20343f687d50f8a1e943ca87750eba1c7438286d50d9a1af4342865d0caa18542fa85cd0afa15b42b2853d0a4a141426a844d086a0ff41f683bd076a0e741c68315061a0b9416282ad050a08940fa81dd034a06540c6817d028a04d408e80cd016a029404e807500da0113ffe7fccff59fe7
  | 17 => 0x48be9135221a441487a90a520ca417481690151fca3f347de8f8d1eea3d547928f151dfa3b1475a8e9d1caa38f47068dad1b1a35946a68d451a2a33546668cbd194a32746168c25181a2f745da8b95170a2db457a8add151a29f453a8a45143a28544fe89d5139a26744c6893d125a239446288ad112a221
  | 18 => 0x4d0299ed337a6694cca9965329a64b4c7e98ed31aa6294c4e9855307a60b4c0a97e52fba5e14bb2973d2e6a5bd4b6296ad2cfa59d4b2e964d2c6a5814ae6953d2a5a5434a7a94c5293a5194a26941d280a4fb49ee93d526fa4dd49b2935d266a4cb498a92ed25aa4af4942926d242a47f48fa91e5235a467
  | 19 => 0x51b6a36546aa8c1517aa2ed44fa8975102a1d5433a86150baa16d428a849507ea0f5418a821503ea06d409a80d500ea00d3f7a7e34fa29f153e0a7b94f669ebd3d3a79d4f369e553bfa7774ee69db53b5a75f4eaa9d4d3a6a7374e6a9c6538ba6f54dde9b7536aa6cb4d929b0d359a6ad4d3e9a6d347a683
  | 20 => 0x569ead2d59fab3d5666acc5593ab1355f6abc5575aae355baab35562aabb5572aa7554baa8b5512aa0d539aa6d54d6a99552faa55549ea8bd512aa1d5426a8054f9a9ed53d2a78d4eba9d55386a6fd4d5a9a75342a66d4c7a9875306a5d54b7a96952caa5754a3a93f5246a485488a9055206a3dd476a8df
  | 21 => 0x5ba6b71d6e2adb55b66b6a56d0ad9d5b12b5c56b2ad615a9ab5256a1ad3b5a3eb475683acff59deb3a5671ace159b6b33d665acb75966b2b564fac93590eb20563bac6958b2b15d620ac39586ab0bd611ac17581eb0255feabf957e6afad5f3abcd577aaea55d2aba35732ae5d5c6ab7b56deadb55b4ab55
  | 22 => 0x6046c035800aff95feabfb57f3afdd5fb6bf457e7afc35f66bead7d2af835f02bdf57baaf6f5eaebd457a6af4b5e8abd05794af275e22bc2d784af055dd6bb9d769aecd5d86bb0575baeb15d4aba8d74eae975d26ba1573fae795cdeb96d72bae3f5c72b8dd719ae2d5c4ab87d70cae0d5c0eb80d700addf
  | 23 => 0x64d6c98d92eb259646ac8a590eb217642ac8258ffb1f763dac76d8eab1c76386c6c58d4b19f6332c6458bfb17362dac59d8b0b15d6296c5158a1b139625ac49d890b1196212c40d87eb0fb61dec39586fb0d761a2c32d863b0bf6172c2a5851b0956122c21583eb07960e2c19d82db05960aac0ed81bb029
  | 24 => 0x6976d2bda52b49d692ed245a45b48168dad1a5a31b45768aad115a1bb41b6832d04da07b40167facfc59f5b3d36796cf059dcb3ad6746ce859c1b37f66f2cdcd9b5b36766becd6d9a3b341666accbd995b325660ecbe5979b2ed65d2cb45967b2cb6592cadd959b2ad654eca7d94cb28d64f6c9dd93ab26f
  | 25 => 0x6e7edc6db83b7036e02dbddb74b6e36da2db35b5db6b96d5edab5b47b68b6cdad9adb30b6596ca6d93db26b63b6c6ed8d5b18b6236c22d81db02b5ef6bced775aeab5c36b7ed6f5adbb5a16b36d665ac7b58d6b02d5f5abdb5776ae2d5bdab2b5516a82d4eda99b52d6a3ad45da84b4ff69e2d385a69b4c9
  | 26 => 0x7342e66dccab9917316e60dcbeb97972d6e56dca6b941727ae4bdc94b9257246e475c80b8ff71c6e385c6eb8d771aae33dc64b8c5716ee29dc4cb88f70fae1c5c37b86570bee15dc29b84b708ee105c1ab8337042e02dc02b7f76fe6dfc5befb7d56f92deadbd4b7a36f1addfdbbab7616ebadd3dba4b745
  | 27 => 0x77c6ef85debbbd17796ef0dddcbbb7775aee9ddd2bb9f7736ee25dc0bb7b76e2ed7ddacbb53768aece5d96bb237642ec6dd88bb0375faebcdd75bae575c2eb55d66bab77552ea95d43ba7974dae99dd31ba5b74a2e92dd18ba2b744ee87dd0aba137406e7edcf7b9eb73cae775ce6b9bf7376e6cdcd7b9a7
  | 28 => 0x7c5ef8a5f11be1d7c22f83df04be057be6f73dee4bdc17b76f6d5ed7bdab7b3af65dec8bd857af6f5e5ebabd737adef50de9fbd377a66f4b5e90bd1f7a36f465e86bd0379eef3c5e6fbcdd79a2f31de5fbcb5794ef25de44bc8578e2f1ade32bc5b78a6f13de21bc357852f07de0bbc11781af005dffbbf5
  | 29 => 0x81b702f605bc0b18153028e048c08780db019e030c05d808b010e01fc03180570096010c01b7ffaffc5ff5bfe97fbaff4dfe6bfbf7f5afe45fc5bf7d7ef2fd9dfb2bf5f7eb2fd05f9ebf3b7e6efc35f85beff7ddefb9df70bedb7daefb25f62bec37d7efaf5f5cbea17d0efa05f3bbe657cc6f95df20be33
  | 30 => 0x869f0ce619bc333864f0c9618fc30f860f0bc6171c2dd85a70b2e162c2b5853b0a5e148c289850b0a0e13ec27384c3096e12ac253848708be114c223843f0866103c20583f307ce0f7c1e7839706fe0dec1b78357064e0bdc17782d705960acc13f827704d6099c121822b0446085c10981f303de075c0df
  | 31 => 0x8b8f16ee2d7c5ad8b47163e2bfc57d8aef15862aac5538a931506298c52b8a271446282c4fb89f3136e26bc4c9897f12f6256c4ab894b1286247c48388df119622cc45388a3112e222c43f887710a6211c417881710261fcc3f187db0fae1f3c3e1879f0f1e1dec3b5875f0ea61d2c393871b0e2e1b4c357
  | 32 => 0x900f20063fdc7ed8fc31f763e5c7c38f7f1ec63d2c7998f131e1e3c1c77d8ee31dbe3aec7518e9b1d2e39cc7358e5f1ca6391c7178e1f1c1637cc6e58dbf1b56369c6cf8d931b1e358c6a98d3b1a36345c6818cff19ee33cc65d8c8b190e31ec6398c67189e312c6138c13180e300c5f78beb17be2f1c5d9
  | 33 => 0x95df2bb656dcad5958b2b0e558ca8f95132a1e540ca7d94d7297652bca45948328e6511ca1d941f280e4f3c9e593c3277e4e9c9b59357265e4b9c96d92d3258e4aac945927b24de495c91f92332436481c8f791df2396466c8b99143226e44bc87990db21ae42dc85990ab211e41ec831903b2066409c80b
  | 34 => 0x9aa33506699cd2f9a53349e68dcd0f9a0b33f6679ccf199cf3386666cc999927323663fcc7998e7319e630cc5798ab312e619cc2d9843306e60acc0f981b301e600cbf797e32fa65f2cbe397bf2f765eccbcb977f2eee5dacbb3975b2e165bbcb6d96cb2d665a4cb4396772cc6592cb1f96272c36585cb07
  | 35 => 0x27c8cf879f0b3e067bdcf759edb3d9e7b1cf499e7f3cb6792cf199e133c1e77dcee99daf3b46766cec19d6b3ace757cea19d373a56748ce8b9d0b39e6733ce5f9ca7393e71ece379c6b38ae70ece199c2f382e702cdfb9bf337b66f0cdd79b9f37266d9cdb19b3736566c6cd839b0335ae6b2cd59
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 2301, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 2301) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 2301) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime




def bigwheel : ℕ := 0xacb6219668cf4989703cf89dfbdd67ca785cb71af65cdaa71a31bc9248f28031b6d55c718482de6ed54e845ddf00b94f401e7ea88e27d6b22e19084b7119ca1e0c29c4556b47cfa7c410be825dd18d9e8ee70631d1db7aa6bcefd4c892cbc08852dadabc8e03fc382f4364bd539c4697fe984aaa538b0313e0dd587231720d321ebc9de8225c6ff1b067a87aeb9fa744841f984dceb01b54bc95624ec14b7317d72d1f77c9a3f45f20ae491ac287d2dd8690599d77016cc637f45f26c1abf11115ee7828ddc7eec823502537648a49425f3fb7a57dccfbf90cbc2bc1b486a28fbdef773728d49f0e0b0a02f660fdfb61141321b1bbc0c397ce5f94542818cdf49c5432e93e96489c79cb4c617a2175a6433c02d5c501a6b7e3a64215b1b80f523a47d90cae99d7e5122d53ba4f42768ee61998631ac74c89be14547375802d4c4a983f98c390230006f08b641acb89a0ff74e2002751974ff5e53dbf1a007e97c9935ac7272a71475940c86ef6d34b69af814076aafed85b1c1509ad6f033e821422c513cb1ed733263119861f509e6bc45e93558a9df11f44a44c0b78fffb66beb91be9028be419e18e60ad63803afd64788460ea7fd1b6b7ffaf1c65f53fdf85b9dc12d9a4f226900a75941df2ff45200471d6d233fd26ab3e8bd616b62bdd5c697a7c8984689bdcb171a4b9d886154f8cb4a8585f1c8e91283201b9a271e5aeb6efe51d2ee85fabb5ff7c7fdfedaa746bbd02babdc57ce929212be4052dd1872d2ffb2d15985d6850282ef519b729a52bb7ca19b7af74ac6157e0b55c40fa12199b86be28fff3b1c6749963d800dc2c7de2baeafc844f7e8e78c75c5464c30d315e1d07720c920a0256210c71b79cb3d37dfe8b0e994b81b90a80da7113b22270ba003e741bade4ffa319cc195c8c5434534321e75b9278b91a775dd30c137c875cc4061ea57cf35e8e20fcd6618958f31a48da065f70d65825cd6143fde1a5d8d6adbe0a10998dceea1b88a311260710ad44e21cec88fcddbc49faca98deb5bbd5462e2d76d7e79d72d061c0ab77c03f5e8276592e6bfc2ab557ed8a7dfaf2d9f98efee96693cf16d4b092ef17cb06c84a33adc34ac79c3a476c5c1d5536e80a30a0c0668c2680c6f2f7c917e87e3bba6af371f8bb6bc11ed7a8592c84f4d20ab327b1a075ee626ba279729941f5105808af0256cde3bb5de8154d2492ec5e8fb2aab3fab261ccefe7fd9caade66282c9a20535a7ba62580cf718f9f62273f40bbfbd1eebc8f153b1a6e02e2c1be1c88459d93b12b1cde7f100ca7541f33b5170d45e6e1e09090df43c36e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem bigwheel_eq : bigwheel = Nat.factorial 999 := by decide +kernel

def bigflag (n : ℕ) : ℕ :=
  if n ≤ 999 then if n.Prime then 1 else 0
  else if n.gcd bigwheel = 1 then 1 else 0

theorem bigflag_eq (n : ℕ) (hn : n < 1000^2) :
    bigflag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 999
  · simp only [bigflag, if_pos h]
  · have eqv : n.Coprime bigwheel ↔ n.Prime := by
      rw [bigwheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 1000^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 999 < n by omega)
    simp only [bigflag, if_neg h]
    change (if n.Coprime bigwheel then 1 else 0) = _
    simp only [eqv]

def bigInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => bigInterval base k + bigflag (base+k)

theorem count_add_big (base k : ℕ) (h : base+k ≤ 1000^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + bigInterval base k := by
  induction k with
  | zero => simp [bigInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), bigInterval,
      bigflag_eq _ (by omega), Nat.add_assoc]


-- Low 20 bits are the left prime. The next 6 bits are the gap.
private def stored : ℕ → ℕ
  | 0 => 0x188a154240aff286775ca675eb10787b560ce65389ab75626aa34101a4ce0cdfd08cdf7ce55cb51855bd480cd972888f0c20cd3d3211dec2334073866795208893484445c23ffdd095530c6088612998e2c6088370866194a1dc412055005a087dd
  | 1 => 0x289df84c303e93857adc241ba3583487c615e1b38347fce419bd5822f8420d1d5314c114e1a32d187a2b5838ac108688f4a3cf7f0845a7c415bfb1056e84e2b6e57949ffce0d03d0938194a3853f0867f4c40cfcd28229b4638353110333e626d8f
  | 2 => 0x86ae2ca08e69184731422808b18c3a7c611c71086a9c4a1aa376058bbca1a99518f8165a4b46d086a3dce2c4231a0146422c3cf3858694e235610869f4562349d5823434208d0b98467b4e08cf3084679ca34cff109e35ce3916d1857cf42231d7
  | 3 => 0x286c81420909b38362fc21b149105a30480d84d58360dc40d82b2824034e1b01148b3f8ce08fe128d7b3ee98b87390d596211f0b28fb22421f6071823d4c80d6d938478f5abbc435823bfca0d67b986b2dca23b7b18593ed211d536823a44a1abc3
  | 4 => 0x30efffc61270d0880f3ca1267f29b91cd6c0c550824b5464dfc3891314e612521084940c20dbad189261480db6b48248bc44481b085b49d22d9d938b65dca2474b117e72c21230b103681461227558912f4e0d9911a4397420d94339218a4a090af
  | 5 => 0x218a42524fc07c8a8d4ca1c2311895f54a2a259484ae1d212b572082e5ce0e04508a8224a20a5b18ba5d4e09509489505c429e7508a784ca1be532837c24e0dee3289484c2251e7085cb94ea6c79385c99c21bc352824f94e171778893c1c21715f
  | 6 => 0x83911ca0e431684c0aca0e419188506422abdb18d0de440e3c53871d8ca097c320aab94212f777038e0c20e3751038d34a682390838c9ce17a7d18bd37440e2c90825bed625b850825b4421c43920387bc22a57510386ed60e19710385fca5485f
  | 7 => 0x6826a74421cfd0873d6e24389d2839dfc24d27f6255bccc34fe1084d09ce30203384cf662e205d28d387c20e6ab08266b42132cb0958a2c62fd9d0872c8d22fccf482638c66915b4a9c68da0e507282629ca0e4eb605f4bc65f3bd184c26469379f
  | 8 => 0x3a11724a139873061edca27283287567ea7a395389c6a423f86f089c47c42bef1283a90c64e10d08ea17e20e9ef0874f6c6137c90874da7a13753084dd2ce1d2c168612a420e915984da14e48be12826c7421d12f683a1e5621e2f190eeb5048889
  | 9 => 0x883ba06022c853965b55231aa751022cda1dc6f0877174e0edfb284f42c267f6d0827944680923203b4bce0ed11087681422c681194f3746227c9587633c6276351989a6622758f403b02ced84d9283af552188ef584e9042671a5096163ea310e1
  | _ => 0

private def OK (n : ℕ) : Prop :=
  let i := n-2001
  let code := (stored (i/30) >>> (26*(i%30))) % 67108864
  let p := code % 1048576
  let q := p + code / 1048576
  primeAt n < p ∧ p < q ∧ q < 1000^2 ∧ bigflag p = 1 ∧ bigflag q = 1 ∧
  bigInterval p (q-p) = 1 ∧ (primeAt (n-1) + primeAt n) ∣ p + q

private instance (n : ℕ) : Decidable (OK n) := by unfold OK; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test0 : PLift (∀ j : Fin 30, OK (2001+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test1 : PLift (∀ j : Fin 30, OK (2031+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test2 : PLift (∀ j : Fin 30, OK (2061+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test3 : PLift (∀ j : Fin 30, OK (2091+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test4 : PLift (∀ j : Fin 30, OK (2121+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test5 : PLift (∀ j : Fin 30, OK (2151+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test6 : PLift (∀ j : Fin 30, OK (2181+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test7 : PLift (∀ j : Fin 30, OK (2211+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test8 : PLift (∀ j : Fin 30, OK (2241+j.val)) := ⟨by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def test9 : PLift (∀ j : Fin 30, OK (2271+j.val)) := ⟨by decide +kernel⟩

private theorem viaBlock (b n : ℕ) (h : ∀ j : Fin 30, OK (b+j.val))
    (hl : b ≤ n) (hu : n ≤ b+29) : OK n := by
  have hh := h ⟨n-b, by omega⟩
  change OK (b+(n-b)) at hh
  rwa [Nat.add_sub_of_le hl] at hh

private theorem covers (n : ℕ) (hl : 2000 < n) (hu : n ≤ 2300) : OK n := by
  by_cases h0 : n ≤ 2030
  · exact viaBlock 2001 n test0.down (by omega) (by omega)
  by_cases h1 : n ≤ 2060
  · exact viaBlock 2031 n test1.down (by omega) (by omega)
  by_cases h2 : n ≤ 2090
  · exact viaBlock 2061 n test2.down (by omega) (by omega)
  by_cases h3 : n ≤ 2120
  · exact viaBlock 2091 n test3.down (by omega) (by omega)
  by_cases h4 : n ≤ 2150
  · exact viaBlock 2121 n test4.down (by omega) (by omega)
  by_cases h5 : n ≤ 2180
  · exact viaBlock 2151 n test5.down (by omega) (by omega)
  by_cases h6 : n ≤ 2210
  · exact viaBlock 2181 n test6.down (by omega) (by omega)
  by_cases h7 : n ≤ 2240
  · exact viaBlock 2211 n test7.down (by omega) (by omega)
  by_cases h8 : n ≤ 2270
  · exact viaBlock 2241 n test8.down (by omega) (by omega)
  exact viaBlock 2271 n test9.down (by omega) hu

private theorem later (n p q : ℕ) (hn : n ≤ 2300)
    (hp : primeAt n < p) (hpq : p < q) (hq : q < 1000^2)
    (h1 : bigflag p = 1) (h2 : bigflag q = 1) (h3 : bigInterval p (q-p) = 1)
    (h4 : primeAt (n-1) + primeAt n ∣ p+q) :
    ∃ k, n < k ∧ S n ∣ S k := by
  have pp : p.Prime := by
    by_contra h
    simp [bigflag_eq _ (hpq.trans hq), h] at h1
  have pq : q.Prime := by
    by_contra h
    simp [bigflag_eq _ hq, h] at h2
  have hcount := count_add_big p (q-p) (by omega)
  rw [Nat.add_sub_of_le hpq.le, h3] at hcount
  have hn' : n ≤ Nat.count Nat.Prime p := by
    calc
      n = Nat.count Nat.Prime (primeAt n) := (prime_count n (by omega)).symm
      _ ≤ _ := Nat.count_monotone Nat.Prime hp.le
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  simp only [S, P, Nat.add_sub_cancel, nth_eq n (by omega), nth_eq (n-1) (by omega),
    Nat.nth_count pp]
  rw [← hcount, Nat.nth_count pq]
  exact h4

theorem OMA.solution : OMA.R_OeisA167918_conjecture_infinite_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨a,b,c,d,e,f,g⟩ := covers n hl hu
  exact later n _ _ hu a b c d e f g
