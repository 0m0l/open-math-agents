import OMAReductions.R_oeis_a246810_R1

/-! The table lists consecutive primes up to the 3001st. For each adjacent
pair we check primality, the prime count on the intervening half-open
interval, and the strict inequality between two integer powers. -/

namespace A246810Certificate

open OMA.S_oeis_a246810

private def wheel : ℕ := 0xf902a75a6cb762bc3f0ac66c8ff1426f03483edd80e729008307da42e17cc5371fe2e2bbc6759e9629ac4854a1ab416a40f6338c77ceb0c92dd1fce0278ed936041509081fa9f72fba433a1bf3d8be472c665e2716bb58095b988c506c9e8a582723420e48a8bbf9e8c600000000000000000000000000000000000000000

private theorem wheel_eq : wheel = Nat.factorial 169 := by decide +kernel

private def flag (n : ℕ) : ℕ :=
  if n ≤ 169 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

private theorem flag_eq (n : ℕ) (hn : n < 170^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 169
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 170^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 169 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

private def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

private theorem count_add_interval (base k : ℕ) (h : base+k ≤ 170^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
private def primeAtBlock : ℕ → ℕ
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
  | 35 => 0x9f533e967c8cf879f0b3e067bdcf759edb3d9e7b1cf499e7f3cb6792cf199e133c1e77dcee99daf3b46766cec19d6b3ace757cea19d373a56748ce8b9d0b39e6733ce5f9ca7393e71ece379c6b38ae70ece199c2f382e702cdfb9bf337b66f0cdd79b9f37266d9cdb19b3736566c6cd839b0335ae6b2cd59
  | 36 => 0xa487489e90fd21ba4334856909d209a3ef47d68f1d1dfa3a7472e8e0d1b9a34f468e8d0d197a31f46268bcd171a293451e89ad125a247445e888d10da217441e87dd0efa1db438e86ad0c9a16f428684fd093a10741de838d053a08f411681fd035a053407680dd0039fff3ff67edcfd99f9f3eee7dbcfaf
  | 37 => 0xa93b5246a47d471a8db51aea30d45fa8ab514ea24d441a87750dea1ad419a8275046a06d3ffa7f74fd69f9d3efa7d34f6e9dcd3aba73f4e669cad38fa70f4e0e9c0d363a6bb4d2e9a3d345a6834c8e98ed315a5ff4bae972d2dba5934b1e961d2bba5634aae952d29da52f4a4e940d273a4db4986925d245
  | 38 => 0xae0f5c16b80d6ffade75b9eb6ad6b1ad5b5a6eb47d68dad135a0eb3ad671acd7597eb2ed64dac9758feb1cd633ac5f588eb0bd615ac1f582eafed5f3abdb579eaecd5c9ab6f56c6ad4d597ab0b55e6ab7d567aac7556eaa8d54faa7b54e6a95d527aa375436a83d4fda9ef53aea74d4dfa9a35316a59d4a9
  | 39 => 0xb33f6666cc4d97bb2eb6576cabd94db2976516c90d91bb22f640ec7fd8f9b1e3637ec6ad8d3b18f6306c5ed8b5b15762a6c51d897b11b61eec39d86fb0db6176c2dd855b05b60aec13d815b01f6036c01d7efafcb5f4ebe8d7c5af6b5ebebd4d7a1af135df6bbbd76daec35d7eba6d747ae475c7eb89d70b
  | 40 => 0xb8537076e07dc0bb8137016dfedbf3b7e36faedeadbc9b7636e8edcbdb87b6f36d9eda5db49b67b6caed92db1fb6336c3ed80dafdb5f76bbed72dad3b5776aa6d51daa1b53b6a56d42da7fb4ef699ed2dda4db47768bed14da1fb42f684ed08da0db40367fecfad9f3b3db67a6cf1d9dbb3a366f6cd9d9b1
  | 41 => 0xbc937916f1cde31bc5b78aef13de21bc37784ef06de07bbfb77c6ef5ddddbbaf774eee3ddc1bb7376b6ed4dda3bb2b75e6eb6dd67bacb756eeaadd4fba8f7506e9edd31ba33745ee89dd0bba0b73e6e76dcddb9af7346e64dcc3b97f72f6e53dc89b90f71f6e3bdc75b8df7146e26dc4bb88f70e6e19dc2f
  | 42 => 0xc29784e7096e11bc227843f084e0f5c1d3837f06ce0cdc17f82ef056e09dc10b81e7039e06bc0cb817f029e037c05f808f008dffbbfcf7f8efeadfcfbf8b7ef6fd9dfa1bf337e56fbddf77becb7d8efaedf57be8f7ceef9adf33be4f7c46f84defdbdb37aeef5bdeafbd4b7a7ef45de85bceb79cef34de57
  | 43 => 0xc7d78fa71ece3c5c7838ecf1bfe37dc6ef8dc71b6e367c6bf8d3f1a1e341c65f8c7718be30dc60b8bff17de2e9c5bb8b6f16be2d5c55b8a9714fe29bc52b8a37141e265c4bf894f128e24bc48388ef113e221c43b885f104e1ffc3e387870e6e1c9c38f86d70cee193c323862f0c3e179c2df856f0abe155
  | 44 => 0xccb79937323e641cc7798c7314e61dcc0f98072ffe5fbcbe7978f2e2e5b9cb5b96972d0e593cb1f96372bee571cabf955f2a9e54dca9794ff29ce52fca439447285e4f9c9ef93c726de4c9c98f9307255e4a3c93f924f246e485c8eb919f22ee44fc893910f21ce42bc84f908720ae409c80790071fae3ef
  | 45 => 0xd1afa347462e8bdd163a27f44ce887d0e3a1af434e863d0bba16742be84dd097a11741fe83bd073a0b740be811d013a00f3f2e7dfcf9b9f073dee7abcf239e173c0e779cedf9d6f3a8e745ce7f9cdf398e727ce3f9c67389e703cdeb9baf371e6d1cd9b9b1735ce6b5cd379a5f34ae68bcd1399f7339e661
  | 46 => 0x6b41d673acb7593eb23d623ac3f582eae7d5c3ab27560eaa3d527aa47546ea87d4f7a9d7534ea67d497a8f751bea2bd40fa7df4f2e9e3d3bfa74f4e2e9c1d377a6d74d9e9a3d32fa6274c1e971d2d7a5974a7e949d28fa50f497e929d22fa437485e901d1ffa3bf476e8e1
  | _ => 0

private def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768


private def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 170^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1 ∧ q^(j+1) < p^(j+2)

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

private theorem joinBlocks {start left right : ℕ}
    (hl : ∀ i : Fin left, Step (start+i.val))
    (hr : ∀ i : Fin right, Step (start+left+i.val)) :
    ∀ i : Fin (left+right), Step (start+i.val) := by
  intro i
  by_cases h : i.val < left
  · exact hl ⟨i.val, h⟩
  · have hlt : i.val-left < right := by have := i.isLt; omega
    rw [← show start+left+(i.val-left) = start+i.val by omega]
    exact hr ⟨i.val-left, hlt⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block0 : ∀ i : Fin 60, Step (0+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block60 : ∀ i : Fin 60, Step (60+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block120 : ∀ i : Fin 60, Step (120+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block180 : ∀ i : Fin 60, Step (180+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block240 : ∀ i : Fin 60, Step (240+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block300 : ∀ i : Fin 60, Step (300+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block360 : ∀ i : Fin 60, Step (360+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block420 : ∀ i : Fin 60, Step (420+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block480 : ∀ i : Fin 60, Step (480+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block540 : ∀ i : Fin 60, Step (540+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block600 : ∀ i : Fin 60, Step (600+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block660 : ∀ i : Fin 60, Step (660+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block720 : ∀ i : Fin 60, Step (720+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block780 : ∀ i : Fin 60, Step (780+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block840 : ∀ i : Fin 60, Step (840+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block900 : ∀ i : Fin 60, Step (900+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block960 : ∀ i : Fin 60, Step (960+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1020 : ∀ i : Fin 60, Step (1020+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1080 : ∀ i : Fin 60, Step (1080+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1140 : ∀ i : Fin 60, Step (1140+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1200 : ∀ i : Fin 60, Step (1200+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1260 : ∀ i : Fin 60, Step (1260+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1320 : ∀ i : Fin 60, Step (1320+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1380 : ∀ i : Fin 60, Step (1380+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1440 : ∀ i : Fin 60, Step (1440+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1500 : ∀ i : Fin 60, Step (1500+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1560 : ∀ i : Fin 60, Step (1560+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1620 : ∀ i : Fin 60, Step (1620+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1680 : ∀ i : Fin 60, Step (1680+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1740 : ∀ i : Fin 60, Step (1740+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1800 : ∀ i : Fin 60, Step (1800+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1860 : ∀ i : Fin 60, Step (1860+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1920 : ∀ i : Fin 60, Step (1920+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1980 : ∀ i : Fin 60, Step (1980+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2040 : ∀ i : Fin 60, Step (2040+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2100 : ∀ i : Fin 60, Step (2100+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2160 : ∀ i : Fin 60, Step (2160+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2220 : ∀ i : Fin 60, Step (2220+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2280 : ∀ i : Fin 60, Step (2280+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2340 : ∀ i : Fin 60, Step (2340+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2400 : ∀ i : Fin 60, Step (2400+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2460 : ∀ i : Fin 60, Step (2460+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2520 : ∀ i : Fin 60, Step (2520+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2580 : ∀ i : Fin 60, Step (2580+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2640 : ∀ i : Fin 60, Step (2640+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2700 : ∀ i : Fin 60, Step (2700+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2760 : ∀ i : Fin 60, Step (2760+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2820 : ∀ i : Fin 60, Step (2820+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2880 : ∀ i : Fin 60, Step (2880+i.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2940 : ∀ i : Fin 60, Step (2940+i.val) := by decide +kernel

private theorem steps (i : Fin 3000) : Step i.val := by
  have h : ∀ j : Fin 3000, Step (0+j.val) :=
    (@joinBlocks 0 1500 1500
      (@joinBlocks 0 720 780
        (@joinBlocks 0 360 360
          (@joinBlocks 0 180 180
            (@joinBlocks 0 60 120
              block0
              (@joinBlocks 60 60 60
                block60
                block120))
            (@joinBlocks 180 60 120
              block180
              (@joinBlocks 240 60 60
                block240
                block300)))
          (@joinBlocks 360 180 180
            (@joinBlocks 360 60 120
              block360
              (@joinBlocks 420 60 60
                block420
                block480))
            (@joinBlocks 540 60 120
              block540
              (@joinBlocks 600 60 60
                block600
                block660))))
        (@joinBlocks 720 360 420
          (@joinBlocks 720 180 180
            (@joinBlocks 720 60 120
              block720
              (@joinBlocks 780 60 60
                block780
                block840))
            (@joinBlocks 900 60 120
              block900
              (@joinBlocks 960 60 60
                block960
                block1020)))
          (@joinBlocks 1080 180 240
            (@joinBlocks 1080 60 120
              block1080
              (@joinBlocks 1140 60 60
                block1140
                block1200))
            (@joinBlocks 1260 120 120
              (@joinBlocks 1260 60 60
                block1260
                block1320)
              (@joinBlocks 1380 60 60
                block1380
                block1440)))))
      (@joinBlocks 1500 720 780
        (@joinBlocks 1500 360 360
          (@joinBlocks 1500 180 180
            (@joinBlocks 1500 60 120
              block1500
              (@joinBlocks 1560 60 60
                block1560
                block1620))
            (@joinBlocks 1680 60 120
              block1680
              (@joinBlocks 1740 60 60
                block1740
                block1800)))
          (@joinBlocks 1860 180 180
            (@joinBlocks 1860 60 120
              block1860
              (@joinBlocks 1920 60 60
                block1920
                block1980))
            (@joinBlocks 2040 60 120
              block2040
              (@joinBlocks 2100 60 60
                block2100
                block2160))))
        (@joinBlocks 2220 360 420
          (@joinBlocks 2220 180 180
            (@joinBlocks 2220 60 120
              block2220
              (@joinBlocks 2280 60 60
                block2280
                block2340))
            (@joinBlocks 2400 60 120
              block2400
              (@joinBlocks 2460 60 60
                block2460
                block2520)))
          (@joinBlocks 2580 180 240
            (@joinBlocks 2580 60 120
              block2580
              (@joinBlocks 2640 60 60
                block2640
                block2700))
            (@joinBlocks 2760 120 120
              (@joinBlocks 2760 60 60
                block2760
                block2820)
              (@joinBlocks 2880 60 60
                block2880
                block2940))))))
  simpa only [Nat.zero_add] using h i

private theorem prime_count (i : ℕ) (hi : i ≤ 3000) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap, _⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 170^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

private theorem from_powers {p q n : ℕ} (hn : 0 < n) (hp : q^n < p^(n+1)) :
    (q : ℝ) < (p : ℝ)^(1 + 1/(n : ℝ)) := by
  apply lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  have he : (1 + 1/(n : ℝ))*(n : ℝ) = ((n+1 : ℕ) : ℝ) := by
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  rw [he, Real.rpow_natCast]
  exact_mod_cast hp

theorem finite_range (i : Fin 3000) : ∃ q : ℕ, q.Prime ∧ pr (i.val+1) < q ∧
    (q : ℝ) < (pr (i.val+1) : ℝ)^(1+1/((i.val+1 : ℕ) : ℝ)) := by
  let p := primeAt i.val
  let q := primeAt (i.val+1)
  obtain ⟨hlt, hbound, hp, hq, _, hpowers⟩ := steps i
  change p < q at hlt
  change q < 170^2 at hbound
  have isprime (a : ℕ) (ha : a < 170^2) (hf : flag a = 1) : a.Prime := by
    by_contra hnp
    simp [flag_eq _ ha, hnp] at hf
  have hpn := isprime p (hlt.trans hbound) hp
  have hqn := isprime q hbound hq
  have hc : Nat.count Nat.Prime p = i.val := prime_count _ i.isLt.le
  have heq : pr (i.val+1) = p := by
    simp only [pr, Nat.add_sub_cancel]
    rw [← hc]
    exact Nat.nth_count hpn
  rw [heq]
  exact ⟨q, hqn, hlt, from_powers (by omega) hpowers⟩

end A246810Certificate

theorem OMA.solution : OMA.R_oeis_a246810_R1.H1 := by
  intro n hn hmax
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3000, n = i.val+1 :=
    ⟨⟨n-1, by omega⟩, by dsimp; omega⟩
  exact A246810Certificate.finite_range i
