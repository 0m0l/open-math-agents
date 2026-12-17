import OMAReductions.R_oeis_a082769_R1

open OMA.S_oeis_a082769

namespace A082769Finite

/-- The least common multiple of a block of consecutive potential divisors. -/
def blockLCM : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => Nat.lcm (blockLCM k a) (blockLCM k (a + 2 ^ k))

lemma divisor_mem_block (k a d : ℕ) (hl : a ≤ d) (hu : d < a + 2 ^ k) :
    d ∣ blockLCM k a := by
  induction k generalizing a with
  | zero =>
    have : d = a := by simp at hu; omega
    subst d
    exact dvd_refl _
  | succ k ih =>
    rw [blockLCM]
    rw [pow_succ] at hu
    by_cases hm : d < a + 2 ^ k
    · exact dvd_trans (ih a hl hm) (Nat.dvd_lcm_left ..)
    · exact dvd_trans (ih (a + 2 ^ k) (by omega) (by omega)) (Nat.dvd_lcm_right ..)

lemma prime_of_block {p b : ℕ} (k : ℕ) (hb : blockLCM k 1 = b) (hp : 2 ≤ p)
    (hsq : p < (2 ^ k + 1) * (2 ^ k + 1)) (hg : Nat.gcd p b = 1) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, ?_⟩
  intro d hd hs hdp
  have hlt := Nat.sqrt_lt.mpr hsq
  have hdb := divisor_mem_block k 1 d (by omega) (by omega)
  rw [hb] at hdb
  have hone := Nat.dvd_gcd hdp hdb
  rw [hg] at hone
  have := Nat.dvd_one.mp hone
  omega

def lcm4 : ℕ := 0xc

set_option maxHeartbeats 3000000 in
lemma lcm4_eq : blockLCM 2 1 = lcm4 := by decide +kernel

def lcm16 : ℕ := 0xaff50

set_option maxHeartbeats 3000000 in
lemma lcm16_eq : blockLCM 4 1 = lcm16 := by decide +kernel

def lcm256 : ℕ := 0x7199517ad55ab8e6c471d107bcd3305f56b7f6e299f8b7570c646756fcb051558e3430a5b3eef622ac3c1d93300

set_option maxHeartbeats 3000000 in
lemma lcm256_eq : blockLCM 8 1 = lcm256 := by decide +kernel

def lcm32768 : ℕ := 0x29f920a74d91599649b22c9924c6aa2c081322e258fa6359e554ea10c1436c029794f051569962979c65d60fa9b546af6cc6dbc2f85e5d78cac39536dbe13f16dd1307cc239635957c6771ee04e204b05f755080d42d4961616eda3c8b53e380b20d7f403f9b4dc4090fe295fa763185a007a88f99c776c00ba0a420cf3b4d8ead5e21a48940675aec7a460885d9b1b42fbac6e19c3461b2035a3df81424806bd5a7f868eef5de890bc7ac598827a578c87a6805de9c633f3ee29885b36b9beefe88622e26ac5475c64fd513b7f3285998a0fd1723abf30b7db4b7cb4287c6e37c2c749fd9d964673ca5c4a90a1af1ca44d0e410aaaeec9e421946fc027885e4972929244ad3fd7a2ec732304029b4504e056e3ec8d915fafb105573b758107111e3ce1285f4a5316ef734835e40274af1a4c56ec2bb05b21536f178ecc1d17e3a8557d834839d9d1d3a1f7ef4f0a94d963fd111d4478e56b94f8f8998881290915b376c0e1656150336ecaf747cb074123bc4b99d54f7f3f4d4332a1fbaf7872aac430a6886dcade86050423a7d84c8ead66e18c45dcd3a88ed0aff327bd77a0ce8d7401e52ddd003f85c9e713a228ee005f68ed56dd1a2c6897d4b54a011843ba2b4abf1b044d52e3a9dbb34f8c2046a41593379f92a5e67e70c347c9cb1a28d62dc4023bdde7cf88de3bced12ab10d18dbe95c0d4b27eaabeb83a8f34bf56568ceb722e79a5875b9c1747a713debd3a50d06beb91f50066505276df3d0d14c7d638735c430e09f73c35655b5eeb04c5a36049f1a421e27f9e67fd04011343af84a03468242db2b5584e3e814a69e763c1f1e63a532eb70fbda220babd73b2e37431f67114687491071df361cd3328efbef66b6f6f7d26ba0b4f88a551118e9d0e60bed4aa5f31ad797d6f8dee2e177ad66d1da113781c697dbedf81c5d6b6621d481b50269f7cbe2d14c6b2a9fe4274e3da71e099430a5cca0cc19e3eee29e43cee92e30e0753086c9d0bc0a087212ad4f0f68f2a1618214102ea77a7d89b06892276d98d0252d383dedee429064116c45f0182c1f2ea41598f4dc39f9929a5ec6786633beef0154e3e90121c80b88218bd41865447154924aa6b497d51cbbbbd5df460d682595aaf5ebada523fbd9e8eef27f6c256f9f0acf0c1593b3519542e756e5ae44549885b7766e0424ab88ea0a11ab878dc32d3cebff322cc7d124f62b7cef7dfd31a79183cad9f23e084babe3e40c49bfcd7437e0175dfe88c7cf900a617bb6de9ef2fa22e89f689b61fdedbbfe722afa6fedfb1570725172ae049810d5950fe8744366a47a0d82bc133d531a7c53cf32ca81929bdeafdfa6865bea6bb7e42126ce7a05c5fe4c63860c744a755151024cea820a524bea9f3ea65dab9bf1b5096587a25170312a8e916ca027ccb28a364bca5a3b7e18f04662429aa2fd9171a5274be921dded29e972935760d3f474c8e984051bdc2406e81cd4c95dc5f602a21fc4df2d4c8d5414f4e5e70d1d2d0c094f7e31585922eea5260dd7d59d96f488e69ff1315080538bc342a5f14cef54eb52c4f8c49f50a6fbb9d5b3d1580bbce02902dbd8d3f4c8825c39181b2dca3a3b3b37e4a89d5f946241ed703529e370d2078678fc1d2868a55fe387f896b3b8d0348ea1b6072fff8abf1f2758a24d7e5fdabf05ddb7ffc37e1e6afcd8a6d91dbb118cca8979f981b94aabdf86748edefd96164555d784f317e295c1a3999012d8e34524b4e55e062615d744daf0c34d69d7418f2c19a71c1d7bfd424505a376cf973076780b90a75c1c1c6a53e3ad37c6eb6d95becf4ccfd7ce72c33d57034252123673cb157960d6ff7114116dcf1ab8efc551c3c3db7586ff58efd51189f7dfa5900ab5f89b96a08bfb1007c3f37b4abd7fb33f90a528bfa702bef194f59bb380f9848e40ce8691a273105f5a9fdb0ee1fce3ffab747caa411ad2b122219d0dd28f8c6144f1a4b5600ce530ae41cf5479386857bdf1045f85a16028ae5bcdd27dff665b292985d625bc8f78ef69a380d48b55b583cc28c98fe341fd4e6d829fae564ebd4f31013c671fa66fb89a9a5bd5e41de63401b64ca2b90962dda19bec543fee248ab872040c0fea3d52083d0b77d64d5d360ef4dcb8b22e88a9ec11f98fbeafea5bba4ba6235a34e3bbafef38459d3e440fbd4a038989133802ece41c88594d04bbd8afc3958b44d3df767ebeffeb5229bcf5994af56324a294ef3c305fbb56acf5d50afe2d989431b17a44a9ff0028ab32f90eaaaa08a03af38bd27a1aa7404119edd153826b92024454269ed6b6d1788df7042e38adf2cda07dfeeb62261e3b23f17a7ac6044f6f1ec734b184ba1882f638a51dfd3e684a3981f586ab3cd842472a99a9bf7a478d2a376549f7410b1eab193c14f08c02dbd58777eeb8d4d2aba49e7ad6e8f6edf347d7afc0cb342617c636e9a4e07612d8ba19c684f4c4d40083dae5b32915d69d76d1410829000c34fec004afffe0c1edeb22591fc8271239a47325b7e00199b2594010ee8fe083449d0287fec464c15e78b3d08c8e625580fa1a0110c2501d5a095715ab672639c22147e0bf3ec2dc8282bc76fa8f2e4479b01a9bfd1e1a4c20bd302a5b7542017a4b3b46f1eb696dff1a7fa92d501fc85dd53e02f5796fcfd55ebb97acc17d048411bf32c955d6e1976e38461001947887731e07eb9b4b577643356262b4624e820b3a780578d773215a99f9e9b9398c74c179d4d89aa8d597831cb1eff5361462c9272997cb23c459f84ea2da0f863adff438e54fe4aafe4a2718c94bed978087884bf18549ee2c2a5f0c642897217823a77ec2350ae48f2ce7449c86c0fa53d8256de2a0ebb130e74a3bb0d2528460fa1257f0e08a60257d862bce57b8487d4c0184b99867bf01767e2e2155712daa0d76b0d0e506803f692c1539763653198f5be37e0d5fdf38c51617f8ce6de76642b4827402a39f697f54cf88fbe9cd0a2dcb6b65936b456f99a900aee1110025b78d0cd4c23466e80ba844ca0c1e00d104c856a00b32ecb944dd588501f4b2787eedf454f26bacf96d7b7a68c6a2c335f874eebc57b3009f877d17234e10a4d358e1a1d81a86a6fe4de482969f9172f9a7fee79b2d49d7f6da184e5a76f19cbb2132aaea05dc2335863fdfcaebf2ebf9def10a715b0fe907c4624735d7c413d21c4a0ab050899dacf1aa5232d061950811f9a13cfa266e2683458fec286f4e454f0e266ea802d5eb3879964973c3ce3bbd44d704ee070f6e404aa4548744d34e51702107acfb6e1147f1ee426792a4fc261e86ccb80b5fc28450d62904610845704ca2ce648fe78c6fc959bac7320104d2586c9d4b2a9702d009f43b86022adec1554380c02f036020e4c3e0f5cf601b2cf78102f7285c5c31cfb0f709ccf595dd9225707b398ab8b14daa161456914a47db21b4c9604a835edc380a069b5bb33dae2a77e82c9fede56adeb9df1161e42982dbef47281a0800301470896be114c3cb303252d83875fc18bd0ad5f119d5cf91dc3e3700233b3a306eb462723aa5e2fb2ec95d3d0500d80a2337219c485254e366d9dfef005733f500fa962b65eba8faf779035506898504005c55e739efea005e514ab920bdcbd00066e0d2c99f9dcd5bef61ffde1897ea12750de7be294b02abbf917474a186903cca83b95e7b289ba1290b35ea26337f92a9e3b9b4592d5a532e110524f300fc9afa4b43d2ccdd5b67912807b689e23b0df7d6f755114e68ca2c650744ea7358f77c14a185a85b267822fd63be52defdc91912cd4e83ac24f678fea1330f8b7d3dbc055bd0fe899981e99a73796a627840a43b338a3457700d8d9939c171616602de92a2ff18e56540fc8908c9fb80161b92e004e3e6a40ede4cd72844008c00d7c0f07e610daf254cf99a4c02fa6b8e117e38d59bef0b134b0c7f08ab440d5f4b668a2029e63b2869b9fcfd8c1c71c95d0ef1ebdd870f4b5f975200baa5acbe10cb156b0c29525c129155a0c1ae92d2c9e1b5e1091368dc76bcaa4f9d1fe546b0b7255f007613b7e683124a77ecbe535f1f4c61db081cb8d65d5f5a54d5631937f19d0722d5e925d8929040e0f5da7d50ccd733e61b247f043e319b1abf1a3e172769cf81a27c050de028e92d0cbf2127e9c97c2d0f44af7b852b0e07355221d16188890426727eebb511da06150d37980d7f3202c31baface6586e3974bc4eccb3ed316329a5a5424f45798211a4100f64a80cf98a9b23e52fee99f3b313088252b23542b11c4e373d086ea8a4bbf9dbeb07dc860738bc9fcde22091678ee89f8511ad65536665255e4dd8ffad354376deabc81f537fab3944c8b32d86956ea2f5f7de716a9776410b73db0132487182a5f41a853487a356cad29209feef612c7a307d54964f3a5a44a657cbb03681f011326a08f0d97d76dfdb9d9b473980d350ec20ff6bcc788e95584605ddd4da7136a1a13a4a0ec54a03e4d4208a34415f74144e1145b1b3dabad0efd7023856a29b2f84385593df983c30484e0f3d8cdd5916c923072aaa598cfc094bc6be83e59fd118e8291224e780476e6da2279d20761eb59dd88731370a8e3afb8804ee538f02529ff6f5e2a2c439181c228b4b1cc7c83a0a9a5502bee07b2922871cde30fc48f0d9eefd4e10e9823eb0d0af9449400d557e541711c9050e6c7e35e2979134e173cd3837c4ee3d25468367dc95afe9c3329db966f5c4d6ec5f50a31db6f72b42f8fc14444f97495325473a341db18c861d031d98c5adda81ba6e7b78fedd67c1eeda5645db5672d2ee1b0f75b5785c2420202348b03ff78589d37bc4a09d049d33f11c2ee83dd985bd9fc239692e082e3ed37e2f94f96171745a8ce401a82a8e2e80e1b4073735208e7adfec493ddd4ea753fa579867f6d2723679c29b3d5a47d8ac257f04ec82b772057b767722451589f1393d6380ea7c870486f8f682ceccec05f0e76bda146f01517318868d6b9dfd91c818d064cfd401d5b20e4bfee712dc742320f35264fd107a21d120c00b8ca63a330058713981b07adf116a6f55b14e0e38b1efd49ec74e08dcde4c953848c8c145a99d57de3acefa52746adb79d48a211399e211fdbc6a9e8f8f8af2266b06adcacc3e3c823a8c1a7317f559225e90246bac4cdc64eaa8cdf7b890c0ad138f94de615f4add58c2122627cc26e716055562094e73f3818cf64f9db8bc0e723c18429ec594651471d327d09aeeb6155de9c263d71d795e26bb46278a1d54cc3f48ff1c1a734bb9a869ed782cc9f6506b47f6110fad9e8b277f011cd92f12269a5af2e17688b32ae6fb326f1f3ab2d76f408699200461ee1b1fd185eb8ecedd6c147ef14a598e5e9926925754126cc93ffb2a0dd52a25cbe87694dd887544f71784df2afbfa32c506c90129718bf9b5985fed1d9498251a6735d431c0eefbef783db26958d93fc57a2e1b13708a8a27954826b46699172d1965bb59a5f73282061f116753bbc7cd0cfef522cce2802142c306670a904ba86840e3f14e0e41cd00f2e9fb1489ec250dfc318fdf38431f26b6e03accfa1985cf93a87f2bdcc4d90f0f2955d89e8c1b39e907dc0b5527fd2be1d85ec8e112fa8607c49c13a50a5442359e4f5a416cf3a71794d6578ff08fe4a711d35b43a25212651ffca8ec0112b01ab22ca61bbfd1411053ad47f6b56b039282e4d72177cddbe6af17321ef6a369c32955c88f72ca6a6ab4c78c03e74ec14594ea0954c55ce3b046eaceb8d05efa715988150bc6f735de067df395f00b24a9af6a1ba7c869f3f98d220e51771332e6b133da6f950e2a91a3a9526bba0f2d657e5dae6dc00531ed5ab6c385ceed5457bfdc01bd255a7e26c2c33e165efd2e0d3f3e490f8f80ce4a517f695858e9c03a165deb27bd3f4e328222d4918aefa1bd3af25f3864e6db3ec2ede482e1d5362e0093d9b4c05f9f03440827f053cfec4278e8e985eed6d0c48ead29835401dc3cf0a8513d462b106aa6ed2675a141b007e4f2822368561217a5401f8cb8661e5c67e6406a2fef79c7e1965f0535176d3b2b31eb62dc98e61867f98dfabf1d3f80c664c9b1db46a950ab20c91f13f307639803ab4c15da593ef20083b20ca251ec2a09b7cb3801e1fceaeacbcf6f83549dca650f995bb44342d95a100fc14d5361d3513d8b73ced7fee6eebab8ce89d6c330bc4acdc69050486879bfbf2fca3f5c8b46a131d4bf64c208464a0a1363365ae95164999e87487633a3dd6612ebfe1f8d157ef72048b101dedd199f7a80d2ee5590cd6f21ddff736a61836019707668530ce617b1ba286cae36404967a2b18895ac130fdf7a586f518e61a410355097cd9e649c6b22e80256caf612be41282e9337d24be8b01db3518f58308bb6b97499c43e6ca195f54a717529fc30d3942aa3446e8679ba9ee4b63030da54a713f1fa9c8aa959cc8762a0a9374c49cb1e56cbaec463751e92122c01344304281a02a72e1524416b67e743930666bed370ee4a286db5e1fae16fe718876d70fddf7348c741929e5dddf27559743dbd29d4d67886a0f0eca1898e105ce8c90783f59f634cb3146048eb4df817496092d0d5e933dc5c5a6d8293ccf6e3555873f2b04ec0005cecf7793e4374a664bf42ecf5aa808caf8b9cc9d80b3b2b1fe226e2fd11cf428786f9860374f472d46c7ae37aab31a1fbf16f35b985caf2fccd8fd63fe6fc003f261cc84af35cad3bc739e2e777c0eff2a0d565951d4c3fb2f7c6184894e1363a187f3e333e9a15ef61c8783fadd2e7aa5409aa006a921c970bd4bef06c837231fdf558b76aff5ca393bd64ed0374526b1f025f70bdfe8d65cba1d9613ef12d7b3ba6a0d87b9a38d0ff6a88c3f946dc7e3161663eb6fea0bc1a7233cbf5350daa80d8fdc7faad08ddb351c18174401a312f74900faa2b70ff808309024b9cb929f647ee935c1ad0ef9f71e2dd6715c82fbe8ca0d71fd325c5ab7fb2ccbf50b4cbbb136bc18672357e9fc1a6e4cf6b537d7075da3b43113266f6b1b9328b00f9707a9a3a48d69393058beaa1f2607ed3e232a5c5414d8095d3df56b101b9dfe4978b6d8635f81251fe2867d659dc69c6fb8aed96d09b07a0917b9b5f19e7dc67631f186889943fb5f82a9827bf99b0f0586d50a03f82b825ff000138ef6aef1e32c2a426e9843ef6ecd0aff3a6000f3fce53d6b772d500f11de0af128275077834f774ffea9d6c678a52dbfba6665b600aa08566b90f1d2917b475400e27ef5152bb8c14acb9fb0a38bb9297b779d23ec4da8664126f2dcc8728e6853d43ba9f06539b799bf3197d36d033c6661cce5d6b0c11ca0a2b6ba93391beb374c3e0565fd0ad4dc65b6a069538ad07ba638eda9163f2afe970bfca58474e479a400cd003b3fb7fe62df9485fbb75ade39859aea378ae266cc232a486a8e5a9627d38ba851b7c1e87eb35f999f67433afbab1d8aca5a2f9c9b297becfcf267a8260c3601635be058d1e0d65991babef4280daed14e6d7f99da407ee8ea627c6ec3218282b455593f2fe906dbe19cc46826d2e19ed411590d9c1195d38d4954b6659d5fe59fc7d2c52a5946001bff44f4a99c4af973d3aa8a70c52446c5076b61c4d9b5c5d4633da02070b92ae9d8ad468940c932c1a6a17ef5745ffc02a5857df69528af0045056a7c7022c5b2649cd9c4c041d303421554c7c79d5f412f4c3b1e30fd6187f1129b019295994f1aede08f3731d67fe4d1ea3873f899cd1aa8503b600c5a8e47b3554cbba79ee0adfb3d5e0469f2402cc2e501940a9bc78bc8034ca749b9c4554086ebaab75562e8252e46ab2a25c7fcc9d8ff45a19b3bd8aa7438198a2cc11ebbc99bc67594219fff290b1417e7a83548dddcf745982068c7299f03bdbd9a153fea8d4238e6bf44ac8cb03ad585f0afbf06b2877b0fd98205d8100bf0a8293187959bb02a264630695f3630d2ffe0095ff73aa6f1e96f40f33fb7d7a413ebad4bc7df255c59f2e06f9ad3bd5bda84c6458bb3c9b35ba87e33102b2aad041f5be04fbfe89deffeff442a079ef8112ba1a198d3ec6ad0f0682aab53bdddb3c43a4ffca59212eee58ca7261bb721b377bcaae0d7688069518c7e58d13bf5809eb4eb3431a1f95cbbd625a5cb316ab2c6a6322b4ce6fffc801ae7a43fa7ead5e78ec5c23666964bc0d4fccc4a43cee1575e232dc225d8573cf989ebdab0ec19735ad8adc1bbcdb931e0a9ef9cdef47246479fe6604c0e0df087a0caf588ac1e584aeece6c70a28fb46690741f06778c0e7b825f6eeab239d3c9cfb41dc19874d707ccd3cc2f288d9ac4f25378603b742cbf474c8000

set_option maxHeartbeats 3000000 in
lemma lcm32768_eq : blockLCM 15 1 = lcm32768 := by decide +kernel

def primeTest (p : ℕ) : Bool :=
  if p ≤ 4 then decide (p = 2 ∨ p = 3)
  else if p ≤ 16 then decide (Nat.gcd p lcm4 = 1)
  else if p ≤ 256 then decide (Nat.gcd p lcm16 = 1)
  else if p ≤ 65536 then decide (Nat.gcd p lcm256 = 1)
  else decide (p < 32769 * 32769 ∧ Nat.gcd p lcm32768 = 1)

lemma primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split at h
  · rcases of_decide_eq_true h with rfl | rfl <;> decide
  · split at h
    · exact prime_of_block 2 lcm4_eq (by omega) (by change p < 25; omega) (of_decide_eq_true h)
    · split at h
      · exact prime_of_block 4 lcm16_eq (by omega) (by change p < 289; omega) (of_decide_eq_true h)
      · split at h
        · exact prime_of_block 8 lcm256_eq (by omega) (by change p < 66049; omega) (of_decide_eq_true h)
        · obtain ⟨hs, hg⟩ := of_decide_eq_true h
          exact prime_of_block 15 lcm32768_eq (by omega) hs hg

/-- Decimal digits with a fixed fuel bound for the finite certificate table. -/
def decimal : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else n % 10 :: decimal k (n / 10)

lemma decimal_eq (k n : ℕ) (h : n < 10 ^ k) : decimal k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    simp [decimal]
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn, decimal]
    · rw [decimal, if_neg hn, Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero hn)]
      congr 1
      apply ih
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [pow_succ] using h

def verified (m : ℕ) (c : ℕ × ℕ) : Bool :=
  let p := c.1
  primeTest p && decide (p < 10000000000) &&
    decide ((decimal 10 p).reverse = decimal 10 p) && decide (p / 10 ^ c.2 = m)

abbrev HasWitness (m : ℕ) := ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m

lemma verified_sound {m : ℕ} {c : ℕ × ℕ} (h : verified m c = true) : HasWitness m := by
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hprime, hmax⟩, hpal⟩, hprefix⟩ := h
  rw [decimal_eq 10 c.1 hmax] at hpal
  exact ⟨c.1, primeTest_sound hprime, hpal, c.2, hprefix⟩

def checkRow : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, c :: cs => verified m c && checkRow (m + 1) cs

lemma checkRow_sound (s : ℕ) (cs : List (ℕ × ℕ)) (m : ℕ)
    (h : checkRow s cs = true) (hl : s ≤ m) (hu : m < s + cs.length) : HasWitness m := by
  induction cs generalizing s with
  | nil => simp at hu; omega
  | cons c cs ih =>
    simp only [checkRow, Bool.and_eq_true] at h
    obtain ⟨hc, ht⟩ := h
    by_cases hm : m = s
    · subst m; exact verified_sound hc
    · apply ih (s + 1) ht (by omega)
      simp at hu
      omega

def row1 : List (ℕ × ℕ) :=
  [(11, 1)]

set_option maxHeartbeats 3000000 in
lemma row1_ok : checkRow 1 row1 = true := by decide +kernel

def row10 : List (ℕ × ℕ) :=
  [(101, 1), (11, 0), (12421, 3), (131, 1), (14341, 3), (151, 1),
   (16061, 3), (17471, 3), (181, 1), (191, 1)]

set_option maxHeartbeats 3000000 in
lemma row10_ok : checkRow 10 row10 = true := by decide +kernel

def row100 : List (ℕ × ℕ) :=
  [(1003001, 4), (101, 0), (1022201, 4), (10301, 2), (1043401, 4), (10501, 2),
   (10601, 2), (1074701, 4), (1082801, 4), (1092901, 4), (110111011, 6), (1114111, 4),
   (1120211, 4), (11311, 2), (11411, 2), (1150511, 4), (1160611, 4), (1175711, 4),
   (1180811, 4), (1190911, 4), (1201021, 4), (1212121, 4), (1221221, 4), (1235321, 4),
   (12421, 2), (1250521, 4), (1262621, 4), (12721, 2), (12821, 2), (129080921, 6),
   (1300031, 4), (131, 0), (1327231, 4), (13331, 2), (1343431, 4), (135010531, 6),
   (1360631, 4), (1371731, 4), (13831, 2), (13931, 2), (1407041, 4), (1411141, 4),
   (1422241, 4), (14341, 2), (1444441, 4), (1452541, 4), (1461641, 4), (14741, 2),
   (1486841, 4), (1490941, 4), (1508051, 4), (151, 0), (1520251, 4), (1532351, 4),
   (15451, 2), (15551, 2), (1565651, 4), (1572751, 4), (1580851, 4), (1594951, 4),
   (16061, 2), (1611161, 4), (1628261, 4), (16361, 2), (1640461, 4), (16561, 2),
   (16661, 2), (1670761, 4), (1684861, 4), (1695961, 4), (1703071, 4), (1712171, 4),
   (172060271, 6), (1730371, 4), (17471, 2), (1755571, 4), (1761671, 4), (1777771, 4),
   (178101871, 6), (17971, 2), (1802081, 4), (181, 0), (1820281, 4), (1831381, 4),
   (18481, 2), (1851581, 4), (1865681, 4), (1876781, 4), (1880881, 4), (1895981, 4),
   (1903091, 4), (191, 0), (1924291, 4), (19391, 2), (1941491, 4), (1951591, 4),
   (1963691, 4), (1970791, 4), (19891, 2), (19991, 2)]

set_option maxHeartbeats 3000000 in
lemma row100_ok : checkRow 100 row100 = true := by decide +kernel

def row3 : List (ℕ × ℕ) :=
  [(3, 0)]

set_option maxHeartbeats 3000000 in
lemma row3_ok : checkRow 3 row3 = true := by decide +kernel

def row30 : List (ℕ × ℕ) :=
  [(30103, 3), (313, 1), (32323, 3), (33533, 3), (34543, 3), (353, 1),
   (36263, 3), (373, 1), (383, 1), (39293, 3)]

set_option maxHeartbeats 3000000 in
lemma row30_ok : checkRow 30 row30 = true := by decide +kernel

def row300 : List (ℕ × ℕ) :=
  [(3001003, 4), (30103, 2), (30203, 2), (303050303, 6), (30403, 2), (305090503, 6),
   (3064603, 4), (30703, 2), (30803, 2), (3091903, 4), (31013, 2), (311262113, 6),
   (3127213, 4), (313, 0), (3140413, 4), (31513, 2), (3160613, 4), (317060713, 6),
   (3181813, 4), (3193913, 4), (320060023, 6), (3211123, 4), (3222223, 4), (32323, 2),
   (32423, 2), (3252523, 4), (3260623, 4), (3272723, 4), (3283823, 4), (3291923, 4),
   (3304033, 4), (3310133, 4), (3321233, 4), (3331333, 4), (3343433, 4), (33533, 2),
   (3362633, 4), (337000733, 6), (3380833, 4), (3391933, 4), (3400043, 4), (3411143, 4),
   (3424243, 4), (3439343, 4), (3441443, 4), (34543, 2), (3460643, 4), (3470743, 4),
   (34843, 2), (349050943, 6), (35053, 2), (35153, 2), (3528253, 4), (353, 0),
   (3541453, 4), (3553553, 4), (3563653, 4), (35753, 2), (3586853, 4), (3590953, 4),
   (3601063, 4), (3618163, 4), (36263, 2), (3635363, 4), (3643463, 4), (36563, 2),
   (366040663, 6), (3670763, 4), (3680863, 4), (3698963, 4), (3708073, 4), (3716173, 4),
   (37273, 2), (373, 0), (3743473, 4), (37573, 2), (3762673, 4), (3773773, 4),
   (3781873, 4), (3792973, 4), (38083, 2), (38183, 2), (3826283, 4), (383, 0),
   (3842483, 4), (3853583, 4), (3863683, 4), (38783, 2), (388111883, 6), (3893983, 4),
   (390050093, 6), (3913193, 4), (39293, 2), (3931393, 4), (3942493, 4), (395202593, 6),
   (3964693, 4), (3970793, 4), (3983893, 4), (3991993, 4)]

set_option maxHeartbeats 3000000 in
lemma row300_ok : checkRow 300 row300 = true := by decide +kernel

def row7 : List (ℕ × ℕ) :=
  [(7, 0)]

set_option maxHeartbeats 3000000 in
lemma row7_ok : checkRow 7 row7 = true := by decide +kernel

def row70 : List (ℕ × ℕ) :=
  [(70207, 3), (71317, 3), (727, 1), (73037, 3), (74047, 3), (757, 1),
   (76367, 3), (77377, 3), (787, 1), (797, 1)]

set_option maxHeartbeats 3000000 in
lemma row70_ok : checkRow 70 row70 = true := by decide +kernel

def row700 : List (ℕ × ℕ) :=
  [(700020007, 6), (7014107, 4), (70207, 2), (7035307, 4), (7041407, 4), (70507, 2),
   (70607, 2), (7073707, 4), (7082807, 4), (7093907, 4), (7100017, 4), (7114117, 4),
   (7129217, 4), (71317, 2), (7141417, 4), (7155517, 4), (716040617, 6), (7177717, 4),
   (718000817, 6), (71917, 2), (720080027, 6), (7215127, 4), (72227, 2), (723020327, 6),
   (7246427, 4), (7250527, 4), (7261627, 4), (727, 0), (728030827, 6), (7291927, 4),
   (73037, 2), (7310137, 4), (73237, 2), (733050337, 6), (7347437, 4), (7352537, 4),
   (73637, 2), (737171737, 6), (7381837, 4), (7392937, 4), (74047, 2), (7415147, 4),
   (742101247, 6), (7434347, 4), (744020447, 6), (7452547, 4), (7461647, 4), (74747, 2),
   (7485847, 4), (7493947, 4), (7507057, 4), (7518157, 4), (7521257, 4), (753080357, 6),
   (7540457, 4), (75557, 2), (7562657, 4), (757, 0), (7586857, 4), (7592957, 4),
   (7600067, 4), (7611167, 4), (7622267, 4), (76367, 2), (7644467, 4), (7654567, 4),
   (76667, 2), (7674767, 4), (7681867, 4), (7690967, 4), (770141077, 6), (7715177, 4),
   (7722277, 4), (77377, 2), (77477, 2), (7750577, 4), (7764677, 4), (7772777, 4),
   (7782877, 4), (77977, 2), (7807087, 4), (7819187, 4), (7820287, 4), (7831387, 4),
   (78487, 2), (7850587, 4), (7865687, 4), (787, 0), (78887, 2), (7891987, 4),
   (790000097, 6), (7913197, 4), (792020297, 6), (79397, 2), (7941497, 4), (7957597, 4),
   (79697, 2), (797, 0), (7984897, 4), (79997, 2)]

set_option maxHeartbeats 3000000 in
lemma row700_ok : checkRow 700 row700 = true := by decide +kernel

def row9 : List (ℕ × ℕ) :=
  [(919, 2)]

set_option maxHeartbeats 3000000 in
lemma row9_ok : checkRow 9 row9 = true := by decide +kernel

def row90 : List (ℕ × ℕ) :=
  [(90709, 3), (919, 1), (929, 1), (93139, 3), (94049, 3), (95959, 3),
   (96269, 3), (97379, 3), (98389, 3), (9902099, 5)]

set_option maxHeartbeats 3000000 in
lemma row90_ok : checkRow 90 row90 = true := by decide +kernel

def row900 : List (ℕ × ℕ) :=
  [(9002009, 4), (9015109, 4), (9024209, 4), (9037309, 4), (9042409, 4), (905030509, 6),
   (9067609, 4), (90709, 2), (908000809, 6), (9091909, 4), (91019, 2), (9110119, 4),
   (9127219, 4), (9136319, 4), (9149419, 4), (915010519, 6), (9169619, 4), (9173719, 4),
   (9185819, 4), (919, 0), (9200029, 4), (9212129, 4), (9222229, 4), (9230329, 4),
   (924020429, 6), (9255529, 4), (9269629, 4), (9271729, 4), (9280829, 4), (929, 0),
   (930383039, 6), (93139, 2), (93239, 2), (9332339, 4), (934090439, 6), (9351539, 4),
   (936020639, 6), (93739, 2), (9384839, 4), (9397939, 4), (94049, 2), (9414149, 4),
   (942131249, 6), (94349, 2), (9440449, 4), (9451549, 4), (94649, 2), (9470749, 4),
   (94849, 2), (94949, 2), (9504059, 4), (9514159, 4), (9526259, 4), (953030359, 6),
   (9547459, 4), (9556559, 4), (9561659, 4), (9577759, 4), (9583859, 4), (95959, 2),
   (9601069, 4), (9610169, 4), (96269, 2), (9632369, 4), (96469, 2), (9650569, 4),
   (966020669, 6), (96769, 2), (9686869, 4), (969010969, 6), (9700079, 4), (9711179, 4),
   (9724279, 4), (97379, 2), (9743479, 4), (97579, 2), (9762679, 4), (9770779, 4),
   (97879, 2), (9795979, 4), (9801089, 4), (9817189, 4), (9820289, 4), (98389, 2),
   (9845489, 4), (9852589, 4), (98689, 2), (9871789, 4), (9888889, 4), (9896989, 4),
   (9902099, 4), (9916199, 4), (9921299, 4), (9931399, 4), (994020499, 6), (9957599, 4),
   (9965699, 4), (9978799, 4), (9980899, 4), (999070999, 6)]

set_option maxHeartbeats 3000000 in
lemma row900_ok : checkRow 900 row900 = true := by decide +kernel

end A082769Finite

open A082769Finite

theorem OMA.solution : OMA.R_oeis_a082769_R1.H1 := by
  intro m hm h
  rcases h with ⟨d, hd, k, hk⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hklt : k < 3 := by
    by_contra! hge
    have hp : 1000 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hge
    have hz := Nat.div_eq_of_lt (show m < 10 ^ k by omega)
    omega
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hkCases with rfl | rfl | rfl
  · apply checkRow_sound 1 row1 m row1_ok
    · change m / 1 = 1 at hk; omega
    · change m / 1 = 1 at hk; change m < 2; omega
  · apply checkRow_sound 10 row10 m row10_ok
    · change m / 10 = 1 at hk; omega
    · change m / 10 = 1 at hk; change m < 20; omega
  · apply checkRow_sound 100 row100 m row100_ok
    · change m / 100 = 1 at hk; omega
    · change m / 100 = 1 at hk; change m < 200; omega
  · apply checkRow_sound 3 row3 m row3_ok
    · change m / 1 = 3 at hk; omega
    · change m / 1 = 3 at hk; change m < 4; omega
  · apply checkRow_sound 30 row30 m row30_ok
    · change m / 10 = 3 at hk; omega
    · change m / 10 = 3 at hk; change m < 40; omega
  · apply checkRow_sound 300 row300 m row300_ok
    · change m / 100 = 3 at hk; omega
    · change m / 100 = 3 at hk; change m < 400; omega
  · apply checkRow_sound 7 row7 m row7_ok
    · change m / 1 = 7 at hk; omega
    · change m / 1 = 7 at hk; change m < 8; omega
  · apply checkRow_sound 70 row70 m row70_ok
    · change m / 10 = 7 at hk; omega
    · change m / 10 = 7 at hk; change m < 80; omega
  · apply checkRow_sound 700 row700 m row700_ok
    · change m / 100 = 7 at hk; omega
    · change m / 100 = 7 at hk; change m < 800; omega
  · apply checkRow_sound 9 row9 m row9_ok
    · change m / 1 = 9 at hk; omega
    · change m / 1 = 9 at hk; change m < 10; omega
  · apply checkRow_sound 90 row90 m row90_ok
    · change m / 10 = 9 at hk; omega
    · change m / 10 = 9 at hk; change m < 100; omega
  · apply checkRow_sound 900 row900 m row900_ok
    · change m / 100 = 9 at hk; omega
    · change m / 100 = 9 at hk; change m < 1000; omega
