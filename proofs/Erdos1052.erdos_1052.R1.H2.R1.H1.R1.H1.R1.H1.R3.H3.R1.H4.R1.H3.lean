import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1

/-! PR 63360 by @rodolfoquint supplies the search, its correctness proof, and the Mersenne-prime bound. The closed seed varies between 17 and 257. -/
namespace H3Jump
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)
class Rules where
  closedSeed : ℕ

variable [rules : Rules]

def ALL_PRIMES : ℕ := 0x52e83e100d6152bb9290d4c34a454321f748557a14b1715c7b4bcafb43f553980c0819b4b79a2d505f6217d64a3d175a8eaae289680a9ad18e70df4d548c647f10a8a34281e1f239da9fc7b369627852ebdde46542db11eb4dc30e820974e1247912a600b2ce7e691567b98b5d0c3f4a91da1397a402433ccdcf5bf5b329025177807dba0b26934f123399f7b4249aa506a38fbd04b78a12d8167a12d51774bea98d1d6367ef829bc4076695311444df49b62b19244120917fe3417f68873aa75955ff9a55731344e327a3be218d7d737e081da8463e659931b49a7095918da64d0bdf98fe05645885c4077bc0a587bd5d9be022d3b92794aa3a16894041b143af789b54900d22c800dc36bea6a683528ce30a1655d7dde04ea4712ccc7a172f4df3ba2d312e8319ce27c3e538a12a305ac1fdd227c68b2a0761e8b9c42ac498a34faa7fd868188a4f5fa452097cf62877248fc358688e0fa577228d8bc6e3aeeb6149028e2f050fb122f16a598d9c09c5b2c95222482296f1c0004cb03e436935600951714e7ba1e4d26af5b00c73f47610906c87b37a64153f86526b7c1c51fd0ce3c49d5cafd4812c43ec77665c8cb9e8bcb388491f74d1e3da1df24b48e2ee8f4bd8584f6d5aa71526cadc2514e81ee5f478795dddffad7ae4f0c5d83b4e04a0e4be948569160f74dd8eafa6563d81802e883c53c6d724c699f6697332935578042cad720373e53098b206f89e4e0a041ecfb2dd83b4deba2487cc48b6808db07a681cacd17ef38e3ecbc22fbdaf425d239db1762b4430b96c8a4c63609b29c91a4c694f47f7db353dc878b01ba7af308f9190d31d2fbaff694a4afa4f63dce6ac471506dd7bce5363585586bfead0ae938ff951825cb82f3a3a2903915b9e5f8e8916821d9c6d0f0f1b766a501d1c94a5da094a05b0da7b17b7a32956c031d9423f8caac979a221b4dc6b0155f6bb9024d491a76ddec08a8ea3ebb5fbd01f83a8909fd98d92f7715db1d8c9360f04711ffdbcc577a64da406fff70b5e0cf514591e6007c3afc66a6d71e6bb6cf686ef1ea5d613408e5d8f2ec2457a024f0df411dd2576d3cc6f2877e47134c110cfe5b56cd401f7a2b2ef5cc7047fa056d7b3d38c1d36147e6a9737f20f8485f39699e32104c6a6fdb158c6d16321944dc42afe3deac7a4e7e2dd29cab0b7937d844f5c2cb0000c5be776416e4bea328f54224ef0448092b20a28aea0044f1062e97caf33444ee62ef766c903b6ee604c5bf6af422a5aa08586dcb7be6b4b73a7143e8458f00a68e5477ba460f068624893aa62419c5d4a78ab8a102a7bbde192559ca28ee7e1563e2f6a17f37bee917c8ca8fd51806f07c4f1e8c1f709d31e837e4bf7d4346e5258a6e3260d78db4503ea74cf1d955db8a761453e065ffeb100e924b1b63f0a7881e97cb81a0f31ab3f7b9c6dc4297d2c3df39be23e260d39bbbd8a0173b5e429aa90b79d2b7d1353650652dbebd97f1a81cf7ac503ad08567020dea7d08af00286e1d8c78c072e102d2fa7bf67afcbf64df611a13cf0e5bfb50d444a42aa11787b1c7bbda9c9c28a0d4f8b569ca3c6e0d2cf3c049c6422a55607f12e677755d11945604c95baedfb1c28225ce4983d54170f5b14b28bcc6d2263dfc19785aceafa7d11735ab0ba9345bce7f9bc920c0094d5e3e05848a9f29ff523ae86f3f8fe7ba0c64e0f4e26f22f75ba73c2c35603099f0472dd4743e7cb9c43355f127d4eb13741658a035a42f6d54613a3d4a7721976d351f763f2dc0c1b5e252abe6670f83ece2f958212616b51b8811a7b2de20bf1c8ace85e81c6ee4e5c3b208d9825b6dc8cbda89ec0c7f5e6addf519275960f20fe38c519026c6b27c0cd53e50e66b12771385c3a38056f95f4b1ec9cbc555b3d898f20ec7ac54c061cf014608ef7616bd7e7b09f156639ee4ec69cce842eea117ecde888f531937bc32e7c718148005fd77e3bade50c3953877e34b88c0747dc29e2fdba521c282b89b008de322d2f05eae570640132a72684524334fc9ea283ee345aa1ed49e8566b702c6aac146793c5595dede1c4a645c39f04cafab44926bb881dbf2deed6534d69ba855634d1f5ddfb3bf33b22ebb20ff3485a27575f7c5cd214247d00eb6d75dd53a4e5ffc6c83d07b65373a5abacdcf11f981dce39c7bf79ff0882995336461a2ceb10f4f22e44247e4afa6127936194b19ace89315a147cf4313d470d4182cc087a7b724f125fdc25285b585599bfdb96ad183b6f80ab40c58ec71a5856810d1f4c9cdab61a3a3c6608f2eafc6cd5c5d910fdd65cf159176b91e00b7406e0523c1c13692d637a523d3b18ed43f56426ba03e374b72d99086ec2b50fcce3015cd98a2db547b7bdf078e95a5dbd41c1c5a389f696744e17fcebd46b6675235c41f45655722f9d5924c973112677b11bf0e29c4464c978c37e05e8c5411dcdaf99327c3985fcdacfb1bea028b7f1da3db5ca87724bb476bd95b51ff29f18351aee810b7d85517858f87acc1c3f117473d616b964302b01b4eb4f02aafe58526fdbaf4023d48d51604d721e8f7c22d53efa669c53f10f05a013f219fa60ed05fbfe0b024b1530f9984744a4d30196260ad01b5623b59014d092a6c790cce2e14f3a0ecd2d34cf511ce0774277681a04bcd0e5b059301cd32914a91edb0c157cc07abf4eac9a098921312e76648516273a4ea4ffc45ab22eb500586cb420c88a2811b93ad7b118942a0c1ab84169078b99beaf03d50d4e15da7ebc2057e9dcaf6db04a7b084c359b9d121c34d21f136c44e272a20c154a8b3abc7f2cdb40885844db6653face7a15dca2c222e651eb3910f7702315810b2069c3fc7c3c4e8dd3146ba3a4358f7467d72acb5316e9cc7f710cb45b8a50d4b845e31612d865ede9f9a9c4757af07adecc868a9dc6aefeee5a9024d3f70293e9d6e3808388b6f2a2c6b5002ff49d8aa249fa1bc19193facdbeed82d8547104b5addcd0d73d45170e9f7f9465a2c2d128bbdf4338fd1db9e6a61b2b256c59f75a100906384f3f981850c46e4ac10d86ab9cc3e89c88c9285b04d995a473fb5fed810c65ce6f8b09c6e95b1f02f5729a8f363fabc9dced273945736397fd2adfaf43b048b2a76403e28595b5eb8d0c85d20e3e436ea57a03ac2600c2b878c95031e06e1708149abc95f45ec640dedaca1cc6d779e5a71503678ee7b108bec6a2a9ca69a3b38bf8eb5fab6ff6f13d81418db498d2261f56710505db55c6c2ffbdbb6954b75c94b60c566d140c6e94f307de548eb8e55cbec69bfb32a8d55a270a99c39a01a826ffff9578e7783b7006726f39f010c277e194f214854c987590fb62f877598c403ad2437c4dde609265392a5f576268e58344fe0da55379d700806406a6678fd76ec7e4f9d3857af20c00579bc5983a33a73b519fc356e833ddc7fdd0df087a9fc2f79927a9b2f0ca020fa5903f392486654b3aee45dfb400b8c405225d1b3047bce43a77a0521f86e6bcaf7c6323c04f6ab3ef3590715c1f85dae1c6dac1311734d14476db41cee891dfaa66f6634cdd3b24b42954e31910efa013d70aacc5ddac7b46159ed3005bdb39e9bceefdd92d9ac17d8df0f85e4c78a838922e643edb53735410ec1ef7fb694e6371c8971360c9ebb7053f11de7e659d473a59e9ebbff368382c9cb88657bc58c911c200afa036a27b227a31b8f2e7be46821267d8f6bdffbb996a33c2439d662c577c2575706d35b39e12240048af9ee4cda33c682cf3d59fd0cad132eb3da5f67b5f633cc7fdd6e80cbbb52dd2275ff47fcf27befab97f3ee1baeb11a5b0adaf3dcd3d2091005cdb8271abc05c8ced7f31a0acae1ccad5672a6f4b0f22e5a753ffdc8c494e5893d0106d6db2fe72f3560370abc3dfef0437a614fd204e4329c96811be3f7bec5a48c34dfcef9abe75b3046f3f1eb3e4a8f3116a6303aa78ca2f7a9f66b473486ea2b2cc8b2127f7950add58adf2f1720656a42290814ad6756ce6c0fe0c2e6408aaff194cec603768d9c91bfdb2da62edcca3f70738e43299598965883d5db68c8227186f870373332ce36a567616f7701d942a3a821d0d5cf696f412806ac51b45d1362ad014b3c25f449a923239dabc57e34d2b1ba35f1d648cd8eef3302dad3de2b438a7473594b0eda7e5ee02a68574b9fd428662ae531b65c8ccc871f116141dc644300779cd3d670d0f60afd6c57fd8afefdfa03abf48686f85fe8f898ee3c1d775c65639e7560ab24fbd7d235503653eba1f09bf2a968c501919a9e7679020d1dadf80efaec69e3b40b6a331d07d3be05099e2301931ad82b422cae6e893801e7c89bf648d71c1d29f051c158ef83c9d183d1065fa612c8e707975182dc0e4c1f5798e20351bd219119fc45870292399b38fdf99a1f1499c9da1985fc0ceb1859121688541f9419fbc3b8c180c059c7c7b5bd8e9629f5a74b4e5c9440ad6f64995771ab61270134e6085e8bcb58daaa3c997d95a0e99d50f9f4138836cf7cda0f380101a6f783df78cbed19000364b70fd8d8b5885fdb5c2b28d3d13bcf79d62bed72e845739499e626802ba2ab0b4021af55c0b5cb3dcaf5f4ec26a28b89346fc2c29f5be35f66d9719d0282e9324f5d4419f0aa6a976aff1a14d7349a0c461a0405a91527841eacc083978888b4697cce3326736e38fc98458b2365b7467d5e5da1fc31def09ba2ffdb284c94d911fc7bebda3092e0c0b132e66d29c1b6f2b21ef7992d117b815b630aba1b414b60d3c5d0467ca6dbc6c09a8141d9b2326068d500c87b3653c0340eb7737fcc415ad782c0fb95cdcb49546974371e83ea4140ccc771fdb2f5028ed6434b1d6cbed862a5f22e6da090c15745fa19fa3f7051e8da8621a9d7fdce66ee2471c4e8e0118050bee80d95fbd6eadc11e9df14668f90aecdd4df8f215a914facd77d61ae0e0a57a36a570ee4f06670753b2a142db06cd8ed528b334557aba78c50e766823647e43fc8cb07b5cb6ee2cefb96a2eb49cf61fb31b4c8fd664161cbf2561fa68a7a5d9dc64a10717ea12de4a57c8599deac165092f9d38ad06f329bc4b3585234a1c93a3c632d4f06d66ec5e2e3aaf8c88fd474a96eb2f629552b306feaa21defd8102702902ab9df0f7c8c3434cce3c85ef3fde7f02f2ef040416e8cca6e45e59f7fe6f0256bf16d827d4f2f4c61b283d273bf64f31af671c82f28d3ff34c8a0ee67fd8d699f3ca70183c25407d80f1370189dedb188afb6fdee3cda441d658cb36fcdf1d872ccdef231a2e306af6b7a77b4e66222c10f5530185baf4a4a01551f28ce6c3dbaf2b99f6738edfaec26b38dfbcb25ea23ca51ffc92618c0955b02cd5198bf799cab0c5d2b20cf60f9fe1742c899671998b67705a39bf10fb34330337306df57970df06fc9a713225dc32efe5d698fe49c3b7ef6ac324b5f7f3ed2686017ae03224f094f702e9b41b2e6d115f9c67a0691361e2b7e5f0e761cecd1a38ff2b5f950807f02aafd89acee773ebf777afae76b91798e6ad125a8b0af98268fd693a51375f8c43aa3fc011c28be521bfd7884a4f8291b88a3154000af84720e8ff6d63ac064150757fbeaab24aff258751082a6592c61c43e8e69a4207a8ddee28956a4a626b74b200717cd89edd481bc1ff0f877f724daaf671b2a92aaa929b74ac31dc6f716c275e6520672d86816347bbcb2c797d275dfa5ac3959e71d17e2e385da8a997f0495891fab00ee87d53d39df31915143d7df0db3387a0fa85a9697927433f839f80622520d7d71ad967b3553afe324b6e4addae3b918f061ac7c6faf57185f020825d4249a758237108999d19615e9e77d2c52969260805d64a1c5774b16422f5f30748f4173be74c73b52cf4364f9d3ec37c74e4f69ce35881ee24788b57c345187aef09addabfca8cc49acc4cb0566508068c9a745c70667c2b47abe942e7f0f303a301fb54775705e343d6d7f591cb5c0fd17fb56e561e35df49662d31ca5c6a035d88599498f6916579b3c42cd26ab9fa7d2f3b84650efa9bee0bd310756619fb5f80e2e6127a154e4a960fdc56da897943904a42d4b3a0e823454883b0cb6e510c8ecaa3959fbf2e020dfbd7840b1d4a51200003677b3fe2174ec9ac1b57f1114fee5ed66f0d687a1e59e3bfef23b41435bc960881263ab636ca223caceed5cedb247f908f7ce29d103e27e34ffdd48c01bf80e5f6fb65214eca01c8bfa334aeea192b3c7bbbc26149817a2b8f355360007eead0f1a5e6ccbb2d11d7e78c02f60f409931c964b6eb921eb27af284728650d42c0e998831703de04053a75f1d1a52c6010dc31475f9698439df852dc55ce6f8556c603df424cd60817cacde5d4f68c275d0baada567e9a062e9f38755ffb30b2030046884c1ccfa5b92f542ac6fb08f253b40403948719827389ec2de343d1e1f2fefa4a12eb5c602779ed75797eb6bfe311a7861a7f36aca7d4b6fc58f11c6eb30b793e597d78836060587e15b531608f3ea2167fa58e7536dd2eedd5501bc0bc087e1e436dbb0ad17a6d674e54f32fa3e7ff41d39c97912226b547752b95d
def MASK0 : ℕ := 0x12066e933c6ab455422998bc3fe62f1e6c50d7b93a1087e5a0ddc52b80db3ff897076fb40a7fc0ca91e2ff0c0fbf167170566855c8147b09f57f6687c1d192426567a9171d1a9746fd137169d30dcd55488445cd62799dfac8a3af2eb16ab68c730bd404f3e789509feb6024c6d3e94093e58b375693504e79c6a581cf259a94802c263b4fe26bb5e7b16ca6f2e0e5766fa46ce8e021112c0a504b423e87327f2f4d3f3df36a2962059659dcb0d657d515ce6c4006f6c604e317bffec3d31901447262824db8952d11dedf6ae3b4c065926cb5bd4b8082423bfdeaa64ee82b38807364b8c06548d1d0ee67736f013638a650fcb6df8cda14f02e422582ae00a3b2ae90fb124e4828b52f8857fd7dca2ef9ad3d7b95ad922df10e49912fff38976c72e35040202a4f8bf
def MASK1 : ℕ := 0x32a9e4085ab803a34dbe6bcac9e87b6419f7625d68e17011b68c8b00b0ceb2c6cfa0142bfcd6678d36a312494ddab5fba1998ae4199e3512812ecf0bc495127f7b10eb8091cabc9bafada0757dead4f13971c955cbf84b9b3e6a89e002f9706cedba6c8b229b227e5c23870e9ec53d9eca82ce0f049f7c35bbb504b4fb
def MASK2 : ℕ := 0x91ee7a28db8b3c9cf8a41ed406be3c76676c929f7f3eef105c87405cb9ca4d86a9a5956cac64f40339f116854819d1b1f181438afd20a3e31f550da68fa0782fc59
def MASK3 : ℕ := 0x5a8e57512f5913085e657cbe9555fa1dadd7c62fce67e672b484a9019e9
def MASK4 : ℕ := 0x355b401e2c3e0f52634b16fe2b5f4bbd1
def MASK5 : ℕ := 2069089703669
def MASK6 : ℕ := 541
def BASE_NUM : ℕ := 10090369008319124734499
def BASE_DEN : ℕ := 20171514644601394692096
def BIG : ℕ := 340282366920938463463374607431768211456

def compCol (v : ℕ) : Bool := cond (let g := Nat.gcd v MASK0; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK1; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK2; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK3; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK4; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK5; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK6; and (Nat.blt 1 g) (Nat.blt g v)) true (false)))))))

def oldComp (v : ℕ) : Bool :=
  let g := Nat.gcd v ALL_PRIMES
  cond (Nat.blt 1 g) (cond (Nat.blt g v) true (compCol v)) false

def additional0 : ℕ := 0x3d8e4b87f0257cccea089158d46de21f25872a15a6738125a78cb5a84e2055e548830f0d42e20aa79bea8387d287e2bf76b5aae81b4afc35874cabe14698e6550e3463433e37cc562419653ec18eda77f74577fb9c69d38adfda700974ef546e5f8b7e7cf6ff017ad4d62cfb17cdab471106479b61cf896c4c5b9235b3cf70b8e9f13b3571c3f7796e7e2e0acf7cef13d31ac1dfd4a82b64656b6d013940aa4151bde5f88b2170366f6469c9ae156feaf11c9c28de13f91e5ed93288148e5e126be1ecdd37b12dbd9b1ee22f18fbce1c0de24474f59b908ccc8cdc986b17bc6db63dac80a04e971a9694a9392b6ce034e3f7567a6b2bb6e993a4434ff2f6065a2919b09256558ebbef10570ea1e3f6eed510247a07931da5faf172cf873c1d7ef82f5f9e92f8537cf316f9edec25dbbd940ff29ffa605f0010ad5e6ee9fd197698eb2d7d293374530250d6a065191a3b5dd0062ea034891e691462aec2fc2f9e9ee75de6f1724ec0b3189286bad7889c2ae5035660a0f0c7f5811d7ecf4215955140e27ef9e1e73a0f2d809f21f034f9e8d312d3bc1bdebb8afd9869333925c4ffee5fcbd9c42a033f2f9ee4830db963e75db3c4720ee673bd0d6bbd01deb5456178fce3e975da199b2371c38fdc1c645735f3e6d670c5a2c16d996e2c8232463f8f55d68d5766ff6e2637e65b35e56d6f1c5f0152a07d7d373dafa840d705be1050213cc24dac8d79362a9cab253a872a6c28264819d63588da6a5b3fe88893dead5852763c025f3b4d040ee99397efc9839a61cb68a111345b3fd8f6dad311b946812992b18cbae717b1ba1d9f23d76b9416fb367f2308f0320fcd75b7810bcbf95760a00a7ad74d2ce0f88932d47c89da9275d7e488708b6798f39dd0e09da90ee281f1adf319572de943b1e259c42aa99361222a6c0ca03733a094de4d494667048a75727ded9c79e899b7718a67d9f17bca69d8fd3080b04bd5a8434fe4ca599a291b27d45db46a400f55dc99e815b47a7c5ca4f32e126c4a28ca627b28ae04922b2f40b6dcd810f982bfdc28e4b129043ca045089b406b6924b117a612598bd897d7ddd3c1a93a3db01bc75071ba00628f7ba89f42c1a7948479afb2c6069177bf096dbb990e8f54669d0bf480381550eda3821efbb5c429f3755dbd5bff60e5d3294ced196c73ac6c9a9b76e092be4471c65baa0dc46aff69730a8be7b12caf5df9475565fcfc2c317cd2190ee6b6c1cc6244c4f7290b99d2447df762e7d4ac030097cd06e71860020eb52042510362d31bd0509b1807c3f7a5f3385d278e4f44d5a688f8832049f478983952e53d6d185fd74aa8b88389989123ca08e95a884a4834ccb1b9e53e914d285ce502ee79d8f9b0781a8f51379df15055adbe7841da2ef4faeaaad3e91f17ee4fa50a3a3563ce0747d42ce57c8c88e5b03693c64dcf432d6a208325cf2e53594386161143ddee4acfaf1e40ade21f8d07f39d2e972b6760b581d0358c0e39c1fe3802248741313d366defbf6a6a0bfc2dc9bc9bcc47d9b6f89e9b3baa9eb95549d3d4d4e69627e459ab54cb52af672493164a15ff9040b293ebcf0b2f616602d99f8adf4d699ef7227033fd8a5dd5a72e221f4de64df33048b055771d120d9b6e84a470a1ca8420eca62715deae274cbf2b62495634246934bbc949be993907510a11fda6f63f97b9576c01f550f1c94ae308fc616846abe33830b2d0fe3c590d043bba33244083df10c645696903b1181995d2857e3cc4ffa0befb76ac892f8fd5435bdc852a3a989ab95a4403b48f803c442bb61b5afb2e3647bdac8212904cc69e63adbd2d2744406e99ba72b207ee7c1d5dd471dd26fe6257e3f5b7eb186b27293e47bf9143a007167e45af60015d5eb3000154ecf715032cf8276d0b88b43fbdf5665d56551d720cc21f1d14423c271724bc4b6f292d3ba35f4e28e846c95dab130551aa453f883be3be11d4080636221cbd246d96d20a8b4134be47333ff585315f96167e56a1a75cf5d9229085a12597327037d69797707083db55fc2515ccb9c2a1ab1e0fff15782c032405fbbfcc386bf4557ff22f0d9668c98b79c839700cd5fffa8be049220004a6f27f64a01f7dcd5d600011133306e43043c89d7eea6635fd8246813f1981dd20a6c08ebab40915b2dcf8f1dabbae14652fbff9f84de33fb23da75913877c9b26f3abb17de7a348a59d8f3a590da15f04318224063a9af84d5faa97ee315ef463d9384c5270eb0ee032866a36932f1b87d86ef5a8e900e1a25a7a30de4c79318c0aeb53263010ac0bb8375ef6f9a304e87476f300a01943a80d430df1c8b0e484c4a5989756802c5ac798ef97740cb34588d94f63e2fe0ae4cdb6982a25a943a13bee54ade269784b062cae58e2c2b7cedacd68d81a0a0ca51cfdce605812052049df5d1135235f427683cb925946efbcd95b6fbee4a119af7158642ebc6d5a628d871b068cca71e3dfa67177a5130d8c841a562b1a679de8e26b81797f74f08f3fbb4aa3bb9535d0d29b031bd57cc882cf4b1aa51182f037c5e97be444f00d20a8ad5a281a4521c943f4df37fe175f4f97a52866c448937b0df92af02ac1056ce23ba30d1bfc7ebb938ecb71edf98aebc91aaffeec8a1ba350c884be25e754c29ee14740b79b324f4848320d72a456a6adbeb9a5406ecaec22ab1d7af2110a7a8f5d43fa05c9da3fcc5a7e8378ce568e107375793b009d444bd54b92e4a5176960fabb6cefb04628067fefe92229263941f63265c0ec051175c051a8e1abd47ac413a2e9449264cec2d23e06c66363c288b1c46931c1cfe00b743ce9d36b46f5405f2916375b925fd928988f745fc482b3d02b1c8ee156b61087331c430ea33cf4516756cc6d8b2ee2b8fc7f102a1c834f86d63250065e350d1b98f12b930e3961e79dd0839496317d31e18ebcf80b1962a0633129636428c69e6fba7a01a443b2d2ed85af06e22fd8e6c5529d1bcf08eb07cd2be1495a0e160d9cab1c9bf45f78bb94e017c42a7e3fe901a2c080a8dd25387de97e5c7633ea010caddeee2cd35339460bb5010f728acbdb19edb2c0d10dac92faba83df3e0ba4f9afc107ee70dc65390e5c29085adcaea3eed4e6d4992453ab62c657e6aa8874c95bd4606dad364e0b78d22edfb9a5b642158c16d27de5cbc4a028acf4976bc08d4a93b5047e8647f09df7c97ff1bce82b3d18492710f7f136bc68a3e5b125610313ce20cd1d3dd1d2083175707da1526be83b488030437ec7f321d23b7adb06f227ba0d13746c5d070fc50f332eae4f06e9622d2bfcc5bfc95983b09f1ae5f44432686cdecf82bdbd30947289cec80dcc870bbcc2c8fc956c2e80ea4b454bb6d610786b68b3b864e34d0b7022ed6a787fdcbaba32457a898a150da8fb1b2968ecac291edb9a2a5c0ec531204deb390e209e84ad72da33f2f2e924bc1cade1c768ebc33459c0161cc404ee767736ea5bb13d7e87cfa6c2a463df1
def additional1 : ℕ := 0x8309fec9f1661b044e2433f872beb9e8e836408413545c44dcae1e68e70d3365cae83e38b249c5029d9250048801e233eafa3e5c8cf84918a35f097df4094b473ed75ea658f86ff2cf8157cadd861ca9a039af0c3d27942d91c4b31ff0f203f22e95dcb7df6fc2179e68e685775ae280ea68ae217f3b730af9eb98f1919d74f0676b371e1e328bd74c84b74a19fb45a4b287d452139584b17135564e47d3fef7bc92415a042cd4f484622f6a15e9590080108676044c17e330137b23004e8a512f369484fe9cbc60e59faeb4d72ff2f4aee9fa3853417569515a838c2cca4bec70a3ab7f7bce197f6e35572f9296d7f3fe930d3b4458e05777489161d8e6c2bde02f475485f65a984fd163e06d84bcd538aa415de68c92ff8b0ba509b489e4d0ba44553ed4100b1cf6fc85642ae981b271d8edc95cc0e8b1ce73aff8ca0c928e831ef6575509adb52e8d92d0b14e40847f58bfab7fae769a9dc3c408abda7a05cc0283096ec8ae96fc54a6f2dce91899b5cb7987baa36e2efa9b54d0c39ad7414ddfa8b72135063c4cd5cfe0c11653bb5f6c778766b3c86b494a5e3b9fd7c153bba3ddc8b54ea6e3335891ce47d5bbf93e47e259f6783d0579e7d7bb9b827fe0087a608de0177dcd6f0add2e962c7ed0ffccfe0a1f9057b464342400682c95ef3fb7fda3db06c165c5e95f2543f74bafa44b03119fde4be4745c9f9a2d74c00110138f58102b0aa9fa2dccd5991642042521e5ffba5ad91f434bb266791a4245adeb31b84220591bfc156f959363c9d236b6b6e9669fca227095d4a5dda7f0496500e1d8633ff77ed3cdd8129c5a38269ed39a01909904599a66b42b870a66370e72d287c5d652b03ad1adc192409ba243c1654ff80632dbfef89bce5ec2e76c46f8833ac474e9c6e3908796984ae2e213f4e185dff5c4f2315c6af7dc9d64c169cc5e63a872251cb70c17493685bf0c5da20db2832043bedb110c027a7025a6d9db73f867ada8a1aa1ef98b886cbffaa926b848aaa1a8490bc0bff46fceca7b1aaae7a23068a2f711eb453fec3527a636addf1f1df2be39a59602bf1000bd4668f31c204bbf5175421474b62394130af342135e0624016c7e086a9e76e2c68f8ca73fafe31f662e2c3a85162bec1d01cdbd2d330bae4081db161283480ab59174af619996e2a56fd96e3ac9ac9e83e5729c6fef7292dc4285d5194875815a9a59c31293e96128749bea529c918a56506ae90372a85ed8a27f31d44f8c1de965e35a3d692d75039239f1badec9179ea0c130ac95d57511959b30785a6ecb803d7df3f88427e15bc713309ccc1ad1e634ec9558232917f21f08f3feb59e504cbbd1c391bbc702ba0bc7b78bd753f4377b13704b4a151c289e96d0f8e757b3e5b9810bc7aaaeea7d995656861789688f96d557179a0e5dc05bb5dca283e6b7bd9ba7fe83026d1e1ee43e0cecfb8396234ade1ec884ab580e456d9b26e6d153f37867ff305a90503d6c32ed740df3e91c8ec8132e0f4dbb92c327ea2576c70064c9295eafc7c374c20805cdf011b24835c28f7599b7bffb83b4cc70a0282a03c9cf424dd1259bfd3b1976152ded30a1e80b06bfdd1472ad93af32505c6bfed849936b2caa1ca1599cfd62b1f4d750f7ad05eb3bfa59e5fcc3838706cba8d5282b381810bb906a1df9ce599d163fcea63c12d38026c3be2523e99595dbfbe397abcca3c2bcf6b6b086392db9aff9e558c287216bba54b273d82d4f
def additional2 : ℕ := 0x213120f09e2498e9bcbf78abbe6633706956a98ae1e52db3674a7f710b528f6332aac6630dd1e3974f06a65a8cfb6a264d284ac60a571645ba99720339c6a68345f79025d9ba67b57fea5357c97184e1233867d1bdfb844ffe938711ebc7e41322bb0fbef6db83f3b9d37aec634496287e0563cca5a49d3632413200e95af8fff58a6d48552dcbb87abeec0668b92db31195f85cb1476a49bbec5a0fbfe7818c2ff3d13a4e2aa6f2e98ff047a5501d1fb0f104b23bd6adbb4319f58e8e1cf7ca15e609fb348a700be506835ba5289beb92836e15aee3d464e5c5cf98beca28e15cced26f391d51318ddebc4df399e594039961ef9f37721096425fdd29be20d2ef54fd436ccc119a70a1e5009526df66d37f861e81cba0261586b25709a9154d1b42e9663d9bb83ec9893cd0da843f8b9828bef78fd8033df286aafa85cce9816188be39d6101ed46608af41cf6f0492d3b11c96039e63ac2510ffb3ddf5ac5cf8ff870b4f29934284f38e019caac260c889507f9ade1aa021c615916df6ac7a81c4e08260c383e9f8f6dae2e2f47fc81adf877bd03cb56027f4add9f139d37d199211925908b389356743b589a890e53947e590b09aaf9feea54717a6406a281f30a678ba86c0b787d58df73a51f49535f37de47e600e45d5942cb4c0beea6d4d901aa222c1697b23431b964deb132d591bae647a3278c250f34f20320b3ce290233f3d95bb9787f20f4f1eb974c5d2a8d00cf5cadfb745fe7543f60bef135a047e8540ea071523749f6d4a4185889ebe98a988ea2ff0fe171780ec23c8531ffe56af73366fe97a60f2c98d00d16742ea81e6ceb714078a570bc17506bd8cd29371fe2f4006f2d638814d70673aa1f44a1253c5bf648286549ad184c6f8226d099cd27805bd20bb30ca2db89be8f9a671de3d5162c09545f9016ef302c9df8ed0b0cab411335802940075a5d9ca67c62ab74c10228e8db078d28f5007520d48a8e82c1ba0e4adbd7b4ec3adc2404766b35f3f77aa6106890bf5e9629b0bd0527544efc1cedc691be82e2a204e1fd73f53832c0d4ffd757061a3994d9fe3838a7a7fb12a7470bb9b43312865529809dacbb98835dffc06e352473b3dcc91602a4dcb2e8c799bede5ee51fe77700bea95c92934e3d9b1187daa8930d39d3c72ce827ea006b6fdc3d4d27dfd3840a2a2b0fbf21813ea1087634261e907bccb6de2b1de26e653c423fb6250f708d006f579b08e1382b5d0dc070c8a23370a0da11843bb4072dbfb08a8c915f8e187d4c03f2701c7f629fd3c7df0106b9fdd9ba96f2410fcf41987c61af3a0890e4976273f1ed3a55a9fad028c4a23fa136e47728362a8a23711fa8c3af4f66f14c6aaf0811cc70d5ee7b5c1dc97f0b29d1374570b34f853c4f3421d1137573882090027875becc53ece2dc2d382dfbbfa7a48a81d146a072dc1dd9ed3b82f9b7f38b653e8c8be3305eeab03e0430c7eb8d267d81317079325855d8dac9dcd335025a75854d10de9fec0846837109347500866b5bf087e34fb863400ce5f2aecbb244de169c17b550827f356f0de02dbea30b00b2bf82ad25b8a7fd99705f2348b3a40a57e37cf2834884167e69ecb9d3f2e3bb94a9bd74b10ce462e87e825f852c4a2d9f8523c433e2f29514e3fb1e1952375c731afaf864894d4aff0eca1d34f3b27e3342c0ea8a46d4f58212132f27c02f317dee5f2d5ca9ba42a2c37dc989d91ccc47db93560949f24b38f4b63
def additional3 : ℕ := 0x51bfeccc263c7a3840aca5304617ffd97ae1b1fded1174fc0d0358f1c89825cdc1ed1033d1b2b7120d37a8b43ff080658855e741273b57915751bb36cebb4247fd7c391cdc918ee54a2149eaa8c9dbd6ce8cae986ac504f92f0cfd1a3528c69f6725faac3cf55a8e03777855ff178e3f13e0cde7c8a2e88f3a61513be877554e44b21c3945489ae78231a936195f4c823280e6e40f48c2e472767e87ab6033f805119e75ccd7fcf10750e899e84cb23e5451183a09dd93e2d1d7f4fe6baf4e95ce26f63c8166bcb8b9366b9f8e522238a1db8d013f704aa3128c73165587d0ea4df57797039bde23a074d2613bf51369dc4c743de02e4b3aed0c6cc6a2887fa8dadaf24e695f09210e44b93c7b3f68b0c3e858eb37e89e2dd14a0161d6dbd0f1ee1ad284820147fe1a374c5c62de46ba3a30c1c5cacbb3577e8aa211350e1c134f5b6a1a1696f7d048e5850df019dd6a21291e83f63931ba1e8509dd8fc75b11b673c02159e5b91322c54125c3bd0d7c13a698fd8afa4f1a20245a8a84edf9991c7d50bfd2c81d254d9e35ab3878db7d6c922bf777b7a4ad28f63476161b2a21eb913014e2dd75c2e9b38a54afd2fb80bd10764bec28e365074b4f02aa4693d8298c44278fc6fe329be0b27600837636fd8010413d585cc807051a6e1597515c3eddfe960198e947fb8152bba6915471f06390d77341f89aeffb078301a9d76c8484fd50f5469aaa2f950bc7fa5b1067620e80e7faa5f044416d517bb45b44faf4d44ae0d20ac9858f15dc5fd3b7afa4127eff83fe00330068bd868fa051f47ea5d8c2129e43444351f7fc35bbbd3456c5b35afa1237052def814c801c268881cc5978835a8cbd8dceb606875d9a65f92c1302eb110ab1ac2343f86b656a9126a641d6232620e54599820d4daae54f1bace2f8b8dd2a1e0de606e239fb8537358f94655ddcaa818838d3be053d0982a1c3a03949bde9d2c428e5ff3446303b6626b123c44a1134e04788e0c9718ce9fc4cbd18e456e3222e176a19d6a631d895856a8810466c09933989e362ea110731d939e9ab9398add3cc5dfd1be497a7c33ea6e28e38f07c114863a3cec732dba4248ae1bd7e7894a349b2b560803af9779f54e30b2a69246f1f8b0c738fa8afcb791000166f4c6ab960d49378e8b4cfac408ff6da79a0c634f06a01342635cf79a66cdbc2f0e28146a1f923577325956b01fb62a3169a1b33dcfb675f70feeecd6f8b7db1b7ac63404e0649dc27c6cd452d7caa45116256c3fc000e2c5bf7dbedddb2d97f3efab5fa4365592ade0d961c62096450abbe943053a54fe25d2ba301e56ff31372a99225699487eaa3a0b4a038f05b7c18e2b1feeb2fd8de1921c25e9a1c2a44b616927a49be2a3be19a49284435b520bd2010c0c3004aa09d2fbe4a3f0702db4e252fb43589a163d9b84112f6071e8e0ea38155269e70aa265380de94b351742eaf173c56dbafe287add29227914aabeb9498efa43cadd512b5089e089608e8e6e1d596db557215e728442f1cc8b29c0aaf3443289fa4d5a8495b60cd1b9bea3ece6b6b90b3dc67258a8b305337c878a1973b943a7f3af22595e7d694cde427bf749c116c9b53e472b290e813d9a001766535e088c5ce3e9307f65ac391628b5f659898cf7c24f3960f9d4707fe12db0006a477f5edbb854d10d93bbb5a12829eac6df1301e79cb7a0670b0f583277ed6ebc0c6e5a28cf6cc86012ccdf4feff0ead93b5

def comp (v : ℕ) : Bool := or (let g := Nat.gcd v 16294579238595022365; and (Nat.blt 1 g) (Nat.blt g v)) (or (oldComp v) (or (let g := Nat.gcd v additional0; and (Nat.blt 1 g) (Nat.blt g v)) (or (let g := Nat.gcd v additional1; and (Nat.blt 1 g) (Nat.blt g v)) (or (let g := Nat.gcd v additional2; and (Nat.blt 1 g) (Nat.blt g v)) (or (let g := Nat.gcd v additional3; and (Nat.blt 1 g) (Nat.blt g v)) (false))))))

def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

def stepPow (n s p : ℕ) : ℕ := cond (Nat.ble (Nat.mul p s) n) (Nat.mul p s) p

def pow2Le (n : ℕ) : ℕ :=
  stepPow n 2 (stepPow n 4 (stepPow n 16 (stepPow n 256
    (stepPow n 65536 (stepPow n 4294967296 (stepPow n 18446744073709551616 1))))))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def dead (F : List ℕ) (v : ℕ) : Bool :=
  or (Nat.beq v 3) (or (memB v F) (comp v))

def insertOrd (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | a :: t =>
    cond (Nat.blt v a) (v :: a :: t)
      (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def gen (N : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    let t := Nat.mul pw w
    cond (and (Nat.blt N t) (Nat.blt t (Nat.mul 2 N)))
      (let v := Nat.sub t 1
       cond (dead F v) acc (insertOrd v acc))
      acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N F t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N F t w pw acc))
      (gen N F t w pw acc)

def genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 6561) 0)))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc))
      acc

def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y rules.closedSeed)

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def jumpFloor (S Pi : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S))) 1

def ledgerLeftA (S : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod S 2187) 0) 0
    (cond (Nat.beq (Nat.mod S 729) 0) 1
      (cond (Nat.beq (Nat.mod S 243) 0) 2
        (cond (Nat.beq (Nat.mod S 81) 0) 3
          (cond (Nat.beq (Nat.mod S 27) 0) 4
            (cond (Nat.beq (Nat.mod S 9) 0) 5
              (cond (Nat.beq (Nat.mod S 3) 0) 6 7))))))

def mersenneTail (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 7) (178405961588244985132285746181186892047843328, 123449163658691859464627136201369167223334125) (cond (Nat.ble N 31) (44601490397061246283071436545296723011960832, 41149721219563953154875712067123055741111375) (cond (Nat.ble N 127) (2787593149816327892691964784081045188247552, 2743314747970930210325047471141537049407425) (cond (Nat.ble N 8191) (43556142965880123323311949751266331066368, 43544678539221114449603928113357730942975) (cond (Nat.ble N 131071) (10633823966279326983230456482242756608, 10633621132898929047522326767608725505) (cond (Nat.ble N 524287) (162259276829213363391578010288128, 162258657708078569428890314604543) (cond (Nat.ble N 2147483647) (618970019642690137449562112, 618970019066229384072396801) (cond (Nat.ble N 2305843009213693951) (576460752303423488, 576460752303423487) ((Nat.succ N, Nat.sub N 3)))))))))

def advLim (N : ℕ) (F : List ℕ) (best : ℕ) : ℕ → ℕ → ℕ
  | 0, t => minN best (Nat.sub t 1)
  | Nat.succ k, t =>
    let v := Nat.sub t 1
    cond (Nat.ble best v) best
      (cond (or (Nat.blt v N) (or (memB v F) (comp v)))
        (advLim N F best k (Nat.mul 2 t)) v)

def dfsAsc (N : ℕ) (F : List ℕ) (kadv : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, best => best
  | e :: t, d, pw, best =>
    let nd := Nat.mul e.1 d
    cond (Nat.ble best (Nat.sub (Nat.mul 2 nd) 1)) best
      (let npw := cond (Nat.ble nd N) (stepP N nd e.2 pw) 2
       let b1 := advLim N F best kadv (Nat.mul npw nd)
       let b2 := dfsAsc N F kadv t nd npw b1
       dfsAsc N F kadv t d pw b2)

def minChildJ (N : ℕ) (F : List ℕ) (kadv : ℕ) (gtAsc : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | Nat.succ rem, w, pw, best =>
    cond (Nat.ble best (Nat.sub (Nat.mul 2 w) 1)) best
      (let b0 := advLim N F best kadv (Nat.mul pw w)
       let b1 := dfsAsc N F kadv gtAsc w pw b0
       let w3 := Nat.mul 3 w
       let pw3 := cond (Nat.ble w3 N) (stepP N w3 2 pw) 2
       minChildJ N F kadv gtAsc rem w3 pw3 b1)

def minChildRoot (N PN led kadv : ℕ) (F : List ℕ) (e : ℕ × ℕ) (gtAsc : List (ℕ × ℕ)) : ℕ :=
  let pw0 := cond (Nat.ble e.1 N) (stepP N e.1 e.2 (Nat.mul 2 PN)) 2
  let lim := Nat.sub (Nat.mul (Nat.mul 2 e.1) N) 1
  maxN N (minChildJ N F kadv gtAsc (Nat.succ led) e.1 pw0 lim)

def minP23J (N : ℕ) (F : List ℕ) (kadv : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | Nat.succ rem, w, pw, best =>
    let b1 := advLim N F best kadv (Nat.mul pw w)
    let w3 := Nat.mul 3 w
    let pw3 := cond (Nat.ble w3 N) (stepP N w3 2 pw) 2
    minP23J N F kadv rem w3 pw3 b1

def minP23 (N PN led kadv : ℕ) (F : List ℕ) : ℕ :=
  let pw0 := cond (Nat.ble 3 N) (stepP N 3 2 (Nat.mul 2 PN)) 2
  maxN N (minP23J N F kadv led 3 pw0 BIG)

def mulOpens (N PN led kadv : ℕ) (F : List ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, num, den =>
    cond (Nat.beq led 0)
      (Nat.blt num den)
      (let q := minP23 N PN led kadv F
       Nat.blt (Nat.mul num (Nat.pow (Nat.succ q) led))
         (Nat.mul den (Nat.pow (Nat.sub q 1) led)))
  | e :: t, prevAsc, num, den =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    mulOpens N PN led kadv F t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1))

def lowOkMode (mode : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi N PN : ℕ) : Bool :=
  cond (Nat.blt N 5) false
    (let led := ledgerLeftA S
     let kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
     match mersenneTail N with
     | (mt1, mt2) =>
       mulOpens N PN led kadv F OQ [] (Nat.mul (Nat.mul BASE_NUM S) mt1) (Nat.mul (Nat.mul BASE_DEN Pi) mt2))

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def isHole : List Hole → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _ => false
  | h :: t, Pi, N, S, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S)
        (and (eqL h.2.2.2.1 F) (eqP h.2.2.2.2 OQ)))))
      (isHole t Pi N S F OQ)

def search (holes : List Hole) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Option (List ℕ) → ℕ → Option ℕ
  | 0, _, _, _, _, _, _, _, _, _ => none
  | Nat.succ f, N, _, _, F, OQ, S, Pi, none, h =>
    cond (upOkA Pi S) (some h)
      (let N1 := maxN N (jumpFloor S Pi)
       let F1 := keepGe N1 F
       cond (isHole holes Pi N1 S F1 OQ) (some h)
         (cond (Nat.blt N1 18446744073709551616)
           (let PN1 := pow2Le N1
            cond (Nat.beq (Nat.mod h 2) 1)
              (cond (lowOkMode (Nat.mod (Nat.div h 2) 4) F1 OQ S Pi N1 PN1) (some (Nat.div h 8)) none)
              (let W1 := Nat.sub (Nat.mul 2 N1) 1
               let l := genZ N1 F1 OQ S 8 1 (Nat.mul 2 PN1) []
               search holes f N1 PN1 W1 F1 OQ S Pi (some l) (Nat.div h 2)))
           none))
  | Nat.succ f, _, _, W, F, OQ, S, Pi, some [], h =>
    search holes f W 1 W (keepGe W F) OQ S Pi none h
  | Nat.succ f, _, PN, W, F, OQ, S, Pi, some (y :: r), h =>
    let PNy := cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN
    cond (Nat.beq (Nat.mod h 2) 1)
      (cond (lowOkMode (Nat.mod (Nat.div h 2) 4) F OQ S Pi y PNy) (some (Nat.div h 8)) none)
      (match search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) with
       | none => none
       | some h2 => search holes f (Nat.succ y) PN W (keepGe (Nat.succ y) F) OQ S Pi (some r) h2)

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  cases hb : Nat.ble a b
  · rw [cond_false, max_eq_left (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, max_eq_right (Nat.le_of_ble_eq_true hb)]

theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases hb : Nat.ble a b
  · rw [cond_false, min_eq_right (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, min_eq_left (Nat.le_of_ble_eq_true hb)]

theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    have h0 : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
    rw [h0, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem keepO_sublist (y1 : ℕ) : ∀ t : List (ℕ × ℕ), (keepO y1 t).Sublist t
  | [] => List.Sublist.slnil
  | a :: t => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases Nat.beq (y1 % a.1) 0
    · exact List.Sublist.cons_cons a (keepO_sublist y1 t)
    · exact List.Sublist.cons a (keepO_sublist y1 t)

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    have h0 : keepGe N (a :: t) = cond (Nat.ble N a) (a :: keepGe N t) (keepGe N t) := rfl
    rw [h0]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)),
    isHole hs Pi N S F OQ = true → (Pi, N, S, F, OQ) ∈ hs
  | [], Pi, N, S, F, OQ, h => by
    have h0 : isHole [] Pi N S F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5) :: t, Pi, N, S, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5) :: t) Pi N S F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (eqL a4 F && eqP a5 OQ)))) ||
          isHole t Pi N S F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        eqL_eq _ _ h4, eqP_eq _ _ h5]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ h)

theorem stepPow_pow2 {n s p : ℕ} (hs : ∃ d, s = 2 ^ d) (hp : ∃ k, p = 2 ^ k) :
    ∃ k', stepPow n s p = 2 ^ k' := by
  obtain ⟨d, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := hp
  unfold stepPow
  cases Nat.ble (Nat.mul (2 ^ k) (2 ^ d)) n
  · exact ⟨k, rfl⟩
  · exact ⟨k + d, by rw [pow_add]; rfl⟩

theorem stepPow_le {n s p : ℕ} (hp : p ≤ n) : stepPow n s p ≤ n := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p s) n
  · exact hp
  · exact Nat.le_of_ble_eq_true hb

theorem stepPow_lt {n d p : ℕ} (hlt : n < p * 2 ^ (2 * d)) :
    n < stepPow n (2 ^ d) p * 2 ^ d := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p (2 ^ d)) n
  · exact ble_false.mp hb
  · have e : Nat.mul p (2 ^ d) * 2 ^ d = p * 2 ^ (2 * d) := by
      change p * 2 ^ d * 2 ^ d = p * 2 ^ (2 * d); rw [mul_assoc, ← pow_add, two_mul]
    rw [cond_true, e]; exact hlt

theorem pow2Le_pow2 (n : ℕ) : ∃ k, pow2Le n = 2 ^ k := by
  unfold pow2Le
  exact stepPow_pow2 ⟨1, by norm_num⟩ (stepPow_pow2 ⟨2, by norm_num⟩ (stepPow_pow2 ⟨4, by norm_num⟩
    (stepPow_pow2 ⟨8, by norm_num⟩ (stepPow_pow2 ⟨16, by norm_num⟩ (stepPow_pow2 ⟨32, by norm_num⟩
      (stepPow_pow2 ⟨64, by norm_num⟩ ⟨0, rfl⟩))))))

theorem pow2Le_le {n : ℕ} (hn : 1 ≤ n) : pow2Le n ≤ n := by
  unfold pow2Le
  exact stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le hn))))))

theorem pow2Le_lt {n : ℕ} (hn : n < 2 ^ 128) : n < 2 * pow2Le n := by
  unfold pow2Le
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have e8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have e4 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e1 : (2 : ℕ) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  have h1 := stepPow_lt (n := n) (d := 64) (p := 1) (by simpa using hn)
  have h2 := stepPow_lt (n := n) (d := 32) (p := _) h1
  have h3 := stepPow_lt (n := n) (d := 16) (p := _) h2
  have h4 := stepPow_lt (n := n) (d := 8) (p := _) h3
  have h5 := stepPow_lt (n := n) (d := 4) (p := _) h4
  have h6 := stepPow_lt (n := n) (d := 2) (p := _) h5
  have h7 := stepPow_lt (n := n) (d := 1) (p := _) h6
  rw [pow_one, mul_comm] at h7
  exact h7

theorem not_proper_gcd {p M : ℕ} (hp : p.Prime) :
    (and (Nat.blt 1 (Nat.gcd p M)) (Nat.blt (Nat.gcd p M) p)) = false := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p M) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl]; simp

theorem not_oldComp {p : ℕ} (hp : p.Prime) : oldComp p = false := by
  unfold oldComp
  dsimp only
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p ALL_PRIMES) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl, cond_false]
    cases Nat.blt 1 p
    · rfl
    · unfold compCol
      dsimp only
      simp only [not_proper_gcd hp, cond_false, cond_true]

theorem not_comp {p : ℕ} (hp : p.Prime) : comp p = false := by
  simp only [comp, not_oldComp hp, not_proper_gcd hp, Bool.false_or]

theorem mem_insertOrd (v : ℕ) : ∀ (l : List ℕ) (u : ℕ), u ∈ insertOrd v l ↔ u = v ∨ u ∈ l
  | [], u => by simp [insertOrd]
  | a :: t, u => by
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false, List.mem_cons, List.mem_cons, mem_insertOrd v t u]; tauto
      · have hva : v = a := Nat.eq_of_beq_eq_true heq
        subst hva; rw [cond_false, cond_true, List.mem_cons]; tauto
    · rw [cond_true, List.mem_cons]

theorem pairwise_insertOrd (v : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (insertOrd v l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false]
        have hav : a < v := by
          have h1 := blt_false.mp hlt
          have h2 := beq_false_iff.mp heq
          omega
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, pairwise_insertOrd v t ht⟩
        rcases (mem_insertOrd v t u).mp hu with rfl | hu
        · exact hav
        · exact ha u hu
      · rw [cond_false, cond_true]; exact h
    · rw [cond_true]
      have hva : v < a := Nat.blt_eq.mp hlt
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_, h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hva
      · exact lt_trans hva (ha u hu)

-- Section 3. Setting and invariants.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ rules.closedSeed ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_desc : OQ.Pairwise (fun a b => b.1 < a.1)
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X

structure Inv (P : Finset ℕ) (X : List ℕ) (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset ℕ) (X : List ℕ) (N PN W : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  hNW : N ≤ W
  hPN : ∃ k, PN = 2 ^ k
  hPN_l : ∀ v ∈ l, PN ≤ v ∧ v < 4 * PN
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cov : ∀ p ∈ P, p < W → p ∈ X ∨ p ∈ l
  fge : ∀ x ∈ X, N ≤ x → x ∈ F
  lnotX : ∀ v ∈ l, v ∉ X
  lb : ∀ v ∈ l, N ≤ v ∧ v < W
  lsort : l.Pairwise (· < ·)

-- Section 4. Elementary lemmas on primes, opens, and the 3-adic ledger.

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ rules.closedSeed := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  unfold ledgerLeftA
  by_contra hlt
  apply h
  have hstep : ∀ k t : ℕ, k ≤ c → 3 ^ t ∣ S → k + t = 8 → 3 ^ 8 ∣ 3 ^ c * S := fun k t hkc hts hkt => by
    have h1 : 3 ^ (k + t) ∣ 3 ^ k * S := by rw [pow_add]; exact Nat.mul_dvd_mul_left _ hts
    rw [hkt] at h1
    exact h1.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hkc) S)
  cases h0 : Nat.beq (Nat.mod S 2187) 0
  · rw [h0, cond_false] at hlt
    cases h1 : Nat.beq (Nat.mod S 729) 0
    · rw [h1, cond_false] at hlt
      cases h2 : Nat.beq (Nat.mod S 243) 0
      · rw [h2, cond_false] at hlt
        cases h3 : Nat.beq (Nat.mod S 81) 0
        · rw [h3, cond_false] at hlt
          cases h4 : Nat.beq (Nat.mod S 27) 0
          · rw [h4, cond_false] at hlt
            cases h5 : Nat.beq (Nat.mod S 9) 0
            · rw [h5, cond_false] at hlt
              cases h6 : Nat.beq (Nat.mod S 3) 0
              · rw [h6, cond_false] at hlt
                exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S
              · rw [h6, cond_true] at hlt
                exact hstep 7 1 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h6)) rfl
            · rw [h5, cond_true] at hlt
              exact hstep 6 2 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h5)) rfl
          · rw [h4, cond_true] at hlt
            exact hstep 5 3 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h4)) rfl
        · rw [h3, cond_true] at hlt
          exact hstep 4 4 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)) rfl
      · rw [h2, cond_true] at hlt
        exact hstep 3 5 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)) rfl
    · rw [h1, cond_true] at hlt
      exact hstep 2 6 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1)) rfl
  · rw [h0, cond_true] at hlt
    exact hstep 1 7 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)) rfl

-- Section 5. Candidate generation soundness.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N F t w pw acc
  | [], w, pw, acc, v, h => by
    unfold gen; dsimp only
    cases (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact h
    · cases dead F (Nat.sub (Nat.mul pw w) 1)
      · exact (mem_insertOrd _ _ _).mpr (Or.inr h)
      · exact h
  | e :: t, w, pw, acc, v, h => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact acc_sub_gen N F t w pw acc v h
    · exact acc_sub_gen N F t _ _ _ v (acc_sub_gen N F t w pw acc v h)

theorem gen_props (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (gen N F t w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ gen N F t w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | [], w, pw, acc, hs, hb => by
    unfold gen; dsimp only
    cases hwin : (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact ⟨hs, hb⟩
    · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hwin
      change N < pw * w ∧ pw * w < 2 * N at hwin
      cases hd : dead F (Nat.sub (Nat.mul pw w) 1)
      · refine ⟨pairwise_insertOrd _ acc hs, fun v hv => ?_⟩
        rcases (mem_insertOrd _ acc v).mp hv with rfl | hv
        · exact ⟨by change N ≤ pw * w - 1; omega, by change pw * w - 1 < 2 * N - 1; omega, hd⟩
        · exact hb v hv
      · exact ⟨hs, hb⟩
  | e :: t, w, pw, acc, hs, hb => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact gen_props N F t w pw acc hs hb
    · have h1 := gen_props N F t w pw acc hs hb
      exact gen_props N F t _ _ _ h1.1 h1.2

theorem mem_gen (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ gen N F t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hdead => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    unfold gen; dsimp only
    change T - 1 ∈ cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
      (cond (dead F (pw * w - 1)) acc (insertOrd (pw * w - 1) acc)) acc
    rw [hEq, hg, cond_true, hdead, cond_false]
    exact (mem_insertOrd _ _ _).mpr (Or.inl rfl)
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hdead => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    unfold gen
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (Nat.mul e.1 w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N F t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hdead
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N F t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hdead
      cases hg : Nat.ble (Nat.mul e.1 w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N F t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) :
    ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ), v ∈ acc → v ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0))
    · exact h
    · exact acc_sub_genZ N F OQ S k _ _ _ v (acc_sub_gen N F OQ w pw acc v h)

theorem genZ_props (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) :
    ∀ (k w pw : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (genZ N F OQ S k w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ genZ N F OQ S k w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | 0, _, _, _, hs, hb => ⟨hs, hb⟩
  | k + 1, w, pw, acc, hs, hb => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0))
    · exact ⟨hs, hb⟩
    · have h1 := gen_props N F OQ w pw acc hs hb
      exact genZ_props N F OQ S k _ _ _ h1.1 h1.2

theorem mem_genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hdead => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := ((Nat.le_mul_of_pos_left w hzj).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      have h6561 : (6561 : ℕ) = 3 ^ 8 := by norm_num
      rw [h6561] at h0
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    unfold genZ
    change T - 1 ∈ cond (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc)) acc
    rw [hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N F OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hdead
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N :=
        ((Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N F OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hdead
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpW : p < 2 * N - 1) (hpX : p ∉ X) :
    p ∈ genZ N F OQ S 8 1 (2 * pow2Le N) [] := by
  have b := i.base
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨k2, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ k2 * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := i.cl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ k2 * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ k2 := by
    by_contra hi
    have hi0 : k2 = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ k2 * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ k2 * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hdead : dead F p = false := by
    unfold dead
    simp only [Bool.or_eq_false_iff, beq_false_iff]
    refine ⟨fun e => C.hz (e ▸ hp), ?_, not_comp hpp⟩
    by_contra hm
    rw [Bool.not_eq_false, memB_iff] at hm
    exact hpX (b.fX p hm)
  obtain ⟨kp, hkp⟩ := pow2Le_pow2 N
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  have hmem := mem_genZ N F OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * pow2Le N) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by omega) (by omega)
    j d hjL hdD hwN hled (p + 1) k2 hpw (by omega) (by omega) (by rwa [Nat.add_sub_cancel])
  rwa [Nat.add_sub_cancel] at hmem

-- Section 6. Upper bound, jump floor, Mersenne tail, minChildRoot bounds, and `low_kill`.

theorem up_kill_list {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hchk : upOkA X.prod (succProd X) = true) : False := by
  unfold upOkA at hchk
  rw [Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X F OQ S Pi) (hchk : upOkA Pi S = true) : False :=
  up_kill_list C b.xP b.nd (b.hS ▸ b.hPi ▸ hchk)

theorem jump_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hup : upOkA Pi S = false) :
    Inv P X (maxN N (jumpFloor S Pi)) (keepGe (maxN N (jumpFloor S Pi)) F) OQ S Pi := by
  have b := i.base
  rw [maxN_eq]
  have hlt : 2188 * S < 4374 * Pi := by
    unfold upOkA at hup
    exact ble_false.mp hup
  have hge : N ≤ max N (jumpFloor S Pi) := le_max_left _ _
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    le_trans i.hN hge, fun e he => lt_of_lt_of_le (i.oq_lt e he) hge,
    fun p hp hpM => ?_, fun x hx hxM => (mem_keepGe _ F x).mpr ⟨i.fge x hx (le_trans hge hxM), hxM⟩⟩
  by_cases hpN : p < N
  · exact i.cl p hp hpN
  · by_contra hpX
    have hpJ : p < jumpFloor S Pi := by omega
    unfold jumpFloor at hpJ
    have hple : p ≤ 2188 * S / (4374 * Pi - 2188 * S) := by
      change p < 2188 * S / (4374 * Pi - 2188 * S) + 1 at hpJ; omega
    have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 4374 * Pi - 2188 * S)).mp hple
    have hup' : upOkA (p :: X).prod (succProd (p :: X)) = true := by
      rw [List.prod_cons, succProd_cons, ← b.hPi, ← b.hS]
      unfold upOkA
      apply Nat.ble_eq_true_of_le
      change 4374 * (p * Pi) ≤ 2188 * ((p + 1) * S)
      have h1 : 4374 * (p * Pi) = p * (4374 * Pi - 2188 * S) + p * (2188 * S) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]; ring
      have h2 : 2188 * ((p + 1) * S) = 2188 * S + p * (2188 * S) := by ring
      omega
    exact up_kill_list C (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hp) (b.xP x))
      (List.nodup_cons.mpr ⟨hpX, b.nd⟩) hup'

-- Mersenne prime classification below 2^61 - 1

def mFacs : List ℕ := [1, 1, 1, 1, 3, 1, 3, 1, 3, 7, 3, 23, 3, 1, 3, 7, 3, 1, 3, 1, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 1, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3, 179951, 3]

theorem mFacs_ok : ∀ i : Fin 61,
    i.1 ∈ ([0, 1, 2, 3, 5, 7, 13, 17, 19, 31] : List ℕ) ∨
      (let d := mFacs.getD i.1 1
       1 < d ∧ d < 2 ^ i.1 - 1 ∧ (2 ^ i.1 - 1) % d = 0) := by
  decide +kernel

theorem mersenne_lt_61 {q k : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hk : q + 1 = 2 ^ k)
    (hlt : q < 2 ^ 61 - 1) :
    q ∈ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
  have hk61 : k < 61 := by
    by_contra hge
    have : 2 ^ 61 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    omega
  rcases mFacs_ok ⟨k, hk61⟩ with hmem | ⟨hd1, hdlt, hdmod⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; have hqeq : q = 7 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 31 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 127 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 8191 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 131071 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 524287 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 2147483647 := by omega
      subst hqeq; decide
  · have hqeq : q = 2 ^ k - 1 := by omega
    rw [← hqeq] at hdlt hdmod
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h1 <;> omega

theorem prod_le_of_subset_one {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := by
    refine Finset.prod_induction f (fun x => (1 : ℚ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  have h0 : (0 : ℚ) ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  simpa using mul_le_mul_of_nonneg_right h1 h0

theorem mersenneTail_spec {N : ℕ} (hN5 : 5 ≤ N) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ N ≤ q ∧ ∃ k, q + 1 = 2 ^ k) :
    0 < (mersenneTail N).2 ∧
      ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ) := by
  classical
  set M61 : ℕ := 2305843009213693951
  have hM61eq : M61 = 2 ^ 61 - 1 := by norm_num
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q < M61)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB1 : ∀ q : ℕ, 2 ≤ q → (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
    rw [le_div_iff₀ (by linarith)]; linarith
  have hB0 : ∀ q ∈ T, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    le_trans zero_le_one (hB1 q (hT q hq).1.two_le)
  have hbig : ∏ q ∈ T.filter (fun q => ¬ q < M61), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max N M61 : ℕ) : ℚ) + 1) / (((max N M61 : ℕ) : ℚ) - 3) := by
    refine tail_bound _ (T.filter (fun q => ¬ q < M61)) (max N M61) rfl (by omega)
      (fun q hq => by
        obtain ⟨hqT, hge⟩ := Finset.mem_filter.mp hq
        have := (hT q hqT).2.1
        omega)
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := (hT q (Finset.mem_filter.mp hq).1).2.2
    obtain ⟨k', hk'⟩ := (hT q' (Finset.mem_filter.mp hq').1).2.2
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hsmall_mem : ∀ q ∈ T.filter (fun q => q < M61),
      N ≤ q ∧ q ∈ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqT, hqlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqN, k, hk⟩ := hT q hqT
    exact ⟨hqN, mersenne_lt_61 hqp (by omega) hk (hM61eq ▸ hqlt)⟩
  have hbig0 : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ q < M61), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => hB0 q (Finset.mem_filter.mp hq).1
  unfold mersenneTail
  by_cases h1 : N ≤ 7
  · rw [Nat.ble_eq_true_of_le h1, cond_true]
    refine ⟨by norm_num, ?_⟩
    have hsub : T.filter (fun q => q < M61) ⊆ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) :=
      fun q hq => (hsmall_mem q hq).2
    have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
    have hmax : max N M61 = M61 := max_eq_right (by omega)
    rw [hmax] at hbig; rw [← hsplit]
    exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
  · rw [ble_false.mpr (not_le.mp h1), cond_false]
    by_cases h2 : N ≤ 31
    · rw [Nat.ble_eq_true_of_le h2, cond_true]
      refine ⟨by norm_num, ?_⟩
      have hsub : T.filter (fun q => q < M61) ⊆ ({31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
        intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
      have hmax : max N M61 = M61 := max_eq_right (by omega)
      rw [hmax] at hbig; rw [← hsplit]
      exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
    · rw [ble_false.mpr (not_le.mp h2), cond_false]
      by_cases h3 : N ≤ 127
      · rw [Nat.ble_eq_true_of_le h3, cond_true]
        refine ⟨by norm_num, ?_⟩
        have hsub : T.filter (fun q => q < M61) ⊆ ({127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
          intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega))
        have hmax : max N M61 = M61 := max_eq_right (by omega)
        rw [hmax] at hbig; rw [← hsplit]
        exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
      · rw [ble_false.mpr (not_le.mp h3), cond_false]
        by_cases h4 : N ≤ 8191
        · rw [Nat.ble_eq_true_of_le h4, cond_true]
          refine ⟨by norm_num, ?_⟩
          have hsub : T.filter (fun q => q < M61) ⊆ ({8191, 131071, 524287, 2147483647} : Finset ℕ) := by
            intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega))
          have hmax : max N M61 = M61 := max_eq_right (by omega)
          rw [hmax] at hbig; rw [← hsplit]
          exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
        · rw [ble_false.mpr (not_le.mp h4), cond_false]
          by_cases h5 : N ≤ 131071
          · rw [Nat.ble_eq_true_of_le h5, cond_true]
            refine ⟨by norm_num, ?_⟩
            have hsub : T.filter (fun q => q < M61) ⊆ ({131071, 524287, 2147483647} : Finset ℕ) := by
              intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> omega))
            have hmax : max N M61 = M61 := max_eq_right (by omega)
            rw [hmax] at hbig; rw [← hsplit]
            exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
          · rw [ble_false.mpr (not_le.mp h5), cond_false]
            by_cases h6 : N ≤ 524287
            · rw [Nat.ble_eq_true_of_le h6, cond_true]
              refine ⟨by norm_num, ?_⟩
              have hsub : T.filter (fun q => q < M61) ⊆ ({524287, 2147483647} : Finset ℕ) := by
                intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
                rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega))
              have hmax : max N M61 = M61 := max_eq_right (by omega)
              rw [hmax] at hbig; rw [← hsplit]
              exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
            · rw [ble_false.mpr (not_le.mp h6), cond_false]
              by_cases h7 : N ≤ 2147483647
              · rw [Nat.ble_eq_true_of_le h7, cond_true]
                refine ⟨by norm_num, ?_⟩
                have hsub : T.filter (fun q => q < M61) ⊆ ({2147483647} : Finset ℕ) := by
                  intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
                  rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
                  simp only [Finset.mem_singleton] at hx; subst hx; omega))
                have hmax : max N M61 = M61 := max_eq_right (by omega)
                rw [hmax] at hbig; rw [← hsplit]
                exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
                  simp only [Finset.mem_singleton] at hx; subst hx; omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
              · rw [ble_false.mpr (not_le.mp h7), cond_false]
                by_cases h8 : N ≤ 2305843009213693951
                · rw [Nat.ble_eq_true_of_le h8, cond_true]
                  refine ⟨by norm_num, ?_⟩
                  have hempty : T.filter (fun q => q < M61) = ∅ := by
                    ext q; simp only [Finset.notMem_empty, iff_false]
                    intro hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
                    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                  have hmax : max N M61 = M61 := max_eq_right (by omega)
                  rw [hmax] at hbig
                  rw [← hsplit, hempty, Finset.prod_empty, one_mul]
                  exact hbig.trans (by norm_num [M61])
                · rw [ble_false.mpr (not_le.mp h8), cond_false]
                  refine ⟨by change 0 < N - 3; omega, ?_⟩
                  have hempty : T.filter (fun q => q < M61) = ∅ := by
                    ext q; simp only [Finset.notMem_empty, iff_false]
                    intro hq; have h1 := (Finset.mem_filter.mp hq).2
                    have h2 := (hT q (Finset.mem_filter.mp hq).1).2.1
                    omega
                  have hmax : max N M61 = N := max_eq_left (by omega)
                  rw [hmax] at hbig
                  rw [← hsplit, hempty, Finset.prod_empty, one_mul]
                  have he1 : ((Nat.succ N : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
                  have he2 : ((Nat.sub N 3 : ℕ) : ℚ) = (N : ℚ) - 3 := by
                    change (((N - 3 : ℕ) : ℚ)) = (N : ℚ) - 3
                    rw [Nat.cast_sub (by omega)]; norm_num
                  rw [he1, he2]; exact hbig

-- Subset-product least-child lower bounds for R_A and R_B

def PwOk (N d pw : ℕ) : Prop :=
  (∃ a, pw = 2 ^ a) ∧ (d ≤ N → N < pw * d ∧ pw * d ≤ 2 * N) ∧ (N < d → pw = 2)

theorem pwOk_step {N d pw c pc k : ℕ} (hpw : PwOk N d pw) (hc1 : 1 ≤ c)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) :
    PwOk N (c * d) (cond (Nat.ble (Nat.mul c d) N) (stepP N (Nat.mul c d) pc pw) 2) := by
  cases hb : Nat.ble (Nat.mul c d) N
  · rw [cond_false]
    have hgt : N < c * d := ble_false.mp hb
    exact ⟨⟨1, by norm_num⟩, fun hle => absurd hle (not_le.mpr hgt), fun _ => rfl⟩
  · rw [cond_true]
    have hle : c * d ≤ N := Nat.le_of_ble_eq_true hb
    have hdN : d ≤ N := le_trans (Nat.le_mul_of_pos_left d hc1) hle
    obtain ⟨h1, h2⟩ := hpw.2.1 hdN
    obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw.1 h1 h2 hk hk1 hk2 hle
    exact ⟨hpw', fun _ => ⟨h1', h2'⟩, fun hgt => absurd hle (not_le.mpr hgt)⟩

theorem pwOk_one {N PN k : ℕ} (hPN : PN = 2 ^ k) (h1 : PN ≤ N) (h2 : N < 2 * PN) :
    PwOk N 1 (Nat.mul 2 PN) := by
  refine ⟨⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring⟩,
    fun _ => ⟨by change N < 2 * PN * 1; omega, by change 2 * PN * 1 ≤ 2 * N; omega⟩,
    fun hgt => by omega⟩

theorem pwOk_to_pow {N d pw q i : ℕ} (hpw : PwOk N d pw) (hi : 1 ≤ i) (hNq : N ≤ q)
    (hq1 : q + 1 = 2 ^ i * d) : ∃ a, pw = 2 ^ a ∧ a ≤ i := by
  by_cases hdN : d ≤ N
  · obtain ⟨a, ha⟩ := hpw.1
    obtain ⟨h1, h2⟩ := hpw.2.1 hdN
    rw [ha] at h1 h2
    refine ⟨a, ha, ?_⟩
    by_contra hgt
    have hia : i + 1 ≤ a := by omega
    have hpow := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num : 0 < 2) hia)
    have e : 2 ^ (i + 1) * d = 2 * (2 ^ i * d) := by rw [pow_succ]; ring
    rw [e] at hpow
    omega
  · have hp2 : pw = 2 := hpw.2.2 (not_le.mp hdN)
    exact ⟨1, by rw [hp2]; norm_num, hi⟩

theorem advLim_le_best (N : ℕ) (F : List ℕ) (best : ℕ) : ∀ (k t : ℕ), advLim N F best k t ≤ best
  | 0, t => by unfold advLim; rw [minN_eq]; exact min_le_left _ _
  | k + 1, t => by
    unfold advLim; dsimp only
    cases hb : Nat.ble best (Nat.sub t 1)
    · rw [cond_false]
      cases (Nat.blt (Nat.sub t 1) N || (memB (Nat.sub t 1) F || comp (Nat.sub t 1)))
      · rw [cond_false]; exact le_of_lt (ble_false.mp hb)
      · rw [cond_true]; exact advLim_le_best N F best k _
    · rw [cond_true]

theorem advLim_le {N q w : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (best : ℕ) :
    ∀ (k a i : ℕ), q + 1 = 2 ^ i * w → a ≤ i → advLim N F best k (2 ^ a * w) ≤ q
  | 0, a, i, hq1, hai => by
    unfold advLim; rw [minN_eq]
    have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) hai)
    exact le_trans (min_le_right _ _) (by change 2 ^ a * w - 1 ≤ q; omega)
  | k + 1, a, i, hq1, hai => by
    have hle : 2 ^ a * w ≤ q + 1 := hq1 ▸ Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) hai)
    unfold advLim; dsimp only
    cases hlim : Nat.ble best (Nat.sub (2 ^ a * w) 1)
    · rw [cond_false]
      cases hskip : (Nat.blt (Nat.sub (2 ^ a * w) 1) N || (memB (Nat.sub (2 ^ a * w) 1) F || comp (Nat.sub (2 ^ a * w) 1)))
      · rw [cond_false]; change 2 ^ a * w - 1 ≤ q; omega
      · rw [cond_true]
        have hne : Nat.sub (2 ^ a * w) 1 ≠ q := by
          intro heq
          have hmF : memB q F = false := by
            cases hmb : memB q F
            · rfl
            · exact absurd ((memB_iff q F).mp hmb) hqF
          rw [heq, blt_false.mpr hNq, hmF, not_comp hq] at hskip
          simp at hskip
        have hlt : a < i := by
          by_contra hge
          have hai' : a = i := by omega
          subst hai'
          exact hne (by change 2 ^ a * w - 1 = q; omega)
        have he : Nat.mul 2 (2 ^ a * w) = 2 ^ (a + 1) * w := by
          change 2 * (2 ^ a * w) = 2 ^ (a + 1) * w; rw [pow_succ]; ring
        rw [he]
        exact advLim_le hq hNq hqF best k (a + 1) i hq1 (by omega)
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (2 ^ a * w) 1 := Nat.le_of_ble_eq_true hlim
      have h2 : Nat.sub (2 ^ a * w) 1 ≤ q := by change 2 ^ a * w - 1 ≤ q; omega
      exact le_trans h1 h2

theorem dfsAsc_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) :
    ∀ (gtAsc : List (ℕ × ℕ)) (d pw best : ℕ), dfsAsc N F kadv gtAsc d pw best ≤ best
  | [], _, _, best => le_rfl
  | e :: t, d, pw, best => by
    unfold dfsAsc; dsimp only
    cases Nat.ble best (Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1)
    · rw [cond_false]
      exact le_trans (dfsAsc_le_best N F kadv t d pw _)
        (le_trans (dfsAsc_le_best N F kadv t (Nat.mul e.1 d) _ _) (advLim_le_best N F best kadv _))
    · rw [cond_true]

theorem dfsAsc_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (kadv : ℕ) :
    ∀ (gtAsc : List (ℕ × ℕ)),
      gtAsc.Pairwise (fun a b => a.1 < b.1) →
      (∀ e ∈ gtAsc, 1 ≤ e.1 ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
      ∀ (d pw best i r : ℕ),
        PwOk N d pw → 1 ≤ i → r ≠ 1 →
        (∀ p : ℕ, p.Prime → ¬ p * p ∣ r) →
        (∀ p : ℕ, p.Prime → p ∣ r → p ∈ gtAsc.map Prod.fst) →
        q + 1 = 2 ^ i * (d * r) →
        dfsAsc N F kadv gtAsc d pw best ≤ q
  | [], _, _, _, _, _, _, r, _, _, hr1, _, hmem, _ => by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
    exact absurd (hmem p hp hpr) (by simp)
  | e :: t, hpw_asc, hgt, d, pw, best, i, r, hpw_d, hi, hr1, hsq, hmem, hq1 => by
    obtain ⟨he_lt, ht_asc⟩ := List.pairwise_cons.mp hpw_asc
    have he := hgt e List.mem_cons_self
    have ht : ∀ x ∈ t, 1 ≤ x.1 ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [mul_zero, mul_zero] at hq1; omega
      · exact h0
    have he_le_r : e.1 ≤ r := by
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      have hpm := hmem p hp hpr
      rw [List.map_cons, List.mem_cons] at hpm
      have hep : e.1 ≤ p := by
        rcases hpm with rfl | hpt
        · exact le_rfl
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hpt
          exact le_of_lt (he_lt u hu)
      exact le_trans hep (Nat.le_of_dvd hr0 hpr)
    have h2nd : 2 * (e.1 * d) ≤ q + 1 := by
      rw [hq1]
      have h2i : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; simpa using this
      have h1 : e.1 * d ≤ d * r := by rw [mul_comm e.1 d]; exact Nat.mul_le_mul_left d he_le_r
      exact Nat.mul_le_mul h2i h1
    unfold dfsAsc; dsimp only
    cases hb : Nat.ble best (Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1)
    · rw [cond_false]
      obtain ⟨ke, hke, hke1, hke2⟩ := he.2
      have hpw_nd : PwOk N (e.1 * d) (cond (Nat.ble (Nat.mul e.1 d) N) (stepP N (Nat.mul e.1 d) e.2 pw) 2) :=
        pwOk_step hpw_d he.1 hke hke1 hke2
      set npw := cond (Nat.ble (Nat.mul e.1 d) N) (stepP N (Nat.mul e.1 d) e.2 pw) 2
      set b1 := advLim N F best kadv (Nat.mul npw (Nat.mul e.1 d))
      set b2 := dfsAsc N F kadv t (Nat.mul e.1 d) npw b1
      have hres_le_b2 : dfsAsc N F kadv t d pw b2 ≤ b2 := dfsAsc_le_best N F kadv t d pw b2
      have hb2_le_b1 : b2 ≤ b1 := dfsAsc_le_best N F kadv t (Nat.mul e.1 d) npw b1
      by_cases her : e.1 ∣ r
      · obtain ⟨r', rfl⟩ := her
        rcases eq_or_ne r' 1 with rfl | hr'1
        · rw [mul_one] at hq1
          have hq1' : q + 1 = 2 ^ i * (e.1 * d) := by rw [hq1]; ring
          obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_nd hi hNq hq1'
          have hb1_le : b1 ≤ q := by
            change advLim N F best kadv (npw * (e.1 * d)) ≤ q
            rw [ha]
            exact advLim_le hq hNq hqF best kadv a i hq1' hai
          exact le_trans hres_le_b2 (le_trans hb2_le_b1 hb1_le)
        · have hq1' : q + 1 = 2 ^ i * ((e.1 * d) * r') := by rw [hq1]; ring
          have hsq' : ∀ p : ℕ, p.Prime → ¬ p * p ∣ r' := fun p hp hpp =>
            hsq p hp (Dvd.dvd.mul_left hpp e.1)
          have hmem' : ∀ p : ℕ, p.Prime → p ∣ r' → p ∈ t.map Prod.fst := fun p hp hpr' => by
            have hpm := hmem p hp (Dvd.dvd.mul_left hpr' e.1)
            rw [List.map_cons, List.mem_cons] at hpm
            rcases hpm with rfl | hpt
            · exact absurd (Nat.mul_dvd_mul_left e.1 hpr') (hsq e.1 hp)
            · exact hpt
          have hb2_le : b2 ≤ q :=
            dfsAsc_le hq hNq hqF kadv t ht_asc ht (e.1 * d) npw b1 i r' hpw_nd hi hr'1 hsq' hmem' hq1'
          exact le_trans hres_le_b2 hb2_le
      · have hmem' : ∀ p : ℕ, p.Prime → p ∣ r → p ∈ t.map Prod.fst := fun p hp hpr => by
          have hpm := hmem p hp hpr
          rw [List.map_cons, List.mem_cons] at hpm
          rcases hpm with rfl | hpt
          · exact absurd hpr her
          · exact hpt
        exact dfsAsc_le hq hNq hqF kadv t ht_asc ht d pw b2 i r hpw_d hi hr1 hsq hmem' hq1
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1 := Nat.le_of_ble_eq_true hb
      change best ≤ 2 * (e.1 * d) - 1 at h1
      omega

theorem minChildJ_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) (gtAsc : List (ℕ × ℕ)) :
    ∀ (rem w pw best : ℕ), minChildJ N F kadv gtAsc rem w pw best ≤ best
  | 0, _, _, best => le_rfl
  | rem + 1, w, pw, best => by
    unfold minChildJ; dsimp only
    cases Nat.ble best (Nat.sub (Nat.mul 2 w) 1)
    · rw [cond_false]
      exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _)
        (le_trans (dfsAsc_le_best N F kadv gtAsc w pw _) (advLim_le_best N F best kadv _))
    · rw [cond_true]

theorem minChildJ_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F)
    (kadv : ℕ) (gtAsc : List (ℕ × ℕ))
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt : ∀ e ∈ gtAsc, 1 ≤ e.1 ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (rem w pw best j i r : ℕ),
      PwOk N w pw → 1 ≤ i → j < rem →
      (∀ p : ℕ, p.Prime → ¬ p * p ∣ r) →
      (∀ p : ℕ, p.Prime → p ∣ r → p ∈ gtAsc.map Prod.fst) →
      q + 1 = 2 ^ i * (3 ^ j * w * r) →
      minChildJ N F kadv gtAsc rem w pw best ≤ q
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | rem + 1, w, pw, best, j, i, r, hpw_w, hi, hj, hsq, hmem, hq1 => by
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [mul_zero, mul_zero] at hq1; omega
      · exact h0
    have h2w : 2 * w ≤ q + 1 := by
      rw [hq1]
      have h2i : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; simpa using this
      have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
      have h1 : w ≤ 3 ^ j * w * r :=
        le_trans (Nat.le_mul_of_pos_left w h3j) (Nat.le_mul_of_pos_right _ hr0)
      exact Nat.mul_le_mul h2i h1
    unfold minChildJ; dsimp only
    cases hb : Nat.ble best (Nat.sub (Nat.mul 2 w) 1)
    · rw [cond_false]
      set b0 := advLim N F best kadv (Nat.mul pw w)
      set b1 := dfsAsc N F kadv gtAsc w pw b0
      have hpw3 : PwOk N (3 * w) (cond (Nat.ble (Nat.mul 3 w) N) (stepP N (Nat.mul 3 w) 2 pw) 2) :=
        pwOk_step hpw_w (by norm_num) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      rcases j with _ | j
      · rw [pow_zero, one_mul] at hq1
        rcases eq_or_ne r 1 with rfl | hr1
        · rw [mul_one] at hq1
          obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_w hi hNq hq1
          have hb0_le : b0 ≤ q := by
            change advLim N F best kadv (pw * w) ≤ q
            rw [ha]; exact advLim_le hq hNq hqF best kadv a i hq1 hai
          exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _)
            (le_trans (dfsAsc_le_best N F kadv gtAsc w pw b0) hb0_le)
        · have hb1_le : b1 ≤ q :=
            dfsAsc_le hq hNq hqF kadv gtAsc h_asc hgt w pw b0 i r hpw_w hi hr1 hsq hmem hq1
          exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _) hb1_le
      · have hq1' : q + 1 = 2 ^ i * (3 ^ j * (3 * w) * r) := by rw [hq1, pow_succ]; ring
        exact minChildJ_le hq hNq hqF kadv gtAsc h_asc hgt rem (3 * w) _ b1 j i r hpw3 hi (by omega) hsq hmem hq1'
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (Nat.mul 2 w) 1 := Nat.le_of_ble_eq_true hb
      change best ≤ 2 * w - 1 at h1
      omega

theorem minChildRoot_ge_N (N PN led kadv : ℕ) (F : List ℕ) (e : ℕ × ℕ) (gtAsc : List (ℕ × ℕ)) :
    N ≤ minChildRoot N PN led kadv F e gtAsc := by
  unfold minChildRoot; dsimp only; rw [maxN_eq]; exact le_max_left _ _

theorem minChildRoot_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi N PN k : ℕ} (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    {e : ℕ × ℕ} (heOQ : e ∈ OQ) {gtAsc : List (ℕ × ℕ)}
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt_sub : ∀ u ∈ gtAsc, u ∈ OQ)
    (hgt_all : ∀ u ∈ OQ, e.1 < u.1 → u ∈ gtAsc)
    {q : ℕ} (hq : q ∈ P) (hqX : q ∉ X) (hNq : N ≤ q)
    (hcq : e.1 ∣ q + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ q + 1 → e.1 ≤ c')
    (kadv : ℕ) :
    minChildRoot N PN (ledgerLeftA S) kadv F e gtAsc ≤ q := by
  have hcP : e.1 ∈ P := b.xP e.1 (b.oq e heOQ).1
  have hc : e.1.Prime := (C.hP e.1 hcP).1
  have hc2 : e.1 ≠ 2 := (C.hP e.1 hcP).2
  have hc3 : e.1 ≠ 3 := fun h => C.hz (h ▸ hcP)
  have hqp := (C.hP q hq).1
  have hq2 := (C.hP q hq).2
  have hqF : q ∉ F := fun hm => hqX (b.fX q hm)
  have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h; exact absurd h hq2; exact h
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hi1 : 1 ≤ i := by
    by_contra hi; have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu; exact hu ⟨(q + 1) / 2, by omega⟩
  have hcd : e.1 ∣ d := by
    have hcop2 : Nat.Coprime e.1 (2 ^ i) := (hc.coprime_iff_not_dvd.mpr fun h =>
      hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).pow_right i
    have hcop3 : Nat.Coprime e.1 (3 ^ j) := (hc.coprime_iff_not_dvd.mpr fun h =>
      hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h)).pow_right j
    have hcu : e.1 ∣ u := hcop2.dvd_of_dvd_mul_left (hiu ▸ hcq)
    exact hcop3.dvd_of_dvd_mul_left (hjd ▸ hcu)
  obtain ⟨r, rfl⟩ := hcd
  have hq1 : q + 1 = 2 ^ i * (3 ^ j * e.1 * r) := by rw [hiu, hjd]; ring
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [mul_zero, mul_zero] at hq1; omega
    · exact h0
  have hjle : j ≤ ledgerLeftA S := by
    refine ledger_spec fun h8 => ?_
    have hjdvd : 3 ^ j ∣ q + 1 := ⟨2 ^ i * (e.1 * r), by rw [hq1]; ring⟩
    have h4 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr hq)
      (fun p hp => (Finset.mem_singleton.mp hp) ▸ hqX)
    rw [Finset.prod_singleton, ← b.hS] at h4
    exact C.led (h8.trans ((Nat.mul_dvd_mul_right hjdvd S).trans h4))
  unfold minChildRoot; dsimp only
  rw [maxN_eq]
  refine max_le hNq ?_
  by_cases hbig : ∃ p' : ℕ, p'.Prime ∧ p' ∣ r ∧ N ≤ p'
  · obtain ⟨p', _, hp'r, hNp'⟩ := hbig
    have hp'le : N ≤ r := le_trans hNp' (Nat.le_of_dvd hr0 hp'r)
    have h2i : 2 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1; simpa using this
    have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have hprod : 2 * e.1 * N ≤ q + 1 := by
      rw [hq1]
      have h1 : e.1 * N ≤ 3 ^ j * e.1 * r :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_left e.1 h3j) hp'le
      calc 2 * e.1 * N = 2 * (e.1 * N) := by ring
        _ ≤ 2 ^ i * (3 ^ j * e.1 * r) := Nat.mul_le_mul h2i h1
    exact le_trans (minChildJ_le_best N F kadv gtAsc _ _ _ _)
      (by change 2 * e.1 * N - 1 ≤ q; omega)
  · push Not at hbig
    obtain ⟨ke, hke, hke1, hke2⟩ := (b.oq e heOQ).2
    have hpw0 : PwOk N e.1 (cond (Nat.ble e.1 N) (stepP N e.1 e.2 (Nat.mul 2 PN)) 2) := by
      have hstep := pwOk_step (pwOk_one hPN hPN1 hPN2) hc.one_le hke hke1 hke2
      change PwOk N (e.1 * 1) (cond (Nat.ble (e.1 * 1) N) (stepP N (e.1 * 1) e.2 (Nat.mul 2 PN)) 2) at hstep
      simpa only [mul_one] using hstep
    have hgt_ok : ∀ u ∈ gtAsc, 1 ≤ u.1 ∧ ∃ k', u.2 = 2 ^ k' ∧ u.2 ≤ u.1 ∧ u.1 < 2 * u.2 :=
      fun u hu => ⟨(C.hP u.1 (b.xP u.1 (b.oq u (hgt_sub u hu)).1)).1.one_le, (b.oq u (hgt_sub u hu)).2⟩
    have hsq_r : ∀ p' : ℕ, p'.Prime → ¬ p' * p' ∣ r := fun p' hp' hpp => by
      have hp'2 : p' ≠ 2 := fun h2 => hu (by rw [hjd]; exact ((Dvd.intro p' rfl : p' ∣ p' * p').trans hpp).mul_left _ |>.mul_left _ |> fun h => h2 ▸ h)
      have hp'3 : p' ≠ 3 := fun h3 => hd (by exact ((Dvd.intro p' rfl : p' ∣ p' * p').trans hpp).mul_left _ |> fun h => h3 ▸ h)
      have hppq : p' * p' ∣ q + 1 := ⟨2 ^ i * 3 ^ j * e.1 * (r / (p' * p')), by
        rw [hq1]; have := Nat.mul_div_cancel' hpp
        calc 2 ^ i * (3 ^ j * e.1 * r) = 2 ^ i * (3 ^ j * e.1 * (p' * p' * (r / (p' * p')))) := by rw [this]
          _ = p' * p' * (2 ^ i * 3 ^ j * e.1 * (r / (p' * p'))) := by ring⟩
      exact C.s6 p' hp' hp'2 hp'3 q hq hppq
    have hmem_r : ∀ p' : ℕ, p'.Prime → p' ∣ r → p' ∈ gtAsc.map Prod.fst := fun p' hp' hp'r => by
      have hp'2 : p' ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hp'r).mul_left _ |>.mul_left _)
      have hp'3 : p' ≠ 3 := fun h3 => hd ((h3 ▸ hp'r).mul_left _)
      have hp'q : p' ∣ q + 1 := ⟨2 ^ i * 3 ^ j * e.1 * (r / p'), by
        rw [hq1]; have := Nat.mul_div_cancel' hp'r
        calc 2 ^ i * (3 ^ j * e.1 * r) = 2 ^ i * (3 ^ j * e.1 * (p' * (r / p'))) := by rw [this]
          _ = p' * (2 ^ i * 3 ^ j * e.1 * (r / p')) := by ring⟩
      have hp'ne : p' ≠ e.1 := fun heq => by
        apply C.s6 e.1 hc hc2 hc3 q hq
        obtain ⟨r', rr'⟩ := heq ▸ hp'r
        exact ⟨2 ^ i * 3 ^ j * r', by rw [hq1, rr']; ring⟩
      have hcp' : e.1 < p' := lt_of_le_of_ne (hmin p' hp' hp'2 hp'3 hp'q) (Ne.symm hp'ne)
      have hp'P : p' ∈ P := C.s1 p' hp' hp'2 hp'3 q hq hp'q
      have hp'X : p' ∈ X := hcl p' hp'P (hbig p' hp' hp'r)
      have hp'op : p' ∈ opens X := mem_opens_iff.mpr ⟨hp'X,
        isClosed_false.mpr ⟨fun h => C.hc547 q hq (h ▸ hp'q), fun h => C.hc257 q hq (h ▸ hp'q)⟩,
        fun x hx hpx => hqX ((C.s3 p' hp' hp'2 hp'3 q hq x (b.xP x hx) hp'q hpx) ▸ hx)⟩
      obtain ⟨u, huOQ, hup'⟩ := b.op p' hp'op
      exact List.mem_map.mpr ⟨u, hgt_all u huOQ (hup'.symm ▸ hcp'), hup'⟩
    exact minChildJ_le hqp hNq hqF kadv gtAsc h_asc hgt_ok (Nat.succ (ledgerLeftA S)) e.1 _ _ j i r
      hpw0 hi1 (by omega) hsq_r hmem_r hq1

theorem minP23J_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) :
    ∀ (rem w pw best : ℕ), minP23J N F kadv rem w pw best ≤ best
  | 0, _, _, best => le_rfl
  | rem + 1, w, pw, best => by
    unfold minP23J; dsimp only
    exact le_trans (minP23J_le_best N F kadv rem _ _ _) (advLim_le_best N F best kadv _)

theorem minP23J_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (kadv : ℕ) :
    ∀ (rem w pw best j i : ℕ), PwOk N w pw → 1 ≤ i → j < rem →
      q + 1 = 2 ^ i * (3 ^ j * w) →
      minP23J N F kadv rem w pw best ≤ q
  | 0, _, _, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | rem + 1, w, pw, best, j, i, hpw_w, hi, hj, hq1 => by
    unfold minP23J; dsimp only
    have hpw3 : PwOk N (3 * w) (cond (Nat.ble (Nat.mul 3 w) N) (stepP N (Nat.mul 3 w) 2 pw) 2) :=
      pwOk_step hpw_w (by norm_num) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    rcases j with _ | j
    · rw [pow_zero, one_mul] at hq1
      obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_w hi hNq hq1
      have hb1 : advLim N F best kadv (Nat.mul pw w) ≤ q := by
        change advLim N F best kadv (pw * w) ≤ q
        rw [ha]; exact advLim_le hq hNq hqF best kadv a i hq1 hai
      exact le_trans (minP23J_le_best N F kadv rem _ _ _) hb1
    · have hq1' : q + 1 = 2 ^ i * (3 ^ j * (3 * w)) := by rw [hq1, pow_succ]; ring
      exact minP23J_le hq hNq hqF kadv rem (3 * w) _ _ j i hpw3 hi (by omega) hq1'

theorem minP23_ge_N (N PN led kadv : ℕ) (F : List ℕ) : N ≤ minP23 N PN led kadv F := by
  unfold minP23; dsimp only; rw [maxN_eq]; exact le_max_left _ _

theorem minP23_le {N PN k led kadv q i j : ℕ} {F : List ℕ}
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F)
    (hi : 1 ≤ i) (hj1 : 1 ≤ j) (hjle : j ≤ led) (hq1 : q + 1 = 2 ^ i * 3 ^ j) :
    minP23 N PN led kadv F ≤ q := by
  unfold minP23; dsimp only
  rw [maxN_eq]
  refine max_le hNq ?_
  have hpw0 : PwOk N 3 (cond (Nat.ble 3 N) (stepP N 3 2 (Nat.mul 2 PN)) 2) := by
    have hstep := pwOk_step (pwOk_one hPN hPN1 hPN2) (c := 3) (pc := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change PwOk N (3 * 1) (cond (Nat.ble (3 * 1) N) (stepP N (3 * 1) 2 (Nat.mul 2 PN)) 2) at hstep
    simpa only [mul_one] using hstep
  have hq1' : q + 1 = 2 ^ i * (3 ^ (j - 1) * 3) := by
    rw [hq1]
    have : 3 ^ j = 3 ^ (j - 1) * 3 := by
      cases j with
      | zero => omega
      | succ j' => simp [pow_succ]
    rw [this]
  exact minP23J_le hq hNq hqF kadv led 3 _ BIG (j - 1) i hpw0 hi (by omega) hq1'

-- Connecting mulOpens and lowOkMode to rational inequalities

theorem prevAsc_props {OQall prevAsc t : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    (heq : OQall = prevAsc.reverse ++ e :: t) :
    prevAsc.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ u ∈ prevAsc, u ∈ OQall) ∧
    (∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc) := by
  rw [heq] at hdesc
  have h1 := List.pairwise_append.mp hdesc
  have hrev_asc : prevAsc.Pairwise (fun a b => a.1 < b.1) := by
    have hr := List.pairwise_reverse.mpr h1.1
    simpa only [List.reverse_reverse] using hr
  have hsub : ∀ u ∈ prevAsc, u ∈ OQall := fun u hu => by
    rw [heq]; exact List.mem_append_left _ (List.mem_reverse.mpr hu)
  have hall : ∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc := fun u hu heu => by
    rw [heq, List.mem_append] at hu
    rcases hu with hpre | ht
    · exact List.mem_reverse.mp hpre
    · rcases List.mem_cons.mp ht with rfl | ht'
      · omega
      · have hlt := (List.pairwise_cons.mp h1.2.1).1 u ht'
        omega
  exact ⟨hrev_asc, hsub, hall⟩

-- Compute the exact rational product produced by `mulOpens` on `(t, prevAsc)`:
noncomputable def mulOpensProd (N PN led kadv : ℕ) (F : List ℕ) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℚ
  | [], _ => 1
  | e :: t, prevAsc =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    ((((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1)) * mulOpensProd N PN led kadv F t (e :: prevAsc)

theorem mulOpensProd_pos (N PN led kadv : ℕ) (F : List ℕ) (hN5 : 5 ≤ N) :
    ∀ t prevAsc, (1 : ℚ) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _ => le_rfl
  | e :: t, prevAsc => by
    unfold mulOpensProd; dsimp only
    have hmc5 : 5 ≤ minChildRoot N PN led kadv F e prevAsc :=
      le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : ℚ) ≤ minChildRoot N PN led kadv F e prevAsc := by exact_mod_cast hmc5
    have hf1 : (1 : ℚ) ≤ (((minChildRoot N PN led kadv F e prevAsc : ℕ) : ℚ) + 1) /
        (((minChildRoot N PN led kadv F e prevAsc : ℕ) : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact one_le_mul_of_one_le_of_one_le hf1 (mulOpensProd_pos N PN led kadv F hN5 t (e :: prevAsc))

theorem mulOpens_lt_one (N PN led kadv : ℕ) (F : List ℕ) (hN5 : 5 ≤ N) :
    ∀ (t prevAsc : List (ℕ × ℕ)) (num den : ℕ),
      0 < den →
      mulOpens N PN led kadv F t prevAsc num den = true →
      ((num : ℚ) / (den : ℚ)) * mulOpensProd N PN led kadv F t prevAsc *
        (if led = 0 then 1
         else (((minP23 N PN led kadv F : ℕ) : ℚ) + 1) ^ led /
           (((minP23 N PN led kadv F : ℕ) : ℚ) - 1) ^ led) < 1
  | [], prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk
    unfold mulOpensProd
    rw [mul_one]
    have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
    cases hl0 : Nat.beq led 0
    · rw [hl0, cond_false] at hchk; dsimp only at hchk
      have hne0 : led ≠ 0 := beq_false_iff.mp hl0
      rw [if_neg hne0]
      set q0 := minP23 N PN led kadv F
      have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN led kadv F)
      have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq0_5
      have hlt_nat : num * (q0 + 1) ^ led < den * (q0 - 1) ^ led := Nat.blt_eq.mp hchk
      have hlt_q : (num : ℚ) * ((q0 : ℚ) + 1) ^ led < (den : ℚ) * ((q0 : ℚ) - 1) ^ led := by
        have h := (Nat.cast_lt (α := ℚ)).mpr hlt_nat
        push_cast at h
        have hsub : ((q0 - 1 : ℕ) : ℚ) = (q0 : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub] at h; exact h
      have hpow_pos : (0 : ℚ) < ((q0 : ℚ) - 1) ^ led := pow_pos (by linarith) _
      rw [div_mul_div_comm, div_lt_one (mul_pos hdenQ hpow_pos)]
      exact hlt_q
    · rw [hl0, cond_true] at hchk
      have heq0 : led = 0 := Nat.eq_of_beq_eq_true hl0
      rw [if_pos heq0, mul_one, div_lt_one hdenQ]
      exact_mod_cast Nat.blt_eq.mp hchk
  | e :: t, prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk; dsimp only at hchk
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hden' : 0 < Nat.mul den (Nat.sub mc 1) := by change 0 < den * (mc - 1); exact Nat.mul_pos hden (by omega)
    have ih := mulOpens_lt_one N PN led kadv F hN5 t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1)) hden' hchk
    unfold mulOpensProd; dsimp only
    have hsub : ((Nat.sub mc 1 : ℕ) : ℚ) = (mc : ℚ) - 1 := by
      change ((mc - 1 : ℕ) : ℚ) = (mc : ℚ) - 1; rw [Nat.cast_sub (by omega)]; norm_num
    have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
    have hmcQ : (5 : ℚ) ≤ mc := by exact_mod_cast hmc5
    have hmc1 : (0 : ℚ) < (mc : ℚ) - 1 := by linarith
    have heq : ((Nat.mul num (Nat.succ mc) : ℕ) : ℚ) / ((Nat.mul den (Nat.sub mc 1) : ℕ) : ℚ) =
        ((num : ℚ) / (den : ℚ)) * (((mc : ℚ) + 1) / ((mc : ℚ) - 1)) := by
      change ((num * Nat.succ mc : ℕ) : ℚ) / ((den * Nat.sub mc 1 : ℕ) : ℚ) = _
      push_cast; rw [hsub]; field_simp
    rw [heq] at ih
    linarith

theorem prod_RA_le_mulOpensProd {N PN led kadv : ℕ} {F : List ℕ} {OQall : List (ℕ × ℕ)}
    (hN5 : 5 ≤ N) (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    {g : ℕ → ℕ} :
    ∀ (t prevAsc : List (ℕ × ℕ)) (S : Finset ℕ),
      OQall = prevAsc.reverse ++ t →
      Set.InjOn g (S : Set ℕ) →
      (∀ q ∈ S, 2 ≤ q) →
      (∀ q ∈ S, ∃ e ∈ t, g q = e.1 ∧
        ∀ gt, gt.Pairwise (fun a b => a.1 < b.1) →
          (∀ u ∈ gt, u ∈ OQall) → (∀ u ∈ OQall, e.1 < u.1 → u ∈ gt) →
          minChildRoot N PN led kadv F e gt ≤ q) →
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _, S, _, _, _, hS => by
    have hSe : S = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq; obtain ⟨_, he, _⟩ := hS q hq; exact List.not_mem_nil he
    rw [hSe, Finset.prod_empty]; exact le_rfl
  | e :: t, prevAsc, S, heq, hinj, hq2, hS => by
    classical
    unfold mulOpensProd; dsimp only
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : ℚ) ≤ mc := by exact_mod_cast hmc5
    have hf1 : (1 : ℚ) ≤ (((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨h_asc, h_sub, h_all⟩ := prevAsc_props hdesc heq
    have heq' : OQall = (e :: prevAsc).reverse ++ t := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]; exact heq
    have hno_dup : ∀ u ∈ t, u.1 ≠ e.1 := fun u hu => by
      rw [heq] at hdesc
      have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hdesc).2.1).1 u hu
      omega
    set Se := S.filter (fun q => g q = e.1)
    set St := S.filter (fun q => ¬ g q = e.1)
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun q => g q = e.1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hSt : ∏ q ∈ St, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ mulOpensProd N PN led kadv F t (e :: prevAsc) := by
      refine prod_RA_le_mulOpensProd hN5 hdesc t (e :: prevAsc) St heq'
        (fun a ha b hb hab => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
        (fun q hq => hq2 q (Finset.mem_filter.mp hq).1)
        (fun q hq => ?_)
      obtain ⟨hqS, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨e', he', hge', hbd⟩ := hS q hqS
      rcases List.mem_cons.mp he' with rfl | het
      · exact absurd hge' hne
      · exact ⟨e', het, hge', hbd⟩
    have hSe : ∏ q ∈ Se, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1) := by
      by_cases hne : Se.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        have hsing : Se = {q0} := by
          ext q; rw [Finset.mem_singleton]
          constructor
          · intro hq
            have h1 := (Finset.mem_filter.mp hq).2
            have h2 := (Finset.mem_filter.mp hq0).2
            exact hinj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq0).1 (h1.trans h2.symm)
          · rintro rfl; exact hq0
        rw [hsing, Finset.prod_singleton]
        obtain ⟨hq0S, hge0⟩ := Finset.mem_filter.mp hq0
        obtain ⟨e', he', hge', hbd⟩ := hS q0 hq0S
        rcases List.mem_cons.mp he' with rfl | het
        · exact B_anti (by omega) (hbd prevAsc h_asc h_sub h_all)
        · exact absurd (hge'.symm.trans hge0) (hno_dup e' het)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact hf1
    have hSt0 : (0 : ℚ) ≤ ∏ q ∈ St, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (by have := hq2 q (Finset.mem_filter.mp hq).1; omega)
    rw [← hsplit]
    exact mul_le_mul hSe hSt hSt0 (le_trans zero_le_one hf1)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

set_option maxHeartbeats 1200000 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi N PN k mode : ℕ}
    (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hchk : lowOkMode mode F OQ S Pi N PN = true) : False := by
  classical
  unfold lowOkMode at hchk; dsimp only at hchk
  cases hN5b : Nat.blt N 5
  · rw [hN5b, cond_false] at hchk
    have hN5 : 5 ≤ N := blt_false.mp hN5b
    set kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
    obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
    have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
    have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
    have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
    have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
      by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
    have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
      fun p hp h1 => by
        obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
        exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
          two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
    have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
      fun q _ hgq h1 => by
        have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
    have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
      (P.filter (fun p => p ∉ X)) rfl
      (fun q hq => (C.hP q (hQP q hq)).1.pos)
      (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
      (fun q hq q' hq' hgq he => by
        obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
      (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
      (fun q hq hgq => by
        obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact B_step hc.two_le h2)
    generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
    have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
    have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
    have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
    have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
      B_nonneg (C.hP q (hRP q hq)).1.pos
    set RA := R.filter (fun q => g q ≠ 1)
    set R1 := R.filter (fun q => ¬ g q ≠ 1)
    set RB := R1.filter (fun q => 3 ∣ q + 1)
    set RC := R1.filter (fun q => ¬ 3 ∣ q + 1)
    have hinjA : Set.InjOn g (RA : Set ℕ) := fun q hq q' hq' he => by
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hprodA : ∏ q ∈ RA, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] := by
      refine prod_RA_le_mulOpensProd hN5 b.oq_desc OQ [] RA rfl hinjA
        (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp hq).1)).1.two_le) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      have hqP := hRP q hqR
      obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
      have hcX : g q ∈ X := by
        by_contra hcX; exact hRg q hqR (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
      have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX,
        isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
        fun x hx hcx => hQX q (hRQ q hqR) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op _ hop
      refine ⟨e, he, hec.symm, fun gt hasc hsub hall => ?_⟩
      exact minChildRoot_le C b hcl hPN hPN1 hPN2 he hasc hsub hall hqP (hQX q (hRQ q hqR))
        (hQN q (hRQ q hqR)) (hec.symm ▸ (hg q).1)
        (fun c' hc' hc'2 hc'3 hcd' => hec.symm ▸ (hg q).2.2.2 c' hc' hc'2 (by simpa using hc'3) hcd') kadv
    have hpowC : ∀ q ∈ RC, q.Prime ∧ N ≤ q ∧ ∃ k', q + 1 = 2 ^ k' := fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
      refine ⟨(C.hP q (hRP q hqR)).1, hQN q (hRQ q hqR), two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_⟩
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
    obtain ⟨hmt_pos, hprodC⟩ := mersenneTail_spec hN5 hpowC
    have hcardB : RB.card ≤ ledgerLeftA S := by
      refine ledger_spec fun hd => ?_
      have hsub : ∀ q ∈ RB, q ∈ R := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd b.xP b.nd (T := RB) (fun q hq => hRP q (hsub q hq))
        (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ RB.card ∣ ∏ q ∈ RB, (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [← b.hS] at h1
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 S).trans h1))
    have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
    have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
    have hden0 : 0 < Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2 :=
      Nat.mul_pos (Nat.mul_pos (by unfold BASE_DEN; norm_num) hPipos) hmt_pos
    have hbase_rat : (BASE_NUM : ℚ) / (BASE_DEN : ℚ) = (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) / 2 := by
      unfold BASE_NUM BASE_DEN; norm_num
    have hlt_mul := mulOpens_lt_one N PN (ledgerLeftA S) kadv F hN5 OQ []
      (Nat.mul (Nat.mul BASE_NUM S) (mersenneTail N).1)
      (Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2) hden0 hchk
    have hnum_rat : ((Nat.mul (Nat.mul BASE_NUM S) (mersenneTail N).1 : ℕ) : ℚ) /
        ((Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2 : ℕ) : ℚ) =
        ((1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) / 2) * ((S : ℚ) / (Pi : ℚ)) *
          (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) := by
      have hPiQ : (0 : ℚ) < Pi := by exact_mod_cast hPipos
      have hmtQ : (0 : ℚ) < (mersenneTail N).2 := by exact_mod_cast hmt_pos
      have hBDQ : (0 : ℚ) < BASE_DEN := by unfold BASE_DEN; norm_num
      change ((BASE_NUM * S * (mersenneTail N).1 : ℕ) : ℚ) /
        ((BASE_DEN * Pi * (mersenneTail N).2 : ℕ) : ℚ) = _
      rw [← hbase_rat]; push_cast; field_simp
    rw [hnum_rat] at hlt_mul
    have hprodB : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        if ledgerLeftA S = 0 then 1
        else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
          (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S := by
      by_cases hl0 : ledgerLeftA S = 0
      · rw [if_pos hl0]
        have hRB0 : RB = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hRB0, Finset.prod_empty]
      · rw [if_neg hl0]
        set q0 := minP23 N PN (ledgerLeftA S) kadv F
        have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN (ledgerLeftA S) kadv F)
        have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq0_5
        have hB_q0_1 : (1 : ℚ) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        have hle_each : ∀ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
          intro q hq
          obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
          have hqp := (C.hP q (hRP q hqR)).1
          have hq2 := (C.hP q (hRP q hqR)).2
          have hqF : q ∉ F := fun hm => hQX q (hRQ q hqR) (b.fX q hm)
          have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h; exact absurd h hq2; exact h
          obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
          have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
          obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
          have hd1 : d = 1 := by
            by_contra hdne
            obtain ⟨c, hc, hcd⟩ := Nat.exists_prime_and_dvd hdne
            have hc2 : c ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _)
            have hc3 : c ≠ 3 := fun h3 => hd (h3 ▸ hcd)
            have hcq : c ∣ q + 1 := ⟨2 ^ i * 3 ^ j * (d / c), by
              rw [hiu, hjd]; have := Nat.mul_div_cancel' hcd
              calc 2 ^ i * (3 ^ j * d) = 2 ^ i * 3 ^ j * (c * (d / c)) := by rw [this]; ring
                _ = c * (2 ^ i * 3 ^ j * (d / c)) := by ring⟩
            have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcq
            rw [Finset.mem_singleton] at this
            exact hc3 this
          rw [hd1, mul_one] at hjd
          have hqpow : q + 1 = 2 ^ i * 3 ^ j := by rw [hiu, hjd]
          have hi1 : 1 ≤ i := by
            by_contra hi; have hi0 : i = 0 := by omega
            rw [hi0, pow_zero, one_mul] at hiu; exact hu ⟨(q + 1) / 2, by omega⟩
          have hj1 : 1 ≤ j := by
            by_contra hj; have hj0 : j = 0 := by omega
            rw [hj0, pow_zero, mul_one] at hqpow
            have h32 : 3 ∣ 2 ^ i := hqpow ▸ hq3
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
              (Nat.prime_three.dvd_of_dvd_pow h32)
            omega
          have hjle : j ≤ ledgerLeftA S := by
            refine ledger_spec fun h8 => ?_
            have hjdvd : 3 ^ j ∣ q + 1 := ⟨2 ^ i, by rw [hqpow]; ring⟩
            have h4 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr (hRP q hqR))
              (fun p hp => (Finset.mem_singleton.mp hp) ▸ (hQX q (hRQ q hqR)))
            rw [Finset.prod_singleton, ← b.hS] at h4
            exact C.led (h8.trans ((Nat.mul_dvd_mul_right hjdvd S).trans h4))
          exact B_anti (by omega) (minP23_le hPN hPN1 hPN2 hqp (hQN q (hRQ q hqR)) hqF hi1 hj1 hjle hqpow)
        have h1 : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
            (((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) ^ RB.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hle_each
        exact h1.trans (by rw [← div_pow]; exact pow_le_pow_right₀ hB_q0_1 hcardB)
    have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hsplit2 := Finset.prod_filter_mul_prod_filter_not R1 (fun q => 3 ∣ q + 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hA0 : (0 : ℚ) ≤ mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] :=
      le_trans zero_le_one (mulOpensProd_pos N PN (ledgerLeftA S) kadv F hN5 OQ [])
    have hB_prod0 : (0 : ℚ) ≤ ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hC_prod0 : (0 : ℚ) ≤ ∏ q ∈ RC, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) *
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) := by
      have hBC : ∏ q ∈ R1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) *
            (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) := by
        rw [← hsplit2]
        exact mul_le_mul hprodB hprodC hC_prod0 (le_trans hB_prod0 hprodB)
      have h1 : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
            ((if ledgerLeftA S = 0 then 1
              else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
                (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) *
              (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ))) := by
        rw [← hsplit1]
        exact mul_le_mul hprodA hBC (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) hA0
      linarith
    have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
      ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
    have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
    rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
    have hbal := balance_q C
    rw [← hsplitP] at hbal
    have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
    have hSq : (0 : ℚ) ≤ (S : ℚ) / (Pi : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hQle := hpath.trans hRbound
    have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (S : ℚ) / (Pi : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (S : ℚ) / (Pi : ℚ) * ((((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) *
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S)) :=
      mul_le_mul_of_nonneg_left hQle hSq
    have hchain := mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
    linarith
  · rw [hN5b, cond_true] at hchk; exact absurd hchk (by simp)

-- Section 7. Search soundness.

theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {N : ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64) :
    Win P X N (pow2Le N) (2 * N - 1) F OQ S Pi (genZ N F OQ S 8 1 (2 * pow2Le N) []) := by
  have hgp := genZ_props N F OQ S 8 1 (2 * pow2Le N) [] List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil)
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  refine ⟨i.base, i.hN, by omega, pow2Le_pow2 N, fun v hv => ?_, i.oq_lt,
    fun p hp hpW => ?_, i.fge, fun v hv hvX => ?_,
    fun v hv => ⟨(hgp.2 v hv).1, (hgp.2 v hv).2.1⟩, hgp.1⟩
  · have hvb := hgp.2 v hv
    exact ⟨le_trans hple hvb.1, by omega⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i hNlt hp hpN hpW hpX)
  · have hd := (hgp.2 v hv).2.2
    have hvF : v ∈ F := i.fge v hvX (hgp.2 v hv).1
    unfold dead at hd
    rw [(memB_iff v F).mpr hvF, Bool.true_or, Bool.or_true] at hd
    exact absurd hd (by simp)

theorem win_cl_head {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi : ℕ} {r : List ℕ} (w : Win P X N PN W F OQ S Pi (y :: r)) :
    ∀ p ∈ P, p < y → p ∈ X := by
  intro p hp hpy
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  rcases w.cov p hp (lt_trans hpy hyW) with h | h
  · exact h
  · rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := (List.pairwise_cons.mp w.lsort).1 p hr
      omega

theorem pny_spec {PN y k : ℕ} (hPN : PN = 2 ^ k) (h1 : PN ≤ y) (h2 : y < 4 * PN) :
    ∃ k', cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN = 2 ^ k' ∧
      cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN ≤ y ∧
      y < 2 * cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN := by
  cases hb : Nat.ble (Nat.mul 2 PN) y
  · rw [cond_false]
    exact ⟨k, hPN, h1, ble_false.mp hb⟩
  · rw [cond_true]
    exact ⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring,
      Nat.le_of_ble_eq_true hb, by change y < 2 * (2 * PN); omega⟩

theorem inv_incl {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {r : List ℕ}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∈ P) :
    Inv P (y :: X) (y + 1) (keepGe (y + 1) F) (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi) := by
  have b := w.base
  have hyX : y ∉ X := w.lnotX y List.mem_cons_self
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hcl_y := win_cl_head w
  obtain ⟨kPN, hkPN⟩ := w.hPN
  have hyPN := w.hPN_l y List.mem_cons_self
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hyP) (b.xP x)
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  have hPi' : y * Pi = (y :: X).prod := by rw [List.prod_cons, b.hPi]
  have hdesc_k : (keepO (y + 1) OQ).Pairwise (fun a c => c.1 < a.1) :=
    b.oq_desc.sublist (keepO_sublist (y + 1) OQ)
  refine ⟨⟨hXP', hnd', hS', hPi', fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x ((mem_keepGe _ F x).mp hx).1)⟩,
    by omega, fun e he => ?_, fun p hp hpy => ?_, fun x hx hxy => ?_⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        dsimp only
        exact pny_spec hkPN hyPN.1 hyPN.2
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · unfold consO
    cases isClosed y
    · rw [cond_false]
      refine List.pairwise_cons.mpr ⟨fun e he => ?_, hdesc_k⟩
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact lt_of_lt_of_le (w.oq_lt e h1) hyN
    · rw [cond_true]; exact hdesc_k
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    unfold consO
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; omega
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        have := w.oq_lt e h1; omega
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      have := w.oq_lt e h1; omega
  · by_cases hpy' : p = y
    · exact hpy' ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl_y p hp (by omega))
  · rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩

theorem win_excl {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi : ℕ} {r : List ℕ}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∉ P) :
    Win P X (y + 1) PN W (keepGe (y + 1) F) OQ S Pi r := by
  have b := w.base
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  obtain ⟨hylt, hrsort⟩ := List.pairwise_cons.mp w.lsort
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    by omega, by omega, w.hPN, fun v hv => w.hPN_l v (List.mem_cons_of_mem _ hv),
    fun e he => by have := w.oq_lt e he; omega,
    fun p hp hpW => ?_,
    fun x hx hxy => (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩,
    fun v hv => w.lnotX v (List.mem_cons_of_mem _ hv),
    fun v hv => ⟨by have := hylt v hv; omega, (w.lb v (List.mem_cons_of_mem _ hv)).2⟩, hrsort⟩
  rcases w.cov p hp hpW with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with rfl | hr
    · exact absurd hp hyP
    · exact Or.inr hr

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False) :
    ∀ (f N PN W : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (ol : Option (List ℕ)) (h : ℕ) (X : List ℕ),
      (match ol with | none => Inv P X N F OQ S Pi | some l => Win P X N PN W F OQ S Pi l) →
      (search holes f N PN W F OQ S Pi ol h).isSome = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, hs => by simp [search] at hs
  | f + 1, N, PN, W, F, OQ, S, Pi, none, h, X, hi, hs => by
    unfold search at hs; dsimp only at hs
    cases hup : upOkA Pi S
    · rw [hup, cond_false] at hs
      have hi1 := jump_inv C hi hup
      set N1 := maxN N (jumpFloor S Pi)
      set F1 := keepGe N1 F
      cases hhole : isHole holes Pi N1 S F1 OQ
      · rw [hhole, cond_false] at hs
        cases hltb : Nat.blt N1 18446744073709551616
        · rw [hltb, cond_false] at hs; simp at hs
        · rw [hltb, cond_true] at hs
          have hlt : N1 < 2 ^ 64 := lt_of_lt_of_eq (Nat.blt_eq.mp hltb) (by norm_num)
          cases hbit : Nat.beq (Nat.mod h 2) 1
          · rw [hbit, cond_false] at hs
            exact sound C holes hh f N1 (pow2Le N1) (2 * N1 - 1) F1 OQ S Pi (some _) (Nat.div h 2) X (win_of_inv C hi1 hlt) hs
          · rw [hbit, cond_true] at hs
            cases hlow : lowOkMode (Nat.mod (Nat.div h 2) 4) F1 OQ S Pi N1 (pow2Le N1)
            · rw [hlow, cond_false] at hs; simp at hs
            · obtain ⟨kp, hkp⟩ := pow2Le_pow2 N1
              exact low_kill C hi1.base hi1.cl hkp (pow2Le_le hi1.hN)
                (pow2Le_lt (lt_trans hlt (by norm_num : 2 ^ 64 < 2 ^ 128))) hlow
      · exact hh _ _ _ _ _ (isHole_mem holes _ _ _ _ _ hhole) X hi1
    · exact up_kill C hi.base hup
  | f + 1, N, PN, W, F, OQ, S, Pi, some [], h, X, hw, hs => by
    unfold search at hs
    have hi : Inv P X W (keepGe W F) OQ S Pi :=
      ⟨⟨hw.base.xP, hw.base.nd, hw.base.hS, hw.base.hPi, hw.base.oq, hw.base.oq_desc, hw.base.op,
        fun x hx => hw.base.fX x ((mem_keepGe W F x).mp hx).1⟩,
       le_trans hw.hN hw.hNW, fun e he => lt_of_lt_of_le (hw.oq_lt e he) hw.hNW,
       fun p hp hpW => (hw.cov p hp hpW).resolve_right List.not_mem_nil,
       fun x hx hxW => (mem_keepGe W F x).mpr ⟨hw.fge x hx (le_trans hw.hNW hxW), hxW⟩⟩
    exact sound C holes hh f W 1 W (keepGe W F) OQ S Pi none h X hi hs
  | f + 1, N, PN, W, F, OQ, S, Pi, some (y :: r), h, X, hw, hs => by
    unfold search at hs; dsimp only at hs
    cases hbit : Nat.beq (Nat.mod h 2) 1
    · rw [hbit, cond_false] at hs
      cases hleft : search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) with
      | none => rw [hleft] at hs; simp at hs
      | some h2 =>
        rw [hleft] at hs
        by_cases hyP : y ∈ P
        · exact sound C holes hh f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
            (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) (y :: X)
            (inv_incl hw hyP) (by rw [hleft]; rfl)
        · exact sound C holes hh f (y + 1) PN W _ _ _ _ (some r) h2 X (win_excl hw hyP) hs
    · rw [hbit, cond_true] at hs
      cases hlow : lowOkMode (Nat.mod (Nat.div h 2) 4) F OQ S Pi y
          (cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN)
      · rw [hlow, cond_false] at hs; simp at hs
      · obtain ⟨kPN, hkPN⟩ := hw.hPN
        have hyPN := hw.hPN_l y List.mem_cons_self
        obtain ⟨k', hk', hk1, hk2⟩ := pny_spec hkPN hyPN.1 hyPN.2
        exact low_kill C hw.base (win_cl_head hw) hk' hk1 hk2 hlow

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False)
    (f N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi h : ℕ)
    (hs : (search holes f N 1 N F OQ S Pi none h).isSome = true) :
    ∀ X, Inv P X N F OQ S Pi → False :=
  fun X i => sound C holes hh f N 1 N F OQ S Pi none h X i hs

def checks (children : List Hole) (s : Hole) (tape : ℕ) : Bool :=
  (search children 128 s.2.1 1 s.2.1 s.2.2.2.1 s.2.2.2.2 s.2.2.1 s.1 none tape).isSome

end H3Jump

namespace H3Jump
variable [rules : Rules]

def Claim (P : Finset ℕ) (s : Hole) : Prop :=
  ∀ X, Inv P X s.2.1 s.2.2.2.1 s.2.2.2.2 s.2.2.1 s.1 → False

theorem closeChunk {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (s : Hole) (children : List Hole) (tape : ℕ)
    (numerical : checks children s tape = true)
    (previous : ∀ t ∈ children, Claim P t) : Claim P s := by
  obtain ⟨pi,n,succ,f,oq⟩ := s
  exact chunk_sound C children (fun pi n succ f oq h => previous (pi,n,succ,f,oq) h)
    128 n f oq succ pi tape numerical


theorem closeGraph {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (hs : List Hole) (cs : List (List ℕ)) (ts : List ℕ)
    (hord : (List.finRange hs.length).all (fun i => (cs.getD i.1 []).all (fun j => Nat.blt j i.1)) = true)
    (hchk : ∀ i : Fin hs.length, checks ((cs.getD i.1 []).map (fun j => hs.getD j (0,0,0,[],[]))) (hs.getD i.1 (0,0,0,[],[])) (ts.getD i.1 0) = true) :
    ∀ k (hk : k < hs.length), Claim P hs[k] := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hi : hs.getD k (0,0,0,[],[]) = hs[k] := List.getD_eq_getElem _ _ hk
    refine closeChunk C hs[k] _ (ts.getD k 0) (hi ▸ hchk ⟨k, hk⟩) ?_
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    have hji : j < k := by
      have h1 := List.all_eq_true.mp hord ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩)
      exact Nat.blt_eq.mp (List.all_eq_true.mp h1 j hj)
    have hjlt : j < hs.length := lt_trans hji hk
    rw [List.getD_eq_getElem _ _ hjlt]
    exact ih j hji hjlt

end H3Jump

namespace H3Jump.Seed17
local instance rules : H3Jump.Rules := ⟨17⟩
private def v0 : ℕ := 4096
private def v1 : ℕ := 131071
private def v2 : ℕ := 65536
private def v3 : ℕ := 127
private def v4 : ℕ := 262144
private def v5 : ℕ := 8191
private def v6 : ℕ := 1024
private def v7 : ℕ := 8192
private def v8 : ℕ := 131072
private def v9 : ℕ := 2048
private def v10 : ℕ := 5503
private def v11 : ℕ := 524288
private def v12 : ℕ := 524287
private def v13 : ℕ := 16384
private def v14 : ℕ := 262111
private def v15 : ℕ := 1048573
private def hs0 : List Hole := [(0x55b8764dc5256489,3734,0xab511e42c0000000,[],[(1663,v6),(43,32),(31,16),(19,16)]),(0x3d246e1f9409b2c18f674c5671b772f49297,v11,0x7a3a730b5496000000000000000000000000,[],[(v12,v4),(253951,v8),(v1,v2),(v5,v0),(v10,v0),(1823,v6),(13,8)]),(0x1f8eb88a1003bd79a7c1bb5b297,v8,0x3f15e8cc0aa0000000000000000,[],[(v1,v2),(v5,v0),(v10,v0),(1823,v6),(31,16),(13,8)]),(0xcdf456f7acfd72893172f9,97877,0x19bb76891f4800000000000,[],[(v5,v0),(3967,v9),(2063,v9),(19,16),(13,8)]),(0xcc7b5f7add0e1389,3968,0x198865bda40000000,[],[(3967,v9),(43,32),(19,16),(13,8)]),(0xd3219e890e0f7,1151,7418678681272320,[],[(43,32),(31,16),(19,16),(13,8)]),(0x51c97bf9e11e701167a9243dd,56096,0xa37f157e6341e000000000000,[],[(19423,v13),(v5,v0),(1033,v6),(31,16),(13,8)]),(0x2232e44f08c76795,863,0x4449823740000000,[],[(607,512),(47,32),(31,16),(13,8),(11,8)]),(0xe6c57da7aa28b,711,8093104015933440,[],[(47,32),(31,16),(19,16),(13,8),(11,8)]),(0x47ba23ebe967a32b79,2524,0x8f54f5514d00000000,[],[(1663,v6),(151,128),(61,32),(11,8)]),(0x23724d14ebcd7d347768bd4c0207,44019,0x46dbe53f72a04ede000000000000,[],[(15607,v7),(v5,v0),(3623,v9),(13,8),(11,8)]),(0x633fb4141483f2bfbbc87,4832,0xc65a121a025d800000000,[],[(4831,v0),(1951,v6),(13,8),(11,8)]),(0xb0aa4b3c96a0207,2005,0x160d120c82000000,[],[(151,128),(61,32),(13,8),(11,8)]),(0xb0aa4b3c96a0207,1003,0x160d120c82000000,[],[(151,128),(61,32),(13,8),(11,8)]),(0x6b89054112dfa7cc74963033d56f,346809,0xd6f8b7fe73b06400000000000000,[],[(v14,v8),(1663,v6),(607,512),(191,128),(61,32),(11,8)]),(0xf6989db16cca3c1b21fcba0a55d555e72c7,v8,0x1ecf6697d37ba323d0000000000000000000,[],[(v1,v2),(67231,v2),(15607,v7),(v5,v0),(607,512),(13,8)]),(0x1f8b25c18b60aac4feca4d51,10481,0x3f0d5f9bc3b8000000000000,[],[(v5,v0),(1951,v6),(607,512),(191,128),(13,8),(11,8)]),(0x211da9cd77c199daf1,1370,0x422736258600000000,[],[(607,512),(191,128),(61,32),(13,8),(11,8)]),(0x2c6adb94e430806414042c1,1864,0x58bf21eb20cfbd000000000,[],[(1531,v6),(571,512),(487,256),(19,16)]),(0x9d970914e23c849c074d34560e183489,14625,0x13b03ae147e226839820e1c0000000000,[],[(12241,v7),(607,512),(487,256),(13,8),(11,8)]),(0x23495b7b0c64e2dc6fd6fecad1,3191,0x4684cc66411613d30000000000,[],[(3061,v9),(607,512),(487,256),(13,8),(11,8)]),(0x375cb638ca69a8f6b164589,1532,0x6e91cdee63a24c000000000,[],[(1531,v6),(607,512),(571,512),(61,32)]),(0x1c0190cd19ff516f,384,0x37b53b1220000000,[547],[(383,256),(61,32),(19,16),(13,8),(11,8)]),(5269068717017105,132,0x25237cb6c00000,[137,547],[(61,32),(19,16),(13,8),(11,8)]),(0x19bcbf3ccaf3be0d916695bc6954f,106169,0x3373392a7d6f97800000000000000,[],[(v5,v0),(3967,v9),(1051,v6),(823,512),(v3,64),(19,16)]),(0x1d9d317001971868452c25b541d2863d3487,48992,0x3b32df942587828a7a800000000000000000,[],[(48991,32768),(19423,v13),(v5,v0),(823,512),(v3,64),(31,16),(11,8)]),(0x17138d4671b04f7109757ebe3dd205678ab1,115261,0x2e2199ee9350c97cb2000000000000000000,[],[(98047,v2),(v5,v0),(7927,v0),(1213,v6),(v3,64),(103,64),(11,8)]),(0x634b6278ee0bee3ac5ffb27475ef62d1f77c5e4f,210944,0xc67f3417f2dc9e76200000000000000000000000,[],[(210943,v8),(v1,v2),(v5,v0),(7927,v0),(1213,v6),(383,256),(v3,64),(11,8)]),(0x7b614fb49c0e2e6d396d82e2981cdf8b7ee3702f,262112,0xf6a54839904bd7b1ec8000000000000000000000,[],[(v14,v8),(v1,v2),(7927,v0),(1213,v6),(383,256),(v3,64),(103,64),(11,8)]),(0x3fc4c6ea4f31fc35940f2fa97,7487,0x7f71eaa06a172000000000000,[],[(1213,v6),(991,512),(383,256),(v3,64),(103,64),(11,8)]),(0xa45f18dc707c119987e6b4c45d6b5c55a369254709fb34a4ddf339,14227726,0x14897b98bc8eed8f7791e969e480000000000000000000000000000,[],[(12535807,8388608),(1048447,v11),(v12,v4),(v1,v2),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0xdbfc4966e8fbe76bcc615e1078d5b3345e55898044f304c7,13328287,0x1b7c514432193f9c3fd50e100000000000000000000000000,[],[(1048447,v11),(v12,v4),(v1,v2),(6121,v0),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0xa464277219daacf55713f95a25ed5c9b3cbcb054a0a83211d7c42b,14204564,0x148a1d5877df94fa41b20807e792000000000000000000000000000,[],[(12535807,8388608),(v15,v11),(v1,v2),(v5,v0),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0xdc030e003c1a80523b942818ba79fc03cc9a596cac2723d5,6659058,0x1b7d29bdf5e0685c5ac45c384000000000000000000000000,[],[(v15,v11),(v1,v2),(v5,v0),(6121,v0),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0x14636ef651d60a96e9521de3a346bf302b466ca7b91779785,2170841,0x28c21753d0ca25b9df1483d24000000000000000000000000,[],[(1554733,1048576),(v12,v4),(v1,v2),(v5,v0),(1213,v6),(103,64),(31,16),(11,8)]),(0xdc033740d676a8887b2dbf314e533ab3679bfcd9eb9,905922,0x1b7d2d2d9b861bcd1e3e000000000000000000000000,[],[(v12,v4),(v1,v2),(v5,v0),(6121,v0),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0xa45999643e44f35c45002092d8288f2c4cbadd665dc3d681dfee9640175,15209977,0x1488cbbfdd0d59475d95a742dfe9806ae124000000000000000000000000,[],[(4194271,2097152),(2096893,1048576),(783487,v11),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0x1b806a582819da144aa8413b31f1cd94a6a6147,332094,0x36fa5a5b370c379a3c7c0000000000000000000,[],[(v1,v2),(v5,v0),(6121,v0),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0x2c42b3870521097c3fdac394858dd0a93dbd947,210944,0x587ae96acc97a97c39579000000000000000000,[],[(210943,v8),(v5,v0),(6121,v0),(1213,v6),(v3,64),(31,16),(11,8)]),(0x3548daef05fd857926586c3ac64448794054147,253952,0x6a850f10baa7abbad5304000000000000000000,[],[(253951,v8),(v5,v0),(6121,v0),(1213,v6),(v3,64),(103,64),(11,8)]),(0xdc03c0c32130613a85df4cc935f3079eb9,187957,0x1b7d2d2d9b861bcd1e3e000000000000000,[],[(v5,v0),(6121,v0),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0xf5a50ebaf41f8b5855701661f08f835085c0ee88a9,391779,0x1eb104ffba7f46647bc71e08f380000000000000000,[],[(v1,v2),(24481,v13),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0x148ccc207a36cee306c5db622ba7b2253f7,19597,0x29143fd377b998ebb68186e000000000000,[],[(12241,v7),(1213,v6),(v3,64),(103,64),(31,16),(11,8)]),(0x1718b22b0173c792f69471b97856a8ae2c7,v7,0x2e2a89f7bb98ba23dc80000000000000000,[],[(v5,v0),(7933,v0),(1531,v6),(1213,v6),(v3,64),(103,64),(11,8)]),(0x37a016e2a18d1bac107d,608,0x6ef77399c80000000000,[],[(607,512),(383,256),(v3,64),(103,64),(31,16),(11,8)]),(0x41d12022cd18ca2225ec9227c29d7b577871b82147e8f4153,631746,0x8392cbdda15343aa63a0adf552ea000000000000000000000,[],[(v1,v2),(24481,v13),(v5,v0),(7927,v0),(823,512),(v3,64),(19,16),(11,8)]),(0xfae41cf8c5918dd,313,0x1f26058080000000,[547],[(v3,64),(103,64),(31,16),(19,16),(11,8)]),(0xfae41cf8c5918dd,157,0x1f26058080000000,[547],[(v3,64),(103,64),(31,16),(19,16),(11,8)]),(0x2c6431fb8fbc4e68cd972ea7b88671dacd,154990,0x58bddb2daad8ee50000000000000000000,[],[(v1,v2),(67231,v2),(v5,v0),(991,512),(823,512),(151,128)]),(86378175688805,83,0x9958b8a00000,[137,547],[(31,16),(19,16),(13,8),(11,8)])]
private def hs1 : List Hole := [(0x5dc4082f0a47,38,0xb6195b3e0000,[137,547],[(37,32),(13,8),(11,8)]),(5631299776357255,86,0x2788df99400000,[137,547],[(47,32),(43,32),(19,16),(13,8)]),(0x14427ff68657d36d2e34d19b949173,13562,0x287f7e8fd2512ab000000000000000,[],[(v5,v0),(7933,v0),(v10,v0),(v3,64),(103,64),(29,16)]),(0x4052607aefb435fd1,2645,0x807cd6b2100000000,[],[(v3,64),(103,64),(43,32),(31,16),(29,16)]),(0x9218b62d77c0cb894601f1,10397,0x124080ba903c00000000000,[],[(v5,v0),(487,256),(79,64),(47,32),(43,32),(13,8)]),(0x11d8d6367583aabdb1c6b2abc270c8d1bd2879920602ccaf20d5dc6d821f,17889344,0x23ad7f2b9584f8f95df618cd4086834ae400000000000000000000000000,[],[(4194271,2097152),(v15,v11),(499423,v4),(16381,v7),(6007,v0),(79,64),(43,32),(13,8)]),(0x70a93c55d05d2f9e3d7,1065,0xe102009735400000000,[],[(751,512),(79,64),(61,32),(43,32),(13,8)]),(0x1176e1458081a5df773e69,752,0x22d98f6438329000000000,[],[(751,512),(487,256),(103,64),(43,32),(5,4)]),(0x190d461f75d2dff3c440e3e7b1696a30d65,v11,0x3214a88e974c80000000000000000000000,[],[(v12,v4),(210943,v8),(v1,v2),(991,512),(v3,64),(79,64),(47,32),(43,32)]),(0xf90f93038e69a44a03a282565,v8,0x1f1e3bff1fe000000000000000,[],[(v1,v2),(991,512),(v3,64),(103,64),(79,64),(47,32),(43,32)]),(0x27c4c72cdc33a5e3eaf,397,0x4f4d0c81e5e00000000,[547],[(157,128),(103,64),(47,32),(43,32),(31,16)]),(0x3824cab6b94121b56d1880350a7e519,181389,0x703c49973cc9faf8000000000000000,[],[(v1,v2),(7927,v0),(313,256),(v3,64),(47,32),(43,32),(13,8)]),(0x39ffaa91a4d1832e8d916d8451653c2d209143470f6ad,v11,0x73f1b3ece2ca5da829284000000000000000000000000,[],[(v12,v4),(524221,v4),(v1,v2),(991,512),(313,256),(v3,64),(47,32),(43,32),(13,8)]),(0x740320bd7bd5f37cf25948b463b13b46919189b1,v11,0xe7eae12b873bd6fe000000000000000000000000,[],[(v12,v4),(v14,v8),(v1,v2),(991,512),(313,256),(v3,64),(47,32),(43,32),(13,8)]),(0xe8065e7bc37b5f69509fbb7cbed20e6764f,262112,0x1cfd5c2570e77adfc0000000000000000000,[],[(v14,v8),(v1,v2),(991,512),(313,256),(v3,64),(47,32),(43,32),(13,8)]),(0x11981425b132e415737415956406c99c0a27,318008,0x232bfb7e4f6f6aac70000000000000000000,[],[(318007,v4),(v1,v2),(v5,v0),(991,512),(47,32),(43,32),(13,8)]),(0x1d01c99ea4f42f9762114d3686f,116225,0x39fc882f2348100000000000000,[],[(v5,v0),(991,512),(313,256),(v3,64),(47,32),(43,32),(13,8)]),(0x1cd0c7f24ec94975da862af9bf49628e57,105857,0x399aae0953bc8665000000000000000000,[],[(63487,32768),(v5,v0),(2503,v9),(1663,v6),(v3,64),(47,32),(43,32)]),(0x3b7d9b6cd7cb77ab3d2b1121703c58d657,v8,0x76ecc223c5a63ec0000000000000000000,[],[(v1,v2),(v5,v0),(2503,v9),(1663,v6),(v3,64),(47,32),(43,32),(31,16)]),(0x37d115b10ca055cfaf879134bffced3b039d3,46334,0x6f947ddc5112ccd2e36000000000000000000,[],[(40063,32768),(v5,v0),(7933,v0),(1663,v6),(v3,64),(47,32),(43,32)]),(0x185760ebcbe582320fc36ef1,1829,0x30a240aba9fa600000000000,[],[(1663,v6),(313,256),(v3,64),(47,32),(43,32),(31,16)]),(0x376219ec8acacb6d2b4cdb3fb9d5abe87,14830,0x6eb554e09870a7393d994000000000000,[],[(7933,v0),(3301,v9),(2503,v9),(47,32),(43,32)]),(0x1178ab458f4e5cf054692e72b325d70d18cab,93203,0x22ed0ece5f754d57977fa0000000000000000,[],[(20023,v13),(v5,v0),(3967,v9),(3301,v9),(47,32),(43,32)]),(0x1290d99c3c89bcaede8a9638552ed3a3246ff964a02e8e59cc3af4906c17fbf23,18912824,0x251d5ae85f25c2e17153acfe73b7df991c21e0000000000000000000000000000,[],[(4194271,2097152),(v15,v11),(v14,v8),(52813,32768),(3967,v9),(2503,v9),(47,32),(43,32)]),(0x392f34f0338785fb393ab3f98b99c1b2d,14006,0x724ef15a822a1ab06c000000000000000,[],[(v5,v0),(3967,v9),(3301,v9),(2503,v9),(47,32),(43,32)]),(0x1d868c04fbd2b2e2e2e7b3234ad,3302,0x3aff744fbf0d792140000000000,[],[(3301,v9),(2503,v9),(47,32),(43,32),(31,16)]),(0x89e06a76fe24a1ce216e0a3eba170485bee1900e61c9b9cc534eb,1218226,0x113a0829c8e69019f846575e968000000000000000000000000000,[],[(v12,v4),(160183,v8),(v1,v2),(v5,v0),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0x113c0f7661b36070303bc74f502cca96512efc27abbe2cb15,733079,0x2274105391cd2033f08caebd2d00000000000000000000000,[],[(160183,v8),(v1,v2),(v5,v0),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0x70ca76d2636f78549917b675171bda78dad93fe1bc4da81932563dff67,745742,0xe17a75192f5a3665086cb4a8a8546c0000000000000000000000000000,[],[(v12,v4),(524221,v4),(v1,v2),(20023,v13),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0xe19509d76819ddac6de4faa6cd8c8ea34786e8b455b1dae8a0099,524222,0x1c2f4ea325eb46cca10d9695150a8d800000000000000000000000,[],[(524221,v4),(v1,v2),(20023,v13),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0xe19c4f21dd9a9097ad25b7060b0a51681f7a8765a68ea31cfabf3,v11,0x1c303730ed3eec13bcb06b448a0000000000000000000000000000,[],[(v12,v4),(v14,v8),(v1,v2),(20023,v13),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0x3868e529d9ffeaa53b1c956d5388858055416134cb973866d,v11,0x70c462e6cc3211df81bdbb000000000000000000000000000,[],[(v12,v4),(v1,v2),(20023,v13),(v5,v0),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0x227713c94e2a1be5b72f4e5beeeae1bf048d3f0eb67522db5,262112,0x44e5f9661e612395ddda54af6e2d300000000000000000000,[],[(v14,v8),(160183,v8),(7933,v0),(v10,v0),(v3,64),(47,32),(13,8)]),(0xb8a20549588b819558748cf1f4a3ac069e7b,15028,0x171128c9da9b456b98da00000000000000000,[],[(v5,v0),(7933,v0),(v10,v0),(2503,v9),(v3,64),(47,32),(13,8)]),(0x3bf4006bdf1c31205328f,871,0x77b6c692dd7c000000000,[],[(313,256),(v3,64),(47,32),(43,32),(31,16),(13,8)]),(9187910161424995,48,0x3f4165c2000000,[137,547],[(47,32),(43,32),(31,16),(13,8),(5,4)]),(0x43518c2831d0d814bf267162b83d8980935c0a69,1201743,0x869350430ea3e313400000000000000000000000,[],[(v12,v4),(v1,v2),(16381,v7),(v10,v0),(823,512),(v3,64),(61,32),(59,32)]),(0xed67629db2f14c5e054773f,11978,0x1da8d12f2a61800000000000,[],[(1951,v6),(191,128),(v3,64),(103,64),(79,64),(43,32)]),(0x402f209ebe98cbea73b494a4b7,4817,0x80486ac3400e34e00000000000,[],[(1951,v6),(823,512),(257,256),(v3,64),(79,64)]),(0x21315947d986ad54bcf5aefcace41,5573,0x4257e1fb25a74be9e000000000000,[],[(3061,v9),(487,256),(v3,64),(103,64),(79,64),(43,32)]),(0x7754f8e70054a84faac20413ad66a61d,v7,0xee81ab27e82e4bf00000000000000000,[],[(v5,v0),(v10,v0),(1531,v6),(487,256),(v3,64),(103,64),(79,64)]),(0x107b64bb49bcfc83f179cfa25c836a05f9c32f720591,3356183,0x20f2ed775eff4a2fb303800000000000000000000000,[],[(210943,v8),(v1,v2),(v5,v0),(3061,v9),(1951,v6),(631,512),(v3,64),(43,32)]),(0x28f710e18bd2afe8c696287217e59b34d08dc514bd91,v11,0x51e47af2027a81b4b080000000000000000000000000,[],[(v12,v4),(v1,v2),(v5,v0),(3061,v9),(1951,v6),(631,512),(v3,64),(103,64),(43,32)]),(0x35c1b5fca40953788bff0b4a267c19b9d554f8e70135f8743439dec7cf618373f,2399747,0x6b76d4bf9021a981d0225fd745c6dacbc00000000000000000000000000000000,[],[(v12,v4),(524221,v4),(499423,v4),(v1,v2),(13183,v7),(v10,v0),(1531,v6),(631,512),(v3,64)]),(0x70e5210c6ba95352ff76dd61367e7e5fedb24834fe9d15,v8,0xe1af427ebd94b2a18e0690000000000000000000000000,[],[(v1,v2),(15607,v7),(13183,v7),(v5,v0),(v10,v0),(1531,v6),(631,512),(v3,64)]),(0x68dddc7d4a255ee845946a9e79993cae457f9c3bc70d6564e1,449907,0xd1a2f1e0232b94333fb071bb58000000000000000000000000,[],[(v1,v2),(48991,32768),(16381,v7),(15607,v7),(v10,v0),(631,512),(v3,64),(103,64)]),(0x49a599fd248c86c5d45ae245a08b966a1d3,v7,0x933407a2a14c92de2000000000000000000,[],[(v5,v0),(v10,v0),(1951,v6),(1531,v6),(631,512),(v3,64),(103,64)]),(0x9b169b935227053fb1952d798f9735a61243043cc72ef52bc483b48233ef85f,1048448,0x13608c83de82f62bba6322db3e8ee60830000000000000000000000000000000,[],[(1048447,v11),(v12,v4),(v1,v2),(97927,v2),(13183,v7),(v10,v0),(631,512),(v3,64),(61,32)]),(0x67cdd374823efad8bbab8df3db002aaa3780fe9af5f17,88921,0xcf822aaae67f980678845c2fb40000000000000000000,[],[(13183,v7),(12241,v7),(v5,v0),(v10,v0),(631,512),(v3,64),(61,32)]),(0x2040927b8bcbb7caa1a8483947a2ff05a3fe85c069,12242,0x4077f95f59025bf8118f0645800000000000000000,[],[(12241,v7),(v5,v0),(v10,v0),(631,512),(v3,64),(103,64),(61,32)])]
private def hs2 : List Hole := [(0x398ca2d279a66a5235e63320cd,1532,0x72ef2388a432cf000000000000,[],[(1531,v6),(631,512),(v3,64),(103,64),(61,32),(43,32)]),(0x122ef1f5e02a08f642df603ac5e7056165d9e6313c4ceec387c9a8ddd71,630224,0x24599edde1b8c395745d855cabec6b07800000000000000000000000000,[],[(v12,v4),(499423,v4),(v1,v2),(12241,v7),(v10,v0),(823,512),(v3,64),(79,64)]),(0x262d7fcfe28a95c7c57e8d016e6a0cb59a380109d1daf,76186,0x4c51cef01ea599a8695a1458586a40000000000000000,[],[(15607,v7),(12241,v7),(v10,v0),(823,512),(v3,64),(79,64)]),(0xd87b95b95d8f939a790e8d701dad558035983d79663d065499cb4b0d3,499424,0x1b0c4483a8c5bce1be48d8241894207a29800000000000000000000000,[],[(499423,v4),(v1,v2),(16381,v7),(12241,v7),(823,512),(v3,64),(79,64),(43,32)]),(0xe342ac88eedd7edc620d32ccaf59c598b597f664bc591ae2825342f73,v11,0x1c64fea7500da269877998621fdf10a000000000000000000000000000,[],[(v12,v4),(v1,v2),(16381,v7),(15607,v7),(12241,v7),(823,512),(v3,64),(79,64),(43,32)]),(0xe3433a92e5451a7e6447dfd1b4f858b6d1bab3edffb22f73,85425,0x1c64fea7500da269877998621fdf10a000000000000000000,[],[(16381,v7),(15607,v7),(12241,v7),(823,512),(v3,64),(79,64),(43,32)]),(0x27ed7c9bd1ef592a4f72e98e7259d7484c7,6122,0x4fcaac075b5185468cdae80000000000000,[],[(6121,v0),(1951,v6),(823,512),(v3,64),(79,64),(43,32)]),(0x29c0819786021d63adf,343,0x52fb4aa855000000000,[547],[(v3,64),(103,64),(79,64),(61,32),(43,32)]),(0x7eb106581c3fe8b4db735a38eb,8588,0xfd3cdabddc14b5e00000000000,[],[(v5,v0),(313,256),(257,256),(103,64),(61,32)]),(0x3736fcfed02ab006b4027f25cdcfa1bb380d0de53b7,v8,0x6e60b27da4fc7fdc4874a0000000000000000000000,[],[(v1,v2),(40063,32768),(v5,v0),(v10,v0),(1951,v6),(1531,v6),(103,64)]),(0x4074957ab3e429d1f441ad232f49471df0ccaab,350253,0x80d9e58af6793ac9531e4000000000000000000,[],[(v1,v2),(v5,v0),(3061,v9),(2503,v9),(103,64),(61,32),(43,32)]),(0x101dae5ab685607756f14c6e79b82aab,7385,0x20367962bd9e4eb254c7900000000000,[],[(3061,v9),(2503,v9),(103,64),(61,32),(43,32)]),(0x39f04f88ddcadb6892a6d001d6203465d9f,v7,0x73ce5ef0f03f798efc48000000000000000,[],[(v5,v0),(v10,v0),(2503,v9),(1531,v6),(103,64),(61,32)]),(0x34f2e9d4a22314448f1bb630280372bdb3b,6122,0x69d44b46bd5bfe91a84ddce000000000000,[],[(6121,v0),(v10,v0),(313,256),(103,64),(61,32)]),(0x2f61031da82c84b5ae31381d4baf055f5449f399d5,13184,0x5eb4b5b4b220ee50593c6895c58000000000000000,[],[(13183,v7),(12241,v7),(v5,v0),(313,256),(61,32),(43,32)]),(0x234a3c15e07312706975787ee9,1532,0x467ca8caccb328f30000000000,[],[(1531,v6),(313,256),(103,64),(61,32),(43,32)]),(0x11c44ff659ac633f2b008aeebd158d8b,4938,0x238227737845733a8986620000000000,[],[(4937,v0),(2503,v9),(487,256),(43,32)]),(0x268808c3cf1928d24066a6e657716479490853f85b41c10917,v8,0x4d06dc7e172402faa5d69571f9c80000000000000000000000,[],[(v1,v2),(24571,v13),(20023,v13),(15583,v7),(v5,v0),(823,512),(43,32)]),(0xebd861d04729b3f0998399ae0633,5007,0x1d7426f1fa36152259d0000000000,[],[(2503,v9),(823,512),(487,256),(43,32)]),(0x83eaa2e929cdb0a022179f2eebbe105,3062,0x107976bbaf7fa517d981c00000000000,[],[(3061,v9),(823,512),(487,256),(157,128),(43,32)]),(0x339d59a728aff7fc3bd,158,0x666e3027c8ec0000000,[547],[(157,128),(103,64),(61,32),(43,32)]),(0x15a2b9b1621b3209a38824d5e608f5c2d1a93,107672,0x2b40444ba93aaea189db20000000000000000,[],[(107671,v2),(15607,v7),(v5,v0),(191,128),(v3,64),(13,8)]),(0x6df8c414004d6774b1e2997a32c49b886a44c57c5292f28f1b7227244b2d113e3,36874875,0xdbd7cb86505236ad7aa0e860a7895b73fc42c0000000000000000000000000000,[],[(v15,v11),(776221,v11),(499423,v4),(v14,v8),(v1,v2),(313,256),(43,32),(13,8)]),(0x26fd1d66a2320579008b0a67f8bd0f38e1008b5f45024b,388112,0x4df0fb7c2a9b17f21af6dd5d0000000000000000000000,[],[(388111,v4),(v14,v8),(v1,v2),(15607,v7),(313,256),(43,32),(13,8)]),(0x695667113da7ce7a142f87b829e206a3681943a05,262112,0xd293aeb2475aafde019d000000000000000000000,[],[(v14,v8),(v1,v2),(15607,v7),(313,256),(191,128),(v3,64),(43,32),(13,8)]),(0x867b4740b59dc75e7c7e4f4489aacc0948b798dc005ace3bdf,539530,0x10cd6f5bdaaf883ff4f9f791c80000000000000000000000000,[],[(v12,v4),(388111,v4),(v1,v2),(107671,v2),(16381,v7),(1951,v6),(13,8)]),(0x374c5b78069bf544f5056f139bd83,11863,0x6e896399db415e800000000000000,[],[(v5,v0),(1951,v6),(313,256),(191,128),(v3,64),(43,32),(13,8)]),(0x2fa4ce0911161bea16574b8a1662a3027d231331442ef1c2dd16b626649a3f,41242469,0x5f3e75d293792a43066439f3f63313c7300000000000000000000000000000,[],[(16777183,8388608),(4194271,2097152),(524221,v4),(v10,v0),(2503,v9),(191,128),(v3,64),(61,32),(13,8)]),(0x2fa4d42d506ff34884b3a4a53e9bf0149715baab113efefbfbf531a1,23851657,0x5f3e81ba63b076b9153b5c9b61c68000000000000000000000000000,[],[(4194271,2097152),(v12,v4),(524221,v4),(v10,v0),(2503,v9),(191,128),(v3,64),(61,32),(13,8)]),(0x17d279597c6c3c87549b8a9f8b2826c0bbe63f359d0181,524222,0x2f9f58acde2eaa73dfd79e398000000000000000000000,[],[(524221,v4),(v1,v2),(v10,v0),(2503,v9),(191,128),(v3,64),(61,32),(13,8)]),(0x1fc251ceb506ac4144429fd464c20771f9204b5dbae3c3eea431e53f,1783306,0x3f7d32c1d72374191f304f8594c09800000000000000000000000000,[],[(1397761,1048576),(v15,v11),(v14,v8),(v1,v2),(2503,v9),(191,128),(61,32),(13,8)]),(0x17d33de853baca362a90448457a8937f8a5a4e6d25eceb,v11,0x2fa0e19c2376cf080bda00000000000000000000000000,[],[(v12,v4),(v14,v8),(v1,v2),(v10,v0),(2503,v9),(191,128),(v3,64),(61,32),(13,8)]),(0x2fa681c577ae43621d8cccba48e8701c22b821315,262112,0x5f41c33846ed9e1017b4000000000000000000000,[],[(v14,v8),(v1,v2),(v10,v0),(2503,v9),(191,128),(v3,64),(61,32),(13,8)]),(0x219dbebf0361eeb45de99ab13731f73eb43c8ba16177c62a5725fc0b81fef,54627007,0x43339f8e236bd462e9d941c9afe28e0000000000000000000000000000000,[],[(2096893,1048576),(v12,v4),(499711,v4),(388111,v4),(v1,v2),(v10,v0),(2503,v9),(13,8)]),(0x10cfeefaa599998a9a3d504d14ee422aadc60a9440e84064125,681524,0x219beb971217a13cf3db8e00000000000000000000000000000,[],[(v12,v4),(499711,v4),(388111,v4),(v1,v2),(v5,v0),(v10,v0),(2503,v9),(13,8)]),(0x134139e030b81d16eacf5e90175033deedec83af5aba668ac2d,581006,0x267dedf3e87aa0e16d451024800000000000000000000000000,[],[(572311,v11),(v12,v4),(388111,v4),(v1,v2),(v5,v0),(2503,v9),(61,32)]),(0x13544cb104c66cf0a50c7efd62b9484975bb8ebf980b10a5dc3176865a82a54c577c8edcec39c80b,1023176485,0x26a41375335b6c353403ee1314faa540ce37713f1a3300a400000000000000000000000000000000,[],[(397425151,268435456),(33554167,16777216),(v15,v11),(1048447,v11),(v10,v0),(2503,v9),(61,32),(13,8)]),(0x68724f030e1e662b083c1a772ee485df189677d0dcb358351d5c5d2b1456101773,29177102,0xd0cc2cb161778a70cfeef53f8472c3e03648c00000000000000000000000000000,[],[(4194271,2097152),(v15,v11),(1048447,v11),(776221,v11),(v10,v0),(2503,v9),(61,32),(13,8)]),(0x1a1d78aa82ac639df2c42515ecd0ad91ca4cb993e88a3a6c6cf,776222,0x3434cd72bc1042ae01bf98dba00000000000000000000000000,[],[(776221,v11),(v12,v4),(v1,v2),(v5,v0),(v10,v0),(2503,v9),(61,32),(13,8)]),(0x468e7ae734c6f1f90ab5fa451a64c920c71e86125,388112,0x8d0c416d694e2f29c4a6000000000000000000000,[],[(388111,v4),(v1,v2),(v5,v0),(v10,v0),(2503,v9),(61,32),(13,8)]),(0x5f504587c695718fc99b4912318f8475,64177,0xbe897abc63be5a130000000000000000,[],[(v5,v0),(v10,v0),(2503,v9),(191,128),(v3,64),(61,32),(13,8)]),(0x348d905cdc6aaa151a11d800033bf8d0d3bf,21435,0x690d935692061f0f872f4000000000000000,[],[(20023,v13),(9931,v7),(v5,v0),(v3,64),(61,32),(43,32)]),(0x3a0dffa45ee000562c71063,1391,0x73f9105e469020000000000,[],[(313,256),(191,128),(v3,64),(61,32),(43,32),(13,8)]),(0x16cdc91d655cf2d20217de52dbbac2f126679cbc14ecf77f2ae9f9,603385,0x2d96373711e58d8352ead49f8799a7000000000000000000000000,[],[(v12,v4),(263071,v4),(20023,v13),(v5,v0),(1951,v6),(1663,v6),(v3,64)]),(0xb5c9ce4878c3628b71b04432aee4d15d7f7901119499,135760,0x16b68631ebb52a93142b2337d93000000000000000000,[],[(20023,v13),(8221,v7),(v5,v0),(1951,v6),(1663,v6),(v3,64)]),(0x11dab6ff57423efadfda669e8e413bb1b75791bba3b1b1,57703,0x23b117e4bf831edaa4050e91f694000000000000000000,[],[(50647,32768),(48991,32768),(20023,v13),(v5,v0),(v3,64),(43,32)]),(0x652786b7d77b4da86d8dca82e2a2dd761f,9309,0xca31d22fe47f4fe3358000000000000000,[],[(v5,v0),(2503,v9),(1531,v6),(487,256),(v3,64),(43,32),(13,8)]),(0x171a09b40dc46fe89d3089e6f8cb21a3e6d2d24c1f9bc525337d90d30da33,1517056,0x2e2ea981500eb61b7ac4694ef35227b96f600000000000000000000000000,[],[(v15,v11),(524221,v4),(v1,v2),(6121,v0),(487,256),(313,256),(v3,64),(43,32),(13,8)]),(0x171a0e08f0661cfbc29fbe64ec7e0dfb8971fc117edf0cef05ea61ef,620021,0x2e2eaf4725f79ada6e1fb712ea348500000000000000000000000000,[],[(v12,v4),(524221,v4),(v1,v2),(6121,v0),(487,256),(313,256),(v3,64),(43,32),(13,8)]),(0x2e359f12f50afe33962f8697e03411ab26dd5da0ede1e221d1b,v11,0x5c6058a92762baa360034640d80000000000000000000000000,[],[(v12,v4),(v14,v8),(v1,v2),(6121,v0),(487,256),(313,256),(v3,64),(43,32),(13,8)])]
private def hs3 : List Hole := [(0x171b9110419936e43328ef276e420d9e1bc6b965bb,v8,0x2e319de182bd733d49ebf280000000000000000000,[],[(v1,v2),(v5,v0),(6121,v0),(487,256),(313,256),(v3,64),(43,32),(13,8)]),(0x5c715602efb87925137cfdafd76ae6c5bb,7197,0xb8c677860af5ccf527afca000000000000,[],[(6121,v0),(487,256),(313,256),(v3,64),(43,32),(13,8)]),(0x52c6c6aa4408a1e1ca78d4dbef17,1590,0xa55f8c032f06cc61800000000000,[],[(1531,v6),(487,256),(313,256),(v3,64),(43,32),(13,8)]),(0x15f46c5624173bd658761578c622a6d42b1bcc74eeb215d0584dc5,18306,0x2be3185977604c4b1f26f6ca159af3830f96000000000000000000,[],[(16381,v7),(15607,v7),(12241,v7),(2503,v9),(1117,v6),(v3,64)]),(0x4dcfbf2f6860811f0f55d,314,0x9aa16b285e15800000000,[547],[(313,256),(v3,64),(61,32),(43,32),(13,8)]),(0xd12d9247789d4b7,80,0x198865bda4000000,[137,547],[(79,64),(61,32),(43,32),(13,8)]),(0x521ab5f92a3a31244fd4ca9,13501,0xa41f18cb61ee80000000000,[],[(751,512),(157,128),(v3,64),(103,64),(61,32),(11,8)]),(0x2cf9654cf7cce629b53e0387a5a0e3,137195,0x59e8197a31d4dcfb00000000000000,[],[(16381,v7),(823,512),(157,128),(v3,64),(61,32),(47,32),(11,8)]),(0xb3ee045c138482dcf753a60a5f,29267,0x167aba345e18280000000000000,[],[(v5,v0),(823,512),(157,128),(v3,64),(61,32),(47,32),(11,8)]),(0x1bfcd5618c2dbe423c9e7,712,0x37df02fe6d98000000000,[],[(157,128),(v3,64),(103,64),(61,32),(47,32),(11,8)]),(4546219773095,32,8430316683264,[137,547],[(31,16),(13,8),(11,8),(5,4)]),(0xce0bd50a7e80bbe1b73bc8e13b44e29b63,480370,0x19be73ab37dd3e20e000000000000000000,[],[(v1,v2),(37591,32768),(v5,v0),(751,512),(601,512),(61,32)]),(0x59d1128a660b85cc0f05655,6314,0xb385d8f8a43c50000000000,[],[(751,512),(601,512),(v3,64),(61,32),(37,32)]),(0x7f7a182f582e2bcb93d41e1,3079,0xfeac042b248530000000000,[],[(853,512),(751,512),(v3,64),(43,32),(37,32)]),(0xd0a95f073cb4ea2573,317,0x19fd1e6a2b800000000,[547],[(v3,64),(61,32),(47,32),(43,32),(37,32),(7,4)]),(0xe53d0e2591fe73089b4f1bd0a43f05db74047edf2d2bb77,745232,0x1ca4434764504a84e5f00000000000000000000000000000,[],[(745231,v11),(v12,v4),(149503,v8),(v1,v2),(v5,v0),(v10,v0),(223,128),(v3,64)]),(0x1428cb4d1866e4ea080e207317f6e88dbf6ccf25d19,v11,0x284cd57e745b94f0000000000000000000000000000,[],[(v12,v4),(149503,v8),(v1,v2),(v5,v0),(v10,v0),(991,512),(223,128),(v3,64),(47,32)]),(0x8d64d7963bff11532b1ab01729ae7,50483,0x11aa72a0a339ae0000000000000000,[],[(v5,v0),(v10,v0),(991,512),(223,128),(v3,64),(73,64),(47,32)]),(0x65d191601ccc169b5af302354816df4c03add,149382,0xcb8af603d64c0505280000000000000000000,[],[(v1,v2),(16381,v7),(7927,v0),(223,128),(v3,64),(73,64),(47,32),(43,32)]),(0xcbad14aef614b51fc9771bfcb539f,13268,0x19722a51cd57eb6000000000000000,[],[(v5,v0),(7927,v0),(223,128),(v3,64),(73,64),(47,32),(43,32)]),(0x7746585e2cb06ad81f23524c5bb6fe6360f5849,35031,0xee6f0984282d8b27993c9000000000000000000,[],[(16381,v7),(7933,v0),(v10,v0),(1783,v6),(v3,64),(73,64),(47,32)]),(0x5bb48a1fd7e367be041ba830c1,3968,0xb73b3fb7bac16c000000000000,[],[(3967,v9),(1783,v6),(v3,64),(73,64),(47,32),(43,32)]),(0x7b2f4934734b91cc931d433c32ad,6222,0xf6379d9ee2f3e920000000000000,[],[(v10,v0),(1783,v6),(191,128),(v3,64),(73,64),(61,32)]),(0x124dee3cecfd6d0f7d93dc5bf47b6ef751671aad358d,149504,0x24977f8b410395940868000000000000000000000000,[],[(149503,v8),(v1,v2),(15607,v7),(v5,v0),(v10,v0),(223,128),(191,128),(v3,64)]),(0x8061eccbb8634dbec06eb20d23d7b44bbe92273,v8,0x100a4cf36624a3c2a50000000000000000000000,[],[(v1,v2),(15607,v7),(v5,v0),(v10,v0),(223,128),(191,128),(v3,64),(73,64)]),(0x10d8cdc19c6b3c914724876e431aac9b,11508,0x21acea823725f3b00000000000000000,[],[(v5,v0),(v10,v0),(1951,v6),(223,128),(191,128),(v3,64),(73,64)]),(0x4362e465abc73362fb2a96ca11c3,14665,0x86b3aa08dc97cec0000000000000,[],[(v5,v0),(487,256),(257,256),(223,128),(v3,64),(73,64)]),(0x25455bfaafdb8710540e7a8eb8bdda13fc347,42643,0x4a818cbd9bf998cbb99000000000000000000,[],[(9343,v7),(v5,v0),(1783,v6),(1531,v6),(487,256),(v3,64),(43,32)]),(0x232c66ebd62893bda16c33fe89471a7abba3758aff0e5,210811,0x46507ceb9d2831041b727710000000000000000000000,[],[(v1,v2),(18541,v13),(15583,v7),(v5,v0),(1783,v6),(1531,v6),(43,32)]),(0x3e29d6e577204d3a1619f50bb0860e21010a7,15584,0x7c4305e811497c34365c00000000000000000,[],[(15583,v7),(v5,v0),(1783,v6),(1531,v6),(v3,64),(73,64),(43,32)]),(0x4158c817acabcdf41a7c68e5065d7156da855,16382,0x829ff32fb6717c7c67cbc0000000000000000,[],[(16381,v7),(1783,v6),(1531,v6),(487,256),(v3,64),(73,64),(43,32)]),(0x70a34d7ba96d85c2e9c647a3108ed8c83ac4607bce93,v8,0xe12b909f15a750d5d617d30000000000000000000000,[],[(v1,v2),(v5,v0),(6121,v0),(v10,v0),(487,256),(223,128),(v3,64),(73,64)]),(0x25aff53a2680fa3ed41f8cbcb19a0f9ef9ee5,v7,0x4b539225a9be0924fe9c00000000000000000,[],[(v5,v0),(v10,v0),(3061,v9),(487,256),(223,128),(v3,64),(73,64)]),(0x23b84138cd7f36eb9527caadbf5e4b9fb6878de6b9ebf603,207004,0x4768100c3e2d7d9f152681c1d20000000000000000000000,[],[(v1,v2),(12241,v7),(9343,v7),(v5,v0),(487,256),(223,128),(v3,64),(43,32)]),(0x164135e086088b685de8dfe7c4b0563339419f8f131d16fca7c3,146209,0x2c7d22a501e92409994057d6de01f70000000000000000000000,[],[(v1,v2),(24481,v13),(15583,v7),(v5,v0),(223,128),(v3,64),(73,64),(43,32)]),(0x1dc9d10dbe507de3251bd6ebeebeffe994f10e2fa31d,18078,0x3b8bd1c4128900dda55d0ae3d1c00000000000000000,[],[(15583,v7),(12241,v7),(v5,v0),(223,128),(v3,64),(73,64),(43,32)]),(0x1f5054ffc2ac02f21ca4957cc9796225f941acda5577,17111,0x3e98666578ce81edba05200c117c0000000000000000,[],[(16381,v7),(12241,v7),(487,256),(223,128),(v3,64),(73,64),(43,32)]),(0x29eb7251c0f2bc60f58740273fb569289e713,v7,0x53c8c4b243978f31ccaf90000000000000000,[],[(v5,v0),(6121,v0),(487,256),(223,128),(v3,64),(73,64),(43,32)]),(0xe07074ef08c41b7d1c781879f3ba65,3062,0x1c07483da45e86611d4000000000000,[],[(3061,v9),(487,256),(223,128),(v3,64),(73,64),(43,32)]),(0x144176805cb39ad0925,128,0x2810e43903100000000,[137,547],[(v3,64),(73,64),(61,32),(43,32),(7,4)]),(0xdf986248c9bd,38,457645762805760,[137,547],[(37,32),(31,16),(11,8),(7,4)]),(11280942365,12,18817671168,[17,23,137,547],[(11,8),(7,4),(5,4)]),(1025540215,11,1568139264,[17,23,137,547],[(7,4),(5,4)])]
private def hs : List Hole := hs0 ++ hs1 ++ hs2 ++ hs3
private def cs0 : List (List ℕ) := [[],[],[1],[],[],[0,2,3,4],[],[6],[],[],[],[],[],[9,10,11,12],[],[],[15],[14,16],[],[],[19],[],[18,20,21],[13,17,22],[],[],[],[],[],[26,27,28],[],[],[],[32],[],[30,31,33,34],[],[35,36],[],[],[38,39],[],[41],[],[25,29,37,40,42,43],[],[44,45],[24,46],[],[47,48]]
private def cs1 : List (List ℕ) := [[],[],[],[52],[],[],[55],[],[],[58],[],[],[],[],[62,63],[],[64,65],[],[],[],[67,68,69],[],[],[],[72,73],[71,74],[],[],[],[78],[],[],[],[76,77,79,80,81,82],[61,66,70,75,83],[54,56,57,59,60,84],[],[],[],[],[],[],[],[],[93],[],[94,95],[],[97],[98]]
private def cs2 : List (List ℕ) := [[91,92,96,99],[],[101],[],[],[103,104],[105],[89,90,100,102,106],[],[],[],[110],[],[],[],[109,111,112,113,114],[],[],[117],[],[108,115,116,118,119],[],[],[122],[123],[],[121,124,125],[],[],[127,128],[],[130],[129,131],[],[133],[],[],[136],[137],[134,135,138],[132,139],[],[126,140,141],[],[143],[],[145],[],[147],[]]
private def cs3 : List (List ℕ) := [[148,149],[150],[146,151],[],[152,153],[87,88,107,120,142,144,154],[],[],[],[156,157,158],[85,86,155,159],[],[161],[],[162,163],[],[165],[166],[],[168],[],[170],[],[],[173],[174],[],[],[],[178],[],[],[],[],[],[184],[],[183,185,186],[181,182,187],[172,175,176,177,179,180,188],[164,167,169,171,189],[5,7,8,23,49,50,51,53,160,190],[191]]
private def cs : List (List ℕ) := cs0 ++ cs1 ++ cs2 ++ cs3
private def ts0 : List ℕ := [0x6cc586a44c256656288b2850f969b580afaff782d2d5000cd057438000ad8e800b6b04a8ead00503a7c39ba00cd002d60b6ba0756db4d3a14000e000935310dd35d00053a074e8036e81cba0e803a3a77428019110b352c53414d006ead7400164d001343cb5f0000a6a836e802580b3400d0b0dd0af8ae875400162ba00f83a62362ab14b6f00b68a3e1f1a050e80168d3874068dd000,0x15d0ebbacba0006dd03d7682d740a01d2dbc5b6be03a768005016d5aae94d057c3ea0756fea2d00beda01dba005001c01da178f5ba00ffbe1d57c0057407d6ba016ba0ae87540003aa5740e96da00575e85500eabb6800b687c0b68740b4ebd0a000002d7c01f1f2db40aeaba2de2d001da03a0037780747cae8e874e85000e0be9a1df002be2ba142ba1f003a3e574afb80077b5c000,0x6486d4c58b37405af8002b16a2ba1be02ba0746ce85346e805eae8140367c3da75680074016a9d2f1ba16aba0005815b334016574d015d5740b5f8747aa00017ad740168b4e9d3a2ba3be001d3d743aa00e874b45a0b5540074b5d0ea8b554000ae815d2d7400006c58d1a6e8000dd52e8014696874b41a5b5d00006f8f5d0b5d0005e2de0380d96034aed16de3a0280ae9d5bddd01f550038000,0x9209122b5601b668014b0e9d16d1402d68acae87c0e8bdf0ead00a00d5343db4074e8019a0eade000192414346e81ba1d1d56e803ee005adbe0057c70069d34df0000b4b00ae8341d3b407c2da02874db600edb4005743ab47c7400ead74a005ea03ab79f00bc7401c3e03a681cdb070dd0166e8005b40,0x5906d9829ae801d0ed0d9217be000fdb401ebad9a0015be19f3743aaf8000d9a0754f6ba0386cf43eb6816a82d1a5a03a001d33ba2ba01d7fed016a81ce800754e8b4778ae80b6ba02be28ae87057402da2d1d0bd5d0742cae800147a0a000ba0ba5f06e9d5b6f0000036681680029ae800,0xb444904903061a2d1740961d2e83a685a0001242b2c1a03274ead03aa003acd0074f96be02f0066850e95d0e80005032f800b61459d3a7c000acd068e95b2c0000a5d06ab75d00375d015d575d015d734000001ed140574341a3c000c9131695d3ab69d5a68000076ba002d6dd005743a0eaba05b5f00e1ba016a8b56b8006d9d00aa0acba014d53c1a600334740016574e8b740a0374f68e800034741cf06800,0xadaf3aa5d0002d76a82974005b0b5f1405be06ea807785550168ed50b79ba0af801ba1f7543a000d9a2836756af05b400dd576ba00701bc282bb41b660ad56d0e874074aa74f42a8005b598e95400bc7056ee56ce86e80367437c0ae9d02d3d1696ba000e943a00e873a0574bc003aaba600,0x3fa5f002f0d740ae96ab7402f6a2b372d3a3aba00b68755debe07c5e00aea8af8eb68b4505a74b40e9ebe00b45754555743a050015d7402da2be05b474ab40003af80cd2be003a575f416de5005159bbd50ae8ab54b0e8140e8e85ad5d000b5c0002f3636516be00e858dd00ed6e800eaa80bc00e9d14b3406db00e8000ea96b747540140163a2c7806832f82d34d0036347780fa81cd06800ae875416d50053428b58a3740eba05a1d341d15d0b5403b474002b20c90a681740000b5874cd00536f8d0065b106caa80321e2aba1d3740fed74003aaead005b580eadee9d0001d577807ae8281f5ae80000355b3401c0e9795d501f87402d74074aeba1d5b5d00000076cdd5a001403742ba340143e140e9596000,0x1d0d1595873e5a6805006a8dd056d4ba00754dafb7c0000e9a02be0001b6ae80b79d1eb2cba00b5d7400e9d3a7416a80e80374015baf800017afa0f8746e83668aed001d2da03a03bab5d00eaba2da2ba0003d658056eb54d007747405036b41d28006e9ba0003ab7d17806681d0017ab8aedadd00000,0xae9aba0096165016d5aa68029a07ca6874b4003b436e87402b1f61b5a07478f4002ba0eab74374ef800015ba07c4636ac2b2af3a00b5d02d7415d15d1d2ba01d574074b4501f1d000b6a80e801fb40b7ab5ea2be000ad8743e7c1cbd4007cd8d874680374016f0a01d1a08745740001595914d9c386dd002b1ba15b740032c0755966180eaf75d7400bc001f75df003816856d0eaf056c1d2b742d0500cb0074686a46a5ac52bd03a0e9d01d36e80015b2d0f941682d5e74f6da0fc00b6f0140035b7400a0acd00eba28a00b06e8074adba07400,0x64890162355d032c0034c6a856d81b6296a0193403aa5d005f15d70002d8ada815b50d9f55b4d00002e86cd16d340001ba16d7400b6b74003aa698d307c7c000aeaf03a6583da57401cb5f81d001d361c0dd5ae80074e80ead7c3a75681d5756d05b4515d1401d000b5d534059d000000,0x15f159602d36802cc6cc74aa2d140ea94d15d01b7407400a1b500ea8ad983aa52421b1ad561405a56c2d0e8169d0287400b35a02cc74b2009206b0255a801d03e52e83ae82807dd5b5d2d0000e003637452d8374cd0000016c037c3743a3569740000069cb3aacd1d00003a6ba002df029a1c0749a0b374000d1a5ae80ae801a5068f8a280b59a07475402d740bc3a5a0016807685add0076db809ae03d5740df0fba016d329ba02ba283940f1d0aa1ba2bb80d9b055ad43e01b60cb00a02b2da06b6001231616b0e3a7c1d1d1d00ea816b7401ba00163658073a3a3e51f3803f076cd000b5d0b5d74003b40074ae8001ba0e800f40,0x122a2c1b4c317414d16adb000df001b0d9619a19a1b3403a00056a5b4d00eab66801f0028ac5d03ea4b05b6815d002f75ba0006e80695d2b740dd15d576d000000a5d01f6dd0000017c076d6e80032e805d0002686dd01d9a03a74bc06680e9d192c1d2e80eaa8029a3e50005a3346f8074f85038b47a3ea3a742d574050dba3a0000e01d71a000,0x1b31d161d53403a0258a687554016680a59ba02be2b61d0d0d15be00eeba0000e95f01c3a00058cb050d8e8fad76800346e83f5983740eaa8eadbc01ba0ae80ae8503800029d336803ef9d16d0e800036599a002582c24c74159a019740eba0eedae8003b5d01d400ba75402e8574b4d000282ba0005d04d1be05d0ae9d2da000002bdb4d0a3800,0xad46c6ca06995d0eabe003e74e1c0d88ddf06a0e968bddeba074b5d1eda0016ba001a3ae8f6d000b5d000515d0dd016d03a75007b540b42c732e5e5aae801ba0e8015dab607b42d3a7400e85742d0e8145b43802cb40929a03a347c0a0e4c2c3da28d280e2d6178acde001ba01d0add00,0x2b6b5d03a00eb1eabe2d7c05e7bc007d6ba00007eb7400cd15be01d36e803ba5742dabd6816d0ae1d001682d343d66802d756f05bc5b4aa00005bc15d00017d75c6cb457407a0e9d3a5bc2be0add05abc0a1401b296d005ae701eada0e8aed00001dac943a0e9d163a7541f500092868000b16ad29600aa58001df780774ae8b55d0af81d3bc070000e1d733403a00,0xd94cadd02ba02e853437c37580dd7402dbdd3a6e800e8e95d0003eae8000001d1ba29b41d740016974016e815d2d74007402db45745ae80af85b45a0ae85002be0cd0a07ca015ba28a0bc74f03baa02f76d5003b6f00a1de1ebe00003a3a2d65d00074d9a03741d5ae9ba000014dd0cd00169f740740ae8282f1ba363e028024832a366643a3400a4ae8edd740000278755be06f8fe80056df00dba0756ad057401ba16ba02d003783b582ad3adb4015d000b6ad74075402d501d00a0d7c0eba1d3a3806e9d5037402ba1dd416ba2d3ae805a01ba740bd6ab7414006e82d00,0x2d8652e805668eebe006681aadd34000000ba5af8000d296303af6d0576be0053401be00acb0550e801a5741406c74a6802d6c36ab5d6802da16a969f0e82ba1ba0edf007d45b41d2bf05b5d3e00dd002b6e828aeba0016f00052c743a6dd0074ad79dba050002ba740b7801cd1de0bd5de0165743a00b6d036b4003ba7540bc00fed0d0074b4ab4169dd0e8a282bbdf00a000,0x5658edd00d1ed074dd740076e80aeafae815d06e83a00007c006f8af875d0bc6e801d1f0000da8e974052dd01d6680bd7800096c06e95f001a3a534b5d0005e0001b42dae83d02f57cb6d03a0005ae875403742ba1f8bc05a2c169a07b78000e8dd0e8068000b5d02583a3aa4f00ea96e8000050,0x1b5e059d0715b0e856e85143a56580e0a5a80366512412acd03a01baf80066b74007ae801d61599a0d5add000add000b6f3aae80003cf6d001d740b5d000b1d5bed000a68159068742d29ed0e8363a3a00e9c7b4326c0e99a000e8e87b41dd2800f5d0005b54747c074f87a6800cd07a0d0d000ad8e80005f43bc02e829d00f1d500bcdad07556bf00dba00197607561a00,0x2c755d74000795b2c0a0b68754add50dd005a5ac33400d574002d7c1d05f5ba000ad5978074d005a3340f8e8745e756dbc0002d7474e00e3741d36e80eaf5aa002d5a2d005ae8000015ba02be072daef00005ec3632c05d06e80029b2baaaa1d740068db5601babc07468bd5d0fed1d3e0015f7ae80074000001a56e80be2baa003a74eb9d00ae9c5b7f5a0000a68680f838282e83668add0015d5e03aac03aae81c06486162d3e2e8b401ba6800d3801c0,0xacd756ba0002ce99a0e9f3b6e803800ae8d37c00b6b34003a1a3c065ba01ed34001416965778002ba036dd017deeeb740d16ba1d500000015f5a16a9b7406e8a281ba1c1a05a50001ae80cd0a595ba02be15f0aef03a0005ae80dd03aa00a79d5b40178e974016680dd39d00e9c014ba0e9a0eaf0007fdaeabe57429a0e9da00007400070e9a3e00dad075341d00005b42ba01d1ba2daaed7c00005b55b60ae8a0076ba00007d40,0x52ce9d03b61b352cd34dd000052cb74003edf0ead6e9d02fae82be0000bc3a5a6ba0036ba016f1d5b68002f0015d740a000000a6824d01bab697403f7417de2da2d5ae8000ae806e807741d1d5005007c07400af83aa174d0019a15f1d574ba0005aef00bc5fdf0ea80015d02b7414de0ed740b4d8002faf815d07474b5f0747401d00380e000a683b4140574eabe003e0140,0x192194996186c920002cb0324b34000069d0d3747ddc00755960e0a5d000732c658336800e9740192c0cd15d15d0e9d2b74000068e8696ba000e8695f3aa001a5ae857400756b7400038057c38001bacd000ea9a00e8003c2c6c06c96cd0000ba068695d0ae801d52cd0029ae802e8a0ba2a817b343743efd400740756f02b65742874b4000002c34197402e9b745ed961d000000744d00d09161658000342b1939266806a1bea0175b340001e70125a0292c00074740ddf6800e81b32c0e8bdeba280ea8a59c1d1a02d34a5ba00dbc15ba0fc57c1c00000acd01ce8029a03ac2996000,0x2cd9e002d981656e82dae80016be1d01d3363aa0d3e1df0b6ba0003a5f6d0000f8eadbdc00ae85aa7b5c05aa0b69d001d37c050052cd00dd0b6ad74002ba706801f74069fdb6816ba07540057400763aeb680074b5d003a3a5a563a1405b68b42f3a05e74002de01ba0756d01d3d2ba0742d51d0a755d01783a02d516d07400169694017979c000,0x3a745b45b6da0003ab6bb4007efdb403ba5a169cb685743ab7802ba16b8141ef57405b40b685bddd5b4005e2de2f05b45a0007474687747b405e169b28bc57405b45a03da1f178002ba17be000bc574a6877400e95d0005bc5a0000aed06cd000b6db47742d1d3fb45a0074e8743f740e0b54000000,0x575d016adae80b68ae8700dd0eaead740000ed07696ad0eaada016aaba00b55b340016b8b4ae8ae8002d2af0015c2dbc5eb6bd1416956d0a69ba003ab6d0000075a55eb5d01d000e95ade7407016d0e8b4e9b015d1deba005abc5a7403d6e802e83b6d005b5d01d57c05ae9d0b5403a00159a05ae8a16d1403ab42d5a0016ba17802d3653a07756802d2ab67500e16955d0b5d0016d1f0a000,0x1dabd6bba000dba05b469d0ae800e68bc17d747016da06c159d0b782d1a500755d505740754b68a2d5140574015d0b4017abe05be817bba1d16d0a7c007a76e80ae87e5b41f28f68001c5aa002f16ad57401d1d1782d5a7b78017802f5a1ed60ad8b56a805efc02f3a1682d5ae169d78b5ed140b5cb56870e945ab54282d501c05ee816969d1d02f05bc00b4e83a70bce80d9d5074e7547abc28f7852d02d01400,0xefde02ba5668007474af6a8ae805f6d00eada2d00eaf575785eb42d0005bc2f72ba1ed0565a0e9d14b4b7800b5ede0500b474179ede01d00b474179eda01d000bc3b4017ba3da169d1d001ef074e85005743d7401d3a16b36140e000b785742f3a07f69b3d00ee9c5ebe8740002ba16da6cf4002fa16aba16ad5a01d3a8000e9c0,0x5a778a3a7edba002b778003d74005740e9a01a3e3aae80af85eeafeea800000f5687d6ba029ef05ae829a15d0e9d0003eae97dbc00166e80a01796f01780e0f96d74001b662ba05653aa5742dae000ea9c1eba075ae87400002ba29785343a7c4d15ba0003a754ba002b7c0eabe1d5745aef8002daf80ae8755b74003a3a71c1eba0f968000000,0x5ad43a2f70b5a874156d0f8b6af007416a8e8b545aab4057c1ce9403a5b40b5d16adbd400bce800b68bd69d2805bc7416d02da280e38ae83e2d745a7cbc000b55d0ae80703a5b5d00285eae87f7a969d5a05eb40bc0050ad9d45a72aba2ba05a5ae0b4006d4b68ae81dd016af15d02d5e0b6ada015fd0001d2aadaa16816a95874f9680bea80b6db6d00000f6d0ae828b5d05abc000,0xb5ceb8e742d5a28b4ea8b58e2aba2f143d6a2b35179680b5ddf15d5b680005743a075853aa6cbc5eae8af802ba1d3a002bab6bdb4500179b2abf5a140006e81a5740bce8e000d0e8aeba02db40e8001d00f4f457ab415f143a3a07ab6d50575c3aa756f05bc001d57c05b78a2f29d1f38bebe00b682d74005a02ba0e9682d005a35a51568e850b43bc3d0b780e8ae8f5d57c0000fb80b45ef4ae800b55d01edfc00037680dd0ead5aa0000,0x2da2f0b55aad0178b4ed169a003db5d000bcb782d5e16af2db4007a742d700bef2da0003ba2ba3a0ae875680e80bca00ae85a2d53e05b680b455be968000eaf07c179d1d16da0eeada0000bd4e8e83e5b400e801d2d5ae80142b62b66c0b4b55d03be05b4b416968e2da2a801c14d028b56d382da7169d696d02adea5bc0007b783d1e81c0,0x526dcc56d415b3a01d0746c1f02ba2ada0b7801eb740dd0ead02d55002aa86c6f42b5145a57c0e9d07b6802ba16a80eeec3a345bc00fc02b2b63a145743be0e80bd4d0a0aeabe0034e807b6f057c5aa016d0e81d5002df40fd1eaf55a74179d000ef81d575d000f6d55a02baa7415a957b807545bc3e02fa3d5ab55d00e075417ada0b4e703745b5416d514287af68ae16945a515dc57455158cce9d07a16d05ac51f0f6a855e000,0x5ae874154b0ae87dc033407429a375400d06e802b74015d06e83d6e8017de7016a803ba7c0af838076c1d33a0747c0b6ba1d07400ebb1d28d0074dd001d5bc053e05b54505b41d02d3a7b6f16d0001ed5b415d03ab682da0005aa5e374179680757578750168e2f55e07474740bc03a742d00,0xe999ab0d5a86d54d58acc73aa6cd0005745743db5d002d3a00036725801a16baadd00002f5745bc01d2d1d5e005742d7c50747400b4eb6d7400169eb8ae8ae816d0b4502d015d14bed74002d7c2d5a00af8ae85a05aa000b6ba00aab540b68562874bc71d02f1780565f45aae87057c0add30f69d28b400b68000,0xe9d55b0b595d005a3e7f41680b6ba00159d1e0a774ae85a038ad683a1d6d05e5e5a02da16da0be80143aae8015f281d2f16ba0168694dd00756f02daa0e8503a7e00b500f6d05e39d395d15f00b6a8ae81796a8a005742ba1a0b6d7005742ba68057401f0374280563a0bc5743af41782dae16ad0e38beb800,0xa5865e745b599816ba0057402d2d32bb57a2af00da96d0f83b969f806c534050d83d741e9a0af87ce800b5ba02ba280e8ed0b78037400380b556d0ae815d000eb06c482fe00cb0068cd0ea802ba1eba02dae0179d502b72d39d33aa0e8e800eada701d1d1a05ab4000162d7414bc5ae8156800,0x3642ab1d31ed15e9f3a0e0bd6bbbd2abd05002dbde8dd05745e000b6bb85a75e03d7ca0a01ba1da05a742da0056ce82bae01b1550e96d0e8014165743abc07b40eae8f68168b416f0057453a8b68b682f73d1d2f01d0141d51d3da0566800553a7c16bd7400b54016af2d141d0aa74742bb40b545003ab5d70ef00b69d001cae82b2b1400,0x1ed7415ba005aae8ae8b68705b543fabcdd05b45ab680bc0ae802d0002b740b6de074ead66800074eabe000f9f3a75680074e83a7740a2ba2da05a0ae83a3a00179ead6e80bc05aaeaba00f8076855741d3a007ac5e16ba02f717be01c02b740b5d02f502db4b400f8e87b400e9d4017ba705f42d7c0034006e87680e96d03b401d1da05f5d002ba0fc02d53a1a3a01d1da002d3400b4eea95d075681f2de000d958a2d3ba0740d2a82f2da002db583400bc0,0xd61da06ebe003b415ba19a00b56e81f5ae8000c92c03ab5d00324616340d00da85f4f9436651a0740001d3db5f001b340e00b5b60af801eb16d60ae82d61d577c3a01d5ab40032cd017ba02d7c0ed154505a574dba00a2ba2f55ea686680014eaba0032c00960ba0165743aa03407434a1d2daa0ae2d0f8016d61d02d3a677450e969401eba2da02d5a016d5b47578af803a7a02b003aeb50b6802da069f0007b68a2d3a5e007474b545745743a0505745adba0016f001d2be1d00aaa1d2ba1eda1c1dd00ae85a02d1d51d03aa3a0e80ea9455aa580700,0x1cb2f0d4e8163a7414e80b034683a7c015b0745743a03e1d1d077c1f3a3a5003a6d45a65a3402b340a1ba1680ae8b6805a557457415f015d034b5f002be179b5a0e9eda0074f6d005741f1d00f40501d2daa0016f15d2da003a5a006cb5f0d57401f2da0f40143634b7803e5a01d2baa1ba02da000,0x68ba05741b29a1c00d519acb000cba0769a00d5745ae815d06f8000074eb9ed15f006e86cd06cd0005e74ab4e8071405a56409601d1a29a16aba00052353e160e857400eb805af8d2b2f2f51680003743e3a016ba5343e34a0015960add016d14001491a95d1400e9578ba029ba1d3a0756da002bb40eba36580742d740b68a3864741d1d381f1d074ae816a8b541595d0003a743741baa00d9a0b5740000a1d5501741d0eba1d3a5e01b5a0b2ba001d53a5005757d00f9d050500,0x3aba1d3340074cd002be068eaba0e800b6d01f16b815d06e83be1d0b68b780d01d2b677c006e83a3a5bc002fb4179ed7402d5e0000e9406e805b43e074756ba007af80e006e85ae87b683d005b78000d3dae801dd2d3ae017a9bc16db682d01c0b5a8daad00ae985fc0bc5ae81c1d3d516ada05a038b6a838000,0x364b0e8d2d404b05a9b3aa2ba00001696c0ad9687406ca02b5a5af81d02db41d3a575d1d1f1d3bc00000000594e96ad57680000dd147401fae803aa2d5801d00db1ef00eba00017b67a2f0325574d00f83b43a3e2be2b740ad968b7807b68000756db456e800000b79d5b79fd000280b782f1d2aba03a51c001ba3d343eb5f1d000b5f0a00a5d003a000ae873ae5b42d3aae800074b681ef0bd6ba2de02d7415d5b416f71680000179f576f757400007745340001a1a3674e805b40d3e2df783a5b40e96d341dd5a03ab402d500e8000edfdf0b4d05e5741d00000000074ae81d06e8f80f94b3403ae81f00000,0x3dac0a75dd03b6155af0ae853a5a02b34000af801595db0eb56805b5d002d1d1681a503ae5ac291ab2d0e802fbce800ee947b5c3aaaed03a01783a5005743a380745a0e85743a3de2803e16ab9578d15979457402db402ba16f0b68a02ba15d1f0003a5e0f55d0a168a7df8057416d05ab68168002dee17d016b61c0,0xb1322430e865125209360245598246b5c05341aaed0ef70002ba074cba000f9b7415f0e8eda6cb4016ba15d06d96017baa6da0000126686582816e806cd695ab03af680ae803a3a2ad55b41c3d52d2d15dd285055a52d2db4057c680b6801d2ad5b4070e3bf740ee8001d43a500ed707401f7c1683a2be00000368550000,0x3a6cba002d35b3400146cacd1dba001a3a3a7a0e34ee8050000eba0b5d0e002f279ba000d9d29a1780d0d0d001ed67402ba1edb5d000700e99d52f800eba503af834ed0003615d01d5aeaba00297415d28a007ae002ba3e01c960592280179f76cd0003a3afabaa03a754ba003abc3ae80755ba057c1df0002f00038006aba03a5d001d1d565800d05a3416f05acb0e00178aa90cab4c751d32da02c28b1ba075740550a743a077c0aac5740ae8057c774007400,0x3272de9a00b792c00074e9d5740069d3a668003a3aacd0015f1fada01780af87c747401d1f2b60ae874007cb68574007bede00016d754015d1d2ba16da0b680bdc0050774af85bc280b45b68380059a03e5e2ba01b3401d28ae8500e8682d746cf68aa00a1d2dbc00f85b45e5bc000e8e85ae874e000,0x122212130682c446e244a7450b03c7c019340fc3add00f85ab7415d1d0ba0eba16a802f8a05bc3d55003be80da0016de0eeb7c028003bce9be000a000f02c4ca244668065834eb745b7800002e80d8ba19343b5d00002da32c0b12582934005ae801f3743b69a005f6f00eeba00001ba5d0003c26b02dae86e8006dd37401dd1a3a1400016d06ad03a04b602d396d7400000059a03a6687540070]
private def ts1 : List ℕ := [0x24224466090999332aba0009099558e8a7565b68ae8bd40db032c1ba658756d7c0000f8e8e8596db4000f6ba002d74076ba0000b01bae2b63d1b7416ba179d000b4cd0ae83a5a006e8002d140002b3c01d7068d9f3a015d0eb63402d768a016e815d1f0ebd0f6d740ee801401d0f000003b2430b0741b22cce800e8b74019668ba05a00192c05ae80015d6280ed00091896181b9d1f059665f00036681f1f0a00c960e8d8e81b2d0faf02f006e8000,0xcb0758e59c0f834cba004d075ba0574cd00b4b196ba000016bb5d000e9a0574006e852e800074754ba016bb40536d02b742ba03a77c3a003a7000536d5015baa0f4bc17d03a005bed74e85003a5b780b6a80003674ae8363b41d000d01696a9b740064e8500001d65d002974069a0b79d0003a746c2cb4365575780dd03a5742ba00001d2b3437401d1d52d03aa03a003ad8b56abab400000,0xf6d6dd0002bb5da0002687adf033457780029a3d740e9f0e8e9d574005bc0074b681dd06875ed00af8000ae9d01a3a6e8500b6f00e94562f7407401d1adb5d00283a515d00001d29ba002d755403a653743dae82d7c005a746687559a000695f16d7401d1d5b402d0003ae3a755d1a000b5f5ae80016ba15d001f179d78eadbc7038eff8bc0000f9b60bc74ab568e8169cb5c1d000015d0b5b600015ba2d74503ae81d00016daf80756d7405742f1f28e001f1d5bc1c05ae8f9403da07078a7c00,0x762e8258017c32d4d0007f0ae8d0e9ba000e95d0e875c159ba001d3e7c32c1a65b3400ebe15d074b685002ba1dd0b6be006e802f380000af87cdd2b74000012c1d2b7405743743a74ae8005745ab5ebef680003805b42802d33c3475d0754002ba01f1d34d02d7c1d2ba16d17d000006494f940000,0xa5831d19a06e82de1c296d40eba000d51d53263a270e81d5e0036d83216a1d0002b62f57400076832581d268024d15d34000d3d1f3aa0db34000f8f805a1a50005a16540dd73e05a6c74741eda03d74074ab4b5d015d0e9d28000006b7402d74074001ba0dbe2875ba00575474b4e80b7baa074dba00001d50a0b40dd5ae8015d2f1681d1f0e8006e8b5de2803a5d00a69c00,0x5ae7a740e8ee8bd7db43a002d2f15d00069a8ea8742c3e0ae85b42be0fad005a680b5d05740003a715a8e83e3a074a0ecd0057405eb5d50b402db416f017d0e85a00b69f1f000e9d782d3405aa00ad4b5436652f7b6d05740003a7169d143a1a2ba00b54d005e16d0b4b5ddd16816a8003e169d178e0765340b4d014d0fc00,0x74d9b036add0014b63aa01d741c0beba00f7c05745ab58aeaba575683a0005e6cae80ea8e82d1d3a0ae85740b5783d00b54002f3ab5d0ae874e9ed743a5aa0000000283db4007415d16a9d1ba2b7c2ba74dd0000017dae874dd003ba2d6e803e5a056cd001f3e1d738005ae83742dae802ba0000003aad8b4fd6baadd016da0ae8f6801694e800cb05ae80e9d00ae80003747401b1d1f016f2f83b5c5ee757de2d001d700007aeba00f55c0702de3b6e8056af82d5b40add015d2d50143a05a3a1c00362bab474a7c0ae8576b740015d05ae038000,0x159a0a6ba01d740e9df179f0003755d00cd0bce95d0074b5d149602ba5ae8005a3ab681ede5740fbdb402da1d000b78003ab7816f16d7405b545a0000015dae802ba5b40016ba2d75e01d550000a685741f1ba14d0e8e8e8e96d000bc5e0001f03be14ba000052e804b33405a68757f00007685ae8745e02d7452e801d39d2d2db6d0003d1d6e80574b68e8051eb60003e6ba05755d00e8ef0385000006e8b7b82de740a00,0x19329d33e0756dbc000f955d03dae8056c2d00e97969d3a07b55d0074b682da2f5b4500bcbd45b4516a803ada1f0b4756d000b4b5545aaa000b681b02f03a6680696f05ae814069ded74003ba01c15b7c006cb403aefade2de2801dd7b6800eaba2d000e8daf02d740ee87ef81ef0bc02d32d3a85a1d3a168ebdcd56816a80ead0aaa01d280aea803a6682d7c17ad1d3a0ae853e3ab438003e5ae2f0b4001d3de5e382be3a05aa0b474f800,0x3b366ea6c68a3d5b40e805bc68b4e9d0b782ba000165b43a3a742badd00001b0d2dae8eade015d0347401d000ae96ba07540000f55d0cb05b68a02d6683a74eaffe82d00000143a2c1ad154d074e8acd0007401f5bc07c7a02be0b580742ba0535468edb0016ba00e8d0e8af8b686d4bc00b4aa4e0500,0x3ceaba03b658015403568755f05a5d014ba02e8b7bbb56f0000000e95b2c00bc12aa32582836a46852c53eadd00068d0f6b740074015d2b740b5d179d5005a74e8005aebda057429a1fd00e000321a0db0e8694e96f05ae801c0af80b01b7407d407eb6d001d61b6cb0003a3a3ab5801e9a003af80000,0x1da99586c562b32d3a2d03740d958e805a6e817a9683a3a2d2d3a0001616505eeece85a6c5a680b6a8b54000535d0028ad5f01d53af281ba2baf5d7ae800074002ba52e8005abe00db0dd1d016be28f4001f5a5743d7c0f8fb829a16d0e81d0015d06cb4374352f0f5d50e8001e7438005af80b5f01680b785740b46cb428bdd3a16ba000700,0xb57874e968074e8f80ae837416f07a029796d02b2ad774f80a3a5a00b568b4fdf0015a95d03ab68069da01df03ef6d002da2d1415d075681eda003a742da02d503a7455e0e94d00b6d145b455ab68771f03d0502bb40aa0ae9682f074740501d5d00d8a0b78f978014e81e9a1f005f69a0600574756f0003da1d0a585af803a73c1ba1c0007a5ac3a0362ce80c69cead74502d703a05742ba141fdaa056b68a1ed0e3f05a2b5a16d2de280ee80bc00af8ae85a056e87a002d29ba296ba01d00eb95d14ae8af80bd56ad005b4add00b54bc5740b683941ed074685bc5a0000ef8777c5ea05ab42da1dd7405f6d01c0ee96828f78e5ad452f005b687e805a505b405eb403db4005a5b5681680b69f3e005a3b5d00a0065d015d16bba16803a5bc51403a25574dd14d374000e83747bce8000ea8f8b45007eea83d74005aa72d16f0e96f5140743f74016f05a0b6ad02f01795782d16ad00b6db5d0015d0a000bc74ec56747e169795f00eae8a0283838,0x2b532d755ae80a3b5743a02b35742b82be3956d0bd785a3ab6816a800b5d0e0e06e82dae802b2d50d9a019a03e1d53f57000add0037402d53a16806782f02dae8b5df005bc5bc2ba15d0ae8bce94169d28b400282b7416805742bae8000056e817bba1d00f5d7bdd5ae803e5ae2d50dd00003e5a000f6ba00dd0af857c1d2d00145742fb6f02d016f0a02be00,0x5aac333ae661d05a982b532b1598ae8a515558cd01a05740e80cb01457c2d756be000077c66874e8005e5eb7800cd000e9d1d2da0b4b417b80b596bd5385003a5ac6cda868050016ba052ba1f2da006d8505e74e00ebbb8e85bc2f0574281d51ade14740e6e80af85e0e9d0a2fb4ae80015d0e74287c0,0x526d86295eb30ea9ad534178e06e82b56a2ba39d16f0bcb55d3002d0e80b780b6d7400740eaba2f1d1d3e00014b34057c5ebc5bc74016b603e0e80159ba5b403a02ba3aa03ba5f4ead6075eba6e800015b0741d57401d57540e9f01d2bab8a3de1f3e014f8000e969ea97b9796b9ce8574ae80b6803b874e0074e8057438745b4e8000,0x393522598075885e44c88a60743a1d62f62a01f262da6a0a59a00be86d5d0f80014989ab1314d6d0cd036c80ac3aad59828aac3745ad80745b58286682d037457c0564d015ba019a003668b6d0005895ba0755d15d0ebd746e800005b5d0003666c129d3aae80adab740056680775eba007c0b6be0074e9d2ba00000,0xb5a99a1ba01d02b745b5d00775ef00017aada1f15d056565169d1f14d0001d7b685002b5365a07c36572d2ad38a3db6801696dbc002b29fde0740beba705015f3801d3b96ba2839d00b7a80168e8742d62daa02de0746a5e776acc560a5ebd5d005741a01d3f156d01ed16de00515d0d4ac1d374057d68141a05b5f00168a02d1d51e81d2817b2aba15f0bc0af85b405b415d02b5a70001ba15d50e0ae8bc1c7ab6b07380ae8a16940be96d0e805ef9dae800000,0x36ac1ba15b336601d0dd16b3e00c9a000d60eb6283b7ccd000eba2856b54e9f057401ed53a7c1782ba2ada1f0b682b2d28f55d1782f001d3a2daaeb6de005e016940005bce83d741d1d1d6c05ee007cf6d03a37414705f5d374000bdd00003defe81d2d74002f3a17bb0dd16ba05b6f0b40702d7c000000,0x1ba05b3306db0c0e569d1f8740ad4ce99d160756b01fbb7400adb0015960d37c00d033433a747ce8eadb40001d2ba17aba003e75ceada000b5d00e9783ab801d2ba17da07b680e800000645903e16d0eaad158ea8b681f3e007c74dd01a5bc16d1c0158e9943a63a3a28b5d00b4d9d05af40b43e5775407ce0500eaba3d7407c01d15d01d380075ba0074ae80bcbc742f2802b538d2da0169b3a0b5e8168a3d7402ba0dd03da17bad7505f6d5001ca1d1ba07500,0x3d39da09a1d7aeba0b5f0b56800000374742cb5d002cb474074dd05742f5005a754b55d05a0574280f796bba01d2d0e9d0ea8015d502d1d55e002de0d1d1d001d3a2fbede01d0381fff68282ba015ea9c0000e9a02d2c1d6cd8052cadf052f80000385b43bac0d9b1683a179d50b5d143a074a28747c1d006c03b4574e8001ba07d7d15d03655bc00b400,0xb6db4e9f0002e882f3a740aeaba01c3a0cb034068add003a74f82b615d03e74380158e8740ebba2d340ee8002d75405754140698695d00742b62ad5aae801d05a7c2ba000a0019ac06da81f2d60f5ba0036c5bd5d0740005aaaf8bc3e3a00af85ae805f4f8500dd074b416d1c16f00f8a007a33d00,0x56c9a00b5da01d1ba2b6c15b15bd005a7d6bde00057c2f0b4eb8bce83741df00bdc015d0b45b780b5d00158074b6da0380acea8b5ce9d7803de0006cba0179a6d80b5d003d2b5ae16b8e1b3aa1403a56c3aab4b4e82ba00755d16f0574a3abcb6d00050000b545ae802da2d3a7c2d002d6000,0xb4d9d0356c06c2d52c0e6d5f01d5a6803a3a6e80756d01d2d16800169a01d37403a05b45a005a6e87c03aaf80e9e9a03d341df16d0e800b5d05742dbc0b685a003efc3fb40500755d05b45a03a770ea805bcb5405ae80bde8503341d2ba0756d02da2d7b400007b4068755d05bc5e74000,0x179e074ba00db0b6da02dae801d3a756ba000fbb340b5c002d3a5e03a75a747403e2ba1eda07002d385f685e3ab5d0015d28ae85a03bab416d145aa000b4d8b285ae83a53a000700e8cd0cd057c5b400ee85a3a3a2b21b14d0dd00156805a0007ad85745803a5a03a7c574755d0005ef8774dd00700cb0d9d5015b1595e82b2bd16f14bc3a7a005af781782d6b428a5aa3f07ec6b438a7ae2f500e8e8005a534056680df0e8e95d5bc00003a37403a000,0x5ae8ecba000db7c06e8f5d36af807ae81474b457c51c5503341b600003a72e82d741ed75d00076b74015f0eba007cbcdd0ebfb68000756d05eae817800f9780005a4d075f001b34179ba1d703aaaea800f83d7c34b5d0000e8f8e80d9a01d5fc01f381f3a7fef2d505ae02de0b40000057c7cedd0500557c0f8dd0754aeaba00dd000003742974001d0bdd1d2d7c005ae9ba0000b7a800,0x1d3e16da05b402b2d51685e5a380e95d0756d0502dab780fe87bf8005a0b5687b45ef7800e9d0b4dd00b687ae82da2f0b4b4714016d074acc6c53e7773db40bc1780074681d2de02ba2f50b5680ae85a01d5b40f5d05743ea00e9d07400bcb56f02da038016b353b875bc5ae057474a0b45e3a3a002db68005ae855b400,0xe95ba02ba680eeaba01f1b3e1795d0e000345b682ba6e803a3e00e95d0ea81d2da7403ba00d8bedaa0057545af815d01d0005a77c0f956814b074ae9a8bd558563a5156a805b55d002d005e74e85e2d05340f8ac7c5a039f0eada05aa01d2ba0002ba141edaaf801d2ba2d56e8001b1a2b7c0017d06c3a5ae801a015dd2800b5f00b4f68e2da0e815d0f696a82ba1405a3e074d5f05340eebd7c000ed006c0d9b0a5ae05a5002d5b5d007c0ad96d7470015f007c05743ba15d0e7401d5e145aa7ca074ae9d00b4b6802da00,0x1e9d70ae82d77c0e9dbc00bd6f0071b1d0ee8756ba000b4e9d02db47474700075ff01f28b6a80756d07b45a005ea1d1d2ba074b6d017800b79d5a05bc281f2f700a783a1d05a7aa2da5e038a2d7a16d17db400f47c0034e5ae8002b6e80740bceae87001f1d02d3d074ae8b6f67c7c70000740f685b405a7402d39f1d1ed00ae85af9eba0003ba742da00b4dd0005e5e3f72d32b0d56b50b5a81bf51cea816da016bde00bc574000169d3877474bede000e96d15d03a001d2f0e850705be81696d7402f5aa016aaa9d7af0e39eaf75a0f68b45e2d29dd6f0077bc00f56aaba01d680b5c2d5169557bfae05aa557e7cf81f2ba00b4002d0e85b694000bc0,0xecb0c5a664b012c00c6cda863637457405ef80aebd74000340b568a7ae8af80ae8b55d02d016d3e0036b42da0ae83ae2f3a15f00bc1ed74000ea9d1dd02d02f7003a5af83ba00ead7400e96f0ead7400b4e8e9c0000d955f0b6ba000ae8b680a3be16da05742f0034ad8756802f016d0b6b82baa3a055005e5a00,0x1d99618f555ba064b0014b4da835aae8ae80a2d2ba3d7401ef5bc00eba01d2ba50e8f8e7c740e02ba0e9ff742d5000574e8e9402f00715ad5146cae82ccd005b55d005bcf9d1d5b40000742f73a2ba1d7b6800dd0ebd016f17a803a0e96aba016f0ae8b56f000074a745bc07ae9d5ba00001d2f3f00b5d002de1405afc28e96ba0f6da001df179dd2db4003d00696f07d6ba0000ad8ae82d57402be2f2f0383e1e95d0b45bc001d3ae0e95d00ef82db40b5d002db40bcb5c1ef0bc02da1ed005eae85b43a70003a3a2be02f2de2f3a3a001ed02d02f705e3a57401ef0bc0756f02ba0003a5f6da003af402ba15d00bd69d1d2d7000b6d016f0e96d0074e0006ca6cdba00345745745ae000f5f02deb56da00038755d7b78003db5d1d5bc0007e005e03e7edd0015d05b45eb5402ba1787400eade05745af4169d2f05017816d169d016d05b43bc000179d3a702f00,0x3ae559320207486c82344cb0c300e9d07f5f5015b6074cf8b07ae82ad3745ae802bb5d00000eabbc005add00e9b2c0eaf3745756f000005745a6829a2b63da0039e1d365606cac56a3e3a1d0005745ae82ba2d2ba178007dff0058e874e83a756ba002ba0b6d5e00007cf85eb4e95d0b5c00b6d01c0b6815d038000,0xb4f8747ef5d005e63aae818bcdef1c179d5b6d0016adae802df780b680074aeda00aedaf9c1c05ae81c03a57415f0ea81d5ae802da281d55700bc4b4c5e756de001d2baeb80074ae81d37401d5505745eaf8b5f0bc0039796f16ba007ee1d057682dbc15ba0017d05b681d06d46c5e70bdff5e02f7bcf802aba07bc16ada00b545abc05745740b4002ba5ea074e2d51ed7016d155f82d740a68168e00,0x3d7405759b0296aa6cdb00019320df8b6905b4806c3747755d0057403745ae803b6bc17be03fbc15d15d0eade000006c5d8a6cd9a001c8c9047ec754056f80af8246d40b683e3a0dd02ba070002dae0bc55b6f05e7aa000ae9e81d06c3ba3e3a3a5b4000002d51d2aad7400a743a7401d0169d0ea68af806d8676e8a18acb0356680e95d0e940505e574b6d1680036e815b60ea96d03a5bc17816ada003faf83e00bc00ead6000b68b5be00b4f7874ef850000e8e8cd15ba000e8696d05e6e800e978f685b45abd7805aa00e805a6803800,0x15d0ad875cb7c1d2ba2f3a5756d0000000b54ba0e15d740334b6807400074b0b783240e94df00e95d0bca00015d17415d07658f80a2f3a574a0bd4156d7400a7401f501c695d070561d31375818d32b41c2d0dba003641aad3a17b8e82daea805e0e3a5740056342da1da00e74a281fb653a16d074743aae81e8074034f6d00070f56d03d17aab6053d057406d80b4eaf140b68a00edd3b4016d5f6874a001ba07aaae816814059310cc5b140755695d143a3a05a000,0xcd0658ae858cd95d01d0000cb03b3239ac14775a81d15b551dab55a1d3a0002d28d206d01340ba003585b4f8ae800962bae02d73c3a1d701ea9d1a14d0740003a66e8a1d3da0bc550e740015b261dba29a8036c1b3add0d32e8000268006d69a574d00070032c0d0e82b0b6283a5345b4003a16007468b6805673468a1b2c3a00068dd00ef075d0cd00b4037ede1c0000,0xf6ba0629a1da16969d0001741da207474e80e9d0b4002dee0b44eabd14169d0ae8b5d74001796daa0f54ee8b43e0b78b5ed00ea8bd6b8179d52deb400b4ebca0e74a0000f817abaa07abc07a03da0acb54555e1d514b4e855a29d02d3b96d000e96f05b45eb68a02da05743aa16ade0ae805aaa2d5503a75bdd00550e9540,0x3653405b49a00ae86e8b6ba7c02f1d3a0005a7428015d0bce9a06ce8d3740005b436b68bdd0b6da00002dadd0074b6ba01d2d57415d0b687400a000ae83a52c0f9d03a717d74e02d7402db40ae805bc00f540dd00001ba2d7401f503747ae8b7daf87d680140001ba0dba1cebbe0001d1b3614ad68743b6680536e8005668b6ba000a06e8aea8015b0af817856cb5416a8b40d94accad4aa14dd0015c0,0x14d0ea85b5de00dd14da16d002dbc5ef5f01796d14500bca2be000e8d9680eabbc01ba5bc00f9de00bdd37c00d37400001b3a740ae8a6db4002d576d0052e81da1d7c3801de16d3a1eada0bc016d3a0e95ef038169d0b6da017800052cd007fd7401dd2a802e8374a06e943a0707caea8000,0x159d516d00ef074dd503af5f01f3be2ba0e800002babc00745b4ba005a3a007324805b01b53a745740e9d006c686682d61d3574505b43a73e5b5d000074e9dd7b68016aba0a0074ae815d0abc000acb456e802d1d38e56c1f0e8bd6d16800ebc0ecb6f03a01d074b7b83a7401ed740005ae80b785b4716d3a00000e9d0f6d05140,0x15f0f85745742da5d000e803a3aedd05b6da003e28ad8f95d0774016f16d007007f69d00bef1f05e56acc000005ae80e9785aae81d5e0add03a05a774d03a502d1400b5ccd00bc015d37401eda01da00dd056e829741ba5add0000ed5ae82d5e7caeadab68000002be074b785e5ab4001d2ba00007b5f007402de0dba05b5d3a754d0016d16ad02d555005a2da005acd05741d5500000,0xae8ab5d00a5740929b1b74003ba0b56817a8dd16d34000ebf6e801f07c01b2ba1d03ae806c34aed00a683b43d0076e801d2da0b5d00e95f02ba1681d2d3874aa0f414d03a1d51f05a0073b41d2b740050567405a7bc3df4140e97800ee8ae87f78e006ce7cae803baa17d3400f6d574e0a2d0016b85a5ebc140,0x2b6a1796ad056c5a2d61f01b55a53a02d5b6816b80ae8a76ce178a2d2d000363a16ba0e6875ede0003d7c14574005342d7400bcaf82b63b402d740ae801457415d002ba0696d3805a72f0f4b680b5c5bd682874b4b78382ba005ab429d57400e8003a2d1d16d02ba0e8dd05ae80001b00e94b787e2d7c00b6800,0x3a2d2dac0e82d7415d02ba1d5e0574745afef00e01780074a7ae82f3aae9c00af83a005e5e1faf5b56d07a15d000b68b7af0bcbd7adb4002b52f707bc57c07b54057c0e83a16ba0005a5ab4074e8742d3a1d02d5b416f70b40fe8a2b805a2f7b40b5d0b414774a2800bc028b785b6803a57402f2ba000,0x29b6b6000ed7402daaf86f805b42d16f0b5e82db4005005b56ba075d002da178f6ba17ad57c0005b42d2da05ea6870b69a005742baa1d57bc2d0007bdc3eeb4bce2d500b47ce2d516f1d00af94000e95d000e02d57c37c0005bd69f2dab6ba000168e9782f5bc000b69f2bab6ad0000bcb7ad7f78005ab47a00ae85a0ebdb43aae8000eada000ae85a168ed02d2ba500b5d01f2d002b60fd5d1ed16d00756ba7b6da00002da1ba15d0e00ea82d72ba0516b8074b556f1417da0002f57407001697ade000,0xdd2d7468b6a8b55696d02db40017b8eb8e8b4d03be1c02ba00ea9ef7c007000015f01d2b6d803aae81d5a2d3a74007b43de2f5b43807bc5f439de2de7b5c17ade001ed0f6ad0b4ab4038b4740005af5f0074beba16ba02f3e0002f00ef8740e95416a8b405b43b9ed5b40e82d53aae816d0ead016adb402de5fc0a02dbce000000f80,0x7b4d0b6f000b5f0a5d0aedbc0076d02dab682ba2f5a3abc179d2d700ae85b680f78574000000b5d03aae816f15d1697b801ef0b5696ba0005a74001d1d57405bc1d5fedb68000168000016f05a57680003da5ab6b740b4bef00e97875782d3d7405743e0757805bc2d00b6d00eaba00756f05b782da0000000eaba0e2f3ba702da2d7400005d0b6abb40000,0x2da3de6e8a74b783a5e5ab6d0000b6f0003f6e83a3a5740057c00dd03a2d3de0bd78f5d2f5a005742f7b5d002d0003d7416ad16ba03a7000b5d016d0b682f0bc05b42d3abc03dee805a0b4b4c3da29681d07578a0178f85a5a7a07178b68002d62dae800b7aba01cf79d02de05abd5d005ee0bdd2f03bd05743abc1ef1781780b5d00e95405bc005b42d5e57c00af8fd78e9da01e800e97de2ba1d5002fbc0003aae816ade000,0x3daf80754f01ba2db5ba000b6f03ab6d740168acd015b7c00bc16babc03da15d0ee0e8003e5e5f6d00f6d5a3de3de02de05eb7817ada03db416d16f00f541dd16a8005a55ab5682f03de1ef0bdede00000280002daaef002db6d7b5d0380016f5ae81d0d000b56ba00b4ebcea8ae8355d28001e8f68001796d74003aae80eade0000,0xb3ad340eadadd000b6ba1d5ab56d00006da05755d01c15d0b682d00bce943ba2db40b5d0ae8000000e97bb400b6d5778003a7ab474500f83ebf9d2b87e02ba5740000346e80dbae800e1da3a7405b4eba03a5aa01680b69a5b56f02d5000774b781dd0e95680b4f780015d005a01da15da1d3c0000]
private def ts2 : List ℕ := [0xfcc936074cea8ad79d03a2d5e7416f0003ad682d1d55ab407b6f00e8f6de5a74af81a5ae807bc1ede0b5785a02db40b4bc01c00b785755d01403ba0fef07b6d0700e16d00007000b7af07e05b6f6e8e9680000ab476857d40dd16de002baa2d6e801ed5bc1680eaad1b52803abc500eb3403de74056c2d74157de00d05a005eb56aba50142ba5002b740dd00ba16ba17a80b45bc5715f015b0601d1d5b402f0e83b8015b1685ac3e016b0741b62aba05b416978ee800000,0x5741d155d16ade5eb47c740002ba016d178774b4b4ee80005b458b685745a1c014f03a1d2da0b68bceade00000a68e9eba000e9f0e979d381ebab4003fb5d002da05a3aae81c002dae8179d5b402d770032c17ad0b683e0e9d17f0140e8057402f1d00e96da016ba00e2d0b4e8ae8f5d4d0039d5740a6815d0af83e0771eda0b4b54001ed5bd401a3e0eb8ae8bd79e8074f45ef403daa280bd402f00,0xb12c1aeb000727eb68b55ba001d0be8bc3aaa7cb5d017d74e001ba2dbc05f680f79d02bab4000ef802d5b456add000e80bef053d5bc0eae8756ba0015f16f3a34af8001eba0015d7c0143e715f0a03bab4015d0e82da168e807756be016b80b47a505741d16d03a8057c29e95d382b9f01eaaa81d50,0xea94ead143aa74ad95d0ae8b4e940000bdef1f1df0000eabe0160e869d0dd0016ba000e9ed570566803e5742f3a6eaba00001eba0af80f9d685bc02ba02d2da280bc169d0b45ab42da15d016ad382d3ae0e96978001d72d77c0f6da000ae8b781d5ae8002baa169cbd6d02d28a0168ea0f5d00bc742d0e9d17803aa3a000,0x74aa7568a1d53a5ae85ab780005e3a5a756f0001d57c0741d2fa0b540334005a74f80e96ba003a179ef7b54b55d02ba000e05ac3d74003a3a2ba0b55f02d50e815d3b4000b783baa168e8e968005a745742baae80ae80142f016f01ef3a74b6b802f1d2d7405b4b40b45e05e5aa2d514002d500e9fbe2de17940fedae8001ef02806682f07ae805bc5ae805bc2db40fd6bda0017803ab6d1f002d70b4b400,0x56ea82d7c32c03aab58ad6b81d3a57400029bd80aeade01f3a5e0746859db002d77c0ad8774000016a9b50755d000eabdae800f780e9eda1c00eb97aba00e8f836c02d6c0add002ba2f7757c003a05a5e5e5005aabc5e1796ad00e85a016ba0f5f03de5eb55d005eab400e05aa02be0bdd0016a1d7ae8057c5ae80e978b68e0015d0ae9d007bcae8002ba16ba0003eae02ba17be0178b5d01c0,0x6e8b6d015d169d0e96ba000e86dd02de0754b3400aeb601d6c15d52dac05af85ae0001ba1dae8006d8e9d5ae8000b5d00000016b9de0e8dd15d70000aebd2e8005b5d3a003468363a7400742ce8741d57c014d0b687e7747b400d8e9d03e742800754745a3e178ee8701d73e0e8ed07cb40168ae95f0bc05051cd03a1ba2bbe5b5c05e01c2d0016d7416ba00b56d0eaf0f787d405745ab6d0168005a3a743af03ba0e80e9d0b4000,0x326cc50919d2a87c03c1263123550e86d4aace9834338eba01a3a5743abd5da00003a53685bc02db56d0000034056e8575df000d0d00032c57496186ef0036e3bc0ba01d5745ee074f5d0051a5eebbc0000000e86ea8ae9ccba00ed7400074000f699561d15f15f002baafba00757be00032c51d3e0000,0x1960e83a6e83742db5682de2d0002d768005a6e8341d1be2ba17ab740550000b5d03e01cd3a754ba0014b7405bddd5768a01ef3a0b4e0075f016ba5a02db78bcb540b540001de037474af80a680ae8ee9ef003945aeb5787680b578aa0057477685a0be807685e5b42d0017b74282da2da169d0007b4e82d3800576ba00ae8a1c0,0x2ba2bbc1d6c680e9d15d0ae9eba05b42bb40768a00002d380077ed7ae8002dfdd2803af42d2f38ae9df280e3a16d0a0bed03e3a14001ed5a5bc2da000b68005b6f02d740f6f016dae8016ba00140a03c574774e81d3a2f57400070fed55bc374005a745742ba7bc000e8e82f3e2f5ae01c774b7800b54b5d00a001de0eabe000,0x2b19a0ae8755d07b45741f2d000f8595d05e7bc07aea80ae80f6ba00ae850003a5747457dd3a002d000f6d740e801f38f6d3401eba01d0000aeba01d7402babc0b5ba00beab5a2d02d5b4716ba06e805f780efae8005eb79ed03a0145e2da050002b2c057402d3aa5745742da2801e979d03e3a57401d16ba57705a0074e968ea807a1d3e1402db56816db780015d0a3800,0x3624a2d5d000bce8ba01696dac0be805e28343ab782d7401ed3d74016a8000e98ed0b5b81da2d743a00a5d001ac3add001b7405bce816aba71d6a9c3a7c1d5e07542df68143f6814070edd01f3a3aa00eaf17815401ea8a03ae80eaba003b7403e5bc03d742f1eba0003dae875780e803740d979d016ad1d14033457403a74e16ba0019318eada0a5a2d03a0e94000,0x2b2c1d02d1d0dd0f5d007dede00b40ef8add2ba001ba5af8000b6ba1d5b785e007b5c2f178015d3a1d1d574001dae800b683de07b42f000e8f5b00bded34000f8f97af2d15d280074bd796802800016f06e875ebaa5d00005754da005eeaba00bef16aba0500eb685aaae800b681416ba0e96dbc5016de1c2ba5e0bc16979d02d7416da02ba0bc0b783dae805e0bd785a0aeada00740000075f00df01d5b7d7416f0000005778a15d2f05e002d505bc14d2d7000,0x6e81961f02cbc57cb69f0b5eba00f9fb745a154168000053429740fd755da28003aa01680746878068add07ef002b345b7800b4e969d1d002d74f80006e8bdd1a05e55a5a0015d1a02f5e16ba0e9d0015d02def800743ae2da1d1401696f03a70fc2be057416969d74005d0b78000003745755d28015d0b55d281d3e1eaf1daa002ba0000,0x1d5a57401edb402da5d003a5d006e9ed74002de0003ba0b7f75f00032e814ba076ba00eafae803f000dd3a756ba0005b69a03ab6ba1403f007b6d74280a3db795d0038a00e801d37805b6d03a5a00a696d70005bce8b4000d0b7402b615d756dae803a0005006e86e9ed5003af6de38b5d05e5500f5df1542de6e80017d00b6ba05a07400,0x2c2dd00b091ae0ed8b55d0e807474e81ba02ce8574074fc3ba1dba036c000686e8755f002ba2f374000006ead7400024ac9056c36b400cd00068e9d3402f74074e85743a7475d016da0fad74014000edd1b1d0d2de00000b680006e83341f2d07edae8007a001742ba179ba29741f7400001d56e8057681d2e80f7a80001d1d3e02c65d006683e0f8d50000,0x2c34aead668df0000159a0fa9740ebe0ae9ce8000db34029b5d005add01d2f5b7b800bc74b6a8002be0036e815d0bd5d0b5f1f2d3ef4002dee000bc74756d74b5d016ad3a03e7a1d000005742f5e0bdd1d2dbc0000b7857006682dae800e9415f07c000dd16ba1f0001ba74ba000f9c69400,0x6d92074dad001d1d3a755d0056e82ba1d5a68015d06682d03741783e00006d8b4bce82de15d05745aea0ae85755f00001595d06e80bceada01f1d2d00bc74a1f28a3db6803a2db45fed502f1d0bc168aa002da00068ae86682f0074bcb783a01782daf805e00ae83a1d57415f0fbd01df16d3402ba76f00000ae83ab7ba1dd15d0b5d0016f1d500003a740b568f545a2d74000eadbc01fda057400e95f003a5e03a5b5d0016d74003ba5ab78fe80000,0x1590b3159b2281d03a5741d5ae8747cacb43aaae87c00ae856e85742da1c05747474a681d5a296db4000000001d52c599340024b16b20036cb03a756ba0000d365a3d5e740064b43a742de2ba02d2ba0f47b455003742ba17a8b415d0b400015d3b61ba0b56b8bcea800f96d74000006cd0746825817406c746815d0dba00b5c50e81d51f2b6a0ae801aae800b597ad00b78000065e8652c61d06cc65583a15d0e9ba0eaf0007b6def8707000a1d2b3ac3a01abdd535d0000396f816ba16a82ba001ba75ef003ad740a2d5001d59b1a86e806f801ba15ba1f1e0ba57c00dd2ba03dae816d000000f6b75d0000add001d16296ae8ae8754006582ba178b5d001f1d00000,0x2b7457c5e758774a00c8d8d97c037c036f802da285ba183add0019363aa1d01b1bb6e80742db6fae80002db6f0028bc17aba00169a0af82f57400e8ae9682da0000e96d7419a00b5d02db400001b6d00b6db40b4f8016ba0000007df02d1a3e005755d2dae8295ba07569d2807401d000bce875d3052c61f51d5ae80e1d2d7405665834074742f00a686c96005859b34014d00017bad5740b7de14d05743aa1d500f683a000742d1f2f0bc00036e82ba0f956f000701ba657c50280b5ba000,0x58449b0c1a5ae997400006c48891043402496001244318d016664d050e851d29a0e6cd000069a00e9a0a68b4ba014f30ae8a3ef45e0bdeba01d5a28b5d05a0b5dc01f0ead747540014d0c755468000d1bbc02be000cb53403745e34af8056dd0001d682b74001d52e8f5d0ebb7c000006da95d15f0014d0003c2482ba06800b3668000b15d03b42d1cd0005947474e9b2da280534000,0x7c268196ac0e99a3adbc0e801961934069b2c16ba03aa00f6be01ba1d700053781d7416d2d15f068000fdb403ae0afade01d3743a57416da0001d3a5742d74000d1d5b78001dae8077500b5d0f828e8f83ab6803a7a62ba015a9d06e71682d1d31d3a2857402b3a0d69d6f16838bf8145a0740747c1d28afab74003ab5d500b6a81c0e15d01d5ae80b68b4f941e800,0x16aba063e1d574069ba05743dbc1dd0003aba1d5b6a8002d57415d0eaba2f700155d1eda002d1d2ba0168ae8178ee01d57401a5b41eba016ba03ab680b5ed02d5ab40a2d7b40a01d1f0016d05742f03a3a57401d2f002f1eba05742da2d000ae87b45a507b45a500e805f6d16801d2ba03efef0005ef80f9eda03db40000,0xdd57c03a6eba00efa03a5b41ef1ef0ae83e57c002d5ae8143aa000e8b5eb7401ba14d000eb96d5eb68000b4e7681d1d0000e9b65805ae80e8e8b683e5e5bcb54003a003a1d0dd0e96d074f814d05e15d0f85b41680005af80f6de0007b6d002ba0770036681eb3405e03ba1dd0f5d3574017af7b5d50e2f00003eae9ada0077c5ea07a57543d555741d0a0a0007d59a3a005aeabe005b6815d0bfba7c0001d2d740f69b7c02de02db40015d38074074b3e01ed5acb5d000574e0380,0x2baa15ad77056b5dc3aab4b5d05747c01d79c1edae805e5a536551d2da007aa7542ba50003740001eba2be039a2db415d2de00f5d1dd3da0ae85003658000ae80029ae803ae816d1b63d74016de0001d56f8074ae8143a052e80a2b7c0acd0003bb6d17800fd742f01c7b5ba2d0d0015b0eb9dd5b402d00a0b6d57401400,0x1b3aae802ba1d5a68700755b3015b383a6ea80e80774a5a074aef00e9680af80715d50eb783a00019a0f4b685a5741d3ba7007474aed000b4b783d0016d74002f3d747400b6bb68001f8006481a15d16af02d1d3e1ba16ba0007bc5b40b68a3ba5a003ba5bc00f4b68a2d51c03aab543ba740b45b4000,0x6c74363a02f1b533f36cd005057c1b6c0e82d1b0ea8e874f83a1d5a6875c0003aa3619a05e742ba2f3aae8002ba507b781781d2ba178016d07ae8002dae805b47b54039c002974155d37401f01c1490d57a9ba1974017b26800b407585b4c0fba01b6ac0e99a2ad741c03a668f6db78002b6680755ba0b4e8f87400001d12586dd001a755d15be02d740eabaa000ae83740d1d02b7400002bac0ed740001dfb405abcdd0bc0a2fa2816d70e82d5500,0x1eab29947b695d0aef00002d573451eba0075ce9d072da1c3d7745a0b569b2805e5a2d570b5c0bd45aaae8575d01eba2d5a03da3f50000b4bc5741c03aae815d1ede00755f296d002dbde8005a2d741795d16805aa5e038f979681d0002bd18e9d07ce82da1f0b68a074e816d0b416d145a3d03a5b6800b6d02da074e9d0ebde001edbc003ab4f97b802d74074b4001de2f0b41696d0f6a803a3a3a16803a50e80,0x1b1556e80a57416ba02d5a29d3a7c02be1d5740747745743d03db4168af96800bcb45007f680ae85bc1d003abede002ba574000f68fed00ad942da7eb68003ab6a80b4b5c5a74a0b41d5a1569ef3a3a0bef0001680fced0aa383ab52d1e87005e6e81ef7c0158e8e8a2da2da0e5ae5aaa2d5140bcb54505b4500,0x15be1d7c014e8f8747474e0e81eb74001d0157ba074b5d00755d576ba00003a1d5742ba0e801680dd0002d6661d14ac94c5b403aae81d5a01d3e0adeb85a55742da2b7400b4e9d5e005b43be5e50005a680b4365a3da0b55d0e8bdc16a81d5003d756dae80015d6e8015d2f5e5ea005a5ea0500b6d05e74017f002f2d0e9d0e82d741dc5a1dd0aaa02ba01fada000,0x3a5742ba006ce5755f001d57403a1ba2d342805bc5ef401c365ae82de007c2d5b7800b4ae816945a02d66814f07cf400f55d0f805742de05b40a02d7a15997aba00dad05bc3ac0b55d38381780b55f0f82adae801a05b5d0016bb402b7400b581d5ae82ba015d381c5ab5f00001d5bae800b6f39d3ae80050074ae8000,0x5b5d05755f7c00053a534179ef074e870e9ed0ee874aa07cb4000f8f6d0280668015d16adaf8002db5d0003a1b1d3a00b42da0eada0002db6f50159a01d000e9df0eaba0075dd3a016ba0ae8b695d0a0a00ebbaaede0000e8bd6b7402dbc05ae80b7dae02db47038bc001de15d2800e875eba0e96f00038e00,0xb4833a374005edba00a367b6ba005b6f0002b2d516da016f5ae82d5743aae80002bbc000d955b7c0003341d3743af6ba0000756ba0ae8774005a7401b557c15d179d70005745ef68f785a7c0003a38b6d505ae8001d075ed00ebba03aaa2d503a3a701e9eb16d00eb9b2d1c0ed5d95680e8b47b45a74f806e815d3b740574000f68b4eaba005bd5d00168740756d5a01c01795ed1682f7000,0xf6f01ba0f8b781d5eb4003ab680f787742f5aae800168f782f5a0bcaa02f01ebe5b55d0002be5745aa00b4b6f5e0280ae82ba0eada05745ae002d7b541ed516807c03de3adb5d0003d2baf6b800b6d007785ab402f5bc0fe85e1f03800ae85742f3de005742d34039d5b402ba1415d0fe8fc0fb8fdc02f5ae2d75a000,0x7755d0ebde3fbeba005bc01e80005a3a5abc7bc0e9d5ae800e2d2de1dd00bdff016a8e2da002b60b78769a002baa6805742dab5c2ba5003aeea800ae85b4eb853400755d5005ae701d00b78ae8b54d00015d15d03ab681d57400b55d00b57ad05eb45b4b680075545e5a2de75a02be75a02850e8e80016d3400178e9b74016f517dae800b6f005eb785742d2f5a000e9ef01f000b69a016ba007781ef0ae8755d3db400016d5158e875b414158e872f7159b074b4000016b34016ba05bc5e7401d5f405ac0002dae815fb78006599a00ae82de2ba1d503ba16a8a0ae85ab680b785ab68a0b556f74eaba0000003e756d007b416b7402de057402d740b4073b45b5402d550000dba05b56ada0ae85bc0000,0x14b5745bc1d3740f54000eabae80ef9ed74001796d0bc0b400add1eda0003af5d2db4002f1d2f074af800b6de03e3ab41d5b4074ef0014d05b403f7500dd0eeaf0000036e81d7406e83ab5f005ae81edbc000179d3abc01d1f0aead7c15d0ae8000b5d0016ba3a3f7c0695d001c16de00019a0e9d6dba00016be07aeaf3aae80000179d2d774e800ee9d02d7416fa00ead0ae0bcbd45b416a800f6f03a3a140015b19a016f15d179dd2d7402d7c00016b62b7c001edf782ba1c02da0ae8505747af95d2d740b40016ba7b41400b5f0745bc3db4001c1edb401f000,0x5eb5ed00ebba0b4acaac158ea8754b5c005745eb4f402f567a07a742d551795400b4eada00b78eed03f68282bb40eda0a2de2a80b4ac6ac158ea8754b5c05b473a2f70b56ad015d02ad07f42d5aa51d0b68a03af1696aa8bef0281ba074002d629d16b85ab5680ae815682da169d528e85a03ada5e281d280b579d03ad52d57c0a7a38f785a0b471c0b4e85aaa1f2a8b782da03d516d1540,0xea9d515b603e159b0c3aae80b68b5696be02ba0016abaae800beba0000e9680f682ba1d5b407ae815d0016d000745340a681dd0b4ea85159d50afc007c2933a1d1d0ce8bd5d002ba2be0e9c00ea9a0577c14d0eada00757d015d5075406e83d517aad007dff07e70b43b4551d6d0074a074e83a74ee805ebc007bc3dbc0ae85b4001ea9403a5740ae943a5057416d00bce959a0016d02da01d4f85eebc0b6dbc017817d16aad7755d003ad1f38005b456a74e7474a0000,0xb69a02fadd001d2db40015d5a696f00029670a696f002d7405bc2f3e3aaeaf00005b6d0002ba0e978e9402d7b540015d06e85b416b740000b555f057c3ab783de17ad000003f5ee8b55d05a00074ae82de2db7801d29a05b43a28b40074ae80eaba2da15d0b5400f87d7ba01eba0ae8b5c00f78ae8756805aaa0000,0x32c32b741432c524b00dba075ba00cd03ab78000edd02f33417963e000b6ba0074dad03a574074af816805e00074b6baae8002b75d005ee8d574003ae81d3740ae86e85bc05ae80e9c5000dd0eaba2d3e5af80002dab4db805ab6b65d000b78003db6ba3af6d000001d0755d0000ebd7415d0f6874005a740ae83a57680000f8dd07c2d3a0000eb6e80155d74074b40516fb7d7407403a000f4b075ded5ee0001b02b6e9d00b56aba07d6803e57415d074b56802ba1680000,0x534b03ae802bb416de02f755d003345743aaf82ba1d70015d3eae801ba1d5e297407781c000e5d6d1691dab740c05e2bde1d57415d179d1f0000566682f62db41579dd740575781d5ae8ae943a500003a02bae802d5ae805342bab7800e9edb68016d746cb400000000edb5da000add05aa056e8e7406d8e3a1963740d00cd0000,0x686c9a0092d740e9d574002ba1d3a16d16d74002b74055aed0000d729a147a003a3a74f9f015d0e9ba034ae82ba0f8e80001d39ba00acb02be0af8169f2f3ab680169d738700b4bcb5c178074eaf8af81685b6d574002d5ae80015f0e85aa006e85e2ba03aae83a74a006cae80015f0bc00,0x124818eba74050593d02deb4d02ba16d77800007c742f75f2dae800000003a656c1b5a0a680ace9b01d72d3e3e05a680755d03801da2d1d5f6d3aae800016ba0e695d00001d515ba159a2b7405b7800e956b6006e8000f5b14f46c8287c3a7056e8001c0bc1d2d57403f6cb3401ae800015ba56dd000016f5003ac2d3403a192c1b67400005adbe0a005743a1780,0x755d02be1f5e02be1d702d5e7415d0745b403be1d0ee2ba0742962b74075d00ef8b78bc0016ba5b40bc7545aa0015d29a16d1c001436a577c5b6800e9ba05b78074b401f5b41685740e1d1d15d0b403a5b6802d6e802dae87b6828015d1d2ba0001fba5fc00fe82d16daf8015d002ba00,0xd9a19560d555743a000595b0755d00ebba000ed857c3abc0755d00e9dba002bae1d39d017b9d7de002de02daa3d5f4505ab6b8283aa5bc0e7477c2f5a07015415d0ead03d7407ae805b45aa0ea9cdd2ba340005015b15d0f87c3a3ab41e803a5a2ba0af80ea9df1c16d00b55d0b578ae857c0b4e8000b5ba2de0074a680053a74381d53a3a3a5756d0001d3e2d7c0b40b403d34f80bc02ba03e57400e9c00f978ae81dba01e8e85517a8bd40,0x2d6f85755d00037416be03aee9d01f0ae82800add03aa685b4e85a0015d07c2ba5b4016d16abaae81f3aadd000005ab5d15d0b780bce8e9d6f0b400017d742f0037c001d00f5d02dae805b685e00001d2b6e806e834e8d2f7c00003a7c0b785e3a75b6be5a003d01c074057474e0503a6e800,0x1d1d60f8f5d00b32cb6002badd00774d03bab4d00036add03745af8005745743ab6f002d5bdd001ba000ae874e816d756f0007ae802d75a1ba0e969780b6d05a05b42ba815d000000756d01d2d76857c3a000003f3e3a6ea82ba1d17ad74a69da000036403a0001f2bb401baa002d615d05ac6d85b4c15fa0014ba0dd1d000dd03a5f68f97802f534743a6ea805000000,0x2b2aba295d005742dae8b43be0b58adef140756d5a007f683da38074ef016d1682f2f1d1d0074b400ae85e003816959474a2d36a0e8b543ba0e82dbc16f1ebf7bc001ea80ac7416da0aed00dd16d7037450574340a01f95f0e9f00756d03aa053400e9f17b87c55b545aa1d001d30dd01d57403aaa003a5ab40b4bd6d0016af074f874f807578b5402db45af816de0003ab5f001ce8dd000e85aae817bba01683b51d3e1568742ba01dd0e85a2ba3f7400f475c1cb40aeb800acb58e80aeaf705b4002d756be00003aa5d00b400,0x2d1d1d0dd0beda0005ae5a2d7416d0b683a1d2d0001edbc0a28b6f05ae80006e874eaba002d5ab699578e8000f9683ab68155d0ead02d7517af2d2d714016a82d5740ef802ba15c02f5a0eba76cae838003a5001695d17829ff1c169b53328b6d00bcabc3671dd03a16a8ed68e7f43a705e3a02d5a2968abea85f416d51780e8b68a2f05bed0ae8740017f16d505b450e83a555145aeb5c5a16a8b4f56af00380e2d2d16f0ed05af5d03aa074015d03e71694701db3a29680074ab6ba028755b5a15d0005e3e5ea0742d5743b400a280,0x5a775d005658e806e8ad8add03743a00ead7400015d2de00b6ba00b685a2d01dd1f01d000ed0b474bc57c380e58ae8bd6a805eb56800eaba02ba1f2d2ba0f68003a75015d0ae81695f05a5a2d0168ad57aad02f53a16bbd0f400b4aa000b783a3a57c15f15f0b7800b4ae85ae81eda01d2800074dd000b5d01d5e00]
private def ts3 : List ℕ := [0xda99ba29d36ae801ba29d3ab5ba0002b56e806e8a74f9d5aebdb7800000056680058e8b57403a75eba0002b62e8057c29f566815f0aeadafbdf45a5ea002f62d2f50000000ead7a7ae80a01f0eadae82d007f682f5e00001b61ba0add01c3a574d00dd169a6e803a000dd0b6da03e03e1ba074e002f756ba00ae8e83b40015d00aeaf000db874bc747402bafc0074ae81dd1a70f9da00016d757ab7416d500000f42ba074bef002db68a03d179d574bcb680b400e95f1d5a00003aba007b45b5d0f8e8f968000700df075ba00aff015ba05ee82f05340d1ba05740ebf0fc1fd16ba1c005ae8e8029a017baf6ba0000f4d4b4a16956d016800add07a0f5f00ae857c2d743e0007bc754ae8362ba0b5c0077cbc5002ba0574ebdbc0000,0x3963a00b3a1d0b42581259a0001a345edd00a694003ab680f8aeafaeb940000f0d8b2d0dd057c0036e806c2deae801d5740eadbc005756de00b68a0002da0e9d507741d2d01681d5755f00002b1d16d30a76b34001db61fbab40be802ba57c00064800737401d014a9b6215b53032580aef000b61d5d70ace9d15d003ae82de0006c6e8a74cb0fabe001ba29d3743e74740000df0e9a00ae82ba1437415d0074a06d81d1ba00e94056cdd015d01d1d003743b40b568b400,0xaef01612c2dabc07a6834e8074e85e2ba1d3b5d0000eadacb01d57cae85eae9d0a0002f6cb000001d57c00756ba3e34df001f3a3343be005ae816ba00bcb5400bcf7979d5ae87540003f077c3dae800000002dbc15d0add03db785b42802d75d00001d2daeda0002dbc000b5d074b5ef0003be015d0574f5baf7dab5d02ba1d5d0b4d016a80000000e96de1e9ebbd0280015f15b658001da1d6c001260b360191660f86d4b4df00f874a01d1d016ba07000,0x5fdd5a074e96baae8179d7b6ad7405e5ebc17bb80016bdb5797afb4000074aeadb402da00ae85ea280000b16169a01a741d2d77405eb474f8002ba15d169d2be1d1d2d00005ae82f5f6d00e8f800b787400000179d3a15d1e82ba15ba07168eaba02d2da1c001b3a15d0a686af000b4b6f0a0bcf5d01d7fc0000e9783a1d1d1c14b000,0x90898e99b1434a0b42d5b2c00eabeeba756ba000000adabacd1ef0cd1eba5add00003a2c575f015d565801ba0b374574002cead01d5a77c0dd03a005aa683a6e805741f00b4ae816ba029a5ae8002d7400000000000743425836e8755dbc00003e7f6f015d574015d0015d05a000e9a000,0x122324331a02ccce246443e0b5d2d7c5341c0bdc003a75d924a9a0000eb96e80695d01a5ae805add00ae85f475683b405742ba1d5001e95d00028000dba05e2ba38500d8bdc0032c160cd00e9cdd0d9d1a07556f16b74755d000743341ed00ae95d00b6803a3a000001f8d9a03347b5d00034f81ba1d70dd074003a745a6814d0a057435b037cbc01ba5a000bc00d993361d33aa01d6b402b39d75e1d716be07c5ae8140000,0xac640b0658537401d1b5a5d0002d60f856adba00dd000f96ba06d579d75d016be0beba00000002d740b4d00658754f0006f855500d2a9a036745d01ba1a7c07e74b5d02da5b45bc005a33403a3a3d05b4000b6d74bce00000074bd8ace8b002d5b6ba001d01d29d0d3e05a001d7400a681741dbc1d3740014d001be365001b29d529740297407401d2c03a5e003ac51d6f800b74034a02dd02b629a0019719b33a02b65d0003ab69d07c000d1d00,0xe9920b419a2ada287d4e9fb03a01b61b2d05745ef6b6e0db8000058d86d681d37403a5b40e8ad85a7a74015d003a7ae805e2d5b680036c2d2b15d1ea83400aa01d3e0e8e969780b6d074a02b7400034e8162b61ceba00b6fa00e80b4ccaf8af82a8375477540acb5f380f6f2802b2f1780b7d05505a6cd47c0052cb30574e9ba00029650b47c0056c29d145aaa7b4c74ae80a680741686943a093000b60da9a03a00,0x346636c065681a04b0f69740032e81dd7403f5d00e9d2da07c001ba755d0056e816d157803a3a14000b335aae0b5ba0056e85755d000b4d15d17ad002da01d5b5b00b5c0a1be2de7474b6874ae9403e0002ba0be87b5f0e9d1d00002ba7403a1d0f5d0145ab68a156b0b682da0e7c56a74aa179d02f3a0550b4e00b78705ae7ab6ba02da014000,0x929b703b43aa354326c160e8cea8755d005acd003be0eadadd000737415d06e82b8ae83e2d7407743dab416ad2da7000b5400f95d0503a3a3e000703a007e5a746969a7d5d0bc00003a0dd0bdd3a0005b4d003a37407c0abdfb40be95d0005aae85bdf0003a00006ccaac0cb05865d07b5f007aea974000140d0b55a43a01ba3403e3a74574282bae00a4aacd6816aa8ea9545aae06caea5aa7a2d1681d3945742da0074747402ba1f800af95d3a7b5d000000,0x248245900242248609124410490448b1504f00012c0e8dd0362c682b742466c680024b02c58334334001b52c0b4e9d00000c92012412244c0c93048c48d8a74001224220484488d401d1a5746f8d057c742e875f0f6f17aba280000e8cb315d57c000e9d0db0074680bd54e9568000edae801ebaa0e9470ed0f405755d00754000000,0x48eaf605740ed5de062d2c7b4d14b78000155f3876b00e9af74140b6803b68005add0074e5aedb5f0ae8507000a000e955968ae8e01d3a6e85e74b57838016ba16be0af85eb680066969d00005741a0d15d0eb82de169582b7c00b45a2baa5ae005b43a743aa0e800b6df680e28b55c700cb0eb34006db6000,0x564875d00ebba3e32581dd3ab5dae80178d38000574dba001d7756df6d00000d01da00e800075d6db00002be07acb00a58e9d00526816ba067853681f38003a16681ba74e96ba0f7f3af8140574ee80000014df400d7407faba0ae87540ae87540a2801d257781815d301d000b56b0ecadc3a742b8d1a3d07d7f00e9d014d0ea816ad3a05a2d07aae8740b4005b4502f0e8d0ab400,0xd9740197415d5ae8074001b7415d5747d5daf807ee9c5e0f780002de002baadba0b68b5d159605ab5f5b400002daeada00000575d00015d0345ee8e15d3743a755d7400016bb6b80b5eba1ed34001c5a00b6a9a15d0002ba0e8e83aaf816ab8adad000b4eaba003a2ba00159a2dae8001d3e0a0002e86e9697401d76d002baaea801ba0ee95d0342d00032586680163a3a1d74e850057c00594d0009a0f85a006c74e87568050075458746cb0002daed605168074aea80746e95b6301c000,0xb4aad83419a1d93c016997c1ed743ab780000742c1aa5d002e83a74f8ae8dd0e074a5d0174501daf803adeb42f03a00005aeba00edbe9740001f0075c0000e8c916052d1d7b5be2baef940000574016d2d742d340502ad3c02da66806f8b5d003aa0ee8505001dd605656d981d0e80b26157d50acce9d0e8bc077c001b09a0eba029a01b66805b4502b74747400f6d16be1f7b40a0016ba05b6feae1400746e800b4e0340000e95b7400f85d075df15d16b8000575f002c6e85aed0c070cb1d45a3abdc0000,0x5e7474b7f0007474add0eaf3e5a0000f865d02de00e9ede0b78fc016f0b4bc003a5745b42d74aeada005755d0000ace85ac367540bc3aaf6d143aa0aea87545bc75a7b41682f1d28b400b6d03dee00f6d505b545eaf5d03de0b4007d6f3a005ea74f681d02ba17ad05a38ae85eb4168e2d3a000000,0x2d615af705bc55ef7dae8001ebab6d7474ae80000016d169d2debc5a5a3ab680280005e2d740e9c5ee179d3a37400001d52dae80b5f003a7bc1def5e5aa700e82d7c000e8e95d0074b5d00bcb685abc2d2de39ff7a02f00ee947a007b4a003db5f1c0074b6d2de15d2f00e87b6d028005e7a016f00e95d17adae70005ae800fefb4756d00eaf0b4038000,0x2d2e985756d601d0005d3037d5b60383a6ac87a74c15d517abdb5d005ae8003d6e80006d90774d5d0e801ba016d156ba0b5c2f7346680003fb6ba2d05003a5745b42da06ce85ac2ad55ebc5e02da01d3abc0b683db40bc700000034cb6d505ac57455745a74074016d74003d7450ebd5d3a07145ab4500,0xb5c6acad4574159b505743af6f3a6e800007c15ad0b78a3abef002da16b2d00b56da001d2da0b6802baa003b622a8e85ab4dd00e87b405745753de05f4280c9969a8668b579cf7874e002da29a16d1c0566802db405b6801f1b3a1e80acd4ea8b54e8034742ba01695e8e8b4074a382f1f2de000,0x158fdd6e801d5bc57c3da1ed7401ba16d362f0005b5d7805eae85aa003a7c5e756f01ed2db68005a5b780015d05aa280eadb4000016ba03a53407474bef001ed07dd3a000bcbce85e0000012c1d2b740df15d774ae850000074ada9d05b6874a0016ba1d2f000e9d0a0b6d1c1f6cb0b40052c0ab5d000,0x5a5aaed001d2bab40b55d0169eda2da15d0ea80073a3aae801f2d03a742da1ebda382de2817956aba07415d0756da00af81ebda0a03a7500000b5be0397de03b5d00a0b68eaad7401ed7405ae80f794e96de0febb400b5da01c38016dfebb78005aede003a50000007e6ea82de169c05b4e8e80382b61f0eb5b01d70f95681f1d0e1fd7b6d000bc3ba0000,0x2d6a049ad639d00dba0b5f06e8764d06e9d000dba2b74003ab4b4e83be16968b6ba0000b4ae81eadf6f05a00e7c05ae81c5a5e000db0b781b2b28ac74d82ba057c2d742d5740016da0e8b6da015d0002ba00774179d02dbc03a70015f0b5d0b5c056c000002b5343a2ba00b54e8347d6bbc01d6e807aeba00eaf2f000b6d703db40b4000015d37800ba076bfe74f68e000fad7bd5d000e947745742d5a007b40015b7402daf80bd69a034b6da00f9dc01797b8e0b5d3aaf8003a6e81d6b80756ba00ae83d740a1d2d01ede05aa00179c02d55000,0x2d52db7800e4eb5d5db4001d1ba2db4001b1d5af6bbc001fdeae8002d5aaedaa01c502d72f7ae80f816d0ebc1d2da3816ab8e6cb47af5416da0a2d3ad16a8a2d5a2a855aa0b56d00016ad0bcf83a574681ba034000a2baed002ba05a28bed65a07468eae8bc07a687000add38287405ae8740e00,0x56e874ead7c000dba074eaba02d776d7005b6b74001d7bcb6f003d0179d29d5ef540281d1d0000fffbc03aae8b685bcb780001dd7403a2dbc16d3a002db680755d074ae85001ba0ae85a1d5b40bd4145b42bfb4074b54001d02d1c03e5b5d02ba169d000003743a5b780ae96d1c0e85e00e97dae0e16aba02db4000e95d28740b4ae8e9d6d0002be16d1ed3807a740074a680ae85b47b54bc0001eba03abc0741d1c056dd00ebde755d002daf80282da2815d0b68e9ef0e002ba00,0x65b03a0db0b682da1b5745b40057781de2d741b2d616ba2f3a5740000001f3bf7807ef07ae85ae87b781ebe0756d02f0005ef7801d3a0b5d5fc0b4eae8ae805ef6ad00e9d03d55000b6d0bce877c77c0000001b740fbaedd0001da776ba0003a56683ab5d0068e96ba003741d2d2d7c07700500734ae80a05bc1d39d03a73c14d16f07c001e801d59a0e9b7401eba16d0b403a57c05b42da1f81d2de03a2da0e94000057475eba00015f006e95d0eba03a57c0005340000,0xa5aba00ad474e82da1d0f8b4b6da016f5f5d00003b46dd03bdf0001ba5343a2c005a0007def01d5742bab6ba000bd401d2d6dd015ba0ae85aaae800000196a28dd05a3aadf00ebbae800296e801741da37681d003bc76ba02d0169c0004d0edae8005b5d00756d140eada1d02d00e74ebc069780beba03a5745740682d774505a36a7403aaa3aaaa3800bc00,0x1b0ead2e80196dd00534be00574a1d001b3407785756da0002baae857416d74074740a0015d5b6ba03341680f940002963343aee80068d2dadd0001dd001be0e83a50e94005aead50076da02a86e83af8ea800515ba05bc0d9600e16de2da16874dd6e8000d0e9faa00e95d0e87aeae8005b685a0ae8ab40076a75e005a2b539d00,0x755da015f02ba2b7542d745e003dbd43def6ba005e005ae8b6f016d74000e956d7ae8001de000bddf5d0000b6af574002ba0003745b540edbc003a3b435b5d0141da296d140f6ba01b01697dae85e7403d005a16da03a5f55d00e02d3000f5d0c2ba74156af5af85b400281da296d145aeaae8700f6ba0385a5bc0e85741d5d401dd0bc000,0x5f06e85742f3aaf800af83745aaf8015d16bd7400ad83a3e3a016afae82da16aaf3a2d001696d0771b296b9683800740075ed07b78285a3e5a0bef743db416874000af802d2ba14d3e0eade05745742f00002ba02f6d4366f5400001d7b41edb40285a5742ba3af5d00002f16b5aa000ea8e96d03d05add00b6fb40057402fa68000,0x2d831e169b560341b2d00ae85e6e8bdba5b6ba2be2dbc0ae85e3a7c016b7400007b7f005ab6d1680bc756d000000001ba6def001b0e95d028b5d0282de7540e2ba16d6e83a5003aa5d03bc28000fb6b6801dd45bd400d9e016680ebe1df0ad85ab4d00001ba0eb9ed7400002cd02d7c3d5057402baadd001ba169eba1c05b7d74000e816d7400002eaba2f7b6d00007c3a5a0ae806e83400366cae81d3df5d01a5b6f7be80000000dd01f0f2a8e8e87cae803aae80b403742d7400d95ce9ce8b7bae7000bcb43a500036af80e81d0ae875140,0x2b51f51f02da0f8ed0e2d2b3a0d507556be00ae83a2d3a5f5d03d740bcf9c3d7c00001696f01bbc00a685add00155f0faf3a7740007743a5e000005e3a01df0cde016b2c1d57402b36c15d003e5e0ae83a5a5e5f42f550005e5742de05a5740e9f0500b4b4000ae8002dac5b781695d15f00001a3aadd00000,0x5add16be000eba05bd6adae80007475474af83d745741f0ae80005e37c15f0ae96d74e0007ca02ba1ed74015d5f40000754747c74a7ca007cbceaba002ba1f1d2ba1402de00e9ba0000b5f0e9ba2b745bceadae0000056dd00ae836e815ba05742de0f6f740001f3a3a5e00ead74007c056e95d00b683ab6816d0000075eda001d178e95417f0e83aa2db40e81405e6683a5b6ba000dd03aadd000bed756d002de02faa00016d074e87ce81780016de03dae2d5b41edae8005a3a57401d2db6d00074074f6d383da016ba0005ae82f2dab6ba96d0b4bd400005742d7407ee016d5b54b56f0005b42ba15d0b4000e978bc00169d2db78003a7ae9416d001d1f16807b7800,0xae875eb343f7c01d2de0ae8000574fed740005a6da007b56f00bcdd16d7ae87ae805eae815d05abcb6f003be5a000000b47ca2f5741d3aae80002f1f3dbc00ae81d0ee9c2d2ba0bf8b687ef400b57bde00f78a7ad800002d740747ae817dbc2a82f2b82d17ad2d7400b4e80003ba002ba000,0x77681ba0f68ae8ae815d0ae9d0faba001d03de2f0beda01d382bab6802f38000b4ead0b40755d00695d02da1785a765a3de02d5a0ea9540e02d2d2f5ae802d7bc00007cb680add0ae802ba168eadb4016af1ef00169d05e716d15ad5016ba0aea850b43aa71405eabe8a0000ef0b680e8b4acac3e05e3a5b7a800e8e80363a0b0e9f0e0075a741ebe05ab5ffbc002d3a0e8e80b4e74e83a72f01f8005e17d5a0b55d01d1d016f16ada00e9780002d1d2be2be00f43a5005743de1d0be8fc2de14003a742f3e1c0,0x7add03a6687d6da5e00003741d1d2d5a00ad81d1f15d2816d15f02f2ba0e2f02d015b17d05a5ae80e80002ba0b58366c333430aad57a86e8ae81d7ae80075c2ba1d57416f141783d740016955f87b682dbc01e874e016ba03a3a3aae803f3a2da15d03daa01eaa80b782ba0e8016d00ae85a5756d500756d000bc16ba01d3ba740b540178e8b4ee001d2b52155b0e9d053bab780a2d000361d2da0ae803de5e3da2d002d5bc2da017800,0x169d515d00ed6e8006d7402f3a74eaba007b7816ba057c2f2d740ae874e8e9ba0005b415d0b5d02f2d001d3a1ef5eae800ae803ef6d005e5ea2a8b6f077000bd5ad50bd5415af50b68a000af95d00000ae9d074b781d2de169d2f742ba1c0000074e83a03a574ae80000edae801c1ed5e0b6ba02daae8bdc003ab78aeadb43ba002fb45abdc0a0016ba5ade85aaa001d2da74178b474e8005bcbc0f9416805e005b55d15d07c0057402f3a015ba0b6874a03a3600,0xacea8a68074e5b0b7aba0cd07474683a57438ae80000015ba0e074aedd00b4dd0efb680755d014002d6e80074b5d0a5a5b45fd400756d016d53a73a015d00f56b85a0169c1ef3f05e0015d0742f2fa0169a00015db681f1d0b78bc50015b53402beb6801d7362d74068141d3a15d002b6b40f82d3801ba140dd2de016b60bd6d5a000ad95f02d1d1d178af8e80b78000016d00,0x6c7543aaf5b7400196002be159dd2da0b2c0ae83a0000ed95d0dd0000af82b6c01bae87402bb5f000fd0b5d0e80aeade0b7805743a3da2da1f1d2d5a0b68755000500dd0dd2d01ea806cd0dba01b7400ae864b015f074ead00ead740f541c3abd781f000ea9d3f0e95d016d5e00361a3a0ae82f57c0b5b501c05747aa1f000dd0afa815695be0000,0x5ae8b41eba1d5b5d00003a56bd416de01eba05e6d9a00b6ba000f8754b4d0bc5a340056e8b57d00ab40141c0b4755d00e9d0363a1d39ba5b5d0006cb400f4059a07d5d0edd0ea80e1d1d16da02ba15d02d1d3bae801c5000add5000e56e80ba05eeba0075ba01ebaae96d0017ad05a016da074000b5f0e9d7b5d0ea8b68077681ba280000bcae8f6ba0014d006e85000,0x15b0e874090993283a680db50746e806cac3740b4d01a002d7429b406680d001d576d000eda05a5e01ba0dba017800b68574535ba001d6e800037419a16ba0a2ba282dadd002baab5d002d7541d6b80029a3db6d16800000053c14d0ead6dba05755da0a68002de000057c2ba0001eba036a2d56c367540ead6c0015d178d05a7b5d015d35d000002ba15d00032562b3615d14ea82b7403aa73a53e7755d0eade0005b6da74dd0002d741d1f2be001f2f000001b65a05aae803616001a00b68b6b6e8000001a0,0x24ac1241891226281d165a6836c0002c6a5988340488909114c0f049b06862bac9634026abe0034dd0ebba00001a0003474af81a2cdf000e8566dc1b660b605a2f0db515b503b4001b2ab3d0e8bc0d9541d750f5c7c75b16d007bc1eba1ef6680002d168ae86f82d740e05b6807ca0005ee0056631952fae80000163340007468594d15de00007c7c6815960b519740a4b06cd0e8ba15be000056e874a5d0174500a6b7400778aa2b3400019674dae80001680015f0755d16baeb7c0000032e165659a000dbe05002c1a03a000,0x2449b0481849042c5a82580248a24584c37c00b36e80002448960058b0b09abc00342c0167580680009208b20816668012120908993031211260911a8912946801a000258759a0052d6922bb4920b1961d57c00015b7402baee9c014d0ee9d45a0005adb74000013476d754d00000e8002681d0001609a04b74000000,0x4849122009208491048482580b161be19a01be0b0920248c126cce00000]
private def ts : List ℕ := ts0 ++ ts1 ++ ts2 ++ ts3
private def chk (i : ℕ) : Bool := checks ((cs.getD i []).map (fun j => hs.getD j (0,0,0,[],[]))) (hs.getD i (0,0,0,[],[])) (ts.getD i 0)
private def ok (i : ℕ) (h : chk i = true := by decide +kernel) : PLift (chk i = true) := ⟨h⟩
private def p0 := ok 0
private def p1 := ok 1
private def p2 := ok 2
private def p3 := ok 3
private def p4 := ok 4
private def p5 := ok 5
private def p6 := ok 6
private def p7 := ok 7
private def p8 := ok 8
private def p9 := ok 9
private def p10 := ok 10
private def p11 := ok 11
private def p12 := ok 12
private def p13 := ok 13
private def p14 := ok 14
private def p15 := ok 15
private def p16 := ok 16
private def p17 := ok 17
private def p18 := ok 18
private def p19 := ok 19
private def p20 := ok 20
private def p21 := ok 21
private def p22 := ok 22
private def p23 := ok 23
private def p24 := ok 24
private def p25 := ok 25
private def p26 := ok 26
private def p27 := ok 27
private def p28 := ok 28
private def p29 := ok 29
private def p30 := ok 30
private def p31 := ok 31
private def p32 := ok 32
private def p33 := ok 33
private def p34 := ok 34
private def p35 := ok 35
private def p36 := ok 36
private def p37 := ok 37
private def p38 := ok 38
private def p39 := ok 39
private def p40 := ok 40
private def p41 := ok 41
private def p42 := ok 42
private def p43 := ok 43
private def p44 := ok 44
private def p45 := ok 45
private def p46 := ok 46
private def p47 := ok 47
private def p48 := ok 48
private def p49 := ok 49
private def p50 := ok 50
private def p51 := ok 51
private def p52 := ok 52
private def p53 := ok 53
private def p54 := ok 54
private def p55 := ok 55
private def p56 := ok 56
private def p57 := ok 57
private def p58 := ok 58
private def p59 := ok 59
private def p60 := ok 60
private def p61 := ok 61
private def p62 := ok 62
private def p63 := ok 63
private def p64 := ok 64
private def p65 := ok 65
private def p66 := ok 66
private def p67 := ok 67
private def p68 := ok 68
private def p69 := ok 69
private def p70 := ok 70
private def p71 := ok 71
private def p72 := ok 72
private def p73 := ok 73
private def p74 := ok 74
private def p75 := ok 75
private def p76 := ok 76
private def p77 := ok 77
private def p78 := ok 78
private def p79 := ok 79
private def p80 := ok 80
private def p81 := ok 81
private def p82 := ok 82
private def p83 := ok 83
private def p84 := ok 84
private def p85 := ok 85
private def p86 := ok 86
private def p87 := ok 87
private def p88 := ok 88
private def p89 := ok 89
private def p90 := ok 90
private def p91 := ok 91
private def p92 := ok 92
private def p93 := ok 93
private def p94 := ok 94
private def p95 := ok 95
private def p96 := ok 96
private def p97 := ok 97
private def p98 := ok 98
private def p99 := ok 99
private def p100 := ok 100
private def p101 := ok 101
private def p102 := ok 102
private def p103 := ok 103
private def p104 := ok 104
private def p105 := ok 105
private def p106 := ok 106
private def p107 := ok 107
private def p108 := ok 108
private def p109 := ok 109
private def p110 := ok 110
private def p111 := ok 111
private def p112 := ok 112
private def p113 := ok 113
private def p114 := ok 114
private def p115 := ok 115
private def p116 := ok 116
private def p117 := ok 117
private def p118 := ok 118
private def p119 := ok 119
private def p120 := ok 120
private def p121 := ok 121
private def p122 := ok 122
private def p123 := ok 123
private def p124 := ok 124
private def p125 := ok 125
private def p126 := ok 126
private def p127 := ok 127
private def p128 := ok 128
private def p129 := ok 129
private def p130 := ok 130
private def p131 := ok 131
private def p132 := ok 132
private def p133 := ok 133
private def p134 := ok 134
private def p135 := ok 135
private def p136 := ok 136
private def p137 := ok 137
private def p138 := ok 138
private def p139 := ok 139
private def p140 := ok 140
private def p141 := ok 141
private def p142 := ok 142
private def p143 := ok 143
private def p144 := ok 144
private def p145 := ok 145
private def p146 := ok 146
private def p147 := ok 147
private def p148 := ok 148
private def p149 := ok 149
private def p150 := ok 150
private def p151 := ok 151
private def p152 := ok 152
private def p153 := ok 153
private def p154 := ok 154
private def p155 := ok 155
private def p156 := ok 156
private def p157 := ok 157
private def p158 := ok 158
private def p159 := ok 159
private def p160 := ok 160
private def p161 := ok 161
private def p162 := ok 162
private def p163 := ok 163
private def p164 := ok 164
private def p165 := ok 165
private def p166 := ok 166
private def p167 := ok 167
private def p168 := ok 168
private def p169 := ok 169
private def p170 := ok 170
private def p171 := ok 171
private def p172 := ok 172
private def p173 := ok 173
private def p174 := ok 174
private def p175 := ok 175
private def p176 := ok 176
private def p177 := ok 177
private def p178 := ok 178
private def p179 := ok 179
private def p180 := ok 180
private def p181 := ok 181
private def p182 := ok 182
private def p183 := ok 183
private def p184 := ok 184
private def p185 := ok 185
private def p186 := ok 186
private def p187 := ok 187
private def p188 := ok 188
private def p189 := ok 189
private def p190 := ok 190
private def p191 := ok 191
private def p192 := ok 192
set_option maxRecDepth 8192 in
private theorem hchk (i : Fin hs.length) : chk i.1 = true := by
  fin_cases i
  exacts [p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,p6.1,p7.1,p8.1,p9.1,p10.1,p11.1,p12.1,p13.1,p14.1,p15.1,p16.1,p17.1,p18.1,p19.1,p20.1,p21.1,p22.1,p23.1,p24.1,p25.1,p26.1,p27.1,p28.1,p29.1,p30.1,p31.1,p32.1,p33.1,p34.1,p35.1,p36.1,p37.1,p38.1,p39.1,p40.1,p41.1,p42.1,p43.1,p44.1,p45.1,p46.1,p47.1,p48.1,p49.1,p50.1,p51.1,p52.1,p53.1,p54.1,p55.1,p56.1,p57.1,p58.1,p59.1,p60.1,p61.1,p62.1,p63.1,p64.1,p65.1,p66.1,p67.1,p68.1,p69.1,p70.1,p71.1,p72.1,p73.1,p74.1,p75.1,p76.1,p77.1,p78.1,p79.1,p80.1,p81.1,p82.1,p83.1,p84.1,p85.1,p86.1,p87.1,p88.1,p89.1,p90.1,p91.1,p92.1,p93.1,p94.1,p95.1,p96.1,p97.1,p98.1,p99.1,p100.1,p101.1,p102.1,p103.1,p104.1,p105.1,p106.1,p107.1,p108.1,p109.1,p110.1,p111.1,p112.1,p113.1,p114.1,p115.1,p116.1,p117.1,p118.1,p119.1,p120.1,p121.1,p122.1,p123.1,p124.1,p125.1,p126.1,p127.1,p128.1,p129.1,p130.1,p131.1,p132.1,p133.1,p134.1,p135.1,p136.1,p137.1,p138.1,p139.1,p140.1,p141.1,p142.1,p143.1,p144.1,p145.1,p146.1,p147.1,p148.1,p149.1,p150.1,p151.1,p152.1,p153.1,p154.1,p155.1,p156.1,p157.1,p158.1,p159.1,p160.1,p161.1,p162.1,p163.1,p164.1,p165.1,p166.1,p167.1,p168.1,p169.1,p170.1,p171.1,p172.1,p173.1,p174.1,p175.1,p176.1,p177.1,p178.1,p179.1,p180.1,p181.1,p182.1,p183.1,p184.1,p185.1,p186.1,p187.1,p188.1,p189.1,p190.1,p191.1,p192.1]

set_option maxRecDepth 8192 in
theorem root {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : Claim P (1025540215,11,1568139264,[17,23,137,547],[(7,4),(5,4)]) :=
  closeGraph C hs cs ts (by decide +kernel) hchk 192 (by decide +kernel)

end H3Jump.Seed17

namespace H3Jump.Seed257
local instance rules : H3Jump.Rules := ⟨257⟩
private def v0 : ℕ := 4096
private def v1 : ℕ := 131071
private def v2 : ℕ := 65536
private def v3 : ℕ := 1024
private def v4 : ℕ := 8191
private def v5 : ℕ := 8192
private def v6 : ℕ := 262144
private def v7 : ℕ := 127
private def v8 : ℕ := 131072
private def v9 : ℕ := 512
private def v10 : ℕ := 524287
private def v11 : ℕ := 524288
private def v12 : ℕ := 1663
private def v13 : ℕ := 16384
private def v14 : ℕ := 2048
private def v15 : ℕ := 16381
private def v16 : ℕ := 0xbbdff84db4855c35afa6012e6314c5fae3183fe7090337a98badd63d
private def v17 : ℕ := 0x177937f78811ddbf83db13d4be2885c77e00000000000000000000000
private def v18 : ℕ := 0x2ba71edb7ec3b9b1fcc03010000000000000000000000000000000
private def v19 : ℕ := 0x15d61dbe9688c206fcc10b3161927c0ae65e55f4c428b346c8e871
private def v20 : ℕ := 1048447
private def v21 : ℕ := 32768
private def v22 : ℕ := 12241
private def v23 : ℕ := 0x3b983cbffc2f73fd032ef7bcefd02a988fd9cc810a3
private def v24 : ℕ := 0x7722112dbec3f968cc3f07091800000000000000000
private def v25 : ℕ := 0xf20838857a229bcffa6eee77a8e490b86b9f1ff7ad
private def v26 : ℕ := 0x1e3d6cf67ca855523233cf0cace0000000000000000
private def v27 : ℕ := 1048573
private def v28 : ℕ := 24571
private def v29 : ℕ := 19423
private def v30 : ℕ := 253951
private def v31 : ℕ := 1048576
private def v32 : ℕ := 2097152
private def v33 : ℕ := 262111
private def v34 : ℕ := 4194271
private def hs0 : List Hole := [(0x805a3e4b7345ae4828c1ee0023b49,11692,0x10090d586801c69c00000000000000,[],[(v4,v0),(1951,v3),(823,v9),(v7,64),(79,64),(17,16)]),(0x1f287e3c053182e0d1e33380c3e48574217715,v8,0x3e49914f75db4a121610000000000000000000,[],[(v1,v2),(40063,v21),(13183,v5),(v4,v0),(61,32),(17,16)]),(0x547d7f309c48d0a36a1,104,0xa742827b4b540000000,[137,257,547],[(103,64),(79,64),(61,32),(17,16)]),(0x4e1d8eee97c8e1a02e6525d,486,0x9bd6adfeaed1ab000000000,[547],[(313,256),(v7,64),(61,32),(17,16),(13,8)]),(0xdfb46f4e7fac43fee04be7afd,2129,0x1befec533c53e5ce7000000000,[],[(823,v9),(313,256),(67,64),(31,16)]),(0x4595c0f366dbb05e363756b,594,0x8adf4eaa2e5df0200000000,[],[(313,256),(103,64),(67,64),(31,16)]),(0xe6a67ec965dd4f5c9,80,0x1c38f59ea670000000,[137,257,547],[(79,64),(67,64),(31,16),(13,8)]),(0x3f30b2d8babf5301fb3,833,0x7e2bd19815400000000,[],[(191,128),(47,32),(37,32),(31,16),(13,8)]),(0x48a766853d1ea057157c7f7fa4e6b373ea6b,7928,0x9136212207193b789adf5998000000000000,[],[(7927,v0),(6121,v0),(751,v9),(37,32),(13,8)]),(0x115e3ae97193821fcc59099fbc1db03be1eeaf3e6ae53adb4150e822cd01,391712,0x22b85a75da6760596d11d6927f7e39400ae0780000000000000000000000,[],[(391711,v6),(v1,v2),(61561,v21),(v4,v0),(991,v9),(751,v9)]),(0x173f21266a4e38b9821a284c0dd743b9e332df9eb5d67156b21,66731,0x2e78a4132099c1af8d52293659e04d4bbe00000000000000000,[],[(61561,v21),(v22,v5),(v4,v0),(991,v9),(751,v9)]),(0x191f2279853d8d103f71c0afcbb6a5,3062,0x3232049b4f3286b7ac800000000000,[],[(3061,v14),(991,v9),(751,v9),(37,32),(13,8)]),(0x597b04bc181a36f69e383c7b8f2db7e8ea3de75,6122,0xb2d26236eab6188278323d27000000000000000,[],[(6121,v0),(6007,v0),(3967,v14),(v12,v3),(37,32)]),(0xce890950da4953fb1831f5d55fce03671531,315968,0x19ce16093a8849abc64d00000000000000000,[],[(315967,v6),(v1,v2),(v4,v0),(61,32),(37,32)]),(0x156b58f8ec816c0a29ae43c8a371,70164,0x2ad186d3a1440adca00000000000,[],[(v4,v0),(4937,v0),(61,32),(37,32)]),(0x4fed872983389e3ea7eca1856ea35377bd34bc2d,535266,0x9fc846b053668ee04a6180000000000000000000,[],[(v33,v8),(v1,v2),(v28,v13),(823,v9),(61,32),(37,32)]),(0x4c2e5f9939ec8068baf95a7d87c2074578f9741db7ee75910d,1217872,0x984ae3600f7dc02dc6e4ee0000000000000000000000000000,[],[(v20,v11),(v10,v6),(499711,v6),(v1,v2),(v28,v13),(823,v9),(37,32)]),(0x98619ed11e96c9354482df22e365cf7b5b884a8d,499712,0x1309f4bba7ccf66d6c48000000000000000000000,[],[(499711,v6),(v1,v2),(v28,v13),(v4,v0),(823,v9),(37,32)]),(0x6f67bb2ba90d8d42300490e7b605013da646376de13390fbcd,974432,0xdeb54f0c44447a314cd0d9be80000000000000000000000000,[],[(974431,v11),(786271,v11),(v10,v6),(v1,v2),(v4,v0),(61,32)]),(0xc0ad3cf4ff16410b3fffb9f00cba6bb35dd191313301f68ee84c6e9a0387,288792943,0x1812d638a62186c39683f97e2672b4f200000000000000000000000000000,[],[(1685503,v31),(v27,v11),(v20,v11),(786271,v11),(v1,v2),(61,32),(37,32)]),(0x77de09b09b76b6e72d35bf82e965e293039dd1da48b34b592d,1048448,0xef9fee62f753524d460c706200000000000000000000000000,[],[(v20,v11),(786271,v11),(v10,v6),(v1,v2),(823,v9),(61,32),(37,32)]),(0x2281fdd153c9140b91572c712ff4e7be792bac3a060aa591408ca0d7ff555,2096894,0x44fbe4ce1fe9d319b0fb61840709104e1c800000000000000000000000000,[],[(2096893,v31),(1948861,v31),(v10,v6),(v1,v2),(v28,v13),(61,32)]),(0x948d6a5dc3115c2f7ba64d506a42ae9b0c51c913a22ef7062d,1048448,0x128f7eec17f41c0d404be2e3200000000000000000000000000,[],[(v20,v11),(974431,v11),(v10,v6),(v1,v2),(v28,v13),(61,32)]),(0x9fe02150b780c595865b2d7fec44a87d13936a8d,v11,0x13f9a8a34f874e167a00000000000000000000000,[],[(v10,v6),(v1,v2),(v28,v13),(v4,v0),(823,v9),(61,32),(37,32)]),(0x13fc06a997c54bab5a40d0f817a798049573,351901,0x27f351469f0e9c2cf4000000000000000000,[],[(v1,v2),(v28,v13),(v4,v0),(823,v9),(61,32),(37,32)]),(0x9fe0853d00c8ddbf40e62833d156a8d,150231,0x13f9a8a34f874e167a00000000000000,[],[(v28,v13),(v4,v0),(823,v9),(61,32),(37,32)]),(0x1aa6cee4f163622251eff5dd7117,18515,0x3546a4a5059e6180000000000000,[],[(v4,v0),(6143,v0),(823,v9),(61,32),(37,32)]),(0x1ed10ba5e9cfedfd828a255f5ad7,26311,0x3d99ae5ece7f20bc000000000000,[],[(v4,v0),(7103,v0),(823,v9),(61,32)]),(0x8e2ead5245d807b5a7917,5901,0x11c236e1ac8a2080000000,[],[(823,v9),(61,32),(37,32)]),(0x1095e109ee86e18aea41c5bacf93,44516,0x2127afb71101a0afc00000000000,[],[(v4,v0),(3547,v14),(103,64),(61,32)]),(0x993d319f977bf5a54c157,4689,0x132351835b7e7c80000000,[],[(887,v9),(103,64),(61,32)]),(0x24369cce9fc3d062773ba5efacc3605a24f27c8ef9,698612,0x4864b97743389632b0000000000000000000000000,[],[(v10,v6),(499711,v6),(v1,v2),(37591,v21),(v4,v0),(311,256)]),(0x4bfd5022e8349fed25a4719ed107,77105,0x97e85702a63bfc38000000000000,[],[(37591,v21),(v4,v0),(311,256),(61,32)]),(0x847ad420e17971da59e21d51,25271,0x108d3f9433745000000000000,[],[(v4,v0),(311,256),(v7,64),(61,32),(37,32)]),(0xca382c403eb65870ca831911e2698bfa4c3176e3bcb1,2851110,0x19440fd449849a968ee864d4000000000000000000000,[],[(v10,v6),(246247,v8),(v1,v2),(1531,v3),(v7,64),(61,32)]),(0x35d1ad00eeeb591213825985b49e9a7,71692,0x6b965fa1ade3c851e2c800000000000,[],[(30781,v13),(1531,v3),(v7,64),(61,32)]),(0x1e7ead9d4e33d8873004a5ed,8976,0x3cf47b5f512ece0000000000,[],[(1531,v3),(v7,64),(61,32),(37,32),(13,8)]),(0xbcdb927f1dc585a8c62efba4b90eb0bcd2804c991921003935b,44992896,0x1798af2ef3ae0c7f8bc344b1e000000000000000000000000000,[],[(25100287,16777216),(2096893,v31),(v1,v2),(31231,v13),(v12,v3),(v7,64),(37,32)]),(0x3f21eb8acad60ca41d1698eff1f626f8bb7,669903,0x7e3504ca0856e2000000000000000000000,[],[(v1,v2),(31231,v13),(v4,v0),(v12,v3),(383,256),(v7,64),(37,32)]),(0x1f91058de831fa6b0bc0d2586227449,219245,0x3f1a8265042b7100000000000000000,[],[(31231,v13),(v4,v0),(v12,v3),(383,256),(v7,64),(37,32)]),(0x4a52c7446871377f74d43d782725a127657,158384,0x9493ecb855e216200000000000000000000,[],[(v1,v2),(36767,v21),(v4,v0),(v12,v3),(v7,64),(61,32),(37,32)]),(0x2b94c25568cbcbc12071337f695087bf6ee4c70a6e121f18b039c0d,38574928,0x571f51cbfc6d24f9cd02a197c308000000000000000000000000000,[],[(4811647,4194304),(v27,v11),(v33,v8),(v1,v2),(v12,v3),(383,256),(61,32)]),(0x486ae6df018a8fd3c3b08e2b052ee454ece0ee1874e98b7c9c5518d,9201279,0x90c4da8a51689afc5db980656000000000000000000000000000000,[],[(7995391,4194304),(v27,v11),(v33,v8),(v1,v2),(37591,v21),(v12,v3),(383,256)]),(0x38d5eb2145ac68d9ac8fb582bd5b2af5eca30346d5e9aa5ffd9710f,4194272,0x719e8734b2a3fb09e8726aaf9000000000000000000000000000000,[],[(v34,v32),(1568767,v31),(v10,v6),(v33,v8),(37591,v21),(v12,v3),(61,32)]),(0x97f56b1b516753fe4ebe2efa3f3a2889ca77734d1b2f,842155,0x12fc72f7fdc4d94b03c80000000000000000000000000,[],[(v10,v6),(v33,v8),(v1,v2),(37591,v21),(v12,v3),(383,256),(61,32)]),(0x12feafc340255284742854645273cf5fb33ae4d1,323125,0x25f8e5effb89b296079000000000000000000000,[],[(v33,v8),(v1,v2),(37591,v21),(v12,v3),(383,256),(61,32)]),(0x121abae306e5ac935e6d1c9117db116a66f321d28cdf40a26abaa6d,1048574,0x243136a2945a26bf176e60195800000000000000000000000000000,[],[(v27,v11),(v20,v11),(499711,v6),(v1,v2),(37591,v21),(v12,v3),(383,256)]),(0x121b504441b9807692e3eb362c4b7245f0be16330914f,v11,0x24325cbba19c4b1958000000000000000000000000000,[],[(v10,v6),(499711,v6),(v1,v2),(37591,v21),(v4,v0),(v12,v3),(383,256)]),(0x4bfd31f5dcc1a74f74f0d6543205da2f14f,289437,0x97e85702a63bfc380000000000000000000,[],[(v1,v2),(37591,v21),(v4,v0),(v12,v3),(383,256),(61,32)]),(0x25feabfa445df5d6b563c5dbfbf0eb1,68779,0x4bf42b81531dfe1c000000000000000,[],[(37591,v21),(v4,v0),(v12,v3),(383,256),(61,32)])]
private def hs1 : List Hole := [(0x423d70e14134f29f764c22ec1b7,48613,0x8469fca19ba2800000000000000,[],[(v4,v0),(v12,v3),(383,256),(v7,64),(61,32),(37,32)]),(0x211fc16eac0fd9ce899a5e49,6127,0x4234fe50cdd1400000000000,[],[(v12,v3),(383,256),(v7,64),(61,32),(37,32)]),(0x3a4800e00d703d5bb5ae2f15bd7,11216,0x747fb5a6cc9ef80000000000000,[],[(6143,v0),(1951,v3),(383,256),(v7,64),(37,32),(13,8)]),(0x21573d34ce370b2501580b6bc64d54a51809603,178027,0x42a694997e81055c34800000000000000000000,[],[(v1,v2),(98047,v2),(9397,v5),(v4,v0),(1951,v3),(13,8)]),(v25,248971,v26,[],[(123121,v2),(v4,v0),(1951,v3),(383,256),(v7,64)]),(v25,124486,v26,[],[(123121,v2),(v4,v0),(1951,v3),(383,256),(v7,64)]),(0x1eae90eae1a48659e9b2aedcfc9cf478a13cdf0219428e160f03,v11,0x3d55e954a112c2df32d476bc0800000000000000000000000000,[],[(v10,v6),(249727,v8),(v1,v2),(61561,v21),(v4,v0),(383,256),(v7,64)]),(0x40682e8f6884bf8eb00f9249fef04d5f09e20ba3c61921d,262112,0x80c12313ff5346464c10024c84000000000000000000000,[],[(v33,v8),(v1,v2),(61561,v21),(1951,v3),(383,256),(v7,64)]),(0x101a907f02390239fe62573dcf7a03065b6cf52bd83,v8,0x20314a4f524f640cb3699be00000000000000000000,[],[(v1,v2),(61561,v21),(v4,v0),(1951,v3),(383,256),(v7,64)]),(0x80d4c46273f94bcc98f9066aff0597b5a7427d,61900,0x1018a527a927b20659b4cdf0000000000000000,[],[(61561,v21),(v4,v0),(1951,v3),(383,256),(v7,64)]),(0x892656ae61a79d69cee484b37e10024925,30865,0x1122a4f451d613347a58000000000000000,[],[(30781,v13),(v4,v0),(1951,v3),(383,256),(v7,64)]),(0x4a03360f0c5899f913fd47fd649334d6ad,210938,0x93f4ec6ea664fec1faa000000000000000,[],[(v15,v5),(15607,v5),(383,256),(v7,64),(37,32),(13,8)]),(0x91ba660fcda5b275d209984c56a38f9141d894633cd9f9a6a85,262112,0x12352615dcfac716596e1eda8ef3c00000000000000000000000,[],[(v33,v8),(v1,v2),(98047,v2),(75181,v2),(15607,v5),(13,8)]),(0x246fc61e15e1a122e5e24e9e1e415d7f93d2a8a2be7521b,262143,0x48d6df0e6c5e7f4d60237c8620000000000000000000000,[],[(v1,v2),(98047,v2),(75181,v2),(15607,v5),(v4,v0),(13,8)]),(0xc2d6e84a2c928aef76be5942cf0206d40eb71b,75182,0x1857da40fa1b9225e3f924f0000000000000000,[],[(75181,v2),(15607,v5),(v4,v0),(383,256),(13,8)]),(0x1281ab97ce33d0ec101012c03a27871,15608,0x24fe630ec20f502b000000000000000,[],[(15607,v5),(v4,v0),(383,256),(v7,64),(37,32),(13,8)]),(0x4db625c19b50e5d6a2076d2a3d7,v5,0x9b54f233bb7ea00000000000000,[],[(v4,v0),(1951,v3),(383,256),(v7,64),(37,32),(13,8)]),(0x26dc49c31bc150f5d8b27c29,3969,0x4daa7919ddbf500000000000,[],[(1951,v3),(383,256),(v7,64),(37,32),(13,8)]),(0x5b7e462b95cb5d97230319ea381,v5,0xb6dd721df38c6a0000000000000,[],[(v4,v0),(2297,v14),(v7,64),(61,32),(37,32),(13,8)]),(0x41c008cee7512f7e1b738833,3302,0x836128a8586b3b0000000000,[],[(3301,v14),(383,256),(61,32),(37,32)]),(0x5195cbcd50f865bd48737,1308,0xa2f8996470c8000000000,[],[(383,256),(v7,64),(61,32),(37,32),(13,8)]),(0x26502d4530a0094bcd479b2d,1938,0x4c8d460d6df9f20000000000,[],[(v12,v3),(443,256),(v7,64),(61,32)]),(0x3a4ea25f93fecfc455fb271622f093,9404,0x748c739eaadd596320000000000000,[],[(v4,v0),(2657,v14),(1951,v3),(v7,64),(13,8)]),(0x48708804dbff4b59c3c05c662c2ddf,v5,0x90c972ee86712c6560000000000000,[],[(v4,v0),(3301,v14),(1951,v3),(443,256)]),(0x5e5db8ee262d58efa8053,895,0xbc6f715c2267400000000,[],[(443,256),(v7,64),(61,32),(13,8)]),(0xaae98501adc2a07e3f4288fe5f00c9,262025,0x155aa609e7a310dbf00000000000000,[],[(15583,v5),(v4,v0),(887,v9),(v7,64),(13,8)]),(0x2cea4c283d704ad2b6327fd8890248e4b602581db27fc0b411,33409001,0x59ca157e9d50710e75ad659565c00000000000000000000000,[],[(v34,v32),(v27,v11),(v15,v5),(887,v9),(487,256),(v7,64),(13,8)]),(0xb3a9aef4336637c49c081b3395139fc367b51fb,818311,0x16729367420d7c55970000000000000000000000,[],[(v10,v6),(v1,v2),(v15,v5),(887,v9),(487,256),(v7,64),(13,8)]),(0x2ceca2e741c3bdf4fe0c32ecf57,13927,0x59cd1c05e865348000000000000,[],[(v4,v0),(887,v9),(487,256),(v7,64),(13,8)]),(0x4182d4ecc2a957a997e8b274bf3f25,8857,0x82f28c6e3c7faf4200000000000000,[],[(v4,v0),(4603,v0),(487,256),(v7,64),(37,32),(13,8)]),(0x395c2f314c1ba6befb12c7d622f,6092,0x729c4505fe1d2da788000000000,[],[(6091,v0),(487,256),(37,32),(13,8)]),(0x19d67d32cdfbb16bad21542242e41c68a308f,9398,0x33a4daceb4543e25e8ce00000000000000000,[],[(9397,v5),(v4,v0),(6143,v0),(5843,v0),(v12,v3)]),(0x67bd228ec287609d214df,1513,0xcf1bed9a4f53800000000,[],[(487,256),(v7,64),(37,32),(13,8)]),(0x67bd228ec287609d214df,757,0xcf1bed9a4f53800000000,[],[(487,256),(v7,64),(37,32),(13,8)]),(0x1cf4b1e875c19a2ef8e1210cccb3749ad,128425,0x39e262240d5d2b2c11300000000000000,[],[(v4,v0),(3547,v14),(1951,v3),(761,v9),(13,8)]),(0x368838038daeb84e649,593,0x6ca5bb984b300000000,[],[(v7,64),(61,32),(37,32),(13,8)]),(0xc2d825328cfdae91c2f7e20851d8c6c2651,14433,0x1857bc9b93a362af556a5c00000000000000,[],[(v4,v0),(6121,v0),(487,256),(191,128),(37,32),(13,8)]),(0x41333a7983d40b1387fc474165dd7,3062,0x824b5da8ee41caa0db00000000000,[],[(3061,v14),(487,256),(191,128),(37,32),(13,8)]),(0x6dec48984bf55b537,89,0xd94b7730966000000,[137,257,547],[(61,32),(37,32),(13,8)]),(0x1cb951a997011ddfc273d0b162b,v5,0x3969f48a127b758000000000000,[],[(v4,v0),(743,v9),(383,256),(103,64),(73,64)]),(0x1dd805f76d3d64e7bbef0350dd59df886b34be5,v11,0x3ba90750f21e3fc414400000000000000000000,[],[(v10,v6),(126943,v2),(v4,v0),(823,v9),(383,256),(73,64)]),(0x171c577a87e57a2e8038d5c3331d33eab3c5708f6cbb,810884,0x2e3342c71adf588d0000000000000000000000000000,[],[(786431,v11),(v10,v6),(v1,v2),(v4,v0),(3967,v14),(823,v9),(383,256),(73,64)]),(0x31867d0dd9b8e6d535c99367e0643861c1216ce0c4c747370526b1,248373685,0x63016344f8ad8cdf22d802de320000000000000000000000000000,[],[(1685503,v31),(v27,v11),(v20,v11),(v1,v2),(3967,v14),(383,256),(73,64)]),(0x3bae1e8e43ef3d21adda6e0e3d3d9aea7f9d30037e336ed5abc0b1,9525849,0x774e4527a4ab2fbe808a3678288000000000000000000000000000,[],[(2031103,v31),(v27,v11),(v20,v11),(v1,v2),(823,v9),(383,256),(73,64)]),(0x2e186cba41215d25f95d22e6e7edc46f4b18b8438f18a85c5,1568768,0x5c260a9877f17a77b435e0000000000000000000000000000,[],[(1568767,v31),(v20,v11),(v10,v6),(v1,v2),(3967,v14),(823,v9),(73,64)]),(0x3186865712e93a60f0bbc08b147e4c396f6c31c50e1c39dc5,1685504,0x63016fa526a231b3690e70000000000000000000000000000,[],[(1685503,v31),(v20,v11),(v10,v6),(v1,v2),(3967,v14),(383,256),(73,64)]),(0x1ecf7ec3fe07c33119c6a771d828b1c265bc6759ca3b,1048448,0x3d97c1915b88acc2fa20000000000000000000000000,[],[(v20,v11),(v10,v6),(v1,v2),(3967,v14),(823,v9),(383,256),(73,64)]),(0x1ed0716da8c724553a1c97231b4e6562d5d4d04a4631,1048574,0x3d99a6ab98b346ec1be8800000000000000000000000,[],[(v27,v11),(v1,v2),(v4,v0),(3967,v14),(823,v9),(383,256),(73,64)]),(0x3da0f61d9d05c3f78fc8689d09ef2b6cbb,226647,0x7b335cbd9cfe4178000000000000000000,[],[(v1,v2),(v4,v0),(3967,v14),(823,v9),(383,256),(73,64)]),(0x1ed08a7713be6bdafdd1b3375e9345,83046,0x3d99ae5ece7f20bc00000000000000,[],[(v4,v0),(3967,v14),(823,v9),(383,256),(73,64)])]
private def hs2 : List Hole := [(0xfe9074c65e10bb92e4320c5,2590,0x1fcb30b50fbd7c4000000000,[],[(823,v9),(383,256),(73,64),(31,16)]),(0x63c340efc70d2cd62911014dafb34d4661067aae9d27113f1dae1c5b9,9055737,0xc76f26b53b13b6396939cc77aa8e70000000000000000000000000000,[],[(v10,v6),(210943,v8),(v1,v2),(126943,v2),(v15,v5),(6121,v0),(73,64)]),(0x3dfd280434a6b6372bd4ac35594b717970c855da67553db9,145586,0x7beb96cf0e56cfac5f354fd30e0400000000000000000000,[],[(v1,v2),(126943,v2),(v15,v5),(6121,v0),(103,64),(73,64)]),(0x10005cac0f9dfa11fd51f6262e93cb1219c45a99,89381,0x1ffccbdf7d7956320b484acff000000000000000,[],[(v15,v5),(6121,v0),(3967,v14),(103,64),(73,64)]),(0x400472e5a13b77118a1a51d49045ef8fa1cd,11988,0x7ff72f376fa0d5cedb980800000000000000,[],[(v4,v0),(6121,v0),(3967,v14),(103,64),(73,64)]),(0x1b47248ce626a97d48025e3eb3bed3d5394dfddd6723,v8,0x3687c64f4b75f976567263ca38800000000000000000,[],[(v1,v2),(v22,v5),(9343,v5),(3967,v14),(103,64)]),(0x2003398c9d02a39de1fc38cc0e836be33,6122,0x3ffb979bb7d06ae76dcc0400000000000,[],[(6121,v0),(3967,v14),(103,64),(73,64)]),(0x403f5a172de0b69b93ccdfbce71d68d4c7bb,11904,0x806ce861c943fecdc2e00000000000000000,[],[(v4,v0),(6143,v0),(3967,v14),(3061,v14),(103,64),(73,64)]),(0xbd3fecda19b49eee14be02b2b670dfe693ed8ec45bbab24f,v11,0x17a53295ea0cbc2e1dc1afec0000000000000000000000000,[],[(v10,v6),(v1,v2),(9343,v5),(v4,v0),(7933,v0),(3061,v14),(103,64)]),(0xbd4063224bd60821b515b35e2b3a5fb52d0b24f,72967,0x17a53295ea0cbc2e1dc1afec0000000000000000,[],[(9343,v5),(v4,v0),(7933,v0),(3061,v14),(103,64)]),(0x156c0336273cb1e91607ed7645afbb,3968,0x2acef820986bff99eba00000000000,[],[(3967,v14),(3061,v14),(103,64),(73,64)]),(0xb5f344a0a25d652e3e79612f66b9695e9d62643,76463,0x16bb9860b9a07b35549a64a18000000000000000,[],[(9343,v5),(v4,v0),(6121,v0),(4943,v0),(31,16)]),(0xee632abb2b5dc93ac79042a3751b174d0d9b0cd,19420,0x1dc8844b6fb0fe5a330fc1c24600000000000000,[],[(v22,v5),(v4,v0),(4943,v0),(73,64),(31,16)]),(0x54c748ddbe55980e6e6dc67c3e8869e7e0e8d3e9c01,40047,0xa979a5bd36285d5d6db6f013b000000000000000000,[],[(v28,v13),(9343,v5),(v4,v0),(6121,v0),(103,64),(31,16)]),(0xe6e5d9a3673393ff39a5ccf985c194ec7ac524c2ae52d8b371a55e4fac223,1380452,0x1cd9595712ead4cbae3c37fa162e6180000000000000000000000000000000,[],[(v20,v11),(v10,v6),(v30,v8),(v1,v2),(13183,v5),(v22,v5),(6143,v0),(73,64)]),(0x1cdda78b1b92016120b6d0141564640f45067ce610d57b0a70a3,278898,0x39b480522866eccec2ee876867a0000000000000000000000000,[],[(v30,v8),(v1,v2),(13183,v5),(v22,v5),(v4,v0),(6143,v0),(73,64)]),(0x10a1fcf42aef948c71c8b3aa66bc40fd12c5b2b6da1b1fa0a4d9676140fe09,783422,0x214011a12e290ef634e00e93792b994b9a0000000000000000000000000000,[],[(783421,v11),(v10,v6),(v1,v2),(13183,v5),(v4,v0),(6143,v0),(73,64),(31,16)]),(v23,131989,v24,[],[(13183,v5),(v22,v5),(v4,v0),(6143,v0),(73,64),(31,16)]),(v23,65995,v24,[],[(13183,v5),(v22,v5),(v4,v0),(6143,v0),(73,64),(31,16)]),(0x47bc79123c978d88c0bc7a8b583d4c59a279152d32da697,70375,0x8f67a33e80d4e89d7af4a8e517450000000000000000000,[],[(63487,v21),(v15,v5),(v22,v5),(6143,v0),(103,64),(73,64)]),(0x4a0d2c8385453cb39a4225fd6986ed4ae6fbdb01169,66753,0x9407e251091dd7583cdb850d8360000000000000000,[],[(v15,v5),(v22,v5),(6143,v0),(103,64),(73,64),(31,16)]),(0x297df95f30237d5e73d4c5926eaf356cce8d2a26991a60f,211407,0x52f209bc9ccf0f8d0649e17ec8c78580000000000000000,[],[(v28,v13),(24481,v13),(v4,v0),(103,64),(73,64),(31,16)]),(0x12842952d1331d92496bfa8f1916e8659e8264dd,12242,0x250320ad47b1b363aa5433e50000000000000000,[],[(v22,v5),(v4,v0),(6143,v0),(103,64),(73,64),(31,16)]),(0x16a7c123a81e139bcfd28ce7cdf907254ac8020cf64fe202ca066e97,3136082,0x2d4a342b1af2093fc1b3dec26a645700000000000000000000000000,[],[(v10,v6),(v1,v2),(v15,v5),(13183,v5),(v22,v5),(9343,v5),(31,16)]),(0x16a7cf4c88436bd12ab110d965d5d5bd5a00fcf1bec6e97,101465,0x2d4a342b1af2093fc1b3dec26a645700000000000000000,[],[(v15,v5),(13183,v5),(v22,v5),(9343,v5),(31,16)]),(0x42195f77534b03e0ce9c1c7a2932134b3,v5,0x8417eeacd6537159a8df0000000000000,[],[(v4,v0),(6121,v0),(103,64),(73,64),(31,16)]),(0x161e57da78a988c7e1929b7bdc5,3062,0x2c307c009d56b5440c000000000,[],[(3061,v14),(103,64),(73,64),(31,16)]),(0x4f2f1c8c1709dee5371e3,625,0x9e0ae3347ff3800000000,[],[(383,256),(103,64),(73,64),(31,16)]),(0x23590a3ee230fc614cc0f0c0d4a98b459cab,1035352,0x46a9ca828ce6b80000000000000000000000,[],[(v10,v6),(v1,v2),(v4,v0),(1487,v3),(191,128),(v7,64),(73,64),(13,8)]),(0x11ad1d9436ba795136770355,7543,0x2354e54146735c0000000000,[],[(1487,v3),(191,128),(v7,64),(73,64),(13,8)]),(0x2434343b104ad41a9154775a2df,75791,0x485f728194706e0000000000000,[],[(v4,v0),(1523,v3),(191,128),(73,64),(31,16),(13,8)]),(0x2b550127d8917e365d52a8695d53e183a3714e7,316041,0x569fcc8b75d21f6641408000000000000000000,[],[(v30,v8),(74167,v2),(v15,v5),(v12,v3),(191,128)]),(0x851fbe31228995fdc51eb52c14321c3c28be35e2c0966de6baaa1fc14c79ec4291,955117972,0x10a205594c66d61cc01986d4029e2ca100000000000000000000000000000000000,[],[(260045791,134217728),(3405823,v32),(v10,v6),(149503,v8),(v1,v2),(v15,v5),(191,128),(v7,64)]),(0x11bb46345a3850b853142fda1d9a8436bc0be768cac2c20ee3a651,7815693,0x237265e7ae8305aae9f20400000000000000000000000000000000,[],[(3405823,v32),(v10,v6),(v30,v8),(149503,v8),(v1,v2),(v15,v5),(191,128),(v7,64)]),(0xa93acc66f8be5b070e8ab8b0fd46741b74c9c2bbc9e38b6cacb12d3696a47a176b3ccbb00e8cd148b1,137437872128,0x1524dff1c6c3e53b0c7dd4c140a475c01b7cdf000000000000000000000000000000000000000000000,[],[(137437872127,68719476736),(2147483647,1073741824),(16777183,8388608),(8126431,4194304),(149503,v8),(v15,v5),(v12,v3),(191,128),(v7,64)]),(0x1526694c043c9780404e7fee22df8253dd788c34450ad44840066bb6ba56478e91,33548288,0x2a47df8497547722ac03c23b3b8290300000000000000000000000000000000000,[],[(33548287,16777216),(8126431,4194304),(v34,v32),(v10,v6),(149503,v8),(v12,v3),(191,128),(v7,64)]),(0x15275c3c89414ca31c304276b75a94e1d664a1b6275479958265ee1bc3da703c19,33554168,0x2a49c52cc62d633bc563222ee58ec8321000000000000000000000000000000000,[],[(33554167,16777216),(8126431,4194304),(v10,v6),(149503,v8),(v15,v5),(v12,v3),(191,128),(v7,64)]),(v19,10920485,v18,[],[(v34,v32),(v10,v6),(v30,v8),(149503,v8),(v15,v5),(v12,v3),(191,128),(v7,64)]),(v19,5460243,v18,[],[(v34,v32),(v10,v6),(v30,v8),(149503,v8),(v15,v5),(v12,v3),(191,128),(v7,64)]),(0x5758a4040eb51fb1575b9dd0c3a9950f0a551926f19ae1af,2372128,0xae9cd2bc646d18fe7f800000000000000000000000000000,[],[(v10,v6),(v30,v8),(149503,v8),(v1,v2),(v15,v5),(v12,v3),(191,128),(v7,64)]),(0xaeb15dde492608876fc8299a8c867baee4200ed1e51,429385,0x15d39a578c8da31fcff0000000000000000000000000,[],[(v30,v8),(149503,v8),(v1,v2),(v15,v5),(v12,v3),(191,128),(v7,64)]),(0x857d903fcb3f4a3437766b74e373c4696fddac55e01892bf,560933,0x10adbc494da72ab0d97784000000000000000000000000000,[],[(v10,v6),(388111,v6),(149503,v8),(v1,v2),(v15,v5),(v12,v3),(31,16)]),(0xe3f0490d661990ce51f948c7842560568fa46c8cc51,256977,0x1c7aac73fca745f085ac000000000000000000000000,[],[(v30,v8),(195071,v8),(v1,v2),(v15,v5),(v12,v3),(191,128),(73,64)]),(0x104accfc28b67be3596077c3763380e2d77bee238be1,253952,0x2091c04ea3bb59697848200000000000000000000000,[],[(v30,v8),(223087,v8),(v1,v2),(v15,v5),(v12,v3),(v7,64)]),(0xd203d68e8470598ab779ca853da7536704c8388d3374463bc5461a964d,5658959,0x1a3d683510d373f962a67218cb12fc00000000000000000000000000000,[],[(v34,v32),(v10,v6),(388111,v6),(v30,v8),(242797,v8),(v15,v5)]),(0x11bb4bbfb1d270edfa96abb7cd395556acd00488fb83,253952,0x237265e7ae8305aae9f2040000000000000000000000,[],[(v30,v8),(242797,v8),(v1,v2),(v15,v5),(191,128),(v7,64)]),(0x14536fc3dca6a68b632a148d16c5492d100c5bef58ad50d9673a48c4cdde177bb2be5,23664399,0x28a21dae92bfa8005bcfa9400e34cc0564bc1d7000000000000000000000000000000,[],[(v34,v32),(v27,v11),(776221,v11),(507901,v6),(v15,v5),(v12,v3),(73,64)]),(0x6dd507a44d948db6be46a3d260e21db39d5bb5c7fde3cf05fbfc3,v11,0xdb9036e37b16d98888be84b720000000000000000000000000000,[],[(v10,v6),(507901,v6),(388111,v6),(v1,v2),(v15,v5),(v12,v3),(73,64)]),(0x4c9404944c2798d90046a5a5589f7ca09aa19af,253952,0x9915c3467b1d0460e0000000000000000000000,[],[(v30,v8),(v1,v2),(v15,v5),(v12,v3),(191,128),(v7,64),(73,64)]),(0x13c31f0e4d37331cf47cccf009b16cfc651,v8,0x27817cb75993e0190000000000000000000,[],[(v1,v2),(v15,v5),(v12,v3),(191,128),(v7,64),(73,64),(31,16)])]
private def hs3 : List Hole := [(0x9e19477f0d791fa433b8815c8e39af,48579,0x13c0be5bacc9f00c800000000000000,[],[(v15,v5),(v12,v3),(191,128),(v7,64),(73,64),(31,16)]),(0x15a9cababf7cb18077b5f378cb7ee078013dca6f3714bb32a3e0c8659f7,41606272,0x2b4e83a7b934ab71367486b27ae18080000000000000000000000000000,[],[(2096893,v31),(v27,v11),(v1,v2),(63487,v21),(18541,v13),(v12,v3),(191,128)]),(0xad53f1341a532278a13368e8081602022a4adba95a89b4ff,1048448,0x15a7f322dd7487d9905020000000000000000000000000000,[],[(v20,v11),(v10,v6),(v1,v2),(63487,v21),(18541,v13),(v12,v3),(191,128)]),(0x15ab2f9002def5e16e67713ebef03b6def6f57f,231709,0x2b5140cfc1671aebf8000000000000000000000,[],[(v1,v2),(63487,v21),(18541,v13),(v4,v0),(v12,v3),(191,128)]),(0x27882c41d674555d0d4abfd821b,12250,0x4f05719a3ff9c00000000000000,[],[(v4,v0),(v12,v3),(191,128),(v7,64),(73,64),(31,16)]),(0x18ac3536164c3434eb84ce10e20f6ff668041a6423d4589cd38a4357,4789348,0x3152a3bb5e16d16ea78959c7af476a00000000000000000000000000,[],[(v34,v32),(v10,v6),(52813,v21),(v15,v5),(3967,v14),(191,128),(73,64)]),(0x7a77d773125f03bec54a25537079e9bbe282d,34580,0xf4d13677bb3b45e447c1e8000000000000000,[],[(26407,v13),(v15,v5),(3967,v14),(191,128),(73,64)]),(0x4bff8c2f9fed9ef3d846cd225dc727,v5,0x97e85702a63bfc3800000000000000,[],[(v4,v0),(3967,v14),(3301,v14),(191,128),(73,64)]),(0x10c70cb8326f620467d638fc58ddb293d9,9344,0x21893a6f4b6898f8c00000000000000000,[],[(9343,v5),(v4,v0),(6143,v0),(3301,v14),(191,128),(31,16)]),(0x273d549997467f743ddb43a7,3302,0x4e6766b70b79cc8000000000,[],[(3301,v14),(191,128),(73,64),(31,16)]),(0xcc5ae347b083872082b75d1932228fde9,11560,0x1987ce8de5385815c5c000000000000000,[],[(v4,v0),(7933,v0),(4583,v0),(v7,64),(73,64),(13,8)]),(0x8311b52527db49f6a402fcefe5d19d,7592,0x105f36bb5f453481800000000000000,[],[(7591,v0),(6143,v0),(3967,v14),(191,128),(v7,64)]),(0x44775b6dc9afbe88016e373a5d5e58d704f0d,16382,0x88dbdc228790623dc2b800000000000000000,[],[(v15,v5),(7933,v0),(6143,v0),(191,128),(v7,64),(73,64),(13,8)]),(0x111ea44b25f1b6f693ea7ccc70ece15051,v5,0x223808c8e82b59ea400000000000000000,[],[(v4,v0),(7933,v0),(6143,v0),(191,128),(v7,64),(73,64),(13,8)]),(0x23805bfbf1a67dc5b2c381f3d8ba7a3a55d627ada8e4ab0449bd2d,v11,0x46f85f637c6b51179446df7a000000000000000000000000000000,[],[(v10,v6),(v1,v2),(126943,v2),(v28,v13),(9931,v5),(9343,v5),(v4,v0),(v7,64)]),(0x30e2a074852dfa91a3005daac1ef239a42be9,16602,0x61b84eae60a51164f40000000000000000000,[],[(9931,v5),(9343,v5),(v4,v0),(6143,v0),(3967,v14),(v7,64)]),(0x9175caea320bce5b17a2c27afe54d15f74d11e03b5493ee595d65,v11,0x122c965036cd08cf6cb960cea18000000000000000000000000000,[],[(v10,v6),(v1,v2),(v28,v13),(18541,v13),(v15,v5),(9931,v5),(3967,v14)]),(0x46b91f6875d27e4f98f1ff7e71b,6144,0x8d53950519cd700000000000000,[],[(6143,v0),(3967,v14),(191,128),(v7,64),(73,64),(13,8)]),(0x2f280bf0cdea3df7a59d90e5,3968,0x5e37b8ae1133a00000000000,[],[(3967,v14),(191,128),(v7,64),(73,64),(13,8)]),(0x30b09bd956312a5d3519b,1242,0x6141c6e53b0c000000000,[],[(191,128),(v7,64),(73,64),(31,16),(13,8)]),(0xed315b1b975cf5cb3fb6eb4673,11511,0x1da20a99d7fda80000000000000,[],[(v4,v0),(383,256),(311,256),(v7,64),(73,64),(31,16)]),(0x27bbe5c2f81530990c61dd9c0ac7b1fac13f64a404663,118195,0x4f6e272d9db8d9fecea3b2053a0000000000000000000,[],[(11887,v5),(9343,v5),(v4,v0),(6121,v0),(v12,v3),(v7,64)]),(0xed82476f3955554cecc6eeb05b3f6cf4a42bdffb7df8baa48e7dd,190208,0x1dacc31b06c0a35135eb1fedfbdf28000000000000000000000000,[],[(190207,v8),(v1,v2),(v22,v5),(9343,v5),(v4,v0),(v12,v3),(v7,64)]),(0x6009bcd4cd5163cfcc3fd5b15f33ae667f2433,v5,0xbff2c6d3277140b649640c0000000000000000,[],[(v4,v0),(6121,v0),(v12,v3),(743,v9),(v7,64),(73,64)]),(0x2b00cfd8dfac7a076117549d59311,1664,0x55e584da91a6b4ca8000000000000,[],[(v12,v3),(1531,v3),(743,v9),(v7,64),(73,64)]),(0xc2a78b4d3103e6ff4a2e575d55055056be19d392b13f7f9def3032f7,95072,0x1851f77f590ed2a0f9e715fbebf4cc9737db413000000000000000000,[],[(95071,v2),(52813,v21),(v22,v5),(v4,v0),(73,64)]),(0x19d3bf156f76cc7c8b3c88635315fb9b01ad938e2f82b,12242,0x33a048e8e1aa50badf8e8834d23e18000000000000000,[],[(v22,v5),(v4,v0),(3301,v14),(2971,v14),(73,64)]),(0x45252e57ae94d8da5746ed075c144471381cc5,6122,0x8a2fdaf42e72afdadb38d70596000000000000,[],[(6121,v0),(3301,v14),(2971,v14),(73,64)]),(0x8e5ef5c20e82e0da8f7851156cd8a56eb6712c53d,70915,0x11c9a8cc46dc9ebe7df3c790a62800000000000000,[],[(v22,v5),(3967,v14),(v12,v3),(761,v9),(73,64)]),(0x20ea5a80dbb2e09020fe49662e9c395b,3062,0x41c4288cea2a0bc645dc000000000000,[],[(3061,v14),(v12,v3),(761,v9),(73,64),(31,16)]),(0x1553a7d517b1022fdb8eeb8c0c62d7fb,1999,0x2a9cdce86e41b3b07580000000000000,[],[(v12,v3),(1531,v3),(1523,v3),(991,v9),(73,64)]),(0x1519bc4b15982938dc8e942232da4cac62116395f5d73,v5,0x2a2c62a9f095241c6ea3d8bb5e1d00000000000000000,[],[(v4,v0),(7927,v0),(6121,v0),(6091,v0),(73,64),(13,8)]),(0x173ca3754bde257678e9d5a20794bf3ab7ba1f31a39e3,v5,0x2e70ccfab65af6981a61a4a7400000000000000000000,[],[(v4,v0),(7927,v0),(6143,v0),(6121,v0),(v12,v3),(v7,64),(73,64)]),(0x179f3f70198558cf594cd345,992,0x2f1bdc570899d00000000000,[],[(991,v9),(383,256),(v7,64),(73,64),(13,8)]),(0x41427dc97f965644a25,166,0x81ad0931a4100000000,[257,547],[(v7,64),(73,64),(31,16),(13,8)]),(0x55c1cf87dee06ee3a5660dbb7432e92c93dd5a96d42b0e361,586709,0xab6f7aa3d58ee0f87fee20900000000000000000000000000,[],[(v10,v6),(388111,v6),(v1,v2),(126943,v2),(1531,v3),(823,v9),(37,32)]),(0x1daba33b2cfd5649559d85662acd4f73e91,40556,0x3b4ff535ae38daf91240000000000000000,[],[(v4,v0),(7873,v0),(1531,v3),(823,v9),(191,128),(37,32)]),(0x7b8175055513b4f60f70d6abfc2f,3653,0xf6d4b6ae1b105e90000000000000,[],[(1531,v3),(823,v9),(191,128),(v7,64),(37,32),(31,16)]),(0x94b79143635551a871c6b4ba9017,4171,0x12927d970abc42c40000000000000,[],[(1531,v3),(991,v9),(191,128),(v7,64),(103,64),(37,32)]),(0x44b30cfe0ce6af8001475,211,0x88af7864c1b0000000000,[257,547],[(191,128),(v7,64),(103,64),(37,32),(31,16)]),(0x1cd50ed8357f4e83,38,0x38137998ed000000,[43,137,257,547],[(37,32),(31,16),(13,8)]),(0x218fb6537bdf13aaa89f379ba1dd15fb41ee14e24a5,154592,0x4317696d65787e43a8cc8fc00000000000000000000,[],[(154591,v8),(v1,v2),(79087,v2),(v4,v0),(61,32),(47,32)]),(0x3a9903ce9a01e8a7e63f02bca989bae2bb8131,146102,0x75241cc6cc0b64a5ce00000000000000000000,[],[(v1,v2),(v15,v5),(6143,v0),(4831,v0),(103,64),(61,32),(47,32)]),(0x2bf29e387f81eef003ccd977eb5691b359,28718,0x57da2b458cfe9315ce0000000000000000,[],[(v28,v13),(v4,v0),(4831,v0),(103,64),(61,32),(47,32)]),(0x3a9db5575a3e8a10970edc48a45,6144,0x7527c604fc33464000000000000,[],[(6143,v0),(4831,v0),(103,64),(61,32),(47,32)]),(0x4e286ce6c8f7ffd05c115b26245,v5,0x9c350806a599b30000000000000,[],[(v4,v0),(4831,v0),(103,64),(61,32),(47,32)]),(0x21232ee4b37d92f15aca5,1763,0x4234fe50cdd1400000000,[],[(151,128),(103,64),(61,32),(47,32)]),(0x2a07800e3a4cb7b3dd204b58edfceaaea90b,118865,0x5404cdb3b999cd3a999af000000000000000,[],[(29023,v13),(v4,v0),(6007,v0),(103,64),(61,32)]),(0x7201cd10f5e5667f36c1231d9f133c135e2a089,218454,0xe3e8a82d023d3d5036000000000000000000000,[],[(v1,v2),(13183,v5),(v4,v0),(1531,v3),(607,v9),(487,256),(47,32)]),(0x4361b54f538e950a3e84cbeb1c66a65b3d7,41860,0x86b2d33d65ac457ae6c0000000000000000,[],[(15583,v5),(v4,v0),(1531,v3),(607,v9),(103,64),(47,32)])]
private def hs4 : List Hole := [(0x3ec87f5cafe89e3e9e6490843e01a0cff463ec9,123733,0x7d81c8bff140afc6e1f40800000000000000000,[],[(48991,v21),(v29,v13),(v4,v0),(487,256),(103,64),(47,32)]),(0x3e4cf48bbb1d8b732cf93c98d115c1b06b3902385879a13,v11,0x7c8b3b668089a12d23ad340000000000000000000000000,[],[(v10,v6),(v1,v2),(15583,v5),(v4,v0),(3061,v14),(751,v9),(103,64),(19,16)]),(0x3e4d1b7be8662afb494fe7bb0d55ab8a459a13,78924,0x7c8b3b668089a12d23ad340000000000000000,[],[(15583,v5),(v4,v0),(3061,v14),(751,v9),(103,64),(19,16)]),(0x9fe4a1b460d2dc4269d84eb,488,0x13ed6c8bb079820000000000,[547],[(487,256),(383,256),(103,64),(47,32),(19,16)]),(0x15882fd9610eda8575f5abf7df62cbee163,12371,0x2b0a71cc87918b91ca40000000000000000,[],[(v4,v0),(6007,v0),(823,v9),(607,v9),(383,256),(61,32)]),(0x2b171bc7375384c72ee846e02ad0e972954fec5054566bc2f,151518,0x5623fcfa6f31d1ceac679f046800000000000000000000000,[],[(v1,v2),(v29,v13),(15607,v5),(v4,v0),(6007,v0),(1531,v3),(103,64)]),(0x2d3a2cfc0e1808a5f45cca87af9f0eb64099306095252f265,v8,0x5a698b970ef3a25029eea98f5a00000000000000000000000,[],[(v1,v2),(v29,v13),(v15,v5),(6007,v0),(1951,v3),(1531,v3),(103,64)]),(0x68169ba6261cff98345630d335d6be1,4781,0xcffe94828d3a5fb90c0000000000000,[],[(1951,v3),(1531,v3),(751,v9),(607,v9),(103,64)]),(v16,401845,v17,[],[(155383,v8),(v1,v2),(v22,v5),(v4,v0),(6007,v0),(103,64),(61,32)]),(v16,200923,v17,[],[(155383,v8),(v1,v2),(v22,v5),(v4,v0),(6007,v0),(103,64),(61,32)]),(0x13cebac56675f3b76e929fea6bc9b9aa8e4ff7bc4a422c8f1b0dccf35,262112,0x2798bf41d669eca0fef3aed63a82cddef800000000000000000000000,[],[(v33,v8),(v1,v2),(v29,v13),(v22,v5),(6007,v0),(103,64),(61,32)]),(0x279ed037c764dd3b566c6374794f7e8c3b830e30db333c95,105029,0x4f33f8236def48bc43c97bf854c842000000000000000000,[],[(v29,v13),(v22,v5),(v4,v0),(6007,v0),(103,64),(61,32)]),(0x85af5039ab35ac4bf33f23af6828277db85037af460b,14179,0x10b3a84e5311fbf0078be938297f00000000000000000,[],[(v22,v5),(v4,v0),(6007,v0),(607,v9),(103,64),(61,32)]),(0xa34ee715144d402f183f528217b7a8b,3062,0x146451df182c86ba9e14000000000000,[],[(3061,v14),(751,v9),(607,v9),(103,64),(61,32)]),(0x280b126f92b0b6822f2cd7d525,824,0x4fe9f6f7886d92400000000000,[],[(823,v9),(607,v9),(383,256),(61,32),(47,32)]),(0x7388b63be04dcd1219d693997a5195630fad56d8b67288cac6a40959,1031377,0xe6f654bbb34cdf8cabc57b1c012a0800000000000000000000000000,[],[(v10,v6),(v1,v2),(v15,v5),(6121,v0),(6007,v0),(1951,v3),(823,v9),(19,16)]),(0x69778bbbdf9ff88984ae73c2335864d49d,3062,0xd2ba2aae7bea71f51d59a0000000000000,[],[(3061,v14),(1951,v3),(823,v9),(751,v9),(19,16)]),(0x382e15dbe402ab22823,279,0x6f81ac5232380000000,[547],[(103,64),(61,32),(47,32),(19,16)]),(0x382e15dbe402ab22823,140,0x6f81ac5232380000000,[257,547],[(103,64),(61,32),(47,32),(19,16)]),(0x35fa47779ebb3eaf682c64922bac8995,v8,0x6be7999000ac6c000000000000000000,[],[(v1,v2),(28927,v13),(v4,v0),(v7,64),(61,32),(47,32),(13,8)]),(0x5ba9eb72552c786c3b4592862aaa85ac45,v11,0xb73e35b9072f60c0000000000000000000,[],[(v10,v6),(v4,v0),(4831,v0),(487,256),(v7,64),(47,32),(13,8)]),(0xb753edcf2812d5dad1467f35253bb,174133,0x16e7c6b720e5ec1800000000000000,[],[(v4,v0),(4831,v0),(487,256),(v7,64),(47,32),(13,8)]),(0x5bacd44e367b1ec65ed6364c45,7823,0xb73e35b9072f60c00000000000,[],[(4831,v0),(487,256),(v7,64),(47,32),(13,8)]),(0x5766930d88a376e3d2e7f3775ad023939,108148,0xaeb8487ed881aa1080000000000000000,[],[(v28,v13),(v4,v0),(487,256),(151,128),(v7,64),(47,32),(13,8)]),(0x74927ac1093ce87f4a6fee3ea5,6144,0xe8ff6b4d993df0000000000000,[],[(6143,v0),(487,256),(151,128),(v7,64),(47,32),(13,8)]),(0x82c8277ec5b9693f378ae7dd8284ca863274b,340213,0x1057182263d8058c9f00000000000000000000,[],[(v1,v2),(15583,v5),(v4,v0),(7247,v0),(v7,64),(47,32),(13,8)]),(0x4dba39986c8275c46f2495b,5973,0x9b54f233bb7ea0000000000,[],[(487,256),(151,128),(v7,64),(47,32),(13,8)]),(0x247b76a9406f2b9162e93f8dd387f5fb3c9,2577241,0x48ee602502b880800000000000000000000,[],[(v10,v6),(v1,v2),(v12,v3),(563,v9),(151,128),(v7,64),(61,32)]),(0x25c42443916408f50e5fb8321c9eae7883dca3add5df,211121,0x4b7f5ab62092a159c0b8d93200000000000000000000,[],[(v1,v2),(18013,v13),(9661,v5),(v4,v0),(v7,64),(61,32),(13,8)]),(0x69fb50e74c1ff1a39e8618ec69,4832,0xd3c7e5f551bf26600000000000,[],[(4831,v0),(563,v9),(v7,64),(61,32),(13,8)]),(0x59db7dfbe82760b882971b7,1635,0xb385d8f8a43c50000000000,[],[(563,v9),(151,128),(v7,64),(61,32),(13,8)]),(0x2c9176f50a2f3f6500da213319,2506,0x590f66a35979ebb00000000000,[],[(1523,v3),(751,v9),(151,128),(61,32),(13,8)]),(0x78564d7a630e1557a821c40b8deaafe422483ce2be7ece879,v11,0xf090478a4363b1d4495400000000000000000000000000000,[],[(v10,v6),(499711,v6),(v1,v2),(9011,v5),(v4,v0),(4831,v0),(v12,v3),(v7,64)]),(0x1f905f8dff94636636e1216c554773b19c4f8879,151231,0x3f1940edb55919a8fe4000000000000000000000,[],[(v1,v2),(9011,v5),(v4,v0),(4831,v0),(v12,v3),(v7,64),(61,32)]),(0x2f4f6f6d6fd397ff3216873aba8d4ba4a6c2f5f298d3,316090,0x5e93b920364921d9c5bed64000000000000000000000,[],[(v1,v2),(91621,v2),(9661,v5),(v4,v0),(v12,v3),(v7,64)]),(0xe4331a8d36365f434bf4919ac378e7b279cf50d51368f8d523640cfb13,3389565,0x1c830bd2dc622e1507bb812f0cbc0000000000000000000000000000000,[],[(v20,v11),(v10,v6),(499711,v6),(v1,v2),(115931,v2),(v12,v3),(751,v9),(v7,64)]),(0xe43a4aa32ffa12137db1b7039705d951a1f17a7fff10f14dbce6d,647737,0x1c83eff25bf50dbd75a72e68800000000000000000000000000000,[],[(v10,v6),(499711,v6),(v1,v2),(115931,v2),(v4,v0),(v12,v3),(751,v9),(v7,64)]),(0x189f251c79fb634ce42af0777d5bb836dd6b09e92a093e6e9,262112,0x313877118684a83b95c6b3eb6680000000000000000000000,[],[(v33,v8),(190753,v8),(v1,v2),(9661,v5),(v12,v3),(61,32)]),(0x192dd3a66dcba56674b613f92e3bfb9d16e2b87a0ef0aed37,262112,0x3255b2023de35b40aefb9b048000000000000000000000000,[],[(v33,v8),(195071,v8),(v1,v2),(9661,v5),(v12,v3),(751,v9),(61,32)]),(0x21d73e4df329a576738b3cb8962e93b45d859857,v8,0x43a652f671ec7ae6706000000000000000000000,[],[(v1,v2),(9661,v5),(v4,v0),(v12,v3),(751,v9),(v7,64),(61,32)]),(0x10eba79ccd63396cd67c099a4fe471cc67a9,46067,0x21d3297b38f63d7338300000000000000000,[],[(9661,v5),(v4,v0),(v12,v3),(751,v9),(v7,64),(61,32)]),(0x72c80d45394b959ae536128e9c679a5d,v5,0xe56de3c9c339bee80000000000000000,[],[(v4,v0),(4831,v0),(v12,v3),(751,v9),(v7,64),(61,32)]),(0x3965d1d12b2f244694cfafc4cc5a3,4832,0x72b6f1e4e19cdf740000000000000,[],[(4831,v0),(v12,v3),(751,v9),(v7,64),(61,32)]),(0x6b0633005a1a7ac4a2cd00e6b51acd6a833e6625,955476,0xd5f34c0c92fb40f7800000000000000000000000,[],[(v10,v6),(v4,v0),(6143,v0),(6007,v0),(v12,v3),(151,128),(v7,64),(61,32)]),(0x30aa443413055dc357540b09bd,2201,0x613dd586ae4b56000000000000,[],[(v12,v3),(751,v9),(151,128),(v7,64),(61,32)]),(0x2ab5c19fabfa20273abacb6cf3e3d,4988,0x555d2300d1e33c47d200000000000,[],[(3301,v14),(1811,v3),(751,v9),(61,32)]),(0x469fe43f4368e156a6a0ead6617103400e54e5bb8374de4f,262112,0x8d2f16f08ee051e2daac46cf0a0000000000000000000000,[],[(v33,v8),(v1,v2),(26407,v13),(15607,v5),(751,v9),(151,128)]),(0x8d449c949a2b01c0a0a5ec1dfe3c0911b34d06f,124457,0x11a6701192689d81475fc3d80000000000000000,[],[(26407,v13),(15607,v5),(v4,v0),(751,v9),(151,128)]),(0x2e02fe8888c92f80a1cbebb0beef1,4165,0x5bf591a555638e5c1000000000000,[],[(3301,v14),(1951,v3),(751,v9),(151,128)]),(0xc57c3214609aa2c9c9652101cd08c3fe9db,21067,0x18ac561b4f1deadab2300000000000000000,[],[(v4,v0),(6007,v0),(4831,v0),(1951,v3),(v7,64),(13,8)])]
private def hs5 : List Hole := [(0x62c12f13a8ea98b9aa7fe4800a84b625,6008,0xc562b0da78ef56d59180000000000000,[],[(6007,v0),(4831,v0),(1951,v3),(v7,64),(13,8)]),(0x20be68c67de8bb17f6b6620ad9a0254c55834d59945d862efbec01113c90260d,102651265,0x417527fe98062fba90c584b74458035c48000000000000000000000000000000,[],[(6152191,4194304),(v27,v11),(v20,v11),(154591,v8),(v28,v13),(1951,v3),(v7,64),(13,8)]),(0xb29c0633cb50e1663c63d553405f476f2b738c9952f,501617,0x1650de3848b2e0dae08fc83800000000000000000000,[],[(154591,v8),(v28,v13),(v4,v0),(1951,v3),(751,v9),(v7,64),(13,8)]),(0x4bb7db15a1871443c00d639fd3e8f0effd9f0b1,95641,0x975d968e2401151d1b640000000000000000000,[],[(v28,v13),(v4,v0),(4831,v0),(1951,v3),(751,v9),(v7,64),(13,8)]),(0x3917cd2ac61cecb14b0d02051d,1952,0x721261ddfdb0fd800000000000,[],[(1951,v3),(751,v9),(151,128),(v7,64),(13,8)]),(0x9768ba63e97e130519d128de36b04c3f40ecca8bd3f901a915,v8,0x12ead67463e98e609b0178b867a000000000000000000000000,[],[(v1,v2),(26407,v13),(v28,v13),(v4,v0),(6007,v0),(4831,v0),(61,32)]),(0xfa9769db10492551dda3d0c030f19e7f5b9,6144,0x1f4d8735ecf733bad621c000000000000000,[],[(6143,v0),(6007,v0),(4831,v0),(3301,v14),(61,32)]),(0x77dcf142d6a4628d8a469c3,1895,0xef5d214b85a5c0000000000,[],[(751,v9),(151,128),(v7,64),(61,32),(13,8)]),(0x309c2f53fc37285fc5515fa7aa893c8d43d570dd8bde57,v8,0x612cb3aac847be6aa00023bc0000000000000000000000,[],[(v1,v2),(9661,v5),(v4,v0),(6091,v0),(1951,v3),(v12,v3),(47,32)]),(0x28dbd8e34fa4c6947766d,419,0x517c4cb23864000000000,[547],[(151,128),(v7,64),(61,32),(47,32),(13,8)]),(0x451711950cb12dac657bf0d010d23,125307,0x8a1d67db3f9677040000000000000,[],[(v29,v13),(487,256),(191,128),(v7,64),(47,32),(13,8)]),(0x34ddf9e72db0cff287570c4951e0acd5,10601,0x69ad07818bf76fe50000000000000000,[],[(v4,v0),(6007,v0),(487,256),(191,128),(v7,64),(19,16),(13,8)]),(0x6251472837e05b5252f13e3,584,0xc43567d58e8500000000000,[],[(487,256),(191,128),(v7,64),(47,32),(19,16),(13,8)]),(0x247a4e9c653f6eabe692e13a9f6a100e2045d416bdfc3,1075440,0x48ec0f947e7a2a89eea88080000000000000000000000,[],[(v27,v11),(v15,v5),(v12,v3),(751,v9),(607,v9),(191,128),(v7,64),(61,32)]),(0x48f4b405410ac5730b53755ea13dbdbf541,263791,0x91d831640320d577f800000000000000000,[],[(v15,v5),(v12,v3),(751,v9),(607,v9),(191,128),(v7,64),(61,32)]),(0x20037bc8f70fbc8b725536564cba9a0768750e004862023bc0129b,3518918,0x3fff789ae39bf7d47a5c1584000000000000000000000000000000,[],[(v20,v11),(v10,v6),(388111,v6),(v1,v2),(v29,v13),(v12,v3),(751,v9),(61,32)]),(0x80119da82396b31f42c3c7fdf3be21811e6c9114193e8d4dc9436d5868f,21799577,0x10005429705a4b19843863e50db53e000000000000000000000000000000,[],[(v34,v32),(v27,v11),(388111,v6),(v29,v13),(v4,v0),(v12,v3),(751,v9),(61,32)]),(0x20047ded2e5802310400669987f07209ffe5ad2c0c9527ae5,807774,0x400178a6a8d13e5e6d4f80000000000000000000000000000,[],[(v10,v6),(388111,v6),(v1,v2),(v29,v13),(v4,v0),(v12,v3),(751,v9),(61,32)]),(0x400903db7d2b74077681bc0347614d00296b5f85851b,388112,0x8002f14d51a27cbcda9f000000000000000000000000,[],[(388111,v6),(v1,v2),(v29,v13),(v4,v0),(v12,v3),(751,v9),(61,32)]),(0x293811267abb69a4df56a9dd05df1a9ff86a50645f3f1033f30b4b,1163328,0x5266786fb47075fb66e2e800000000000000000000000000000000,[],[(v20,v11),(v10,v6),(499711,v6),(v1,v2),(v29,v13),(v12,v3),(751,v9),(191,128),(v7,64)]),(0x5272c558522248df708c2fc4a36ae717082f76e825cb,499712,0xa4d2177024620f074600000000000000000000000000,[],[(499711,v6),(v1,v2),(v29,v13),(v4,v0),(v12,v3),(751,v9),(191,128),(v7,64)]),(0x168de80831a77d6ae51045b6cb9e3db4770e2b93f76818caf220aca153354a11d,51111159,0x2d1688d54bb482ba6099a025fab5a4c0000000000000000000000000000000000,[],[(7995391,4194304),(v27,v11),(v20,v11),(573763,v11),(v1,v2),(v29,v13),(v12,v3),(v7,64)]),(0x5680cf95102befdf1aac37a4588d7fb7fb07f4bc05cb,v11,0xaced35f7c17378af8000000000000000000000000000,[],[(v10,v6),(v1,v2),(v29,v13),(v4,v0),(v12,v3),(751,v9),(191,128),(v7,64),(61,32)]),(0x25f4d630e4de787c4ea00ef13e6f4ab07f0c0aca3309b570d,v11,0x4be0be83b2896e2bf91e0b020000000000000000000000000,[],[(v10,v6),(388111,v6),(155383,v8),(v4,v0),(v12,v3),(751,v9),(61,32)]),(0xcd18e1daa571b57ff87f47d8468f9c77fc220dd,155384,0x19a010b8cc3f2bf8c5b040000000000000000000,[],[(155383,v8),(v4,v0),(v12,v3),(751,v9),(191,128),(v7,64),(61,32)]),(0x568105a5ae4b6c73e38fef170fc2eaa05cb,74899,0xaced35f7c17378af8000000000000000000,[],[(v29,v13),(v4,v0),(v12,v3),(751,v9),(191,128),(v7,64),(61,32)]),(0x518bdab50abdf8a3cc537d5e85f11dfd563,15608,0xa300e4790713793d7800000000000000000,[],[(15607,v5),(v4,v0),(751,v9),(607,v9),(191,128),(v7,64),(13,8)]),(0xab3baee800a82af28b96c4a9340b,3628,0x156372599f912f880000000000000,[],[(1951,v3),(751,v9),(607,v9),(191,128),(v7,64),(13,8)]),(0x5e0800fa4cd66223a416738c7b01,1181,0xbbd144230132e962400000000000,[],[(1123,v3),(607,v9),(487,256),(v7,64),(13,8)]),(0xd5d0db93cb2b3d666c69f055f105eeaf86294f352f3,225457,0x1ab6f32485655f7a367f3dd061000000000000000000,[],[(v22,v5),(v4,v0),(751,v9),(607,v9),(487,256),(v7,64),(13,8)]),(0x478bac9fa005c4c8281fef61b558e141bd16eb83,11611,0x8f037412035fe3c615d0dc800000000000000000,[],[(v4,v0),(6121,v0),(751,v9),(607,v9),(487,256),(v7,64),(13,8)]),(0x788e279e988d0c9fc5bafc38ad286879522e0d81da7fde3c69252f4d,1512901,0xf1000480ad6ebd4dd1f5ed3201b03200000000000000000000000000,[],[(v10,v6),(v1,v2),(v29,v13),(15583,v5),(v22,v5),(751,v9),(v7,64),(13,8)]),(0x788e72f798dee4fb9b4a4ef764ce628ad977ef442272f4d,92092,0xf1000480ad6ebd4dd1f5ed3201b03200000000000000000,[],[(v29,v13),(15583,v5),(v22,v5),(751,v9),(v7,64),(13,8)]),(0x17f0e9e51e66d01790763acc8c707a2f75,3062,0x2fd7ac64077c2867106a00000000000000,[],[(3061,v14),(751,v9),(607,v9),(487,256),(v7,64),(13,8)]),(0x4bb7dd3ef0c0b284b4fb7c8e931279ec6edd360d,9366,0x9759df7fe99568948e9fe6000000000000000000,[],[(v4,v0),(6007,v0),(3301,v14),(1531,v3),(607,v9),(487,256)]),(0x1d375e3ab5241a1f2481b4697d,608,0x3a3fdad3664f7c000000000000,[],[(607,v9),(487,256),(383,256),(v7,64),(47,32),(13,8)]),(0x1946030d0c2f6459e2d8173b99cb7fb1d145d1a3f17699,6435,0x32841999b67eefdd7f5765316fea800000000000000000,[],[(6121,v0),(6007,v0),(1951,v3),(v12,v3),(1213,v3),(v7,64)]),(0x29079bd1c3d7768228eb569fb590f372799e38d472e6a113d2b0eda1cc74ec614a0cb3,3440599,0x52059c3190c3805871de60e1a6266399bd30eb29e22000000000000000000000000000,[],[(499423,v6),(308101,v6),(v1,v2),(24481,v13),(v4,v0),(v12,v3),(751,v9)]),(0x33314fc858cf98c8ddfb673eac955adea55d1a6b45e188a9875b23fd4c57768b1fe9fb14bf4dc7331e3405,27972512,0x6656a4a27538341bc5e08efdbc96f8a3d809a8d1c98348f350000000000000000000000000000000000000,[],[(6152191,4194304),(2096893,v31),(v10,v6),(499423,v6),(v1,v2),(24481,v13),(v12,v3),(1213,v3),(v7,64)]),(0x45cf80cf81ed792903fb9a652024413c7e88516c772d9efbe175c002b17ce1d08c930151457,1481067,0x8b8ea572e2c1e391d8196b1249096fc7138de63594000000000000000000000000000000000,[],[(v20,v11),(v10,v6),(499423,v6),(v1,v2),(24481,v13),(v12,v3),(1213,v3),(751,v9),(v7,64)]),(0x1252e7ef4efb2c0210df81741cb1c79bfac46bf6671b0ac3f3adf49854d09,180550,0x24a178e258c40b2f3805f95a665def3713e80000000000000000000000000,[],[(v1,v2),(24481,v13),(15607,v5),(v4,v0),(v12,v3),(1213,v3),(751,v9),(v7,64)]),(0x4fcb58c402bce1718bdfba03a0e5c3b,1532,0x9f357874b7a4c5e1940000000000000,[],[(1531,v3),(1213,v3),(751,v9),(v7,64),(61,32),(13,8)]),(0x4545403bdd7d13a1d9b,128,0x893d22db51800000000,[137,257,547],[(v7,64),(61,32),(47,32),(19,16),(13,8)]),(0x249ff043138609c9,48,0x46d53b47e8000000,[137,257,547],[(47,32),(31,16),(19,16),(13,8)]),(0x66f629d9e9399,20,0xbce348bfc0000,[23,43,137,257,547],[(19,16),(13,8)]),(0x13108157d79a2a44b7c8eb8b09086807,70142,0x261c69058dd97b60d680000000000000,[],[(18541,v13),(v4,v0),(487,256),(223,128),(17,16)]),(0x11b6ab400a91344f8b2323b,446,0x2354e54146735c000000000,[547],[(223,128),(v7,64),(73,64),(61,32),(17,16)]),(0x2d7dbefb378d019ec607cefdf,843,0x5ad541628743253c000000000,[],[(541,v9),(v7,64),(73,64),(61,32),(7,4)]),(7333276122095,11,0xacb28ba8000,[11,23,43,137,257,547],[(7,4),(5,4)])]
private def hs : List Hole := hs0 ++ hs1 ++ hs2 ++ hs3 ++ hs4 ++ hs5
private def cs0 : List (List ℕ) := [[],[],[0,1],[],[],[4],[5],[],[],[],[9],[8,10],[],[],[13],[],[],[16],[],[],[19],[],[21],[18,20,22],[17,23],[],[15,24,25],[],[26,27],[],[],[],[31],[32],[],[34],[35],[],[37],[],[],[],[],[],[41,42,43],[44],[],[46],[47],[45,48]]
private def cs1 : List (List ℕ) := [[],[38,39,40,49,50],[],[],[],[54],[],[],[56,57],[55,58],[59],[],[],[],[62,63],[61,64],[53,60,65],[52,66],[],[],[36,51,67,68,69],[],[],[],[71,72,73],[],[],[76],[75,77],[],[],[],[80,81],[78,79,82],[],[84],[],[86],[14,28,29,30,33,70,74,83,85,87],[],[],[],[],[],[],[],[92,93,94,95],[],[91,96,97],[90,98]]
private def cs2 : List (List ℕ) := [[99],[],[101],[102],[103],[],[104,105],[],[],[108],[106,107,109],[],[],[],[],[114],[],[],[115,116,117],[],[],[],[118,119,120,121],[],[123],[124],[110,111,112,113,122,125],[89,100,126],[],[128],[],[],[],[132],[],[],[],[],[134,135,136,137],[133,138],[139],[],[],[],[],[144],[],[146],[147],[140,141,142,143,145,148]]
private def cs3 : List (List ℕ) := [[131,149],[],[151],[152],[150,153],[],[155],[156],[],[157,158],[],[],[],[162],[],[164],[],[161,163,165,166],[160,167],[129,130,154,159,168],[],[],[],[171,172],[173],[],[175],[176],[],[178],[],[],[],[180,181,182],[169,170,174,177,179,183],[],[],[185,186],[],[187,188],[7,11,12,88,127,184,189],[],[],[],[192,193],[],[191,194,195],[],[],[]]
private def cs4 : List (List ℕ) := [[],[],[201],[198,199,200,202],[],[],[],[205,206],[],[208],[],[209,210],[211],[212],[],[],[215],[203,204,207,213,214,216],[196,197,217],[],[],[220],[221],[],[223],[],[224,225],[],[],[228],[227,229],[],[],[232],[],[],[235],[],[],[237,238],[234,236,239],[233,240],[241],[],[242,243],[],[],[246],[247],[]]
private def cs5 : List (List ℕ) := [[249],[],[251],[252],[248,250,253],[],[255],[254,256],[],[222,226,230,231,244,245,257,258],[],[],[260,261],[],[263],[],[],[265,266],[267],[],[269],[],[271],[],[273],[268,270,272,274],[],[276],[],[],[279],[],[281],[280,282],[],[283,284],[],[],[],[288],[287,289],[286,290],[259,262,264,275,277,278,285,291],[218,219,292],[190,293],[],[295],[],[2,3,6,294,296,297]]
private def cs : List (List ℕ) := cs0 ++ cs1 ++ cs2 ++ cs3 ++ cs4 ++ cs5
private def ts0 : List ℕ := [0x169ce9d575d50007c2e83a0aceaba2be16ba01d16a9d0000e8eaba015ba05f5d2d2d5016d00036c5b7800e9d0e01d1efae95d0a02da680016d000b4e8e9ba00000960cd6603ac2bea74057d4e82b5b4e816ad57416de002ba0b4f55d000007598ffbae8019a0e03f6ba00d02b3e5a2d15d0076747428d280d29d002d3405742bab68005a74075400,0xdba3a83674e9a07d59a0af85742db7800005b6ba000e80b5f03741d1d1d0034a005af8e95de2800ea95f0e8bd78a1fda145a280345ae83d7540006595d60071d51d2de034dd002f05e74e978074ae8501f0b5415d0e8b56db401c5bc5ee055b474002f75003acd00e742c1ba14ef870e96828ae96d7c07400777f40159614f78e28b68ee755d02d0006940,0x12c0d0b33c029a1960add5740000166cb0052e9d03a3aaeb6e8b401cb5d03a7c1d0001400d3934196f8016c19a574a00b6ba5ab68002b740000056c1b1b0585d001d3742f6dcd00d0f681d3a16be003a5aaa0000dd01d0dba0516a8756ba08f80d2a8001db3743a003ac1d6e81d02daa01ebe07c0002bf5b1d5d15d0000ef96963a6e9eba00346681dd516da0ae8d056140000000e9e9a0ef5f03e000,0x1b2c0ac9a0056c2cb0015d6e81ba3d7c2b743add0000000e8f9dc056e86dd005ee815d3af6801def56f15d0000e874aae8b6f003a574005ac754716d0ae86b5c0e97db682ba14002f003d76ba0057cf5f02de2f00000f4f9ba02d3400168003b4001e1343da3a801d5e43743a74e800e9d3a001aaea81dd0e940565800,0x2b6585341d001da74d003e534074ae856e8037406682ba141c058e9a07aa0064b00fad34001a069c035d029a1d3e69400006c68b4f0005653403658960d740015d12581ba2c7540005b602c68ed0574d02be5bc01be0028033429740686e85b6d0016ba0574ed000057c0cd3e0001a69a001668ae8056dba0002c6e81b60d1f007c57add0015d0029605e0005d00d74075400dd3a7400,0x2c669ae8000e8745b0e68cd015bae802d74e9b74001a575414077578005d0755b00cd057540b6f00b78fd6f0a05ea0757f03aa1edbc05e28b5ce8007ae80003a56dd001d003c1a37402ba0e97400d3403a51b3a0f9ce9d00a2d0000346c74ae95d3a003a01de0dd07c2de0774f40007a00,0xdb24c346740019e03aadd001a56e9d07b6f76f02b341eba03fa717a800005a5bcb56d74000b6da000000d9c5d06e9785b42daae8565805a8ae8add00b4e8ae82fe00b5d02a9a001b29d1f05a57c77402ba1401d3b40e9ba00b405aa680016f2f15d05bc5eb400bc0001edd001fbc1e81a0002800,0x2d28e8ba0df2bac01d0b1d3400ad6940d074b6800003e0b434a5d001d52b2e837402ba00a548b0e986a1d6ba1d3866b7c000075ce9d03a1d50746cc7416a82ab6070e98e95f01a0a680e1d36c0b78b4016ba03a0668719a000ea9f3aadd01ed1416ad03aa02e85a1d1781680754bc33400,0x2de69de0364d0056dd015d1f0b00056e803a057e9a05b45a0074b40501a6eb3403aaea815d57c01dd02d00000b6d02ba56dd00dba0b796d00007dd7400add1d2de00068ae98e8158685ae81cae8001d29a18eade0053432ba03a7a3d0e803abed755d00002ba5143a87401d5b7800e9785b45574028b4ae80000aeafb400f9a1680755d140bd7800,0xf596281b3d1df0745b5d005b6d740016de2d2ba05b545a281dd0756f002f1d28741d02d01dd2f02f5aea805b6d0b787016ba15d0e005aa002f00dd072d1d3740159a02be0014d0755d1d7403ab6ba000003d75d0016d7401c0e8f857400036ef83a037c1ca6875c2af00746e81d1d2ba001c0,0x925801664b004d0eb6c00eb6c01ab6874abce0000dd567dc01642b2ba0d03e74dd00af81d5add000fe874e0b78a000ac3aeeadae80ead707c0002db402f2db41f16f5e03a5e0e8e9c3a71400b7be1ef0005ae85740007703ab5d6e8000af803aee9c16816bb5ba0000f800baacdd068009215960b00d8ea874d9a007c7aae8740d3e15d0ead00dd1f80014b33400741d1d0740ae873a000ac3e3a5155f38074f451cd0d2da000563e74df015d00af85b5d0050e80b6b14d1d7ba80acd1c2b7c0700b540,0xa6ba016b769a002d7402c17c0d1ba29ad815d51d2d745743ab78002874000006eba02b2c49b500243e3341d5756b740000756ba000f8f8faba1c0e9d1df0e000e8e87c755d002ba2f5a5aa016a805bc28003474acd002be00003b2db5f01f5743ae05b42802ba07b405ae28003addae8002dbe81df3be1f700a5d075d000cd05001ed3ac9a005add0e8696ba17ade00005742af003a1a3ae85ae8a00003ba0dd000e703745550,0x75d3a1d2e802d1d1f2d7401eba07ae83de2f38000006e8ada8add05ae81d0b1ba02d740f96de02de2f5a0007bcb5df0015d0dd0a16bab6da0003b6805a0740e8000b5f02ba0e0cd05e5b47ae801ed0b6ad3ada01ed155d0fc005b557ada0b680005a5e5ae0006e82dae805bc006e81d1d5bc00f6ba0f787aa016f0b5d000000,0x775be000d98add03a5ab47c74016ba03a574002f01ba16d3400dd0346e82b61b336600eb50366552d0007cbcb541fa8074f4074ea9a00f785a02d525616a9697850074a1b53a95aa9d14ce4e9883a1d3a0b45a1b05a7ae80697800e8e9f03e56e8017ab8002be1d2d7401c16da02d00574e9e81ebd06cca3a51ba03a754147003e06680,0x1b13a60fab7405740e82d875d00eba0b5d0b6dae83e5e00000ee802d2e80059593a60b6ba000ead363670cab0ecea80d94b5da005aed00fc7005757dbcef87dc28000e8d15d0b5402801ba74e96fadd000001dd0075f06e82ba29a0d9783a001d000b474aeb2c0056e8036e82d74169a05e0016ba0df000ae86680e829a03a0e9f003401a0,0x1b12b61852da0d9d5ee9d5740000741d291d5159d1e00f58ad4b54f4f0143a00074745340dad06e8000b6f0574e803f5a01b614e8e959602f7a029a005d06de874e98694001f075cd6b16b030f5d01e9a03d7403d74015d15d15b000e96ba16bda001c1a3a2a8ae9d01d0ae800534bce800,0x1598cd9955456a6683740fed74740756d02d00003ab69d001d2aa9d03e15d20365676383655553ab3a1d0f682d158ab1054aa5a2b551d074b54141ca954aee0a02da0aa1ba0b58e36756560e2f03632af3a07b429d5a01c1682de1696f000e9f0e96ba0ae8ae8bd5d00005f6a9a1d00057c15d280b54f82d00,0x74d01ba74acda82b250646d43adba000eb97b6446cc00bd9d58d6aa87400a380016ba2de02d7c0e80f595b0340db0acad82dae8016d74a02d741d3a7400000b5b7400d95ba1795d14001f8aa06e8b7b7c0015a95b0a0d98d48cd436a6cae02d728dbaa00b4a7d6d00b5400b68743df7ba6e800007d6d0500f96d00d956b0ae80e8ed0e001a191d7a8b001457c74ae8000,0x7ecba074d03a3ac0d9603a5a5ac3e00ad949415d0b4aa0001d5b5d0ae801fadbc00016adae803a2ba001d1d0b4ae87403a5afc2d502b5e2d5038ea9680056e80d14b192815d0acbc1d1f0dd01795d0b403e5742de00534168001d1d37c003e005bebe0ae8000e8f8eaf340016959ad550bd5568003665e7c0be8380,0x74e874e839ad619560b58b680ae8285b429a3be0074e8add07b78000b1d0ead74016bd740b40e968ae85aaeb8500015ad5068b557b95fba0050a1d3ae803e38574f78ea800e9df380ae80074dd01f715d2ba00d95d007c0b6d05740e8edd028057578a0ea9c5e7bdd3a000b5f000b474a282ba17d03da574b7d0003a5bc002ba01490b4b4d7a874e817a8050,0x364299d064d90c1b74053a76ba00036f471f158e9d15d016d2c02d7405742ba1d5002c64a0d9995d015a94b74017c02bb4ae83af5d005ae82ba2ba00001d1cbc0563e0acc6b5545282dbcae85ea2de1c00703af742dd02dbc2ba2d7405bc3f3a505aa0000016f01eaa9d2f57402be70574e0ae803742ba05740ae874e8694001f0f683a3a05aeaf02baae800b43abc28000,0xf4c8e8d03ef800c9d50658743aa6829a0d3740034f83aae8000e9a0746e82d76d74001db400bd45fc005343a0e9603a5a523280b78b41fa82db45ad800eb969d94add002d00ae87c1d3a1ca2d5e281d5a16be1d500a2b60d9946c6af9d145bc755d0015d2dbc0015d3b802fa0b78002f2f7005b6bb780016ba03a3a0dd05b5d002d000,0xd8e945ac1b33add00cde01b74f8002badd3e0001d8d6aa856ae8740ed74b47002d6cd15ba0001e8746c28aa55986cceaa814d0006ceabab4e9d0e9ba000002f74eb7402ba16daed002db68007add056e8074000002dbffaa0001d07424b483d6c016b28d954ac740e869dbc000b6da015da00000b55d036c15d0000,0xac6483048d86422c260a6464436404a454898526cc0c526accc3191910d54995aa8ae1c17806c8b5b06ccdf0a6780000d2f16ba0f5d16f05e00179dd3a00e5e53405340b7daa02d5b401d3d74016d500016df68d1ba0756da00002db40f40b5d2de0077c2f05a005ac29d532da28705a5b7801da17d1d575c0755f0003a3e007434743e00574bedbc0001fa87474e800e96d7c2fa1d2ade00ea802d74179c0003a668574bd7805745a6805ee8015d000add050e9d1d1f00500,0x324372cd0052cc16c96001ba7416ba0e96deb405ab405b5f0e969d6da00000003a0574e82dae815f0a695f00aa2d7c0a0074755d02d3e5b78016b34b40017d1d19a0e8d2da16f00383d740001d2baae86ceed000005740e9d16d743a0001d0756ba002ba16f000add2ba2805b42d3be14050,0x922c115d5740c04f03a297400d15a6ce818166c1366bc56c73e6edb6ad00000680744eaf179d575f0000d03aae819d56eb005745a074b45a5ba00e16aaf016db680000dd1a7403e658aedae82801d1d2ba015d1d7400003bae8075d07a00ba1dbc03b781d5003ae80b7343745adf0a0000,0x29a0b0a34ad9a057474034000dd3401d25b3400076be34df0001d3af5d000d2be0bfde0016f05af80bc00340192dd00097c0b6d34b5d000b4016d2c280ba2807ad9601f3740768014b00e28064d89861644299949d510644ebba02c68180ba1d745aeba00007c52e800960074ccb68ac8ac81d148598edd941e80bd5d16d003eae8a07d5d1401341d7e3d00fc685550e806e856e875aa2d005b5d001d00dba0ae8d003742d5eae85050f9cd074a0ae87c015d077400058cd15d006ebbc00b7d017da1d00f6d50b4716f169c700f8a66800,0xeb9ac06dd03bc1ba16da000069036419b5192c14ba01d0eaf01c02cd00ba0d9a2dae8000dd57400ebdee01d3a1400656ab74056e8005be0d3aae8000b6e801b3456e8007d4d97875592805745740574374005aae82b3401b291453aaa50d968a006e85517a87402c34b41a3a00ac859980743aaa516800,0x6462d464ac3a06e81960db03e52c2d740149a01ba1e8007597400012c12c07c4b065be0059a03b6ba5b4002ba2d000ed740aed0beba0000ae800036262fe2dab7800d9a076dbc000dba01ba1fbc002de7416be2d5b477c00076da0286696d1a550006fd05001590a582ba034b4934000074534f8503aa00,0x15b3430160d588c960adf00e87405b15d2c0dd00092c05ad874074e9d0ae83a5e02b76802de380075dd0ae87e0ae8505342f0ae8500dd1d2be001a003616e81ba3a71400a5ba036681d0000d29af8035f03668000b5af81ebbc016ba0dd1c1401d2be17abae80003a5a0b6f01680e06f8b41d1f00,0x3a683404d0ad8e81694d02d6c9a000346e8a037c15d0b5f80aef3e0001d5a49601ba7bc01d3fb78a07400006eba00eb6e800d5b782f5745000d3db540dd1540bc5a00b5d603ab5d0c00bce95d000005b2c074696d7581b7c0e6e81a3a500ae877700ae8e96ba000ab7d0ae81d1d50168e74003af40016badd05bed000e9c0000,0xe8756874741d6c055343ebf8074fd005e582f3a1c1687e3d0280169d2d6e8001a3e0e97de003645a02ab1d50ead02da74f801b601d39d0b541d52b50aca3a00168b6815d000576a69d0f8032c05b450ba168e0ab5578ee9d2ba005ab40d8e954169599401d2be0f68a0e16da002ba15d01b74003a0,0x3a277581da3d743a00a5b0052cd02d00e82b2beae856c36b4001be0cd0ae83afcdd074a000aed05ae82f743be0ead00ae874145ea016be0ae805343a740007c743ab5d2da0005bc3d0d9834ed0000159a3a534003b5d00017c0e8d574000adba0b5d05e68e8145a015be06e800ed0f4560d0039ba06941621606800,0x191332226ac02442465b0314e92c00048995d314dc0783b6e806492c006cb01d755d574bd6800003aeafb5d00003745ae815d07c0002c9a01d741d3df6de5aa0002805a68f817940dd0bca0a00599e1d57c1a50019a1a05340a035ba0140dd3a1831ae8024d88575414a4eaa8566b57da017de015ba002b5ab6da00b6be0007555f05ae94000eba05016c374aeba000076d7400b4d0ae800a00644454983b4755555adb00e9f7a01d3ef403a7de8002cd01ebe3d3e00366a66ae8743a03253d1caaaab40e95555545515d503add01782be741432cb40aaa75c7400,0x1b2d26158911910c64280ed9d02d34074015d03b119112998ed699940ea83aa311566295d957955d0add00074b5d001dd5fb1a05ae81416ba05742be1c00eaf15d02a9d002d3a5a5ee815d0016db4140a682be1680ae805e62dae8014946cccccca4aaa6ab40d9998d0687701d02de3de15d03474b5405745a000122b2d50e81eba015d0743a015d1f00fab7400e80e9f1dd07334385e740ed1c3aa1ba03d2ba0a7455aa00,0xb20b206564436cc0a293626293aaa0556274e8743a0754c8d40374a00e5b04d003745019131d3a0d1c740d99ad1b61c1d3874a29a1696abab7800ea9a00001d75eb3400005a57406680e82b6e81c2d7553aae8982ba0ae80e8ef80df0e9f7b5d0003a668755d001d5bc16d0eba0000575d00001d0b019600,0x3a4324068ae80d90741a291b218b5d20c000f2fae801a7015d0add02ba2b2c00cba000db3068a6837428b592c002680696da02803a34193403a5bce80e8e8a57457407741c5b43db400b5d005a2d001674000d13e1d91090c2d2cb00006686940059b60126d8270494c9913065598285b0dd0e95ba05aa3874bc000005f05a9743f4d0280029ae801b4ba0050032c818d910c8b3301d05edd000644b55436666cb45f5d002db5d000ae96d0001de2ba00ac743a2b60143223ae716076ba002b5034001e2c2b374383ab4032c1d6c5e2ba2d3ae80b78f5d0000007add03f60e8b5401d00b6da1c0bc3a743aa6803a1eaf1a0d91dcb4ab5b02ba0ae803a3e015ba00d2874574a00d1a0e9d5ae8007d7800000d99130b119a864b5d057c000d8c85aace82ba02c0ed754016bb428a0b4add0000d6fba003a06680374e940d3850134052c74cd001d00,0x191098cd4894552b33332b35555159aaad57140e9f03aae805eb6d5b4000b79f01d02f3a03a0e858e282a932aabd034741f0ea8dd000ea85a7ce805b45b402dae032ac51b5a07bc52f5a2d075b4282d0159d3350dab0556b4d456b541c1d37405f43a2db4140ed0e85aa0ae80f9782d65a03bc076eb54a76875a016d1cab4740143a5340e8fc1961b5001ed15d283da02d05a0,0x15d147456c0b68b5a807c2d2d39332955d00b400bc2929d0e8b5ccb69f3a00e8e9c03e574574774002d74007a7680cb4e8eb7815d0280e97bf506800c888c4dd983a1910b545e15ba600ad98a5a2ba002d74e80ebd5002d072226454660e8acccca546e2d03abc17bdb45a00a445aa60d88d85b4c3d1680ea2de01d86cca1e9c005e7a5b40ecc73a02d5282da0bc7c3a14012c0363ab681d574007c74140,0x699ada4156ba06f80b456e81be002dd0024757ab7a01d3674e8000db5802b5a0b0d8f58652352a28b4d941ed1ebf03a5701a5b41781b3a0d94e8e803655007ccab68f4168ae87a06d4cab45eb428d380f87a743a16a996f502d03aed0038f6856ca28e2bb40f6a8a0aeba003bc3a77c5ee01405b78a2ba02f1b0b4bced140eee81796800e95c0574e2d00,0x1b3e74cd968a0755d15f0ae94001db3d0e8e8e82db68016ba03bbab5d002da5aa0b7802d7457401df0ef80e0bc5a5bc3945b438000024c57c0ee83aae8074745740af85eb56d000eade7402be2f7c1d17803d77015d074ae8074dad03da3d00b4bc5e574280ee03a05aee8b5e8075785a5eb686e816a80e050ebdadd0003a00,0x2d5356396ab7c0074e80a548ad48295607543526c56340db816a9d57407c07075eba01782f0ea8b5545056e81d0e87474ae802d5ab40ef85b43aa03be16d0ea807cdb2806cb54a1d2803d740f9c02bb450f4b55c17a876cb4a16947401b1680056e53aa3d55a1d51680b554d15d0168ae802d50ae829a1436c1d74003a5a2d00ead057c3efc02ba1d37438075aac7400cb007b4ee0070,0x2ba0c9b30d9ad501b19b2a8b54d9d0ecd057416d5b403abd5d0ae8b540e8b54000074b682da50e94505eae800e9d4000a4d4acdc7c1e8954b436e745a16aaba0add000e9d0bce8e00e9695d00756fa017d1e828016aabab96d03aae805743aa05ea2874fda016d1680b6d0015b6d80ad9a2fb5d00000aef02ba5ba0002ba1d1d2d7415d000ae9da00aa2f000,0x2d2e0df01a6e803a3742d2190ab3002d6d80523661b32b2a81599546cdd8772f05b68015999b50743a1d0b6bbc2803f742db400003743be0b7d743eb6fb40000ae87a016ba178e9c3e700ee978003be16de503a2da0002ba0c9cd8d580b786cf476a5743a8e8e80016af5755d0178ebc016aa80d98d7b8ad54eb4ce3ba05a0159556b8bc15d01f2de016d01e95c5a0746c00,0x15d0e9b62b6d816da00015d74056e82d6e80747dede005ab40015d0ebf00b4b01f1a0d9d385e74d905a4566cc02d5bc00016d06e82d23662b19d55003a7b40acaab5542da00ae8574002ba2d2d2969d0bddd01d7c07168002d5ac29dd68bd578b4273ad001c5a655a0fa9c56555006ca3740eabab78016d1d382d7000fdd57401d03da1d28b416b9c01eba6d68014d0e9d1a5236600add05745b5d7bc007c0002b656503aa15a95c029a1d7754f5d057c002db6be000e0753a51d0742daa2801d658002db5415ba01c374c1740aeaba00b6d6f80003aa4b006583be7c2ba1d5a0001f2b15d0056ae80b5d1f003ba1d00ecb781df0074a0ae9f0383fbc2ba140e00,0x1d31b9d57402b34001d5add0019a1d3e017db405a342d7406e857c2dbc03a2800746de82d5eacae851d3800b4eadaaa01d5502f00b56ba057401ef02da52d16d050716994ed4007cbeb3400b5901d5005b5d75f00002fe3a1d000bd5ba01416ba03a56d806465057c003a743aae807401dd66800347c1f1d50057eb740000,0x56c2b560ad587557b80562ca2b19605745b682f5aaeba00005b42bb40768a2f5a1696a80057c005a75ef6da02dae875685002ba1c01d5e74005e76856ca644250a4ccacd5436666b55541df03a6e803ab6da000032a3a00b45e007556f7b6d0005ab5ba00015ba02bb40ef15f29a0005745e5341f9ba00dd0ab5c000ae815f002be0ed16fbc000b6dbc0071d0064ca705bc179dd1ba0ef682d0005b5400,0x7cb6ba007a37457403ab782d3402b2c056c3d1d2ba2ba01f2be0b7b8380015ba02f0e9eba7b4d00000001ceaba015d0eabbc16f3ab7805aa7474e00003a02b740bcbc7e00e8add02db41ed7b54007569d5a0140ae875ab40f680382be16de179ef140705b680ebc0f417ad00e96be0af8fef2dbc000000,0x6590293b30dba9891b15f05340680acea8755f03740e96ba01d5740755d1d16bde0002deb68501e8e9ed7400001eba07aeba002bbc0ae9c00002baf80024b01be0edd01d7ae803db40ef95d00e003a57407559a00b5d03d6e805b5d016da075680005343a7474bcb56be0000169d2d3db4005ae80f95d00a03a2ba07ded74070774e0e800b5ef01782f3a003a743abc1d007b69a003be16ba01d2d0015fb5d000000,0x36656f83bae80196c00e8575f014076d80eaba0ae87d5d15d07000acd03343ab68000197415ba05a481d07590195615ad3a00756d0036b42aaba2f3a3a01d2f03a5e016ba85aabce03a51e8a1b55ad802d2836e80007cf6f2f002da1d0b6ba16d742800bc00374b5b003a86c7c74bd6d514003e576803bc2f0140aeaba05a740059d0ad8ad87474006de85eaae805a0076af8575da000f80e9f57400bc3e74ea80e9dba002da1d79d0380a687dc02fb6b16b0dd2da01d6d700001a6db02815d7f5a8005a5ab568005add0076d1b2d7c0000b476e8716ba56460012361dd98ae500b6ba00e8b4700]
private def ts1 : List ℕ := [0x295662b574c4c5501f0b6168dd0aeade00eed7415ba0ae9ed340000000158eb0d4574c51ba06f9816f8056ad8fe81d01f55a3a0d8ea8ace94074ab4bc016ba02dbc0074bc00db296f0a0f401d65b42f001deb5d03e7574000f9c015b740af9781d0076ba01401e1ba16ba2f3a2d2ba1781d002d1d0015f0b60db2281da3dae82d74000074a5f017c37dff00016ba0fbdb4002ba2d2d740e96d7c01780056e8168e96f016f0ae82da1df2ba005b405bc00574af805742d74bca05e005743800756d05add00b5be000006b7402d342ba16ba0037401d1d5000,0x149ad506c2be0dd0a6874695de1d5bc0003e75140e800db9cb58acaea86dd003756d0000dd7401f01495856a6814d01d6babc029d2f0f8574bc00a2b57406f87568157d0af8000e94ba00163a003656d82f0145ab4e9c2ba168b56ba001dd06e838012c29d2d7c02d740aeaba74005b542f00f69d2da0754001ed16807e755d0ea805940003a6eb296382ba6ca168e85ae8050002bee9416ba1be02d7407c05af8000b68e9c06c0057c56685ae800b5ba00e05945aede8bcf8074d00acd78b6680016da002dae803a0740,0xadd0361ae0dd0f8dbfae81d02be1f3741f1d5001ab696a8000ae87eae8037415d00001340d57c5b6dae802ba3e03a5bc0003be3a00006ccb01d64e0f6d3a02ba3be03ee86e801d2ba16daa002d00e8f803ba3a5bc0b6b74002fe1d1415f00e05742da0ea9d50b6d000fbda5a00000ac9417406ca37c3ecb5403af68fd796be00e940015d1bb400eda05ebc0add0001d1b74000a5d00037452481bafc3d2f0ae857c0b5d15d0ae8003aad8b54d03a76d140057414007400000f8dd0dd2d2f000d96da03a05ad94574add0a0014017c1d000,0x566c361d9d9824ac70d15b0da9320168913603226c566654016ba03fb6800048dd0e99360016d0bca683aaeba0005eee81fad6e85a3ab78007bdf002d340a685bc1f5b400001680574169d0e01d5a680f8ef0ace874002d742d65800003a771d7740fd6dae807b6d00000f8dd0ace8005a3e14ac66d45e6374156ab74014d02f740016a9ba03a156de03a28b5d03da00b405ab4dd003a5340e0b69ba01e807477406e8a6940075eba016d0b5ed7c16da0501963bae03ab4000ae857416af0ae8000,0xc89b2c0dba01be06e803aaaa46c0c95474a75400b15d0756d001da1c16babc02dbc0574681d2baa28005ee05a7747402d7401d0e978fed00ae816b31599979d0e86e801d969d0e83d55e003bc3802b6e0df01be0b4e8363aa143663653a01d539d5b41df3d340000b457c2d7402da0f405ae803ae800edb03d00,0xd921d02baae801d7c037c1d88e941929d1475cb4e2d00c94587472b218ea83a5bedee00057417828bce83641d0b415ba01d281d616f03600e8e8e80ee816de003ac1de06cc02963a0cd0755d00b78b6d000ed0a01b3c0eae82f75a02dae800b7802f535d000683a456b540d960155b30b4e8b46cac746a0ae8e96801eda00e075781d02de158e83a51a1657c00006454f556a80ba0eb55cae87543aa2da02f1e800,0xc9ce83a677416f01e9969d143aa3a2d740536c3a57c2da00015f0bedae8000563aa3dae816d1c02dae869de003a50016da07a76e81d1d3a0ee8ae87000b782ba16d0af85ae8074b78bd417801695d000b6d0574000e8e949d80756fae80003ab5d003d674a001d280ae85ae805ae8f79d2fea3f538500007cb5ba005add03ab6d02d7401d2d7407a00000,0x7554c895836ea5741d3a00ee9d02da2df40016ba01d574bd6faf8000001f1d003252de037403a1eb0f8ae8b6d7001d2ba15ba05ae816a802d6e807bc700fb83a3b5b000a4f9d0c2a9c566566a1f1cea00f4ee9d00b5d003e0e8ceaba050eadb4802de0b54016d757d000e16be0bc0ad4a464c56336660ae81d996a9401919c015aba18755d74000ea86cc563a000,0xc89d2c0dba01ba06e803a66a58ac874523661d1d1d0015d0eaba0f7874e83a7b5b602ba16d16ad7a002f5516af2d00016ba014000fabe2da2ba15f2b74007ce00074dd0ead0000c9d506f81ba02d1a1b1d28b585a57417802de2815d0bc1796da005ab482daf8002db401d00bdb740b5d02805b6ba002b6159e90680756d74003dae80168dad0a794001d1d002d741d3a2d340b6978002da2db540179d6d340d5aea800000ae83a745ae81400366816b3400ae87bdc02d7c0ae85ae07beba02da2d1e80ee803a74002d668016db6ba5bc2d000015d740000,0xc9202c836440d930c8d330012442b6602569816264ac3a1d0058992b0e8740e9ad51b39d05aa2d50002d2f800d297405d0dba0adf00000b3406e9d3abc00574e1d074000b332b6246c0775ed005b6d005b68029741d5d92b0292b0e856c71b53874b78016d7455a001d0ea05eaab782b20e03a37405f403674ae8142a9d73b8dd01d2802ba070,0x598b14ba02d874d2001d0eabbc00396590017432c83ec005e0eaba6d0003a40cab30a55998065d98366b5543b37745e2f15d000195661d9f550acd5d0b79f00b5d00bc006cd5b5a0add015ba005aa365a1d0be80ad87003e2e8705a6d74000d6e8050edae80156be0000364b01cfb6805e0092c02e8e8e9400d1d002683a5b69a0015be05bc074a0169d0004f06e85e2ba0ea80ae85343ab6f0b68a002be15d0740ae97da1c07bedaa0002f57003aae2df42828b5d0b400eb7c029d15d00,0xec6c362d531b387c50f8ad8c0bd683a03a5a0e805aa6555ea1d2864ccaa743ac1d1b60dad3a0002b7402d62aa94af3154ad7a8ae80b5d016b0e82ba02de15d0eada02ba0ae815d0e8d8e9402ba0e8007caae85745a07540575dd00ae800b68b569dd05aa0005ea0da8d9c168747ac3518b57401c9065a343a0574515d077007541e9d515de0141e3502db45ab5402d3a7c0705b5d02d50360ab456cd00b5d01d0e85a014,0xe9ba07d6d716bf57c15ba07c00074b7ba06e80f56ba0b78b6f000b57ad702f2da002ba0006e8557bc000bebae3db780ead5ae015d00017d5e385aadd03a02ba1d5e005bd56f03a0ae81eda1d00e2ba1c5b43a2d5aae02ba178147bc2d550f40b5ad0b5d01d1ba005500dd0ab47a0accd4ae5aa7155d0006683dad9f00ee9400ad4aae81d61d0db200e8b5d02b219760362a9d3b8b6d7c2d005e00074f83a57c5bc5ab4fc000b7801e92d05740e979f005ef452f70e857401ead550b45956a8b42d1d2d072d05a5e007422ac8662943da00740e95c17d5e074e96f002da2ba07474cd0007401ef6e8015ba00334140,0x1b3a66e8a0366c56c80d90b580b3aa0e9922d60adf0000d902cdb20a00eaba5d007b5d5e01ef2807778b6fef80000bc005eb6f5e5aae805aaa0b4ef81d5b780bce000e80003665d01eb6c0db22f600c90ac98ad5b1ce8000aedb400acdb16d05e01e3a2d7437407e3743f14b0c89c02d7016af005aaeef016f05b402d66800e02f3e2b745b68ae80015d055e01d77801d0b68000,0xa4c6c74cb6029658006e997c00360565a5d005d0fbe001d029a5bc7405bdd037407ab5d05bc5b79d5b400016f16ad3a005743abe15d16bbe00015f0015d1c6e83a7f6f00b54055740bd5d50bdcea996d0016803da1c02ba1555d03a5bc0b680015be03a5996007b4d0382ba15d0bc5e75403db681e8b7a800006681d1400,0xa4698553406680e9bb45005d740296cd000d740b6d1680b5d1c2d00ae954334280034683aa3aa5d005f0dd7001b5eacae8515d16adb400aea81eb74074002dae01b63a503ade074b40f801feb4053402ba2d5ae8015d50001cb340df72e81a5a00050575d00eda03b6dae8001dd014058f8ba0ba57c00035f05bcaf8a016aa809a0f8e8e9c0f8696dbc0b78003e5740ae85abcb685a074e028381f3a1a57401f5742ba000b55f0ae8f6ba000ea815d1699a0add0003a16800e2baaeaba014000,0xd89906855296214f83a069d064648a1d1b2146ea83bc0006868db74075f01f5f6a805a68b5df01d5b416d1680500006683800b4b5b61d57defa6803fbc001780bc003815f0b574000ead77803b3c012c2b6c1b7401d72ba15d05ae80015aba1d0005b4005f0740005b9a032c1a6e80068d007554c88da81b12b0e85ab5f0048d83e3a2815d0ae8740a02d2f2ad0eada070ed00074be805024a5a0e850db005ab401a57401d1a19a0a52c856cc01b41b564350acd996a82c57c000e966800b658057c7c06e8005a5d00dba28574747c74756d0000740065b000b20eb0eea80759b01b521661d02d36552b1bd039d28003d3780b5ba0740a065f0000d64d000b1d28e29af80500,0x2909108824864a4d05006864246619528921d92404b0092c000ba057459a0052d80ba1b2c574001ae803742d64a2ba500365aa15ab95f071416ba1c02b640b19a39ab40001d7c0056c5743d00a74017940a5d76e800f3754006ea83a02801ba0599a0292c03af5d02dbc02b0dd02da168eebded502d5014016ba0364517af57417bf16aba000ae81dd0fd5d005a2800696b2c07401a00e800,0x2ba0d15d0ead6e80b7828074d1b37452e83747400003742d7428001a1634059a01ac0fb6805b4743801d60d9a3baf6da00003ae9c0af940f81d72ba15ba2803aa00074503345adba00068b0343a15974029665d006dd00eb9a3bc2d1d50002ba2d216ba03a5ee8000e83666d80b68abce9f000ae81ed0cb416d168b45178ea28ae81f5a03eb68015f0bdd05745f45001d35b780074f800eba9a00515d5e073600c9628024d052cf5d0005a1f00,0x5d125800d2d69a0056e83dbc0f9d57c03e3ee2bb7805b5400001b74166d8ae800eada3d7401dd0bceabae8001b6d80eba002b7c0ae9edf68002d340dba014cd005e3a16802d745a756bba00000ad874e8f6d7400500002d674683434af86e870002d0d2bb5f0000cb20c0db0a70037434b5d0003a00,0x1ac35a2d6c3e075d57c0007c096a0eba2be000599a1b37c003746ef01d36805f4000eb74000e94d9960925800a48ae8001b65d00ba003668057474de00b7bb6be16d0000af8a00014e85d00ef800e95f05af8e83eae800f8e80ae96ba3816d05601452e836d000c84a49340056687af80075785743ae03e5a2abae800036e815f140e8cd0f406e801d52be5741dd075400756d03aa1415f001d2d069d5341d00a0096000,0x36d42ba5af80755dadd0ae85bc5ebc700e9d2de5aa0074b6a82d740bdc03800000acd03a5b6036f838ead55eb682d7540057545eaaeade0ae81696b8b5c5000b400001d2d268eb4cb0f80e8681780016bee6da0006496005d06d8e9c036c74e06c7c74bcb68a00f8e2800258365a3a05e5aef00ee8b68b40036e80e9c1eba02d74b400bcaf82d02d03a72ba050036747c741e815d0af8007ae80b7f01795d051680003241a98e8d0b41d2bba1d0365a1d1c1b1d0169d03a16a829a179d00e9470594aa746697ad0000,0xad901690049203ee79d2d0007b5ba07401add00af814024b018b6c0fdd0b68e01b1d1d03a741d1d28ae803a3a1a36e874a680e9e874b4000145a36e80a00f6ba01ba2f02f1b0ed5d0ba15d1d500140eeabea02a8015f1de00036c0e9d074e6ca06c7403741d16ba0015d74032c3e015de000,0xc96056d4923201593b02d6614599b2d15d03a05a07af80363a02be15d00000ad8b0489240ae903a432acc01402483363aa5b015d0142b2d740e9d3aa02d74015ba0a7c6cfc0d9969d01b29ba057c1d0e96d00d3b801d1d00bc502ba29d3a0360686805a00292277583b82d5703a6160db064ea82bae2b5abc32c1d5bc0001f1743b6ba000034b7bab5d50000a00059e01d06eba000,0x585834161649a00016c0966e8014b0334960016c3a742681a56e814013c1d5b5d0000074d029ae800d0281345f4ba000cb7c00ba0dda074f85a77003ae9d016da0505bc00374e9d5ae80006f85742bab403fb4001d0000dd0014ba024b034eaba000edf4ba001d29ae803b6da00a06eaf5f5d505001d7405f5d0500000,0x191660b10fb62074d9ad500cd03a6cea82f5aae8740069f006993aa07d6aba1d001a7c00ae8345658a4a522360074d95947a55500eaba28a1d57451401a3e74dd07aa0b78b5c00f9b2d0325a06ccb45a0c894e85aaa56c7415ba0005e1a0dd038169568e81ed2501d50a074b685143a3e50e80092a96ad0e9d0a074b450e9683406d86d80d0fca2d0ed0dd02da282de0e82f740dd03740b416d0ae803416ba0bc034655ee1d50b55d3001d034b6d00056d4a2a8b40,0xa4caad43a2d0f46d54e86943741a7407c00b5d0056680e8d03400b6a8b4d374000695d057407742d1545aa029a5b6ba0e02d75c015d15d07403a51680e756ba005e191132a99d1f051494cccaae85a016aa8eba00e98556572d191855178e9450566326414553400f46e81455755a662652562aa8acc5f470a06cc4ceb55416ad16874178e9ce940168ea82ad1d5d500,0x14b9115b0291661b6015d0e9ba74001c99b0b43a2b28a1251a2d0cd015d07c0ae8507e7c5a143ea5b41b0bfd16a83fa1d05051680acce98b43d1dd30e9d3e01da06e81ba0741d3a29b3159ab50b56805bc5b40e816f16802b1f940e816d0ace3da1d7401d50acaad568a503a740b403a7ae0bc015b1554ae803740ad9a03a03a0bc0,0x323460cb16b024833121641d207414c960eba000019a14ba596000aedae8015d2d1c7b4700cd74056e82ba1d7145b402801b34019602baa0b3402ab3aee83ba016ba280b5d0d9603aa006806e81d57542d616ba38375f000e8d0a00ed9d01d3b4e9d001780b5d00b366874df00000755d00ed15d0016954158e9c1d5a50b6851450c8eab6c02bae8007ae0d285b40e969d02b1d0381d05562c361d6868b41e83a76801a0b554d98e876c155b96d00550faba06cca6cccab54ae8000daba01a147a075cb54bca380911b0e8756815d15d052b6074a0acb68b405b403a7a2d03f41680b558500,0xc960a2de074e83a5b5d36e8003a4b1d2de000163e756ba0006e874beda074a0005ae8002be5e5ea000eb75baa6e800003834e85ad8f94d0019a00a03bae9d0e80a6ba68015d1d00d280079049a0059a00b65a07576d2b3aa0e96f00005ae803a00fd740a2ba00ede06f800e9e03a5b43416be0074b4637400a00dd01a05b42d3a1c0e81d007add0576837402deb5d00000d9a28d3a756ba0000b674d968001741b3a05e0580ed00,0x1ba6580b0134f80a5876d82be074ed7c01a2be2d755d001ed7405ae80b7875d01d1b2d169d3a00000001d3434eaba7800014d0364d004d07eba00e9d3800b66805ae8bc0ae8bc02ba6805743aa2def95f000003a3a74eabe005ae814d074b5d001c00e9c1f2de03806e8755ba6e816be0edd007c0000000,0xbc6585b4b2c066aba000adf0aeaba001d7adba000e9f5b7801dba03a7c7cee9680074f6f00f800e9ba05a6683340e96f0005a3a516be0015d5b7800af81ede01d0003e3a3a03a5ae8016f0bc16a80003ab59a1d5ae8757ba0003d743ab401ba0b7816d000015d03741f0f96802d7407400,0x24a24c1a2c024900a64a8a574686e86ced0005d5740032ce809a0258b7800ef9d564363a36c3a74e80055bc0000159160a2da9a003974c925801b2c0d0d3ab7800df15f0b44b00003340df0668140001234cb057403fae8159a159a2dae8003a3e5b6803a03a3a0000165a1661a034b403e51b2e8035be0141b340acd00bc3a70003e342dd00f0006697819a001b2b9f1d3a0adf03aa000,0xb1d3740cd15f0016743eb5dac2b3ea6800163a05e0aea9fad0058dd002c286e80005a4b05e06ce9d5ae801d5345aa003a3a2a80192c0e9a00aed6780000a488068742483667ea2ba2ba06e874f96d003741ba0000e8ed0a1baa0029a163a0a68edd00a1b3740363a00168e82c0074dbab68000ba15fb450f0000e48632aa6829240687c0cd0049f1602aba6e8030ad5d074755400e99d03aae800,0x12c1926816b7c574e80000c96199340cd37403e755d05bc5745ea00001b2d5f003e5a5745740076f80aeadae80b5c0000e95d0a1d295f07416d07bf80575d005b6ad003a01ef0574000aceba0755d07aaae8007af80add016ba02ba2de003a55b5d37c00005ae95d5740002b60074ab69a0000,0x1626c12ac02c68199360d9d05343a56d99a002d7c343aaeaf074e8bde8005b474e82da2d7401d2f57403807747742f000e8e8b687b6ba0001d557477803e03df780e9c17af00e00093405d3743ab780006f9681d07c006e80001224366c03e0ba06868d57c7b42d1a005b42d3805740e0017429a000,0xdb155d14b6e803d743ea05745bc2d000af8e00ed02681b7403ae80ba02bab6803768016d5bc0286cada83a0eeaba05aa015d534ca755d01d15d00003a0159d6185ac57455b47aea0b5d000ae81d33daa28f6ad05ab5d003ad5a2d0e6af00e0b405ae8a15eba0ab41d00ae8aa17d14756857400f8e80756da0b4e8076e8380df1450,0x14b0e9d0eaf7c3a2de1c0015ba06e8705b4ba0dd1d1d2ba000002e8001d3a595d7c06adae80774000ebe07a00056681e9d1a334ae001d0785ae9d7f1f800035d301ba05740059f03a32f82d740075d02ba1eb7c000e65801ba5a002e853016b2d4d0fb8001604902dd006f81d074fba014001d0,0x911162c0ac6829ba0f0658b02d124804b00aeaba00eb9a2d74074e745345bc2d000b5400000b403aac245a9ba1d1a75f0000134e00d2f6e80f858dbe0032c006f803af69740058dd14be0dba0bdd5ae800074d016d00000492c019a3a7a03a05ae8140e9aea800dabe0000e00169579696000b0eb01d55a2ac4cae851a0306a2da6c1400d56e86e80012c0d80012112089046c886c096006c2e8259f0056ea8016668012c3050120ee836cd2db400002583ae8002c56cd0000494e85140,0x32c0cd0068b367400db2c069961d57c0006cb00b2d06c2c1d281be015d0740166816deea801dbcea800696f3aa07a002beaed0014d0e801db19a50005742bbc0dd14d7407dd77474e005ae8000052e80dd1df380bdf03b55f0b5f7b78e954002d000b6bb5d00002faea85e7b5d001edb680756850007bc1d3f1dd2de000000,0x1f91cb180d898d954a1b28e9d16d16daa00320e01b331b1b943a160e8557eb01ede6cf4007beba005b682d015d57402ba179d07402ba16aa8a03631d52da28ee1d2be051403652d2ac0aebaba003ba5a0f6f000e95d0bc16b801d3a3da2db400acb42d1a0680b40c98029a2be0add03856e81c2d017ba038f5f5ae800b68a02d74006fab340a683a000,0x3a5bc0b785bc3a7aed00bdc01d3db5d002f282dae82f2d2a80702816b740179ede3a574757800016ba003aaeaf05b45eae85b400016f003a5e3da0bcb415d0a16d0b7816802d2baae8016d0ee96945a500e8d07c1a5742de2d57477400007aae83a57c00e9eba03d741df05b45a00eada05b45a07400f4d077428500b6a8755694a75d015d02daa001d50a01d1f05755d015d0aeba0b5d07474a0016ba50715d0005aae8b4e80eaba0002f1d2d7680005bcbc0b6817800,0x746a2ce806ce2c680536c29b5a015ad21a8ad57b14f805eff80526c42d61d0cb4d4b07450b4e94140e99599d1a2851489b06c60ae81d595785a2a807e0b6ba016ba03a0074a5aaa3621b286c6653a571ce82b2828740e874a2d61b36a0574178a7578036f41d2ada028bc3a5a000e9ba602dee16b803a6d80b6d6680057405b682da00bef02de00,0xadcae82ba2be0b56d2a99562b5a05740756802d0005a745e1494bd6d00eade015b0747573da2de01eaaaa95d0191955475ac2be003aaaa5aa39d2ba0003a3e70e9c057deba00eaba06e8bc0af8ee05343dae8000b4a741d5740e0e9d0b4b4ab6ba00074a016af5a0bd68b402fa3d7001df5b57fe0a000,0x1b3960ae80d995d01d3a1cab14ad8666c8a1f05a756d0016d3a05747a16be03ba5a01f003f57457402d55701f3d0ac83740e00e9f005742ba02fb4e80b6b83a745b40b4b476807474dd0b68000ab5cbc000eada05a2da016d74005741d5755d01d16801edbc0001f1ba7402d74574002b615d05a74e806cab541651d531b3a507c517fa00f805a5650a58a63a0b400b685a2f74aa00b4eab58a775b42da0b40756ba00ac561d0be80746445aaa0162da2d000ee00bde83475f00e0d385b400,0x3675c2ba07436a5ae2b740ead75643e1d56c007755f000b5d3a02d5745b416b94017ade2be0ae8757be5005745a7c00179f0757ba5a0074e805aaab4500ae98f5f00acea853a73ba5ae01d07178af800374680ae8bce807bc01782b340742cdd002ba06ad740006e87b4ead6002baaf80eb5816b1596940da969ce80b4e3a0005b43aae82ba1d500ae83aa2d7705745aa169d1d03da282816b6283aa362f050e968505742d71540eba074f6ba00ae943a002d05e3a00,0x746aa574581569a01ba01b362c0e6d81d1d8ea8b787defbc0056e81ba3dab68000fadbd402d7415d0a0f68f400345742a81d0df01c534001d2bba0ee82d1b386e856ee8d0c0d000dd0af8179d0fc03742ba05ee5b43a0006f80745266acc70e9b602b2d50f8ae82f2d5b6d0003aa0bcead63a7428000ae8ae85e7578b683aa005e00e8e87b6ba2815d002f7e0ea8507ae875dd00000,0x6ccd46d685570dab514eb466839a03d2fae807416db4016d0eaba0ae875403be2b74032c005eb6828b78741d0005ad8a0e95c0ead7c00bc70f95d0ead02d000f8574006cb43740b4e7b69d00b6fee80003ab6816d0e802fae80e8e8006e801b2b95b0bc5aae80b56a8b4ad8636ab474705074f801696832ac31402da168b6d168028756ba1ede2d07aa0000,0x3a658ae81b53400b68a68756de003aae815d0af80015960d5a6aba1f1d50000064464cc366ad540d8da86cab4b00e9a00dba00001beead6e800016de756ba7a00002df7d7c1d01d2d516a8006d800add02fb6f505bc16b800743db6f00ae87b4380000eadae8015d0ae8700db603ba3d740ea800e8e9d0742ba000e9568d9436580e99b1f31ba01c001be01d15ab06e83d7415d05745af556b0e5a0003ba1d0b5d00b4b780e8b453635281d056ea83aaaa02d1d0e480eb556801d2f5a00a4c7c1d5157bd02b5615aad3e01f1d501d20a481a28c94743bada07400e8e8145741ed60286d687429b2987c140,0x12c43289574502c568da8bd6aba006e800ba1967438075d0574b5d3a03a740074000b74005d15d57400ee85aaf80755b03aee8075dd036b43653a5340eade000064ac323325281929285aa0562b29d03d506caa00b4ee82d5b6d002db40169d74016f057682da2805ae816d1680bc00755f0eaf0070e9f178d80bc1780db5074cd15f00165801d516ad5a029a2ba05a03dae82b3401e9a1d500ad8ace9ba003aa0e95d03a07668050da958b6d7405e0143a3aaeba000f6828e6983e5a01d02fa00756b019158d681ea83aa505b78050]
private def ts2 : List ℕ := [0x12236191931468a54ac698a3a57406802dae9ba07ae82ba2f5b6d0705a0000e80057d81594b30594dd068032c160074e857c3e0ae83a2f3741d16f00380e8d2baae815d0faf0029a16ba3be05741d0e000fdf3a3a74b5d001c0aeaba0002c0000658c1960595d004d00d890b00ea9a1d5000191a98e99242814d6140b6146c6c81a02d34668002f001d00488b962ba1ba028b00f6680091b29a0ae801dba140e9dae8006583a0eaea80b4db7400caba0566a9a000d0015d0755d0ea803dac2805500,0x5a3a16ac16b0169d6d0b5856f4056c2b5a340003de2ba07ebd7815d0af81697adb6800f979680282ba15f03d60743be29d16f02de00742ba147742800b56da574000f48b5865580dab38bded0b4003ab68143ab68143ab40ae8e7a2d16947a003d62ba00e96d02de14d0b68b405b42db40140bceade02d53a0000,0x2f1d3a2b7405eae81d5eb5d00003e754b0aeada0016f0bdc00755f1d57c05e005b5d00cd0755f015d0b5d02ba00f8e96da00f6de0000161ab5d0015d0ae875415d0ea850e02d74034d9a000168e87ae87cb7802801b21d0b5b600dd006ceaeb057c03e74b6ba0005664aa19328d8e81d0e80e9dd028ae83a0029a29a0538d1ba1d500b5403a5740016be01a00,0x2d4a5d0a0742e812c032cd80dd015d5e0aeada0036757c5b6a800e94e8dd02ba5b680006e82de2f285ae95d0a000bc74b4ae805aa07c7474ed000b6d05b4005bc2de01d1f0c958566b5540b785002ba5a0006cb43b43875d03ae805a7542d2ba02d73e02f01401d0d1d3f6e81df0ae01d74003b7415d0a6850ae850015d3aaf80140,0x1585832c01da04868754dd15d740aeade000005346cd00b5d0002c3e1a1d1d5bc005743ab40b5d43742ba802ba2ba740ebaba3daf800077d5f00bd5d07aa0add07afbdef42da1c000ae8b5d01d2da000ed0acd0b6d740017bdbc1c1d002ba1d2d02874e0b5d0696817800032c0074668ae82be3fef8001f2d5745b6a82da2d007ae00e9f0b585a7ae8017f75742ba0016ad62b1b503d551dcf9f0001d2fa7402baae816ba0005b6874015ba05ae81ea9d2da0b54003a703aad99406a8321b38f4d5740077403a341d01d0574390f474070,0x3b42b629a1d15920347474b59a000034eebd7400000642c53afd83b7c01ed0ea8e95d050e805bd6d0e8a0282d340af83a281d503340e97b816d742ba15d2d03a3a00000e99a02ba1683d7402b6c07468074f5ba00e002ba3a33400ae83a3a5e74b5d00b6ba02dbc15d16805bc3aa0280f400,0x65681263257048695b1a000591ed03aaf802bf4d02b3406683a5ee0006583a36580ae8374745a002bb5d5ee8000703e005d2be016d0058dd001ba0d7402d05aebde34000032cdbadf0001b2cd002b755b340756ba00ed9a006d800005acd0000f8ba0700bc6d8165a36aa68e0b6b8002924093264c016daf8000b60db0ea9d3e1f002b53a342da1456e81c5e7400e8e8a6e82807cae85b6b7402db4003a3a2806ea801b15d0ed74001d0f681d574074aa28b7874eba0a03a74515d1d003a700091963b853433405a1dbc00174756ba000aea80032ac1d0cd00ad68b56aba001a15859456e815d00ae82d747c0016be179ba000ae97b5aa00705803dd00034ed014d286cd006e816de1d3b78003ad2d1d02d000,0xaed0eab3a000d9ceaadaf856e80b780001eadf5d00075d02d6cd0019a07474bc034f5d00f78756f2d50005e1f0002ba7a5743e1ba015d0743e3de2dbddf00743ab680700b5d0a0e000e95d2ba0756850074343aaf5f0287a00003c374af803a5eae80015d0b785a01da03ab4fc0ae816d001d00,0x2f52722d31b36280a474c195618d99d5145ac5563aa1f03e16bba3ba016f03a742f2deb6f0001d382daa02ba1edb401c000eabe3d740af8b78003676e81d5ae8002ba1f7e7474000dd07c74f4b78a005b4505f5f014003abd796d0a02deae803e5bc0ee8e74b4bd6f0005b402db400eeaba5a005b55d3a0b57af000b56ba0756f002d55ab4ae802d287bc01e802d2da0000755d1796ba0374000756ada1c16d2ad5bc16805342be074bc01d3e000,0xc911065599812267468e6e01913574b00e87453a076a6a6cac3235a503ab68075681d0eb815b0e87453a3b2bd16968a2ad16ba00015de74a0052e837402dab40074c9601d0c741596abe07c0f5d02dae80a01796f1de802f06e8168e85b4d42b2d514ea81d339d05a75b45285a3de03ad007a516ba02d38b7801eaf0f402d38fd47741d02af07bd78514e9d002ba2b76de0001f281d3a0179eb2e8000,0xace98f586cea81d0e9695d00afad6f8037c17ad7401f0005ea75aa574dd006680b5d0b6800281d001d557419a006ca166a3246814e81d3d6e8000dd0aedb400e94ea8d2f0a0003a65580784484886191b30cd996d60743a0a00a6be05b68b40074fd43741f28006dd052d8375405add03aae83a3a5a00057474b40006ead3a0034000db074ef802b6c0973aab7db400001b29a0fa874e800032c15d0ae8356d75f00000566829a0f8ba00034747c2d741400,0x56e8aeab74000594b6024d03add16800296cd003ae816ba16ba3a0005a685e0ae800363aa68ae8b5d000fbbe1ed0ee80004b0769a01f0d28bc03a5ae805b783a5a00ae8e8002f3da05a74ae96da038050e9416db5d002ba5a7ce015d3be0001d1da15f2da28b7803a5a2f000f9695d0000,0x59f15b2dd0006bd754be076876dbc0000003743db6801b6e80b6974016d7c3aae8ae85e5aa00006be05747cbc1416ba03e5e0ea003966816da07403eebd74003800ed14db5d00076fb5f005b68a2ba280b55d14574550eaa8015406ead5ea00ea8e1b60cb03a5e16ba00b6da02ba000e96d01b0b03e3aae81ed017805ee82dbd6801ce9696a80755d000b5d005af83a0000,0x72e86eabb4000aea974056dd0014ba06e83ef8075d03aae8755d2de0000016c1d6dd000ef06d5d15d0057d7ad74178015bbc03ab6ba005f6d0ae807ae9c01c005756ba005ab5ba02be1d5ebc0017bdb5d002da0ed0b5d02f5ae0003ab7deb687000ebc01d5bc1efb7f05bc5660001c001d740755d0ea815d179d57401d000eab7405b7817b8b5540a2dbc2f1d015d0f85741b1b1d02d5a05742803d2ba000,0x169a3a00eb9a1d3e00b685a3a6e8039d5e07d5d03db7805a7d6f574000016d16ba02ba15d0f79c02d5e381df17dae8016f016a9d2ba05e01dd2d2d740e9780b401fbb40074b40ebe0e5e2d1c03e57416fbe85b43a000140bcbcb56d74000574574385b680bc01d381d5a2d000e2f3a5bc07ae83d740e03a3b42ba007a017bdae801ebe0fdc16f0bed38050f6ba00e969400,0xaeabe00fbdae816af0b55d03ef402d2bab6801ed7c00700178bce96f01eba0f6f70700bce96de007af81d39d00b6d02daa0a001d5b69f001ce81d1d740b5b0be8002d740bce95d003a03a5740283f017baae80747c1d0e96da1ed0ae80ead0ae9c0017d3401d2d003a5e01f002ba1d1d1d0074f6ba1d3a3e3a00017aba003d7500,0x1ba0bcbf8fdd57c01a02f2d29a007b5d16aba00017be1f702fb40ea8000e8e8363a5bc07b4e80e9d6d15d001d5ae805bc387a1d2ba000f5d057c15f0ebf017bdb401d51fa80ebde03a55bfa80a074fc07016f0fdc5f6da007f6db6801682ba1d5f402de280179dd2fb4001eda00b7ba015ba002ba000,0x3be768af9f000e9b6e80add0e9d5bc000536d006da0bdf0ae9eba003a0016d3a3a2da3d0006e857681eba05ebc0b5c3802ba17ada00b4003fd6b74007eb5d05eae8af85b78b6d00005b682f7000da9d2ba074a1d1d70a07efe82ba17805b6d01578503742d3be0af87dc2d74f6801d074bc001d5743aa05b45e02dae1ed03e571c5741d2d000,0x3665b782d7403eb5d03aae8b5edaeb6f700000056f82bbc057457c5742d2f5b683abdf007ee814005bcb68b40168002f7b5d16bab42d1c02807474ef874dd003a0000b55ba00ead74003a5bc3a7aa00745745aa0e800cd0076d340001d5b403a0f816d00365b680b6af0016ad5ab56d3e7c000757805a2f1d73d169d374005a6e80500,0x15934056f80b6d3a5b7ad2da038001ef5a0502babceaba003d756b6c0003d7c0acd00ae815d00ae85ae816baea0beba5f6d0005ae83a5b41c05ee9c00179697bde02f5a0b56801c57681d0768750e8e8bc2da16a8b6d00e8000029a0e9ba0ae83aae80b5d05e5742dbc0740074b56d00b5c0000eaba002d745aa7d5d0000,0x6cf856cd00dba01ba16b6e800b5d701741da57c00eade1d15da0af96d00e9eba016d169d5ae87ce0003dae800bc002f741f2dbc000eade05e7e017bb802db5d0006e800003aa574775d02d0036776de001960cd1b29740b78f7805743ab6803da15d53401df00ae80bc0000e8e97874b5d015d179402d3a14003742d7415d15d07c3ab682ba00eab6e07ae80be8f56ad016ad74000001d00b69d05b6de00dd0b5d0000dd00e95d0b785bc0000,0x75d01d66801d5743e7a015f16d16b600d8d85016f705e006c9602be1f57c574b780af85742d74074756d5e00b69f02d3a00000074e9b2d700756f03da74e80001b66806e8f417ad745740e8b785a005b5f0283d39a15d00016d7c2ba16ba03a5ee0006cadc00adf0e9d7ef80007fba00add15d574002d00,0x34649d02d5aadda0002468755eba768beba00001695da01f1d6e802d6e802b7c2dabc01edb40eaf2805a00006e83aace801d5b782d5f5683a5fc17815d0ae80aeba015d050002a8edb29a19a01d000c8286cae83a3a7453a740574074743a5ad8e8001ba05ef7f00e15d002da01b2bab4075d0178b682801b61db16029b51b6169a00b78a6875400a681d5740014d17b74000000,0x5ec528d0e86e8574b4a0077e0fce96d01d0b6ba002ba3ade0b4d78363660d995d074503ade16da000ae8f780e8e85af41d03d05a2d1c3a50169d0f96d00574015d0e15d57c0057a3a7c0b578a5a2d5a74002d3a2da2d03874a0adb0015f16b80e8e8143a5a2d0eab7401796a8b5c5ae2db400f5450,0x2b6ac02e81f5abd416de002f8bed756d00b54000daf3341781eab606cb4a0b6f00b78006e9470b4ae870d98bcbed0145ee80eaba0382ba16d07ce1d280b4ad8ae80b6de003ba0e874bc15ba001ede000aef053a71d700516ba3a5a28074574a003aad8f94016b07cad8361a5e0015ba15d1f8501695d000,0xe88d50e88956287456c5a74c7c01d775d57400001d3743a74ae80015b57c00ad8745b41a1911b0f81a5553741d01bb402e8014d00ad680924046d86d5d0e80a1d7401b2b6c0e828d8dba0adf015ba00b5d07cf5d0000754ae8743a05ee070007578bebaed7400003e00faf0d1d740076de015400,0x774c4db980d3343ab5d0000e920a27686f828163a34dd001ba1b3407f5d6e8005aea81c03a76d00add0eabe3ba7bc07001de0002b340b5d00dd0756baae800000d075568e9f03e3a605742d740015d1eba005aeaba01782ba2f5742f003a3a70b4074aae8b42d57450003a3d740add0b4e5a000001b7415966e8075cba05802baeadb68000005a680bdd7400f7d038000,0xb204934004b146749d300b1a6ee8a029aaf80658755ba00d2f74073a53402be074778000013432d5d574000006cd0e9d2be16d6cb400b6ade0b6803a70000d1da000075bd03aa68a74f8740034dd0f9d5756de7474000002b7415d0f8dd05ae80e95deda2d74016d15d05eb45a740bd402800af8e9eb742dbc000074768e9d00756f0574b5e803a5af400016fb5d0000006dd01a7d5d0df06e85ae83e3a7140a000034a2c0d9b3a007e80036cb003aadd0685f00000,0x326acd42d2f2ba001f1d145653aa29d51b2968e2f3aee82f00ae80366c2d3a34017f0bc05a75c3da2d74003ab681680ae8a6829a0d17780029a0d3a01fb2f0565a0a3ba6803aa57401d00ad6aad056af55d0056b545abd5d0005b45b40e9d50eb805a5b416d05a0ace855a005ea5ea1685a05b502c1a2f63a00a5d0b6d1780016a96abaf16ab81f1698d30bce8a5b428e7401faa9a17850af82f07b400b54bc00,0x178e8e80e97ba6dd016d7402ba3a5a0000387a5436d58036b542b5b43e2d01696c0e1d7e19a0001b34506e8e81e8036c337450b4b4a1b39695cb6d0a038e5743a016da0a06c58d90741db5a003a58563a058f8e8000b5d0052ca02ba14d03d2f5e01b361569d57403ae80168e97ad0006681a3ac06c03a3e141a501c014,0xd9a075ba0056ceada002daa1d3a1d56e80adf03b45b540015d3a0a5b0535ba00297405d0dd0076dbc0055003aa57683bbf802bacd0000eb0b5f0a076d7400b69d001d7405aead16816d0756f005745b45b42de15d0001d2da5a02f01f1d1d2d280f5d00a016f0b6f05005f6d0eada005a0b5d02d01400,0xc8b074374034345552e802ba09e37c006582be074e02d7401f5bc0bd5c036a343b40ee9d01d007456e82d074015f05a1d1a5b5963a005bc002dbc0505a7caf801960b5e005e1696ad2d00a02b18fa978b400fbda05a57c1d056e81d15d5001b5a3d50a1d0034a741b1b382d56e81d0380d096069f0019a0eaba0159a3f5d0e800003e0,0x2d3a0ed0ae7cf5d15d05b5400055575c52de0b5d037415d03aea800055f452fad405b5a82d3a016f1d5d03dbc05ebc0f5d015580ae81780af815ba02da01fda03a5b42801fbc01fbc02f53a3a5e0e0e85ae80aea85eae800b79d074a0383a05ae800f56f0b5682d168178aef17801d2d016af00,0x2b1999d2a8743aa5355a571681699959b154366acc155ced5e8ab4abc3a3a1782f5e016f028acd4b41dabd1de9578b4ae80b780bcae802b2aada17805b680b7de00ab54a75785507a016db4017d0f82ba16bbc00bc0e2f51d955554efc1eaf740168b42d5a296ad0e816da0753e02bb40aae97802da16f03de1d02f3a74000ae800,0xac5cd8666536553168fc5ae3ab45e00e8ae87435a2d14b41d50a1488b9106e6c7332bb32aa8f4a1b2864ca41d28b4740763560eaa85756da0015d5b6801680291529ab32ba8a7b68056e815d0b405ae80056562b14e366a32d168b405a5ae3ba00dad1581d50754b5c5f6daa0be80141eba505b6807f68017db40168bc0b416ad1687abc0df16d15d07545aaa000,0x1b333556a0e8b4ae2d2f3a0ac83662b2d50f87e15d5a0003a700acaaaaa470d9994e7073632aa97856e81680ac8ad5819563b5aa01d5bc01d5bc15d16bde00179edbc0017bdbc001d5ae800056eca1f06cc7565aa1f0b6d00ef003949b30e5bede0001c77a537a29d5b4143a2b315dad03d02ba50b7870eaba001b3109ab30d8472b328a44aa66a5aa62d718a4ec5501d32d0acddcbce80074a7740ae81faf07c0f6807ad82f15d0b56805ebd40b4e85bc3aba7005e0179c75781e9ef02da2f70b45b4001d168b40f8f6828b400,0xaccccdd874d541d0eaa94e81e9d0b5985740af805ac42dae800754c5742ba71590caa3aaaa5141ede016ba0178281f0fef00075dba001596a8743a1d0e85f5f002de0e8e940e81da00a4444655555762ba03dbc006cccccc6a57c0b680f5d001ced0b7829d16f01f0bcbdc15ba05a3816d1eba6015d3169bdb40a03a6b5d028b57857acb54077007b782da2d5e016bf01ede0b68b5402f7b40b6dbc000bded02dbc00eada5a00b68a00eafe07d6fa007e5bc5af8016a8a029129b3333328bc0b780f54ca53405e5b680b7da01580b681da070a3db401d2d5a3ab558bc00015d74005768003a0e85a0,0x16b13159b5305754cc5a6b55402d32629994a904a5c82d333660aaa2932158aaed586ad542b2ab3145a1d01689d0ad455576ac56a19599d55076556a2ab2a82d16874159b1685ab4168745666aacc2aab1aa8ac7543aae805e2f703d55a3a03bbfbed00705f41400fada05a5ae85a02d00e9e8b56ba05a3a005ae82d7405a75a03e5768075742f174001d2bbc02aba000,0x1eda0b4e816d0e8eaf0a0e07b402b55629919f7029131ab16a8aa4ca6c6ca2de0006ccb43a159436e55a516d036352f0016da0b415ba0b416b815994d555594a179d477532233333361b330cd888d5555686c4a6286ccd9540b681b2aad3a28bc16bd03aa5a740169e8b4002b2a96aa94b783a505a0b45bc02b2a9c0,0x158b07c3748a1595898d9987401a7c1e9ed1782d3a16f074b780f4003741d1ebe01d3b219366036ac3b7aa003a3e0acaaa7aa3a0e8701dd0e016ba0ae8b5d05743740e8002da15d0faba7bc1c002daf800e85b6d001d02d743a765d005b4001d0bce0b6f74005f54001695d07c0dad05743e179d05bc36a73a5740ae85e003a75742ba0016bbaa001695d0bc0ead02de1d53bda282da3daae8000e956969c143a0e00,0x36655b4074742daf85aa00f5d0f82da2d7403de002d2da0b6d0179785a03fae80b6802da0015d06dd03af6f0005036e81ba15d0ea80036a5363a1c2dae800e9999b10b15a8aaa2d553222337366a15a994982d0e805a7ab41ead2be16ba002f000b4a2f1ba0b543d5bc5157d5e00b78717a81d2a82b56aa1d6055732a5536a3d3a0e8ae8169d5d2d000bc5169fb81eba14500,0x5aae86d780b5f0147b45eacaa3a1a002b740ae874ae8700f5474dd03d077547aa46563150b405b45ae0ae816d036355282de1405aa7e2db56f000b58742d33328d9bd0b6f005a556c5740ee8028b4d00b680e15403aab5d1dd16a8000eb81dd0d0169d0b6d057400747437405b42a8ae87005741d3628ab61b3660bc50bcd5016de001d5532b2b30e8a2bea05755d000ead0bceb4169cf40168f8f8f94016de00f96d768007400,0x566caddbc001d37c076ba003a5743aae80074f8b68b4e9f0016ba03aa17ad0aeada05b438002ba16da0b5d029a1d3bc01d3ae85ab5d00017d1680bdeba01ea874014d0ead02de2f1680015d0b55471cbe8007ef03ae8000c9a06e856e80ef0fdf015d0b78bce9403ab4280002b340acd005a5740f55d2ba0000,0x7a6244a45a0eab60743d61436c36e803742f774000b47c0ef14d15f000b4e9d015d1ebabc16aa801f1f0a17979df0ee80756d03a740b4e53a00074bc756d03a7c0005a0b4e874742ba0001d0dd0ae8755d005e3a575782d55002be1696f2de0005ef781782f7b6bd00003ab6da00000d9d074e1ce8e82c62c2ba16ba006e8574280746742baa03ab680f9f03663662a95bd15d052b1b2a875d00a2f1682da2ba0a5a2b315d0178574016be002da0756da017ad05a0074b6d03a7475ed7c00003fae80b6dae8000ae8bcf6805b7802de003a3a3b5bc50bc0b5f2d003a700363a3a3d741e81fdb40282ba0e8b4140,0x3aae80eaba02d61b3665056ca2d5b7816df400747003abc57428034dd00e8745a2dab6807568282d5ae83a0002d7add000e9d3a01a3e2d7bd40ae85af8000526cc30dd0eead001695d0e81d0d1f00e53403a3a5e507b4eb80a06cb416fae802ba50334a001f1dc03743fae80065861d553a8ea8e95f02874b4515417b96d1682da00ae800,0xd99990d985740ae815ba1df0fb8002d553264614e8566d4e82da03e1f15d50f81d15ad0e8a583a2d7168b39df0005a5e015d0bc362d3ab68075c003a06dcebcd819320d5996a8a2b29d72815d1543a003a741d2f0ae9ba00074a002d555632560963e006dd00e8048c8c02b742ba15b2d02d57403a75340074e8005a1da17b80645adde00169d00b32b605af003e163aae83eb56b80001d1d1d05745bc1d005aab56de00b40742f0e87403a503340e8eba05bc002be0f86e8ae8003745e00361d5b40e9db5d0003aacd000bf8ecd003a00e9d2de016874e8e0374383d56e80f8e803e00,0x1eba0ee82da0ca90acd980acc74aa168dd03f756d0002f7bc003f5016de74ef8005e5ee00f68acb543ba0f80fe874a280bd7815aa99daaf0b470ad585e2f5742ba01d05742dac0747ca02f00ae82de0f69f03ab682b7416aba002fbc00756d056e82d5e005740b5d2f000b5d0005742de03be0f6d05b40005ae8168bd6ba005ab6817805a5aa00,0x3b66c036a7569602d6c002d1d57415ba002baae82ba2f1c00f85e5f6d0017fb68003ab7dae8000af8007bcb41cbdd4003aa75c1cb0ae805bc1680fce9d2ba00a1dd01d2ba0056c2d5a05ab43d7401b19d28a4d98742d1d1ceaba0af82ba000bc5aae1f005655aa71dd0bc5a0e8e9c5a280169d1c77c0b545a3ee2d29b5015d0a2b2d05bebe001683f2d0703a2db4001dd3a17aba02da005bc074b4500,0xd98ab3aa2b0c2b6299b1930e86de8b680ae8740e80a48d86580acda95955d00d956d0a001d3a6db00b68362ba1f00074f80eab6a0bce8f5fbc00bd7af03aa02dae8075b42d5a01400ad9a02be5741f38740074d02f2f7ae800b4bc7c03a2fbc02ba0ea8b68b7800000db057437c00f8b6d02ba16df4005a1d2d141fba0000,0xa44d988a83b40dd0dd00f8291366660d889d5555056e8074e9d15907c01b3a2b16de06dd002baada802b6e80169a0015d0e85745bc057c02b32f2a8565a3d0d3a0eaba000ae829a03ac2fb400ae8a12356a168a1d552db401ea80514d00ae9dc0e8ae870002db69f00bc0b7800322f4cc1ba0e0eb03ae81457453436a74741d574000754e9c7a03a50005a66356a6366ee2d5abc03a6e80add00e81b3d5b40bd783e5ab4b68ae80005a755d0075c5af80001d2de01d5a74f8002de1d502ba0f8e9be00755d03d17adae803a5a03ba0000]
private def ts3 : List ℕ := [0x48c4eabf03a6f457481d21d6602f05b0eba01f7415f5740056f81b7416d741c000362a690701ba1baa6d000ed007c86b452ba6614aba2a80ba0fb4015d5e075eb7402f700dd57401d5b7817daaa0000aeb7402ba5745e5a0169d7000014960a5d05b5db400d816de000ba00b16968b416db4001b29b283ab5d00eada05a57415d1ea8001a2ba1d2874015979d0169d6a8002da0ef0575696074bcbc0002d1a01b6680d5b7800000dd055a5e74160e83341a6f80001b292d10e8740d9a1ebe001d7c037400d8da86c3366a36355e0f4d9583a70168e8b5474074e05747a1781b1406d5683a3a1ce9554016b3e7402d07c582ba0e8b47c06e803e5e253d74016816a8ee8f6ba0057c7540f816da0a05bc5a0bc1a5a0746e8003662cc5169d6aba017816b0aaa00a542b1d0b45aaaa5ea5b68a1682801b160cb05e5ea0065467543635a2adbc1780b42da75405a66800,0x1d98d6b0cd55453f2d7bc05e0bc0eab605743a74a02d5740eaf16afa0b40007403222ac566740f5d0034bc1df16ba05e5aa003ad0f78756d005a75a2805a1d3e0574e81d1ed5a0ae805b56829a05a003a742f3e02da2d5a0b68e01b3360d57876ac361d4ab5545ae74538a2d3294eaa85005ae743a7400e9d05aae85a0ae85ae002f0ea82ba0b541fadb405e5e07cbc00,0x74f581d15b0d9b50566d45655e3a2f002ba1d500a4e98c1d332b3aa1d0a0756f0158ea945343a1d0b68365a1b2852a5553abaa16a8b400dd0e1da1c5b4017b9d0741b015f6e802ba0b5415d00bc00aeada02fb5d0016f002b50b5e0585ae802ba5ae8002d3ab6805bff002f51dd31d3a2874af805b6d00e83a0575e8515d0bc0015d0f6a82da0754e15d006d8552dae80b4e9d0000b58b6dfe80017df78002d52d2d77802f05b4039d7400ae85b4005a5773ab6d00b6dae80003a5a6dd03b4002b6056c00e96be0155d2d00e870746800,0x2d625867800fadae8074ebdb4016de0b5d40076d429b2d0e9d15f0f6dae800001d56c169b5606d68b5695c00bdda00acbca740ae875e2ba6574506e8a5aa2d503b6d01ce0074e1ba06c7403a3be1d5003f2babdd00700017abe2f3a00747474e382fa01d2d16aba0000ac675eda016dbc003a5a6dd03740003a5ae80557474016f0cb000,0xad5874e818e86e86680eada03ab7bef80000a6805ad8ac960adba0006d80b4d6cd002b742ba2ba2ba16d000ae8f6da016ba05bcb554002f00016baa6db40003deeadb414038e5d05ae81faba005b6d007dd03db7ada000574282d740dd05b685ab781dfb40001f57cae80007015d2f51680015b740b6d0ead7c00013400ae8b5d0002db20058b1a6f83a755d0003e74ee82db78740566800006d9b074eb5400b71d2d3da28280ba07687c00746d80cbb07c5a503d00,0xae8768b558b005740f4aad0fa82d3a1d0e999b0d9c7b457400562c5aa74e0754e9c56c2ba0342d5ae0005f5783d5e2be17db416f050574a000768ad9d003ab782da2dae8000d8d682b2d0f853e3a0b6d600a2d500ea957aba1d02d70575452f2bbc05b4070e9d407e015d3a074e8b785af5d0001ef16b83daf801d2da15d0bc002db68000,0x363243603e6c2b2d614774e81da000fd6ba1d019a50074ae876707474b4b405e01d056680565800d90d8a0d8b0e86cc6b8acb0534005acb00ae83a5aa03da2f0d1d145741c0016a9f719137a0e8a9d3a03ba3400b5a8575c0c94d4e95c2f29a0ae5ab5c01ba15c02ba1797874e3a500e957bdaa0b56a8a140014,0x2b3a346e8755f000b4d001b742fa149603add001340ede03aae8b5c00fd6e800ebb81f5ab55d005fdef53400bcbc757805343abd400be8756d01eda0e007ebc7af815f02ba2ba000052c00002b747a6800b416d0e9d5d57401d56e82ba00000ac6c819366149d53a00a0b217b0656a8055a57ad8ecad8500fbd7c0b782db6d1d5000003aae8705b7816d74016d7415d0a0003d7c2daf80038e00,0x75d053cadd05b55d003ab5d000016f07876ba00b5d01d574b4b4003d500756d7402f0e96ba05a3a740e9b380e96ad00b40e8e95d00e96f179d574000574179d2fa0145e5aa02f1d3db400b400003abe742d2ba16de02ba0140002d2d2e803a37415f05e5745b40006683be0e74ee0005bebbc003aa03a00,0x2c58a9d3a0069d2bae8000684b0a6af01a57415d074b4000695d01ba1ba2ba29b40ed1400aebe015dbc02be3a3a5e007401db5d0016d74e97de5e0000343aae82db6d002fa68000015d1ba14d36e8003a5742da16f0000140b69d00375c000c8d9a02f80058ccd0cd02d83343ab6ba15d000001a534003aa569a80da00a1d2b60d8cb4e3a1d002b0aeaa06e8757d001d05b602be7c016baa00b39d3e3dab56803a5000a00cd059ba0068ddb5d0001b740dd0000,0x5bc0d5740ae8bede014ba0ef50074b79d000006949202e8374cf00005740b61edadd003a005d06dd0ae82ba0016dbc0b5d02f574002d7c0b5d02f1ba280005a5e741d000756f01d2daaf8f874a755d01d00002d00aeba00d8e96978056caca707ae81d5ee85a007bc00003a3b58ea87474bdf000015d3a1d0bcbc3de03a7405b42ba0756d0179d05b45bc0ee8b4f405b6803f0bd6ad73807f681f2a82d3a00f5d00707e5a51a5e0169cf787b42d05bc2a80000,0x6e9c69ba036cd374001bae805ab4ea9a03eb5d00000acd57400feba3a6e80003a5ae80f6b80e96d2f2f001c5a5e71d2de16d0016b52ad7400a00740007c52c4b0dba01ba1d3aaf800035d02d745abc00346e81d2d0eba03340141a1740d0280b6da06d8b55d16f00004d15d3e5a003ae81d3a00f96f05b5d00ae805b782da00e0b685a2d00f5d15d00fd5d074b680acb42f740e9d0000e95d3d015d03eb6a80000,0x756d01d2bb5f57c00003a75ab56bab40015d2d2da0ee0add071d5ab56da00074b475680e81c5a06e836000036e80b69d502ba00ea81de1d1f0edde016db40574b45016b9d0001ef61d1d57c03a57c0b687bcabd6de01401d0074ae85e00ae81f2bb42f01f1c380e94b4ae8bc0ae81d0b57816a82ada5ae8002f574005a5a6803aa016d2de00b4b4b4b545743a2d5b416da003daa2d577c0003a740e8e83a005e0003a53474ae8016ad000,0x5955f15f00f8cd0374ba005668b6bb40007d78b40003a3a1d5a5d0778fad000074ba00eba07742ba1f82ba0f95d0ae800e8e871ed75d00dd1400f8e8003dae9a01ba280001ed15b2c00e80b401a36e816b7c35b582801741d663aaa02d563aa1d2adb680280ac74a2ba1d3ba7407474003e7b6d001df575d01d2f2d3ba140000eaba0000003c3f5d00ee9686cef6d500002d3a77c0e979fda000bcb782b616debc3ada0000b4b568000,0x1697a8e9780574395f0ae877c2b740b7837c17805eeeaba05aaa0001ed016ba02f7a00e9deba0f6d507bd45e742d157ad003dea2d3a168ab4e805b45a155c0002ba2d740168ead0ae8af8016d0b5cb6d00e74bc00f547aae805ae0743eee9401d2d005eef80eaf16d1e80ae87545aaa05a57b4ac0000,0x5a4b03af80eada2d5745e0002b7c2baf68003b41b165a2ba000e9dfad7b40b56874000014de0ed2da2dbc0001d1d0e868cd0074b5d00add02b61d0fd6d0f401c0f9dd2f00f8e9c00a683efdd002f1d0b474b4ebd6be0001783d77c00bed5ae8001ed5b6d0003be0169ed005b56ba00006c595d0385a1a3a05b681680fc775685000,0x56d99a00b4d03341eda1f2f00b4b545aa000eaba1d5b6ba05b43a7400002ba1f1d1d576dbc00005b45abcbd6d0002ba0003a03a3aae8ae8169ef0fd41dd00000ead7c016d75d000b681696a80a683ab6f001ba2da6e87bc000b5d1f0bcead05aaa000e95f0017d74179d516aa801ed7405b545a00169a5f6f00017be0000,0xdb05d03a3a7415f06ab6f80ba159a3b6f7d7400003e0d2ba15d0756d03d5002be01dd774f4000000dd0b47c6e85742ba0d3fa0168b68a2d001dd02d016961a56e8001ba0dba056e83f01f03ba3a6e8015f168001d57ce9680057680003a76c3a00074edd01d53434af8a0001d3b6f9d56c0000ba6d80000,0xe9d21bb364703e6755d0007568ac6c543a2b60d1599629c324832a4a000192d33074360919102444d914d403474ba00e9a03ab5d00000645983231641a9c032cb000000b2405916abe000297c016361aa2ba342f3768000127074b5740068695de00f786e87363a340e8d0af8550005b6d0ea801ba5001a2d5d0000,0xed5a02f829b3437401664b01a668756ba000019340142582e8192c001ba740091299d0b4e56da9eaba007af80e968bddd00380032c2ad6e800e806e83a1d366829934005ee9d5b5d000fd5f380ae83d74d014d0000001d160b0aca09709b31c00b5d014d03a787c028397405d07dd016d50e807685746803aa056bdef0b68050aae803b43b6807c2ba16b50b6a80b5a8f5cb7aa8b79c7400e87554bc005b543aa0003a074b5db5f0003d02a80,0x3da287cb7d3c3bee940000e9741d74d00aead756ba00007ae80000f6f1403bea6db40002583a7f6b806e85756d003a5bc5a07c705bc5add000015d29a0e80e80b6875d0000b5ed6e80e0b7bb4015f0374b6da1d3e00007b4ae8b400380dd1475d01d0d57405eae87b5de006f802bee803b4003a0e80032ca016ba505742d174136755d0140d0ae85ae982b62d3aa000006e94d00ae800,0xeb26800db3401d1d36a74e8ae802da2ba1d16d0b4e9d0179d280005bcd8e9c02961d4e82da2de02ba077401d2d7402d2de0e000b52ba1d015b0dd01d1d2be02f3f00743a3a517ada00ae8e8017be16d3a5e16800e8e800e9c03a745ae82f02ba5e7402ba3e005ef8574e95d16800e9c00e8000,0x1d7436b43eab687c001ac0b1d1ba15d00e8e9d5bc0002d2d5e16da00ae85740ae8ae85e502fb415d1ef15d05e05a5a0001d3da03ba016aba03aae815d0ae83a005ead9f8074b4b4ae85742da1eb805aa00b6ba02ba70001d001dd03a3aae805e74b6d000b4dd0bc0f80742f2ba2d7b7800b6800b5d03ab6be001ede0a15681f80,0x5eb55ba0035c3a557682bf68001f2f6e81d00029743a6e85ae8179f0bc03a2cb5f007b782ba0f96f3e500016be028002b741d2ba1d7757daeda00003e0002be1d5b685f787aa2ba2d7a0017de1eba0b68b5d3a00000283a5bc0d1d074ed02d500e8e9be00001d19a1d5b540006cd0002d3740b6af76806eada0006680535f0034668756de000734575edae80003e1742d00001da3b6e81ba0036e82ba5e75d02baae969dd000b5d0f685e02ba000000d947ce75c02b340e8005eb5d17c375ed0000db668014dbc05bce9f95d000ad87a5b45b403de2d1d574e9ff5ae82be00000bc02ba000014ba0ed2d000b20d8e9c5a5742db78003a1df001df00b4b685ae807bc2ba00000,0xb5be1de016d3477c016d6cba00293436f68ae87c2ba2ba0b4756f0179d003a3a1780001ad8000019a740a5d02db5de9a0002baa1e9ba1d56dd00dba0b6d7b6db405b414000036dd00beb62d7a003bc367a2f1f07474f417815d0a0000b6de0292e80ebab680016f3a3a5178e01eba07405b5d00b5f002d62dbc016baaf80aebd002fb5d0000ae8d0e8000000,0x2d74eb74057d7af3a000032df00adbe02ba74ead740006f8b5ba016bdadd0057400b5f01eba0f5d02d5ae8000000f6ba0f5d05747af805af45ab6800052e82fae8057c1d2f0016aba0e80ae80e9eba7b40000af96ba003f7c3e57415d0b680002f06800bddf6ba15d00000dd7403ab5dba0028766800b69d0d03743805b54edd00eaba0b6d74000756ba01ebabdf02d5003df6a80005aa76e80755d05add000756f07ae95d0b6800ee8f6f00005af6d00000,0x14b0d0cb15f00357b745adf0000adf05b683db56ad740005b5d0055ae8000015f0754da076d3e7c00a05aa2ba3a341dba02d50e96f01f028003ba074dba065f029bc15d5bc03e7c000b7ba03db6be005168016b743a74e968000d740b437401d681f00ebe050163bc07ce959a00056ed7c002d7d6ad3a5b5eba003da14d000005b68bc0b7958dba0382b1d38b5d01c0b68e001b74000,0x49124165800e6f74019a6db340015b74fd34001a76a800001ba069f03783e0ae807006d9a00eba074f96de0b4cd05743abc0b4a7ce85aae87c0af8bd78016da07401f3a0b6ba02da0017ad0003d3a0d2ba0b78502ba168000575ba01d2dd001ba16b7403a7ceadaf80007ae814d07c755d1d2d0002d74380003ab56ba1c01df03805f6da007cb546801d3740e01dbc01d00,0x2da2d574d960ae99a0003743a6c3af5d0057400eaba01b295fae802d7400f815d340574003a7286e873a5bc17ad505b43e05b42d15800000b569ae802db41f3a068743ef68015d0b5e816aba1416d16aa80b6850005a5d00eb65015960cb02de8169b61d01b5a3be07aaf85bc016ba168006d68ae82d5aae802db42ba1400b78e9f01c000b15d0b5d0b405029a0754eae80000,0xeeafae805e74ae816974016680dd5743a75a574e169d000014ba16d3400ead3ab40014ba0b7801d38036c6ce056e80d2ba016f0bd6ada0000003bae037c2d5aeaba680029741babe80002f7ed5000b740b6a8283742d02b15d1ce85bc7407568fd6ad006e8771473a000146cb00d8cb0755f005743aa015d1a03743ab6f001f7b6d00015da05ee2d50000,0x6685af80bed7c003a345742ba0bcfaf7c00ead74774b6801d38bc0001ba0eba03a57400d8aeaa800016bba966816ba1d001d1d1f1d2d2ba0a00b40162b29a1f006dd01d3d740f5405741d5b4074eb416ad5b42d7400001d3de0b5eba015d1edaed00017aa803a5e2ba1d501f5aea839680551c003a7a801f6d00a2ba3e00596800,0x745d076ba0037415f0ebdae875c2f000b6db6d340000703ab6d00dba01d1b068f8ae98000d0002ba0358acd99a28b6de0005ae80eaba2d5015d169f050cd055e001b1d3af6b002ba01696d601a050e815d5be8007c2ba385ac16979d0dd003ae5a5a574e3bbe005743a74003a3a1780036a1a0d1be06cb5d000b1d2ba074b4000169796af1a005a7754281d55340a7b682829a000,0x16d15d0e9f03e5747402b6cd574001ce8fbdb400e978705e74b7d00000e8015d16db5d74000f876dec003af7945a57c1c74b680ae8b4001dd2ba0e16d717ad74003e1df380000e83bcb55d5007b4d5d140b47455a3a16d003a5745e05b402d2d1cdad074ae803a5e00b5787740bc07bc5b41780000,0x1616091b640458b72c9a00002cb5ba00ed15bac0eba002d6d5d016d774003e1e000034d9074c6e8acd0df0052ed76800015ba074166dd05b7800bc1fa4b00d0d1ba07dedadba002d7416ba02def5d07400000003e1742ba574002baaf82ba1f2de0000017c1740dd074dd074a3a80a00000,0x24c8a2c1a9b1950c92c0fb65d015ba29345b78000000dd0059dac4b0df0324d00006b34000acd0add001be0b57c7f6876d6857407c74bce00000ba0b743edba000eba0002dbeba1d740016ba072d7e00001d56c864893416ba754ba000001b3232db0374012d9a00076b6f8000000523a1f6dd000a7e1600a584d0dd3a0000,0x3a74e99a003eaf8ae877c1ba0fce837402befc140003be2ba0e817aba1c3a3a7a00b5d0016d00756d6df0015d002d340ae87416b74000757ba75d01d5af8000002d74e81d1d0d8e9c3a001d574eaba000158ad8b682d2be0ebbab6800074743da5b47000af83ab6d00700bd5d0b7a80bd6ba05740000,0x746cbe02bf7815d3a2ba2f5a000016cb036d800ead1d3e0af85af851401d2f168e95d00ae8a39d000db05ba00e96d07af85bc07a0bc05bdc3de17d016aba03e0770712c740ed9c68002db4774015d0b57d740001492c02d56680e9b000b2d15960bdd05740074b685e00b5f3407ba001d0347400e96ba000e95b07400,0x37c52c16aba074e8bd6f000346e816d754ba00052e8374740057c0eafb54280e95c000281a12581dd3636a2daeb740003653ae740db3403eb6dbc1d14006800001a5ad8d0f9b77ffddc16a800000b1b2f0e9ba1d6dd000052492c001d3d759a0b6ba3a5bc0000032c2d2580bd4f8eada005e0ee945a1d000001d0f83a5001965a0a681ae580e057402b62d6c014490600,0x2da66874df0006f85b45b78029677402da14ba05a0d8f9ba02ba1403de3a0f8002f000eba0b4d1fd7682daae9df000b56f3aafd7405742de0f6d5e02db40b5d00074b4000179cef169d2dae8007400057c000006e82dadd001d7c17abae803add003740ae87e01d1d740755d37400003a00ae95d00ee1d1d740b5d0000000,0x1b50b1361d0574068741a575da029740b3e1596074575d00eba0f6d7403e5e000000036d951e9b6e80aed0e99a1d574000536ba00002cbb40015b3e0742d6dd001db5de0005a5d07696b80006ba07ac3d3ba2bae8000ea95d0f815d1785bc00b402d015d0f8bc28b5d1343756f0000005bc500,0x6c24c2242024641921aa9046c44126c0b0ccf80012631a30122c1b32c00923009091258004892c04d02cc960beb7c500e94000034016da6cc26876be00000e8dd5b5c01b334124d00002d4002b2c14a6cd0159a03a64b0592c0055756bb6f000e805aeba7400eeba0eeb3401ede0e9de0016ba07bc5bc0b40000005341ba3d2e800b7ba014e8001596001ba2b653780000,0x6dbe00b5adf00f9fae8075ef0ae8b4dd000000355d740574b6da001d2db6803a0f8002b34ae801d1d3e5b41d2d2d7428e2d0179d0003e5f42d05b47c0bc007c76d01d1b073a003ae81796da0a002bef80febe5bc2d002be5b4003a51682dae815f00b400d9aa6800df2d6e82f0001f286e85eb7ade000e803a3754140,0x16d62ba02dbc3a3a5b781d5a05b4e2ba1d70b5d282f0382ba1d57402f77c05343aa00000b6ba03e5af875402ba19403a01b3ba03a5f68077c51f80bcd5d0c3a15b51ed075b545af5d001d05a755d000bd6f02db40a1d7ee802d3b4574017801d5b414bc0db0e85ab5c2d5f6da0000b5d7c0075b6d000f6db7d5a0000e374c2ba005a74b6829d770006e8e5743da0beba002be2db402de16bdaa02f5000741930b0e968d3a03dae8001d62b3a7405743a74e01b603ef5d016ba0ae8b79d1d00015ba00eeb86dcd9541ef16a83da0ae8b4eade005abde81780754d07ca000e9b5a0f68b55d0029a1d50eaabe2da00077c3aa03742da077168b7876ba16be000382f5bc0b4e83a05a140,0x5a6cc934005aaeba0024668ae8034aef03bc5755d0000e9d775d001db745aef0003ae81ebb416d740380747685b7805e02e85e1d000006f82c6dd03745aeba00015d179da28b68ae057681ba28b40074add03745b6d0003ba17adb4382dae8005b5d00b6ba0005ae8ae8000aef03b45a050,0xb574034e169d0b3b7400075785d0acd00005bc036adb000e95ba00e9de1c0dd3a0b6be06e8be8006dd0aeabab450006e85eb6d502d0e8001be15d574c005bc05af05ac3f705a63a7430e8b68bc2ad57516a816aa8b476d02d000daf3a03a5a1d017bbaa82da2f5ae80e978a1d28006e85b5dd00000,0xd8c8d4363a0b2bdaeba005b680006d85ac67682e81d2e800eb74002da1ba075d003acd001df07a000ae8a1909b02ce091190aa56cc0d147c0ae8b681743b40f6ba5b4001d0001586809122095498eaaa8ab5bae8000b5ba15d5e000032c2d55ef8576ba003a2d03a750500dbe01d002d4a3a01740e9a0500,0x1baa6c15d33400ad5d0f99a3daf8000ead740002f8d005989064e8343a01d163daf857c00035697c007c75d01a65d01a69a0076a8002ba7c0ea9740ed74028001d775450a00b4db068df03a01ba3e65d06cf03aa0001dd505d0e00034a59974005b6815d00e959a2ba00e9699a00ea8002dcba01cba036aeba02ba7b403a0075d00002cc3405891603612c2824e981740c946ce1a1695d14d000e80e8014da00b12aab600179eba02b6e802e86e800d2faae8ae8002875ba2d5742815d16da00001743ae802e860ead3a0140,0x4b06ea97400536b34000d6f8056c3aa686e83a5740003bc1d1d503a5740016bb2b60b4dd0a03b5740b5d05a756db40001d506e815d5e00002b63b6e802da02d7405e03d742ba0006ead340fad74168b5d0eabab6db401780001d14001e9d2da6800001ae80eafb6ba007000ead740e8b6de0e0000,0xaf8574f80e9d0746d83daeade0001ed7168ef0f6d00e802de516bae80015d14d07ae803aba74e8bcea85aa0016d0003e3d3d7c0f6fae83ba1400ae874e80b5796baf00e96aad005ae96d03a00074b402ba574001ede2ba2d574003a73a017db6d00074bf80002d6e2d1de16da01d005bca2d778000,0x7aacb1437401b1d12c32cf801d056e85bd6ba0003b7d5ba001ceba07b68bcb56ba7b6874e80740000074e9b7a0b78add02d0036c5ae805a7ae2d7405bc15d00e01dbc16ba76e8bc28e000f6da0756ad5bc00057415d16da01f81d5a1780015d3a074ee875402d5a1da874e0e857461569a1ba1d70001d1d6ab1b528169d5b4007471d6d74002b630b54f69be0e978001415d15d1e80eade000365a74516d050e80]
private def ts4 : List ℕ := [0x1b5adf0141d6f800f3bef6da00073ae80eabbc15d002ba2d7707540ea83d7c3abc0281d6e803743745b5d002db780bce95d000075ba007add03acd002da0015d7401d3ba3a0f9ef00016aada74e1680ae9d3801456e817bd754ae8ae8000dd000b4d074ee68b6ad00003a70e968ea80756d7c00bdc2d2f1d5ae800000,0x696f05743aadd005742de0e8ea805741f2ba1d006c5745743af5d0007b4d002be2de2f7f7a800ae85bdd00b4002d3a2f179d3e001ba01d2bda741682da2d1ea816d0ee0001d7ee9f000e874eabe001d3eb5d0014d0b5f02d741405b5d00f9ef03de0005bc5b5d00006e82ba0eb0343742fb68b4168000e9ed740e0ae856e8000,0xb4c6d8575c0df1dd7a00a6ba0029add001add001d7c0ae8b7800b545aa0168dd01f740747c15d03aad9a000d0e96adb4002da16bbe2ba003d74a0e0056e8a0a6e8056e8a70500d960b3740074dd00cd05743e5e63eaeba03a77c2802805b5d000e01d9a0b5d02d6dd0014d0e800b68b6ba00056586e802f16a9d51e8df0178aeada000bc500,0x16b2cd003ae80e95d02c74ae82ba16aba002d6c074bc6803ab42d5a1dee803600d8f8dd002800cb0b4dd0e9740000a029af816ba1d574375d00ba000003ab7f0076b6e81ba000b56b740eba005ee80e668ae8757ba700e8e9c01eb7406e82d74000b5d0345742f28a000ef0bcb16d16bda000075007b4b0156da168000d141a002d743eb597402b757803a7cb54b55d005ae816b800007756b07f436c536b4ba02875ba0000074b55a80eba074e9be05a668002f3a6c3457c3eb400281be05a016bb403b5d00fed385e2d1d5005b5d50000056d800,0x1ba034add3a00b5d52e800ea5d077d6db40000b7aba2ba0f969696f5a00000ef0ae853a006e80003e77475d6d605755d0007bd82d5a3a38075e740fa9783a3a51681d38b68e0ae8ae8003da5e0b5f9680ead002f5e1eba07015f169d1f0b400bcf805a65bc1cd2ba282f3aa02de005a000,0x374dd17d74000c9a03742de3aa02ba2ba179d02ba16be00ae8016ba7016ba3ba0b58362da1ef0f6da02db416800a0b5d0eaf7c005ef80bca1f282d0016da1d5e5740005bc00003e2b74a02f2de005742f02b6ce002de5ee02dae8074bd4e9f0f82b740757802db40280b4bdba0b78b56b8000,0x575ba003b42ba00dba16f2f5001963003741d5740574b5d001d0fdd005e1d2ad070362da1fad5a02da2d2d7c02b3ab5d000b682da000b685abdf003a9a15d07403d07a681ed003b7407c03de1d1f16f140b4179685743d7415d16da003d3415d15ba00756adbcbc3a0002f2db5d02d0017bde2d7c0bc501403dae801685a0000,0x58da9a0a68755d2be000075dbe006781d2ba1d5b6801f5b5d000ba0dd0280074b6f03a53781de280a5ba005d076d1416de28ae801db680b4281b740dd37c5bcea8000dde1680dd0b579c01de169d3a05e3ba0f805a74e80f803da740bc16f7402a801ba3aae801d3a07a594068074005340eba03a7000,0x1b7c0add01d5a747685005668179d1f16d0bc7774a28006dd02ba5b5d00050e95dae8038a00aeda017d52d2de168017af0e9797de05e016f001d3db47a05b45a0007ae8000dd15d0ead7403d500f696ada2d02bae805aa1405b685bc00b4dd15f00b6f0016abe2be016de00ae8b78ef8bdc05b47bc5e01696adb68003a5e2f6e802ba00b5d1df0005ab687f403de2da2d02f5bc05ee2de001c00,0xfad3a3b438bc01ba0b5d015d00b554b4e9f02d7402874ae8374015f0745ab56805b400aef142d74074eda00ae95d015f000380ae836ef80f683a1d0f5eda0adba000b6d02d16aba05bc0eaf502801d5bc0ae85ab79f1f816d16800b57da0381e8f6d0000f69eba1f5e005740e00b6b52d2de0e8005a6800e9dd5b78000,0x1dbe5ae8007ed74015d57457475d03ba3e0000b6a87b6d005742d51d3b40b54007a3aae82d574000007aed057474b6874b683a3a00016f07400b5d3d75d0000af8b6856c01d7abba1d41d5a1dc5ea00edd6b96d0742f700ae8e80b541d7746807ae805bc5b40b685741d505342816d1417ad2d502ba1540e869d74002db6805ae81c1c05741d6a8000b6d74016ba57c74705016b816ba000,0x3b5d00dd15d15be06f8be8000d8ba1db5f00014ba02e86dd0b6d0003b5ba00755d768015de1d2816aa95d0aa1d0e87bc0b4b785e1dc03a0001d57682dbdd2a802d1c05ae828029b5d002d7c3aae83a5b41eba00015ba0b555d0003ae815d72de07c00b6d0145eb683d7400007ceb7c07b5ba02f3af81d7b682d6ed001c00003b5d016ba2de16ba028015ba0b55f0b685b6816aba2f5a3ab68002db416d00002ba00ef0741d00bed3a5bc016d16ad00e8016ba15d169d0005a2da16ba05abdeda0140000,0x2f1a3b4016d074ba00eb74015d0f9d28179d03fa000536d003785add01b2a9d074a5740af8b56814005b4e955d0016803756bde001df01ef005b6d3402db6da00007ae81b1a5ae80006c0f5d15b65e5e00bc001b3a9d074f83a0bc755d2da0003a3a1d5ae85b400576ba005ae805755d005e014168e80017a9add00075d07ae87d4d13400016f3653407456e8000acb015d7b7bba05002f3a0003ae82daceb857680014b0566cc2ba074e9d00e8e85eaeaf0002d7430e0565ae800075dd02bb4b003742ba18e8742decd1ba0015d03af6806800b5d38003ac2fea0ae8bc0000,0x29343aae81ba1d3afc03a755d005abc3e34cd005e6df03db6ba000071694e9d0c57439b0bc3a7c2d505742af05b42ad5005b6805756800f96d02dbc056ce00d9cb78b438b405a742d0dd0000001baae807cadd0574574ae8057c001da169ba0f5d740005d07b6d002da0757de0b68016f1d00b4001d1f5b456e80dd0b6f016de0755d000017bae800000,0x15da5d0dba0002581f29a7c7bc3a6e8bdfbc00000b4eaf00adf075eeeba001b740dd3ab7800374b5d2800e9df0074b4b568e83a15d074a51697bd0000e8000380ae9a00e95d07681d53a56e97801de2d741f00002e82f3f05741fd1695d03803d2e83b56800374eade003a57474e8056c2ba02d73a0e8e70056c15b0668002de2b60740000,0x68cd00dd05bc7ae805ab6816af0b5fd16be00017af056e828016d16b87e5bc5aae3e5a2da0e00bc3aae81796d05005eaf800b6daae00701eba05e5bc074b6abb405bc00a07bdd005e7474a02fbc1d0b68000aeba039f50ed141d3de0abd79c1d8cf542d75b5d001e9d551d0e9d05a74003ad7a1680ec656a16badae8007451aaa73a74002ad5a1683b296855aa5a1ba0e870159942d2d5a0574002baba0eabe01e800b00,0x5668ae8b4eba0b59340068016d34052cd00be0dbe1d3aaf80015f3ab6d740000fad7c02f1c15d16de7474e0057402d6e80000068fd00003b4575cbaa1baae82ba00014d3402e829a2f7ae80755d05745a0016f02b3406e819a16801b0d37c00aead7c003a0007474dd057c7755d00036a4d00ebd7403eae8b6802ba2b74050eaa801df0f5d5b400b6d01c5b451ea839d2a8754000,0x19618b32e802d596e800065ab34001d1624a03436480748809332e0b0682b2969c66ba000052f80ed7400961d57c0eabaadd2de0000b79f7816d75a000ed7402bab5ba002d74e8007b68015f0af6dbc00003ae80000d2800d56db334003baecd05341aae9d74bc0e8015d2dbc00af800000eba00004f05adb1c004b075d6e8b68755d05745a74f8000001d162b7403a169b40000743345e2c56a3a3a0742d741c2d500e805754ba03ae82db6ba015d16aba0b56ba7a00500000a6b7400a07783a006ce1a57c05bd8c9602c36ae828603a0003ae81d00015f15f0cb74016b63a02bab69ae8000002ba3a5b6ba1d003a70cb075d2874a00056c74eaba03da00ba1ce9546800d280003a36800,0x6581a17401d65f002b743a3ab7800b5d0178a5d029d29740dd0dde16800aedb68005b455016680edae800ae80000037434ac9a0016b7b78179f382fb7ba07e2d000003dae9a0fbf0000019ae8001b1d2db680acba0000a59a00d960161a0dd507403740074f86e85a74a7ae81db7400006868b6b74015ba15d5e00b579d2f0e96dae83a000ed74000b78ae87bc001d2db7800007bc3a557437c007cb7800056e857c01d3a03741b3406b7400ae96d6e8050bdf0003a140000,0x1d6cc30a4e99d50e803a6754e99a01d02ba19d5b415f03ab6f007cdd001d574f7dfc3a7457405e5a3b7403ab6a81d516f0bc00bcb545aa0000003aa755d07b6803ab6f00074e8743a5ae8077cfe80bca5b47b68bc02ba179d29a028ef87d40001b07c001b19a2b7c0574019740685741d19a1d07b42da0bc5746816b805bc55e3a0002be032c003a33403a00,0xacc6cd45aa745ebc5e2d2da16d00056e806d4ea82d3a1d3a2d7400ad8b4e987c01d71fbd505743aa0059874aabc2dbc0e0b4aaa00b68b4e8b4b4a02d16ab81d5a74b403a1d5505b4c2d31b1b1c5aa6efdce80b5554bca1d2802b2d7140d96947271781699eba00bcea81c16d3d34005652f02d5145e742d1c16bda2d502dbc02de02d343eb401d7b5c000,0xa4cdb1603b7407e2b36680b56d7015abaa003aa0dd3a015d143bc2ad76df000f4b578006e875e80e8b58e5a01d53a0ab69d541683a15ba906803ab19aabd1559543a732c036b42da1da05ab56da00b568016af5a05a00553a4339d61475a034b41468e80d3d7403a03a055a73e16d0052a355362912b8aacd42c29d01c5856571d1a0365aac028e0b43aac7402d0,0x1b11520c4d0058ca2c1ba19a01aa4d03742b7405b5d00b7805b7802dae80a0000d3343a268366816d0000b4ed60740acead6c3400a0564ca16bd075cf4a1d2ba0502bd14015a858a4ccc2c99028add006db3a016dbf828003a759a06034b4b050016b3aaef80e8006cce9864cad45a1d0594b4a2d1680514b374032d740341d28b5c505742ad5ebc0a00,0x2d3566682ba2adbc015aba0ae8af6ba000740b578abd8a5d03b45ee85005a57ae828b5d01d05b45016d16de028f40ea815f1daba382d740b40e8b5ef052f5a15782be03da2da7ce80e802ba16ba7016f00dd000755ba03baef80bdef1416d16aba0516807aa056f815da02be0e9d3741c0e8e8e82c7c1f0001da1685e7402d3a006c0ae8ae8b6d5003e16aa9d56c74056cb4159400b68ae8053a07a6cb433457c014f68f682d5741d00bcab43de3a0e875a0141dd795d0740281d2d2d50169ebe0ae80168b4e8b783ba7400b40e8575f0057a6829a0ea8005b42f3e1d02d0ae958b4003e5e5eae80f6f03a74a05aa000,0x2b6580b4eaba1bab58074d8eb86583a0bc015d56c01f7b400000e8694b606e9f01d3ab681d3ab400001d5e4d2b601dd5e1f9f280000dd0f9f68005755ad503a2da1ba2ba075dd1d00f9f2ba1c000158f9ba0074e85743a3a5a002de05e7a2f2ba002d5a07a0be875682d2ade1543a7001d3a0eadb4003740bd86d68003a7474740dd06c00f87474a0a000,0x5653a743a1d5a01d075474f41d283a74a00e80e8f815d15d6000d16ba0ae85ea0073b741debaae80074e74eae8003d0f5d0eaba0002f55e7aa05aee5a56657545516d502f1d52d003aa3a6bd43aa0b6f0a07a074755794002ba002ba1eda0f83aaae80ae82d2de0e83e0b415d50b400d8dd03416be0068dd169d5b4000057c006e801d0,0x7c6ac88636222a33ae6628644c66cc5323333650aac6d83a0ad86e86ea96ba0af8003ae81400ac974016801d003ab5f07568b419600016bab406e85ae874f87ea01e80034f4347c0aceab7403ab4e9795d0eabaa07aa00aae8e9da005000e83ba58057a5aee81681b37c0565a740fce8700eafee8002fae80007401de629374357c51c02e8beb7400064e9d1c1d336656e2d2f3a01e8074d5a8ea9d05a50e940d996871d3aba0016de07543aaa0000,0x6586580c9602582f802b3c0126c19a0d36c01e9960dad03ab7800add0e9d574003a74f6ba003e5a7c001ba0e8d1be5aa007b5d0016be007a00d52da16978f801ed16f0003a2c6582ba01cb2d0e86874b6ba0057c002f3a3a280ae96f01436f43deb401d3a0e9edb40070e9d43b780178ae8a7c7450b4a2d0140,0x5aa557c3a2c7474ef8001d2d7470acf45aae80a3a3a16dae82fae80002d57001f8ead7d5d38005ae9da000ae85e5340b68502f0e07546ce5aeab80002dae805add00af87bc774e8074e3e5002da3f3aa03a5a1c5b4e95d0f9e80747400002ba0f80fbf0076e8f8dba05754000a7403a5a3ab6ba003a5e1c00,0x15b3a3405a7ce82ba1d53415d0eada68334068ae8000000c96038a680e9ddaa0eeba000d99969d7ae80069d3340e8e82db5d00000ae82da02f1ad5b6da0cd015d3968003aa3e5e2be2da15d005e029a505ef80143a3e5740e00e380eb8a05a076986eab668000b5415d34032d5751401dd50e9f0a6b2e8016daae80b415d3a000eb7402dae8ad8365740005a680000,0x36e80cba006b3c05add00e9fda5eaede0075d6e8002dae00036e81417f74537800b4b5782e86df0b4003756af57c005af837c07ddd1d3d742800001badd001a1a00b5f03de5e001d0016f36683a3a00001dd1a1f70003a5a5ac5ab6b8aea9740003abddb414001f3eeda002d37800d8ead5a7aabc00f81683fae0b6d0005b6d0007c3a50b0b0acbce80f9edac0be80057c381d3e2fbd6aba1400e15c058c58e8a0b29d28e96801d9a056dd00000,0xa6d0374adc5ab56f3af6ba05bc57681da1d000015d0000050dd3db4e005534005741b1ba01e97401ba0eda01e341d36ac16ba01eb0ea9f505745eb68b40005601d6007483a00732c1d5bc02be1f375ba01edb7d070140002c2d85755d0002e82bae015be3a65b4000cd280d0e9d0b6aba01c5516aba29a00000755f3e006abaf80000,0x5b45b43e1d3e169ebbc02da2a8b6daaa0e2d74002f2baae80b5d0ead00b5e8f5c07568f54000281d1d0b6d00b56f16bdaa1c02f5e16da03a516d0ae80515ba03a178a2d75405b47be8057aa0e0adba96abd0b5c2d00ae8a3aa680e81d0eaf15da02db4016f03a1f9d5405742daa01ff0b685e1d57c00000,0x65b03aad79d00d969c5a3ab40eaba01d3a2ba2f02d5aa7bc16da0f402ba3fa05bc57ea02d057785b4070016de7400361d1d0dd0e815be16d01416d17baaf8057543d5745e00074edd02d05bc016ba0ef80e956f0015d15ba17d005fc70f6a8074f85036741b1d1d007477d0015bbc016f3ab68001696d5000,0xd96aba0ef8074bcb78a2f00dd2d5015d0e85b45b402c6c2d60e85af8e8e8002d53e5a003a5740a2d53400b6850e940b4bc5742ba00e8f87405e736775253a1e95d0b68b40178179781ffa0e5e05ac1cf81595d1450d9d002bbdd5b40000f406d8574a02da077477252b29ffaa00a16d1dd14ee83969e85ae800ee801e9d4ae80f807aa00,0xae864b02fadd05b781d5eb5c00005ae80e9fde0505b6f00aef05bc2f05f5d5b416d0f82ba03e70e8016af2d52ba29ed05a0016a816b7403a67453ba2f17bd7407ae802f0f785745aa02d7400ae85a16802d7c016fea15d0a0381da2d507400bff0168dd0ead7b78000f9edbc0002deeaf07b6f0700000,0xb3a15f0169d3e03eae95da03de2dae807ee80001dde2deb5405b682f017ad5756d3800bf979f0a3ba0016abbe1f5f4002d5e01796de02de2d5e5aa2f515d074005742d740b415d074002fae800b7aba55a016ad00700768b5c1d001da05a0bca58bd8af80ae85743a740003800e8e85bff00757af2de179ed005e5aaa05740015d2f0a2d000,0x3a6dcb56b6005af816f07578001b2b3403b6e8057c0eba03b43f740e003eaf815b5605633aaa16b0a3415e9df3da007a006ca516be0052c29781ba0e978016bd1dd0ad836b40b785e02d74f80bdc00b7857402b72d0bdc005aae8ae81d2fa0178b6f03abdc002f7be800574b5d01d2f015f00fdd2f01c0,0x19a5ae8002c7559740c03e3341d5bd7bde0000756ba02db40e9ef002d7415d0b78e07b78007ae80b45742f003a57c16adbc0b6dee80000e8eade016baae8002ba003a074e82d17969579f0bd45b45a285741d03ba07038b6d74017802f001d6e8074f6de005e7b680ef8bdc00e85ae8755d1d002f7000b6d02daae815d0ea801c057400,0x196220db30516e80dae80032b4cc1b1152236622ba0e60b6986cdd9698b681d00535b005ad83aad801f2b62d5a3e00b568f8179781d3a16d03f5ef45aa000016da16ad2d0057439d0b6d00bcb6d07b57fe0005aa02dae8016ba2f016d16ad3a01d57402da2d5ee034fda00016ba0000296c00b6c059a002ba582d74005ab6b416de000eb7400ee94d0f9df2d00057c5b681da15d1d01401f5ae8000e00,0x6d699d031e15d3a28a06ea97c00a59a005f06eb96db405a074ae81403b781405ae8ae86580e9d074ceaba0a0e9bd77805015f30f5db5d0002bdae85073bc2dffba01d374070000b5d03de2d01eda07a0b402da0000374680069d0af9801d3fea06586680e96de00ea80002c589d303d22f55ac5b40e8016674c5636a1b3d03e2d5a168e945a0fc5a001ba2c74a005af8757af5002de00bed0dd00747416da01d005a1b41de3a600ef140bdf0b4dd03805d0b6d00516b7401d37b6db6ba07474bd4a2d1d0a5e74b45e000000ea02856740d00034ae9815f0eac741d016f0cd0b6d0074140,0x2cac2f5a15d0193326a191a9b31aab2805745a7785bdc002b2d8374af8000dd15d0eadbc000000ea80e95be0668b6f000ead7680add076e8741eaba2d5a5b400eb8002daf9d005b683d743e0f55d16ad05aa00b5d0e8169d382da2de074bc168005b5d0e80362cbc5ae940074eb5eba00bc03a7740e942f006d5d16ba007742f05bc5eb7d002bbc14707ae8740b45768057680000,0x3d2419016a9a500b4e8e852e80346d85ae874016165a2be00e95ed0a0050ead2de0f816f0b6d003e3a05e57556ad05a7477c574003a5a7a7405a57416aad016ba145a0b55d02d5516a8b41796ad0bc0b5d682d1400b680000edd355d00668755d05bc5745743ae000000246655851d015966283258b3a01dd0b5f03a07e1f3e34dd00002b6a14ee8eaba02f565807c00b7874aea03a5ea1d00ea8bef7b400bd5d969dc3b38064cc5a8337c15c00746aba000e75d000,0xe8f85b785bcf94001b2ba07434b781d2da0b4e850002d54b58566cd403a55b42d500ae85e5e0ae8b6815d0bf8017ad5e05a757d002d01c5aae7e7a2f1c5056aeb5c536ae75c50ac6c37745036a575ae3af3bad51f82d3e0e3a5a00ae85740e8ae85505aab43aaf145741ed03ab781d5b4002d5e15ceada003a574f805aa02d5a15f00eab62d80039d015d068015abd50ee855b4074b78bc014d02d14b60d9eba05bc0a00074aa2d056ab5c55aa75c50ac6c377c5056555ae3af55aa2d05a7c3bba5007ae81d1ea82d5a16aa8bcf6baa003ab6a815d14b540169556b3a805b6f00b4ae80f801d5a0dd00e9dc5169d50f578e178aa159ce8f45a5756ba0001ebda740e0f4b471d69d80ae83a05e01d2a8b40,0x7adf81ba340574b781d56683db5b0015baa15d5057780f6d0f80000015d1b1b282b2c2a803a36f8015d0ae814b0be8743677c17d6c0a001d3a14f95d0ae0003ba2b2f8057578ba1ba5a3a0000ed1dba74f8e968002f5756d00fc073a0000acba01743746cae8d00000d9b2d1d01d0d06457c001b0d20add0cd001596aba0a2d5abf8282daa283aae80aae8e8e96ba0000e82db4005e00014,0x5bcf858b740076ba01d74076d7400b6daede015d574057c5bc3e17bde05e02baf5d0016d000003af5dbc02baae80af8b687cb5d01e80b6f016d0002d7407c740f96d074ebc03af780eadbc0001c02f001c0bdb7400aede0169d00f5c03a680e801f77456fbde00001340074af83b2f801d0a5d000746e8ead000,0xad4d968b5f00aebda7eea94bde800002ba756da000ae9fad3a778075402d740bc5e16f0bc380b4ab40002d55755f003ba367401d7bcae85e70005b683806caeae9d5b6d02d74df00d8b685005e34a00002d1d71d1a1ba2dae80005742d740057456df0057c0e8ebbe0074743a1e8003e3a5a074b69d61680000ad858d00a68cd1d57c0005742d000b6d00,0x19240aeeb03ac326d403aa6f000aad6a99a00daad56a58a0adf016d7c00755b7405b4eadb6816f3c2debc0b4e85eeb40001d0d3b40000057c2be00005ae8b785e5b4005b4d005f6ba002dbc5aae8745342f3800016ba05bc5af5d2dae0000002be1d7b474acb5d68e9d03a7780075400074ad8e80007c00,0x1ebeadd01c006e85244d983264c2a959d3550e574b5b0bef0000056c1a0b05623a70f5f00ae81ba03b51d0ba0141a0050b6b7400756d0515d16b800ba15f1d29a0003add00756e86f8dd0e0005658092403a1915666064cd58ea8743a2f00ae8e8d8e8ed002fa68385aae8394057ce80000244d898a44d9aa80768740e95ceba19a0057aad54a7485ac0a74e1d1f00ae800016a49b000,0x3643566490350e80d974056e82b342baaeda0002d6b5ba000ebb74ae802dae80bf8e0f7801ed742f70179eba1f81d16f3a075683a7c5bc000b457402be285f4b78015d0755d002da1579fb8bdc16ba51dd7db40a0ae875c00e002d3be5757801696d0ae83aa01faf0bc0000001d09a1b2e816d6e81d3a00006e8adde05b5d0bc0015ba2b741dd57c03747bc2d7415d16f1400007edae8007785af85b5d0002ba1eff78002df7807bc0005d0bcb7ba5e0002bef80503eb400f6d7407b5f00af8b5f0001ba16d5b68005eae85b68016de003a02d7c0000]
private def ts5 : List ℕ := [0x2d6064aa5a5a2aaba0b472357ae19283ae74e80e8b6aad74178502d00d8d0e83666528ee68341a016a85a2d2ad0ea683a01f0ae8740b682f05a65829b332d0eb8bce82d028016b21b601596874a4c6cd41a3d7402d3f00acab43a5b40e9baa03aa00064c66683a036a55e5aa0742d2aaf05aaaf80500,0x1696d15d003a7b40ee98e9ea8f400b58a5ebc2bde1ede03d747401c179e8074f857bc2da0b6f0505a5a002d616f01d797db6d05741d002ba50eb45005f5d074a000e96dae0e8af80ebda5743aaf80003aba16d017ba8001d2d77400add00074b5d0af9eda1c001dd02be005eb7de003a5b6803a0740f7871a00,0x1dd32562b56a0017c1691b305656a1d572d2d1547742db402aa80f6a95ad7402802b1d552d3ba0341f00bd54b4b4774e0b4a02ba2b8da9d70b685e774e85e2f07017ba0145ae7b6aa807c754e0beafb43a05ee7000f685363a7c074b4ef829a03aa381d5e1d0af8074dd016ba057402da1d0057429a00d3a0ea80016ba0a5ee0b47455e00,0xeb603af806af6159969f8b4b4e07a14003aaf8aeebda01d007cf5d0145b41402b616de0743eb5d03ba1a6e8001c0be9a0d28015d0a0f6857565e1d016aba0e74075405b6817ad0bc15f0740039d331d2da0743a03b0b4aa5a5ab415b0743a1d52bbc02df79d03a00005a5aab42de2de005bc2d006caa7aa057e5557542be740016af074b5451685a016ad0b54e8b4e8bc02d5afc15956da015ad0e85bc0b4b6d5501d3a2f0bc5740000bc74673a3a007d6800,0x36b540ba07df00d9d36440af8076a81d1f1f05aea875d00002ba2ba0b55b500b30d9314740f816930dd01d754015d2b2e8065d03aeadae80000000a681b2d8000ae85b4d006d8e98ae80654646c51ba14e8506959e00b400db178f8a3d280702ba0003755da16ba2974005a5e7658ae875d2ba0000075d03ab6baa56e81d000e8eaba02da74e8b54394168003aa3a741d2f0e83a755da003a5a2f057438028af85550003745af807ede005b780e83a7ae8745743aae801d57400ae8500580000a5800,0x75ba016ba3db6d6c00000f5d0347c15d1685e740ae85aa68179d3e017b87ca02d2d7c280016ba03ae3aae80ae8756d7000e9d0b5cb5d682d7a02d5a2d3a15d0e807a74bc3a5a005e7e2d52f2d1417da03de1ea8f41c0fd782da28b4e3b5f016be00001799a0fd6d0eda02fae8500383fa76876ba005f5d0a000057cb4add0057545e16da03a17ad2d0e94051405b4edd0016874b5d00dd0e95d000b5d02839db4003f5a74b782faae87400015d0bd6f00574000,0x7cb6f03aadba0eba00074e8000eab7407569add0076d7401d7b5d2ba000e800007fd7400e02d6e82da2b747f6de0003e3b780eb7803ae8178000eba037456e8bdd740002ba7c75d0b54e95d00000fad74e85743ab6db68a00001d5d15d03a5740beda02df6800003eb6ba015ed778000b787400003a1d00,0xcaa9933602d82d809a19a01be19a0bdd3a02fb780005740d8ce8d7400c9d56dd00068b2b7403745754d001eba3f05e3b417d74000002ce9b6c801b20d8ad8a0c866c8833287c2d551b2bd15455000029adba0002b345f6d000a5b34074e5d01fad41aa53e3aae807782da00000575f00757db4d2e80000eaf75fb78002be5eb5d000002daaf8000af805354ba0dd000000,0x7547683add03e01ba1ba2bab6d000ead0001d74075d15d0747c7685a00000ed3c0dd00b7abe3db7ba5b5d00b780000b6f50001dba57c017943abeda0000fd7402d74016f7fc01eda03ae740016dbff00005af874ead2d5740002dbc2ba0eba02ba16a80ae82ba1ef00001742ba0ead740143ab5d0b401f03a77780003740ae8756d7b40005eedd0015d05e3a003bc7b5d01f003ab6f0000,0xc9b0783665830f819a0cd065d05755d015d178b07b5d00ae9d0f82f3742bab5d000768a0000000b615d5745741d1d55a15d7053e0e850000dd058e8ae8ab581daf80b7abe2803a5f47bd402f050000a5d1a029af95ba0000dd1a02c34a680b5d03b42b7402ba1cdb155b0e81b0a6860d8683a03e5ae9d01d1d1796d05a001d346e8001da1ba0000e3f6f80ba1fa00edd574500fd1d40ac5d05743a6681fd7403ba774e0003a774019a0a74005d0ae3f74bc00007cf8000091d0347c1ba15d7400de0eba1ba002806ba0503668a1b1d5740a05bca1d280036582836ae48340342bee803a3742f6e803a05a3a1a16940000,0x158cba01d61d132c57415be074ea80bc057540b6d01d75a00b6f143de2bdb5ba001d5742d7c002db406681a5ae80f8e96d70005743d00d86c3a5a74e8057405741d5003be3801f53474ae8bddf00000159d3a1d00f5d074075ba000b54b5ba007b583a01d3ae802dadd0500a2f74aa1c00,0xf5b3307b6abde0058e8adba00e83deae802d742de34e16a82d2d50050e9d3a056e81d5bc02da1e8e8bc7a5500e96f0380002f5b5d0ea874e9a002ba15d0e80017aaab0b68037400ee9b51ef15d16a82d5a2d01d750002b2d3540d41d1d5ab57ba161a0e9683743ab40281d3be0a0002ba1d5a2803a500,0x2f1ba1d56e80bc7d6b74001ba3d2e83755d00074d07b6db78005af8002daf801ba143a50006800eea9a334a0000df14f0a6ba00076d0a003ba2a856666a75aae714d00d95d49d43ae190ebba003e16ad3400aed2d0147aa5a1b02af563a0e8ce83d0e95d40e8ae82b7414005a55168bdd0681d0bc48075d0e0500,0x1d366c0d85a37437c03603663a6d801a5745a01d12d5a185b4057c2b7401d5bc0bd5780ae802f2d38b5d5b400a2d3416d00ae8e80e9c005efc71d0034f40b4e8a5b451416ba0be83d51de0e8e16ad00eba01d5a3743a7400168b4039f016ad0cbc5e068eba2d3a740009600ad892c0075d77c163a1d1a26800002ba14d069f002d740b696803a550e9f2ba003a3a1a0000,0x2b1b0165a2b2581815965806015d15d051d1d03a3a074d6a83a75eb6ba000f4ae85e07b4e817ab741680057c0e95f02874aa03a3e0aef9e83aa00ad6a875d00a4569a85ace03a707eb568002b61d0e83aeb5596940eaba0057429d2def80007e2f6e80b4dd07aaa05ab682800f41d19619f334523a3a5740006800,0xf4ed07b5de016b7540ae8bd43aa007b6a8bdcbce8702ba1d0b6d2805b6800000dd50b55f15d003a745740755d7400b6d7c00ae96d574001fd7407ae82da2ba005f683db680001dde2f3a5bc0f6a8005bc16f05740b687000b6ba0f5d0bdc002bbc0b7805bc7b5d000574fef0016dfc00007d5da03a1d57c05e0005ae87c01b1d1785ac7d40e9696d14d005a3a5e03a3a5a016a800e9df00e9680747c2da0b78bc003b457cb68000,0x1b1a168a780b5d2f5bc03aa003e5e16d05eea280562d72d3a2d00ead0b785b4b407bc2d02d5a17bba01d5b407545aaa05aaa2805743743a755d000ae8ae8b5edf40002d3a741df0fb815d0a7438f6d000eaba03ab68028ae8bc2d51fd3a3941fd3a39414874e741d017d003ae81d1d2d05aa74003a5ae803a00,0x755d302ba19be0f968e96db540001a0bdeba5befb400000e8b5d05b41d2f3a5b42de07bc5b45aa05b45ae1782d5000b56968005b42d2ff6968a01d1ef0f43a7705742f71c05b7817978016f7cb400bc3a5a0e801ed000f7baa0076a85a6e874574006e8575d00f682d5743ba00f5d02a8001c0,0x1b741d3aaf98007ae9874deda695b740007bc2f002815b1d60ae83a2de1d3aae80179d3a2da2d00000a3a51d2aba0cb0b6f0bddd02f7515d074380056e8ae9d574000b5d02f50038ae85b7aba000b785a503a745bc2d3a0002d3a01eda15d05e5ea38ae85abc00002ba2d7415d0dd03a0017d74af80b685741d0e003745e01dae805741d29a05b68b6805742f28a005afdba00015d2ba015f00747bdc000,0x3a5740eaff6daee800002f365b68a15b62803741d5ab5ef1d0000e802dac50b559a8e5a655ac3e1d5ac055a7c5f5d0003db42dbc3de1e80380016d0a7a5a2f7b78500b41ed5e0e1dd5740050056dd00ead5e5e7af9680bce002d7b415d2da0000b5d001ba16f7c74003df5d05340b68b475001d00,0xdbd57401d2d2da16fbc003a01d29d2d74005ae82de02b6e802db40e06e85b6d002d2c7741d001ba06cbc74dd00003e3aeba000bed0b55d0179d3a074df02d500ae853a140005743a2da2f3eae940075ed7d6d000015d15f15b06d683a1c0178e8ef8b783a2d016ba005e2c00acb4f83a5000,0x75dd29d5a15d16ba015d0af83eb6f2f2ff78b54000e005ef5d0bc501d5e0b4380169a05742fae805e00015daf800b5d2ba00755d00eadb5f0016df5d000aeb7400ae855e000adf05eabc17aad143ea5550b6d00001fd2f1d5b54017bd742da0a07bc1f01d3e1783a01416bdb4016f3816adb7800eafb4005b4515ef70beba016de282b61cb6d5055bc05aa0000,0x1b1b70eb9d57403a3a3a0b6d30074acaef0503a6f6de0dd17d0068ae87ae82f3a75d000f785f47aee855017afa06e8007ae816d516aafa2a817b9dc5e550169a02f3da05e1681f5a140ef8705e74000a159ed03ba7c0ef6ba742805e00742d3a1c74e7000169dd0b6f001d1d0b4d95d01a5ae807ce00574b6805a7c2ba15d1d1ed7400b6805bc2da280b6aba038002f7cff8015f0ae85ee0036742d0574bca685ae81780005ae81d5b6805aa05b403a7780fb8000,0x2dae9805f5d0c0ae98755b2ba00ef6d503a5b6db6f00016d016da0bc016802f52da2db6d5b680000a1d2ba05b42d03e5eb785e70bc02b600b405968575d00002f2d3d3740b56877c3a7c002ba1d5ae82ba000ae87ebd5d1ef015d1ef05b78141796da02db40001d366c168003a55b45a006e8742d2d341ba1ba01f33400b685a16d01f00b4ae83e07c680178e9d6af2de01f2db403a702d73a0016960016bba7000,0x2d3e36ace807deada2be0001b60ed05a3ae2d3a1d57c01d2f2f05b6a80bc05a3a5ef6bdaa02d7b5416a81d1d1d05aa2d50006e82d7b6f016f1def1416f1cf543a572800014ba036e83aa6875400ed807c6e80745f43b40ed14000565a17978c16d0e97db402db6a96aa800052ba016a9eb31ad500e75685aa74dd015ad16ad7400056a3a516a96ab8b55d00500b402d1d30576bb5d0e855000295d1a00169d781f32da2db5f00050d95d02ba1681f2f5aa0bc0e801ba0e9eba000,0x3658297401ba15d3a02bae1d365a3bd000dd0dd5ae98003755d00755d77c017b745b55d0005f6ba005742f3a7c005e747568003de57402d774e8001d168a00000b7407baae800374b5da00034ee95d2ba0001ed7680168006d836c00e9ce9595da0a00d9d0740eafaae85a7c3a7bc16d002f7a0015db402b740e8757d00b68aa001ed3ba16d0b6b3400001d5e16d05a7c2803f6ad000bed503ab4002da3a56a3a5b40af4001780b579d0ea81eaa8fc0,0x5a5ac5a6c6ce81da002db414b7401ba2a81dff68017ab8740edbc02d6d816ba0056c6e8700747cb6a83a3a3aba2de03e016f17f505bc07556d142f3db6f00070ab6800fb8000380f69680ae83a0bedfc003a747b682f00179d1a2bb40ed1780b400f8074740e9ed757ba00000016bec0140,0x74a68757b7450fb8a006582d1d5b405745e6e85057680dd0e80560003b6474c0bce85343aaf801d3e1ed74e02db79d500003ab680016656169d0a1b3a0d2ab743ba74bc5e01695d0374c1d0fb803aa0000aeb9d1d2daaa01402a8016b7400bc740acb2d0036c1b734032c3a3543a00b78740ef87c2f7ce694e800000,0xc9a01d3a5aed1d7005e5943d57471d2f2d0000ed946e8ae9ed000166365516d1d3a074e800b5d501686e80000a6db402da742da1d16805a742d2da000f9d0b45a3a50e83a02da156a8a1d3f28b40005242c0d8e86e9d0752c6e80e8b1ba1d57c01d2d0e874015f385a0016b7c05a0a01f36f80e80bdd7ce8ea800015d500,0x3b429b56d82be0056ac2b61957b9dc15b0cb5591c286680ea956955d5aeba0003a03a8740b58b42d52baa5ef815d01d2a80bcf034003ba05b43ad28a68d97816bbe05ae814f8002d01f96d3a0503a3742ba15f0b5ba01c00e9781d5b6d500145af80a01ed53b3ea15471deda02b12d331599d52c140b68b5da00068e8a282d61d0b54bd5d015d005740740,0xedaba0b68add03bc56e85f78000037456e8575400dd0b5d17816adf40056e816ba8056e8ae803a57416ad2ba0016d1d5ef4f54038140f96d0a01d74075ee05e5efbda016ba0000f8f8b57ad5a01d5b415b1d015ba680001d5740e05a00b475780f5d501f1d603a74002ba740b5c0575d00b42583f40dd15d7003ad5d140d9a2be001d7ac5a5741f0016b0adb02da02d5e5e00ae8740074f83a0002c74e9d57400eaf5eb4001d1f0ad5d007e03a00,0x15d0aae856c3daeb82db5d0007a3ab71f0bd79e8178a0b6da00b7816d1cd0b6d01d002de016b800ae803ab4d005af80f9f801d57405b416d360743d6295ad50e82da075685a77bc2f5bc0002d32f515d034b5ba001d695d1df00f6d05e5aa02da005e3a5e015d02f5eb4ae95f05b40000eaf5ef4003ba1d002d2d2f5aa000b42ca00,0x6c5d0df003eb601baa0b583a55140123e6bd43b2ba28747a74bedae8000a2de000d943a653477f803a2f001a274c17d281d503a5bcaa001d5add16de00038ae836eabe0016959ad2a874a1d1d0741d0b4aae8e1d72d15d0bcb4005af800b4e8eba55001da003d7cb6d0001cd1ba01d2d5e70e03a005a02da2b9b600,0x1beee805742d7668add001d7bc03aae8169b6c02da0075ba0000ae87b680f40015d0eeade01f0eba0516d5eb6b800aeb803742ab5a1d68002da1d6b606800f696f0f6d316ba001dfee940001ba0e9685b4000bc695b1a2ba2b6c0b4e85a3aae80b6ba0005742ad03a0057474a05743e0dd02da2dae05b40bce000002daed001d5b6f6e801d2da680e800001ae800,0x2ba7c15d05eb686dd02baf5d0e00f8016bae800fbaf6ba2d3a57402d000071dd16de02d74005ae85ebdeba00017aba16f16d179d007bc5e2ba0002da000017969202b628e959a02f6f8003a3a7af800fadae800bd5d0003ab5d005a74000af81d743aacd007474b4b5d0003a5742f774ae800bdfda03db416d000000e8e8cd07def00e8e940000,0x3742db6deb78a5d05ee8f805b6ba07c3a0000002b755d005a2d82b6740000058e852e81d7c33c3dae85f5ba0000006ab74f80002b742d7bc005740e8fd2da1ba00000575d007475d01d0da8fd05356dae80003adaf806e83a3ab5d016de03a5bdc16800000ae8365b437401dd5bc07aa000ae95d1ba0b5d01d3e16a8a001d3755ba000000,0xe94d03a36682da74b474000a6be016f1a1a5b5d000057434b4000acd943be2de03ab6806d86cea802d5a3f57c5074742f7003a75e0ee83a35ea169eda02da2d50000b4b475b43d05aea8742d01d52a802bab780700f46a8f4dd06802da2d53bdb405ae80502f3a1682d2d53a140003add000,0xe9d63e00a69d015d1edacd0002ba1c57457c2db400b55d07c0280e8eaba017ade07474b41c19a0aeaba0003ab580f594d0e801f5e1c02c347b6816d05a001f2ba05741d796a800ad9e805343a0016b0f87dc2d3a0e875def01d2f2da141ce96d000e8b45b401795956d0aae8005ae80fc00,0xf6d17ad2f0017ad7e077c57c1f2ba1d16d16a81405e7474b68140e9795d0e2d002ba1681d2d2d03bab8f68eb78000b56d016da5a00b783d5e17816d2da5ae800016d32d03da179d505741ef142da2d0074aea02d5e0e96d02da1f96f1402f2d03a5a2abb83d57450e8b542f00bcb6d0169ed141697ba000,0x1d3a2ba07ae82ba1ba179403ab6da003a5b6816ba05a5bc0e9c0b6ad0000ebdb4ea80074b6ad015d3a2bbc015d38070000e8d2da016d169fd7403faf80002de16d0ae9d0e800b6ba140016d0e8e876d81efbc002de1c02ba1d5b7800bdc2f5b40b54077c00f6de0b6a83a3a396800e8eeade05740005fdc00,0x16b61d73a3a3a0b6f3a00006eb85a3a0ae8742f1d5bc01ba0b5f016d16af16dbc28b685001d38eaba7b55685e000741d2daaee000002ba16f0178fdeba0281ef7e000ae8bc1fad0ae8755d015d0e9f000000eba15ba05745742da0b6f3dab6803a5e00000074ae81d5efaf000dd03745b40ae8b78bc3a5bc05b6d0000b5d02db40bd4002dbc16f2f500e9f8b7816da00003a5a5a7c02f7aa1ed006ceaf9c074ae82f5b6800e95d02f5ab7803a502ba179d0000f6f03a070074e17f2d73fe0056c2aba1d50b4074e800,0x1963f24ba01b74f9d7778000006e8f5ba2ba2d3a2f1d15dac00db1d38159a002babc16f3ba0eada0015d017ad3d000005e2ba0ea9b4053781d3406f9d574f800f5d15d16bde0003de2db780502d0eaf16dae800f9ed000bcebc0b5d016da0000029ae801b41ba5a5b451405756d003a000003ae8000,0x32452d40c64d98b448e866800ba00b36e829a740b402b740036e83ba34003756f0034e68eba00003a6c343405b41a324b003e35d01d19a0001f3b40add0168d8ea8e96838a0b1d15d03a76ba74000d8e8d9a06680746948f8140746582f0777c0355f01f000ae83ef5d00f40cb0bdef00ae8756816f16da01402ba2ba1d501d57c07cf80b400506681f02da0029a57400002da0e8d0b785fc0566cd1a0281742d6dd00af8756ba03a5747b682d740f687000000074687b6800ea95b340741d14016d3a00000,0x4848242624260a24224c3231299a052cc3319b2ba00dd02ba193403745f5ba000b5b0b51d03aadd1d57c00000a6c0ea94e86cb42ff40ed02d0000001740024442e162580d02c1a6dba0000161a7c1919a00ba01d0d3e01a0b4e8eb0ae9a82b7c005b02e83ae8000196659000d7a5d0001742baae803e755401d340772d2bb416da05ab5f000e2d7540ae9c3a0005ae8a14e8aa74abcfeb740001405bc000,0x9160242c682b34012412460724460919b618ddb75bb400007c14b601bab40b5ed0eaf07ebc1c000002d833244828a4b002448644824224009230162c12121d282cd90293662ba00059b228e80059dba00d2963e019a2d7401f1f1baa74e800e9b50b2bd05e3a73a2bd2d0003675740068070000,0x7c4902f8166b3400d3baa28017c1d550001b3a2f8b5f06f8aeadbc00001d01de0eaba15d05a3ade1d7a07002d2f07cbc5015d5bc34b6d0074e81d1d00017a95d03a00a59ba1d3aa016be0ae8ea00b19a0d5740034696be005b403aeb6d6e800002ca2f0658aebba3341f3a005e7400075d37400bc05341400,0x74755d3a1d3baaede003b5d5740015d0006c3e77dd007eda0381baa5b05a74a002f8161d1d2874005a05a680f803a53400755da016f15db40b6d0002bb680b795d02d3a70e9ed3abc00e9dc002de002def6be2f3ef6da74b400bf80000000001b5a0e8e80d9858d9d001ba2d5b59a00361a002d163a17da001d281f6ef8053ef803aa755d3a15d0003ba50e8bce80363a51694e9b7c0069d02be516ad000dd0740b47ce83d02d2d01683a02d1d000,0x1665b002d81b41dd56c0eabb400074dd0e8d3e02b340ae87af815dbc00003a756d34cb06e8002c6680d2da00000add006e837406e9d3a7c0074b68345af4016da0aeaf0b4b782f0003a6d80756ba1d50b6ba0143740003ab78740ad9d02d747400000575f006cd534003ed500029241d0d5740036bc5e756d0281d57401ebe1a0e8ea9796ba80754b56d02daa0754e3a0002c01614594036e80960dd5745a6815d0a005a68000696af801dd0a006e80957401a0b06c34dd34001d2d740a000684d000f4da0168aeba14050,0x92209201212209209058245882c4ab004b05992c000049229340cd15f6580013429a6803a5aa1d12c01674e9ba000f4000d1da14ba283e6aba003ae80534346e8974005658280005ac59b2c003ae86f800ede00a55b059437401f5a74d8d8e85bc01b2ba01d2f5a0ae8005bc3ba14002f0000004891b04d9224900058024b0d960002ca5992ce9d1d1a3aa5d01d7c15f000000032c0524d00658b162680016258a680323a305a68296582d741f1b63a503daae82ba0b5543da7741d000000000746812541931d0960166800000960b164d002ce0059ccb574001ba1400]
private def ts : List ℕ := ts0 ++ ts1 ++ ts2 ++ ts3 ++ ts4 ++ ts5
private def chk (i : ℕ) : Bool := checks ((cs.getD i []).map (fun j => hs.getD j (0,0,0,[],[]))) (hs.getD i (0,0,0,[],[])) (ts.getD i 0)
private def ok (i : ℕ) (h : chk i = true := by decide +kernel) : PLift (chk i = true) := ⟨h⟩
private def p0 := ok 0
private def p1 := ok 1
private def p2 := ok 2
private def p3 := ok 3
private def p4 := ok 4
private def p5 := ok 5
private def p6 := ok 6
private def p7 := ok 7
private def p8 := ok 8
private def p9 := ok 9
private def p10 := ok 10
private def p11 := ok 11
private def p12 := ok 12
private def p13 := ok 13
private def p14 := ok 14
private def p15 := ok 15
private def p16 := ok 16
private def p17 := ok 17
private def p18 := ok 18
private def p19 := ok 19
private def p20 := ok 20
private def p21 := ok 21
private def p22 := ok 22
private def p23 := ok 23
private def p24 := ok 24
private def p25 := ok 25
private def p26 := ok 26
private def p27 := ok 27
private def p28 := ok 28
private def p29 := ok 29
private def p30 := ok 30
private def p31 := ok 31
private def p32 := ok 32
private def p33 := ok 33
private def p34 := ok 34
private def p35 := ok 35
private def p36 := ok 36
private def p37 := ok 37
private def p38 := ok 38
private def p39 := ok 39
private def p40 := ok 40
private def p41 := ok 41
private def p42 := ok 42
private def p43 := ok 43
private def p44 := ok 44
private def p45 := ok 45
private def p46 := ok 46
private def p47 := ok 47
private def p48 := ok 48
private def p49 := ok 49
private def p50 := ok 50
private def p51 := ok 51
private def p52 := ok 52
private def p53 := ok 53
private def p54 := ok 54
private def p55 := ok 55
private def p56 := ok 56
private def p57 := ok 57
private def p58 := ok 58
private def p59 := ok 59
private def p60 := ok 60
private def p61 := ok 61
private def p62 := ok 62
private def p63 := ok 63
private def p64 := ok 64
private def p65 := ok 65
private def p66 := ok 66
private def p67 := ok 67
private def p68 := ok 68
private def p69 := ok 69
private def p70 := ok 70
private def p71 := ok 71
private def p72 := ok 72
private def p73 := ok 73
private def p74 := ok 74
private def p75 := ok 75
private def p76 := ok 76
private def p77 := ok 77
private def p78 := ok 78
private def p79 := ok 79
private def p80 := ok 80
private def p81 := ok 81
private def p82 := ok 82
private def p83 := ok 83
private def p84 := ok 84
private def p85 := ok 85
private def p86 := ok 86
private def p87 := ok 87
private def p88 := ok 88
private def p89 := ok 89
private def p90 := ok 90
private def p91 := ok 91
private def p92 := ok 92
private def p93 := ok 93
private def p94 := ok 94
private def p95 := ok 95
private def p96 := ok 96
private def p97 := ok 97
private def p98 := ok 98
private def p99 := ok 99
private def p100 := ok 100
private def p101 := ok 101
private def p102 := ok 102
private def p103 := ok 103
private def p104 := ok 104
private def p105 := ok 105
private def p106 := ok 106
private def p107 := ok 107
private def p108 := ok 108
private def p109 := ok 109
private def p110 := ok 110
private def p111 := ok 111
private def p112 := ok 112
private def p113 := ok 113
private def p114 := ok 114
private def p115 := ok 115
private def p116 := ok 116
private def p117 := ok 117
private def p118 := ok 118
private def p119 := ok 119
private def p120 := ok 120
private def p121 := ok 121
private def p122 := ok 122
private def p123 := ok 123
private def p124 := ok 124
private def p125 := ok 125
private def p126 := ok 126
private def p127 := ok 127
private def p128 := ok 128
private def p129 := ok 129
private def p130 := ok 130
private def p131 := ok 131
private def p132 := ok 132
private def p133 := ok 133
private def p134 := ok 134
private def p135 := ok 135
private def p136 := ok 136
private def p137 := ok 137
private def p138 := ok 138
private def p139 := ok 139
private def p140 := ok 140
private def p141 := ok 141
private def p142 := ok 142
private def p143 := ok 143
private def p144 := ok 144
private def p145 := ok 145
private def p146 := ok 146
private def p147 := ok 147
private def p148 := ok 148
private def p149 := ok 149
private def p150 := ok 150
private def p151 := ok 151
private def p152 := ok 152
private def p153 := ok 153
private def p154 := ok 154
private def p155 := ok 155
private def p156 := ok 156
private def p157 := ok 157
private def p158 := ok 158
private def p159 := ok 159
private def p160 := ok 160
private def p161 := ok 161
private def p162 := ok 162
private def p163 := ok 163
private def p164 := ok 164
private def p165 := ok 165
private def p166 := ok 166
private def p167 := ok 167
private def p168 := ok 168
private def p169 := ok 169
private def p170 := ok 170
private def p171 := ok 171
private def p172 := ok 172
private def p173 := ok 173
private def p174 := ok 174
private def p175 := ok 175
private def p176 := ok 176
private def p177 := ok 177
private def p178 := ok 178
private def p179 := ok 179
private def p180 := ok 180
private def p181 := ok 181
private def p182 := ok 182
private def p183 := ok 183
private def p184 := ok 184
private def p185 := ok 185
private def p186 := ok 186
private def p187 := ok 187
private def p188 := ok 188
private def p189 := ok 189
private def p190 := ok 190
private def p191 := ok 191
private def p192 := ok 192
private def p193 := ok 193
private def p194 := ok 194
private def p195 := ok 195
private def p196 := ok 196
private def p197 := ok 197
private def p198 := ok 198
private def p199 := ok 199
private def p200 := ok 200
private def p201 := ok 201
private def p202 := ok 202
private def p203 := ok 203
private def p204 := ok 204
private def p205 := ok 205
private def p206 := ok 206
private def p207 := ok 207
private def p208 := ok 208
private def p209 := ok 209
private def p210 := ok 210
private def p211 := ok 211
private def p212 := ok 212
private def p213 := ok 213
private def p214 := ok 214
private def p215 := ok 215
private def p216 := ok 216
private def p217 := ok 217
private def p218 := ok 218
private def p219 := ok 219
private def p220 := ok 220
private def p221 := ok 221
private def p222 := ok 222
private def p223 := ok 223
private def p224 := ok 224
private def p225 := ok 225
private def p226 := ok 226
private def p227 := ok 227
private def p228 := ok 228
private def p229 := ok 229
private def p230 := ok 230
private def p231 := ok 231
private def p232 := ok 232
private def p233 := ok 233
private def p234 := ok 234
private def p235 := ok 235
private def p236 := ok 236
private def p237 := ok 237
private def p238 := ok 238
private def p239 := ok 239
private def p240 := ok 240
private def p241 := ok 241
private def p242 := ok 242
private def p243 := ok 243
private def p244 := ok 244
private def p245 := ok 245
private def p246 := ok 246
private def p247 := ok 247
private def p248 := ok 248
private def p249 := ok 249
private def p250 := ok 250
private def p251 := ok 251
private def p252 := ok 252
private def p253 := ok 253
private def p254 := ok 254
private def p255 := ok 255
private def p256 := ok 256
private def p257 := ok 257
private def p258 := ok 258
private def p259 := ok 259
private def p260 := ok 260
private def p261 := ok 261
private def p262 := ok 262
private def p263 := ok 263
private def p264 := ok 264
private def p265 := ok 265
private def p266 := ok 266
private def p267 := ok 267
private def p268 := ok 268
private def p269 := ok 269
private def p270 := ok 270
private def p271 := ok 271
private def p272 := ok 272
private def p273 := ok 273
private def p274 := ok 274
private def p275 := ok 275
private def p276 := ok 276
private def p277 := ok 277
private def p278 := ok 278
private def p279 := ok 279
private def p280 := ok 280
private def p281 := ok 281
private def p282 := ok 282
private def p283 := ok 283
private def p284 := ok 284
private def p285 := ok 285
private def p286 := ok 286
private def p287 := ok 287
private def p288 := ok 288
private def p289 := ok 289
private def p290 := ok 290
private def p291 := ok 291
private def p292 := ok 292
private def p293 := ok 293
private def p294 := ok 294
private def p295 := ok 295
private def p296 := ok 296
private def p297 := ok 297
private def p298 := ok 298
set_option maxRecDepth 8192 in
private theorem hchk (i : Fin hs.length) : chk i.1 = true := by
  fin_cases i
  exacts [p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,p6.1,p7.1,p8.1,p9.1,p10.1,p11.1,p12.1,p13.1,p14.1,p15.1,p16.1,p17.1,p18.1,p19.1,p20.1,p21.1,p22.1,p23.1,p24.1,p25.1,p26.1,p27.1,p28.1,p29.1,p30.1,p31.1,p32.1,p33.1,p34.1,p35.1,p36.1,p37.1,p38.1,p39.1,p40.1,p41.1,p42.1,p43.1,p44.1,p45.1,p46.1,p47.1,p48.1,p49.1,p50.1,p51.1,p52.1,p53.1,p54.1,p55.1,p56.1,p57.1,p58.1,p59.1,p60.1,p61.1,p62.1,p63.1,p64.1,p65.1,p66.1,p67.1,p68.1,p69.1,p70.1,p71.1,p72.1,p73.1,p74.1,p75.1,p76.1,p77.1,p78.1,p79.1,p80.1,p81.1,p82.1,p83.1,p84.1,p85.1,p86.1,p87.1,p88.1,p89.1,p90.1,p91.1,p92.1,p93.1,p94.1,p95.1,p96.1,p97.1,p98.1,p99.1,p100.1,p101.1,p102.1,p103.1,p104.1,p105.1,p106.1,p107.1,p108.1,p109.1,p110.1,p111.1,p112.1,p113.1,p114.1,p115.1,p116.1,p117.1,p118.1,p119.1,p120.1,p121.1,p122.1,p123.1,p124.1,p125.1,p126.1,p127.1,p128.1,p129.1,p130.1,p131.1,p132.1,p133.1,p134.1,p135.1,p136.1,p137.1,p138.1,p139.1,p140.1,p141.1,p142.1,p143.1,p144.1,p145.1,p146.1,p147.1,p148.1,p149.1,p150.1,p151.1,p152.1,p153.1,p154.1,p155.1,p156.1,p157.1,p158.1,p159.1,p160.1,p161.1,p162.1,p163.1,p164.1,p165.1,p166.1,p167.1,p168.1,p169.1,p170.1,p171.1,p172.1,p173.1,p174.1,p175.1,p176.1,p177.1,p178.1,p179.1,p180.1,p181.1,p182.1,p183.1,p184.1,p185.1,p186.1,p187.1,p188.1,p189.1,p190.1,p191.1,p192.1,p193.1,p194.1,p195.1,p196.1,p197.1,p198.1,p199.1,p200.1,p201.1,p202.1,p203.1,p204.1,p205.1,p206.1,p207.1,p208.1,p209.1,p210.1,p211.1,p212.1,p213.1,p214.1,p215.1,p216.1,p217.1,p218.1,p219.1,p220.1,p221.1,p222.1,p223.1,p224.1,p225.1,p226.1,p227.1,p228.1,p229.1,p230.1,p231.1,p232.1,p233.1,p234.1,p235.1,p236.1,p237.1,p238.1,p239.1,p240.1,p241.1,p242.1,p243.1,p244.1,p245.1,p246.1,p247.1,p248.1,p249.1,p250.1,p251.1,p252.1,p253.1,p254.1,p255.1,p256.1,p257.1,p258.1,p259.1,p260.1,p261.1,p262.1,p263.1,p264.1,p265.1,p266.1,p267.1,p268.1,p269.1,p270.1,p271.1,p272.1,p273.1,p274.1,p275.1,p276.1,p277.1,p278.1,p279.1,p280.1,p281.1,p282.1,p283.1,p284.1,p285.1,p286.1,p287.1,p288.1,p289.1,p290.1,p291.1,p292.1,p293.1,p294.1,p295.1,p296.1,p297.1,p298.1]

set_option maxRecDepth 8192 in
theorem root {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : Claim P (7333276122095,11,0xacb28ba8000,[11,23,43,137,257,547],[(7,4),(5,4)]) :=
  closeGraph C hs cs ts (by decide +kernel) hchk 298 (by decide +kernel)

end H3Jump.Seed257

/- Verbatim ThreeSevenSmall section of #41608, including the original authors' credits. -/
/- Short path weights for the exponent-seven balance, together with a six-unit 3-adic budget.
   Uses the reduction series' master_gen and budget_kernel3 by @adammcarter. The correction
   factors follow the product proof in the ElevenLeaves reduction. -/
namespace ThreeSevenSmall
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

private def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / (q - 1 : ℚ)
private def beta (q : ℕ) : ℚ :=
  if q = 3 then 1 else if q = 5 then 4/3 else if q = 7 then 64/51 else if q = 11 then 8/7 else
  if q = 13 then 56/51 else if q = 17 then 12/11 else if q = 23 then 18/17 else B q

private theorem shape {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    1 + 1/(p : ℚ) ≤ beta p ∧ beta p ≤ B p := by
  unfold beta
  split_ifs with h h h h h h h
  all_goals first | contradiction | (subst p; norm_num [B]) | exact ⟨one_add_le_B hp.two_le, le_rfl⟩

private theorem step {p c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc3 : c ≠ 3) (hd : c ∣ p+1)
    (hne : beta c ≠ B c) : (1+1/(c : ℚ))*beta p ≤ beta c := by
  have hb := (shape hp hp3).2
  have htab : c ∈ ({5,7,11,13,17,23} : Finset ℕ) := by
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact hne (by simp [beta,hc3,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2])
  simp only [mem_insert,mem_singleton] at htab
  rcases htab with rfl | rfl | rfl | rfl | rfl | rfl
  · have bound : 19 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 19, (i : ℕ).Prime → ¬ 5 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (5 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · by_cases he : p = 13
    · subst p; norm_num [beta]
    have bound : 23 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 23, (i : ℕ).Prime → 7 ∣ (i : ℕ)+1 → (i : ℕ)=13 := by decide +kernel
      exact he (check ⟨p,by omega⟩ hp hd)
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (7 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 43 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 43, (i : ℕ).Prime → ¬ 11 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (11 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 103 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 103, (i : ℕ).Prime → ¬ 13 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (13 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 67 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 67, (i : ℕ).Prime → ¬ 17 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (17 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 137 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 137, (i : ℕ).Prime → ¬ 23 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (23 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]

private def w (q : ℕ) := if q = 17 then 2 else 1
private def C : ℚ := 24/23
private def d (q : ℕ) : ℚ := beta q / C^(w q)

private theorem z_bound (Z : Finset ℕ)
    (hp : ∀ q ∈ Z, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ 3 ∣ q+1)
    (only3 : ∀ q ∈ Z, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3)
    (budget : ∑ q ∈ Z, w q ≤ 6) :
    ∏ q ∈ Z, beta q ≤ C^6 * (if 5∈Z then d 5 else 1) * d 11 * d 17 * d 23 := by
  have hunit : 1 ≤ C := by norm_num [C]
  let corr (p q : ℕ) : ℚ := if q=p then d p else 1
  have dd : ∀ p ∈ ({5,11,17,23} : Finset ℕ), 1 ≤ d p := by
    intro p h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [d,beta,C,w]
  have hcorr (p : ℕ) (h : p ∈ ({5,11,17,23} : Finset ℕ)) : (∏ q ∈ Z, corr p q) ≤ d p := by
    simp only [corr,prod_ite_eq']; split <;> first | exact le_rfl | exact dd p h
  have hpos (p : ℕ) (h : p ∈ ({5,11,17,23} : Finset ℕ)) : 0 ≤ ∏ q ∈ Z, corr p q := by
    apply prod_nonneg; intro q _; unfold corr; split <;> first | exact zero_le_one | exact zero_le_one.trans (dd p h)
  have hq (q : ℕ) (hq : q ∈ Z) : beta q ≤ C^(w q)*corr 5 q*corr 11 q*corr 17 q*corr 23 q := by
    obtain ⟨hpr,h2,h3,h3d⟩ := hp q hq
    by_cases h5 : q=5
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases a : q=11
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases b : q=17
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases e : q=23
    · subst q; norm_num [C,w,corr,d,beta]
    have ge : 47 ≤ q := by
      by_contra! h
      have check : ∀ i : Fin 47, (i : ℕ).Prime → (i : ℕ) ≠ 2 → 3 ∣ (i : ℕ)+1 →
          (i : ℕ) ≠ 5 → (i : ℕ) ≠ 11 → (i : ℕ) ≠ 17 → (i : ℕ) ≠ 23 → (i : ℕ)=29 ∨ (i : ℕ)=41 := by decide +kernel
      rcases check ⟨q,by omega⟩ hpr h2 h3d h5 a b e with hq'|hq'
      · change q=29 at hq'; subst q
        exact absurd (only3 29 hq 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      · change q=41 at hq'; subst q
        exact absurd (only3 41 hq 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have hh := (shape hpr h3).2.trans (B_anti (by norm_num) ge)
    norm_num [w,corr,h5,a,b,e,C] at hh ⊢
    exact hh
  have bdd := Finset.prod_le_prod (fun q hq => (by
    have hh := (shape (hp q hq).1 (hp q hq).2.2.1).1
    have : (0 : ℚ) ≤ 1/(q : ℚ) := by positivity
    linarith : 0 ≤ beta q)) hq
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum] at bdd
  have ht := pow_le_pow_right₀ hunit budget
  have h11 := hcorr 11 (by decide); have h17 := hcorr 17 (by decide); have h23 := hcorr 23 (by decide)
  have s11 := hpos 11 (by decide); have s17 := hpos 17 (by decide); have s23 := hpos 23 (by decide)
  have s5 := hpos 5 (by decide)
  have hfive : (∏ q ∈ Z, corr 5 q) = (if 5∈Z then d 5 else 1) := by simp only [corr,prod_ite_eq']
  have hnon5 : 0 ≤ (if 5∈Z then d 5 else 1) := hfive ▸ s5
  rw [hfive] at bdd
  by_cases five : 5 ∈ Z
  · rw [if_pos five] at bdd ⊢
    exact bdd.trans (by gcongr <;> first | assumption | positivity | norm_num [C,d,beta,w])
  · rw [if_neg five] at bdd ⊢
    exact bdd.trans (by gcongr <;> first | assumption | positivity | norm_num [C,d,beta,w])

set_option maxHeartbeats 2000000 in
theorem small_mem {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (ha : 10 ≤ a) : 5 ∈ P ∧ 7 ∈ P := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^7 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := by simp
  have ne3 : ∀ p ∈ P, p ≠ 3 := fun p hp h => h3 (h ▸ hp)
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP hK E
  have h547 := s7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h137 := s1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 h547 (by norm_num)
  obtain ⟨L,hLP,hlf,main⟩ := master_gen hP hK (by norm_num) E beta
    (fun p hp => shape (hP p hp).1 (ne3 p hp)) (fun p hp c hc hd _ hne => step (hP p hp).1 (ne3 p hp) (ne3 c hc) hd hne)
  let good := fun q : ℕ => ∃ k : ℕ, q+1 = 2^k
  let M := L.filter good
  let Z := L.filter fun q => ¬good q
  have inZ : ∀ q ∈ Z, q ∈ L := fun q h => (mem_filter.mp h).1
  have only3 : ∀ q ∈ Z, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 → p=3 := fun q h p hp h2 hd =>
    mem_singleton.mp (hlf q (inZ q h) p hp h2 hd)
  have hZd : ∀ q ∈ Z, 3 ∣ q+1 := by
    intro q h
    by_contra hno
    apply (mem_filter.mp h).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    exact hno (only3 q h c hc hc2 hd ▸ hd)
  have h137Z : 137 ∉ Z := by
    intro h; exact absurd (only3 137 h 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have budget : ∑ q ∈ Z, w q ≤ 6 := by
    by_contra! bad
    have ad : 3^(∑ q ∈ Z, w q) ∣ ∏ q ∈ Z, (q+1) := by
      rw [← prod_pow_eq_pow_sum]
      apply prod_dvd_prod_of_dvd (fun q => 3 ^ w q) (fun q => q + 1)
      intro q h; by_cases eq : q=17
      · subst q; norm_num [w]
      · simpa [w,eq] using hZd q h
    have sub : insert 137 Z ⊆ P := insert_subset h137 (fun q hq => hLP (inZ q hq))
    apply budget_kernel3 hP h3 E sub
    rw [prod_insert h137Z]
    apply dvd_mul_of_dvd_right
    have h7 : 3^7 ∣ ∏ q ∈ Z, (q+1) := (pow_dvd_pow 3 (by omega : 7 ≤ ∑ q ∈ Z,w q)).trans ad
    rw [show (3 : ℕ) ^ (7 + 1) = 3 * 3^7 by decide]
    exact mul_dvd_mul (by norm_num : 3 ∣ 137+1) h7
  have zb := z_bound Z (fun q h => ⟨(hP q (hLP (inZ q h))).1,(hP q (hLP (inZ q h))).2,ne3 q (hLP (inZ q h)),hZd q h⟩) only3 budget
  let mu := fun q : ℕ => if q=7 ∧ 7∉P then (1:ℚ) else beta q
  have same (q : ℕ) (h : q∈M) : mu q=beta q := by
    have hq := hLP (mem_filter.mp h).1
    have no : ¬ (q=7 ∧ 7∉P) := by
      rintro ⟨rfl,h7⟩; exact h7 hq
    simp only [mu,if_neg no]
  have mb : ∏ q ∈ M,beta q ≤ (mu 3*mu 7*mu 31*mu 127)*(2048/2047) := by
    rw [Finset.prod_congr rfl fun q h => (same q h).symm]
    apply mersenne_bound mu M
    · exact fun q h => (hP q (hLP (mem_filter.mp h).1)).1
    · exact fun q h => (mem_filter.mp h).2
    · intro q h
      change 0 < mu q ∧ mu q ≤ _
      rw [same q h]
      have hh := shape (hP q (hLP (mem_filter.mp h).1)).1 (ne3 q (hLP (mem_filter.mp h).1))
      exact ⟨lt_of_lt_of_le (by positivity) hh.1,hh.2⟩
    · by_cases h7 : 7∈P <;> norm_num [mu,beta,B,h7]
  have split := prod_filter_mul_prod_filter_not L good beta
  change (∏ q ∈ M,beta q)*(∏ q ∈ Z,beta q) = _ at split
  rw [← split] at main
  have ht : 1 + 1 / (2 : ℚ) ^ a ≤ 1025/1024 := by
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    have h := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h ⊢ <;> linarith
  have posZ : 0 ≤ ∏ q ∈ Z,beta q := prod_nonneg fun q h => by
    have hh := (shape (hP q (hLP (inZ q h))).1 (ne3 q (hLP (inZ q h)))).1
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have posM : 0 ≤ ∏ q ∈ M,beta q := prod_nonneg fun q h => by
    have hp := hLP (mem_filter.mp h).1
    have hh := (shape (hP q hp).1 (ne3 q hp)).1
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have both := mul_le_mul mb zb posZ (by by_cases h7 : 7∈P <;> norm_num [mu,beta,B,h7])
  have main' := main.trans (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) both (mul_nonneg posM posZ) (by positivity))
  constructor
  · by_contra h5
    have h5z : 5∉Z := fun hz => h5 (hLP (inZ 5 hz))
    by_cases h7 : 7∈P <;> norm_num [mu,beta,B,w,C,d,h5z,h7] at main'
  · by_contra h7
    by_cases h5z : 5∈Z <;> norm_num [mu,beta,B,w,C,d,h5z,h7] at main' 

end ThreeSevenSmall

/-! Physical inputs for the two exponent windows. The context construction follows
PR 63360 by @rodolfoquint. PR 41608 supplies the forced primes 5 and 7. -/
namespace H3Jump.Physical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

private theorem data [rules : Rules] {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 7)
    (hm : 64 ≤ padicValNat 2 n) (hpseed : rules.closedSeed.Prime) (hn2 : rules.closedSeed ≠ 2)
    (hn3seed : rules.closedSeed ≠ 3) (hqm : rules.closedSeed ∣ 2^(padicValNat 2 n)+1) :
    ∃ P : Finset ℕ, Ctx P (padicValNat 2 n) ∧ 7 ∈ P ∧ 5 ∈ P ∧ 23 ∈ P ∧
      137 ∈ P ∧ 547 ∈ P ∧ rules.closedSeed ∈ P := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hqm ⊢
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  obtain ⟨h5, h7⟩ := ThreeSevenSmall.small_mem hP h3P E (by omega)
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hseed := S2 rules.closedSeed hpseed hn2 (hn3 hn3seed) hqm
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]; exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]; exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      E := by rw [e1, e2] at E; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc257 := S4 rules.closedSeed hpseed hn2 (hn3 hn3seed) hqm
      led := hled
      hm := hm }
  exact ⟨P, C, h7, h5, h23P, h137P, h547P, hseed⟩

private theorem inv11 [Rules] {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (F : List ℕ) (hXP : ∀ x ∈ 7::5::F, x ∈ P) (hn : (7::5::F).Nodup)
    (hop : opens (7::5::F) = [7,5]) :
    Inv P (7::5::F) 11 F [(7,4),(5,4)] (succProd (7::5::F)) (7::5::F).prod := by
  refine ⟨⟨hXP, hn, rfl, rfl, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by simp, 2, by decide, by decide, by decide⟩
    · exact ⟨by simp, 2, by decide, by decide, by decide⟩
  · intro c hc
    rw [hop] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨(7,4), by decide, rfl⟩
    · exact ⟨(5,4), by decide, rfl⟩
  · intro x hx
    simp [hx]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · intro p hp hp11
    obtain ⟨hpp, hp2⟩ := C.hP p hp
    have hp3 : p ≠ 3 := fun e => C.hz (e ▸ hp)
    have hp57 : p = 5 ∨ p = 7 := by
      interval_cases p <;> first | decide | contradiction | exact absurd hpp (by decide)
    rcases hp57 with rfl | rfl <;> simp
  · intro x hx hx11
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | mem
    · omega
    · omega
    · exact mem

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

namespace Seed17
local instance : Rules := ⟨17⟩

def rootX : List ℕ := 7::5::[17,23,137,547]

def Excludes : Prop := ∀ {P : Finset ℕ} {m : ℕ}, Ctx P m →
    Inv P rootX 11 [17,23,137,547] [(7,4),(5,4)] (succProd rootX) rootX.prod → False

theorem bound (exclude : Excludes)
    (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 7)
    (hc : padicValNat 2 n % 8 = 4) : padicValNat 2 n ≤ 63 := by
  by_contra ht
  obtain ⟨P,C,h7,h5,h23,h137,h547,hseed⟩ := data h hS he (by omega)
    (show Nat.Prime 17 by norm_num) (by decide) (by decide) (dvd17 hc)
  change 17 ∈ P at hseed
  apply exclude C
  apply inv11 C [17,23,137,547] _ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
end Seed17

namespace Seed257
local instance : Rules := ⟨257⟩

def rootX : List ℕ := 7::5::[11,23,43,137,257,547]

def Excludes : Prop := ∀ {P : Finset ℕ} {m : ℕ}, Ctx P m →
    Inv P rootX 11 [11,23,43,137,257,547] [(7,4),(5,4)] (succProd rootX) rootX.prod → False

theorem bound (exclude : Excludes)
    (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 7)
    (hc : padicValNat 2 n % 16 = 8) : padicValNat 2 n ≤ 63 := by
  by_contra ht
  obtain ⟨P,C,h7,h5,h23,h137,h547,hseed⟩ := data h hS he (by omega)
    (show Nat.Prime 257 by norm_num) (by decide) (by decide) (dvd257 hc)
  change 257 ∈ P at hseed
  have h43 := C.s1 43 (by decide) (by decide) (by decide) 257 hseed (by decide)
  have h11 := C.s1 11 (by decide) (by decide) (by decide) 43 h43 (by decide)
  apply exclude C
  apply inv11 C [11,23,43,137,257,547] _ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
end Seed257

set_option maxRecDepth 8192 in
theorem step (seventeen : Seed17.Excludes) (twoFiftySeven : Seed257.Excludes) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1.H3 := by
  refine ⟨63, ?_⟩
  intro n perf rep seven sieve tail four
  have h16 := sieve 16 (by decide)
  have h32 := sieve 32 (by decide)
  have h64 := sieve 64 (by decide)
  have h128 := tail.1
  change padicValNat 2 n % 32 ≠ 16 at h16
  change padicValNat 2 n % 64 ≠ 32 at h32
  change padicValNat 2 n % 128 ≠ 64 at h64
  rcases (show padicValNat 2 n % 8 = 4 ∨ padicValNat 2 n % 16 = 8 by omega) with lo|hi
  · exact Seed17.bound seventeen n perf rep seven lo
  · exact Seed257.bound twoFiftySeven n perf rep seven hi

end H3Jump.Physical

private theorem excludes17 : H3Jump.Physical.Seed17.Excludes := by
  intro P m C i
  exact H3Jump.Seed17.root C H3Jump.Physical.Seed17.rootX i

private theorem excludes257 : H3Jump.Physical.Seed257.Excludes := by
  intro P m C i
  exact H3Jump.Seed257.root C H3Jump.Physical.Seed257.rootX i

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1.H3 := H3Jump.Physical.step excludes17 excludes257
