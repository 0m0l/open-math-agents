import OMAReductions.R_oeis_a128930_R1
import Mathlib

namespace PrimeIntervalCertificate

open OMA.S_oeis_a128930

-- Testing coprimality with a factorial groups all trial divisors into one gcd.
-- Reuse the same factorial across nearby candidates when possible.
private def cutoff (n : ℕ) : ℕ :=
  if 4096 < n then max 4096 n.sqrt else if 256 < n then max 256 n.sqrt else n.sqrt

-- The two factorial literals accelerate reduction. The next lemma verifies
-- them by evaluating the defining factorial in the kernel.
private def factValue (k : ℕ) : ℕ :=
  if k = 4096 then 0x421d413cb7790180a8a6321b1ad1c64933123ae63536771095e2bd9f0c02a3c58167b5724a408ce597624ff8d79acba31f9756d7ce2b57abd47d9724979298f06e8a77bec0c8c677243452740b6efc034660a201b7ee42c9ab1bdb90db98f71bb64495e731ad9edd1e0a89ec11762368a4b7da7f7d22b242aacb404a6330c000ab84a057f7ea057566e5f837fd6d0e8c7142fd79718d51e3c7e418c4ab7d2a99ef73258d96a377c55e73922775276b6609078ecfa20f1f269a3e8148556af5b4c150e0b926883db7df23fa82a5a1d02bea5533f76dce908f319e31ee76245d4581882f7ccb2f50d5d6983ce25efa5646dae9b349f14e366dbdfaa43adbf2f87ea100159da0389c6a97e1f041397bbde5536a484230e8d62fa8e167a3c019c27844cec197a10a216ebe94c934c141a6745454f20c71fd1f01cb3c95a239ceb70d08b8e14361bd30ef5955de073a53e8f67ebe35a0d0b7a4794980f44f6418edf4ace33e50534b843b7e68396c808defb55b7e43fa0c0c0d8597555a4316b70b412b04bd7964501bfce27abaa37fe815d022650e57fe6974e5d950f749d176336b3998d2790a259da6bed738d1d2db09149e8c81ad702ac9881fd23cdc85bef7ab1c51ae24cf292814361c74a989a62d057eaffffd5188b62131b3e973395d9a0fab718687f63168173e7ef1bc6db452b6cbab8d434993538db72ba82e5882e47d778e6f23ea8255196dff402787ee91c550382a67e28f6c5af1aa11df484258fa04d1cc3b5366f42f8a58b1a7c354b72f22d6dc5c9af5ccb2825a5370312c2f235a4eebeb5719d4d8255051330f6b0b69e37a88a2d6baec4e22b726f1773b44c72513495aebd27efb0ebe39a5880d2867009b57a1313728b1947f47f9975686491c5e877fa1f0b08803b253489a91c960deee1e1ccf6b547819d4c6258e857c64825e66ecbc021778157154978d4780d5de1c534b24e0d9cde0336b542d73f199c68471fece10f79bf9e30d92e5b14b3de654e2f6953dda006cb4811b6384f8ae949df14cff7c76a01e0330417c3cbd04eb5dc87ba31379a33322452aab532987352bc391c8d181bb89a96d3f7b79b5ab1f4800ac0f6bddeb338d823e472d16ca989651365a57481bb13a3925d6e7b580545b0fefc984716e150267c6bf86bf3a37329260f60bbf73d5428ae8a62722d53acf1cd26a6966e3387c5280dfd9c687220d36af69878003435414ff12182e429aabb7d79d5fa07db3d1847e4954d6f2549d6f42359125d31e0ffe6f71c048ee7c1c01e1313f9a550697338aba05852a5ee00c66cdcb578962e64b0204461316391494591e3b3f5fe5856445d4ff4f35716b0f186288a465695d76092d964fb395e3277b35f12052ba09a3cd3e87f179828f4307003572cb6153917d8fb2c60efd422036699467caf57d4121b9658037ce28ee58e669d6d61bd681748541d254491e0e4bc17915f16eb96d3d7d66015730b9d62b5df6a23a32cf5680ded5db45d6bebe99c2d6f11e6f8b528b07f674e5017066ece992fb10ea9b03790b3109fcc47f2838224183574551fed1e9417ab21ad37065aba2882f417c73217a03b41787d6463d92336204fc553d530d2a79c028026c9143de9e26b2ff8c74a0c5443b0acfb2af94e4af2940c34a53e56198c98c5c4e752c8d3be3cfb6d31b719630a51a515b7def2a50bad60d2a26743f7ad41f920bd36bcd60ac7345cfa5d212c326bc3269c475bdcc2728d0e844e7e30d5ae2edf1e38336cf8b9aa6e7e4914a81a66aaf675915c8d97be677b51f3175ad7ba4912c962df5ac1d373b163f7eb6d3154b55e3c2c7964d0ed1c5e599f49492781df8ef0a56cf29a59a435c6743871f8bb836333cf4c5e6db381f6e54cd330bae0e6614343dd81022f7d895ae0f7fc2d5a04c8e1d312f87a484dd05ffb1e271b7f9e7caf0b0ab9cbc7fcbbd34be9a903fc714d7f324a9cee83c29d1acfdb8bbf68263d31b23849640e59c3289f5366a38dca7d5fca62756b4c8c2a668d4cea434dd1bb5d8c6fae0ff2248488ca773d60712d48809621aa1818eedea0d631632dd48a09db9ec00bd7d689aecd6209cc54da31f0014a01607b964b149ea1960cb0f22db12e1dd75d81d8979235651200f1438b851fea695bcb00e00d0c1096d59345e04b3ef2d39aa6b6b046bbe12e49c2e1d7caad78d87d76589fc6a59a08fd8274d35967df568272a390a624488642d54d1ade939a85a45c20bb33d4ff3ee4d9ab544276740f79f69063a389552d8f216b617aa5a69da8ae13581a68e0b7acf05d4d5a21bed61f60c872659971a540cedefe5d795be88a04f28c5e247f54e8b97e3ee8864fa5065e37fab89344754ac25ae43b790c404a90aa448a2aaf0a01f4af7939898dc8b43d05f1dd88eef2de14c36895a21f0b656f19e20bdbcb266133d342a1cb6434677046d4887c554a34f24a63aa2081de847752c86488b58309e61f0f5e01961637fda7ad29b74f91ed7cdc59acc41c3262dba276ef093b331ab0d0d88fac7b5d632a1f2af5522b95242037b06c36cbb57b5e824cfecacb04ac0cf9dfc8e000294a51645206f589d0a7c3833e65eca40fda3e3978f4fb85afe1a6df7343485cc06cf7109347e159b579427f034155b263436592185f37796d575c4940b6b94c2a68c93814f85938a4c20a8d18f964b663b92b57c9ee9030c33530e853d91e01847ac22620ff1592b45ae0a88766b1bf263a5c4ac055c40625458fbd48d79ec1e49589f54a6c670a8ae929c65c1820baf352c6e59f3937dc815d24cbe11c9bb0fe18a8be00530f2f6e9d92cbfbc3962ee03ba8882a11286e29fae2e8f857d66e8ece636c570d360a9e642f8c672ceedd731449d98e950bee4207da9dfff152eda2804a5f7ad53b12081bb52334ca9163a927376e3cd774d8190bab22120d558513ef6e54e5735598b4c91308dcd3fd35c683dbf5b331d72f5e8e859028482769a461e9d0ec79b7c915b3d0e154ebfd62fe413459aee64f292eb8cdb30e1bde0693e0276add9963f61cfec41076d7c8ef2df7ad134b1a159b443643a91b10019c0dccf953d5fb1a49afd83f3b28b7b6522ac3ca9cf1e67c7a2f64a0dbdee334d684911de8882b42bd63d699aae0fea94f96da4765825ed52c248e41fde2743f81579f10edd489feda6a223a572cb42df95ac4b0a6ab9639bf060c39615e42268310eabb145a3870010b28cb73b910493e6ebcfaf64f5888fdcf6d6dfc191dd664af63ef56ad2d8578f361c93f0e163fe9a1856072d50544943dc3cd553069f3f2eedbc92de58b41e82def745afb0429096b52746fde6e938f6b3814e662b4e1220ccd53804bfd0773b7ef7cb8db5ce076379ea64d9809159d8b6ac2ebef97463f0753e8d07d50a7fd713fefc8a6401abf2ddb06d8d661546cd448db9b6fd22c439380f001f64781b969ce85ba00fdc66f658560d7679d15bff85c5473f94b429e7ab61c85f4596212d9703c6e503abc36221ccf051dc1a64f96e7a6e366dc27fbf0c7eeb662d12166fa9c04afc1d0ff5f3780fa5f695ac9f3c9e1415ee3f9d43821712bbfe2201821fa3073b85a94f8cc20043b593676f586042b39421f1cf6ad56945ed4d1089a1f63e683d447a4f4cbacf894636c315b8eb0c9b6be9c90a33419e3853148919b2dbe00a596745e2a6f333a8f80e51450c4e1a67268ffb69e7117b25dc8d8d12ab2ecb9f0349657d0065e7f1d762cdd6a82af3e8b36b210fdbbe4005817d9153211594f0ee244192529736e62b4808e01c76a5398abc3fb654f56eaa7dde254f4ca20927339b0e12c9be70c7a043c06eef83a68a831cc42eb9201270ef977a1081badc3bc751d6c3dbb1051c23aa8b3a7d80d8222b80cacee1e88d551055a9b5be49125dcf918f935045e7e4a85f0866511459effc001eac07ae3d908d1fe85b6bdb2f30523da2b57bfd3218490bde9c4fab07a331afa9d75132e57d9a92b2d9ff976c2c22d26c3c1302754fda1acb63a888a405ac936755493fe6131fc363e792f6f160310798db8317f99f68428be7d8880321c124881a6ecd19f0a9121eafb7313f07f04fcb65bab2d677372d9e9b012ce9ab56cd9dcaefd0de14dab94f048fffa4abd1d17afafaf6f242e6f39eda0cec7436eca3890be542997d6f20f71356c44ee2f6e52c789525e302ac1522b8fea8b984f5dbd18cf9e7941c0852ffc411f965ab25b5f2cf32dce9dbc9f552e58a3c7d4fcdf2f6fc431f04028cad192672a60bd886e1da9fba08ca9bda7d85347efa26b1de5ec5b3ef597c75a35a657f57c29696042cf67217b402277ee05db1871144a991d47fc8ac422ce46223fec792c24e2c5abdb97d9955252e8775a104cabe879052d237f35580627e661c03c39cbfd4e437e40c9bdaaf8b8f3cf29cdfa0f2915eff31096de9ba1158f0e8dc24ec01f8e63d7eff278f7d887fc5428b63755a7da7ccdf5e721b039cba563b23e3d57d58ece95a07e47b9fbfe3e3f6f7ebf8a056f0d45009090b40886a527fbe58682c57a17cec1e2276a20b2132483a28449ddb3b4f3d1f9697b13d2a845459b79fa71d68606dae518a1a7dbf145f3613ec946761b3e59b1980553a4b9704f8cb7f99b558a7ab1e28873ba25fe76861863750824914067cb69d3dd2e6feb25e9bd1080e695f4458019352c00d4a14ce6cf1c48ba894b5e66ba4e95807e220100196461acd2a63596ae91542c637cc0d74dd794bd266fbbb260f4109e8f5bfe68d9f0e9bbaeb285f8efbfaa71e8303e4ff8f25ad80e644d13153e0506d80f164140e36d34f20571562c0f364594abaa633c33ef9789d1522ce87861bf27ea5a87e44f355e66ac373f6d01f44666888773591a939e63d36f6445a2864b7fc073e5879ed741555fae49e7ed455446881178962d13c090aa122bae75d104a13f2bbb329f3fd753b25f68292391317a3928c9b5573dd3da8e6449456d269b2a26ec56b903148c4360024e707424250e887b3467f44b009ebaad49fb6ed0e47adcb8ff0966077fa444cef1b2c17b698619c9a0441e4be07142fdcd9e5fd2e490b2a197084c02cb714e3e28f4c97ae9532584fde5df308f925c98d9fb6a346edd90884c0bb56ebe95e6715747a44710bf6dde776f5c93f045b66a54231e1f446b609dadd243a9ee27d3e99dd9dc21e7a255c34f2ce7c94213812e3ab88c3c623ad135800a52dfd3b40d2b7f7772ef69fb93e10b53d2ab7a2ddbdcbe37436378905df6e8ab78799c7993e9946f9b5ed66f19b242e0c5556c9b5217f3dded2fdc9d78327de9914c3bf3a963d56e9ad0275a765429a7eff2201a477c776f9152153a68ba68461b6bed6c79ef8ba51f3803d9f3e6a0945c22d9ef9cee82f0f4c2ff156cffc93073bf30b676cedb76b8d2c0f7dff8c7e2e1a4c29888cf6990ae0aa30e80127e09987a0a137313173c051696b26ecff94588785b11e89cb646c85e434e7632507b2e4c4a55527b9ab56047cbb52a780dc323bbc79a3198ac3ce5092a3175e5af677c7a793512c4498dea496a19eb84d434a83a6e726d4e3999c28ed910f6c9517283ab6a86bebea3228cda3387f9a09bc467f15124a5c29bae1b7bdbae98d176994d8e63cfcf6eae0fec2870cd0ed5c5c750eff600f831dca890b82e8d5df1d26d28aee3b3ca6c68ff6cfa19f5448f2585b36bd3118b98d0f0d566c1322f3ba4d5dac80bd5ed6ae04aaded5ed9f9dd81df4794a66159a2ba311c7f574fb53e22469800e97f61974677cff2fa26bca5d0fdfc22059a90498b01855185c230d3963907162d5264ea18800ff9a14a6ba83dc163fba01d53c11fae77f572ed6b3e52ebbd8de4aee3fc0b90cb5c946bd1af7c2195e4215e3ecd014b19fdd278533fb6b38d1462654bcc15b79d662ba5131b7c732236e25a6ddd87ad41eebcea73a32f1fbb4a9f955b03afc1e944e0b23e1c43e98d573de74fcb4152c99665993ef9187f18a538fe720c4d2ad65a855c6c802d7a87d21c90d3b0cdafa065bfd84c44d81cc1eb3d1ce07f67fc1b944621223bc5639b39f07c8df87805bd21063eeb64ddd8cf0e73ec498b3fe97f46af91e752b644d7bf4e71ec22f258de58c963f4be0750f0750755cabeaefb9f66dbe8499cd7512c170a96f9d1f96426c5f2461c5c044cfa0632575dfdb734f0d58d73893b37ebf2f62163a26b16b425cd4514fd5ec88d589fa4c06c03e9579678812e2053a6a634798602495984c523ae316b8a1b22f03a31497bf1dbc7d5f65f0fb7a24fc2f937f7e69dcdec1d37819dbcb5674479f197c5246e13bd73d3d20c9aed6cc1068750a6c5d1332dfa0f9b0832ca6b780c162190c82374c9659c30c9bb6a6f18b7f59b56d131db58e679e484300d2437c7ac6a89f7f551b03a45dc6149ebe5f4af7f23f240bb28720f149d237cc5b24405b3d5dff4276730a8e9fcba279785c7ad9039e24ce3890ade82a9bbb0cdf3e609ab737124bc8f40b98edad4eb8d0bd8de1d662ee0d79903eefc0f2afa6e9759b29aec0502fb662bf626fac4dadde316518550f94ab1f50258fa974d4cf31dccf71e7f789a44e5bebf3c61a28edf3257cab7055abf0b179097632f06cd1ee87904a48373f7540515c9dd576d32060b7f8a08def377fe15398d1a221eddac6863bdc5bda82ccef1684faa7e96865e1c8652462428218310e2480fcf36cbcc79cd1b9762f34cf03cb3b488635bc1e29aaa0dbe70328e640dd8d53698fdff3efc5adb39276b5aca1a745ed4dbfc9735589f474f26d397d48fe94f2976d8373a4e76dd2374df0114211e0a7876988a5f28bce0240c25534dd05922c9594173d8de61606b9cf681dbc01c10241c783904843d0455877dc9f7ac0507eb48ac6575cf7677eda5b00665d4de089902ecf4639e726dcc0fbb458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if k = 256 then 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e458000000000000000000000000000000000000000000000000000000000000000
  else k.factorial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factValue_eq (k : ℕ) : factValue k = k.factorial := by
  unfold factValue
  split_ifs with h h
  · subst k
    decide +kernel
  · subst k
    decide +kernel
  · rfl

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n.Coprime (factValue (cutoff n)))

private theorem test_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [primeTest, decide_eq_true_eq, factValue_eq]
  have hs : n.sqrt ≤ cutoff n := by unfold cutoff; split_ifs <;> simp
  constructor
  · rintro ⟨hn, hc⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun m hm hms hdiv => ?_⟩
    have hg := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega : 0 < m) (hms.trans hs))
    rw [show n.gcd (cutoff n).factorial = 1 from hc] at hg
    have := Nat.le_of_dvd Nat.zero_lt_one hg
    omega
  · intro hp
    have hs' := Nat.sqrt_lt_self hp.one_lt
    have ht : cutoff n < n := by unfold cutoff; split_ifs <;> omega
    exact ⟨hp.two_le, hp.coprime_iff_not_dvd.mpr (fun h => ht.not_ge (hp.dvd_factorial.mp h))⟩

-- The prime count below the starting point is unchanged when composite
-- candidates are skipped. The returned endpoint is checked separately.
private def first : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if primeTest m then m else first k (m + 1)

private theorem count_first (k m : ℕ) :
    Nat.count Nat.Prime (first k m) = Nat.count Nat.Prime m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    unfold first
    split
    · rfl
    · rename_i h
      rw [ih, Nat.count_succ, if_neg (fun hp => h ((test_spec m).mpr hp)), Nat.add_zero]

-- State at row n: p is its prime, c its prime count. Check that the next
-- prime after p*c belongs to the open interval ending at the next row.
private def verify : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | len + 1, n, p, c =>
    let q := first 128 (p + 1)
    let e := c + if primeTest (n + 1) then 1 else 0
    let v := first 128 (p * c + 1)
    primeTest q && primeTest v && decide (p * c < v ∧ v < q * e) &&
      verify len (n + 1) q e

private theorem verify_sound (len n p c : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hi : Nat.count Nat.Prime p + 1 = n) (hc : Nat.primeCounting n = c)
    (h : verify len n p c = true) :
    ∀ j, n ≤ j → j < n + len → ∃ v, v.Prime ∧ a j < v ∧ v < a (j + 1) := by
  induction len generalizing n p c with
  | zero => omega
  | succ len ih =>
    let q := first 128 (p + 1)
    let e := c + if primeTest (n + 1) then 1 else 0
    let v := first 128 (p * c + 1)
    change (primeTest q && primeTest v && decide (p * c < v ∧ v < q * e) &&
      verify len (n + 1) q e) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, test_spec] at h
    obtain ⟨⟨⟨hq, hv⟩, hlo, hhi⟩, htail⟩ := h
    have hqcount : Nat.count Nat.Prime q = n := by
      simpa only [q, count_first, Nat.count_succ, if_pos hp] using hi
    have he : Nat.primeCounting (n + 1) = e := by
      change Nat.count Nat.Prime ((n+1)+1) = _
      rw [Nat.count_succ]
      change Nat.primeCounting n + _ = _
      simp [e, hc, test_spec]
    intro j hj hj'
    rcases eq_or_lt_of_le hj with rfl | hj
    · have hpn : prime n = p := by
        unfold prime
        rw [show n - 1 = Nat.count Nat.Prime p by omega]
        exact Nat.nth_count hp
      have hqn : prime (n + 1) = q := by
        simpa [prime, hqcount] using Nat.nth_count (p := Nat.Prime) hq
      exact ⟨v, hv, by simpa only [a, hpn, hc] using hlo,
        by simpa only [a, hqn, he] using hhi⟩
    · exact ih (n + 1) q e (by omega) hq (by omega) he htail j hj (by omega)

-- Reset to literal prime and count values between blocks. Every boundary
-- is checked against the state reached at the end of the preceding block.
private def block : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, p, c, P, C => decide (p = P ∧ c = C)
  | k + 1, n, p, c, P, C =>
    let q := first 128 (p + 1)
    let e := c + if primeTest (n + 1) then 1 else 0
    let v := first 128 (p * c + 1)
    primeTest q && primeTest v && decide (p * c < v ∧ v < q * e) &&
      block k (n + 1) q e P C

private theorem joinBlocks (k l n p c P C : ℕ) (b : block k n p c P C = true)
    (tail : verify l (n + k) P C = true) : verify (k + l) n p c = true := by
  induction k generalizing n p c with
  | zero =>
    simp [block] at b
    obtain ⟨rfl, rfl⟩ := b
    simpa using tail
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [block, Bool.and_eq_true] at b
    rw [verify, Bool.and_eq_true]
    exact ⟨by simpa only [Bool.and_eq_true] using b.1,
      ih _ _ _ b.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block0 : block 50 1 2 0 233 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block1 : block 50 51 233 15 547 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block2 : block 50 101 547 26 877 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block3 : block 50 151 877 36 1229 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block4 : block 50 201 1229 46 1597 54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5 : block 50 251 1597 54 1993 62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6 : block 50 301 1993 62 2371 70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block7 : block 50 351 2371 70 2749 79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block8 : block 50 401 2749 79 3187 87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block9 : block 50 451 3187 87 3581 95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10 : block 50 501 3581 95 4001 101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11 : block 50 551 4001 101 4421 110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block12 : block 50 601 4421 110 4861 118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block13 : block 50 651 4861 118 5281 126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block14 : block 50 701 5281 126 5701 133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block15 : block 50 751 5701 133 6143 139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block16 : block 50 801 6143 139 6577 146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block17 : block 50 851 6577 146 7001 154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block18 : block 50 901 7001 154 7507 161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block19 : block 50 951 7507 161 7927 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block20 : block 50 1001 7927 168 8389 177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block21 : block 50 1051 8389 177 8837 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block22 : block 50 1101 8837 184 9293 190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block23 : block 50 1151 9293 190 9739 197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block24 : block 50 1201 9739 197 10181 204 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block25 : block 50 1251 10181 204 10663 212 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block26 : block 50 1301 10663 212 11159 217 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block27 : block 50 1351 11159 217 11677 222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block28 : block 50 1401 11677 222 12113 230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block29 : block 50 1451 12113 230 12569 239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block30 : block 50 1501 12569 239 13009 244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block31 : block 50 1551 13009 244 13513 252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block32 : block 50 1601 13513 252 13997 259 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block33 : block 50 1651 13997 259 14533 266 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block34 : block 50 1701 14533 266 14951 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block35 : block 50 1751 14951 272 15413 279 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block36 : block 50 1801 15413 279 15887 283 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block37 : block 50 1851 15887 283 16411 291 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block38 : block 50 1901 16411 291 16921 297 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block39 : block 50 1951 16921 297 17393 303 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block40 : block 50 2001 17393 303 17903 309 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block41 : block 50 2051 17903 309 18329 317 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block42 : block 50 2101 18329 317 18911 324 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block43 : block 50 2151 18911 324 19427 327 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block44 : block 50 2201 19427 327 19913 335 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block45 : block 50 2251 19913 335 20359 342 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block46 : block 50 2301 20359 342 20899 349 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block47 : block 50 2351 20899 349 21391 357 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block48 : block 50 2401 21391 357 21851 363 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block49 : block 50 2451 21851 363 22343 367 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block50 : block 50 2501 22343 367 22853 374 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block51 : block 50 2551 22853 374 23327 378 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block52 : block 50 2601 23327 378 23831 383 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block53 : block 50 2651 23831 383 24317 393 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block54 : block 50 2701 24317 393 24889 401 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block55 : block 50 2751 24889 401 25409 408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block56 : block 50 2801 25409 408 25919 414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block57 : block 50 2851 25919 414 26407 419 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block58 : block 50 2901 26407 419 26893 424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block59 : block 50 2951 26893 424 27457 431 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : verify 3000 1 2 0 = true := by
  apply joinBlocks 50 2950 1 2 0 233 15 block0
  apply joinBlocks 50 2900 51 233 15 547 26 block1
  apply joinBlocks 50 2850 101 547 26 877 36 block2
  apply joinBlocks 50 2800 151 877 36 1229 46 block3
  apply joinBlocks 50 2750 201 1229 46 1597 54 block4
  apply joinBlocks 50 2700 251 1597 54 1993 62 block5
  apply joinBlocks 50 2650 301 1993 62 2371 70 block6
  apply joinBlocks 50 2600 351 2371 70 2749 79 block7
  apply joinBlocks 50 2550 401 2749 79 3187 87 block8
  apply joinBlocks 50 2500 451 3187 87 3581 95 block9
  apply joinBlocks 50 2450 501 3581 95 4001 101 block10
  apply joinBlocks 50 2400 551 4001 101 4421 110 block11
  apply joinBlocks 50 2350 601 4421 110 4861 118 block12
  apply joinBlocks 50 2300 651 4861 118 5281 126 block13
  apply joinBlocks 50 2250 701 5281 126 5701 133 block14
  apply joinBlocks 50 2200 751 5701 133 6143 139 block15
  apply joinBlocks 50 2150 801 6143 139 6577 146 block16
  apply joinBlocks 50 2100 851 6577 146 7001 154 block17
  apply joinBlocks 50 2050 901 7001 154 7507 161 block18
  apply joinBlocks 50 2000 951 7507 161 7927 168 block19
  apply joinBlocks 50 1950 1001 7927 168 8389 177 block20
  apply joinBlocks 50 1900 1051 8389 177 8837 184 block21
  apply joinBlocks 50 1850 1101 8837 184 9293 190 block22
  apply joinBlocks 50 1800 1151 9293 190 9739 197 block23
  apply joinBlocks 50 1750 1201 9739 197 10181 204 block24
  apply joinBlocks 50 1700 1251 10181 204 10663 212 block25
  apply joinBlocks 50 1650 1301 10663 212 11159 217 block26
  apply joinBlocks 50 1600 1351 11159 217 11677 222 block27
  apply joinBlocks 50 1550 1401 11677 222 12113 230 block28
  apply joinBlocks 50 1500 1451 12113 230 12569 239 block29
  apply joinBlocks 50 1450 1501 12569 239 13009 244 block30
  apply joinBlocks 50 1400 1551 13009 244 13513 252 block31
  apply joinBlocks 50 1350 1601 13513 252 13997 259 block32
  apply joinBlocks 50 1300 1651 13997 259 14533 266 block33
  apply joinBlocks 50 1250 1701 14533 266 14951 272 block34
  apply joinBlocks 50 1200 1751 14951 272 15413 279 block35
  apply joinBlocks 50 1150 1801 15413 279 15887 283 block36
  apply joinBlocks 50 1100 1851 15887 283 16411 291 block37
  apply joinBlocks 50 1050 1901 16411 291 16921 297 block38
  apply joinBlocks 50 1000 1951 16921 297 17393 303 block39
  apply joinBlocks 50 950 2001 17393 303 17903 309 block40
  apply joinBlocks 50 900 2051 17903 309 18329 317 block41
  apply joinBlocks 50 850 2101 18329 317 18911 324 block42
  apply joinBlocks 50 800 2151 18911 324 19427 327 block43
  apply joinBlocks 50 750 2201 19427 327 19913 335 block44
  apply joinBlocks 50 700 2251 19913 335 20359 342 block45
  apply joinBlocks 50 650 2301 20359 342 20899 349 block46
  apply joinBlocks 50 600 2351 20899 349 21391 357 block47
  apply joinBlocks 50 550 2401 21391 357 21851 363 block48
  apply joinBlocks 50 500 2451 21851 363 22343 367 block49
  apply joinBlocks 50 450 2501 22343 367 22853 374 block50
  apply joinBlocks 50 400 2551 22853 374 23327 378 block51
  apply joinBlocks 50 350 2601 23327 378 23831 383 block52
  apply joinBlocks 50 300 2651 23831 383 24317 393 block53
  apply joinBlocks 50 250 2701 24317 393 24889 401 block54
  apply joinBlocks 50 200 2751 24889 401 25409 408 block55
  apply joinBlocks 50 150 2801 25409 408 25919 414 block56
  apply joinBlocks 50 100 2851 25919 414 26407 419 block57
  apply joinBlocks 50 50 2901 26407 419 26893 424 block58
  apply joinBlocks 50 0 2951 26893 424 27457 431 block59
  rfl

theorem bounded : OMA.R_oeis_a128930_R1.H1 := by
  intro n hn hlim
  exact verify_sound 3000 1 2 0 (by decide) Nat.prime_two (by decide)
    Nat.primeCounting_one checked n hn (by omega)

end PrimeIntervalCertificate

theorem OMA.solution : OMA.R_oeis_a128930_R1.H1 := PrimeIntervalCertificate.bounded
