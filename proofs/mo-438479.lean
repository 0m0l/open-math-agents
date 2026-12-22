import OMAStatements.S_mo_438479
/- A negative weighted mean for MathOverflow 438479.
Question by Dr. Pi on MathOverflow. Formal statement by @MBMMurad.
Background on unrestricted odd variables: Conrey, Farmer and Soundararajan,
arXiv:math/9903197. Here both variables are restricted to be squarefree.

The answer to the proposed divergence is no. The proof uses a positive
cubic average, a signed quadratic Gauss sum, Poisson summation, and
a kernel-checked sign certificate. The final limit is AM.negative_average.
-/
namespace NC
def scale : Nat := 1000000000
def offset : Nat := 64000000000
def lg (n : Nat) : Nat := (
    (0x2e513c32b726b64e2b9266c47dc8b8f236e41f219571f0d536b8e904e15c6ccb976e32885ed7175477cb8ab1defdc4dc803ee22fe7f370f8b78db86cb55ddc2e835bee1353f35707b212ab82dc906dc0efc8cae038830d6ffc7ff7b7ee56badbef327b2df39aa956f7ccf7eb7ae5c3a5bcf24066de38acb96efc0b29b76dd7375baed005add3580216e7a2e47b72cc554db8e3548adc301b3b6df73408b6eb24275b6d5296edb2874356d731779b6a8f1315b4c26b02da1e80fd6cedd389b66629e55b2ab04bad912373b6c676303b622cba5db08ee17ad8038c4f6bdfc090b5ded3c15ae6deba2d6f275556b56e6b2b59a3f755ac480cead5dee7176acccfc6b5550beadaa1d2e7ad4c8d6176a417603b50f3637da7ed38dad3b0368169b4d374b4c8bb5d5a5b813e2d294fc2d6926e1fbb4819846da37da6cad1771aa168979b4fb439c9c9da13dd80ad05685036806f8f7b3f14ca3d9ef88d62cf332e1b6774f44cb3a81d7c59cadabd6ce0d085166e18675b35e38df59a5d179ecce405a9664ca866b3139b40d9806b41ecbb817b765b652ddb2c840f8d95aa63e2ca892fa7651e7e63b27c2644593480896c9573e3164852343b22f4742590df82f6c822339763ea398fb1e19ff3d8e70b2cec6e9ff9f634db91bb1932c3ad8bfb76e6c5ae918d62af9978b143e7d6d897fad02c46fd81f620fd1f4b0f3ce66d86fd31cec32dc187616e5997b0a2db64d8473e0d6c1e83b6760cb271eb0510a27581e39476c09f32c9602630faaffe55dc57f4c25d6bf5294135f7f6d4bafaab98957cad6ccebe024b0d5ed6d1dfaf56300a57a073feabcae42cb5e2c542aaf00b40ed77597446bb5665b15d7fe947aeaa4017d74a3dd8ab9fa9d655cd185efae52ce75d71e64ddeb89ad2c35c211e79adfa5947d6f2095c6b736eddb5b6ea6d1ada0da75d6c52841eb5ced5e55aba1277ad464bb1d697be602b46271335a035478aceaa673d669c86bab2f1a52d594a5f68ac8de3f5563b42f96b17c563d588f255bac2ffd31d60c2a7e6b00267c757d197e3abd0eadf55dc7b4daae83bc1b5711a805ab70a56f55ac31966ad00346d564f4633ab0f2508557b49626ab77b0b9558a6246aaac6181d549be936a9ea0fc154c2eb75aa485262d5178ce26a8572ef153f8d04aa9e2eedad4e4afdbaa6beea55532bfe9ea97c2dbe54b122ddea5211c83525c638aa9140581d47ce116aa37d9e815189eb60a8aa6c33d447e580aa1d447b950b4819ea83f5778d4122adfaa024eddb4fdc10e3a7d2bc82d3dbabbe69e6f64c54f0082e1a764900cd3a4626aa9cb37e674e21c052a6f4c652536c48f1a9af10aa74d3fb0e4a68353095333591d29927d7434c5a3b2fa610295852f98c6de9757afaf4b71449fa59b3bced2bedc18295805ce94a84b164a5247c5cd28340fee93a1a5614994645fa4abdc45d246b3ad691bb4cc148a03f0aa4314c1852092c53e8fcd13c547a82161a3b4bba1d1caa2bfa8dd6b80b46abe9cba33619dfd18b0e5468bd7f3db45ab74fda2b554f5514a6606e89d07deb44a69ddba2325a175108a053287c00927439d3d5ca1ad1580d0c5b335e85a64465428f2a63a125725dd081942168382da1b417c399aa09b5ab8d03c37f5a8155701340643d47a00eb7664ff592f3e7f1da70b3f4705229f7f6feacfad98b2a7cdb1a573e245e1f9eed6a64cf643c1227a8d5f773cfc12399e588b6dcf196f2c6783405993bcde8369dc0b5fc4ecd2345a75ce95213a99a3639d25cb434e7f48bbe735c8f19395f034c9c87aa8a4e2fcef2270dd6c8f381dc36a9be631044ddea43c66e509de336d59acd9b4139a44d8bb5c7e6bb58a0f35863bb29a989ce6cd36ef7fa690b8dc9342f531b99ec309acce03bf0e6651fa9532d0884c993bc7a24c8784296638815b531697c4b988731aa4c2caf93260ad17032ff9c93b97ce3adc4bcfa3cbe5dc027992e8101b79710ab854b70447665ac0605b2cfeb007964e47ae4b0e7306a57acc8432b7255489586ceae4aaa0e87a5484528329db687194b9faa54a42f35765145dc5d2839553393e77feb49d8fadc64df02aa5268b7ab6930f0c66c96bfb2d64a81e6fb24d12a25923046cd48fbc6ade46f99c912309a502914acdc5c8882b9ca4355b46921341b37905e36e74810f38ca3f9471131f4fa8dd8f6a0d91c795e2cd23bb3e9a31d5b539e8e6dd192c716b7b4237b203dd1b5607af8d68f590469329cc2338c6d55193e94378c5add2cc60ae8db62f4093551713a71b8b42dad1457d9bbda2acb993d14d3c7f38a202d0e44eadf036262a4d09127d520988f1fb754452434da21591985100e6d1f87b752cdc3b34b4fa1c53f58b0d8504a1866f2079430d6961a17164fa30adebcee85182ccb425ffc882119af4f10818e61e83b1140fc1aa4cc3e0bdbf20505306b8a82383dd640eb8676a05d26bdb0221bf1c80abd1f8c022b4915ff766e62fee8bf077f09aaa2bf4eb9229f8bead10fb8093f97d4f4245be6e43b59f1a0308af7e3850b7b799c033d7fc4ac5ea0dea10f40abd7279852451bc815c609e1f82206efedfe0a776d86a0bb70c43b9d94bb192eb8331c6752d72f03a4b2ef75cff0ee14e6bdd6f272be4b88b90d1b9d1c5ca1eb2e18e26c17017adf9b7b213fc9bab139c4dbdfd55e6d2ec1d736344a3bdae747830d59828da69f5272eb48bff731a0d0f152ce92eede66573e4232ae89d159169b6aac69d67de62393d61308ca6e697fb84b60bd6d40c65d71ec23ae0f642556aef738ab28f3f3157c04961ab11e4ab551becf40a54258b250b4c88ca753346c531c40ada941caa9947767d34224faa41105edf9027bf1c28539fe1dc29ab3051b4bfdc25b052a12c5920bdbf200a54258b00000000000000000 : Nat) >>> (33 * n)) % 8589934592
def num (n : Nat) : Nat := (
    (0x29c057cc537c41f0dcf77b4297ac237a43d79c037940b284f17840577cef0d47704ced0ac3b75ceb7542774ce926c1d73c4d73473044e572439104e37147170c0570407254df1646f6ecdd054376dcdb6d46d074d96c4036bcd723c6b6ac47154350bcd36942368cd16840d67c1767467224cd6641165ccb0146564cc96440563cc76340b13cc520c0761c4161461204c1604035fcbf5f4135ec155e42f014bb5d45d5ccb90a4175bcb75b40d02cb504c0559cb31dc5958c3b5840b09c235741d56cad1cc2b01c39554551c40d5441553ca71bc5352c375242951ca31040350ca11ac054fc354f44f08c9d4e4274dc9b4d44d4cc114c413194974b4054ac9502c250ec154944948c1d044030a48f04c4746c2f464231748b454170dc8909c1143c0543443164854240b41c830744140c81404011547f3f4153ec0514c1f3dc2908c3d00c0b3c4053bc773b43b3ac273a41d134733943938c710140737c6f3743736c6d3640335c6b11c3534c233440d05c673341132c653240531c0b3140710461304032fc130542f2ec5d2e4172dc0d2d4052cc590ec0b08c1d2b42b0e4550341529c530dc2928c03284050d44f2742726c4d0441325c0525425054490740323c470bc2322c1722411014432140b20c41204011fc150141f0a43d02c051dc3b09c1d1cc391c4071bc371b4031ac3508c0d19c111940502c071840304c2f17417034051640b0742b1541514c2900c0513c2713413014251240311c2305c1110c0b104010541f0f4050ec1d0e4070dc030d40d0440501c030bc170140b0ac150a40509c130940308c1102c0107c050740700c0d0140305c0b0540504c0304401014070340302c0500c0101c030140100c0100401 : Nat) >>> (10 * n)) % 1024
def den (n : Nat) : Nat := (
    (0x700063e81c1200200c04610e0383d80c14803e3d00112600c2003c90a0083c03c0240900305001803c4f0481100383a83a88001e3a0200e7090030398e50500c0391300723f0020e1008190380360983783f0100483704a0f006e060400d90043604207006c3e018036036080350d30403483c11800e3f0080f00681703f0cd0183903c004066380440c9006500320c70100c0318580083601c0c306216030920004300301000182f8080d2030010360bb0803603901c0182e03e0de0100202d80a0082d02d06005a360140b100c0700c0af0282b82b86002c010140c006c130038a90203302a04c054298180c002a3702902a0042d0300480062d01209f0500802789d038270300d0060268060ba014110260b00082a0258080260900809304a310090090040602a0100482381008d0301002308b02009022820012220020870440f0280a2010210210140542602c081001120200900201f8018380202300e01803e008030790081e0240a003c2400e07501e100240730501c81c8040081c02607e0482501b8800042101b0300361a81007800e0401a07e0181e019888006190040630080e018861004180060100301b0200720181f00405b0081681682800c0600a05702c0a01b0070201501503002a148010600060901404f0381801800c0141300204b0260401281200415012020030118080450120101105001010815058001100080030200700f8060081200f01c01e12014039008130120370040d80d82000e0d006033006020020310040300c0400180200202d00c0500b0360200a80a8020060a00e030014010098250040900c0100120880402a0010400801f008078078280080900101b00e030018040040600600400c0580801500607005013004060048080010400200f00800803803004030030100060280100900101002007004018018020010100100300100800400801 : Nat) >>> (11 * n)) % 2048
def mob (n : Nat) : Nat := (
    (0x9286a18190a0668a900024208908a26282120a4402898a2a4a1018980400a1862a42a4500a052005a92840885a8a0422a18898490a5a022424010aa06a20918a452289022042a8988084a89110024a8a1086066001882a410498a204a2a148684a0a100215088908a042841282a420890940420818a204408128006022a : Nat) >>> (2 * n)) % 4
def ap (n : Nat) : Nat := (
    (0xa3f7ad2ab729f91c931f5ee8c034adb1252d7f0dfa91683569622cd2b333b8ddf5c284706adc9304a026b53f08a3f19eb71997febc92f6eca93c6173ac09243ee8d56c78d1511a323125f6b768b03638c5402c92dad6f230b52ba1f20de2a8bb93ea5897cfe8ba135ab61298df192ca66a3e7f6caa8fbb4db100b0166808297c92aeea722f574389e35b0b0c68545c929fc521eeda8cc92981969b6869c9c4a69cf22e63e6c92888ea74705b090911e5722de707a3dd8d071f60eeeb5e1691238c5402c9268a56ce6b9c1a3d9e55f22ce6a0abe1a5d282de59ac924ff5ec96e14992f31a1e821916ec923f2128afa7adb85b23bb1f2042c899c6d92b8ac088c92254da93c6173c921c892a7b95a88e406b4b1efe252b0c1458a8abcd0ea4ac90d317bbd21a19428d3229aba4c91ef73dfab90a9c91e62dec575810a3c610f6f0ed880abbf2696796e44bb0a95ceb1eb6041a3c1c20aa701ba2c91b67527129a73b56fef4ab745ace8e31500b1e8fd9eb688a1f28a36c58c918e936b729f918bf8715f2260decc917a08e6168cd2aba5509722568c8a3b40e4ece6b9c1b7651a02130fdd2c914fb131e3ee59a147ac8722414578f0342c693c6173c912ec7f22364d3a3aa36929625f3fc91184364bcc687b62abd6b15f0c798e31500ac1c2ac7c90f59667fcd029b05736f2a55a17da11c1ab70631707c90d1c8a894dd06ab79657e9eca4f4985a334b21fbdb9c005e2ea38c5402c90a031b21ef64e8b3da4131d87a54ab69275688f5fc7c907988ee8d56c79a020a5e6b53f08c905f0727e83e7ec90518bf21c84b48883e717147ad9ab39ae70674705b0b49249a292b2434a3825f6af0ed880c900bc124bcc687ab45d853219e6b0a0b7966b1ce7945c8fdfdde0d5a588aff0f93f13a5d7fa37524ef2180cf0a244d8e693c6173b5f31caeb1bc563a36e2a82b729f91b435678287c8378c8f730af1c6fb357eae42a721519a1c8f522c66808297c8f416c6a21ea0aa35f69929794401c8f1f45e7129a73ab087b5300178baa3579b1f211eb17af9db07e38c5402b4b762bf210cd31985a334b11ba6d9aaf158d24bcc687c8ea074f1ba3eb7a3470c0ea0c3decbf059dc293c6173af6e3f3ab773d3987707d8b1b588d9c8e3e3ea8650a34c8e29c4e6b53f089ff340a720abe12c8dfff02796e44ba08645bb2096d1189350496fc16770c8dbee4e38c5402c8da89271ab4b88a321905aac4cd4daaa1db9e6168cd2c8d6395f2053d429fa0f9fa8913639af00cb9a851eb21c8d1b6772663e3786bbbc4f2023b57b2c60ad24bcc687c8ccfcc2b729f91a300d2b70dfa916b34accce84706ad9ad4fc231997feba4f185cee8d56c7c8c497da38c5402c8c2d4aea8bb93ea2e84d6b192ca66aa3eed366808297c8bd5d0f0c6854587bb6a329b6869cc8b98f9a74705b0c8b79c1f1f60eee8e31500ace6b9c1c8b39a8282de59ab25b8526821916ea2be9eb71f2042cae2b022293c6173a9ee56a31efe252a2af343b17bbd21c8a6ae91fab90a9b15d6042f0ed8809e5b912f1eb6041a9c06e8a7129a73add16b3b1e8fd9ea28db162b729f91c89837b26168cd2c895a322ce6b9c184c3f74b1e3ee59c890515e93c6173c88d934e9625f3f92f31a1f15f0c79b070ab1e7fcd029a95685f70631707a253741a9eca4f4c87ef6e638c5402c87bd93b1d87a54a23d7f1ee8d56c79ad4fc227e83e7ec87212d3147ad9a9d1c16c292b2434bc3b62024bcc687c8679ac31ce79458356962313a5d7fc86033c293c6173ac6f158eb729f91a1f20de31c6fb35c85466866808297a887a82a97944019c4a69cf00178bac847ac5e38c5402c84334c711ba6d992f31a1f1ba3eb7a830f7b293c6173addcf4e71b588d9a19428d26b53f08c82af84a796e44bc825b446fc167708e31500b1ab4b88ab1335366168cd2c814f50a8913639a147ac872663e37c808ed5e4bcc687adca7e470dfa916a11c1ab71997febba355b1e38c5402aa2ee4fb192ca669a020a5f0c68545a6da1a7274705b0c7d83bbace6b9c1a0b7966a821916ec7c810b293c6173c7bf894b17bbd217eae42a6f0ed880c7ad81067129a73c7a3f67ab729f91985a334ace6b9c1c78fb96693c6173a5897cff15f0c799ff340a70631707a7b293d238c5402c761e952e8d56c79fa0f9fb147ad9aa4ac90d24bcc687c739e51713a5d7fa4f185ceb729f91c71becd66808297a5e5100700178ba8e31500b11ba6d9c6e8fade93c6173c6d623666b53f089e5b912efc16770c6ad2e226168cd2a244d8e72663e3792f31a1f0dfa916c665ffae38c5402c64b299b0c685459d1c16c2ce6b9c1a08645ba93c6173c5eef486f0ed8809c4a69ceb729f91b39ae70693c6173c57c31e706317078e31500ae8d56c7c51eb66a4bcc687c4e975feb729f919a020a5f00178bac46e9b6693c61739ad4fc22fc16770985a334b2663e37c37ea45a38c5402c31a1516ce6b9c1a4f185cef0ed880adca7e4693c6173c18c5c1ee8d56c792f31a1eb729f91c005e2ea93c6173bf059dc32663e378e31500ace6b9c1bc3b620293c6173ba355b1eb729f91a4f185cf2663e37b39ae70693c6173adca7e472663e37a4f185cf2663e37c998f8dfb9aca00 : Nat) >>> (30 * n)) % 1073741824
def poly (h d : Nat) : Nat :=
  let u := h * h
  let v := d * d
  let w := offset * (v - u)
  let r := offset
  let r := ((r - 2) * u + w) / v
  let r := ((r + 9) * u + w) / v
  let r := ((r + 40) * u + w) / v
  let r := ((r - 170) * u + w) / v
  let r := ((r - 682) * u + w) / v
  let r := ((r + 2627) * u + w) / v
  let r := ((r + 9691) * u + w) / v
  let r := ((r - 34229) * u + w) / v
  let r := ((r - 115501) * u + w) / v
  let r := ((r + 371583) * u + w) / v
  let r := ((r + 1137120) * u + w) / v
  let r := ((r - 3301711) * u + w) / v
  let r := ((r - 9070850) * u + w) / v
  let r := ((r + 23507400) * u + w) / v
  let r := ((r + 57272002) * u + w) / v
  let r := ((r - 130689546) * u + w) / v
  let r := ((r - 278171124) * u + w) / v
  let r := ((r + 549786848) * u + w) / v
  let r := ((r + 1004077356) * u + w) / v
  let r := ((r - 1685843071) * u + w) / v
  let r := ((r - 2589600521) * u + w) / v
  let r := ((r + 3626899967) * u + w) / v
  let r := ((r + 4638528144) * u + w) / v
  let r := ((r - 5512226965) * u + w) / v
  let r := ((r - 6579736267) * u + w) / v
  let r := ((r + 12566370614) * u + w) / v
  r + 4 * (lg d - lg h) - 5688600000
def raw (h d : Nat) : Nat :=
  let g := Nat.gcd h d
  let a := num h * num d * den g
  let b := den h * den d * num g
  (poly h d * a + offset * (b - a)) / b
def acc (f : Nat → Nat) (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n a => a + f (n+1)) k
def row (d : Nat) : Nat :=
  let z := acc (fun h => raw h d) d / d
  if mob d = 0 then (offset * (d+1) + ap d - z) / d
  else if mob d = 2 then (offset * (d-1) + z - ap d) / d
  else offset
def subtotal (n : Nat) : Nat := acc (fun i => row (2*i-1)) n
end NC
namespace NC
def primeCode (p : Nat) : Bool :=
  Nat.testBit 1643489790079051446594178525504912537670557559936044099205162721893035638970193795282183888721142563635467015861974791565738697561363611450442116638888 p
def testRange (f : Nat → Bool) (k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i) k
theorem testRange_iff (f : Nat → Bool) (k : Nat) :
    testRange f k = true ↔ ∀ i < k,f i = true := by
  induction k with
  | zero =>
    exact ⟨fun _ _ hi => (Nat.not_lt_zero _ hi).elim,fun _ => rfl⟩
  | succ k ih =>
    change (testRange f k && f k) = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,hk⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
      · exact h i h'
      · exact hk
    · exact fun h => ⟨fun _ hi => h _ (Nat.lt_succ_of_lt hi),h _ (Nat.lt_succ_self _)⟩
def trialPrime (p : Nat) : Bool :=
  decide (2 < p) && testRange (fun i => decide (i+2 < p → p % (i+2) ≠ 0)) 21
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem prime_bits :
    testRange (fun p => decide (primeCode p = trialPrime p)) 502 = true := by
  decide +kernel
theorem prime_iff {p:ℕ} (hp : p ≤ 501) : primeCode p = true ↔ p.Prime ∧ 2 < p := by
  have he : primeCode p = trialPrime p :=
    of_decide_eq_true ((testRange_iff _ _).mp prime_bits p (Nat.lt_succ_of_le hp))
  rw [he,trialPrime,Bool.and_eq_true,decide_eq_true_eq,testRange_iff]
  constructor
  · rintro ⟨h,hd⟩
    have hroot : p.sqrt < 23 := Nat.sqrt_lt'.mpr (hp.trans_lt (by decide))
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨h.le,?_⟩,h⟩
    intro m hm hm' hdiv
    have ht : m - 2 + 2 < p → p % (m - 2 + 2) ≠ 0 :=
      of_decide_eq_true (hd (m-2) (by omega))
    rw [Nat.sub_add_cancel hm] at ht
    exact ht (hm'.trans_lt (Nat.sqrt_lt_self (by omega))) (Nat.mod_eq_zero_of_dvd hdiv)
  · rintro ⟨h,ht⟩
    refine ⟨ht,fun i _ => decide_eq_true ?_⟩
    exact fun hi hd => (Nat.prime_def_lt'.mp h).2 (i+2) (by omega) hi
      (Nat.dvd_of_mod_eq_zero hd)
end NC
namespace NC
def prodN (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i a => a * f i) n
def rn (n : Nat) := prodN (fun p => if primeCode p && n % p == 0 then p else 1) 502
def rd (n : Nat) := prodN (fun p => if primeCode p && n % p == 0 then p+1 else 1) 502
def an (n : Nat) := prodN (fun p => if primeCode p && !((2*n) % p == 0) then p*(p+1)-1 else 1) 502
def ad (n : Nat) := prodN (fun p => if primeCode p && !((2*n) % p == 0) then p*(p+1) else 1) 502
def tbl (n : Nat) : Bool :=
  decide (0 < den n) && decide (num n * rd n = den n * rn n) &&
    decide (ap n * (den n * ad n) ≤ scale * (num n * an n)) &&
    decide (scale * (num n * an n) ≤ (ap n + 1) * (den n * ad n))
def row_safe (d : Nat) : Bool :=
  let z := acc (fun h => raw h d) d / d
  decide (mob d = 0 → z ≤ offset * (d+1) + ap d) &&
    decide (mob d = 2 → ap d ≤ offset * (d-1) + z)
def checkAll (f : Nat → Bool) (s n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && f (s+i)) n
theorem ofCheck {f : Nat → Bool} {s n k : Nat} (h : checkAll f s n = true)
    (hk : s ≤ k) (hl : k < s + n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (checkAll f s n && f (s+n)) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : k = s+n
    · rw [he]
      exact h.2
    exact ih h.1 (by omega)
end NC
namespace NC
def safeI (i : Nat) := row_safe (2*i+1)
theorem cover {f : Nat → Bool} (s n : Nat)
    (h : ∀ i < s,f i = true) (hb : checkAll f s n = true) :
    ∀ i < s + n,f i = true := by
  intro i hi
  by_cases hs : i < s
  · exact h i hs
  · exact ofCheck hb (by omega) hi
def tblI (i : Nat) := tbl (i+1)
theorem tblI0 : ∀ i < 0,tblI i = true := by intro i h; omega
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI10 : ∀ i < 10,tblI i = true :=
  cover 0 10 tblI0 (by decide +kernel)
theorem tblI20 : ∀ i < 20,tblI i = true :=
  cover 10 10 tblI10 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI30 : ∀ i < 30,tblI i = true :=
  cover 20 10 tblI20 (by decide +kernel)
theorem tblI40 : ∀ i < 40,tblI i = true :=
  cover 30 10 tblI30 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI50 : ∀ i < 50,tblI i = true :=
  cover 40 10 tblI40 (by decide +kernel)
theorem tblI60 : ∀ i < 60,tblI i = true :=
  cover 50 10 tblI50 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI70 : ∀ i < 70,tblI i = true :=
  cover 60 10 tblI60 (by decide +kernel)
theorem tblI80 : ∀ i < 80,tblI i = true :=
  cover 70 10 tblI70 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI90 : ∀ i < 90,tblI i = true :=
  cover 80 10 tblI80 (by decide +kernel)
theorem tblI100 : ∀ i < 100,tblI i = true :=
  cover 90 10 tblI90 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI110 : ∀ i < 110,tblI i = true :=
  cover 100 10 tblI100 (by decide +kernel)
theorem tblI120 : ∀ i < 120,tblI i = true :=
  cover 110 10 tblI110 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI130 : ∀ i < 130,tblI i = true :=
  cover 120 10 tblI120 (by decide +kernel)
theorem tblI140 : ∀ i < 140,tblI i = true :=
  cover 130 10 tblI130 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI150 : ∀ i < 150,tblI i = true :=
  cover 140 10 tblI140 (by decide +kernel)
theorem tblI160 : ∀ i < 160,tblI i = true :=
  cover 150 10 tblI150 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI170 : ∀ i < 170,tblI i = true :=
  cover 160 10 tblI160 (by decide +kernel)
theorem tblI180 : ∀ i < 180,tblI i = true :=
  cover 170 10 tblI170 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI190 : ∀ i < 190,tblI i = true :=
  cover 180 10 tblI180 (by decide +kernel)
theorem tblI200 : ∀ i < 200,tblI i = true :=
  cover 190 10 tblI190 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI210 : ∀ i < 210,tblI i = true :=
  cover 200 10 tblI200 (by decide +kernel)
theorem tblI220 : ∀ i < 220,tblI i = true :=
  cover 210 10 tblI210 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI230 : ∀ i < 230,tblI i = true :=
  cover 220 10 tblI220 (by decide +kernel)
theorem tblI240 : ∀ i < 240,tblI i = true :=
  cover 230 10 tblI230 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI250 : ∀ i < 250,tblI i = true :=
  cover 240 10 tblI240 (by decide +kernel)
theorem tblI260 : ∀ i < 260,tblI i = true :=
  cover 250 10 tblI250 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI270 : ∀ i < 270,tblI i = true :=
  cover 260 10 tblI260 (by decide +kernel)
theorem tblI280 : ∀ i < 280,tblI i = true :=
  cover 270 10 tblI270 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI290 : ∀ i < 290,tblI i = true :=
  cover 280 10 tblI280 (by decide +kernel)
theorem tblI300 : ∀ i < 300,tblI i = true :=
  cover 290 10 tblI290 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI310 : ∀ i < 310,tblI i = true :=
  cover 300 10 tblI300 (by decide +kernel)
theorem tblI320 : ∀ i < 320,tblI i = true :=
  cover 310 10 tblI310 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI330 : ∀ i < 330,tblI i = true :=
  cover 320 10 tblI320 (by decide +kernel)
theorem tblI340 : ∀ i < 340,tblI i = true :=
  cover 330 10 tblI330 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI350 : ∀ i < 350,tblI i = true :=
  cover 340 10 tblI340 (by decide +kernel)
theorem tblI360 : ∀ i < 360,tblI i = true :=
  cover 350 10 tblI350 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI370 : ∀ i < 370,tblI i = true :=
  cover 360 10 tblI360 (by decide +kernel)
theorem tblI380 : ∀ i < 380,tblI i = true :=
  cover 370 10 tblI370 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI390 : ∀ i < 390,tblI i = true :=
  cover 380 10 tblI380 (by decide +kernel)
theorem tblI400 : ∀ i < 400,tblI i = true :=
  cover 390 10 tblI390 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI410 : ∀ i < 410,tblI i = true :=
  cover 400 10 tblI400 (by decide +kernel)
theorem tblI420 : ∀ i < 420,tblI i = true :=
  cover 410 10 tblI410 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI430 : ∀ i < 430,tblI i = true :=
  cover 420 10 tblI420 (by decide +kernel)
theorem tblI440 : ∀ i < 440,tblI i = true :=
  cover 430 10 tblI430 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI450 : ∀ i < 450,tblI i = true :=
  cover 440 10 tblI440 (by decide +kernel)
theorem tblI460 : ∀ i < 460,tblI i = true :=
  cover 450 10 tblI450 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI470 : ∀ i < 470,tblI i = true :=
  cover 460 10 tblI460 (by decide +kernel)
theorem tblI480 : ∀ i < 480,tblI i = true :=
  cover 470 10 tblI470 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem tblI490 : ∀ i < 490,tblI i = true :=
  cover 480 10 tblI480 (by decide +kernel)
theorem tblI500 : ∀ i < 500,tblI i = true :=
  cover 490 10 tblI490 (by decide +kernel)
theorem tblI501 : ∀ i < 501,tblI i = true :=
  cover 500 1 tblI500 (by decide +kernel)
end
theorem safeI0 : ∀ i < 0,safeI i = true := by intro i h; omega
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI5 : ∀ i < 5,safeI i = true :=
  cover 0 5 safeI0 (by decide +kernel)
theorem safeI10 : ∀ i < 10,safeI i = true :=
  cover 5 5 safeI5 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI15 : ∀ i < 15,safeI i = true :=
  cover 10 5 safeI10 (by decide +kernel)
theorem safeI20 : ∀ i < 20,safeI i = true :=
  cover 15 5 safeI15 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI25 : ∀ i < 25,safeI i = true :=
  cover 20 5 safeI20 (by decide +kernel)
theorem safeI30 : ∀ i < 30,safeI i = true :=
  cover 25 5 safeI25 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI35 : ∀ i < 35,safeI i = true :=
  cover 30 5 safeI30 (by decide +kernel)
theorem safeI40 : ∀ i < 40,safeI i = true :=
  cover 35 5 safeI35 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI45 : ∀ i < 45,safeI i = true :=
  cover 40 5 safeI40 (by decide +kernel)
theorem safeI50 : ∀ i < 50,safeI i = true :=
  cover 45 5 safeI45 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI55 : ∀ i < 55,safeI i = true :=
  cover 50 5 safeI50 (by decide +kernel)
theorem safeI60 : ∀ i < 60,safeI i = true :=
  cover 55 5 safeI55 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI65 : ∀ i < 65,safeI i = true :=
  cover 60 5 safeI60 (by decide +kernel)
theorem safeI70 : ∀ i < 70,safeI i = true :=
  cover 65 5 safeI65 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI75 : ∀ i < 75,safeI i = true :=
  cover 70 5 safeI70 (by decide +kernel)
theorem safeI80 : ∀ i < 80,safeI i = true :=
  cover 75 5 safeI75 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI85 : ∀ i < 85,safeI i = true :=
  cover 80 5 safeI80 (by decide +kernel)
theorem safeI90 : ∀ i < 90,safeI i = true :=
  cover 85 5 safeI85 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI95 : ∀ i < 95,safeI i = true :=
  cover 90 5 safeI90 (by decide +kernel)
theorem safeI100 : ∀ i < 100,safeI i = true :=
  cover 95 5 safeI95 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI105 : ∀ i < 105,safeI i = true :=
  cover 100 5 safeI100 (by decide +kernel)
theorem safeI110 : ∀ i < 110,safeI i = true :=
  cover 105 5 safeI105 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI115 : ∀ i < 115,safeI i = true :=
  cover 110 5 safeI110 (by decide +kernel)
theorem safeI120 : ∀ i < 120,safeI i = true :=
  cover 115 5 safeI115 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI125 : ∀ i < 125,safeI i = true :=
  cover 120 5 safeI120 (by decide +kernel)
theorem safeI130 : ∀ i < 130,safeI i = true :=
  cover 125 5 safeI125 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI135 : ∀ i < 135,safeI i = true :=
  cover 130 5 safeI130 (by decide +kernel)
theorem safeI140 : ∀ i < 140,safeI i = true :=
  cover 135 5 safeI135 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI145 : ∀ i < 145,safeI i = true :=
  cover 140 5 safeI140 (by decide +kernel)
theorem safeI150 : ∀ i < 150,safeI i = true :=
  cover 145 5 safeI145 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI155 : ∀ i < 155,safeI i = true :=
  cover 150 5 safeI150 (by decide +kernel)
theorem safeI160 : ∀ i < 160,safeI i = true :=
  cover 155 5 safeI155 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI165 : ∀ i < 165,safeI i = true :=
  cover 160 5 safeI160 (by decide +kernel)
theorem safeI170 : ∀ i < 170,safeI i = true :=
  cover 165 5 safeI165 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI175 : ∀ i < 175,safeI i = true :=
  cover 170 5 safeI170 (by decide +kernel)
theorem safeI180 : ∀ i < 180,safeI i = true :=
  cover 175 5 safeI175 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI185 : ∀ i < 185,safeI i = true :=
  cover 180 5 safeI180 (by decide +kernel)
theorem safeI190 : ∀ i < 190,safeI i = true :=
  cover 185 5 safeI185 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI195 : ∀ i < 195,safeI i = true :=
  cover 190 5 safeI190 (by decide +kernel)
theorem safeI200 : ∀ i < 200,safeI i = true :=
  cover 195 5 safeI195 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI205 : ∀ i < 205,safeI i = true :=
  cover 200 5 safeI200 (by decide +kernel)
theorem safeI210 : ∀ i < 210,safeI i = true :=
  cover 205 5 safeI205 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI215 : ∀ i < 215,safeI i = true :=
  cover 210 5 safeI210 (by decide +kernel)
theorem safeI220 : ∀ i < 220,safeI i = true :=
  cover 215 5 safeI215 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI225 : ∀ i < 225,safeI i = true :=
  cover 220 5 safeI220 (by decide +kernel)
theorem safeI230 : ∀ i < 230,safeI i = true :=
  cover 225 5 safeI225 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI235 : ∀ i < 235,safeI i = true :=
  cover 230 5 safeI230 (by decide +kernel)
theorem safeI240 : ∀ i < 240,safeI i = true :=
  cover 235 5 safeI235 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem safeI245 : ∀ i < 245,safeI i = true :=
  cover 240 5 safeI240 (by decide +kernel)
theorem safeI250 : ∀ i < 250,safeI i = true :=
  cover 245 5 safeI245 (by decide +kernel)
theorem safeI251 : ∀ i < 251,safeI i = true :=
  cover 250 1 safeI250 (by decide +kernel)
end
end NC
namespace NC
theorem subtotal_succ (n : Nat) :
    subtotal (n+1) = subtotal n + row (2*(n+1)-1) := rfl
theorem five (n a b : Nat) (h : subtotal n = a)
    (hb : row (2*(n+1)-1) + (row (2*(n+2)-1) + (row (2*(n+3)-1) +
      (row (2*(n+4)-1) + row (2*(n+5)-1)))) = b) : subtotal (n+5) = a + b := by
  rw [subtotal_succ (n+4),subtotal_succ (n+3),subtotal_succ (n+2),
      subtotal_succ (n+1),subtotal_succ n,h]
  simp only [Nat.add_assoc,hb]
theorem s1 : subtotal 1 = 63145011363 := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s6 : subtotal 6 = 383588330852 :=
  five 1 63145011363 320443319489 s1 (by decide +kernel)
theorem s11 : subtotal 11 = 703612168767 :=
  five 6 383588330852 320023837915 s6 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s16 : subtotal 16 = 1023629582007 :=
  five 11 703612168767 320017413240 s11 (by decide +kernel)
theorem s21 : subtotal 21 = 1343625720416 :=
  five 16 1023629582007 319996138409 s16 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s26 : subtotal 26 = 1663628484556 :=
  five 21 1343625720416 320002764140 s21 (by decide +kernel)
theorem s31 : subtotal 31 = 1983629855894 :=
  five 26 1663628484556 320001371338 s26 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s36 : subtotal 36 = 2303629830542 :=
  five 31 1983629855894 319999974648 s31 (by decide +kernel)
theorem s41 : subtotal 41 = 2623630672281 :=
  five 36 2303629830542 320000841739 s36 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s46 : subtotal 46 = 2943630192698 :=
  five 41 2623630672281 319999520417 s41 (by decide +kernel)
theorem s51 : subtotal 51 = 3263630126026 :=
  five 46 2943630192698 319999933328 s46 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s56 : subtotal 56 = 3583631354199 :=
  five 51 3263630126026 320001228173 s51 (by decide +kernel)
theorem s61 : subtotal 61 = 3903631065308 :=
  five 56 3583631354199 319999711109 s56 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s66 : subtotal 66 = 4223631050502 :=
  five 61 3903631065308 319999985194 s61 (by decide +kernel)
theorem s71 : subtotal 71 = 4543631053127 :=
  five 66 4223631050502 320000002625 s66 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s76 : subtotal 76 = 4863631028986 :=
  five 71 4543631053127 319999975859 s71 (by decide +kernel)
theorem s81 : subtotal 81 = 5183630681482 :=
  five 76 4863631028986 319999652496 s76 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s86 : subtotal 86 = 5503631171022 :=
  five 81 5183630681482 320000489540 s81 (by decide +kernel)
theorem s91 : subtotal 91 = 5823631457261 :=
  five 86 5503631171022 320000286239 s86 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s96 : subtotal 96 = 6143631192247 :=
  five 91 5823631457261 319999734986 s91 (by decide +kernel)
theorem s101 : subtotal 101 = 6463631544929 :=
  five 96 6143631192247 320000352682 s96 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s106 : subtotal 106 = 6783631332491 :=
  five 101 6463631544929 319999787562 s101 (by decide +kernel)
theorem s111 : subtotal 111 = 7103630863675 :=
  five 106 6783631332491 319999531184 s106 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s116 : subtotal 116 = 7423631205282 :=
  five 111 7103630863675 320000341607 s111 (by decide +kernel)
theorem s121 : subtotal 121 = 7743631282714 :=
  five 116 7423631205282 320000077432 s116 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s126 : subtotal 126 = 8063631210082 :=
  five 121 7743631282714 319999927368 s121 (by decide +kernel)
theorem s131 : subtotal 131 = 8383631210043 :=
  five 126 8063631210082 319999999961 s126 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s136 : subtotal 136 = 8703631270371 :=
  five 131 8383631210043 320000060328 s131 (by decide +kernel)
theorem s141 : subtotal 141 = 9023631440936 :=
  five 136 8703631270371 320000170565 s136 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s146 : subtotal 146 = 9343631444310 :=
  five 141 9023631440936 320000003374 s141 (by decide +kernel)
theorem s151 : subtotal 151 = 9663631349026 :=
  five 146 9343631444310 319999904716 s146 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s156 : subtotal 156 = 9983631300064 :=
  five 151 9663631349026 319999951038 s151 (by decide +kernel)
theorem s161 : subtotal 161 = 10303631302935 :=
  five 156 9983631300064 320000002871 s156 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s166 : subtotal 166 = 10623631220692 :=
  five 161 10303631302935 319999917757 s161 (by decide +kernel)
theorem s171 : subtotal 171 = 10943631145616 :=
  five 166 10623631220692 319999924924 s166 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s176 : subtotal 176 = 11263631252562 :=
  five 171 10943631145616 320000106946 s171 (by decide +kernel)
theorem s181 : subtotal 181 = 11583631319626 :=
  five 176 11263631252562 320000067064 s176 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s186 : subtotal 186 = 11903631288192 :=
  five 181 11583631319626 319999968566 s181 (by decide +kernel)
theorem s191 : subtotal 191 = 12223631288952 :=
  five 186 11903631288192 320000000760 s186 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s196 : subtotal 196 = 12543631346848 :=
  five 191 12223631288952 320000057896 s191 (by decide +kernel)
theorem s201 : subtotal 201 = 12863631371572 :=
  five 196 12543631346848 320000024724 s196 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s206 : subtotal 206 = 13183631320158 :=
  five 201 12863631371572 319999948586 s201 (by decide +kernel)
theorem s211 : subtotal 211 = 13503631293907 :=
  five 206 13183631320158 319999973749 s206 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s216 : subtotal 216 = 13823631316274 :=
  five 211 13503631293907 320000022367 s211 (by decide +kernel)
theorem s221 : subtotal 221 = 14143631360711 :=
  five 216 13823631316274 320000044437 s216 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s226 : subtotal 226 = 14463631339714 :=
  five 221 14143631360711 319999979003 s221 (by decide +kernel)
theorem s231 : subtotal 231 = 14783631378574 :=
  five 226 14463631339714 320000038860 s226 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s236 : subtotal 236 = 15103631398412 :=
  five 231 14783631378574 320000019838 s231 (by decide +kernel)
theorem s241 : subtotal 241 = 15423631380092 :=
  five 236 15103631398412 319999981680 s236 (by decide +kernel)
end
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
mutual
theorem s246 : subtotal 246 = 15743631397098 :=
  five 241 15423631380092 320000017006 s241 (by decide +kernel)
theorem s251 : subtotal 251 = 16063631363368 :=
  five 246 15743631397098 319999966270 s246 (by decide +kernel)
end
theorem certificate : subtotal 251 + 360000000 < 251 * offset := by
  rw [s251]
  decide
end NC
namespace NC
open Finset
theorem prodN_eq (f:ℕ → ℕ) (n:ℕ) : prodN f n = ∏ p ∈ range n,f p := by
  induction n with
  | zero => simp [prodN]
  | succ n ih =>
    rw [prod_range_succ,← ih]
    rfl
theorem acc_sum (f:ℕ → ℕ) (n:ℕ) : acc f n = ∑ i ∈ range n,f (i+1) := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl
end NC
namespace SJ
open Finset
noncomputable section
def rho (j:ℕ):ℝ :=
  ∏ p ∈ j.primeFactors.filter (fun p => 2 < p),(p:ℝ) / (p + 1:ℝ)
def factor (d p:ℕ):ℝ :=
  if p.Prime ∧ ¬p ∣ 2*d then 1 - 1 / ((p:ℝ) * (p+1:ℝ)) else 1
def Ap (d N:ℕ):ℝ := rho d * ∏ p ∈ range (N + 1),factor d p
def wt (d:ℕ):ℝ := (ArithmeticFunction.moebius d:ℝ) / d
def finiteBracket (j0:ℕ → ℕ → ℝ) (d:ℕ):ℝ :=
  (∑ n ∈ range d,rho (d * (n+1)) * j0 (n+1) d) / d - Ap d 501
lemma rho_mem (j:ℕ) : 0 ≤ rho j ∧ rho j ≤ 1 := by
  unfold rho
  constructor
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · apply Finset.prod_le_one (fun _ _ => by positivity)
    intro p _
    exact (div_le_one (by positivity)).2 (by linarith)
end
end SJ
namespace NC
noncomputable def value (d:ℕ) := ((row d:ℝ) - offset) / scale
noncomputable def grid (h d:ℕ) := ((poly h d:ℝ) - offset) / scale
def RowAccuracy : Prop :=
  ∀ i:ℕ,i < 251 →
    |SJ.wt (2*i+1) * SJ.finiteBracket grid (2*i+1) - value (2*i+1)| ≤ 1/100000
end NC
namespace NC
open Finset
lemma rho_code (n p:ℕ) (hp : p < 502) :
    (primeCode p && n % p == 0) = true ↔ (p.Prime ∧ 2 < p) ∧ p ∣ n := by
  rw [Bool.and_eq_true,beq_iff_eq,prime_iff (by omega),Nat.dvd_iff_mod_eq_zero]
lemma Ap_code (n p:ℕ) (hp : p < 502) :
    (primeCode p && !((2*n) % p == 0)) = true ↔ p.Prime ∧ ¬p ∣ 2*n := by
  rw [Bool.and_eq_true,prime_iff (by omega),Bool.not_eq_true',beq_eq_false_iff_ne,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨h,h'⟩
    refine ⟨⟨h,?_⟩,h'⟩
    have hne : p ≠ 2 := by
      rintro rfl
      exact h' (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _))
    exact lt_of_le_of_ne h.two_le hne.symm
theorem rd_pos (n:ℕ) : 0 < rd n := by
  rw [rd,prodN_eq]
  apply prod_pos
  intro p _
  split <;> omega
theorem ad_pos (n:ℕ) : 0 < ad n := by
  rw [ad,prodN_eq]
  apply prod_pos
  intro p hp
  split
  · rename_i h
    exact Nat.mul_pos ((Ap_code n p (mem_range.mp hp)).mp h).1.pos (Nat.succ_pos _)
  · exact Nat.one_pos
theorem rho_products {n:ℕ} (hn : 0 < n) (hn' : n ≤ 501) :
    SJ.rho n = (rn n:ℝ) / rd n := by
  have he : n.primeFactors.filter (fun p => 2 < p) =
      (range 502).filter (fun p => (primeCode p && n % p == 0) = true) := by
    ext p
    rw [mem_filter,mem_filter,mem_range]
    constructor
    · rintro ⟨hm,h2⟩
      have hp : p < 502 := Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hm).trans hn')
      exact ⟨hp,(rho_code n p hp).mpr
        ⟨⟨Nat.prime_of_mem_primeFactors hm,h2⟩,Nat.dvd_of_mem_primeFactors hm⟩⟩
    · rintro ⟨hp,h⟩
      obtain ⟨⟨hprime,h2⟩,hd⟩ := (rho_code n p hp).mp h
      exact ⟨hprime.mem_primeFactors hd hn.ne',h2⟩
  rw [SJ.rho,he,prod_filter,rn,rd,prodN_eq,prodN_eq,Nat.cast_prod,
    Nat.cast_prod,← prod_div_distrib]
  refine prod_congr rfl fun p _ => ?_
  split <;> simp
theorem Ap_products (n:ℕ) : SJ.Ap n 501 = SJ.rho n * ((an n:ℝ) / ad n) := by
  rw [SJ.Ap,an,ad,prodN_eq,prodN_eq,Nat.cast_prod,Nat.cast_prod,
    ← prod_div_distrib]
  refine congrArg (SJ.rho n * ·) ?_
  refine prod_congr rfl fun p hp => ?_
  simp only [SJ.factor,Ap_code n p (mem_range.mp hp)]
  split
  · rename_i h
    have hp' : 1 ≤ p * (p+1) := Nat.mul_pos h.1.pos (Nat.succ_pos _)
    have hnz : ((p * (p+1):ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp')
    rw [Nat.cast_sub hp',Nat.cast_one,sub_div,div_self hnz,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one]
  · simp
end NC
namespace NC
theorem tbl_ok {n:ℕ} (hn : 0 < n) (hn' : n ≤ 501) :
    0 < den n ∧ num n * rd n = den n * rn n ∧
    ap n * (den n * ad n) ≤ scale * (num n * an n) ∧
    scale * (num n * an n) ≤ (ap n + 1) * (den n * ad n) := by
  have hh := tblI501 (n-1) (by omega)
  rw [tblI,Nat.sub_add_cancel hn] at hh
  simp only [tbl,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨hh.1.1.1,hh.1.1.2,hh.1.2,hh.2⟩
theorem rho_ok {n:ℕ} (hn : 0 < n) (hn' : n ≤ 501) :
    0 < den n ∧ SJ.rho n = (num n:ℝ)/den n := by
  obtain ⟨hd,he,_⟩ := tbl_ok hn hn'
  have hr := rd_pos n
  refine ⟨hd,?_⟩
  rw [rho_products hn hn',div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_comm]
  exact_mod_cast he.symm
theorem ap_ok {n:ℕ} (hn : 0 < n) (hn' : n ≤ 501) :
    |SJ.Ap n 501 - (ap n:ℝ)/scale| ≤ 1/(scale:ℝ) := by
  obtain ⟨hd,_,hl,hu⟩ := tbl_ok hn hn'
  have ha := ad_pos n
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have h1 : (ap n:ℝ) * (den n * (ad n:ℝ)) ≤ scale * (num n * (an n:ℝ)) := by
    exact_mod_cast hl
  have h2 : (scale:ℝ) * (num n * (an n:ℝ)) ≤
      ((ap n:ℝ) + 1) * (den n * (ad n:ℝ)) := by exact_mod_cast hu
  rw [Ap_products,(rho_ok hn hn').2,div_mul_div_comm]
  have h3 : (ap n:ℝ) / scale ≤ ((num n:ℝ) * an n) / ((den n:ℝ) * ad n) := by
    rw [div_le_div_iff₀ hs (by positivity),mul_comm _ (scale:ℝ)]
    exact h1
  rw [abs_of_nonneg (sub_nonneg.mpr h3),sub_le_iff_le_add,← add_div,
    div_le_div_iff₀ (by positivity) hs,mul_comm _ (scale:ℝ),add_comm (1:ℝ)]
  exact h2
end NC
namespace NC
theorem rho_gcd {h d:ℕ} (hh : 0 < h) (hd : 0 < d) :
    SJ.rho (d*h) * SJ.rho (Nat.gcd h d) = SJ.rho h * SJ.rho d := by
  unfold SJ.rho
  rw [Nat.mul_comm d h,Nat.primeFactors_mul hh.ne' hd.ne',
    Nat.primeFactors_gcd hh.ne' hd.ne',Finset.filter_union,Finset.filter_inter_distrib,
    Finset.prod_union_inter]
theorem rho_pos (j:ℕ) : 0 < SJ.rho j := by
  unfold SJ.rho
  apply Finset.prod_pos
  intro p hp
  have hp' : 0 < p := lt_trans (by decide : 0 < 2) (Finset.mem_filter.mp hp).2
  positivity
theorem raw_floor {x b:ℕ} (hb : 0 < b) :
    |(x:ℝ) / b - ((x / b:ℕ):ℝ)| ≤ 1 := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hx : (b:ℝ) * ((x / b:ℕ):ℝ) + ((x % b:ℕ):ℝ) = x := by
    exact_mod_cast Nat.div_add_mod x b
  have he : (x:ℝ) / b - ((x / b:ℕ):ℝ) = ((x % b:ℕ):ℝ) / b := by
    rw [sub_eq_iff_eq_add,div_eq_iff hb'.ne',add_mul,div_mul_cancel₀ _ hb'.ne']
    rw [add_comm,mul_comm]
    exact hx.symm
  rw [he,abs_of_nonneg (by positivity : 0 ≤ ((x % b:ℕ):ℝ) / b),div_le_one hb']
  exact Nat.cast_le.mpr (Nat.mod_lt x hb).le
theorem raw_round {a b:ℕ} (hb : 0 < b) (hab : a ≤ b) (p o:ℕ) {s:ℝ} (hs : 0 < s) :
    |(a:ℝ) / b * (((p:ℝ) - o) / s) -
        (((((p * a + o * (b - a)) / b:ℕ):ℝ) - o) / s)| ≤ 1 / s := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  let x := p * a + o * (b - a)
  have hx : (a:ℝ) / b * ((p:ℝ) - o) + o = (x:ℝ) / b := by
    unfold x
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab]
    field_simp
    ring
  rw [← mul_div_assoc,← sub_div,sub_sub_eq_add_sub,hx,abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (raw_floor hb) hs.le
theorem raw_ok {h d:ℕ} (hh : 0 < h) (hd : 0 < d) (hh' : h ≤ 501) (hd' : d ≤ 501) :
    |SJ.rho (d*h) * grid h d - ((raw h d:ℝ) - offset) / scale| ≤ 1/(scale:ℝ) := by
  let g := Nat.gcd h d
  obtain ⟨hhd,eh⟩ := rho_ok hh hh'
  obtain ⟨hdd,ed⟩ := rho_ok hd hd'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hh
  have hg' : g ≤ 501 := (Nat.gcd_le_left d hh).trans hh'
  obtain ⟨hgd,eg⟩ := rho_ok hg hg'
  have hgn : 0 < num g := by
    by_contra hn
    have hz : num g = 0 := Nat.eq_zero_of_not_pos hn
    have hp := rho_pos g
    rw [eg,hz,Nat.cast_zero,zero_div] at hp
    exact lt_irrefl _ hp
  let a := num h * num d * den g
  let b := den h * den d * num g
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos hhd hdd) hgn
  have hr : SJ.rho (d*h) = (a:ℝ) / b := by
    have hq : SJ.rho (d*h) = SJ.rho h * SJ.rho d / SJ.rho g :=
      (eq_div_iff (rho_pos g).ne').mpr (rho_gcd hh hd)
    rw [hq,eh,ed,eg,div_mul_div_comm,div_div_div_eq]
    simp only [a,b,Nat.cast_mul]
  have hab : a ≤ b := by
    have hle := (SJ.rho_mem (d*h)).2
    rw [hr,div_le_one (Nat.cast_pos.mpr hb)] at hle
    exact Nat.cast_le.mp hle
  rw [hr]
  exact raw_round hb hab (poly h d) offset (by norm_num [scale] : (0:ℝ) < scale)
end NC
namespace NC
def mobScan (n : Nat) : Nat :=
  acc (fun d => if n % d = 0 then mob d else 1) n
def mobChecks (k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i b => b && decide (mobScan (2*i+1) = 2*i+1 + if 2*i+1 = 1 then 1 else 0)) k
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem mobChecks_ok : mobChecks 251 = true := by decide +kernel
theorem mobScan_ok {k i : Nat} (hk : mobChecks k = true) (hi : i < k) :
    mobScan (2*i+1) = 2*i+1 + if 2*i+1 = 1 then 1 else 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (mobChecks k && decide (mobScan (2*k+1) = 2*k+1 + if 2*k+1 = 1 then 1 else 0)) = true at hk
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hk
    by_cases h : i = k
    · subst i
      exact of_decide_eq_true h₂
    · exact ih h₁ (by omega)
end NC
namespace NC
open Finset
theorem mob_divisor_sum {n:ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors,((mob d:ℤ) - 1) = (mobScan n:ℤ) - n := by
  rw [← Nat.filter_dvd_eq_divisors hn.ne',sum_filter,sum_range_succ']
  have h0 : ¬ 0 ∣ n := by simpa using hn.ne'
  rw [if_neg h0,add_zero,mobScan,acc_sum,Nat.cast_sum]
  conv_rhs => rhs; rw [← card_range n]
  rw [← nsmul_one,← sum_const,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i + 1 ∣ n
  · rw [if_pos h,if_pos (Nat.mod_eq_zero_of_dvd h)]
  · rw [if_neg h,if_neg (mt Nat.dvd_of_mod_eq_zero h),Nat.cast_one,sub_self]
theorem table_unique (g:ℕ → ℤ)
    (hg : ∀ n > 0,∑ d ∈ n.divisors,g d = if n = 1 then 1 else 0)
    {i:ℕ} (hi : i < 251) :
    g (2*i+1) = (mob (2*i+1):ℤ) - 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hp : 0 < 2*i+1 := by omega
    have hsum : (∑ d ∈ (2*i+1).divisors,g d) =
        ∑ d ∈ (2*i+1).divisors,((mob d:ℤ) - 1) := by
      rw [hg _ hp,mob_divisor_sum hp,mobScan_ok mobChecks_ok hi]
      split <;> omega
    rw [← Nat.cons_self_properDivisors hp.ne',sum_cons,sum_cons] at hsum
    have hrest : (∑ d ∈ (2*i+1).properDivisors,g d) =
        ∑ d ∈ (2*i+1).properDivisors,((mob d:ℤ) - 1) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
      obtain ⟨j,rfl⟩ := Odd.of_dvd_nat (show Odd (2*i+1) from ⟨i,rfl⟩) hdvd
      exact ih j (by omega) (by omega)
    rw [hrest] at hsum
    exact add_right_cancel hsum
theorem mob_ok {i:ℕ} (hi : i < 251) :
    ((ArithmeticFunction.moebius (2*i+1):ℤ):ℝ) + 1 = (mob (2*i+1):ℝ) := by
  have hg : ∀ n > 0,∑ d ∈ n.divisors,ArithmeticFunction.moebius d =
      if n = 1 then 1 else 0 := by
    intro n _
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast (eq_sub_iff_add_eq.mp (table_unique ArithmeticFunction.moebius hg hi))
end NC
namespace NC
open Finset
lemma div_floor_error (n d:ℕ) :
    |(n:ℝ) / d - ((n / d:ℕ):ℝ)| ≤ 1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ) n d]
  have hn : 0 ≤ (n:ℝ) / d := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hn))]
  linarith only [Nat.lt_floor_add_one ((n:ℝ) / d)]
lemma mean_round {d:ℕ} (hd : 0 < d) (X:ℕ → ℝ) (r:ℕ → ℕ)
    (hx : ∀ i:ℕ,i < d → |X i - ((r (i+1):ℝ) - offset) / scale| ≤ 1/(scale:ℝ)) :
    |(∑ i ∈ range d,X i) / d - (((acc r d / d:ℕ):ℝ) - offset) / scale|
      ≤ 2 / (scale:ℝ) := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hq : (0:ℝ) < scale := by norm_num [scale]
  have he :
      |(∑ i ∈ range d,X i) - ∑ i ∈ range d,((r (i+1):ℝ) - offset) / scale|
        ≤ (d:ℝ) * (1/(scale:ℝ)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 1/(scale:ℝ)) (fun i hi => hx i (mem_range.mp hi))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  have h₁ : |(∑ i ∈ range d,X i) / d - ((acc r d:ℝ) / d - offset) / scale|
      ≤ 1 / (scale:ℝ) := by
    have e : ((acc r d:ℝ) / d - offset) / scale =
        (∑ i ∈ range d,((r (i+1):ℝ) - offset) / scale) / d := by
      rw [acc_sum,Nat.cast_sum]
      simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      field_simp
    rw [e,← sub_div,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (he.trans_eq (mul_comm _ _))
  have h₂ : |((acc r d:ℝ) / d - offset) / scale -
      (((acc r d / d:ℕ):ℝ) - offset) / scale| ≤ 1 / (scale:ℝ) := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right (div_floor_error _ _) hq.le
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
lemma bracket_round {d:ℕ} (hd : 0 < d)
    (ha : |SJ.Ap d 501 - (ap d:ℝ) / scale| ≤ 1 / (scale:ℝ))
    (hg : ∀ i:ℕ,i < d →
      |SJ.rho (d*(i+1)) * grid (i+1) d - ((raw (i+1) d:ℝ) - offset) / scale|
        ≤ 1 / (scale:ℝ)) :
    |SJ.finiteBracket grid d -
      ((((acc (fun h => raw h d) d / d:ℕ):ℝ) - offset - ap d) / scale)|
      ≤ 3 / (scale:ℝ) := by
  have hm := mean_round hd (fun i => SJ.rho (d*(i+1)) * grid (i+1) d)
    (fun h => raw h d) hg
  rw [SJ.finiteBracket,sub_div _ (ap d:ℝ),sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hm ha).trans_eq (by ring))
lemma quotient_shift {d n:ℕ} {x:ℝ}
    (hx : x - (((n/d:ℕ):ℝ) - offset) / scale =
      ((n:ℝ) / d - ((n/d:ℕ):ℝ)) / scale) :
    |x - (((n/d:ℕ):ℝ) - offset) / scale| ≤ 1 / (scale:ℝ) := by
  have hq : (0:ℝ) < scale := by norm_num [scale]
  rw [hx,abs_div,abs_of_pos hq]
  exact div_le_div_of_nonneg_right (div_floor_error _ _) hq.le
set_option maxHeartbeats 1000000 in
lemma signed_row_round {d:ℕ} (hd : 0 < d)
    (hm : ((ArithmeticFunction.moebius d:ℤ):ℝ) + 1 = (mob d:ℝ))
    (hs : row_safe d = true) :
    |SJ.wt d * ((((acc (fun h => raw h d) d / d:ℕ):ℝ) - offset - ap d) / scale)
      - value d| ≤ 1 / (scale:ℝ) := by
  let z := acc (fun h => raw h d) d / d
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hq : (0:ℝ) < scale := by norm_num [scale]
  have hz : (mob d = 0 → z ≤ offset * (d+1) + ap d) ∧
      (mob d = 2 → ap d ≤ offset * (d-1) + z) := by
    simpa only [row_safe,Bool.and_eq_true,decide_eq_true_eq,z] using hs
  change |SJ.wt d * (((z:ℝ) - offset - ap d) / scale) - value d| ≤ _
  rcases ArithmeticFunction.moebius_eq_or d with h|h|h
  · have hm' : mob d = 1 := by
      have hx : (mob d:ℝ) = 1 := by rw [← hm,h]; norm_num
      exact_mod_cast hx
    simp [SJ.wt,h,value,row,hm',hq.le]
  · have hm' : mob d = 2 := by
      have hx : (mob d:ℝ) = 2 := by rw [← hm,h]; norm_num
      exact_mod_cast hx
    have hr : row d = (offset * (d-1) + z - ap d) / d := by
      simp only [row,hm',z,if_true,if_neg (show (2:ℕ) ≠ 0 by decide)]
    rw [SJ.wt,h,Int.cast_one,value,hr]
    apply quotient_shift
    rw [Nat.cast_sub (hz.2 hm'),Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one]
    field_simp
    ring
  · have hm' : mob d = 0 := by
      have hx : (mob d:ℝ) = 0 := by rw [← hm,h]; norm_num
      exact_mod_cast hx
    have hr : row d = (offset * (d+1) + ap d - z) / d := by
      simp only [row,hm',z,if_true]
    rw [SJ.wt,h,Int.cast_neg,Int.cast_one,value,hr]
    apply quotient_shift
    rw [Nat.cast_sub (hz.1 hm'),Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
theorem row_accuracy' (d:ℕ) (hd : 0 < d)
    (hm : ((ArithmeticFunction.moebius d:ℤ):ℝ) + 1 = (mob d:ℝ))
    (ha : |SJ.Ap d 501 - (ap d:ℝ)/scale| ≤ 1/(scale:ℝ))
    (hg : ∀ i:ℕ,i < d →
      |SJ.rho (d*(i+1)) * grid (i+1) d - ((raw (i+1) d:ℝ) - offset) / scale|
        ≤ 1/(scale:ℝ))
    (hs : row_safe d = true) :
    |SJ.wt d * SJ.finiteBracket grid d - value d| ≤ 1/100000 := by
  have hwt : |SJ.wt d| ≤ 1 := by
    rw [SJ.wt,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    refine (div_le_one (by positivity : 0 < (d:ℝ))).mpr (le_trans ?_ (show (1:ℝ) ≤ d by
      exact_mod_cast (show 1 ≤ d from hd)))
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have he := bracket_round hd ha hg
  refine (abs_sub_le _ _ _).trans ((add_le_add ?_ (signed_row_round hd hm hs)).trans
    (show 3 / (scale:ℝ) + 1 / scale ≤ 1 / 100000 by norm_num [scale]))
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hwt).trans he
end NC
namespace NC
theorem rows_verified : RowAccuracy := by
  intro i hi
  have hd : 0 < 2*i+1 := by omega
  have hp : 2*i+1 ≤ 501 := by omega
  apply row_accuracy' (2*i+1) hd (mob_ok hi) (ap_ok hd hp) _ (safeI251 i hi)
  intro j hj
  exact raw_ok (by omega) hd (by omega) hp
end NC
namespace SJ
open Finset
noncomputable section
def finiteZ (j0:ℕ → ℕ → ℝ):ℝ :=
  ∑ n ∈ range 251,wt (2*n+1) * finiteBracket j0 (2*n+1)
end
end SJ
namespace NC
open Finset
theorem decode (n:ℕ) :
    (∑ i ∈ range n,value (2 * i + 1)) =
      ((subtotal n:ℝ) - (n:ℝ) * offset) / scale := by
  induction n with
  | zero => simp [subtotal,acc]
  | succ n ih =>
    rw [sum_range_succ,ih,value,subtotal_succ,show 2*(n+1)-1 = 2*n+1 by omega]
    push_cast
    ring
theorem numerical_value :
    (∑ i ∈ range 251,value (2*i+1)) = -(368636632 / 1000000000:ℝ) := by
  rw [decode,s251]
  norm_num [offset,scale]
theorem finite_bound (hr : RowAccuracy) : SJ.finiteZ grid ≤ -(36 / 100:ℝ) := by
  have he : SJ.finiteZ grid - (∑ i ∈ range 251,value (2*i+1)) ≤
      ∑ _i ∈ range 251,(1 / 100000:ℝ) := by
    rw [SJ.finiteZ,← sum_sub_distrib]
    exact sum_le_sum fun i hi => (abs_le.mp (hr i (mem_range.mp hi))).2
  rw [numerical_value,sum_const,card_range,nsmul_eq_mul] at he
  norm_num at he ⊢
  linarith
theorem finite_certificate : SJ.finiteZ grid ≤ -(36 / 100:ℝ) := finite_bound rows_verified
end NC
namespace CJ
open Finset
theorem jacobi_congr {n a b:ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym (a:ℤ) n = jacobiSym (b:ℤ) n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)
theorem nonprincipal {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    ∃ a:ℕ,Nat.Coprime n a ∧ jacobiSym (a:ℤ) n = -1 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hpodd := Odd.of_dvd_nat ho hd
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rw [Nat.odd_iff] at hpodd
    omega
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one hchar
  obtain ⟨m,rfl⟩ := hd
  have hm : m ≠ 0 := by intro he; simp [he] at hn
  have hc := Nat.coprime_of_squarefree_mul hs
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hc z.val 1
  have hj : jacobiSym (a:ℤ) (p * m) = -1 := by
    rw [jacobiSym.mul_right' _ hp.ne_zero hm,jacobi_congr ha,jacobi_congr hb,
      ← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val,
      hz,Nat.cast_one,jacobiSym.one_left,mul_one]
  refine ⟨a,Nat.Coprime.symm ?_,hj⟩
  rw [Nat.coprime_iff_gcd_eq_one,← Int.gcd_natCast_natCast]
  by_contra he
  have hz' := jacobiSym.eq_zero_iff.mpr ⟨mul_ne_zero hp.ne_zero hm,he⟩
  omega
theorem sum_affine {n a:ℕ} (hn : 0 < n) (ha : Nat.Coprime n a) (b:ℕ) :
    (∑ i ∈ range n,(jacobiSym ((a * i + b:ℕ):ℤ) n:ℝ)) =
    ∑ i ∈ range n,(jacobiSym (i:ℤ) n:ℝ) := by
  let f := fun i:ℕ => (a * i + b) % n
  have hinj : Set.InjOn f (range n) := by
    intro i hi j hj hij
    have h : a * i + b ≡ a * j + b [MOD n] := hij
    have h' := Nat.ModEq.cancel_left_of_coprime ha (Nat.ModEq.add_right_cancel' b h)
    exact h'.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range n).image f = range n := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hinj).ge
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hn)
  calc
    _ = ∑ i ∈ range n,(jacobiSym (f i:ℤ) n:ℝ) :=
      sum_congr rfl fun i _ => congrArg Int.cast (jacobi_congr (Nat.mod_modEq _ _).symm)
    _ = ∑ i ∈ (range n).image f,(jacobiSym (i:ℤ) n:ℝ) := by rw [sum_image hinj]
    _ = _ := by rw [he]
theorem sum_zero_of_nonprincipal {n a:ℕ} (hn : 0 < n) (ha : Nat.Coprime n a)
    (hj : jacobiSym (a:ℤ) n = -1) :
    (∑ i ∈ range n,(jacobiSym (i:ℤ) n:ℝ)) = 0 := by
  have h := sum_affine hn ha 0
  simp only [add_zero,Nat.cast_mul,jacobiSym.mul_left,hj,neg_one_mul,Int.cast_neg,
    sum_neg_distrib] at h
  linarith
theorem sum_zero {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    (∑ i ∈ range n,(jacobiSym (i:ℤ) n:ℝ)) = 0 := by
  obtain ⟨a,ha,hj⟩ := nonprincipal hn ho hs
  exact sum_zero_of_nonprincipal (Nat.zero_lt_of_lt hn) ha hj
theorem jacobi_abs (a:ℤ) (n:ℕ) : |(jacobiSym a n:ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a n with h | h | h <;> norm_num [h]
theorem affine_bound_of_zero {n a:ℕ} (hn : 0 < n)
    (hz : (∑ i ∈ range n,(jacobiSym (i:ℤ) n:ℝ)) = 0)
    (ha : Nat.Coprime n a) (b B:ℕ) :
    |∑ i ∈ range B,(jacobiSym ((a * i + b:ℕ):ℤ) n:ℝ)| ≤ (n:ℝ) := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases hB : B < n
    · calc
        _ ≤ ∑ i ∈ range B,|(jacobiSym ((a * i + b:ℕ):ℤ) n:ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range B,(1:ℝ) := sum_le_sum fun _ _ => jacobi_abs _ _
        _ = (B:ℝ) := by simp
        _ ≤ _ := by exact_mod_cast hB.le
    · have hlt : B - n < B := by omega
      rw [← Nat.add_sub_of_le (le_of_not_gt hB),sum_range_add,
        sum_affine hn ha,hz,zero_add]
      refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (ih (B - n) hlt)
      intro i _
      have he : a * (n + i) + b ≡ a * i + b [MOD n] :=
        (Nat.ModEq.mul_left a (Nat.add_modEq_right_iff.mpr (dvd_refl n))).add_right b
      rw [jacobi_congr he]
theorem affine_bound {n a:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n)
    (ha : Nat.Coprime n a) (b B:ℕ) :
    |∑ i ∈ range B,(jacobiSym ((a * i + b:ℕ):ℤ) n:ℝ)| ≤ (n:ℝ) :=
  affine_bound_of_zero (Nat.zero_lt_of_lt hn) (sum_zero hn ho hs) ha b B
theorem progression_bound {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (B:ℕ) :
    |∑ j ∈ Icc 1 B,(jacobiSym ((2 * j - 1:ℕ):ℤ) n:ℝ)| ≤ (n:ℝ) := by
  have he : Icc 1 B = (range B).image (fun i:ℕ => i + 1) := by
    ext i
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i - 1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,sum_image (fun i _ j _ (h : i + 1 = j + 1) => Nat.add_right_cancel h)]
  simp_rw [show ∀ i:ℕ,2 * (i + 1) - 1 = 2 * i + 1 from fun i => by omega]
  exact affine_bound hn ho hs ho.coprime_two_right 1 B
theorem odd_sum_bound {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (B:ℕ) :
    |∑ j ∈ (Icc 1 B).filter Odd,(jacobiSym (j:ℤ) n:ℝ)| ≤ (n:ℝ) := by
  have he : (Icc 1 B).filter Odd = (range ((B + 1) / 2)).image (fun i:ℕ => 2 * i + 1) := by
    ext i
    simp only [mem_filter,mem_Icc,Nat.odd_iff,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i / 2,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  have hi : Set.InjOn (fun i:ℕ => 2 * i + 1) (↑(range ((B + 1) / 2)) : Set ℕ) := by
    intro i _ j _ heq
    dsimp at heq
    omega
  rw [he,sum_image hi]
  exact affine_bound hn ho hs ho.coprime_two_right 1 _
theorem odd_sum_Ioc_zero_bound {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (B:ℕ) :
    |∑ j ∈ (Ioc 0 B).filter Odd,(jacobiSym (j:ℤ) n:ℝ)| ≤ (n:ℝ) := by
  have he : Ioc 0 B = Icc 1 B := by ext; simp only [mem_Ioc,mem_Icc]; omega
  rw [he]
  exact odd_sum_bound hn ho hs B
theorem odd_sum_Ioc_bound {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (A B:ℕ) :
    |∑ j ∈ (Ioc A B).filter Odd,(jacobiSym (j:ℤ) n:ℝ)| ≤ 2 * (n:ℝ) := by
  by_cases hab : A ≤ B
  · let g := fun j:ℕ => if Odd j then (jacobiSym (j:ℤ) n:ℝ) else 0
    have h (C:ℕ) : |∑ j ∈ Ioc 0 C,g j| ≤ (n:ℝ) := by
      simpa only [g,sum_filter] using odd_sum_Ioc_zero_bound hn ho hs C
    rw [sum_filter]
    change |∑ j ∈ Ioc A B,g j| ≤ 2 * (n:ℝ)
    rw [eq_sub_of_add_eq' (sum_Ioc_consecutive g (Nat.zero_le A) hab),two_mul]
    exact le_trans (abs_sub _ _) (add_le_add (h B) (h A))
  · rw [Ioc_eq_empty_of_le (lt_of_not_ge hab).le,filter_empty,sum_empty,abs_zero]
    positivity
end CJ
namespace CJ
open Finset
theorem nonprincipal_nonsquare {k:ℕ} (ho : Odd k) (hs : ¬ IsSquare k) :
    ∃ a:ℕ,Nat.Coprime k a ∧ jacobiSym (a:ℤ) k = -1 := by
  have hk : 0 < k := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨q,d,hq,hd,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hq1 : 1 < q := by
    by_contra h
    have : q = 1 := by omega
    apply hs
    exact (isSquare_iff_exists_sq k).mpr ⟨d,by rw [← heq,this,mul_one]⟩
  have hqk : q ∣ k := heq ▸ dvd_mul_left q (d ^ 2)
  obtain ⟨a,ha,hj⟩ := nonprincipal hq1 (Odd.of_dvd_nat ho hqk) hsq
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hqk (ZMod.unitOfCoprime a ha.symm)
  let b := (u : ZMod k).val
  have hb : b ≡ a [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff b a q).mp
    have hv := congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) hu
    simpa only [b,ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.coe_unitOfCoprime] using hv
  have hbk : Nat.Coprime b k := ZMod.val_coe_unit_coprime u
  have hbd : Nat.Coprime b d := by
    apply Nat.Coprime.of_dvd_right _ hbk
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 2 ≠ 0)) _
  have hg : Int.gcd (b:ℤ) (d:ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hbd
  refine ⟨b,hbk.symm,?_⟩
  rw [← heq,jacobiSym.mul_right' _ (pow_ne_zero _ hd.ne') hq.ne',jacobiSym.pow_right,
    jacobiSym.sq_one hg,jacobi_congr hb,hj,one_mul]
theorem reciprocal_affine_bound {k:ℕ} (ho : Odd k) (hs : ¬ IsSquare k)
    {r:ℕ} (hr : r = 1 ∨ r = 3) (B:ℕ) :
    |∑ i ∈ range B,(jacobiSym (k:ℤ) (4 * i + r):ℝ)| ≤ (k:ℝ) := by
  have hk : 0 < k := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨a,ha,hj⟩ := nonprincipal_nonsquare ho hs
  have hc : Nat.Coprime k 4 := Nat.Coprime.mul_right ho.coprime_two_right ho.coprime_two_right
  have h := affine_bound_of_zero hk (sum_zero_of_nonprincipal hk ha hj) hc r B
  have hrec (i:ℕ) :
      jacobiSym (k:ℤ) (4 * i + r) =
        if k % 4 = 3 ∧ r = 3 then -jacobiSym ((4 * i + r:ℕ):ℤ) k
        else jacobiSym ((4 * i + r:ℕ):ℤ) k := by
    have hi : (4 * i + r) % 2 = 1 := by omega
    have hi' : (4 * i + r) % 4 = r := by omega
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ho) hi,hi']
  by_cases hneg : k % 4 = 3 ∧ r = 3
  · simpa only [hrec,if_pos hneg,Int.cast_neg,sum_neg_distrib,abs_neg] using
      (show |∑ i ∈ range B,(jacobiSym ((4 * i + r:ℕ):ℤ) k:ℝ)| ≤ (k:ℝ) from h)
  · simpa only [hrec,if_neg hneg] using h
theorem reciprocal_class_bound {k:ℕ} (ho : Odd k) (hs : ¬ IsSquare k)
    {r:ℕ} (hr : r = 1 ∨ r = 3) (B:ℕ) :
    |∑ j ∈ (Icc 1 B).filter (fun j => j % 4 = r),(jacobiSym (k:ℤ) j:ℝ)| ≤ (k:ℝ) := by
  have he : (Icc 1 B).filter (fun j => j % 4 = r) =
      (range ((B + 4 - r) / 4)).image (fun i:ℕ => 4 * i + r) := by
    ext i
    simp only [mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i / 4,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  have hi : Set.InjOn (fun i:ℕ => 4 * i + r) (↑(range ((B + 4 - r) / 4)) : Set ℕ) := by
    intro i _ j _ heq
    dsimp at heq
    omega
  rw [he,sum_image hi]
  exact reciprocal_affine_bound ho hs hr _
theorem reciprocal_odd_sum_bound {k:ℕ} (ho : Odd k) (hs : ¬ IsSquare k) (B:ℕ) :
    |∑ j ∈ (Icc 1 B).filter Odd,(jacobiSym (k:ℤ) j:ℝ)| ≤ 2 * (k:ℝ) := by
  have he : (Icc 1 B).filter Odd = (Icc 1 B).filter (fun j => j % 4 = 1) ∪
      (Icc 1 B).filter (fun j => j % 4 = 3) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_union,Nat.odd_iff]
    omega
  have hd : Disjoint ((Icc 1 B).filter (fun j => j % 4 = 1))
      ((Icc 1 B).filter (fun j => j % 4 = 3)) := by
    rw [disjoint_left]
    intro j h1 h3
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h3).2
    omega
  rw [he,sum_union hd,two_mul]
  exact le_trans (abs_add_le _ _) (add_le_add
    (reciprocal_class_bound ho hs (Or.inl rfl) B)
    (reciprocal_class_bound ho hs (Or.inr rfl) B))
end CJ
namespace BJ
theorem moebius_indicator (n:ℕ) :
    ((ArithmeticFunction.moebius (2 * n):ℤ):ℝ) ^ 2 =
      if Odd n ∧ Squarefree n then 1 else 0 := by
  have h : Squarefree (2 * n) ↔ Odd n ∧ Squarefree n := by
    rw [Nat.squarefree_mul_iff,Nat.coprime_two_left,and_iff_right Nat.squarefree_two]
  rw [← Int.cast_pow,ArithmeticFunction.moebius_sq]
  by_cases hn : Odd n ∧ Squarefree n
  · rw [if_pos (h.mpr hn),if_pos hn,Int.cast_one]
  · rw [if_neg (mt h.mp hn),if_neg hn,Int.cast_zero]
end BJ
namespace MJ
open Finset ArithmeticFunction
theorem floorRoot_two_eq_one (m:ℕ) : Nat.floorRoot 2 m = 1 ↔ Squarefree m := by
  constructor
  · intro h d hd
    rw [← sq,Nat.pow_dvd_iff_dvd_floorRoot,h] at hd
    exact isUnit_iff_dvd_one.mpr hd
  · intro h
    apply Nat.isUnit_iff.mp
    apply h
    rw [← sq]
    exact Nat.floorRoot_pow_dvd
theorem moebius_sq_sum (m:ℕ) :
    ((moebius m:ℤ):ℝ) ^ 2 =
      ∑ d ∈ (Nat.floorRoot 2 m).divisors,((moebius d:ℤ):ℝ) := by
  have h : moebius m ^ 2 = ∑ d ∈ (Nat.floorRoot 2 m).divisors,moebius d := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply,moebius_sq]
    simp only [floorRoot_two_eq_one]
  exact_mod_cast h
theorem moebius_two_sq_sum (m:ℕ) :
    ((moebius (2 * m):ℤ):ℝ) ^ 2 =
      if Odd m then ∑ d ∈ (Nat.floorRoot 2 m).divisors,((moebius d:ℤ):ℝ) else 0 := by
  rw [← moebius_sq_sum,← Int.cast_pow,← Int.cast_pow,moebius_sq,moebius_sq]
  by_cases hm : Odd m <;>
    simp [Nat.squarefree_mul_iff,Nat.coprime_two_left,Nat.squarefree_two,hm]
theorem moebius_two_sq_zero_of_square {m:ℕ} (hm : 1 < m) (h : IsSquare m) :
    ((moebius (2 * m):ℤ):ℝ) ^ 2 = 0 := by
  have hs : ¬Squarefree (2 * m) := by
    rintro hf
    obtain ⟨a,ha⟩ := h
    have hu := Nat.isUnit_iff.mp (hf.of_mul_right a (dvd_of_eq ha.symm))
    rw [hu,one_mul] at ha
    exact hm.ne' ha
  simp [moebius_eq_zero_of_not_squarefree hs]
theorem mem_Ioc_div_iff {Y X d l:ℕ} (hd : 0 < d) :
    l ∈ Ioc (Y / d ^ 2) (X / d ^ 2) ↔ d ^ 2 * l ∈ Ioc Y X := by
  have hp : 0 < d ^ 2 := pow_pos hd _
  rw [mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,Nat.mul_comm l]
theorem reindex_square_divisors (Y X:ℕ) (f:ℕ → ℕ → ℝ) :
    (∑ m ∈ Ioc Y X,∑ d ∈ (Nat.floorRoot 2 m).divisors,f d m) =
      ∑ d ∈ Icc 1 X,∑ l ∈ Ioc (Y / d ^ 2) (X / d ^ 2),f d (d ^ 2 * l) := by
  symm
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun x _ => ⟨x.1 ^ 2 * x.2,x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,l⟩ hdl
    obtain ⟨hd,hl⟩ := mem_sigma.mp hdl
    have hm := (mem_Ioc_div_iff (mem_Icc.mp hd).1).mp hl
    refine mem_sigma.mpr ⟨hm,Nat.mem_divisors.mpr ⟨?_,?_⟩⟩
    · apply Nat.pow_dvd_iff_dvd_floorRoot.mp
      exact dvd_mul_right _ _
    · exact Nat.floorRoot_ne_zero.mpr ⟨by decide,(Nat.zero_lt_of_lt (mem_Ioc.mp hm).1).ne'⟩
  · rintro ⟨d,l⟩ hdl ⟨e,k⟩ _ heq
    have he : d = e := congrArg (fun x : Σ _:ℕ,ℕ => x.2) heq
    subst e
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hdl).1).1
    have hk : d ^ 2 * l = d ^ 2 * k := congrArg Sigma.fst heq
    rw [Nat.mul_left_cancel (pow_pos hd 2) hk]
  · rintro ⟨m,d⟩ hmd
    obtain ⟨hm,hd⟩ := mem_sigma.mp hmd
    have hm' := mem_Ioc.mp hm
    have hpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdvd : d ^ 2 ∣ m := Nat.pow_dvd_iff_dvd_floorRoot.mpr (Nat.dvd_of_mem_divisors hd)
    have hdm : d ∣ m := (show d ∣ d ^ 2 by rw [sq]; exact dvd_mul_right _ _).trans hdvd
    have hle : d ≤ X := (Nat.le_of_dvd (Nat.zero_lt_of_lt hm'.1) hdm).trans hm'.2
    obtain ⟨l,hl⟩ := hdvd
    refine ⟨⟨d,l⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,?_⟩,?_⟩
    · exact (mem_Ioc_div_iff hpos).mpr (hl ▸ hm)
    · exact congrArg (fun t => (⟨t,d⟩ : Σ _:ℕ,ℕ)) hl.symm
theorem jacobi_sq_mul (d l n:ℕ) (hn : n ≠ 0) :
    jacobiSym ((d ^ 2 * l:ℕ):ℤ) n =
      if d.Coprime n then jacobiSym (l:ℤ) n else 0 := by
  rw [Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left]
  by_cases h : d.Coprime n
  · rw [if_pos h,jacobiSym.sq_one',one_mul]
    exact h
  · have hx : jacobiSym (d:ℤ) n = 0 := jacobiSym.eq_zero_iff.mpr ⟨hn,h⟩
    rw [if_neg h,jacobiSym.pow_left,hx]
    norm_num
theorem reindex_full (n Y X:ℕ) (hn : n ≠ 0) (W:ℕ → ℝ) :
    (∑ m ∈ Ioc Y X,(jacobiSym (m:ℤ) n:ℝ) *
      ((moebius (2 * m):ℤ):ℝ) ^ 2 * W m) =
      ∑ d ∈ (Icc 1 X).filter (fun d => Odd d ∧ d.Coprime n),((moebius d:ℤ):ℝ) *
        ∑ l ∈ (Ioc (Y / d ^ 2) (X / d ^ 2)).filter (fun l => Odd l),
          (jacobiSym (l:ℤ) n:ℝ) * W (d ^ 2 * l) := by
  let f (d m:ℕ):ℝ :=
    if Odd m then ((moebius d:ℤ):ℝ) * ((jacobiSym (m:ℤ) n:ℝ) * W m) else 0
  trans ∑ m ∈ Ioc Y X,∑ d ∈ (Nat.floorRoot 2 m).divisors,f d m
  · refine sum_congr rfl fun m _ => ?_
    rw [moebius_two_sq_sum]
    by_cases hm : Odd m
    · simp only [f,if_pos hm,← sum_mul]
      ring
    · simp [f,hm]
  rw [reindex_square_divisors,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Odd d ∧ d.Coprime n
  · rw [if_pos h,sum_filter,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold f
    rw [jacobi_sq_mul d l n hn,if_pos h.2]
    simp only [Nat.odd_mul,Nat.odd_pow_iff (by decide : 2 ≠ 0),h.1,true_and]
    by_cases hl : Odd l <;> simp [hl]
  · rw [if_neg h]
    refine sum_eq_zero fun l _ => ?_
    by_cases hd : Odd d
    · have hc : ¬ d.Coprime n := fun hc => h ⟨hd,hc⟩
      unfold f
      rw [jacobi_sq_mul d l n hn,if_neg hc]
      simp
    · simp [f,Nat.odd_mul,Nat.odd_pow_iff,hd]
theorem isSquare_sq_mul_iff (d l:ℕ) (hd : 0 < d) :
    IsSquare (d ^ 2 * l) ↔ IsSquare l := by
  constructor
  · rintro ⟨a,ha⟩
    rw [← sq] at ha
    have hdvd : d ^ 2 ∣ a ^ 2 := ⟨l,ha.symm⟩
    rw [Nat.pow_dvd_iff_dvd_floorRoot,Nat.floorRoot_pow_self (by decide : 2 ≠ 0)] at hdvd
    obtain ⟨b,rfl⟩ := hdvd
    rw [mul_pow] at ha
    exact ⟨b,by rw [← sq]; exact Nat.mul_left_cancel (pow_pos hd _) ha⟩
  · exact fun h => (show IsSquare (d ^ 2) from ⟨d,sq d⟩).mul h
theorem reindex_jacobi (n Y X:ℕ) (hn : n ≠ 0) (hY : 1 ≤ Y) (W:ℕ → ℝ) :
    (∑ m ∈ Ioc Y X,(jacobiSym (m:ℤ) n:ℝ) *
      ((moebius (2 * m):ℤ):ℝ) ^ 2 * W m) =
      ∑ d ∈ (Icc 1 X).filter (fun d => Odd d ∧ d.Coprime n),((moebius d:ℤ):ℝ) *
        ∑ l ∈ (Ioc (Y / d ^ 2) (X / d ^ 2)).filter (fun l => Odd l ∧ ¬ IsSquare l),
          (jacobiSym (l:ℤ) n:ℝ) * W (d ^ 2 * l) := by
  let V (m:ℕ):ℝ := if IsSquare m then 0 else W m
  refine Eq.trans ?_ ((reindex_full n Y X hn V).trans ?_)
  · refine sum_congr rfl fun m hm => ?_
    by_cases hs : IsSquare m
    · have h := moebius_two_sq_zero_of_square (lt_of_le_of_lt hY (mem_Ioc.mp hm).1) hs
      simp [V,hs,h]
    · simp [V,hs]
  refine sum_congr rfl fun d hd => ?_
  have hpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  congr 1
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases ho : Odd l <;> by_cases hs : IsSquare l <;>
    simp [V,ho,hs,isSquare_sq_mul_iff d l hpos]
theorem odd_squares_sum (n A B:ℕ) (hn : n ≠ 0) (V:ℕ → ℝ) :
    (∑ l ∈ (Ioc A B).filter (fun l => Odd l ∧ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * V l) =
      ∑ e ∈ (Ioc (Nat.sqrt A) (Nat.sqrt B)).filter (fun e => Odd e ∧ e.Coprime n),
        V (e ^ 2) := by
  trans ∑ e ∈ (Ioc (Nat.sqrt A) (Nat.sqrt B)).filter Odd,
    (jacobiSym ((e ^ 2:ℕ):ℤ) n:ℝ) * V (e ^ 2)
  · symm
    refine sum_bij (fun e _ => e ^ 2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      obtain ⟨he',ho⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sqrt_lt'.mp (mem_Ioc.mp he').1,
        Nat.le_sqrt'.mp (mem_Ioc.mp he').2⟩,ho.pow,⟨e,sq e⟩⟩
    · exact fun e _ k _ h => Nat.pow_left_injective (by decide : 2 ≠ 0) h
    · intro l hl
      obtain ⟨hl',ho,e,he⟩ := mem_filter.mp hl
      rw [← sq] at he
      subst l
      exact ⟨e,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sqrt_lt'.mpr (mem_Ioc.mp hl').1,
        Nat.le_sqrt'.mpr (mem_Ioc.mp hl').2⟩,
        (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ho⟩,rfl⟩
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  have he : jacobiSym ((e ^ 2:ℕ):ℤ) n = if e.Coprime n then 1 else 0 := by
    simpa only [mul_one,Nat.cast_one,jacobiSym.one_left] using jacobi_sq_mul e 1 n hn
  rw [he]
  by_cases ho : Odd e <;> by_cases hc : e.Coprime n <;> simp [ho,hc]
theorem nonsquare_split (n A B:ℕ) (hn : n ≠ 0) (V:ℕ → ℝ) :
    (∑ l ∈ (Ioc A B).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * V l) =
    (∑ l ∈ (Ioc A B).filter Odd,(jacobiSym (l:ℤ) n:ℝ) * V l) -
      ∑ e ∈ (Ioc (Nat.sqrt A) (Nat.sqrt B)).filter (fun e => Odd e ∧ e.Coprime n),
        V (e ^ 2) := by
  rw [← odd_squares_sum n A B hn V,eq_sub_iff_add_eq,add_comm]
  have h := sum_filter_add_sum_filter_not ((Ioc A B).filter Odd) IsSquare
    (fun l => (jacobiSym (l:ℤ) n:ℝ) * V l)
  simpa only [filter_filter] using h
noncomputable def allOdd (A B d n:ℕ) (W:ℕ → ℝ):ℝ :=
  ∑ l ∈ (Ioc (A / d ^ 2) (B / d ^ 2)).filter Odd,
    (jacobiSym (l:ℤ) n:ℝ) * W (d ^ 2 * l)
noncomputable def squareCorrection (A B d n:ℕ) (W:ℕ → ℝ):ℝ :=
  ∑ e ∈ (Ioc (Nat.sqrt (A / d ^ 2)) (Nat.sqrt (B / d ^ 2))).filter
    (fun e => Odd e ∧ e.Coprime n),W (d ^ 2 * e ^ 2)
noncomputable def blockRange (Y A B:ℕ) (W:ℕ → ℝ):ℝ :=
  ∑ d ∈ (Icc 1 B).filter Odd,((moebius d:ℤ):ℝ) *
    ∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      (allOdd A B d n W - squareCorrection A B d n W)
noncomputable def block (Y X:ℕ) (W:ℕ → ℝ):ℝ := blockRange Y Y X W
theorem reindex_blockRange (Y A B:ℕ) (hA : 1 ≤ A) (W:ℕ → ℝ) :
    (∑ n ∈ (Ioc 1 Y).filter (fun n => Odd n ∧ Squarefree n),
      ∑ m ∈ Ioc A B,(jacobiSym (m:ℤ) n:ℝ) *
        ((moebius (2 * m):ℤ):ℝ) ^ 2 * W m) = blockRange Y A B W := by
  let T := (Ioc 1 Y).filter (fun n => Odd n ∧ Squarefree n)
  let U := (Icc 1 B).filter Odd
  have hT (d:ℕ) :
      (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n) =
        T.filter (fun n => d.Coprime n) := by simp only [T,filter_filter]
  have hU (n:ℕ) :
      (Icc 1 B).filter (fun d => Odd d ∧ d.Coprime n) =
        U.filter (fun d => d.Coprime n) := by simp only [U,filter_filter]
  unfold blockRange
  simp_rw [hT,sum_filter (s := T),mul_sum]
  rw [sum_comm (s := U) (t := T)]
  refine sum_congr rfl fun n hn => ?_
  have hn' := Nat.ne_of_gt (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)
  rw [reindex_jacobi n A B hn' hA W,hU,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hc : d.Coprime n
  · rw [if_pos hc,if_pos hc]
    exact congrArg (fun t => ((moebius d:ℤ):ℝ) * t)
      (nonsquare_split n (A / d ^ 2) (B / d ^ 2) hn' (fun l => W (d ^ 2 * l)))
  · rw [if_neg hc,if_neg hc,mul_zero]
theorem reindex_block (Y X:ℕ) (hY : 1 ≤ Y) (W:ℕ → ℝ) :
    (∑ n ∈ (Ioc 1 Y).filter (fun n => Odd n ∧ Squarefree n),
      ∑ m ∈ Ioc Y X,(jacobiSym (m:ℤ) n:ℝ) *
        ((moebius (2 * m):ℤ):ℝ) ^ 2 * W m) = block Y X W :=
  reindex_blockRange Y Y X hY W
end MJ
namespace AJ
open Finset
theorem sqrt_step {x y:ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x * (1 / x - 1 / y) ≤ 2 / Real.sqrt x - 2 / Real.sqrt y := by
  have h (s t:ℝ) (hs : 0 < s) (ht : 0 < t) :
      s * (1 / s ^ 2 - 1 / t ^ 2) ≤ 2 / s - 2 / t := by
    have hid : 2 / s - 2 / t - s * (1 / s ^ 2 - 1 / t ^ 2) =
        (s - t) ^ 2 / (s * t ^ 2) := by field_simp; ring
    rw [← sub_nonneg,hid]
    positivity
  simpa only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le] using
    h _ _ (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
theorem step_bound {A C x y:ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hxy : x ≤ y)
    (hA : |A| ≤ C * Real.sqrt x) :
    |A * (1 / x - 1 / y)| ≤ 2 * C / Real.sqrt x - 2 * C / Real.sqrt y := by
  have hxy' : 0 ≤ 1 / x - 1 / y :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hx hxy)
  rw [abs_mul,abs_of_nonneg hxy']
  calc
    _ ≤ C * Real.sqrt x * (1 / x - 1 / y) := mul_le_mul_of_nonneg_right hA hxy'
    _ = C * (Real.sqrt x * (1 / x - 1 / y)) := mul_assoc _ _ _
    _ ≤ C * (2 / Real.sqrt x - 2 / Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (sqrt_step hx (hx.trans_le hxy)) hC
    _ = _ := by ring
theorem endpoint_bound {A C x:ℝ} (hx : 0 ≤ x) (hA : |A| ≤ C * Real.sqrt x) :
    |A / x| ≤ C / Real.sqrt x := by
  rw [abs_div,abs_of_nonneg hx]
  calc
    _ ≤ C * Real.sqrt x / x := div_le_div_of_nonneg_right hA hx
    _ = _ := by rw [mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv]
theorem weighted_tail_strong {a:ℕ → ℝ} {C:ℝ} (hC : 0 ≤ C)
    (ha : ∀ B:ℕ,|∑ m ∈ Icc 1 B,a m| ≤ C * Real.sqrt B)
    {U X:ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) :
    |∑ m ∈ Ioc U X,a m / m| ≤ 3 * C / Real.sqrt U - C / Real.sqrt X := by
  have aux : |(∑ m ∈ Ioc U X,a m / m) - (∑ m ∈ Icc 1 X,a m) / X| ≤
      3 * C / Real.sqrt U - 2 * C / Real.sqrt X := by
    induction X,hUX using Nat.le_induction with
    | base =>
      rw [Ioc_self,sum_empty,zero_sub,abs_neg]
      exact (endpoint_bound (Nat.cast_nonneg U) (ha U)).trans_eq (by ring)
    | succ X hX ih =>
      have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hU.trans hX)
      have hy : (X:ℝ) ≤ ↑(X + 1) := Nat.cast_le.mpr (Nat.le_succ X)
      rw [sum_Ioc_succ_top hX,sum_Icc_succ_top (Nat.succ_pos X)]
      calc
        _ = |((∑ m ∈ Ioc U X,a m / m) - (∑ m ∈ Icc 1 X,a m) / X) +
            (∑ m ∈ Icc 1 X,a m) * (1 / (X:ℝ) - 1 / (↑(X + 1):ℝ))| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add ih (step_bound hC hx hy (ha X))).trans_eq
          (by ring))
  calc
    _ = |((∑ m ∈ Ioc U X,a m / m) - (∑ m ∈ Icc 1 X,a m) / X) +
        (∑ m ∈ Icc 1 X,a m) / X| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add aux
      (endpoint_bound (Nat.cast_nonneg X) (ha X))).trans_eq (by ring))
theorem weighted_tail {a:ℕ → ℝ} {C:ℝ} (hC : 0 ≤ C)
    (ha : ∀ B:ℕ,|∑ m ∈ Icc 1 B,a m| ≤ C * Real.sqrt B)
    {U X:ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) :
    |∑ m ∈ Ioc U X,a m / m| ≤ 6 * C / Real.sqrt U := by
  apply (weighted_tail_strong hC ha hU hUX).trans
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
theorem family_tail {a:ℕ → ℕ → ℝ} {s : Finset ℕ} {Y U X:ℕ}
    (hs : s ⊆ Icc 1 Y) (hY : 1 ≤ Y) (hU : Y ^ 4 ≤ U)
    (ha : ∀ n ∈ s,∀ B:ℕ,|∑ m ∈ Icc 1 B,a n m| ≤ n * Real.sqrt B) :
    |∑ n ∈ s,∑ m ∈ Ioc U X,a n m / m| ≤ 3 := by
  have hc : s.card ≤ Y := by simpa using card_le_card hs
  by_cases hUX : U ≤ X
  · have hY' : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y from hY)
    have hU' : 1 ≤ U := (one_le_pow₀ hY).trans hU
    have hU'' : (Y:ℝ) ^ 2 ≤ Real.sqrt U := by
      have hpow : ((Y:ℝ) ^ 2) ^ 2 ≤ (U:ℝ) := by
        rw [← pow_mul,show 2 * 2 = (4:ℕ) by decide]
        exact_mod_cast hU
      simpa only [Real.sqrt_sq (sq_nonneg _)] using Real.sqrt_le_sqrt hpow
    calc
      _ ≤ ∑ n ∈ s,|∑ m ∈ Ioc U X,a n m / m| := abs_sum_le_sum_abs _ _
      _ ≤ s.card • (3 * (Y:ℝ) / Real.sqrt U) := by
        apply sum_le_card_nsmul
        intro n hn
        have hny : (n:ℝ) ≤ Y := Nat.cast_le.mpr (mem_Icc.mp (hs hn)).2
        refine (weighted_tail_strong (Nat.cast_nonneg n) (ha n hn) hU' hUX).trans ?_
        exact (sub_le_self _ (by positivity)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hny (by norm_num)) (by positivity))
      _ ≤ (Y:ℝ) * (3 * (Y:ℝ) / (Y:ℝ) ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (Nat.cast_le.mpr hc)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hU'')
          (by positivity) (by positivity)
      _ = 3 := by field_simp
  · simp [Finset.Ioc_eq_empty_of_le (le_of_not_ge hUX)]
end AJ
namespace BJ
open Finset
theorem rows {n B:ℕ} (F:ℕ → ℝ) (hF : F 0 = 0)
    (hbound : ∀ t,|F t| ≤ (n:ℝ)) :
    |∑ d ∈ (Icc 1 B).filter (fun d => Odd d ∧ d.Coprime n),
      (ArithmeticFunction.moebius d:ℝ) * F (B / d ^ 2)| ≤
      (n:ℝ) * Real.sqrt B := by
  let T := (Icc 1 B).filter (fun d => Odd d ∧ d.Coprime n)
  let U := T.filter (fun d => d ≤ Nat.sqrt B)
  let f := fun d:ℕ => (ArithmeticFunction.moebius d:ℝ) * F (B / d ^ 2)
  have hrows : ∑ d ∈ U,f d = ∑ d ∈ T,f d := by
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have hd' : Nat.sqrt B < d := lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨hd,h⟩)
    simp only [f,Nat.div_eq_of_lt (Nat.sqrt_lt'.mp hd'),hF,mul_zero]
  have hcount : U.card ≤ Nat.sqrt B := by
    have hsub : U ⊆ Icc 1 (Nat.sqrt B) := by
      intro d hd
      obtain ⟨hT,hle⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hT).1).1,hle⟩
    simpa using card_le_card hsub
  have hterm (d:ℕ) (_ : d ∈ U) : |f d| ≤ (n:ℝ) := by
    have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (hbound _)
  change |∑ d ∈ T,f d| ≤ _
  rw [← hrows]
  refine (abs_sum_le_sum_abs f U).trans ((sum_le_card_nsmul U _ _ hterm).trans ?_)
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hcount).trans Real.nat_sqrt_le_real_sqrt) (Nat.cast_nonneg _)
theorem partial_bound {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (B:ℕ) :
    |∑ m ∈ Icc 1 B,(jacobiSym (m:ℤ) n:ℝ) *
      ((ArithmeticFunction.moebius (2 * m):ℤ):ℝ) ^ 2| ≤
      (n:ℝ) * Real.sqrt B := by
  have h := MJ.reindex_full n 0 B (by omega) (fun _ => 1)
  simp only [mul_one,Nat.zero_div] at h
  have hset : Icc 1 B = Ioc 0 B := by
    ext m
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hset,h]
  exact rows (B := B) (n := n)
    (fun t => ∑ j ∈ (Ioc 0 t).filter Odd,(jacobiSym (j:ℤ) n:ℝ))
    (by simp) (CJ.odd_sum_Ioc_zero_bound hn ho hs)
end BJ
namespace PJ
open Filter
noncomputable def principal (x:ℝ):ℝ :=
  ∑ m ∈ Finset.Ioc ⌊Real.log x ^ 100⌋₊ ⌊x⌋₊,
    ((ArithmeticFunction.moebius (2 * m):ℤ):ℝ) ^ 2 / m
theorem principal_nonneg (x:ℝ) : 0 ≤ principal x := by
  unfold principal
  exact Finset.sum_nonneg fun m _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
theorem principal_bound {x:ℝ} (hx : 1 ≤ x) : principal x ≤ 1 + Real.log x := by
  calc
    principal x ≤ ∑ m ∈ Finset.Ioc ⌊Real.log x ^ 100⌋₊ ⌊x⌋₊,(m:ℝ)⁻¹ := by
      unfold principal
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rcases ArithmeticFunction.moebius_eq_or (2 * m) with h | h | h <;> norm_num [h]
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,(m:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega,hb⟩
      · intro m _ _
        positivity
    _ = (harmonic ⌊x⌋₊ : ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ 1 + Real.log x := harmonic_floor_le_one_add_log x hx
theorem negligible :
    Tendsto (fun x => principal x / (Real.log x ^ 50)) atTop (nhds 0) := by
  have hpow : Tendsto (fun x:ℝ => Real.log x ^ 49) atTop atTop :=
    (tendsto_pow_atTop (by decide : 49 ≠ 0)).comp Real.tendsto_log_atTop
  have hupper : Tendsto (fun x:ℝ => 2 / Real.log x ^ 49) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun x => div_nonneg (principal_nonneg x)
      (Even.pow_nonneg (show Even 50 from ⟨25,rfl⟩) _)
  · filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with x hx hlog
    have hpos : 0 < Real.log x := zero_lt_one.trans_le hlog
    calc
      principal x / Real.log x ^ 50 ≤ 2 * Real.log x / Real.log x ^ 50 :=
        div_le_div_of_nonneg_right (by linarith [principal_bound hx]) (by positivity)
      _ = 2 / Real.log x ^ 49 := by
        rw [show 50 = 49 + 1 by rfl,pow_succ,mul_div_mul_right _ _ hpos.ne']
theorem cutoff_lt :
    ∀ᶠ x:ℝ in atTop,1 ≤ ⌊Real.log x ^ 100⌋₊ ∧ ⌊Real.log x ^ 100⌋₊ ^ 4 ≤ ⌊x⌋₊ := by
  filter_upwards [eventually_ge_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.isLittleO_pow_log_id_atTop (n := 100 * 4)).bound zero_lt_one] with x hx hl hb
  have hL : 1 ≤ Real.log x ^ 100 := one_le_pow₀ hl
  refine ⟨(Nat.one_le_floor_iff _).mpr hL,Nat.le_floor ?_⟩
  rw [Nat.cast_pow]
  calc
    (⌊Real.log x ^ 100⌋₊ : ℝ) ^ 4 ≤ (Real.log x ^ 100) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hL)) 4
    _ ≤ x := by
      rw [← pow_mul]
      apply (le_abs_self _).trans
      simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg hx,one_mul] using hb
theorem transfer {F:ℕ → ℝ} {ε:ℝ}
    (h : ∃ᶠ N:ℕ in atTop,F N ≤ -ε * Real.sqrt N) :
    ∃ᶠ x:ℝ in atTop,F ⌊Real.log x ^ 100⌋₊ ≤ -ε * Real.log x ^ 50 := by
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨N,hN,hF⟩ := frequently_atTop.mp h ⌈Real.log a ^ 100⌉₊
  have hN' : Real.log a ^ 100 ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hcont : ContinuousOn (fun t:ℝ => t ^ 100) (Set.Ici (Real.log a)) :=
    (continuous_id.pow 100).continuousOn
  obtain ⟨t,ht,heq⟩ := intermediate_value_Ici hcont
    (tendsto_pow_atTop (by decide)) (Set.mem_Ici.mpr hN')
  change t ^ 100 = (N:ℝ) at heq
  have hroot : Real.sqrt (N:ℝ) = t ^ 50 := by
    rw [← heq,show 100 = 50 * 2 by rfl,pow_mul]
    exact Real.sqrt_sq (Even.pow_nonneg (show Even 50 from ⟨25,rfl⟩) t)
  refine ⟨Real.exp t,(Real.le_exp_log a).trans (Real.exp_le_exp.mpr ht),?_⟩
  rw [Real.log_exp,heq,Nat.floor_natCast,← hroot]
  exact hF
end PJ
namespace OH
open Finset
noncomputable def oddH (N:ℕ):ℝ := ∑ j ∈ (Ioc 0 N).filter Odd,(j:ℝ)⁻¹
theorem harmonic_real (N:ℕ) :
    (harmonic N:ℝ) = ∑ j ∈ Ioc 0 N,(j:ℝ)⁻¹ := by
  have heq : Icc 1 N = Ioc 0 N := by
    ext j
    simp only [mem_Icc,mem_Ioc]
    omega
  simp only [harmonic_eq_sum_Icc,heq,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
theorem halve (N:ℕ) :
    oddH N + (harmonic (N / 2):ℝ) / 2 = (harmonic N:ℝ) := by
  rw [harmonic_real,harmonic_real,← sum_filter_add_sum_filter_not (Ioc 0 N) Odd]
  refine congrArg (oddH N + ·) ?_
  rw [div_eq_mul_inv,sum_mul]
  refine sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Ioc] at hj
    rw [mem_filter,mem_Ioc,Nat.not_odd_iff]
    omega
  · intro j _ k _ h
    omega
  · intro j hj
    rw [mem_filter,mem_Ioc,Nat.not_odd_iff] at hj
    exact ⟨j / 2,by rw [mem_Ioc]; omega,by omega⟩
  · intro j _
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
theorem upper {x:ℝ} (hx : 1 ≤ x) {N:ℕ} (hn : N ≤ ⌊x⌋₊) :
    oddH N ≤ 1 + Real.log x := by
  refine le_trans ?_ (harmonic_floor_le_one_add_log x hx)
  rw [harmonic_real]
  unfold oddH
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hj).1
  exact mem_Ioc.mpr ⟨h₁,h₂.trans hn⟩
theorem approx {x:ℝ} (hx : 1 ≤ x) :
    |oddH ⌊x⌋₊ - Real.log x / 2| ≤ 2 := by
  have h := halve ⌊x⌋₊
  have hx' := zero_lt_one.trans_le hx
  apply abs_le.mpr
  constructor
  · have hmono : (harmonic (⌊x⌋₊ / 2):ℝ) ≤ (harmonic ⌊x⌋₊ : ℝ) := by
      rw [harmonic_real,harmonic_real]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
      exact mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.div_le_self _ _)⟩
    linarith [log_le_harmonic_floor x hx'.le]
  · have hlow := log_le_harmonic_floor (x / 2) (by positivity)
    rw [Nat.floor_div_ofNat,Real.log_div hx'.ne' (by norm_num)] at hlow
    linarith [harmonic_floor_le_one_add_log x hx,
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
end OH
namespace DJ
open Filter Finset OMA.S_mo_438479
open scoped Topology
noncomputable def rows (Y L U:ℕ):ℝ :=
  ∑ n ∈ (Ioc 1 Y).filter (fun n => Odd n ∧ Squarefree n),
    ∑ m ∈ Ioc L U,(jacobiSym (m:ℤ) n:ℝ) *
      ((ArithmeticFunction.moebius (2 * m):ℤ):ℝ) ^ 2 / m
noncomputable def F (Y:ℕ):ℝ := rows Y Y (Y ^ 4)
noncomputable def cutoff (x:ℝ):ℕ := ⌊Real.log x ^ 100⌋₊
theorem decomposition (x:ℝ) (hx : 1 ≤ cutoff x) :
    S x = PJ.principal x + rows (cutoff x) (cutoff x) ⌊x⌋₊ := by
  unfold cutoff at *
  unfold S rows PJ.principal
  rw [Icc_eq_cons_Ioc hx,sum_cons,sum_filter]
  congr 1
  · simp only [BJ.moebius_indicator 1,odd_one,squarefree_one,and_self,
      if_true,jacobiSym.one_right,Int.cast_one,one_mul]
  · apply sum_congr rfl
    intro n _
    rw [BJ.moebius_indicator]
    split <;> simp
theorem tail {Y U X:ℕ} (hY : 1 ≤ Y) (hU : Y ^ 4 ≤ U) :
    |rows Y U X| ≤ 3 := by
  unfold rows
  apply AJ.family_tail (Y := Y) _ hY hU
  · intro n hn
    obtain ⟨hm,ho,hs⟩ := mem_filter.mp hn
    exact BJ.partial_bound (mem_Ioc.mp hm).1 ho hs
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hn₁.le,hn₂⟩
theorem rows_add (Y:ℕ) {L U X:ℕ} (h : L ≤ U) (h' : U ≤ X) :
    rows Y L U + rows Y U X = rows Y L X := by
  unfold rows
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n _ => sum_Ioc_consecutive _ h h'
theorem truncate {Y U:ℕ} (hY : 1 ≤ Y) (hU : Y ^ 4 ≤ U) :
    |rows Y Y U - F Y| ≤ 3 := by
  have h : Y ≤ Y ^ 4 := Nat.le_self_pow (by decide) Y
  rw [← rows_add Y h hU,F,add_sub_cancel_left]
  exact tail hY le_rfl
theorem approximation :
    ∀ᶠ x:ℝ in atTop,|S x - PJ.principal x - F (cutoff x)| ≤ 3 := by
  filter_upwards [PJ.cutoff_lt] with x hx
  rw [decomposition x hx.1,add_sub_cancel_left]
  exact truncate hx.1 hx.2
theorem contribution :
    Tendsto (fun x:ℝ => (S x - F (cutoff x)) / Real.log x ^ 50)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun x:ℝ => Real.log x ^ 50) atTop atTop :=
    (tendsto_pow_atTop (by decide : 50 ≠ 0)).comp Real.tendsto_log_atTop
  have h₃ : Tendsto (fun x:ℝ => 3 / Real.log x ^ 50) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hlo := PJ.negligible.sub h₃
  have hhi := PJ.negligible.add h₃
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [approximation,ht.eventually_gt_atTop 0] with x hx hp
    simp only [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).1]) hp.le
  · filter_upwards [approximation,ht.eventually_gt_atTop 0] with x hx hp
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hp.le
theorem disproof_of_frequent {ε:ℝ} (hε : 0 < ε)
    (h : ∃ᶠ N:ℕ in atTop,F N ≤ -ε * Real.sqrt N) :
    ¬ (type_of% @OMA.S_mo_438479.main) := by
  intro hpos
  change Tendsto S atTop atTop at hpos
  have ht : Tendsto (fun x:ℝ => Real.log x ^ 50) atTop atTop :=
    (tendsto_pow_atTop (by decide : 50 ≠ 0)).comp Real.tendsto_log_atTop
  obtain ⟨x,hF,hx,hp,he⟩ := ((PJ.transfer h).and_eventually
    ((hpos.eventually_gt_atTop 0).and ((ht.eventually_gt_atTop 0).and
      (contribution.eventually (gt_mem_nhds hε))))).exists
  change (S x - F (cutoff x)) / Real.log x ^ 50 < ε at he
  change F (cutoff x) ≤ -ε * Real.log x ^ 50 at hF
  linarith [(div_lt_iff₀ hp).mp he]
end DJ
namespace OH
open Finset
theorem expand (X:ℕ) :
    (∑ m ∈ Ioc 0 X,((ArithmeticFunction.moebius (2 * m):ℤ):ℝ) ^ 2 / m) =
      ∑ d ∈ (Icc 1 X).filter Odd,
        (ArithmeticFunction.moebius d:ℝ) / (d:ℝ) ^ 2 * oddH (X / d ^ 2) := by
  have h := MJ.reindex_full 1 0 X one_ne_zero (fun m => (m:ℝ)⁻¹)
  simp only [jacobiSym.one_right,Int.cast_one,one_mul,Nat.zero_div] at h
  simp only [div_eq_mul_inv]
  rw [h]
  refine sum_congr ?_ fun d _ => ?_
  · ext d
    simp [Nat.coprime_iff_gcd_eq_one]
  rw [oddH,mul_sum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Nat.cast_mul,Nat.cast_pow,mul_inv_rev]
  ring
theorem tail {Y X:ℕ} (hY : 1 ≤ Y) :
    (∑ d ∈ (Ioc Y X).filter Odd,1 / (d:ℝ) ^ 2) ≤ 1 / (Y:ℝ) := by
  by_cases hYX : Y ≤ X
  · have h : (∑ d ∈ Ioc Y X,1 / (d:ℝ) ^ 2) ≤ 1 / (Y:ℝ) - 1 / (X:ℝ) := by
      induction X,hYX using Nat.le_induction with
      | base => simp
      | succ X hX ih =>
        have hpos : 0 < (X:ℝ) := Nat.cast_pos.mpr (hY.trans hX)
        have step : 1 / ((X:ℝ) + 1) ^ 2 ≤ 1 / (X:ℝ) - 1 / ((X:ℝ) + 1) := by
          field_simp
          linarith
        rw [sum_Ioc_succ_top hX]
        simp only [Nat.cast_succ]
        exact (add_le_add ih step).trans_eq (by ring)
    refine le_trans ?_ (h.trans (sub_le_self _ (by positivity)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hYX),filter_empty,sum_empty]
    positivity
theorem mass (Y:ℕ) :
    (∑ d ∈ (Icc 1 Y).filter Odd,1 / (d:ℝ) ^ 2) ≤ 2 := by
  by_cases h : 1 ≤ Y
  · have ht := tail (Y := 1) (X := Y) le_rfl
    rw [← Ioc_insert_left h,filter_insert,if_pos (show Odd (1:ℕ) by decide),
      sum_insert (by simp)]
    rw [Nat.cast_one,one_pow,div_one]
    rw [Nat.cast_one,div_one] at ht
    linarith
  · rw [Icc_eq_empty h,filter_empty,sum_empty]
    norm_num
end OH
namespace DJ
open Finset Filter
noncomputable def mass (w:ℕ → ℝ) (X n m:ℕ):ℝ :=
  ∑ N ∈ Ico (max X n) (min (2 * X) m),w N
theorem mass_sum (w:ℕ → ℝ) (X n m:ℕ) (z:ℝ) :
    (∑ N ∈ Ico X (2 * X),if n ≤ N ∧ N < m then w N * z else 0) =
      mass w X n m * z := by
  have hs : (Ico X (2 * X)).filter (fun N => n ≤ N ∧ N < m) =
      Ico (max X n) (min (2 * X) m) := by
    ext N
    simp only [mem_filter,mem_Ico,max_le_iff,lt_min_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  rw [← sum_filter,hs,mass,sum_mul]
theorem sum_mass (X B:ℕ) (p:ℕ → Prop) [DecidablePred p] (w:ℕ → ℝ)
    (a:ℕ → ℕ → ℝ) :
    (∑ N ∈ Ico X (2 * X),w N * ∑ n ∈ (Ioc 1 N).filter p,∑ m ∈ Ioc N B,a n m) =
      ∑ n ∈ (Ioc 1 (2 * X)).filter p,∑ m ∈ Ioc X B,mass w X n m * a n m := by
  calc
    _ = ∑ N ∈ Ico X (2 * X),∑ n ∈ (Ioc 1 (2 * X)).filter p,∑ m ∈ Ioc X B,
          if n ≤ N ∧ N < m then w N * a n m else 0 := by
      refine sum_congr rfl fun N hN => ?_
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hN
      have hnset : (Ioc 1 N).filter p = ((Ioc 1 (2 * X)).filter p).filter (· ≤ N) := by
        ext n
        simp only [mem_filter,mem_Ioc]
        exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans hhi.le⟩,h.2⟩,h.1.2⟩,
          fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
      have hmset : Ioc N B = (Ioc X B).filter (N < ·) := by
        ext m
        simp only [mem_filter,mem_Ioc]
        exact ⟨fun h => ⟨⟨hlo.trans_lt h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
      rw [hnset,sum_filter,mul_sum]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n ≤ N
      · rw [if_pos hn,hmset,mul_sum,sum_filter]
        simp only [hn,true_and]
      · simp [hn]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun m _ => mass_sum w X n m (a n m)
noncomputable def weightedAvg (w:ℕ → ℕ → ℝ) (X:ℕ):ℝ :=
  ∑ n ∈ (Ioc 1 (2 * X)).filter (fun n => Odd n ∧ Squarefree n),
    ∑ m ∈ Ioc X ((2 * X) ^ 4),mass (w X) X n m *
      ((jacobiSym (m:ℤ) n:ℝ) * ((ArithmeticFunction.moebius (2*m):ℤ):ℝ)^2 / m)
theorem weightedAvg_eq (w:ℕ → ℕ → ℝ) (X:ℕ) :
    weightedAvg w X = ∑ N ∈ Ico X (2 * X),w X N * rows N N ((2 * X) ^ 4) := by
  unfold weightedAvg rows
  exact (sum_mass X ((2 * X) ^ 4) (fun n => Odd n ∧ Squarefree n) (w X)
    (fun n m => (jacobiSym (m:ℤ) n:ℝ) *
      ((ArithmeticFunction.moebius (2*m):ℤ):ℝ)^2 / m)).symm
theorem freq_of_approxAvg {w:ℕ → ℕ → ℝ} {G:ℕ → ℕ → ℝ} {δ:ℝ}
    (hG : ∀ X N,N ∈ Ico X (2 * X) → |G X N - F N| ≤ 3)
    (hw : ∀ X N,N ∈ Ico X (2 * X) → 0 < w X N) (hδ : 0 < δ)
    (h : ∃ᶠ X:ℕ in atTop,(∑ N ∈ Ico X (2 * X),w X N * G X N) ≤ (∑ N ∈ Ico X (2 * X),w X N) *
      (-δ * Real.sqrt X)) :
    ∃ᶠ N:ℕ in atTop,F N ≤ -(δ / 4) * Real.sqrt N := by
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨X,hX,havg⟩ := frequently_atTop.mp h (max a (max 1 ⌈(6 / δ)^2⌉₊))
  obtain ⟨ha,hX'⟩ := max_le_iff.mp hX
  obtain ⟨hpos,hbig⟩ := max_le_iff.mp hX'
  have hlarge : 6 ≤ Real.sqrt (X:ℝ) * δ := by
    apply (div_le_iff₀ hδ).mp
    exact Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hbig))
  have hne : (Ico X (2 * X)).Nonempty := ⟨X,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  rw [sum_mul] at havg
  obtain ⟨N,hN,hwrow⟩ := exists_le_of_sum_le hne havg
  have hr := (mul_le_mul_iff_right₀ (hw X N hN)).mp hwrow
  have htail := (abs_le.mp (hG X N hN)).1
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hN
  have hroot : Real.sqrt N ≤ 2 * Real.sqrt X := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcast : (N:ℝ) ≤ 2 * (X:ℝ) := by exact_mod_cast hhi.le
    linarith [Nat.cast_nonneg (α := ℝ) X]
  refine ⟨N,ha.trans hlo,?_⟩
  linarith only [hr,htail,hlarge,mul_le_mul_of_nonneg_left hroot hδ.le]
theorem freq_of_weightedAvg {w:ℕ → ℕ → ℝ} {δ:ℝ}
    (hw : ∀ X N,N ∈ Ico X (2 * X) → 0 < w X N) (hδ : 0 < δ)
    (h : ∃ᶠ X:ℕ in atTop,weightedAvg w X ≤ (∑ N ∈ Ico X (2 * X),w X N) *
      (-δ * Real.sqrt X)) :
    ∃ᶠ N:ℕ in atTop,F N ≤ -(δ / 4) * Real.sqrt N := by
  refine freq_of_approxAvg (G := fun X N => rows N N ((2 * X)^4)) ?_ hw hδ ?_
  · intro X N hN
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hN
    exact truncate (by omega) (Nat.pow_le_pow_left hhi.le 4)
  · simpa only [weightedAvg_eq] using h
noncomputable def cubic (X N:ℕ):ℝ :=
  ((N:ℝ) - X)^2 * (3 * X - 2 * ((N:ℝ) - X))
noncomputable def cubicWeight (X N:ℕ):ℝ := cubic X (N + 1) - cubic X N
theorem cubicWeight_pos (X N:ℕ) (h : N ∈ Ico X (2 * X)) : 0 < cubicWeight X N := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp h
  have ha : (X:ℝ) ≤ N := Nat.cast_le.mpr hlo
  have hb : (N:ℝ) + 1 ≤ 2 * X := by exact_mod_cast (Nat.succ_le_of_lt hhi)
  have hc : 0 ≤ 6 * ((N:ℝ) - X) * (2 * X - ((N:ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
  unfold cubicWeight cubic
  rw [Nat.cast_add,Nat.cast_one]
  ring_nf at hc ⊢
  linarith only [ha,hb,hc]
theorem cubic_total (X L U:ℕ) (h : L ≤ U) :
    ∑ N ∈ Ico L U,cubicWeight X N = cubic X U - cubic X L := by
  unfold cubicWeight
  rw [sum_Ico_eq_sub _ h,sum_range_sub,sum_range_sub]
  ring
theorem cubic_mass (X n m:ℕ) :
    mass (cubicWeight X) X n m =
      if max X n ≤ min (2 * X) m then cubic X (min (2 * X) m) - cubic X (max X n)
      else 0 := by
  unfold mass
  split_ifs with h
  · exact cubic_total _ _ _ h
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
theorem freq_of_cubic {δ:ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ X:ℕ in atTop,weightedAvg cubicWeight X ≤ (X:ℝ)^3 * (-δ * Real.sqrt X)) :
    ∃ᶠ N:ℕ in atTop,F N ≤ -(δ / 4) * Real.sqrt N := by
  apply freq_of_weightedAvg cubicWeight_pos hδ
  refine h.mono fun X hx => ?_
  have htotal : (∑ N ∈ Ico X (2 * X),cubicWeight X N) = (X:ℝ)^3 := by
    rw [cubic_total _ _ _ (by omega)]
    unfold cubic
    push_cast
    ring
  rwa [htotal]
end DJ
namespace DJ
open Finset Filter
open scoped Topology
noncomputable def completedRows (Y:ℕ):ℝ := limUnder atTop (rows Y Y)
theorem rows_tendsto (Y:ℕ) :
    Tendsto (rows Y Y) atTop (𝓝 (completedRows Y)) := by
  apply CauchySeq.tendsto_limUnder
  let s := (Ioc 1 Y).filter (fun n => Odd n ∧ Squarefree n)
  let b (n U:ℕ) := 6 * (n:ℝ) / Real.sqrt U
  have hlim : Tendsto (fun U => ∑ n ∈ s,b n U) atTop (𝓝 0) := by
    have heach (n:ℕ) (_ : n ∈ s) : Tendsto (b n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [sum_const_zero] using (tendsto_finsetSum s heach)
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨U,hU,hY,hu⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_ge_atTop Y).and (hlim.eventually (gt_mem_nhds hε)))).exists
  refine ⟨U,fun B hB => ?_⟩
  rw [Real.dist_eq,← rows_add Y hY hB,add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ hu
  unfold rows
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  obtain ⟨hm,ho,hs⟩ := mem_filter.mp hn
  exact AJ.weighted_tail (Nat.cast_nonneg n) (BJ.partial_bound (mem_Ioc.mp hm).1 ho hs) hU hB
theorem completedRows_error {Y:ℕ} (hY : 1 ≤ Y) :
    |completedRows Y - F Y| ≤ 3 := by
  apply le_of_tendsto ((rows_tendsto Y).sub_const (F Y)).abs
  filter_upwards [eventually_ge_atTop (Y ^ 4)] with B hB
  exact truncate hY hB
noncomputable def completedAvg (w:ℕ → ℕ → ℝ) (X:ℕ):ℝ :=
  ∑ N ∈ Ico X (2 * X),w X N * completedRows N
theorem completedAvg_tendsto (w:ℕ → ℕ → ℝ) (X:ℕ) :
    Tendsto (fun B:ℕ =>
      ∑ n ∈ (Ioc 1 (2 * X)).filter (fun n => Odd n ∧ Squarefree n),
        ∑ m ∈ Ioc X B,mass (w X) X n m *
          ((jacobiSym (m:ℤ) n:ℝ) * ((ArithmeticFunction.moebius (2*m):ℤ):ℝ)^2 / m))
      atTop (𝓝 (completedAvg w X)) := by
  have h : Tendsto (fun B => ∑ N ∈ Ico X (2 * X),w X N * rows N N B)
      atTop (𝓝 (completedAvg w X)) :=
    tendsto_finsetSum _ (fun N _ => (rows_tendsto N).const_mul (w X N))
  exact h.congr' (Eventually.of_forall fun B =>
    sum_mass X B (fun n => Odd n ∧ Squarefree n) (w X) (fun n m =>
      (jacobiSym (m:ℤ) n:ℝ) * ((ArithmeticFunction.moebius (2*m):ℤ):ℝ)^2 / m))
theorem freq_of_completedAvg {w:ℕ → ℕ → ℝ} {δ:ℝ}
    (hw : ∀ X N,N ∈ Ico X (2 * X) → 0 < w X N) (hδ : 0 < δ)
    (h : ∃ᶠ X:ℕ in atTop,completedAvg w X ≤
      (∑ N ∈ Ico X (2 * X),w X N) * (-δ * Real.sqrt X)) :
    ∃ᶠ N:ℕ in atTop,F N ≤ -(δ / 4) * Real.sqrt N := by
  refine freq_of_approxAvg (G := fun _ N => completedRows N) ?_ hw hδ h
  intro X N hN
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hN
  exact completedRows_error (by omega)
theorem freq_of_completed_cubic {δ:ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ X:ℕ in atTop,completedAvg cubicWeight X ≤ (X:ℝ)^3 * (-δ * Real.sqrt X)) :
    ∃ᶠ N:ℕ in atTop,F N ≤ -(δ / 4) * Real.sqrt N := by
  apply freq_of_completedAvg cubicWeight_pos hδ
  refine h.mono fun X hx => ?_
  have htotal : (∑ N ∈ Ico X (2 * X),cubicWeight X N) = (X:ℝ)^3 := by
    rw [cubic_total _ _ _ (by omega)]
    unfold cubic
    push_cast
    ring
  rwa [htotal]
end DJ
namespace SJ
open Finset Filter
open scoped Topology
noncomputable section
def A (d:ℕ):ℝ := limUnder atTop (Ap d)
def J (t:ℝ):ℝ :=
  2 * limUnder atTop (fun T:ℝ =>
    ∫ w in (1:ℝ)..T,(1 - 1 / Real.sqrt w) *
      (Real.cos (2 * Real.pi * t^2 * w) + Real.sin (2 * Real.pi * t^2 * w)) / w)
def entry (d n:ℕ):ℝ := rho (d * (n+1)) * J (((n:ℝ) + 1) / d)
def bracket (d:ℕ):ℝ := (∑' n,entry d n) / d - A d
def term (n:ℕ):ℝ := wt (2*n+1) * bracket (2*n+1)
def Z:ℝ := ∑' n,term n
def K:ℝ := 2 / Real.pi^2 * Z
def KernelBound : Prop := ∀ t:ℝ,0 < t → |J t| ≤ 0.08 / t^4
def P (u:ℝ):ℝ := 7.15 + 9.3*u + 1.5*u^2
def Q (u:ℝ):ℝ := 19.45 + 12.3*u + 1.5*u^2
def OuterBound : Prop :=
  ∀ d:ℕ,501 < d → Odd d → |bracket d| ≤ P (Real.log d) / d
def ApproxBound (j0:ℕ → ℕ → ℝ) : Prop :=
  ∀ h d:ℕ,1 ≤ h → h ≤ d → d ≤ 501 →
    |J ((h:ℝ) / d) - j0 h d| ≤ 0.01
end
end SJ
namespace SJ
open Finset Filter
open scoped Topology
noncomputable section
lemma factor_mem (d p:ℕ) : 0 ≤ factor d p ∧ factor d p ≤ 1 := by
  unfold factor
  split
  · rename_i h
    have hp : (2:ℝ) ≤ p := by exact_mod_cast h.1.two_le
    have hp' : (0:ℝ) < p := by linarith
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).2 (by nlinarith)),
      sub_le_self _ (by positivity)⟩
  · simp
lemma Ap_mem (d N:ℕ) : 0 ≤ Ap d N ∧ Ap d N ≤ 1 := by
  have h := fun (p:ℕ) (_ : p ∈ range (N+1)) => (factor_mem d p).1
  exact ⟨mul_nonneg (rho_mem d).1 (prod_nonneg h),
    mul_le_one₀ (rho_mem d).2 (prod_nonneg h)
      (prod_le_one h (fun p _ => (factor_mem d p).2))⟩
lemma Ap_step (d N:ℕ) : Ap d (N+1) = Ap d N * factor d (N+1) := by
  simp only [Ap,prod_range_succ _ (N+1),mul_assoc]
lemma Ap_anti (d:ℕ) : Antitone (Ap d) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Ap_step]
  exact mul_le_of_le_one_right (Ap_mem d n).1 (factor_mem _ _).2
lemma Ap_tendsto (d:ℕ) : Tendsto (Ap d) atTop (𝓝 (A d)) := by
  apply tendsto_nhds_limUnder
  refine ⟨_,tendsto_atTop_ciInf (Ap_anti d) ⟨0,?_⟩⟩
  rintro _ ⟨N,rfl⟩
  exact (Ap_mem d N).1
lemma Ap_drop (d n:ℕ) :
    Ap d n - Ap d (n+1) ≤ 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+2) := by
  rw [Ap_step,← mul_one_sub]
  have h : 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+2) =
      1 / (((n:ℝ)+1)*((n:ℝ)+2)) := by field_simp; ring
  rw [h]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr (factor_mem _ _).2) (Ap_mem d n).2).trans ?_
  unfold factor
  split
  · simp only [Nat.cast_add,Nat.cast_one,sub_sub_cancel,add_assoc,one_add_one_eq_two]
    exact le_rfl
  · rw [sub_self]
    positivity
lemma Ap_error (d N:ℕ) : |A d - Ap d N| ≤ 1 / ((N:ℝ)+1) := by
  have h : ∀ n,N ≤ n → Ap d N - Ap d n ≤ 1 / ((N:ℝ)+1) - 1 / ((n:ℝ)+1) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      push_cast
      rw [add_assoc,one_add_one_eq_two]
      linarith [Ap_drop d n]
  have hs : A d ≤ Ap d N := le_of_tendsto (Ap_tendsto d)
    ((eventually_ge_atTop N).mono (fun _ hn => Ap_anti d hn))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs)]
  refine le_of_tendsto (tendsto_const_nhds.sub (Ap_tendsto d)) ?_
  exact (eventually_ge_atTop N).mono (fun n hn =>
    (h n hn).trans (sub_le_self _ (by positivity)))
lemma remainder (a:ℕ → ℝ) (k:ℕ) (f:ℕ → ℝ) (hf : ∀ n,0 ≤ f n)
    (ha : ∀ n,|a (n+k)| ≤ f n - f (n+1)) :
    Summable a ∧ |(∑' n,a n) - ∑ n ∈ range k,a n| ≤ f 0 := by
  have hs : ∀ N,(∑ n ∈ range N,|a (n+k)|) ≤ f 0 := by
    intro N
    calc
      _ ≤ ∑ n ∈ range N,(f n - f (n+1)) := sum_le_sum (fun n _ => ha n)
      _ = f 0 - f N := sum_range_sub' f N
      _ ≤ _ := sub_le_self _ (hf _)
  have hs' : Summable (fun n => a (n+k)) :=
    (summable_of_sum_range_le (fun _ => abs_nonneg _) hs).of_abs
  have h := (summable_nat_add_iff k).1 hs'
  refine ⟨h,?_⟩
  rw [← h.sum_add_tsum_nat_add k,add_sub_cancel_left]
  refine le_of_tendsto' hs'.hasSum.tendsto_sum_nat.abs (fun N => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (hs N)
lemma quartic_step (x:ℝ) (hx : 0 < x) :
    1 / (x+1)^4 ≤ 1 / (3*x^3) - 1 / (3*(x+1)^3) := by
  field_simp
  nlinarith [sq_nonneg x]
lemma h_tail (hJ : KernelBound) (d:ℕ) (hd : 0 < d) :
    Summable (entry d) ∧
    |(∑' n,entry d n) - ∑ n ∈ range d,entry d n| ≤ 0.08 * d / 3 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let f:ℕ → ℝ := fun n => 0.08 * (d:ℝ)^4 * (1 / (3*((n:ℝ)+d)^3))
  have f0 : f 0 = 0.08 * d / 3 := by
    dsimp [f]
    push_cast
    rw [zero_add]
    field_simp
  rw [← f0]
  refine remainder (entry d) d f (fun n => by dsimp [f]; positivity) ?_
  intro n
  unfold entry
  rw [abs_mul,abs_of_nonneg (rho_mem _).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (rho_mem _).2).trans
  refine (hJ _ (by positivity)).trans ?_
  dsimp [f]
  push_cast
  rw [show (n:ℝ)+1+d = (n:ℝ)+d+1 by ring,← mul_sub]
  have hs := mul_le_mul_of_nonneg_left (quartic_step ((n:ℝ)+d) (by positivity))
    (show (0:ℝ) ≤ 0.08 * (d:ℝ)^4 by positivity)
  exact le_trans (by rw [div_pow,div_div_eq_mul_div]; exact le_of_eq (by ring)) hs
lemma log501 : Real.log 501 ≤ 6.22 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 501 / 2^9 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h
  push_cast at h
  have h2 : Real.log 2 ≤ 0.6932 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6932) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith
lemma log_lower {x:ℝ} (hx : 501 ≤ x) : 3 ≤ Real.log x := by
  have h := Real.log_le_log (show (0:ℝ) < 2^6 by norm_num) (show (2:ℝ)^6 ≤ x by linarith)
  rw [Real.log_pow] at h
  push_cast at h
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / 2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h2
  linarith
lemma log_step (x:ℝ) (hx : 0 < x) :
    2 / (x+2) ≤ Real.log (x+2) - Real.log x ∧
      Real.log (x+2) - Real.log x ≤ 2 / x := by
  have hp : 0 < x+2 := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < x/(x+2) by positivity)
  have k := Real.log_le_sub_one_of_pos (show 0 < (x+2)/x by positivity)
  rw [Real.log_div hx.ne' hp.ne'] at h
  rw [Real.log_div hp.ne' hx.ne'] at k
  constructor
  · have e : x/(x+2) - 1 = -(2/(x+2)) := by field_simp; ring
    linarith
  · have e : (x+2)/x - 1 = 2/x := by field_simp; ring
    linarith
lemma odd_harmonic (N:ℕ) :
    (∑ n ∈ range (N+1),1 / ((2:ℝ)*n+1)) ≤ 1 + Real.log (2*(N:ℝ)+1) / 2 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    rw [show (2:ℝ)*(n+1)+1 = (2:ℝ)*n+1+2 by ring]
    have h := (log_step (2*(n:ℝ)+1) (by positivity)).1
    rw [show (2:ℝ)/(2*n+1+2) = 2 * (1/(2*n+1+2)) by ring] at h
    linarith
lemma P_step_aux (x u v:ℝ) (hx : 501 ≤ x) (hv : 3 ≤ v)
    (_hu : u ≤ v) (hstep : v-u ≤ 2/x) :
    P v / (x+2)^2 ≤ Q u / (2*x) - Q v / (2*(x+2)) := by
  let b:ℝ := 12.3 + 3*v
  have hxp : 0 < x := by linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hP : 2*b ≤ P v := by dsimp [b,P]; nlinarith
  have hQ : Q v = P v + b := by dsimp [b,P,Q]; ring
  have hsub : Q v - Q u ≤ (v-u)*b := by
    dsimp [b,Q]
    nlinarith [sq_nonneg (u-v)]
  have h2 : x*(v-u) ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hxp).1 hstep
  have h4 : (x+2)*(v-u) ≤ 4 := by
    have : v-u ≤ 1 := hstep.trans ((div_le_one hxp).2 (by linarith))
    nlinarith
  have h3 : (x+2)^2*(Q v - Q u) ≤ (x+2)*2*b + 4*P v := by
    calc
      _ ≤ (x+2)^2*((v-u)*b) := mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
      _ = (x+2)*b*(x*(v-u)) + 2*b*((x+2)*(v-u)) := by ring
      _ ≤ (x+2)*b*2 + 2*b*4 := add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ ≤ _ := by linarith
  rw [hQ] at h3 ⊢
  field_simp
  linarith only [h3]
lemma P_step (x:ℝ) (hx : 501 ≤ x) :
    P (Real.log (x+2)) / (x+2)^2 ≤
      Q (Real.log x) / (2*x) - Q (Real.log (x+2)) / (2*(x+2)) := by
  have xp : 0 < x := by linarith
  exact P_step_aux _ _ _ hx (log_lower (by linarith)) (Real.log_le_log xp (by linarith))
    (log_step x xp).2
lemma wt_bound (d:ℕ) : |wt d| ≤ 1 / (d:ℝ) := by
  rw [wt,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
lemma outer_tail (hd : OuterBound) :
    Summable term ∧ |Z - ∑ n ∈ range 251,term n| ≤ 0.154 := by
  let f:ℕ → ℝ := fun n => Q (Real.log (2*(n:ℝ)+501)) / (2*(2*n+501:ℝ))
  have hf : ∀ n,0 ≤ f n := by
    intro n
    have ln := log_lower (x := 2*(n:ℝ)+501) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have : 0 ≤ Real.log (2*(n:ℝ)+501) := by linarith
    dsimp [f,Q]
    positivity
  have h0 : f 0 ≤ 0.154 := by
    have h := log_lower (x := 501) le_rfl
    have hh := log501
    dsimp [f,Q]
    norm_num
    nlinarith
  have ht : ∀ n,|term (n+251)| ≤ f n - f (n+1) := by
    intro n
    let d := 2*(n+251)+1
    have hodd : Odd d := ⟨n+251,rfl⟩
    have h := hd d (by dsimp [d]; omega) hodd
    change |wt d * bracket d| ≤ _
    rw [abs_mul]
    refine (mul_le_mul (wt_bound d) h (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm,one_mul,← sq]
    have he : (d:ℝ) = 2*(n:ℝ)+501+2 := by dsimp [d]; push_cast; ring
    dsimp [f]
    push_cast
    rw [he,show 2*((n:ℝ)+1)+501 = 2*(n:ℝ)+501+2 by ring]
    exact P_step (2*(n:ℝ)+501) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr := remainder term 251 f hf ht
  exact ⟨hr.1,hr.2.trans h0⟩
lemma finite_error (hJ : KernelBound) (j0:ℕ → ℕ → ℝ) (hj : ApproxBound j0)
    (d:ℕ) (hd : 0 < d) (h501 : d ≤ 501) :
    |bracket d - finiteBracket j0 d| ≤ 0.04 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : |(∑ n ∈ range d,entry d n) -
      ∑ n ∈ range d,rho (d * (n+1)) * j0 (n+1) d| ≤ d * (0.01:ℝ) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun _ => (0.01:ℝ)) ?_).trans (by simp)
    intro n hn
    unfold entry
    rw [← mul_sub,abs_mul,abs_of_nonneg (rho_mem _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (rho_mem _).2).trans ?_
    simpa only [Nat.cast_add,Nat.cast_one] using hj (n+1) d (by omega) (mem_range.mp hn) h501
  have hs := (abs_sub_le _ (∑ n ∈ range d,entry d n) _).trans
    (add_le_add (h_tail hJ d hd).2 hh)
  unfold bracket finiteBracket
  rw [sub_sub_sub_comm,← sub_div]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos dp]
  refine (add_le_add (div_le_div_of_nonneg_right hs dp.le) (Ap_error d 501)).trans ?_
  push_cast
  field_simp
  linarith
lemma Z_bound (hJ : KernelBound) (hd : OuterBound) (j0:ℕ → ℕ → ℝ)
    (hj : ApproxBound j0) : |Z - finiteZ j0| ≤ 0.32 := by
  have he : |(∑ n ∈ range 251,term n) - finiteZ j0| ≤
      (∑ n ∈ range 251,1 / ((2:ℝ)*n+1)) * 0.04 := by
    unfold finiteZ
    rw [← sum_sub_distrib,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n hn
    have hn' := mem_range.mp hn
    unfold term
    rw [← mul_sub,abs_mul]
    have h := wt_bound (2*n+1)
    push_cast at h
    exact mul_le_mul h (finite_error hJ j0 hj (2*n+1) (by omega) (by omega))
      (abs_nonneg _) (by positivity)
  have hh := odd_harmonic 250
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*250+1 = 501 by norm_num] at hh
  refine (abs_sub_le _ (∑ n ∈ range 251,term n) _).trans ?_
  refine (add_le_add (outer_tail hd).2 he).trans ?_
  linarith [log501]
theorem Z_lt (hJ : KernelBound) (hd : OuterBound) (j0:ℕ → ℕ → ℝ)
    (hj : ApproxBound j0) (hfin : finiteZ j0 ≤ -(36 / 100:ℝ)) :
    Z ≤ -(4 / 100:ℝ) := by
  linarith [(abs_le.mp (Z_bound hJ hd j0 hj)).2]
theorem K_neg (hJ : KernelBound) (hd : OuterBound) (j0:ℕ → ℕ → ℝ)
    (hj : ApproxBound j0) (hfin : finiteZ j0 ≤ -(36 / 100:ℝ)) : K < 0 := by
  exact mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < 2 / Real.pi^2)
    ((Z_lt hJ hd j0 hj hfin).trans_lt (by norm_num))
end
end SJ
namespace SJ
open Finset Filter
open scoped Topology
noncomputable section
def sampleJ (u:ℝ) (n:ℕ) := J (((n:ℝ)+1)/u)
def E (u:ℝ) := (∑' n,sampleJ u n) / u - 1
def LargeEBound : Prop :=
  ∀ u:ℝ,1 ≤ u → |E u| ≤ 6 * (1.1 + Real.log u) / u
lemma sampleJ_bound (hJ : KernelBound) {u:ℝ} (hu : 0 < u) (n:ℕ) :
    |sampleJ u n| ≤ 0.08*u^4 * (1 / ((n:ℝ)+1)^4) := by
  unfold sampleJ
  refine (hJ _ (by positivity)).trans ?_
  rw [div_pow,div_div_eq_mul_div]
  exact le_of_eq (by ring)
lemma sampleJ_tail (hJ : KernelBound) {u:ℝ} (hu : 0 < u) :
    Summable (sampleJ u) ∧
    |(∑' n,sampleJ u n) - ∑ n ∈ range 2,sampleJ u n| ≤ 0.08*u^4 * (1/24) := by
  let f := fun n:ℕ => 0.08*u^4 * (1 / (3*((n:ℝ)+2)^3))
  have h0 : f 0 = 0.08*u^4 * (1/24) := by norm_num [f]
  rw [← h0]
  refine remainder _ 2 f (fun n => by dsimp [f]; positivity) ?_
  intro n
  refine (sampleJ_bound hJ hu _).trans ?_
  dsimp [f]
  push_cast
  rw [show (n:ℝ)+1+2 = (n:ℝ)+2+1 by ring,← mul_sub]
  exact mul_le_mul_of_nonneg_left (quartic_step _ (by positivity)) (by positivity)
lemma smallE (hJ : KernelBound) {u:ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    |E u| ≤ 1.1 := by
  have h0 := sampleJ_bound hJ hu 0
  have h1 := sampleJ_bound hJ hu 1
  have h2 := (sampleJ_tail hJ hu).2
  rw [sum_range_succ,sum_range_one] at h2
  norm_num at h0 h1
  have h : |∑' n,sampleJ u n| ≤ 0.1 * u := by
    have hh := (abs_le.mp h2)
    have h3 : u^4 ≤ u := pow_le_of_le_one hu.le hu' (by decide)
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h0,abs_le.mp h1])
  have hd := (div_le_iff₀ hu).mpr h
  unfold E
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos hu,abs_one]
  linarith
def rad (i:ℕ):ℝ := 2*(i:ℝ)+1
lemma rad_pos (i:ℕ) : 0 < rad i := by unfold rad; positivity
lemma rad_succ (i:ℕ) : rad (i+1) = rad i + 2 := by unfold rad; push_cast; ring
lemma rad_mono : Monotone rad := by
  apply monotone_nat_of_le_succ
  intro n
  rw [rad_succ]
  linarith
def eb (d:ℝ) (i:ℕ):ℝ := |E (d / rad i)| / rad i^2
lemma odd_log_sum {d:ℝ} (k:ℕ) (hk : rad k ≤ d) :
    (∑ i ∈ range (k+1),(Real.log d - Real.log (rad i)) / rad i)
      ≤ Real.log d + ((Real.log d)^2 - (Real.log d - Real.log (rad k))^2)/4 := by
  induction k with
  | zero => simp [rad]
  | succ k ih =>
    have h := Real.log_le_log (rad_pos _) hk
    have hl : 2 / rad (k+1) ≤ Real.log (rad (k+1)) - Real.log (rad k) := by
      rw [rad_succ]
      exact (log_step _ (rad_pos k)).1
    have hm := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)
    rw [sum_range_succ]
    specialize ih ((rad_mono (Nat.le_succ k)).trans hk)
    rw [div_mul_eq_mul_div,mul_div_assoc] at hm
    nlinarith [sq_nonneg (Real.log (rad (k+1)) - Real.log (rad k))]
lemma eb_small_index (hE : LargeEBound) {d:ℝ} (i:ℕ) (hi : rad i ≤ d) :
    eb d i ≤ 6/d * (1.1 * (1 / rad i) + (Real.log d - Real.log (rad i)) / rad i) := by
  have rp := rad_pos i
  have dp := lt_of_lt_of_le rp hi
  have he := hE _ ((one_le_div rp).mpr hi)
  rw [Real.log_div dp.ne' rp.ne'] at he
  unfold eb
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  exact le_of_eq (by field_simp)
lemma eb_head (hE : LargeEBound) (k:ℕ) :
    (∑ i ∈ range (k+1),eb (rad k) i)
      ≤ (P (Real.log (rad k)) - 0.55) / rad k := by
  have rp := rad_pos k
  have hl := odd_log_sum k le_rfl
  have hh : (∑ i ∈ range (k+1),1 / rad i) ≤ 1 + Real.log (rad k)/2 :=
    odd_harmonic k
  refine (sum_le_sum (fun i hi =>
    eb_small_index hE i (rad_mono (Nat.le_of_lt_succ (mem_range.mp hi))))).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ rp.le
  unfold P
  linarith
lemma eb_all (hJ : KernelBound) (hE : LargeEBound) (k:ℕ) :
    Summable (eb (rad k)) ∧ ∑' i,eb (rad k) i ≤ P (Real.log (rad k)) / rad k := by
  let f := fun n:ℕ => 1.1 / (2 * rad (n+k))
  have hf : ∀ n,0 ≤ f n := fun n => by
    have := rad_pos (n+k)
    dsimp [f]
    positivity
  have h : ∀ n,|eb (rad k) (n+(k+1))| ≤ f n - f (n+1) := by
    intro n
    have hr := rad_pos (n+(k+1))
    have hk := rad_pos k
    have hs := smallE hJ (show 0 < rad k / rad (n+(k+1)) by positivity)
      ((div_le_one hr).2 (rad_mono (by omega)))
    unfold eb
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
    dsimp [f]
    rw [show n+1+k = n+(k+1) by omega,← Nat.add_assoc,rad_succ]
    have := rad_pos (n+k)
    field_simp
    linarith
  have ht := remainder (eb (rad k)) (k+1) f hf h
  have hh := eb_head hE k
  have h0 : f 0 = 0.55 / rad k := by dsimp [f]; rw [zero_add]; ring
  refine ⟨ht.1,?_⟩
  rw [h0] at ht
  have hb := (abs_le.mp ht.2).2
  rw [sub_div] at hh
  linarith
end
end SJ
namespace SJ
open Finset Filter
open scoped Topology
noncomputable section
def primes (d N:ℕ) := (range (N+1)).filter (fun p => p.Prime ∧ ¬p ∣ 2*d)
def dens (d N m:ℕ):ℝ := rho d * ∏ p ∈ (primes d N).filter (fun p => p ∣ m),
  (p:ℝ)/((p:ℝ)+1)
def prodN (t : Finset ℕ):ℕ := ∏ p ∈ t,p
def W (t : Finset ℕ):ℝ := ∏ p ∈ t,-(1/((p:ℝ)+1))
lemma primes_mem {d N p:ℕ} (hp : p ∈ primes d N) :
    p.Prime ∧ 2 < p ∧ ¬p ∣ d := by
  obtain ⟨_,h,h'⟩ := mem_filter.mp hp
  rw [h.dvd_mul,not_or] at h'
  have := h.two_le
  have hn : p ≠ 2 := fun e => h'.1 (e ▸ dvd_refl _)
  exact ⟨h,by omega,h'.2⟩
lemma prodN_prime {d N:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset) :
    ∀ p ∈ t,p.Prime := fun _ hp => (primes_mem (mem_powerset.mp ht hp)).1
lemma prodN_pf {d N:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset) :
    (prodN t).primeFactors = t := Nat.primeFactors_prod (prodN_prime ht)
lemma prodN_odd {d N:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset) :
    Odd (prodN t) := by
  apply Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one
  intro p hp
  obtain ⟨hp',h,_⟩ := primes_mem (mem_powerset.mp ht hp)
  exact hp'.odd_iff.mpr h
lemma prodN_pos {d N:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset) :
    0 < prodN t := by
  obtain ⟨k,hk⟩ := prodN_odd ht
  omega
lemma prodN_dvd {d N m:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset)
    (hm : m ≠ 0) : (∀ p ∈ t,p ∣ m) ↔ prodN t ∣ m := by
  have h := Nat.prod_primeFactors_dvd_iff (n := prodN t) hm
  rw [prodN_pf ht] at h
  rw [show prodN t = ∏ p ∈ t,p by rfl,h]
  exact ⟨fun hh p hp => Nat.mem_primeFactors.mpr ⟨prodN_prime ht p hp,hh p hp,hm⟩,
    fun hs _ hp => Nat.dvd_of_mem_primeFactors (hs hp)⟩
lemma W_bound {d N:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset) :
    |W t| ≤ 1 / (prodN t:ℝ) := by
  rw [W,abs_prod,prodN,Nat.cast_prod]
  have h : (1:ℝ) / (∏ p ∈ t,(p:ℝ)) = ∏ p ∈ t,(1:ℝ)/p := by
    rw [prod_div_distrib,prod_const_one]
  rw [h]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have pp : (0:ℝ) < p := by exact_mod_cast (prodN_prime ht p hp).pos
  rw [abs_neg,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le pp (by linarith)
lemma dens_mem (d N m:ℕ) : 0 ≤ dens d N m ∧ dens d N m ≤ 1 := by
  unfold dens
  constructor
  · exact mul_nonneg (rho_mem _).1 (prod_nonneg (fun _ _ => by positivity))
  · apply mul_le_one₀ (rho_mem _).2 (prod_nonneg (fun _ _ => by positivity))
    apply prod_le_one (fun _ _ => by positivity)
    intro p _
    exact (div_le_one (by positivity)).mpr (by linarith)
lemma dens_eq {d N m:ℕ} (hd : d ≠ 0) (hm : m ≠ 0) (hmN : m ≤ N) :
    dens d N m = rho (d*m) := by
  let s := d.primeFactors.filter (fun p => 2 < p)
  let t := (primes d N).filter (fun p => p ∣ m)
  have hst : Disjoint s t := by
    apply disjoint_left.mpr
    intro p hp hpt
    exact (primes_mem (mem_filter.mp hpt).1).2.2
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have h : (d*m).primeFactors.filter (fun p => 2 < p) = s ∪ t := by
    ext p
    rw [mem_filter,Nat.primeFactors_mul hd hm,mem_union,mem_union]
    constructor
    · rintro ⟨hp | hp,h2⟩
      · exact Or.inl (mem_filter.mpr ⟨hp,h2⟩)
      · by_cases hpd : p ∣ d
        · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp,hpd,hd⟩,h2⟩)
        · have hpp := Nat.prime_of_mem_primeFactors hp
          have hpn := (Nat.le_of_mem_primeFactors hp).trans hmN
          have hnd : ¬p ∣ 2*d := by
            rw [hpp.dvd_mul,not_or]
            exact ⟨fun hu => not_lt_of_ge (Nat.le_of_dvd (by decide) hu) h2,hpd⟩
          exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_range.mpr (by omega),hpp,hnd⟩,Nat.dvd_of_mem_primeFactors hp⟩)
    · rintro (hp | hp)
      · exact ⟨Or.inl (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
      · obtain ⟨hpt,hdiv⟩ := mem_filter.mp hp
        have hpp := primes_mem hpt
        exact ⟨Or.inr (Nat.mem_primeFactors.mpr ⟨hpp.1,hdiv,hm⟩),hpp.2.1⟩
  unfold rho
  rw [h,prod_union hst]
  rfl
lemma dens_expand (d N m:ℕ) (hm : m ≠ 0) :
    dens d N m = rho d * ∑ t ∈ (primes d N).powerset,if prodN t ∣ m then W t else 0 := by
  unfold dens
  congr 1
  rw [prod_filter]
  let f := fun p:ℕ => if p ∣ m then -(1/((p:ℝ)+1)) else (0:ℝ)
  calc
    _ = ∏ p ∈ primes d N,(1 + f p) := by
      apply prod_congr rfl
      intro p _
      dsimp [f]
      split
      · field_simp
        ring
      · ring
    _ = _ := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro t ht
      dsimp [f]
      simp only [prod_ite_zero,prodN_dvd ht hm,W]
lemma Ap_expand (d N:ℕ) :
    Ap d N = rho d * ∑ t ∈ (primes d N).powerset,W t / (prodN t:ℝ) := by
  unfold Ap
  congr 1
  calc
    _ = ∏ p ∈ primes d N,(1 + (-(1/((p:ℝ)+1)) / p)) := by
      rw [primes,prod_filter]
      apply prod_congr rfl
      intro p _
      unfold factor
      split
      · rw [neg_div,div_div,mul_comm ((p:ℝ)+1)]
        ring
      · rfl
    _ = _ := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro t _
      rw [prod_div_distrib,prodN,Nat.cast_prod]
      rfl
def selected (r:ℕ) (x:ℝ) (i:ℕ) := if r ∣ i+1 then sampleJ x i else 0
lemma selected_summable (hJ : KernelBound) (r:ℕ) {x:ℝ} (hx : 0 < x) :
    Summable (selected r x) := by
  apply (sampleJ_tail hJ hx).1.norm.of_norm_bounded
  intro i
  unfold selected
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _
lemma selected_sum (r:ℕ) (hr : 0 < r) (x:ℝ) :
    (∑' n,selected r x n) = ∑' i,sampleJ (x / r) i := by
  let f := fun i:ℕ => r * (i+1) - 1
  have hf (i) : f i + 1 = r * (i+1) := by
    dsimp [f]
    have : 0 < r*(i+1) := by positivity
    omega
  have hi : Function.Injective f := by
    intro i j hij
    have he : r*(i+1) = r*(j+1) := by rw [← hf,← hf,hij]
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hr he)
  have hs : Function.support (selected r x) ⊆ Set.range f := by
    intro i hi'
    have hdiv : r ∣ i+1 := by
      by_contra h
      exact hi' (if_neg h)
    obtain ⟨j,hj⟩ := hdiv
    cases j with
    | zero => simp at hj
    | succ j =>
      have hh := hf j
      exact ⟨j,by omega⟩
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro i
  rw [selected,hf,if_pos (dvd_mul_right _ _)]
  unfold sampleJ
  congr 1
  have hh := congrArg (fun n:ℕ => (n:ℝ)) (hf i)
  push_cast at hh
  rw [hh,div_div_eq_mul_div,mul_comm]
def densEntry (d N i:ℕ):ℝ := dens d N (i+1) * sampleJ d i
def approxBracket (d N:ℕ):ℝ := (∑' i,densEntry d N i) / d - Ap d N
lemma approx_tendsto (hJ : KernelBound) {d:ℕ} (hd : 0 < d) :
    Tendsto (approxBracket d) atTop (𝓝 (bracket d)) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : Tendsto (fun N => ∑' i,densEntry d N i) atTop (𝓝 (∑' i,entry d i)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := densEntry d) (g := entry d) (sampleJ_tail hJ dp).1.norm ?_ ?_
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (i+1)] with N hN
      rw [densEntry,dens_eq hd.ne' (Nat.succ_ne_zero i) hN]
      rfl
    · apply Eventually.of_forall
      intro N i
      rw [densEntry,norm_mul,Real.norm_eq_abs,abs_of_nonneg (dens_mem _ _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (dens_mem _ _ _).2
  exact (hh.div_const d).sub (Ap_tendsto d)
lemma approx_expand (hJ : KernelBound) {d:ℕ} (hd : 0 < d) (N:ℕ) :
    approxBracket d N = rho d * ∑ t ∈ (primes d N).powerset,
      W t / (prodN t:ℝ) * E ((d:ℝ) / prodN t) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let f := fun t : Finset ℕ => fun i => W t * selected (prodN t) d i
  have hh (i:ℕ) : densEntry d N i = rho d * ∑ t ∈ (primes d N).powerset,f t i := by
    rw [densEntry,dens_expand _ _ _ (Nat.succ_ne_zero i),mul_assoc,sum_mul]
    congr 1
    apply sum_congr rfl
    intro t _
    dsimp [f,selected]
    split <;> simp
  have hs : ∀ t ∈ (primes d N).powerset,Summable (f t) :=
    fun t _ => (selected_summable hJ (prodN t) dp).mul_left _
  unfold approxBracket
  simp_rw [hh]
  rw [tsum_mul_left,Summable.tsum_finsetSum hs,Ap_expand,mul_div_assoc,← mul_sub,
    div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  dsimp [f]
  rw [tsum_mul_left,selected_sum _ (prodN_pos ht)]
  have rp : (0:ℝ) < prodN t := by exact_mod_cast prodN_pos ht
  unfold E
  field_simp
def idx (t : Finset ℕ):ℕ := prodN t / 2
lemma idx_eq {d N:ℕ} {t : Finset ℕ} (ht : t ∈ (primes d N).powerset) :
    2*idx t + 1 = prodN t := by
  obtain ⟨k,hk⟩ := prodN_odd ht
  unfold idx
  omega
lemma idx_inj (d N:ℕ) :
    Set.InjOn idx ((primes d N).powerset : Set (Finset ℕ)) := by
  intro s hs t ht he
  have h : prodN s = prodN t := by rw [← idx_eq hs,← idx_eq ht,he]
  exact (prodN_pf hs).symm.trans ((congrArg Nat.primeFactors h).trans (prodN_pf ht))
lemma approx_bound (hJ : KernelBound) (hE : LargeEBound) (d N:ℕ) (hodd : Odd d) :
    |approxBracket d N| ≤ P (Real.log d) / d := by
  obtain ⟨k,hk⟩ := hodd
  have hd : 0 < d := by omega
  have he : rad k = (d:ℝ) := by unfold rad; exact_mod_cast hk.symm
  have ht := eb_all hJ hE k
  rw [he] at ht
  rw [approx_expand hJ hd,abs_mul,abs_of_nonneg (rho_mem _).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (rho_mem _).2).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hl := ht.1.sum_le_tsum ((primes d N).powerset.image idx)
    (fun i _ => show 0 ≤ eb d i by unfold eb; positivity)
  rw [sum_image (idx_inj d N)] at hl
  refine le_trans ?_ (hl.trans ht.2)
  apply sum_le_sum
  intro t hit
  have hr : rad (idx t) = (prodN t:ℝ) := by unfold rad; exact_mod_cast idx_eq hit
  have rp : (0:ℝ) < prodN t := by exact_mod_cast prodN_pos hit
  rw [eb,hr,abs_mul,abs_div,abs_of_pos rp]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (W_bound hit) rp.le)
    (abs_nonneg _)).trans ?_
  exact le_of_eq (by ring)
theorem outer_from_E (hJ : KernelBound) (hE : LargeEBound) : OuterBound := by
  intro d hd hodd
  exact le_of_tendsto' (approx_tendsto hJ (show 0 < d by omega)).abs
    (fun N => approx_bound hJ hE d N hodd)
theorem K_neg_of_E (hJ : KernelBound) (hE : LargeEBound) (j0:ℕ → ℕ → ℝ)
    (hj : ApproxBound j0) (hfin : finiteZ j0 ≤ -(36 / 100:ℝ)) : K < 0 :=
  K_neg hJ (outer_from_E hJ hE) j0 hj hfin
end
end SJ
namespace SJ
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
def V (t:ℝ) := if t ≤ 1 then 0.5 - 6*Real.log t else 0.5 / t^2
def UnitMass : Prop :=
  Tendsto (fun T:ℝ => ∫ t in (0:ℝ)..T,J t) atTop (𝓝 1)
def VariationBound : Prop :=
  ∀ x y:ℝ,0 < x → x ≤ y → |J y - J x| ≤ V x - V y
lemma V_nonneg {t:ℝ} (ht : 0 < t) : 0 ≤ V t := by
  unfold V
  split
  · rename_i h
    linarith [Real.log_nonpos ht.le h]
  · positivity
lemma integrable_J (hm : UnitMass) {x y:ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable J volume x y := by
  obtain ⟨T,hT,hp⟩ := ((eventually_ge_atTop y).and (hm.eventually (lt_mem_nhds zero_lt_one))).exists
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero hp.ne'
  apply hi.mono_set
  rw [Set.uIcc_of_le hxy,Set.uIcc_of_le (hx.trans (hxy.trans hT))]
  exact Set.Icc_subset_Icc hx hT
lemma cell (hm : UnitMass) {x y:ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (g:ℝ → ℝ) (hg : IntervalIntegrable g volume x y)
    (hb : ∀ t ∈ Set.Ioo x y,|J y - J t| ≤ g t) :
    |(y-x) * J y - ∫ t in x..y,J t| ≤ ∫ t in x..y,g t := by
  have hi := integrable_J hm hx hxy
  have hc : IntervalIntegrable (fun _ => J y) volume x y := intervalIntegrable_const
  have h : (y-x)*J y - (∫ t in x..y,J t) = ∫ t in x..y,J y - J t := by
    rw [intervalIntegral.integral_sub hc hi,intervalIntegral.integral_const,smul_eq_mul]
  rw [h]
  exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hxy (hc.sub hi).abs hg hb)
lemma first_cell (hm : UnitMass) (hv : VariationBound)
    {y:ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    |y*J y - ∫ t in (0:ℝ)..y,J t| ≤ 6*y := by
  let g := fun t => 6 * (Real.log y - Real.log t)
  have hg : IntervalIntegrable g volume 0 y :=
    (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').const_mul _
  have ha : ∀ t ∈ Set.Ioo (0:ℝ) y,|J y - J t| ≤ g t := by
    intro t ht
    refine (hv _ _ ht.1 ht.2.le).trans ?_
    dsimp [g,V]
    rw [if_pos (ht.2.le.trans hy1),if_pos hy1]
    exact le_of_eq (by ring)
  have hr := cell hm le_rfl hy.le g hg ha
  rw [sub_zero] at hr
  refine hr.trans ?_
  unfold g
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,smul_eq_mul,integral_log_from_zero]
  exact le_of_eq (by ring)
lemma later_cell (hm : UnitMass) (hv : VariationBound)
    {x y:ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |(y-x)*J y - ∫ t in x..y,J t| ≤ (y-x)*(V x - V y) := by
  refine (cell hm hx.le hxy (fun _ => V x - V y) intervalIntegrable_const ?_).trans ?_
  · intro t ht
    have h := hv _ _ hx ht.1.le
    refine (hv _ _ (hx.trans ht.1) ht.2.le).trans ?_
    linarith [abs_nonneg (J t - J x)]
  · rw [intervalIntegral.integral_const,smul_eq_mul]
lemma riemann_sum (hm : UnitMass) (hv : VariationBound)
    {u:ℝ} (hu : 1 ≤ u) (N:ℕ) :
    |(∑ i ∈ range (N+1),sampleJ u i) / u - ∫ t in (0:ℝ)..((N:ℝ)+1)/u,J t|
      ≤ 6/u + (V (1/u) - V (((N:ℝ)+1)/u))/u := by
  have up : 0 < u := lt_of_lt_of_le zero_lt_one hu
  induction N with
  | zero =>
    rw [sum_range_one,sampleJ,Nat.cast_zero,zero_add,sub_self,zero_div,add_zero]
    have hr := first_cell hm hv (show 0 < 1/u by positivity) ((div_le_one up).mpr hu)
    rwa [div_mul_eq_mul_div,one_mul,mul_one_div] at hr
  | succ n ih =>
    let x:ℝ := ((n:ℝ)+1)/u
    let y:ℝ := ((n:ℝ)+1+1)/u
    have hx : 0 < x := by dsimp [x]; positivity
    have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) up.le
    have hyx : y-x = 1/u := by dsimp [x,y]; ring
    have hstep := later_cell hm hv hx hxy
    rw [hyx,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,one_mul] at hstep
    rw [sum_range_succ,add_div,sampleJ,Nat.cast_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (integrable_J hm le_rfl hx.le) (integrable_J hm hx.le hxy),add_sub_add_comm]
    apply (abs_add_le _ _).trans
    refine (add_le_add ih hstep).trans ?_
    dsimp [x,y]
    exact le_of_eq (by ring)
theorem largeE (hJ : KernelBound) (hm : UnitMass) (hv : VariationBound) : LargeEBound := by
  intro u hu
  have up : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have ht : Tendsto (fun N:ℕ => ((N:ℝ)+1)/u) atTop atTop := by
    apply Tendsto.atTop_div_const up
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hh := (((sampleJ_tail hJ up).1.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).div_const u).sub (hm.comp ht)
  unfold E
  refine le_of_tendsto' hh.abs (fun N => ?_)
  refine (riemann_sum hm hv hu N).trans ?_
  rw [V,if_pos ((div_le_one up).mpr hu),one_div,Real.log_inv,← add_div]
  apply div_le_div_of_nonneg_right _ up.le
  linarith [V_nonneg (show 0 < ((N:ℝ)+1)/u by positivity)]
theorem K_neg_of_integrals (hJ : KernelBound) (hm : UnitMass) (hv : VariationBound)
    (j0:ℕ → ℕ → ℝ) (hj : ApproxBound j0) (hfin : finiteZ j0 ≤ -(36 / 100:ℝ)) : K < 0 :=
  K_neg_of_E hJ (largeE hJ hm hv) j0 hj hfin
end
end SJ
namespace KJ
open Filter Set
open scoped Topology
noncomputable section
def f (a x:ℝ):ℝ := Real.cos (a * x) + Real.sin (a * x)
def g (a x:ℝ):ℝ := Real.sin (a * x) - Real.cos (a * x)
def H (x:ℝ):ℝ := (1 - 1 / Real.sqrt x) / x
def B (x:ℝ):ℝ := (3 / (2 * Real.sqrt x) - 1) / x ^ 2
def D (x:ℝ):ℝ := (8 * Real.sqrt x - 15) / (4 * Real.sqrt x * x ^ 3)
def q:ℝ := (15 / 8:ℝ) ^ 2
def Jint (a T:ℝ):ℝ := ∫ x in (1:ℝ)..T,H x * f a x
def boundary (a x:ℝ):ℝ := a * H x * g a x + B x * f a x
def G (a s x:ℝ):ℝ := s * (a ^ 2 * Jint a x - boundary a x) - 1.5 * B x
theorem deriv_f (a x:ℝ) : HasDerivAt (f a) (-a * g a x) x := by
  have h := hasDerivAt_const_mul (x := x) a
  exact (h.cos.fun_add h.sin).congr_deriv (by unfold g; ring)
theorem deriv_g (a x:ℝ) : HasDerivAt (g a) (a * f a x) x := by
  have h := hasDerivAt_const_mul (x := x) a
  exact (h.sin.fun_sub h.cos).congr_deriv (by unfold f; ring)
theorem abs_f (a x:ℝ) : |f a x| ≤ 1.5 := by
  unfold f
  have h := Real.sin_sq_add_cos_sq (a * x)
  have h2 := sq_nonneg (Real.cos (a * x) - Real.sin (a * x))
  exact abs_le_of_sq_le_sq (by nlinarith only [h,h2]) (by norm_num)
theorem abs_g (a x:ℝ) : |g a x| ≤ 1.5 := by
  unfold g
  have h := Real.sin_sq_add_cos_sq (a * x)
  have h2 := sq_nonneg (Real.cos (a * x) + Real.sin (a * x))
  exact abs_le_of_sq_le_sq (by nlinarith only [h,h2]) (by norm_num)
theorem abs_sf {s:ℝ} (hs : |s| ≤ 1) (a x:ℝ) : |s * f a x| ≤ 1.5 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_f a x)
theorem deriv_H {x:ℝ} (hx : 0 < x) : HasDerivAt H (B x) x := by
  have hy := Real.sqrt_pos.mpr hx
  have h := ((hasDerivAt_const x (1:ℝ)).fun_div (Real.hasDerivAt_sqrt hx.ne') hy.ne').const_sub 1
  refine (h.fun_div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  unfold B
  rw [← Real.sq_sqrt hx.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg x)]
  field_simp
  ring
theorem deriv_B {x:ℝ} (hx : 0 < x) : HasDerivAt B (D x) x := by
  have hy := Real.sqrt_pos.mpr hx
  have h := ((hasDerivAt_const x (3:ℝ)).fun_div ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
    (by positivity)).sub_const 1
  refine (h.fun_div ((hasDerivAt_id' x).fun_pow 2) (by positivity)).congr_deriv ?_
  unfold D
  rw [← Real.sq_sqrt hx.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg x)]
  field_simp
  ring
theorem deriv_Jint (a:ℝ) {x:ℝ} (hx : 1 ≤ x) :
    HasDerivAt (Jint a) (H x * f a x) x := by
  have h0 : 0 < x := zero_lt_one.trans_le hx
  have hc : ContinuousOn (fun y => H y * f a y) (Ioi 0) := by
    intro y hy
    exact ((deriv_H hy).continuousAt.mul (deriv_f a y).continuousAt).continuousWithinAt
  have hsub : uIcc 1 x ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hx]
    exact fun y hy => zero_lt_one.trans_le hy.1
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono hsub).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x h0) (hc.continuousAt (Ioi_mem_nhds h0))
theorem deriv_G (a s:ℝ) {x:ℝ} (hx : 1 ≤ x) :
    HasDerivAt (G a s) (-(s * f a x + 1.5) * D x) x := by
  have h0 : 0 < x := zero_lt_one.trans_le hx
  have h₁ := ((deriv_H h0).const_mul a).fun_mul (deriv_g a x)
  have h₂ := (deriv_B h0).fun_mul (deriv_f a x)
  have h₃ := (((deriv_Jint a hx).const_mul (a ^ 2)).fun_sub (h₁.fun_add h₂)).const_mul s
  exact (h₃.fun_sub ((deriv_B h0).const_mul 1.5)).congr_deriv (by ring)
theorem one_le_q : 1 ≤ q := by norm_num [q]
theorem sqrt_q : Real.sqrt q = 15 / 8 := Real.sqrt_sq (by norm_num)
theorem D_left {x:ℝ} (hx : 1 ≤ x) (hxq : x ≤ q) : D x ≤ 0 := by
  have h := Real.sqrt_le_sqrt hxq
  rw [sqrt_q] at h
  have h0 := zero_lt_one.trans_le hx
  unfold D
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
theorem D_right {x:ℝ} (hx : q ≤ x) : 0 ≤ D x := by
  have h := Real.sqrt_le_sqrt hx
  rw [sqrt_q] at h
  have h0 := zero_lt_one.trans_le (one_le_q.trans hx)
  unfold D
  exact div_nonneg (by linarith) (by positivity)
theorem B_right {x:ℝ} (hx : q ≤ x) : B x ≤ 0 := by
  have h := Real.sqrt_le_sqrt hx
  rw [sqrt_q] at h
  have h0 : 0 < Real.sqrt x := by linarith
  unfold B
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_one (by positivity)).mpr (by linarith))) (sq_nonneg _)
theorem B_q : -(1 / 60:ℝ) ≤ B q := by
  unfold B
  rw [sqrt_q]
  norm_num [q]
theorem G_inc (a:ℝ) {s:ℝ} (hs : |s| ≤ 1) : MonotoneOn (G a s) (Icc 1 q) := by
  have hd : ∀ x ∈ Icc 1 q,HasDerivAt (G a s) (-(s * f a x + 1.5) * D x) x :=
    fun _ hx => deriv_G a s hx.1
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (f' := fun x => -(s * f a x + 1.5) * D x)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  obtain ⟨h1,h2⟩ := interior_subset hx
  exact mul_nonneg_of_nonpos_of_nonpos
    (by linarith [(abs_le.mp (abs_sf hs a x)).1]) (D_left h1 h2)
theorem G_dec (a:ℝ) {s:ℝ} (hs : |s| ≤ 1) : AntitoneOn (G a s) (Ici q) := by
  have hd : ∀ x ∈ Ici q,HasDerivAt (G a s) (-(s * f a x + 1.5) * D x) x :=
    fun _ hx => deriv_G a s (one_le_q.trans hx)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (f' := fun x => -(s * f a x + 1.5) * D x)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  exact mul_nonpos_of_nonpos_of_nonneg
    (by linarith [(abs_le.mp (abs_sf hs a x)).1]) (D_right (interior_subset hx))
theorem G_one (a:ℝ) {s:ℝ} (hs : |s| ≤ 1) : -1.5 ≤ G a s 1 := by
  have h : G a s 1 = -(s * f a 1) / 2 - 0.75 := by
    simp only [G,boundary,Jint,intervalIntegral.integral_same,H,B,Real.sqrt_one]
    ring
  rw [h]
  linarith [(abs_le.mp (abs_sf hs a 1)).2]
theorem G_pair (a s x:ℝ) : G a s x + G a (-s) x = -3 * B x := by
  unfold G
  ring
theorem G_upper (a:ℝ) {s x:ℝ} (hs : |s| ≤ 1) (hx : q ≤ x) :
    G a s x ≤ 1.55 := by
  have hs' : |-s| ≤ 1 := by simpa using hs
  have hneg : -1.5 ≤ G a (-s) q := (G_one a hs').trans <|
    G_inc a hs' ⟨le_rfl,one_le_q⟩ ⟨one_le_q,le_rfl⟩ one_le_q
  have hdec : G a s x ≤ G a s q := G_dec a hs Set.self_mem_Ici hx hx
  linarith [G_pair a s q,B_q]
theorem G_bound (a:ℝ) {x:ℝ} (hx : q ≤ x) : |G a 1 x| ≤ 1.55 := by
  rw [abs_le]
  refine ⟨?_,G_upper a (by norm_num) hx⟩
  linarith [G_pair a 1 x,G_upper a (show |-(1:ℝ)| ≤ 1 by norm_num) hx,B_right hx]
theorem G_lim (a:ℝ) : ∃ L:ℝ,|L| ≤ 1.55 ∧ Tendsto (G a 1) atTop (𝓝 L) := by
  let c := fun x:ℝ => G a 1 (max q x)
  have hc : Antitone c := by
    intro x y hxy
    exact G_dec a (s := 1) (by norm_num) (le_max_left q x) (le_max_left q y) (max_le_max le_rfl hxy)
  have hb : BddBelow (range c) := by
    refine ⟨-1.55,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_le.mp (G_bound a (le_max_left q x))).1
  have h := tendsto_atTop_ciInf hc hb
  refine ⟨_,le_of_tendsto' h.abs (fun x => G_bound a (le_max_left q x)),h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop q] with x hx
  exact congrArg (G a 1) (max_eq_right hx)
theorem H_lim : Tendsto H atTop (𝓝 0) := by
  have h : Tendsto (fun x:ℝ => 1 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  exact ((tendsto_const_nhds (x := (1:ℝ))).sub h).div_atTop tendsto_id
theorem B_lim : Tendsto B atTop (𝓝 0) := by
  have h : Tendsto (fun x:ℝ => 3 / (2 * Real.sqrt x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop two_pos)
  exact (h.sub (tendsto_const_nhds (x := (1:ℝ)))).div_atTop (tendsto_pow_atTop two_ne_zero)
theorem mul_lim {u v:ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hv : ∀ x,|v x| ≤ 1.5) :
    Tendsto (fun x => u x * v x) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x => |u x| * 1.5)
  · intro x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)
  · simpa only [abs_zero,zero_mul] using hu.abs.mul_const (1.5:ℝ)
theorem boundary_lim (a:ℝ) : Tendsto (boundary a) atTop (𝓝 0) := by
  have h : Tendsto (fun x => a * H x) atTop (𝓝 0) := by
    simpa only [mul_zero] using H_lim.const_mul a
  unfold boundary
  simpa only [zero_add] using (mul_lim h (abs_g a)).add (mul_lim B_lim (abs_f a))
theorem Jint_lim {a:ℝ} (ha : 0 < a) :
    ∃ L:ℝ,|L| ≤ 1.55 ∧ Tendsto (Jint a) atTop (𝓝 (L / a ^ 2)) := by
  obtain ⟨L,hL,h⟩ := G_lim a
  refine ⟨L,hL,?_⟩
  have h₁ := ((h.add (boundary_lim a)).add (B_lim.const_mul (1.5:ℝ))).div_const (a ^ 2)
  rw [add_zero,mul_zero,add_zero] at h₁
  refine h₁.congr' (Eventually.of_forall fun x => ?_)
  dsimp only [G]
  field_simp
  ring
theorem kernel_bound : SJ.KernelBound := by
  intro t ht
  have ha : 0 < 2 * Real.pi * t ^ 2 := by positivity
  obtain ⟨L,hL,h⟩ := Jint_lim ha
  have he : SJ.J t = 2 * (L / (2 * Real.pi * t ^ 2) ^ 2) := by
    rw [← h.limUnder_eq]
    unfold SJ.J Jint H f
    simp only [div_mul_eq_mul_div]
  rw [he,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity : 0 < (2 * Real.pi * t ^ 2) ^ 2)]
  calc
    _ ≤ 2 * (1.55 / (2 * Real.pi * t ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL (sq_nonneg _)) (by norm_num)
    _ ≤ _ := by
      have hp := Real.pi_gt_d2
      have hpi := Real.pi_pos
      field_simp
      nlinarith
end
end KJ
namespace KJ
open Filter
open scoped Topology
noncomputable section
def fres (t:ℝ) := ∫ v in (0:ℝ)..t,f (2*Real.pi) (v^2)
def Fresnel : Prop := Tendsto fres atTop (𝓝 (1/2))
def damp (s x:ℝ) := Real.exp (-s * x^2) * f (2*Real.pi) (x^2)
def mass (s:ℝ) := ∫ x in Set.Ioi (0:ℝ),damp s x
end
end KJ
namespace KJ
open Set
noncomputable section
def tailI (t R:ℝ):ℝ := ∫ v in t ^ 2..R,f (2 * Real.pi) v / (v * Real.sqrt v)
theorem tail_integrand_cont :
    ContinuousOn (fun v => f (2 * Real.pi) v / (v * Real.sqrt v)) (Ioi (0:ℝ)) := by
  intro x hx
  have h0 : 0 < x := hx
  exact ((deriv_f (2 * Real.pi) x).continuousAt.div
    (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
    (by change x * Real.sqrt x ≠ 0; positivity)).continuousWithinAt
theorem deriv_tailI {t x:ℝ} (ht : 0 < t) (hx : t ^ 2 ≤ x) :
    HasDerivAt (tailI t) (f (2 * Real.pi) x / (x * Real.sqrt x)) x := by
  have ht2 : 0 < t ^ 2 := by positivity
  have h0 := ht2.trans_le hx
  have hsub : uIcc (t ^ 2) x ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hx]
    exact fun y hy => ht2.trans_le hy.1
  exact intervalIntegral.integral_hasDerivAt_right
    ((tail_integrand_cont.mono hsub).intervalIntegrable)
    (tail_integrand_cont.stronglyMeasurableAtFilter isOpen_Ioi x h0)
    (tail_integrand_cont.continuousAt (Ioi_mem_nhds h0))
theorem decreasing_bound {A R:ℝ} (hAR : A ≤ R) {F F':ℝ → ℝ}
    (hd : ∀ x ∈ Ici A,HasDerivAt F (F' x) x)
    (hs : ∀ x ∈ Ici A,F' x ≤ 0) : F R ≤ F A := by
  have h : AntitoneOn F (Ici A) := by
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (f' := F') (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hs x (interior_subset hx))
  exact h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hAR) hAR
theorem tail_short {t R s:ℝ} (ht : 0 < t) (hr : t ^ 2 ≤ R) (hs : |s| ≤ 1) :
    s * tailI t R ≤ 3 / t := by
  let F := fun x => s * tailI t x + 3 / Real.sqrt x
  let F' := fun x => (s * f (2 * Real.pi) x - 1.5) / (x * Real.sqrt x)
  have ht2 : 0 < t ^ 2 := by positivity
  have hd : ∀ x ∈ Ici (t ^ 2),HasDerivAt F (F' x) x := by
    intro x hx
    have h0 := ht2.trans_le hx
    have hy := Real.sqrt_pos.mpr h0
    have h := (hasDerivAt_const x (3:ℝ)).fun_div (Real.hasDerivAt_sqrt h0.ne') hy.ne'
    refine (((deriv_tailI ht hx).const_mul s).fun_add h).congr_deriv ?_
    dsimp only [F']
    rw [← Real.sq_sqrt h0.le]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg x)]
    field_simp
    ring
  have hF : F R ≤ F (t ^ 2) := by
    apply decreasing_bound hr hd
    intro x hx
    have h0 := ht2.trans_le hx
    dsimp only [F']
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (abs_le.mp (abs_sf hs _ _)).2) (by positivity)
  have hstart : F (t ^ 2) = 3 / t := by
    simp [F,tailI,Real.sqrt_sq ht.le]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 3 / Real.sqrt R)).trans
    (hF.trans_eq hstart)
theorem abs_sg {s:ℝ} (hs : |s| ≤ 1) (a x:ℝ) : |s * g a x| ≤ 1.5 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_g a x)
theorem tail_long {t R s:ℝ} (ht : 0 < t) (hr : t ^ 2 ≤ R) (hs : |s| ≤ 1) :
    s * tailI t R ≤ 1 / (2 * t ^ 3) := by
  let a := 2 * Real.pi
  let F := fun x => a * (s * tailI t x) + (1.5 - s * g a x) / (x * Real.sqrt x)
  let F' := fun x => -((1.5 - s * g a x) * (Real.sqrt x + x / (2 * Real.sqrt x))) /
    (x * Real.sqrt x) ^ 2
  have ht2 : 0 < t ^ 2 := by positivity
  have hd : ∀ x ∈ Ici (t ^ 2),HasDerivAt F (F' x) x := by
    intro x hx
    have h0 := ht2.trans_le hx
    have hy := Real.sqrt_pos.mpr h0
    have hu := ((deriv_g a x).const_mul s).const_sub 1.5
    have hv := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_sqrt h0.ne')
    have hw := ((deriv_tailI ht hx).const_mul s).const_mul a
    refine (hw.fun_add (hu.fun_div hv (by positivity))).congr_deriv ?_
    dsimp only [F',a]
    field_simp
    ring
  have hF : F R ≤ F (t ^ 2) := by
    apply decreasing_bound hr hd
    intro x hx
    have h0 := ht2.trans_le hx
    have h1 := sub_nonneg.mpr (abs_le.mp (abs_sg hs a x)).2
    dsimp only [F']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg h1 (by positivity)))
      (sq_nonneg _)
  have hstart : F (t ^ 2) ≤ 3 / (t ^ 3) := by
    simp only [F,tailI,intervalIntegral.integral_same,mul_zero,zero_add,
      Real.sqrt_sq ht.le,← pow_succ]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (abs_sg hs a (t ^ 2))).1])
      (by positivity)
  have h0 := ht2.trans_le hr
  have hend : a * (s * tailI t R) ≤ F R :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (abs_le.mp (abs_sg hs a R)).2)
      (by positivity))
  have ha : 0 < a := by unfold a; positivity
  apply (mul_le_mul_iff_right₀ ha).mp
  refine (hend.trans (hF.trans hstart)).trans ?_
  unfold a
  field_simp
  linarith [Real.pi_gt_three]
theorem tailI_bounds {t R:ℝ} (ht : 0 < t) (hr : t ^ 2 ≤ R) :
    |tailI t R| ≤ 3 / t ∧ |tailI t R| ≤ 1 / (2 * t ^ 3) := by
  rcases le_total 0 (tailI t R) with h | h
  · rw [abs_of_nonneg h]
    have hs : |(1:ℝ)| ≤ 1 := by norm_num
    simpa only [one_mul] using And.intro (tail_short ht hr hs) (tail_long ht hr hs)
  · rw [abs_of_nonpos h]
    have hs : |(-1:ℝ)| ≤ 1 := by norm_num
    simpa only [neg_one_mul] using And.intro (tail_short ht hr hs) (tail_long ht hr hs)
end
end KJ
namespace KJ
open Filter
open scoped Topology
noncomputable def shifted (R t:ℝ):ℝ :=
  2 * (∫ v in t^2..R,(1 - t / Real.sqrt v) * f (2 * Real.pi) v / v)
theorem shifted_eq {t:ℝ} (ht : 0 < t) (R:ℝ) :
    shifted R t = 2 * Jint (2 * Real.pi * t^2) (R / t^2) := by
  let u:ℝ → ℝ := fun v => (1 - t / Real.sqrt v) * f (2 * Real.pi) v / v
  have ht₂ : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have hscale (w:ℝ) : t^2 * u (t^2 * w) = H w * f (2 * Real.pi * t^2) w := by
    have hr : t / (t * Real.sqrt w) = 1 / Real.sqrt w := by
      simpa only [mul_one] using mul_div_mul_left 1 (Real.sqrt w) ht.ne'
    unfold u H f
    rw [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le,hr,
      ← mul_assoc (2 * Real.pi) (t^2) w,← mul_div_assoc,
      mul_div_mul_left _ _ ht₂,div_mul_eq_mul_div]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 1) (b := R / t^2) u (t^2)
  rw [smul_eq_mul,mul_one,mul_div_cancel₀ R ht₂,← intervalIntegral.integral_const_mul] at h
  simp_rw [hscale] at h
  exact congrArg (fun z:ℝ => 2 * z) h.symm
theorem shifted_limit {t:ℝ} (ht : 0 < t) :
    Tendsto (fun R => shifted R t) atTop (𝓝 (SJ.J t)) := by
  have ha : 0 < 2 * Real.pi * t ^ 2 := by positivity
  obtain ⟨L,_,h⟩ := Jint_lim ha
  have he : SJ.J t = 2 * (L / (2 * Real.pi * t ^ 2) ^ 2) := by
    rw [← h.limUnder_eq]
    unfold SJ.J Jint H f
    simp only [div_mul_eq_mul_div]
  have hdiv : Tendsto (fun R:ℝ => R / t ^ 2) atTop atTop :=
    tendsto_id.atTop_div_const (pow_pos ht 2)
  rw [he]
  exact ((h.comp hdiv).const_mul 2).congr' (Eventually.of_forall fun R => (shifted_eq ht R).symm)
end KJ
namespace KJ
open Filter Set
open scoped Topology
noncomputable section
def partA (v:ℝ):ℝ := f (2 * Real.pi) v / v
def partB (v:ℝ):ℝ := f (2 * Real.pi) v / (v * Real.sqrt v)
lemma ca_part : ContinuousOn partA (Ioi 0) := by
  intro v hv
  exact ((deriv_f _ v).continuousAt.div continuousAt_id
    (ne_of_gt (show 0 < v from hv))).continuousWithinAt
lemma cb_part : ContinuousOn partB (Ioi 0) := by
  intro v hv
  have hv' : 0 < v := hv
  exact ((deriv_f _ v).continuousAt.div
    (continuousAt_id.mul Real.continuous_sqrt.continuousAt) (by simpa using
      (show v * Real.sqrt v ≠ 0 by positivity))).continuousWithinAt
lemma pos_interval {t R:ℝ} (ht : 0 < t) (hr : 0 < R) :
    uIcc (t^2) R ⊆ Ioi (0:ℝ) := by
  intro v hv
  exact lt_of_lt_of_le (lt_min (pow_pos ht 2) hr) hv.1
lemma shifted_parts {t R:ℝ} (ht : 0 < t) (hr : 0 < R) :
    shifted R t = 2 * ((∫ v in t^2..R,partA v) - t * ∫ v in t^2..R,partB v) := by
  have sub := pos_interval ht hr
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (ca_part.mono sub).intervalIntegrable ((cb_part.mono sub).intervalIntegrable.const_mul t)]
  unfold shifted
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  simp only [partA,partB,div_eq_mul_inv,mul_inv_rev]
  ring
lemma deriv_part (p:ℝ → ℝ) (hp : ContinuousOn p (Ioi 0))
    {t R:ℝ} (ht : 0 < t) (hr : 0 < R) :
    HasDerivAt (fun u:ℝ => ∫ v in u^2..R,p v) (-p (t^2) * (2*t)) t := by
  have ht' : 0 < t^2 := by positivity
  have hd := intervalIntegral.integral_hasDerivAt_left
    (hp.mono (pos_interval ht hr)).intervalIntegrable
    (hp.stronglyMeasurableAtFilter isOpen_Ioi _ ht') (hp.continuousAt (Ioi_mem_nhds ht'))
  have ht2 : HasDerivAt (fun u:ℝ => u^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  exact hd.comp (h := fun u:ℝ => u^2) t ht2
lemma deriv_shifted {t R:ℝ} (ht : 0 < t) (hr : t^2 ≤ R) :
    HasDerivAt (shifted R) (-2 * tailI t R) t := by
  have hr' : 0 < R := (pow_pos ht 2).trans_le hr
  have hd := ((deriv_part partA ca_part ht hr').fun_sub
    ((hasDerivAt_id' t).fun_mul (deriv_part partB cb_part ht hr'))).const_mul 2
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change 2 * (-partA (t^2) * (2*t) -
      (1 * tailI t R + t * (-partB (t^2) * (2*t)))) = -2 * tailI t R
    rw [partA,partB,Real.sqrt_sq ht.le]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    exact shifted_parts hu hr'
lemma bounded_by_decrease {m l g h:ℝ → ℝ} {x y:ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Icc x y,HasDerivAt g (m t) t)
    (hh : ∀ t ∈ Icc x y,HasDerivAt h (l t) t)
    (hb : ∀ t ∈ Icc x y,|m t| ≤ -l t) :
    |g y - g x| ≤ h x - h y := by
  have aux (s:ℝ) (hs : |s| ≤ 1) : s * g y + h y ≤ s * g x + h x := by
    have hd' : ∀ t ∈ Icc x y,HasDerivAt (fun u => s * g u + h u) (s * m t + l t) t :=
      fun t ht => ((hd t ht).const_mul s).fun_add (hh t ht)
    have hm : AntitoneOn (fun u => s * g u + h u) (Icc x y) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
        (f' := fun t => s * m t + l t)
        (fun t ht => (hd' t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have h' : s * m t ≤ -l t := calc
        _ ≤ |s * m t| := le_abs_self _
        _ = |s| * |m t| := abs_mul _ _
        _ ≤ |m t| := mul_le_of_le_one_left (abs_nonneg _) hs
        _ ≤ _ := hb t (interior_subset ht)
      linarith
    exact hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  exact abs_le.mpr ⟨by linarith [aux (-1) (by norm_num)],by linarith [aux 1 (by norm_num)]⟩
lemma variation_finite {x y R:ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : y^2 ≤ R)
    (side : y ≤ 1 ∨ 1 ≤ x) :
    |shifted R y - shifted R x| ≤ SJ.V x - SJ.V y := by
  have pos : ∀ t ∈ Icc x y,0 < t := fun t ht => hx.trans_le ht.1
  have big : ∀ t ∈ Icc x y,t^2 ≤ R :=
    fun t ht => (pow_le_pow_left₀ (pos t ht).le ht.2 2).trans hr
  have hd : ∀ t ∈ Icc x y,HasDerivAt (shifted R) (-2 * tailI t R) t :=
    fun t ht => deriv_shifted (pos t ht) (big t ht)
  rcases side with hl|hl
  · have hh : ∀ t ∈ Icc x y,HasDerivAt (fun u => 0.5 - 6*Real.log u) (-(6/t)) t := by
      intro t ht
      exact (((Real.hasDerivAt_log (pos t ht).ne').const_mul 6).const_sub 0.5).congr_deriv
        (by simp [div_eq_mul_inv])
    simp only [SJ.V,if_pos hl,if_pos (hxy.trans hl)]
    apply bounded_by_decrease hxy hd hh
    intro t ht
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),neg_neg]
    linarith [(tailI_bounds (pos t ht) (big t ht)).1,show 6/t = 2*(3/t) by ring]
  · have hv (t:ℝ) (ht : 1 ≤ t) : SJ.V t = 0.5/t^2 := by
      rcases ht.eq_or_lt with e|e
      · subst t
        norm_num [SJ.V]
      · exact if_neg (not_le.mpr e)
    have hh : ∀ t ∈ Icc x y,HasDerivAt (fun u => 0.5 / u^2) (-(1/t^3)) t := by
      intro t ht
      have ht' := pos t ht
      exact ((hasDerivAt_const t (0.5:ℝ)).fun_div
        ((hasDerivAt_id' t).fun_pow 2) (by positivity)).congr_deriv (by
          norm_num
          field_simp)
    rw [hv x hl,hv y (hl.trans hxy)]
    apply bounded_by_decrease hxy hd hh
    intro t ht
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),neg_neg]
    linarith [(tailI_bounds (pos t ht) (big t ht)).2,
      show 1/t^3 = 2*(1/(2*t^3)) by ring]
theorem variation_all {x y R:ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : y^2 ≤ R) :
    |shifted R y - shifted R x| ≤ SJ.V x - SJ.V y := by
  by_cases h : y ≤ 1 ∨ 1 ≤ x
  · exact variation_finite hx hxy hr h
  · have h1 : 1 ≤ y := le_of_not_ge (fun h' => h (Or.inl h'))
    have h2 : x ≤ 1 := le_of_not_ge (fun h' => h (Or.inr h'))
    have hr1 := (pow_le_pow_left₀ zero_le_one h1 2).trans hr
    refine (abs_sub_le _ (shifted R 1) _).trans ?_
    have ha := variation_finite zero_lt_one h1 hr (Or.inr le_rfl)
    have hb := variation_finite hx h2 hr1 (Or.inl le_rfl)
    linarith
theorem variation : SJ.VariationBound := by
  intro x y hx hxy
  have hy := hx.trans_le hxy
  refine le_of_tendsto ((shifted_limit hy).sub (shifted_limit hx)).abs ?_
  filter_upwards [eventually_ge_atTop (y^2)] with R hr
  exact variation_all hx hxy hr
end
end KJ
namespace KJ
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
def gaussParam (s:ℝ):ℂ := (s:ℂ) - 2 * (Real.pi:ℂ) * Complex.I
def gaussWave (s x:ℝ):ℂ := Complex.exp (-gaussParam s * (x:ℂ) ^ 2)
def gaussValue (s:ℝ):ℂ := ((Real.pi:ℂ) / gaussParam s) ^ (1 / 2:ℂ) / 2
theorem gaussParam_re (s:ℝ) : (gaussParam s).re = s := by
  simp [gaussParam,Complex.mul_re,Complex.mul_im]
theorem damp_eq_wave (s:ℝ) :
    damp s = fun x => RCLike.re (gaussWave s x) + RCLike.im (gaussWave s x) := by
  funext x
  have hi : (gaussParam s).im = -(2 * Real.pi) := by
    simp [gaussParam,Complex.mul_re,Complex.mul_im]
  rw [RCLike.re_eq_complex_re,RCLike.im_eq_complex_im]
  unfold gaussWave damp f
  rw [Complex.exp_re,Complex.exp_im,← Complex.ofReal_pow,Complex.re_mul_ofReal,
    Complex.im_mul_ofReal,Complex.neg_re,Complex.neg_im,gaussParam_re,hi,neg_neg,mul_add]
theorem gaussWave_integrable {s:ℝ} (hs : 0 < s) :
    Integrable (gaussWave s) (volume.restrict (Ioi (0:ℝ))) := by
  have h : 0 < (gaussParam s).re := by rwa [gaussParam_re]
  exact (integrable_cexp_neg_mul_sq h).restrict
theorem gauss_integrable {s:ℝ} (hs : 0 < s) : IntegrableOn (damp s) (Ioi 0) := by
  rw [damp_eq_wave]
  have h := gaussWave_integrable hs
  exact h.re.add h.im
theorem mass_closed {s:ℝ} (hs : 0 < s) :
    mass s = (gaussValue s).re + (gaussValue s).im := by
  have h := gaussWave_integrable hs
  have hc : 0 < (gaussParam s).re := by rwa [gaussParam_re]
  have he : (∫ x in Ioi 0,gaussWave s x) = gaussValue s :=
    integral_gaussian_complex_Ioi hc
  rw [mass,damp_eq_wave,integral_add h.re h.im,integral_re h,integral_im h,he]
  rfl
theorem gaussParam_ne_zero : gaussParam 0 ≠ 0 := by
  simp [gaussParam,Real.pi_ne_zero,Complex.I_ne_zero]
theorem gauss_ratio_zero : (Real.pi:ℂ) / gaussParam 0 = Complex.I / 2 := by
  rw [div_eq_iff gaussParam_ne_zero]
  calc
    (Real.pi:ℂ) = -(Real.pi:ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
    _ = _ := by rw [gaussParam,Complex.ofReal_zero]; ring
theorem gauss_sqrt : (Complex.I / 2) ^ (1 / 2:ℂ) = (1 + Complex.I) / 2 := by
  have hs : Complex.I / 2 = ((1 + Complex.I) / 2) ^ 2 := by
    rw [div_pow,add_sq,Complex.I_sq]
    ring
  rw [hs,one_div]
  exact Complex.sq_cpow_two_inv (by norm_num)
theorem gaussValue_zero : (gaussValue 0).re + (gaussValue 0).im = (1 / 2:ℝ) := by
  rw [gaussValue,gauss_ratio_zero,gauss_sqrt]
  norm_num
theorem gauss_lim : Tendsto mass (𝓝[>] (0:ℝ)) (𝓝 (1 / 2:ℝ)) := by
  have hb : ContinuousAt gaussParam 0 := by
    unfold gaussParam
    exact Complex.continuous_ofReal.continuousAt.sub continuousAt_const
  have hr : ContinuousAt (fun s => (Real.pi:ℂ) / gaussParam s) 0 :=
    continuousAt_const.div hb gaussParam_ne_zero
  have hslit : (Real.pi:ℂ) / gaussParam 0 ∈ Complex.slitPlane := by
    rw [gauss_ratio_zero,Complex.mem_slitPlane_iff]
    right
    norm_num
  have hv : ContinuousAt gaussValue 0 :=
    (hr.cpow (continuousAt_const (y := (1 / 2:ℂ))) hslit).div_const 2
  have h : ContinuousAt (fun s => (gaussValue s).re + (gaussValue s).im) 0 :=
    (Complex.continuous_re.continuousAt.comp hv).add (Complex.continuous_im.continuousAt.comp hv)
  rw [← gaussValue_zero]
  refine (h.continuousWithinAt (s := Ioi (0:ℝ))).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (mass_closed hs).symm
end
end KJ
namespace KJ
open Set
noncomputable section
def dampEnvelope (s a e x:ℝ):ℝ :=
  4 * Real.pi * e * (∫ t in a..x,damp s t) +
    (Real.exp (-s * x ^ 2) / x) * (1.5 - e * g (2 * Real.pi) (x ^ 2))
def dampSlope (s e x:ℝ):ℝ :=
  -(Real.exp (-s * x ^ 2) * (2 * s * x ^ 2 + 1) / x ^ 2) *
    (1.5 - e * g (2 * Real.pi) (x ^ 2))
theorem deriv_dampEnvelope (s a e:ℝ) {x:ℝ} (hx : 0 < x) :
    HasDerivAt (dampEnvelope s a e) (dampSlope s e x) x := by
  have hcont : Continuous (damp s) := by
    unfold damp f
    fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable a x) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hsq : HasDerivAt (fun y:ℝ => y ^ 2) (2 * x) x := by
    exact ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by norm_num)
  have hw := (hsq.const_mul (-s)).exp.fun_div (hasDerivAt_id' x) hx.ne'
  have hg := ((deriv_g (2 * Real.pi) (x ^ 2)).comp x hsq).const_mul e
  refine ((hI.const_mul (4 * Real.pi * e)).fun_add
    (hw.fun_mul (hg.const_sub 1.5))).congr_deriv ?_
  simp only [damp,dampSlope,Function.comp_apply]
  field_simp
  ring
theorem damp_factor {e:ℝ} (he : |e| ≤ 1) (x:ℝ) :
    0 ≤ 1.5 - e * g (2 * Real.pi) (x ^ 2) ∧ 1.5 - e * g (2 * Real.pi) (x ^ 2) ≤ 3 := by
  have h : |e * g (2 * Real.pi) (x ^ 2)| ≤ 1.5 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (abs_g _ _)
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor <;> linarith only [h1,h2]
theorem dampEnvelope_dec {s e:ℝ} (hs : 0 ≤ s) (he : |e| ≤ 1) (a:ℝ) :
    AntitoneOn (dampEnvelope s a e) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun x hx => (deriv_dampEnvelope s a e hx).continuousAt.continuousWithinAt)
    (f' := dampSlope s e)
    (fun x hx => (deriv_dampEnvelope s a e (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  unfold dampSlope
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (damp_factor he x).1
theorem damp_upper {s a b e:ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) (he : |e| ≤ 1) :
    e * (∫ t in a..b,damp s t) ≤ 1 / a := by
  have hb := ha.trans_le hab
  have hd : dampEnvelope s a e b ≤ dampEnvelope s a e a :=
    dampEnvelope_dec hs he a ha hb hab
  have hexp : Real.exp (-s * a ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg a))
  have hpi : (0:ℝ) < 4 * Real.pi := by positivity
  apply le_of_mul_le_mul_left _ hpi
  calc
    _ = 4 * Real.pi * e * (∫ t in a..b,damp s t) := (mul_assoc _ _ _).symm
    _ ≤ dampEnvelope s a e b := le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (Real.exp_pos _).le hb.le) (damp_factor he b).1)
    _ ≤ dampEnvelope s a e a := hd
    _ = Real.exp (-s * a ^ 2) / a * (1.5 - e * g (2 * Real.pi) (a ^ 2)) := by
      rw [dampEnvelope,intervalIntegral.integral_same,mul_zero,zero_add]
    _ ≤ 1 / a * 3 := mul_le_mul (div_le_div_of_nonneg_right hexp ha.le)
      (damp_factor he a).2 (damp_factor he a).1 (by positivity)
    _ ≤ 1 / a * (4 * Real.pi) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_d2]) (by positivity)
    _ = _ := mul_comm _ _
theorem damp_tail_nonneg {s a b:ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b,damp s t| ≤ 1 / a := by
  have hl := damp_upper hs ha hab (show |(-1:ℝ)| ≤ 1 by norm_num)
  have hu := damp_upper hs ha hab (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hl,hu]
theorem damp_tail {s a b:ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b,damp s t| ≤ 1 / a :=
  damp_tail_nonneg hs.le ha hab
end
end KJ
namespace KJ
open Filter Set MeasureTheory
open scoped Topology
theorem damp_interval_lim (a:ℝ) :
    Tendsto (fun s => ∫ x in (0:ℝ)..a,damp s x) (𝓝[>] (0:ℝ)) (𝓝 (fres a)) := by
  have hc : Continuous (Function.uncurry damp) := by
    unfold Function.uncurry damp f
    fun_prop
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 a
  have h0 := (h.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [damp,fres,neg_zero,zero_mul,Real.exp_zero,one_mul] using h0
theorem damp_gap {s a:ℝ} (hs : 0 < s) (ha : 0 < a) :
    |mass s - (∫ x in (0:ℝ)..a,damp s x)| ≤ 1 / a := by
  have hi := gauss_integrable hs
  have hi' := hi.mono_set (Ioi_subset_Ioi ha.le)
  unfold mass
  rw [← intervalIntegral.integral_interval_add_Ioi hi hi',add_sub_cancel_left]
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi' tendsto_id).abs
  filter_upwards [eventually_ge_atTop a] with b hab
  exact damp_tail hs ha hab
theorem fresnel_error {a:ℝ} (ha : 0 < a) : |fres a - 1 / 2| ≤ 1 / a := by
  rw [abs_sub_comm]
  apply le_of_tendsto (gauss_lim.sub (damp_interval_lim a)).abs
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact damp_gap hs ha
theorem fresnel : Fresnel := by
  unfold Fresnel
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun a:ℝ => 1 / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [Real.dist_eq]
  exact fresnel_error ha
end KJ
namespace KJ
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
def fresG (t:ℝ) := ∫ v in (0:ℝ)..t,g (2*Real.pi) (v^2)
namespace FG
def damp (s x:ℝ) := Real.exp (-s * x^2) * g (2*Real.pi) (x^2)
def mass (s:ℝ) := ∫ x in Ioi (0:ℝ),damp s x
theorem damp_eq_wave (s:ℝ) :
    damp s = fun x => RCLike.im (gaussWave s x) - RCLike.re (gaussWave s x) := by
  funext x
  have hi : (gaussParam s).im = -(2 * Real.pi) := by
    simp [gaussParam,Complex.mul_re,Complex.mul_im]
  rw [RCLike.re_eq_complex_re,RCLike.im_eq_complex_im]
  unfold gaussWave damp g
  rw [Complex.exp_re,Complex.exp_im,← Complex.ofReal_pow,Complex.re_mul_ofReal,
    Complex.im_mul_ofReal,Complex.neg_re,Complex.neg_im,gaussParam_re,hi,neg_neg,mul_sub]
theorem gauss_integrable {s:ℝ} (hs : 0 < s) : IntegrableOn (damp s) (Ioi 0) := by
  rw [damp_eq_wave]
  have h := gaussWave_integrable hs
  exact h.im.sub h.re
theorem mass_closed {s:ℝ} (hs : 0 < s) :
    mass s = (gaussValue s).im - (gaussValue s).re := by
  have h := gaussWave_integrable hs
  have hc : 0 < (gaussParam s).re := by rwa [gaussParam_re]
  have he : (∫ x in Ioi 0,gaussWave s x) = gaussValue s :=
    integral_gaussian_complex_Ioi hc
  rw [mass,damp_eq_wave,integral_sub h.im h.re,integral_re h,integral_im h,he]
  rfl
theorem gauss_lim : Tendsto mass (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
  have hb : ContinuousAt gaussParam 0 := by
    unfold gaussParam
    exact Complex.continuous_ofReal.continuousAt.sub continuousAt_const
  have hr : ContinuousAt (fun s => (Real.pi:ℂ) / gaussParam s) 0 :=
    continuousAt_const.div hb gaussParam_ne_zero
  have hslit : (Real.pi:ℂ) / gaussParam 0 ∈ Complex.slitPlane := by
    rw [gauss_ratio_zero,Complex.mem_slitPlane_iff]
    right
    norm_num
  have hv : ContinuousAt gaussValue 0 :=
    (hr.cpow (continuousAt_const (y := (1 / 2:ℂ))) hslit).div_const 2
  have h : ContinuousAt (fun s => (gaussValue s).im - (gaussValue s).re) 0 :=
    (Complex.continuous_im.continuousAt.comp hv).sub (Complex.continuous_re.continuousAt.comp hv)
  have he : (gaussValue 0).im - (gaussValue 0).re = 0 := by
    rw [gaussValue,gauss_ratio_zero,gauss_sqrt]
    norm_num
  have ht : Tendsto (fun s => (gaussValue s).im - (gaussValue s).re) (𝓝[>] (0:ℝ))
      (𝓝 ((gaussValue 0).im - (gaussValue 0).re)) :=
    (h.continuousWithinAt (s := Ioi (0:ℝ))).tendsto
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (mass_closed hs).symm
def envelope (s a e x:ℝ):ℝ :=
  4 * Real.pi * e * (∫ t in a..x,damp s t) +
    (Real.exp (-s * x ^ 2) / x) * (1.5 + e * f (2 * Real.pi) (x ^ 2))
def slope (s e x:ℝ):ℝ :=
  -(Real.exp (-s * x ^ 2) * (2 * s * x ^ 2 + 1) / x ^ 2) *
    (1.5 + e * f (2 * Real.pi) (x ^ 2))
theorem deriv_envelope (s a e:ℝ) {x:ℝ} (hx : 0 < x) :
    HasDerivAt (envelope s a e) (slope s e x) x := by
  have hcont : Continuous (damp s) := by
    unfold damp g
    fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable a x) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hsq : HasDerivAt (fun y:ℝ => y ^ 2) (2 * x) x := by
    exact ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by norm_num)
  have hw := (hsq.const_mul (-s)).exp.fun_div (hasDerivAt_id' x) hx.ne'
  have hg := ((deriv_f (2 * Real.pi) (x ^ 2)).comp x hsq).const_mul e
  refine ((hI.const_mul (4 * Real.pi * e)).fun_add
    (hw.fun_mul (hg.const_add 1.5))).congr_deriv ?_
  simp only [damp,slope,Function.comp_apply]
  field_simp
  ring
theorem factor_bounds {e:ℝ} (he : |e| ≤ 1) (x:ℝ) :
    0 ≤ 1.5 + e * f (2 * Real.pi) (x ^ 2) ∧ 1.5 + e * f (2 * Real.pi) (x ^ 2) ≤ 3 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (abs_sf he (2 * Real.pi) (x ^ 2))
  constructor <;> linarith only [h1,h2]
theorem envelope_dec {s e:ℝ} (hs : 0 ≤ s) (he : |e| ≤ 1) (a:ℝ) :
    AntitoneOn (envelope s a e) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun x hx => (deriv_envelope s a e hx).continuousAt.continuousWithinAt)
    (f' := slope s e)
    (fun x hx => (deriv_envelope s a e (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  unfold slope
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (factor_bounds he x).1
theorem upper {s a b e:ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) (he : |e| ≤ 1) :
    e * (∫ t in a..b,damp s t) ≤ 1 / a := by
  have hb := ha.trans_le hab
  have hd : envelope s a e b ≤ envelope s a e a :=
    envelope_dec hs he a ha hb hab
  have hexp : Real.exp (-s * a ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg a))
  have hpi : (0:ℝ) < 4 * Real.pi := by positivity
  apply le_of_mul_le_mul_left _ hpi
  calc
    _ = 4 * Real.pi * e * (∫ t in a..b,damp s t) := (mul_assoc _ _ _).symm
    _ ≤ envelope s a e b := le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (Real.exp_pos _).le hb.le) (factor_bounds he b).1)
    _ ≤ envelope s a e a := hd
    _ = Real.exp (-s * a ^ 2) / a * (1.5 + e * f (2 * Real.pi) (a ^ 2)) := by
      rw [envelope,intervalIntegral.integral_same,mul_zero,zero_add]
    _ ≤ 1 / a * 3 := mul_le_mul (div_le_div_of_nonneg_right hexp ha.le)
      (factor_bounds he a).2 (factor_bounds he a).1 (by positivity)
    _ ≤ 1 / a * (4 * Real.pi) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_d2]) (by positivity)
    _ = _ := mul_comm _ _
theorem damp_tail {s a b:ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b,damp s t| ≤ 1 / a := by
  have hl := upper hs.le ha hab (show |(-1:ℝ)| ≤ 1 by norm_num)
  have hu := upper hs.le ha hab (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hl,hu]
theorem damp_interval_lim (a:ℝ) :
    Tendsto (fun s => ∫ x in (0:ℝ)..a,damp s x) (𝓝[>] (0:ℝ)) (𝓝 (fresG a)) := by
  have hc : Continuous (Function.uncurry damp) := by
    unfold Function.uncurry damp g
    fun_prop
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 a
  have h0 := (h.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [damp,fresG,neg_zero,zero_mul,Real.exp_zero,one_mul] using h0
theorem damp_gap {s a:ℝ} (hs : 0 < s) (ha : 0 < a) :
    |mass s - (∫ x in (0:ℝ)..a,damp s x)| ≤ 1 / a := by
  have hi := gauss_integrable hs
  have hi' := hi.mono_set (Ioi_subset_Ioi ha.le)
  unfold mass
  rw [← intervalIntegral.integral_interval_add_Ioi hi hi',add_sub_cancel_left]
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi' tendsto_id).abs
  filter_upwards [eventually_ge_atTop a] with b hab
  exact damp_tail hs ha hab
theorem fresG_error {a:ℝ} (ha : 0 < a) : |fresG a - 0| ≤ 1 / a := by
  rw [abs_sub_comm]
  apply le_of_tendsto (gauss_lim.sub (damp_interval_lim a)).abs
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact damp_gap hs ha
end FG
theorem fresG_lim : Tendsto fresG atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun a:ℝ => 1 / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [Real.dist_eq]
  exact FG.fresG_error ha
end
end KJ
namespace KJ
open Set
noncomputable section
theorem deriv_fres (t:ℝ) : HasDerivAt fres (f (2 * Real.pi) (t ^ 2)) t := by
  have hc : Continuous (fun v:ℝ => f (2 * Real.pi) (v ^ 2)) := by
    unfold f
    fun_prop
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
theorem fres_cont : Continuous fres :=
  continuous_iff_continuousAt.mpr fun t => (deriv_fres t).continuousAt
theorem deriv_tail_left {t R:ℝ} (ht : 0 < t) (hr : t ^ 2 ≤ R) :
    HasDerivAt (fun u => tailI u R) (-2 * f (2 * Real.pi) (t ^ 2) / t ^ 2) t := by
  have hr' := (pow_pos ht 2).trans_le hr
  refine (deriv_part partB cb_part ht hr').congr_deriv ?_
  rw [partB,Real.sqrt_sq ht.le]
  field_simp
theorem deriv_primitive {t R:ℝ} (ht : 0 < t) (hr : t ^ 2 ≤ R) :
    HasDerivAt (fun u => u * shifted R u + u ^ 2 * tailI u R + 2 * fres u)
      (shifted R t) t := by
  have hs := (hasDerivAt_id' t).fun_mul (deriv_shifted ht hr)
  have hp : HasDerivAt (fun u:ℝ => u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hh := hp.fun_mul (deriv_tail_left ht hr)
  refine ((hs.fun_add hh).fun_add ((deriv_fres t).const_mul 2)).congr_deriv ?_
  field_simp
  ring
theorem finite_primitive {a b R:ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : b ^ 2 ≤ R) :
    (∫ t in a..b,shifted R t) =
      (b * shifted R b + b ^ 2 * tailI b R + 2 * fres b) -
      (a * shifted R a + a ^ 2 * tailI a R + 2 * fres a) := by
  have h : ∀ t ∈ uIcc a b,0 < t ∧ t ^ 2 ≤ R := by
    rw [uIcc_of_le hab]
    intro t ht
    have hpos := ha.trans_le ht.1
    exact ⟨hpos,(pow_le_pow_left₀ hpos.le ht.2 2).trans hr⟩
  have hc : ContinuousOn (shifted R) (uIcc a b) :=
    fun t ht => (deriv_shifted (h t ht).1 (h t ht).2).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => u * shifted R u + u ^ 2 * tailI u R + 2 * fres u)
    (fun t ht => deriv_primitive (h t ht).1 (h t ht).2) hc.intervalIntegrable
end
end KJ
namespace KJ
open Filter Set MeasureTheory
open scoped Topology
theorem shifted_integral_limit {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun R => ∫ t in a..b,shifted R t) atTop (𝓝 (∫ t in a..b,SJ.J t)) := by
  have pos : ∀ t ∈ uIcc a b,0 < t := by
    rw [uIcc_of_le hab]
    exact fun _ ht => ha.trans_le ht.1
  have big : ∀ t ∈ uIcc a b,t^2 ≤ b^2 := by
    rw [uIcc_of_le hab]
    exact fun _ ht => pow_le_pow_left₀ (ha.trans_le ht.1).le ht.2 2
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := shifted) (fun _ => |SJ.J a| + 1 + SJ.V a) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_ge_atTop (b^2)] with R hr
    have hc : ContinuousOn (shifted R) (uIcc a b) :=
      fun t ht => (deriv_shifted (pos t ht) ((big t ht).trans hr)).continuousAt.continuousWithinAt
    exact (hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · have hgt : |SJ.J a| < |SJ.J a| + 1 := lt_add_one _
    filter_upwards [eventually_ge_atTop (b^2),
      (shifted_limit ha).abs.eventually (gt_mem_nhds hgt)] with R hr hRa
    refine Eventually.of_forall fun t ht => ?_
    have hu := uIoc_subset_uIcc ht
    have hat : a ≤ t := (show t ∈ Icc a b by simpa only [uIcc_of_le hab] using hu).1
    have hv := variation_all ha hat ((big t hu).trans hr)
    change |shifted R a| < |SJ.J a| + 1 at hRa
    rw [Real.norm_eq_abs]
    calc
      |shifted R t| = |(shifted R t - shifted R a) + shifted R a| := by rw [sub_add_cancel]
      _ ≤ |shifted R t - shifted R a| + |shifted R a| := abs_add_le _ _
      _ ≤ _ := by linarith only [hv,hRa,SJ.V_nonneg (pos t hu)]
  · exact Eventually.of_forall fun t ht => shifted_limit (pos t (uIoc_subset_uIcc ht))
theorem mass_finite_bound {a b R:ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : b^2 ≤ R) :
    |(∫ t in a..b,shifted R t) -
      ((b * shifted R b + 2 * fres b) - (a * shifted R a + 2 * fres a))| ≤
        3 * a + 1 / (2 * b) := by
  have hb := ha.trans_le hab
  have hra := (pow_le_pow_left₀ ha.le hab 2).trans hr
  have hlo : |a^2 * tailI a R| ≤ 3 * a := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    refine (mul_le_mul_of_nonneg_left (tailI_bounds ha hra).1 (sq_nonneg a)).trans_eq ?_
    field_simp
  have hhi : |b^2 * tailI b R| ≤ 1 / (2 * b) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
    refine (mul_le_mul_of_nonneg_left (tailI_bounds hb hr).2 (sq_nonneg b)).trans_eq ?_
    field_simp
  rw [finite_primitive ha hab hr]
  calc
    _ = |-(a^2 * tailI a R) + b^2 * tailI b R| := by
      congr 1
      ring
    _ ≤ |-(a^2 * tailI a R)| + |b^2 * tailI b R| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add hlo hhi
theorem mass_interval {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |(∫ t in a..b,SJ.J t) - ((b * SJ.J b + 2 * fres b) - (a * SJ.J a + 2 * fres a))| ≤
      3 * a + 1 / (2 * b) := by
  have hl := ((shifted_limit ha).const_mul a).add_const (2 * fres a)
  have hu := ((shifted_limit (ha.trans_le hab)).const_mul b).add_const (2 * fres b)
  refine le_of_tendsto ((shifted_integral_limit ha hab).sub (hu.sub hl)).abs ?_
  filter_upwards [eventually_ge_atTop (b^2)] with R hr
  exact mass_finite_bound ha hab hr
end KJ
namespace KJ
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
theorem log_variation_right {x y:ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |SJ.J y - SJ.J x| ≤ 6 * |Real.log y - Real.log x| := by
  have hy := hx.trans_le hxy
  refine le_of_tendsto ((shifted_limit hy).sub (shifted_limit hx)).abs ?_
  filter_upwards [eventually_ge_atTop (y^2)] with R hr
  have pos : ∀ t ∈ Icc x y,0 < t := fun _ ht => hx.trans_le ht.1
  have big : ∀ t ∈ Icc x y,t^2 ≤ R :=
    fun t ht => (pow_le_pow_left₀ (pos t ht).le ht.2 2).trans hr
  have hd : ∀ t ∈ Icc x y,HasDerivAt (shifted R) (-2 * tailI t R) t :=
    fun t ht => deriv_shifted (pos t ht) (big t ht)
  have hh : ∀ t ∈ Icc x y,HasDerivAt (fun u => -(6*Real.log u)) (-(6/t)) t := by
    intro t ht
    exact ((Real.hasDerivAt_log (pos t ht).ne').const_mul 6).neg.congr_deriv
      (by simp [div_eq_mul_inv])
  have hb : ∀ t ∈ Icc x y,|-2 * tailI t R| ≤ -(-(6/t)) := by
    intro t ht
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),neg_neg]
    linarith [(tailI_bounds (pos t ht) (big t ht)).1,show 6/t = 2*(3/t) by ring]
  exact (bounded_by_decrease hxy hd hh hb).trans
    (by linarith [le_abs_self (Real.log y - Real.log x)])
theorem log_variation {x y:ℝ} (hx : 0 < x) (hy : 0 < y) :
    |SJ.J y - SJ.J x| ≤ 6 * |Real.log y - Real.log x| := by
  rcases le_total x y with h|h
  · exact log_variation_right hx h
  · rw [abs_sub_comm,abs_sub_comm (Real.log y)]
    exact log_variation_right hy h
theorem cont_J : ContinuousOn SJ.J (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun y => 6 * |Real.log y - Real.log x|) (𝓝 x) (𝓝 0) := by
    simpa using (((Real.continuousAt_log hx'.ne').tendsto.sub_const (Real.log x)).abs.const_mul
      (6:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Ioi_mem_nhds hx'] with y hy
  simpa only [Real.norm_eq_abs] using log_variation hx' (show 0 < y from hy)
theorem abs_J {t:ℝ} (ht : 0 < t) : |SJ.J t| ≤ |SJ.J 1| + 6 * |Real.log t| := by
  have h := log_variation zero_lt_one ht
  rw [Real.log_one,sub_zero] at h
  linarith [abs_sub_abs_le_abs_sub (SJ.J t) (SJ.J 1)]
theorem int_J {b:ℝ} (hb : 0 < b) : IntervalIntegrable SJ.J volume 0 b := by
  have hu : uIoc (0:ℝ) b = Ioc 0 b := uIoc_of_le hb.le
  have hg : IntervalIntegrable (fun t:ℝ => |SJ.J 1| + 6 * |Real.log t|) volume 0 b :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.abs.const_mul _)
  apply hg.mono_fun'
  · rw [hu]
    exact (cont_J.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · rw [hu]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using abs_J (show 0 < t from ht.1)
theorem left_lim : Tendsto (fun x => x * SJ.J x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun t => t * |SJ.J 1| + 6 * |t * Real.log t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t => t * |SJ.J 1| + 6 * |t * Real.log t|) :=
      (continuous_id.mul continuous_const).add (continuous_const.mul Real.continuous_mul_log.abs)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos ht']
  linarith [mul_le_mul_of_nonneg_left (abs_J ht') ht'.le]
theorem right_lim : Tendsto (fun x => x * SJ.J x) atTop (𝓝 0) := by
  have h : Tendsto (fun t:ℝ => 0.08 / t^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (kernel_bound t ht) ht.le).trans_eq ?_
  field_simp
theorem mass_error {b:ℝ} (hb : 0 < b) :
    |(∫ t in (0:ℝ)..b,SJ.J t) - (b * SJ.J b + 2 * fres b)| ≤ 1/(2*b) := by
  have h : Tendsto (fun a:ℝ => ∫ t in a..b,SJ.J t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t in (0:ℝ)..b,SJ.J t)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp (int_J hb) |>.mono_set
        (show uIcc 0 b ⊆ Icc 0 b by rw [uIcc_of_le hb.le]))
    apply (hc 0 left_mem_uIcc).tendsto.mono_left
    refine nhdsWithin_le_of_mem ?_
    rw [uIcc_of_le hb.le]
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb))) fun t ht => ⟨le_of_lt ht.1,le_of_lt ht.2⟩
  have hf : Tendsto fres (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [fres] using (fres_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := (h.sub (tendsto_const_nhds (x := b * SJ.J b + 2 * fres b) |>.sub
    (left_lim.add (hf.const_mul 2)))).abs
  have hu := ((show Tendsto (fun x:ℝ => x) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 3).add_const (1/(2*b))
  simp only [mul_zero,add_zero,zero_add,sub_zero] at hl hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with a ha ha'
  exact mass_interval ha (le_of_lt ha')
theorem unit_mass (hf : Fresnel) : SJ.UnitMass := by
  unfold Fresnel at hf
  have hu : Tendsto (fun b:ℝ => 1/(2*b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have hl : Tendsto (fun b:ℝ => (∫ t in (0:ℝ)..b,SJ.J t) - (b * SJ.J b + 2 * fres b))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    rw [Real.norm_eq_abs]
    exact mass_error hb
  have h := hl.add (right_lim.add (hf.const_mul 2))
  norm_num at h
  exact h
end
end KJ
namespace KJ
open Filter Set
open scoped Topology
noncomputable section
def slope (t:ℝ) := -(4 * f (2 * Real.pi) (t^2) / t) - 8 * (2 * Real.pi) * fresG t
theorem deriv_slope {t:ℝ} (ht : 0 < t) :
    HasDerivAt slope (4 * f (2 * Real.pi) (t^2) / t^2) t := by
  have hc : Continuous (fun v:ℝ => g (2 * Real.pi) (v ^ 2)) := by
    unfold g
    fun_prop
  have hprim : HasDerivAt fresG (g (2 * Real.pi) (t^2)) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hp : HasDerivAt (fun u:ℝ => u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hh : HasDerivAt (fun u:ℝ => f (2 * Real.pi) (u^2))
      (-(2 * Real.pi) * g (2 * Real.pi) (t^2) * (2*t)) t :=
    (deriv_f (2 * Real.pi) (t^2)).comp t (h₂ := f (2 * Real.pi)) hp
  have hs := ((hh.const_mul 4).fun_div (hasDerivAt_id' t) ht.ne').neg
  refine (hs.fun_sub (hprim.const_mul (8 * (2 * Real.pi)))).congr_deriv ?_
  field_simp
  ring
theorem slope_zero : Tendsto slope atTop (𝓝 0) := by
  have hu : Tendsto (fun t:ℝ => 4 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hf := mul_lim (v := fun t => f (2 * Real.pi) (t^2)) hu (fun t => abs_f _ _)
  have h := hf.neg.sub (fresG_lim.const_mul (8 * (2 * Real.pi)))
  unfold slope
  simpa only [div_mul_eq_mul_div,mul_zero,neg_zero,sub_zero] using h
theorem slope_error {t R:ℝ} (ht : 0 < t) (hr : 0 < R) :
    -2 * tailI t R - slope t = -slope (Real.sqrt R) := by
  let E := fun u => -2 * tailI u R - slope u
  have hz : ∀ u ∈ uIcc t (Real.sqrt R),HasDerivAt E 0 u := by
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le (lt_min ht (Real.sqrt_pos.mpr hr)) hu.1
    have hv : HasDerivAt (fun w => tailI w R) (-partB (u^2) * (2 * u)) u :=
      deriv_part partB cb_part hu' hr
    refine ((hv.const_mul (-2)).fun_sub (deriv_slope hu')).congr_deriv ?_
    rw [partB,Real.sqrt_sq hu'.le]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := E) (f' := fun _ => (0:ℝ)) hz intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  have he : E (Real.sqrt R) = -slope (Real.sqrt R) := by
    simp [E,tailI,Real.sq_sqrt hr.le]
  exact (sub_eq_zero.mp h.symm).symm.trans he
theorem slope_lim : ∀ ε:ℝ,0 < ε → ∀ᶠ R:ℝ in atTop,∀ t:ℝ,0 < t → t ≤ 2 →
    |-2 * tailI t R - slope t| ≤ ε := by
  intro ε hε
  have h : Tendsto (fun R:ℝ => |slope (Real.sqrt R)|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,abs_zero] using (slope_zero.comp Real.tendsto_sqrt_atTop).abs
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually (gt_mem_nhds hε)] with R hr hR
  intro t ht _
  rw [slope_error ht hr,abs_neg]
  exact le_of_lt hR
end
end KJ
namespace NC
open Finset
noncomputable section
def aa:ℝ := 6283185307179586 / 1000000000000000
def signC (k:ℕ):ℝ := (-1:ℝ)^(k/2)
def c (k:ℕ):ℝ := signC k * aa^k / k.factorial
def b (k:ℕ):ℝ := 2 * c k / ((k:ℝ)*(2*k-1))
def wave (t:ℝ) := ∑ k ∈ range 101,c k * t^(2*k)
def pol (t:ℝ) := ∑ i ∈ range 100,b (i+1) * t^(2*(i+1))
def model (t:ℝ) := -5.6886 - 4*Real.log t + pol t
end
end NC
namespace NC
def lgNum (v:ℕ):ℕ :=
  2 * (45045*v^14 + 15015*v^12 + 9009*v^10 + 6435*v^8 +
       5005*v^6 + 4095*v^4 + 3465*v^2 + 3003)
def lgDen (v:ℕ):ℕ := 45045 * v^15
def lgCheck (n:ℕ) : Bool :=
  let v := 2*n+1
  let a := lg (n+1) * lgDen v
  let b := lg n * lgDen v + scale * lgNum v
  decide (a ≤ b + 100 * lgDen v) && decide (b ≤ a + 100 * lgDen v)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem lg_bits : testRange (fun i => lgCheck (i+1)) 500 = true := by
  decide +kernel
theorem lg_round {n:ℕ} (hn : 0 < n) (hn' : n ≤ 500) :
    |((lg (n+1):ℝ) / scale - (lg n:ℝ) / scale) -
       (lgNum (2*n+1):ℝ) / lgDen (2*n+1)| ≤ 1 / 10000000 := by
  have hs := (testRange_iff _ _).mp lg_bits (n-1) (by omega)
  rw [Nat.sub_add_cancel hn,lgCheck] at hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  let v := 2*n+1
  have hv : 0 < (lgDen v:ℝ) := by unfold lgDen v; positivity
  have h1 : (lg (n+1):ℝ) * lgDen v ≤
      (lg n:ℝ) * lgDen v + (scale:ℝ) * lgNum v + 100 * lgDen v := by
    exact_mod_cast hs.1
  have h2 : (lg n:ℝ) * lgDen v + (scale:ℝ) * lgNum v ≤
      (lg (n+1):ℝ) * lgDen v + 100 * lgDen v := by
    exact_mod_cast hs.2
  change |((lg (n+1):ℝ) / scale - (lg n:ℝ) / scale) - (lgNum v:ℝ) / lgDen v| ≤ _
  norm_num only [scale,Nat.cast_ofNat] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith
set_option maxHeartbeats 1000000 in
theorem lg_polynomial {v:ℕ} (hv : 0 < v) :
    (lgNum v:ℝ) / lgDen v =
      2 * ∑ i ∈ Finset.range 8,(1 / (v:ℝ)) ^ (2 * i + 1) / (2 * i + 1:ℝ) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  norm_num [lgNum,lgDen,Finset.sum_range_succ]
  field_simp
  ring
theorem lg_remainder {x:ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) :
    x^17 / (1-x^2) ≤ 1 / 20000000 := by
  have h1 := pow_le_pow_left₀ hx hx' 2
  have h2 := pow_le_pow_left₀ hx hx' 17
  rw [div_le_iff₀ (by linarith : 0 < 1-x^2)]
  linarith
theorem lg_estimate (L:ℝ → ℝ) (h1 : L 1 = 0)
    (hdiv : ∀ {x y:ℝ},x ≠ 0 → y ≠ 0 → L (x/y) = L x - L y)
    (hseries : ∀ {x:ℝ},|x| < 1 →
      |1/2 * L ((1+x)/(1-x)) - ∑ i ∈ Finset.range 8,
        x ^ (2 * i + 1) / (2 * i + 1:ℝ)| ≤ |x|^17 / (1-x^2))
    {n:ℕ} (hn : 0 < n) (hn' : n ≤ 501) :
    |(lg n:ℝ) / scale - L n| ≤ 1 / 10000 := by
  have step {k:ℕ} (hk : 0 < k) (hk' : k ≤ 500) :
      |((lg (k+1):ℝ) / scale - L ((k+1:ℕ):ℝ)) - ((lg k:ℝ) / scale - L k)| ≤
        1 / 5000000 := by
    let x:ℝ := 1 / ((2*k+1:ℕ):ℝ)
    have hx : 0 ≤ x := by unfold x; positivity
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hx' : x ≤ 1 / 3 := by
      unfold x
      push_cast
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hxlt : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
    have heq : (1+x)/(1-x) = ((k+1:ℕ):ℝ) / k := by
      have hpos : 0 < 1 - x := by linarith
      rw [div_eq_div_iff hpos.ne' (by positivity)]
      unfold x
      push_cast
      field_simp
      ring
    have hs := hseries hxlt
    rw [abs_of_nonneg hx,heq,hdiv (by positivity) (by positivity)] at hs
    have hmul := abs_le.mp (hs.trans (lg_remainder hx hx'))
    have hround := lg_round hk hk'
    rw [lg_polynomial (by omega : 0 < 2 * k + 1)] at hround
    obtain ⟨hl,hu⟩ := abs_le.mp hround
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,hmul.1,hmul.2]
  have iter (k:ℕ) (hk : k ≤ 500) :
      |(lg (k+1):ℝ) / scale - L ((k+1:ℕ):ℝ)| ≤ (k:ℝ) / 5000000 := by
    induction k with
    | zero =>
      have hzero : lg 1 = 0 := by decide +kernel
      simp [hzero,h1]
    | succ k ih =>
      have prev := ih (by omega)
      have hs := step (show 0 < k + 1 by omega) hk
      rw [Nat.cast_succ k]
      rw [abs_le] at prev hs ⊢
      constructor <;> linarith only [prev.1,prev.2,hs.1,hs.2]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk : k ≤ 500 := by omega
  have hk' : (k:ℝ) ≤ 500 := by exact_mod_cast hk
  exact (iter k hk).trans (by linarith)
set_option maxRecDepth 5000 in
theorem lg_order_bits : testRange (fun i => decide (lg (i+1) ≤ lg (i+2))) 500 = true := by
  decide +kernel
theorem lg_mono {h d:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (hd : d ≤ 501) : lg h ≤ lg d := by
  induction d,hhd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd' ih =>
    have hs := (testRange_iff _ _).mp lg_order_bits (d-1) (by omega)
    have hstep : lg (d-1+1) ≤ lg (d-1+2) := of_decide_eq_true hs
    rw [Nat.sub_add_cancel (hh.trans hd'),show d-1+2 = d+1 by omega] at hstep
    exact (ih (by omega)).trans hstep
theorem log2_interval (L:ℝ → ℝ)
    (hseries : ∀ {x:ℝ},|x| < 1 →
      |1/2 * L ((1+x)/(1-x)) - ∑ i ∈ Finset.range 8,
        x ^ (2 * i + 1) / (2 * i + 1:ℝ)| ≤ |x|^17 / (1-x^2)) :
    |L 2 - 0.693147| ≤ 0.00001 := by
  have hs := hseries (x := 1/3) (by norm_num)
  rw [show (1 + 1/3) / (1 - 1/3:ℝ) = 2 by norm_num] at hs
  norm_num [Finset.sum_range_succ] at hs
  rw [abs_le] at hs ⊢
  constructor <;> linarith only [hs.1,hs.2]
theorem lg_approx {n:ℕ} (hn : 0 < n) (hn' : n ≤ 501) :
    |(lg n:ℝ) / scale - Real.log n| ≤ 1 / 10000 :=
  lg_estimate Real.log Real.log_one Real.log_div
    (fun {_} hx => Real.sum_range_sub_log_div_le hx 8) hn hn'
theorem log2_grid : |Real.log 2 - 0.693147| ≤ 0.00001 :=
  log2_interval Real.log (fun {_} hx => Real.sum_range_sub_log_div_le hx 8)
end NC
namespace NC
open Finset
def aNum (k:ℕ) := 2 * (4 * 6283185307179586)^k * 10000000000
def aDen (k:ℕ) := 1000000000000000^k * k.factorial * k * (2*k-1)
def aPos (k:ℕ) := if (k / 2) % 2 = 0 then aNum k / aDen k else 0
def aNeg (k:ℕ) := if (k / 2) % 2 = 0 then 0 else aNum k / aDen k
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem anchor_pos : acc aPos 100 = 760019366621318055 := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem anchor_neg : acc aNeg 100 = 760019282022853322 := by decide +kernel
theorem anchor_eval {k:ℕ} (hk : 0 < k) :
    b k * (2:ℝ)^(2*k) = signC k * ((aNum k:ℝ) / aDen k) / 10000000000 := by
  unfold b c aa aNum aDen
  simp only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ 2*k by omega)]
  simp only [Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  rw [pow_mul,div_pow,mul_pow]
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem anchor_sign (k:ℕ) :
    (aPos k:ℝ) - aNeg k = signC k * ((aNum k / aDen k:ℕ):ℝ) := by
  by_cases h : (k / 2) % 2 = 0
  · simp only [aPos,aNeg,h,if_true,signC,(Nat.even_iff.mpr h).neg_one_pow,
      Nat.cast_zero,sub_zero,one_mul]
  · have ho := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)
    simp only [aPos,aNeg,if_neg h,signC,ho.neg_one_pow,Nat.cast_zero,zero_sub,neg_one_mul]
noncomputable def aRound (k:ℕ):ℝ :=
  ((aPos k:ℝ) - aNeg k) / 10000000000
theorem anchor_round {k:ℕ} (hk : 0 < k) :
    |b k * (2:ℝ)^(2*k) - aRound k| ≤ 1 / 10000000000 := by
  rw [anchor_eval hk,aRound,anchor_sign,← sub_div,← mul_sub,abs_div,abs_mul]
  have hsign : |signC k| = 1 := by simp [signC,abs_pow]
  rw [hsign,one_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10000000000)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  have hp : 0 ≤ (aNum k:ℝ) / aDen k := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hp))]
  linarith only [Nat.lt_floor_add_one ((aNum k:ℝ) / aDen k)]
theorem anchor_sum : (∑ i ∈ range 100,aRound (i+1)) = (84598464733:ℝ) / 10000000000 := by
  simp only [aRound,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← Nat.cast_sum,
    ← acc_sum,anchor_pos,anchor_neg]
  norm_num
theorem anchor : |pol 2 - 8.45984647| ≤ 0.0001 := by
  have e : |pol 2 - (∑ i ∈ range 100,aRound (i+1))| ≤
      ∑ _i ∈ range 100,(1:ℝ) / 10000000000 := by
    rw [pol,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => anchor_round (Nat.succ_pos i))
  rw [anchor_sum,sum_const,card_range,nsmul_eq_mul] at e
  push_cast at e
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2]
end NC
namespace NC
open Finset
def horCoeff:ℕ → ℕ
  | 1 => 12566370614
  | 2 => 6579736267
  | 3 => 5512226965
  | 4 => 4638528144
  | 5 => 3626899967
  | 6 => 2589600521
  | 7 => 1685843071
  | 8 => 1004077356
  | 9 => 549786848
  | 10 => 278171124
  | 11 => 130689546
  | 12 => 57272002
  | 13 => 23507400
  | 14 => 9070850
  | 15 => 3301711
  | 16 => 1137120
  | 17 => 371583
  | 18 => 115501
  | 19 => 34229
  | 20 => 9691
  | 21 => 2627
  | 22 => 682
  | 23 => 170
  | 24 => 40
  | 25 => 9
  | 26 => 2
  | _ => 0
def horNum (k:ℕ):ℕ := 2 * scale * 6283185307179586^k
def horDen (k:ℕ):ℕ := 1000000000000000^k * k.factorial * k * (2*k-1)
def horCheck (k:ℕ) : Bool :=
  decide (horCoeff k * horDen k ≤ horNum k ∧ horNum k ≤ (horCoeff k + 1) * horDen k)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem hor_all : checkAll horCheck 1 100 = true := by decide +kernel
lemma hor_coeff_bound {k:ℕ} (hk : 1 ≤ k) (hk' : k ≤ 100) :
    |(scale:ℝ) * b k - signC k * horCoeff k| ≤ 1 := by
  have h := of_decide_eq_true (show horCheck k = true from ofCheck hor_all hk (by omega))
  have hr : (horCoeff k:ℝ) * horDen k ≤ horNum k := by exact_mod_cast h.1
  have hs : (horNum k:ℝ) ≤ (horCoeff k + 1:ℝ) * horDen k := by exact_mod_cast h.2
  have hk2 : 1 ≤ 2 * k := by omega
  have hfk : 0 < k.factorial := Nat.factorial_pos k
  have hp : (0:ℝ) < horDen k := by
    have : 0 < 2*k-1 := by omega
    unfold horDen
    positivity
  have he : (scale:ℝ) * b k = signC k * ((horNum k:ℝ) / horDen k) := by
    unfold b c aa horNum horDen
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hk2]
    push_cast
    rw [div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,← mul_sub,abs_mul,show |signC k| = 1 by simp [signC,abs_pow],one_mul]
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr hr))]
  linarith only [(div_le_iff₀ hp).mpr hs]
def horLoop (add sub:ℕ → ℕ → ℕ) (F:ℕ → ℕ) (n:ℕ):ℕ :=
  Nat.rec (motive := fun _ => ℕ) offset
    (fun i r => F ((if (26-i)/2%2 = 0 then add else sub) r (horCoeff (26-i)))) n
set_option maxRecDepth 4000 in
theorem hor_expand (add sub:ℕ → ℕ → ℕ) (F:ℕ → ℕ) :
    horLoop add sub F 26 =
      (let r := offset
       let r := F (sub r 2)
       let r := F (add r 9)
       let r := F (add r 40)
       let r := F (sub r 170)
       let r := F (sub r 682)
       let r := F (add r 2627)
       let r := F (add r 9691)
       let r := F (sub r 34229)
       let r := F (sub r 115501)
       let r := F (add r 371583)
       let r := F (add r 1137120)
       let r := F (sub r 3301711)
       let r := F (sub r 9070850)
       let r := F (add r 23507400)
       let r := F (add r 57272002)
       let r := F (sub r 130689546)
       let r := F (sub r 278171124)
       let r := F (add r 549786848)
       let r := F (add r 1004077356)
       let r := F (sub r 1685843071)
       let r := F (sub r 2589600521)
       let r := F (add r 3626899967)
       let r := F (add r 4638528144)
       let r := F (sub r 5512226965)
       let r := F (sub r 6579736267)
       let r := F (add r 12566370614)
       r) := by rfl
def horVal (h d:ℕ) (n:ℕ):ℕ :=
  horLoop (· + ·) (· - ·) (fun v => (v * (h * h) + offset * (d*d-h*h)) / (d*d)) n
set_option maxRecDepth 4000 in
theorem hor_decode (h d:ℕ) :
    poly h d = horVal h d 26 + 4 * (lg d - lg h) - 5688600000 := by
  rw [horVal,hor_expand]
  rfl
def horShift (k r:ℕ):ℕ :=
  (if k/2%2 = 0 then (· + ·) else (· - ·)) r (horCoeff k)
lemma hor_next (h d n:ℕ) :
    horVal h d (n+1) =
      (horShift (26-n) (horVal h d n) * (h*h) + offset * (d*d-h*h)) / (d*d) := rfl
def horLow (n:ℕ):ℕ :=
  Nat.rec (motive := fun _ => ℕ) offset (fun i r => r - horCoeff (26-i)) n
lemma hor_guard {n:ℕ} (hn : n ≤ 26) :
    horCoeff (26-n) ≤ horLow n ∧ horLow n ≤ offset ∧ 5688600000 ≤ horLow n := by
  let test := fun i => decide (horCoeff (26-i) ≤ horLow i ∧ horLow i ≤ offset ∧
    5688600000 ≤ horLow i)
  have h : checkAll test 0 27 = true := by unfold test; decide +kernel
  exact of_decide_eq_true (ofCheck h (Nat.zero_le n) (by omega))
lemma hor_lower {h d:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (n:ℕ) (hn : n ≤ 26) :
    horLow n ≤ horVal h d n := by
  have hd : 0 < d := hh.trans hhd
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have hn' := ih (by omega)
    have he : horLow (n+1) = horLow n - horCoeff (26-n) := rfl
    have hs : horLow (n+1) ≤ horShift (26-n) (horVal h d n) := by
      rw [he,horShift]
      split
      · exact (Nat.sub_le _ _).trans (hn'.trans (Nat.le_add_right _ _))
      · exact Nat.sub_le_sub_right hn' _
    rw [hor_next,Nat.le_div_iff_mul_le (by positivity)]
    calc
      _ = horLow (n+1) * (h*h) + horLow (n+1) * (d*d-h*h) := by
        rw [← Nat.mul_add,Nat.add_sub_of_le (Nat.mul_le_mul hhd hhd)]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hs)
        (Nat.mul_le_mul_right _ (hor_guard hn).2.1)
lemma hor_shift_real {h d n:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (hn : n ≤ 26) :
    (horShift (26-n) (horVal h d n):ℝ) =
      (horVal h d n:ℝ) + signC (26-n) * horCoeff (26-n) := by
  simp only [horShift,signC,neg_one_pow_eq_ite,Nat.even_iff]
  split
  · rw [Nat.cast_add,one_mul]
  · rw [Nat.cast_sub ((hor_guard hn).1.trans (hor_lower hh hhd n hn)),neg_one_mul,
      sub_eq_add_neg]
lemma hor_round {h d n:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (hn : n < 26) :
    |(((horVal h d n:ℝ) - offset) + signC (26-n) * horCoeff (26-n)) * ((h:ℝ)/d)^2 -
      ((horVal h d (n+1):ℝ) - offset)| ≤ 1 := by
  have hd : 0 < d := hh.trans hhd
  let a := horShift (26-n) (horVal h d n) * (h*h) + offset * (d*d-h*h)
  have hv : horVal h d (n+1) = a / (d*d) := hor_next h d n
  have he : (((horVal h d n:ℝ) - offset) + signC (26-n) * horCoeff (26-n)) *
      ((h:ℝ)/d)^2 = (a:ℝ) / ((d*d:ℕ):ℝ) - offset := by
    unfold a
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (Nat.mul_le_mul hhd hhd),Nat.cast_mul,Nat.cast_mul,
      hor_shift_real hh hhd hn.le]
    field_simp
    ring
  rw [he,hv,sub_sub_sub_cancel_right,← Nat.floor_div_eq_div (K := ℝ) a (d*d)]
  have hp : 0 ≤ (a:ℝ) / ((d*d:ℕ):ℝ) := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hp))]
  linarith only [Nat.lt_floor_add_one ((a:ℝ) / ((d*d:ℕ):ℝ))]
noncomputable def horTerm (t:ℝ) (i:ℕ):ℝ :=
  (scale:ℝ) * b (i+1) * t^(2*(i+1))
lemma hor_tail {t:ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(scale:ℝ) * pol t - ∑ i ∈ range 26,horTerm t i| ≤ 74 := by
  have he : (scale:ℝ) * pol t = ∑ i ∈ range 100,horTerm t i := by
    simp only [pol,mul_sum,horTerm,mul_assoc]
  rw [he,sum_range_add (n := 26) (m := 74),add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by norm_num)
  intro i hi
  have hidx := mem_range.mp hi
  have hb := hor_coeff_bound (k := 26+i+1) (by omega) (by omega)
  have hzero : horCoeff (26+i+1) = 0 := by
    have h : checkAll (fun j => decide (horCoeff j = 0)) 27 74 = true := by decide +kernel
    exact of_decide_eq_true (ofCheck h (k := 26+i+1) (by omega) (by omega))
  rw [hzero,Nat.cast_zero,mul_zero,sub_zero] at hb
  rw [horTerm,abs_mul,abs_of_nonneg (pow_nonneg ht _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht hu)).trans hb
noncomputable def horApprox (h d n:ℕ):ℝ :=
  (∑ i ∈ range (26-n),horTerm ((h:ℝ)/d) i) +
    ((horVal h d n:ℝ) - offset) * ((h:ℝ)/d)^(2*(26-n))
lemma hor_step {h d n:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (hn : n < 26) :
    |horApprox h d n - horApprox h d (n+1)| ≤ 2 := by
  let t:ℝ := (h:ℝ)/d
  let m := 26-(n+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < d from hh.trans hhd))).mpr
    (Nat.cast_le.mpr hhd)
  have hi : m+1 = 26-n := by unfold m; omega
  have hc := hor_coeff_bound (k := m+1) (by omega) (by omega)
  have hr := hor_round (n := n) hh hhd hn
  rw [← hi] at hr
  let u := ((horVal h d n:ℝ) - offset) + signC (m+1) * horCoeff (m+1)
  let v := (horVal h d (n+1):ℝ) - offset
  have he : horApprox h d n - horApprox h d (n+1) =
      ((scale:ℝ) * b (m+1) - signC (m+1) * horCoeff (m+1)) * t^(2*(m+1)) +
        (u * t^2 - v) * t^(2*m) := by
    unfold horApprox
    rw [← hi,sum_range_succ,show 2*(m+1) = 2*m+2 by omega,pow_add]
    unfold horTerm u v
    change ((∑ i ∈ range m,_) + _ + _) - ((∑ i ∈ range m,_) + _) = _
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (u*t^2 - v),abs_of_nonneg (pow_nonneg ht _),
    abs_of_nonneg (pow_nonneg ht _)]
  have hh₁ := (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht hu (n := 2*(m+1)))).trans hc
  have hh₂ := (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht hu (n := 2*m))).trans hr
  exact (add_le_add hh₁ hh₂).trans_eq (by norm_num)
lemma hor_iter {h d:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (n:ℕ) (hn : n ≤ 26) :
    |(scale:ℝ) * pol ((h:ℝ)/d) - horApprox h d n| ≤ 74 + 2*(n:ℝ) := by
  induction n with
  | zero =>
    have ht : (h:ℝ)/d ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < d from hh.trans hhd))).mpr
      (Nat.cast_le.mpr hhd)
    simp only [horApprox,Nat.sub_zero,show horVal h d 0 = offset by rfl,
      sub_self,zero_mul,add_zero,Nat.cast_zero,mul_zero]
    exact hor_tail (by positivity) ht
  | succ n ih =>
    refine (abs_sub_le _ (horApprox h d n) _).trans ?_
    exact (add_le_add (ih (by omega)) (hor_step hh hhd hn)).trans_eq (by push_cast; ring)
theorem poly_error {h d:ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) (hlog : lg h ≤ lg d) :
    |pol ((h:ℝ)/d) -
      (((poly h d + 5688600000:ℕ):ℝ) - offset - 4 * ((lg d:ℝ)-lg h)) / scale|
      ≤ 0.0001 := by
  have hlo : 5688600000 ≤ horVal h d 26 + 4 * (lg d - lg h) :=
    (hor_guard (n := 26) le_rfl).2.2.trans
      ((hor_lower hh hhd 26 le_rfl).trans (Nat.le_add_right _ _))
  have hr := hor_iter hh hhd 26 le_rfl
  simp only [horApprox,Nat.sub_self,range_zero,sum_empty,mul_zero,pow_zero,mul_one,
    zero_add] at hr
  have hq : (0:ℝ) < scale := by norm_num [scale]
  have hv : (((poly h d + 5688600000:ℕ):ℝ) - offset - 4 * ((lg d:ℝ)-lg h)) =
      (horVal h d 26:ℝ) - offset := by
    rw [hor_decode,Nat.sub_add_cancel hlo,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hlog,
      Nat.cast_ofNat]
    ring
  rw [hv,← div_mul_cancel₀ (pol ((h:ℝ)/d)) hq.ne',div_mul_eq_mul_div,
    ← sub_div,abs_div,abs_of_pos hq,mul_comm _ (scale:ℝ)]
  exact (div_le_iff₀ hq).mpr (hr.trans (by norm_num [scale]))
end NC
namespace NC
open Finset
noncomputable section
lemma i_wave (k:ℕ) : (Complex.I^k).re + (Complex.I^k).im = signC k := by
  have hi : Complex.I^(2*(k/2)) = (signC k:ℂ) := by
    rw [pow_mul,Complex.I_sq]
    simp [signC]
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with hk | hk
  · have he : Complex.I^k = (signC k:ℂ) :=
      (congrArg (fun i:ℕ => Complex.I^i) hk).trans hi
    rw [he,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  · have he : Complex.I^k = (signC k:ℂ) * Complex.I := by
      refine (congrArg (fun i:ℕ => Complex.I^i) hk).trans ?_
      rw [pow_succ,hi]
    simp [he,Complex.mul_re,Complex.mul_im]
def waveZ (t:ℝ):ℂ := ((aa * t^2:ℝ):ℂ) * Complex.I
lemma wave_term (t:ℝ) (k:ℕ) :
    (waveZ t ^ k / k.factorial).re + (waveZ t ^ k / k.factorial).im =
      c k * t^(2*k) := by
  have h : waveZ t ^ k / k.factorial =
      (((aa * t^2)^k / (k.factorial:ℝ):ℝ):ℂ) * Complex.I^k := by
    rw [waveZ,mul_pow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
      div_mul_eq_mul_div]
  rw [h,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,zero_mul,sub_zero,add_zero,← mul_add,i_wave,c,mul_pow,pow_mul]
  ring
lemma wave_exp_error (t:ℝ) :
    |KJ.f aa (t^2) - wave t| ≤
      2 * ‖Complex.exp (waveZ t) - ∑ k ∈ range 101,waveZ t ^ k / k.factorial‖ := by
  let s:ℂ := ∑ k ∈ range 101,waveZ t ^ k / k.factorial
  have hs : s.re + s.im = wave t := by
    unfold s wave
    rw [Complex.re_sum,Complex.im_sum,← sum_add_distrib]
    exact sum_congr rfl fun k _ => wave_term t k
  have he : (Complex.exp (waveZ t)).re + (Complex.exp (waveZ t)).im =
      KJ.f aa (t^2) := by
    rw [waveZ,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    rfl
  let z := Complex.exp (waveZ t) - s
  have h : KJ.f aa (t^2) - wave t = z.re + z.im := by
    rw [← he,← hs]
    dsimp only [z,Complex.sub_re,Complex.sub_im]
    ring
  rw [h,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm z)
    (Complex.abs_im_le_norm z))
lemma wave_factorial :
    (26:ℝ)^100 * 7 / ((101:ℕ).factorial:ℝ) * 2 ≤ 0.0000001 := by
  have h : (26:ℕ)^100 * 7 * 2 * 10000000 ≤ (101:ℕ).factorial := by decide +kernel
  have h' : (26:ℝ)^100 * 7 * 2 * 10000000 ≤ ((101:ℕ).factorial:ℝ) := by
    exact_mod_cast h
  have hp : 0 < ((101:ℕ).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [h']
lemma wave_taylor {t:ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    |KJ.f aa (t^2) - wave t| ≤ 2 * (0.0000001 * t^2) := by
  have ha : 0 < aa := by norm_num [aa]
  have hz : ‖waveZ t‖ = aa * t^2 := by
    rw [waveZ,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      Complex.norm_I,mul_one]
  have hb : ‖waveZ t‖ ≤ 26 := by
    rw [hz]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 2) ha.le).trans ?_
    norm_num [aa]
  have hb' : ‖waveZ t‖ ≤ 7 * t^2 := by
    rw [hz]
    exact mul_le_mul_of_nonneg_right (by norm_num [aa]) (sq_nonneg t)
  have hpow : ‖waveZ t‖^101 ≤ 26^100 * (7 * t^2) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb 100) hb' (norm_nonneg _)
      (by positivity)
  have hz' : ‖waveZ t‖ / ((101:ℕ).succ:ℝ) ≤ 1/2 := by
    norm_num
    linarith
  refine (wave_exp_error t).trans (mul_le_mul_of_nonneg_left
    ((Complex.exp_bound' (n := 101) hz').trans ?_) (by norm_num))
  calc
    _ ≤ 26^100 * (7 * t^2) / ((101:ℕ).factorial:ℝ) * 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
        (by norm_num)
    _ = (26^100 * 7 / ((101:ℕ).factorial:ℝ) * 2) * t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right wave_factorial (sq_nonneg t)
lemma wave_pi_error (t:ℝ) :
    |KJ.f (2*Real.pi) (t^2) - KJ.f aa (t^2)| ≤ 2 * (0.0000001 * t^2) := by
  have ha : |2*Real.pi - aa| ≤ 0.0000001 := by
    unfold aa
    exact abs_le.mpr ⟨by linarith [Real.pi_gt_d20],by linarith [Real.pi_lt_d20]⟩
  have hx : |2*Real.pi*t^2 - aa*t^2| ≤ 0.0000001 * t^2 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  unfold KJ.f
  rw [add_sub_add_comm,two_mul (0.0000001 * t^2)]
  exact (abs_add_le _ _).trans (add_le_add ((Real.abs_cos_sub_cos_le _ _).trans hx)
    ((Real.abs_sin_sub_sin_le _ _).trans hx))
theorem wave_error {t:ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    |KJ.f (2*Real.pi) (t^2) - wave t| ≤ 0.000001 * t^2 := by
  refine (abs_sub_le _ (KJ.f aa (t^2)) _).trans ?_
  linarith [wave_pi_error t,wave_taylor ht ht',sq_nonneg t]
end
end NC
namespace NC
open Filter Finset
open scoped Topology
noncomputable section
def slopeTerm (i:ℕ) (t:ℝ):ℝ :=
  4 * c (i+1) / (2 * (i:ℝ) + 1) * t ^ (2*i+1)
def polSlope (t:ℝ):ℝ := ∑ i ∈ range 100,slopeTerm i t
def modelSlope (t:ℝ):ℝ := (-4) / t + polSlope t
lemma slopeTerm_coeff (i:ℕ) (t:ℝ) :
    b (i+1) * (((2 * (i+1):ℕ):ℝ) * t ^ (2*(i+1)-1)) = slopeTerm i t := by
  rw [show 2*(i+1)-1 = 2*i+1 by omega,b,slopeTerm]
  push_cast
  rw [show (2:ℝ) * ((i:ℝ)+1)-1 = 2*(i:ℝ)+1 by ring]
  field_simp
  ring
lemma slopeTerm_second (i:ℕ) (t:ℝ) :
    4 * c (i+1) / (2 * (i:ℝ) + 1) * (((2*i+1:ℕ):ℝ) * t ^ (2*i+1-1)) =
      4 * c (i+1) * t ^ (2*i) := by
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
lemma wave_div {t:ℝ} (ht : 0 < t) :
    4 / t^2 + (∑ i ∈ range 100,4 * c (i+1) * t^(2*i)) = 4 * wave t / t^2 := by
  have hc : c 0 = 1 := by simp [c,signC]
  rw [wave,sum_range_succ' _ 100,hc,Nat.mul_zero,pow_zero,one_mul]
  apply (eq_div_iff (pow_ne_zero 2 ht.ne')).mpr
  rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne'),add_comm,mul_add,mul_one]
  refine congrArg (fun z => z + 4) ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*(i+1) = 2*i+2 by omega,pow_add]
  ring
lemma deriv_pol (t:ℝ) : HasDerivAt pol (polSlope t) t := by
  unfold pol polSlope
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((hasDerivAt_pow (2*(i+1)) t).const_mul (b (i+1))).congr_deriv (slopeTerm_coeff i t)
lemma deriv_polSlope (t:ℝ) :
    HasDerivAt polSlope (∑ i ∈ range 100,4*c (i+1)*t^(2*i)) t := by
  unfold polSlope
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((hasDerivAt_pow (2*i+1) t).const_mul (4*c (i+1)/(2*(i:ℝ)+1))).congr_deriv
    (slopeTerm_second i t)
theorem deriv_model {t:ℝ} (ht : 0 < t) : HasDerivAt model (modelSlope t) t := by
  have hl : HasDerivAt (fun x:ℝ => -5.6886 - 4*Real.log x) ((-4)/t) t := by
    refine (((Real.hasDerivAt_log ht.ne').const_mul 4).const_sub (-5.6886)).congr_deriv ?_
    rw [div_eq_mul_inv,neg_mul]
  exact hl.fun_add (deriv_pol t)
theorem deriv_modelSlope {t:ℝ} (ht : 0 < t) :
    HasDerivAt modelSlope (4 * wave t / t^2) t := by
  have hl : HasDerivAt (fun x:ℝ => (-4) / x) (4 / t^2) t := by
    refine ((hasDerivAt_const t (-4:ℝ)).fun_div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
    ring
  exact (hl.fun_add (deriv_polSlope t)).congr_deriv (wave_div ht)
theorem modelSlope_lim :
    Tendsto (fun t:ℝ => modelSlope t + 4/t) (𝓝[>] 0) (𝓝 0) := by
  have h0 : polSlope 0 = 0 := by
    unfold polSlope
    exact sum_eq_zero fun i _ => by simp [slopeTerm]
  have h := (deriv_polSlope 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [h0] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change polSlope t = modelSlope t + 4/t
  rw [modelSlope,neg_div,add_comm (- (4/t)),add_assoc,neg_add_cancel,add_zero]
end
end NC
namespace NC
open Filter Set
open scoped Topology
noncomputable section
theorem slope_start :
    Tendsto (fun t => KJ.slope t - modelSlope t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hs : HasDerivAt (fun t:ℝ => t^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 2
  have hh : HasDerivAt (fun t:ℝ => KJ.f (2*Real.pi) (t^2)) 0 0 := by
    simpa [Function.comp_def] using (KJ.deriv_f (2*Real.pi) ((0:ℝ)^2)).comp 0 hs
  have hz : KJ.f (2*Real.pi) (0^2) = 1 := by simp [KJ.f]
  have hq := hh.tendsto_slope_zero_right
  simp only [zero_add,hz,smul_eq_mul] at hq
  have hp : Continuous (fun t:ℝ => KJ.g (2*Real.pi) (t^2)) := by unfold KJ.g; fun_prop
  have hg : Tendsto KJ.fresG (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt KJ.fresG 0 :=
      (hp.integral_hasStrictDerivAt 0 0).hasDerivAt.continuousAt
    have h₀ := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show KJ.fresG 0 = 0 by simp [KJ.fresG]] at h₀
  have h := (((hq.const_mul (-4)).sub (hg.const_mul (8*(2*Real.pi)))).sub modelSlope_lim)
  simp only [mul_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [KJ.slope,div_eq_mul_inv]
  ring
theorem slope_close {t:ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    |KJ.slope t - modelSlope t| ≤ 0.00001 := by
  have hd : ∀ u:ℝ,0 < u → HasDerivAt (fun z => KJ.slope z - modelSlope z)
      (4*KJ.f (2*Real.pi) (u^2)/u^2 - 4*wave u/u^2) u :=
    fun _ hu => (KJ.deriv_slope hu).fun_sub (deriv_modelSlope hu)
  have hlim := ((tendsto_const_nhds (x := KJ.slope t - modelSlope t)).sub slope_start).abs
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with x hx hx'
  have h0 : 0 < x := hx
  have hxt : x ≤ t := le_of_lt hx'
  have hb : ∀ u ∈ Icc x t,
      |4*KJ.f (2*Real.pi) (u^2)/u^2 - 4*wave u/u^2| ≤ -(-0.000004) := by
    intro u hu
    have hu0 := h0.trans_le hu.1
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_nonneg (sq_nonneg u),
      abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by positivity)]
    linarith [wave_error hu0 (hu.2.trans ht')]
  have ha : ∀ u ∈ Icc x t,HasDerivAt (fun z => -0.000004 * z) (-0.000004) u :=
    fun _ _ => hasDerivAt_const_mul _
  exact (KJ.bounded_by_decrease hxt (fun u hu => hd u (h0.trans_le hu.1)) ha hb).trans
    (by linarith)
theorem profile {t:ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    |(SJ.J 2 - model 2) - (SJ.J t - model t)| ≤ 0.00004 := by
  refine le_of_tendsto (((KJ.shifted_limit (by norm_num : (0:ℝ) < 2)).sub_const
    (model 2)).sub ((KJ.shifted_limit ht).sub_const (model t))).abs ?_
  filter_upwards [KJ.slope_lim 0.00001 (by norm_num),
    eventually_ge_atTop (2^2:ℝ)] with R hR hr
  have hh : ∀ u ∈ Icc t 2,HasDerivAt (fun z => KJ.shifted R z - model z)
      (-2*KJ.tailI u R - modelSlope u) u := by
    intro u hu
    have up := ht.trans_le hu.1
    exact (KJ.deriv_shifted up ((pow_le_pow_left₀ up.le hu.2 2).trans hr)).fun_sub
      (deriv_model up)
  have hb : ∀ u ∈ Icc t 2,|-2*KJ.tailI u R - modelSlope u| ≤ -(-0.00002) := by
    intro u hu
    have up := ht.trans_le hu.1
    refine (abs_sub_le _ (KJ.slope u) _).trans ?_
    linarith [hR u up hu.2,slope_close up hu.2]
  have ha : ∀ u ∈ Icc t 2,HasDerivAt (fun z => -0.00002 * z) (-0.00002) u :=
    fun _ _ => hasDerivAt_const_mul _
  exact (KJ.bounded_by_decrease ht' hh ha hb).trans (by linarith)
theorem kernel_model {t:ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    |SJ.J t - model t| ≤ 0.007 := by
  have h := KJ.kernel_bound 2 (by norm_num)
  have ha := anchor
  have he := profile ht ht'
  unfold model at he ⊢
  rw [abs_le] at h ha he ⊢
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
theorem grid_model {h d:ℕ} (hh : 1 ≤ h) (he : h ≤ d) (hd : d ≤ 501) :
    |model ((h:ℝ)/d) - grid h d| ≤ 0.002 := by
  have hp := poly_error hh he (lg_mono hh he hd)
  have hl := lg_approx hh (he.trans hd)
  have hl' := lg_approx (hh.trans he) hd
  have hd0 : 0 < d := by omega
  rw [model,Real.log_div (by positivity) (by positivity),grid]
  rw [abs_le] at hp hl hl' ⊢
  push_cast at hp
  norm_num only [offset,scale,Nat.cast_ofNat] at hp hl hl' ⊢
  constructor <;> linarith
theorem grid_verified : SJ.ApproxBound grid := by
  intro h d hh he hd
  have hd0 : 0 < d := by omega
  have h2 : (h:ℝ)/d ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by
    have : (h:ℝ) ≤ d := by exact_mod_cast he
    linarith)
  refine (abs_sub_le _ (model ((h:ℝ)/d)) _).trans ?_
  linarith [kernel_model (by positivity) h2,grid_model hh he hd]
end
end NC
namespace NC
open Finset Filter
open scoped Topology
theorem negative : SJ.K < 0 :=
  SJ.K_neg_of_integrals KJ.kernel_bound (KJ.unit_mass KJ.fresnel)
    KJ.variation grid grid_verified finite_certificate
end NC
namespace DJ
open Filter
open scoped Topology
theorem from_cubic {δ:ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ X:ℕ in atTop,completedAvg cubicWeight X ≤ (X:ℝ)^3 * (-δ * Real.sqrt X)) :
    ¬ (type_of% @OMA.S_mo_438479.main) :=
  disproof_of_frequent (by positivity : 0 < δ/4) (freq_of_completed_cubic hδ h)
end DJ
namespace SJ
open Finset
lemma avg_multiples (H r:ℕ) : ((Icc 1 H).filter (fun k => r ∣ k)).card = H / r := by
  rw [← Nat.card_multiples']
  congr 1
  ext k
  simp only [mem_filter,mem_Icc,mem_range]
  omega
lemma avg_majorant {H:ℕ} (hH : 1 ≤ H) (s : Finset ℕ)
    (hs : ∀ r ∈ s,Odd r) :
    (∑ r ∈ s,if r ≤ H then (r:ℝ)⁻¹ else (H:ℝ) * (1 / (r:ℝ)^2)) ≤
      1 + Real.log H + 1 := by
  rw [← sum_filter_add_sum_filter_not s (fun r => r ≤ H)]
  apply add_le_add
  · refine le_trans ?_ (OH.upper (x := H) (N := H) (by exact_mod_cast hH) (by simp))
    rw [OH.oddH]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (s := s.filter (fun r => r ≤ H)) ?_ (fun _ _ _ => by positivity))
    · refine sum_le_sum fun r hr => ?_
      rw [if_pos (mem_filter.mp hr).2]
    · intro r hr
      obtain ⟨hm,hle⟩ := mem_filter.mp hr
      have ho := hs r hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ho.pos,hle⟩,ho⟩
  · let X := s.sup id
    have ht := mul_le_mul_of_nonneg_left (OH.tail (X := X) hH) (Nat.cast_nonneg (α := ℝ) H)
    rw [mul_one_div,div_self (by positivity),mul_sum] at ht
    refine le_trans ?_ ht
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (s := s.filter (fun r => ¬r ≤ H)) ?_ (fun _ _ _ => by positivity))
    · refine sum_le_sum fun r hr => ?_
      rw [if_neg (mem_filter.mp hr).2]
    · intro r hr
      obtain ⟨hm,hle⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hle,le_sup (f := id) hm⟩,hs r hm⟩
lemma rho_count_error {d H:ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    {s : Finset ℕ} (hs : s ⊆ Icc 1 H) {u:ℝ} (hu : 0 ≤ u) (hu' : u ≤ H)
    (hmult : ∀ r:ℕ,Odd r → |(((s.filter (fun h => r ∣ h)).card:ℝ) - u / r)| ≤ 1) :
    |(∑ h ∈ s,rho (d*h)) - u * A d| ≤ 3 + Real.log H := by
  let T := (primes d H).powerset
  let count := fun r:ℕ => ((s.filter (fun h => r ∣ h)).card:ℝ)
  have hs' : (∑ h ∈ s,rho (d*h)) = rho d * ∑ t ∈ T,count (prodN t) * W t := by
    calc
      _ = rho d * ∑ h ∈ s,∑ t ∈ T,if prodN t ∣ h then W t else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun h hh => ?_
        obtain ⟨hp,hle⟩ := mem_Icc.mp (hs hh)
        rw [← dens_eq (by omega : d ≠ 0) (by omega : h ≠ 0) hle,dens_expand d H h (by omega)]
      _ = _ := by
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (∑ h ∈ s,rho (d*h)) - u * Ap d H =
      rho d * ∑ t ∈ T,(count (prodN t) - u / prodN t) * W t := by
    rw [hs',Ap_expand,mul_left_comm u,← mul_sub,mul_sum,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun t _ => by ring
  have hprod : Set.InjOn prodN (T : Set (Finset ℕ)) := by
    intro t ht v hv heq
    exact (prodN_pf ht).symm.trans ((congrArg Nat.primeFactors heq).trans (prodN_pf hv))
  have hbound := avg_majorant hH (T.image prodN) (by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    exact prodN_odd ht)
  rw [sum_image hprod] at hbound
  have hmain : |(∑ h ∈ s,rho (d*h)) - u * Ap d H| ≤ 1 + Real.log H + 1 := by
    rw [he,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (rho_mem d).1]; exact (rho_mem d).2)).trans ?_
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hbound)
    refine sum_le_sum fun t ht => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (W_bound ht) (abs_nonneg _)).trans ?_
    by_cases hr : prodN t ≤ H
    · rw [if_pos hr,one_div]
      exact mul_le_of_le_one_left (by positivity) (hmult _ (prodN_odd ht))
    · have hzero : count (prodN t) = 0 := by
        have hempty : s.filter (fun h => prodN t ∣ h) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro h hh
          obtain ⟨hs0,hdiv⟩ := mem_filter.mp hh
          obtain ⟨hp,hle⟩ := mem_Icc.mp (hs hs0)
          exact hr ((Nat.le_of_dvd hp hdiv).trans hle)
        simp [count,hempty]
      rw [if_neg hr,hzero,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ u / prodN t)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ 1 / (prodN t:ℝ)^2))
      exact le_of_eq (by ring)
  have herr : |u * Ap d H - u * A d| ≤ 1 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hu,abs_sub_comm]
    refine (mul_le_mul hu' (Ap_error d H) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one_div,div_le_one (by positivity)]
    linarith
  exact (abs_sub_le _ (u * Ap d H) _).trans (by linarith)
theorem rho_average {d H:ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    |(∑ h ∈ Icc 1 H,rho (d*h)) - (H:ℝ) * A d| ≤ 3 + Real.log H := by
  refine rho_count_error hd hH (Subset.refl _) (Nat.cast_nonneg _) le_rfl ?_
  intro r hr
  rw [avg_multiples,abs_sub_comm]
  exact NC.raw_floor hr.pos
lemma avg_floor_lower (H r:ℕ) (hr : 0 < r) :
    ((H / r:ℕ):ℝ) ≤ (H:ℝ) / r := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hr)]
  exact_mod_cast Nat.div_mul_le_self H r
lemma avg_odd_count (H r:ℕ) (hr : Odd r) :
    |((((Icc 1 H).filter Odd).filter (fun k => r ∣ k)).card:ℝ) - (H:ℝ)/2 / r| ≤ 1 := by
  have hc := card_filter_add_card_filter_not (s := (Icc 1 H).filter (fun k => r ∣ k)) Odd
  have he : ((Icc 1 H).filter (fun k => r ∣ k)).filter (fun k => ¬ Odd k) =
      (Icc 1 H).filter (fun k => 2*r ∣ k) := by
    ext k
    simp only [mem_filter,Nat.not_odd_iff,← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.1.1,(Nat.coprime_two_left.mpr hr).mul_dvd_of_dvd_of_dvd h.2 h.1.2⟩,
      fun h => ⟨⟨h.1,dvd_of_mul_left_dvd h.2⟩,dvd_of_mul_right_dvd h.2⟩⟩
  have ho : ((Icc 1 H).filter (fun k => r ∣ k)).filter Odd =
      ((Icc 1 H).filter Odd).filter (fun k => r ∣ k) := by
    ext k
    simp only [mem_filter]
    tauto
  rw [he,ho,avg_multiples,avg_multiples] at hc
  have hc' := congrArg (fun n:ℕ => (n:ℝ)) hc
  simp only [Nat.cast_add] at hc'
  have hr2 : 0 < 2*r := Nat.mul_pos (by decide) hr.pos
  have h₁ := avg_floor_lower H r hr.pos
  have h₂ := avg_floor_lower H (2*r) hr2
  have h₃ := (abs_le.mp (NC.raw_floor (x := H) hr.pos)).2
  have h₄ := (abs_le.mp (NC.raw_floor (x := H) hr2)).2
  have hx : (H:ℝ) / ((2*r:ℕ):ℝ) = (H:ℝ) / 2 / r := by rw [Nat.cast_mul,Nat.cast_ofNat,div_div]
  have hy : (H:ℝ) / r = 2 * ((H:ℝ) / 2 / r) := by ring
  apply abs_le.mpr
  constructor <;> linarith
theorem rho_average_odd {d H:ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    |(∑ h ∈ (Icc 1 H).filter Odd,rho (d*h)) - ((H:ℝ)/2) * A d| ≤ 3 + Real.log H := by
  exact rho_count_error hd hH (filter_subset _ _) (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) H]) (avg_odd_count H)
end SJ
namespace GS
open Finset Complex
noncomputable section
def psi (n:ℕ) [NeZero n] : AddChar (ZMod n) ℂ :=
  AddChar.zmodChar n (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
theorem psi_prim (n:ℕ) [NeZero n] : (psi n).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root n (Complex.isPrimitiveRoot_exp n (NeZero.ne n))
theorem psi_nat {n:ℕ} [NeZero n] (k:ℕ) :
    psi n (k : ZMod n) = Complex.exp (2 * (Real.pi:ℂ) * Complex.I / n) ^ k :=
  AddChar.zmodChar_apply' _ k
def tau (n:ℕ) [NeZero n] (u : ZMod n):ℂ :=
  ∑ x : ZMod n,psi n (u*x^2)
end
end GS
namespace GS
open Finset
noncomputable section
def roots (n:ℕ) [NeZero n] (a:ℤ):ℤ :=
  ∑ x : ZMod n,if x^2 = (a : ZMod n) then (1:ℤ) else 0
def jacobiAF (a:ℤ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d = 0 then 0 else jacobiSym a d,by simp⟩
theorem jacobiAF_multiplicative (a:ℤ) : (jacobiAF a).IsMultiplicative := by
  constructor
  · change (if (1:ℕ) = 0 then 0 else jacobiSym a 1) = 1
    simp [jacobiSym.one_right]
  intro m n _
  change (if m*n = 0 then 0 else jacobiSym a (m*n)) =
    (if m = 0 then 0 else jacobiSym a m) * (if n = 0 then 0 else jacobiSym a n)
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg (mul_ne_zero hm hn),if_neg hm,if_neg hn,jacobiSym.mul_right' a hm hn]
theorem jacobiAF_zeta (a:ℤ) (n:ℕ) :
    (jacobiAF a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      ∑ d ∈ n.divisors,jacobiSym a d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_congr rfl fun d hd => ?_
  exact if_neg (Nat.pos_of_mem_divisors hd).ne'
theorem divisor_char_mul (a:ℤ) {m n:ℕ} (hc : m.Coprime n) :
    (∑ d ∈ (m*n).divisors,jacobiSym a d) =
      (∑ d ∈ m.divisors,jacobiSym a d) * ∑ d ∈ n.divisors,jacobiSym a d := by
  rw [← jacobiAF_zeta,← jacobiAF_zeta,← jacobiAF_zeta]
  exact ((jacobiAF_multiplicative a).mul ArithmeticFunction.isMultiplicative_zeta.natCast).2 hc
theorem roots_prime (p:ℕ) [NeZero p] (hp : p.Prime) (ho : Odd p) (a:ℤ) :
    roots p a = ∑ d ∈ p.divisors,jacobiSym a d := by
  let : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.card_sqrts p (by exact ne_of_gt (hp.odd_iff.mp ho)) a
  rw [Set.toFinset_ofPred,jacobiSym.legendreSym.to_jacobiSym] at h
  rw [roots,sum_boole,h,hp.divisors,sum_pair hp.one_lt.ne,jacobiSym.one_right,add_comm]
theorem roots_mul (a:ℤ) {m n:ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    roots (m*n) a = roots m a * roots n a := by
  let e := ZMod.chineseRemainder hc
  let F (xy : ZMod m × ZMod n):ℤ :=
    (if xy.1^2 = (a : ZMod m) then 1 else 0) * (if xy.2^2 = (a : ZMod n) then 1 else 0)
  have he : roots (m*n) a = ∑ xy,F xy := by
    apply Fintype.sum_equiv e.toEquiv _ F
    intro x
    have hx : x ^ 2 = (a : ZMod (m*n)) ↔
        (e x).1^2 = (a : ZMod m) ∧ (e x).2^2 = (a : ZMod n) := by
      rw [← e.injective.eq_iff,map_pow,map_intCast,Prod.ext_iff]
      simp [sq]
    change (if x^2 = (a : ZMod (m*n)) then (1:ℤ) else 0) = F (e x)
    simp only [F,hx,ite_mul,one_mul,zero_mul,ite_and]
  rw [he,Fintype.sum_prod_type,roots,roots,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
theorem root_count (a:ℤ) {n:ℕ} [hn : NeZero n] (ho : Odd n) (hs : Squarefree n) :
    roots n a = ∑ d ∈ n.divisors,jacobiSym a d := by
  revert hn
  induction n using induction_on_primes with
  | zero => intro _; exact (hs.ne_zero rfl).elim
  | one =>
    intro _
    simp [roots,Subsingleton.elim ((a : ZMod 1)) 0,jacobiSym.one_right]
    exact Subsingleton.elim _ _
  | prime_mul p m hp ih =>
    intro _
    have hm : NeZero m := ⟨hs.of_mul_right.ne_zero⟩
    have hpp : NeZero p := ⟨hp.ne_zero⟩
    have hc := Nat.coprime_of_squarefree_mul hs
    obtain ⟨hop,hom⟩ := Nat.odd_mul.mp ho
    rw [roots_mul a hc,divisor_char_mul a hc,roots_prime p hp hop,ih hom hs.of_mul_right]
variable {n:ℕ} [NeZero n]
theorem sum_by_roots (F : ZMod n → ℂ) :
    (∑ x : ZMod n,F (x^2)) =
      ∑ y : ZMod n,(roots n y.val:ℂ) * F y := by
  simp only [roots,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_sum,sum_mul]
  rw [sum_comm (s := (univ : Finset (ZMod n))) (t := univ)]
  symm
  refine sum_congr rfl fun x _ => ?_
  simp only [apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
theorem jacobi_shift {d:ℕ} (hd : d ∣ n) (y : ZMod n) :
    jacobiSym ((y + (d : ZMod n)).val:ℤ) d = jacobiSym (y.val:ℤ) d := by
  apply CJ.jacobi_congr
  apply Nat.ModEq.trans (Nat.ModEq.of_dvd hd ((ZMod.natCast_eq_natCast_iff _ _ _).mp
    (show (((y+(d:ZMod n)).val:ℕ) : ZMod n) = ((d + y.val:ℕ) : ZMod n) by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_comm])))
  exact Nat.add_modEq_right_iff.mpr (dvd_refl _)
theorem proper_sum {d:ℕ} (hd : d ∣ n) (hne : d ≠ n) (u : ZMod n) (hu : IsUnit u) :
    (∑ y : ZMod n,(jacobiSym (y.val:ℤ) d:ℂ) * psi n (u*y)) = 0 := by
  let F := fun y : ZMod n => (jacobiSym (y.val:ℤ) d:ℂ) * psi n (u*y)
  have hpsi : psi n (u * (d : ZMod n)) ≠ 1 := by
    intro h
    have he := ((psi_prim n).zmod_char_eq_one_iff n _).mp h
    have hd0 : (d : ZMod n) = 0 := hu.mul_left_cancel (by rw [he,mul_zero])
    exact hne (Nat.dvd_antisymm hd ((ZMod.natCast_eq_zero_iff _ _).mp hd0))
  have hshift : (∑ y,F y) * psi n (u * (d : ZMod n)) = ∑ y,F y := by
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (d : ZMod n)) _ F
    intro y
    change F y * _ = F (y + d)
    simp only [F,jacobi_shift hd,mul_add,AddChar.map_add_eq_mul,mul_assoc]
  have hz : (∑ y,F y) * (psi n (u * (d : ZMod n)) - 1) = 0 := by
    rw [mul_sub,hshift,mul_one,sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hpsi)
theorem tau_eq (ho : Odd n) (hs : Squarefree n) (u : ZMod n) (hu : IsUnit u) :
    tau n u = ∑ y : ZMod n,(jacobiSym (y.val:ℤ) n:ℂ) * psi n (u*y) := by
  rw [tau,sum_by_roots (fun y => psi n (u*y))]
  simp only [root_count _ ho hs,Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_eq_single_of_mem n (Nat.mem_divisors_self n (NeZero.ne n))
    (fun d hd hne => proper_sum (Nat.dvd_of_mem_divisors hd) hne u hu)
theorem tau_inv (ho : Odd n) (hs : Squarefree n) (u : ZMod n) (v:ℕ)
    (hu : (v : ZMod n) * u = 1) :
    tau n u = (jacobiSym (v:ℤ) n:ℂ) * tau n 1 := by
  have huv : u * (v : ZMod n) = 1 := (mul_comm _ _).trans hu
  let e : ZMod n ≃ ZMod n :=
    ⟨fun y => v * y,fun x => u * x,
      fun y => by dsimp only; rw [← mul_assoc,huv,one_mul],
      fun x => by dsimp only; rw [← mul_assoc,hu,one_mul]⟩
  rw [tau_eq ho hs u (IsUnit.of_mul_eq_one_right _ hu),tau_eq ho hs 1 isUnit_one,mul_sum]
  symm
  apply Fintype.sum_equiv e
  intro y
  have hm : (e y).val ≡ v * y.val [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rfl
  have hy : u * e y = y := by change u * ((v:ZMod n)*y) = y; rw [← mul_assoc,huv,one_mul]
  rw [CJ.jacobi_congr hm,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul,hy,one_mul,mul_assoc]
theorem tau_half (ho : Odd n) (hs : Squarefree n) (u : ZMod n) (hu : 2*u = 1) :
    tau n u = (jacobiSym 2 n:ℂ) * tau n 1 := by
  simpa using tau_inv ho hs u 2 (by simpa using hu)
end
end GS
namespace GS
open Finset
noncomputable section
theorem tau_orthogonal {n:ℕ} [NeZero n] (t : ZMod n) :
    (∑ y : ZMod n,psi n (t*y)) = if t = 0 then (n:ℂ) else 0 := by
  by_cases ht : t = 0
  · simp only [ht,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,
      ZMod.card,nsmul_eq_mul,mul_one,if_true]
  · rw [if_neg ht]
    exact AddChar.sum_eq_zero_of_ne_one (psi_prim n ht)
theorem tau_mul_neg {n:ℕ} [NeZero n] {u : ZMod n} (hu : 2*u = 1) :
    tau n u * tau n (-u) = (n:ℂ) := by
  rw [tau,tau,mul_sum]
  calc
    _ = ∑ y : ZMod n,∑ t : ZMod n,psi n (u*t^2) * psi n (t*y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul,← Equiv.sum_comp (Equiv.addRight y)
        (fun x : ZMod n => psi n (u*x^2) * psi n (-u*y^2))]
      refine sum_congr rfl fun t _ => ?_
      rw [show (Equiv.addRight y) t = t+y from rfl,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      apply congrArg (psi n)
      calc
        _ = u*t^2 + (2*u)*t*y := by ring
        _ = _ := by rw [hu,one_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum,tau_orthogonal,mul_ite,mul_zero,sum_ite_eq',
        mem_univ,if_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,AddChar.map_zero_eq_one,one_mul]
theorem tau_sq_of_neg {n:ℕ} [NeZero n] {u : ZMod n} (hu : 2*u = 1)
    (h : tau n (-u) = (-1:ℂ)^(n/2)*tau n u) :
    tau n u ^ 2 = (-1:ℂ)^(n/2) * n := by
  have he : ((-1:ℂ)^(n/2))^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  calc
    _ = ((-1:ℂ)^(n/2))^2 * tau n u ^ 2 := by rw [he,one_mul]
    _ = (-1:ℂ)^(n/2) * (tau n u * tau n (-u)) := by rw [h]; ring
    _ = _ := by rw [tau_mul_neg hu]
theorem jacobi_neg_val {n:ℕ} [NeZero n] (hn : Odd n) (y : ZMod n) :
    (jacobiSym ((-y).val:ℤ) n:ℂ) =
      (-1:ℂ)^(n/2) * (jacobiSym (y.val:ℤ) n:ℂ) := by
  have h : ((-y).val:ℤ) ≡ -(y.val:ℤ) [ZMOD (n:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
    simp only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [jacobiSym.mod_left' h,jacobiSym.neg _ hn,ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn)]
  push_cast
  rfl
theorem tau_sq_of_bridge {n:ℕ} [NeZero n] (hn : Odd n) {u : ZMod n} (hu : 2*u = 1)
    (hbridge : ∀ v : ZMod n,IsUnit v →
      tau n v = ∑ y : ZMod n,(jacobiSym (y.val:ℤ) n:ℂ) * psi n (v*y)) :
    tau n u ^ 2 = (-1:ℂ)^(n/2) * n := by
  apply tau_sq_of_neg hu
  have hunit : IsUnit u := IsUnit.of_mul_eq_one_right _ hu
  rw [hbridge _ hunit.neg,hbridge _ hunit,← Equiv.sum_comp (Equiv.neg (ZMod n))
    (fun y : ZMod n => (jacobiSym (y.val:ℤ) n:ℂ) * psi n (-u*y)),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Equiv.neg_apply,jacobi_neg_val hn,neg_mul_neg,mul_assoc]
theorem tau_sq {n:ℕ} [NeZero n] (hn : Odd n) (hs : Squarefree n)
    {u : ZMod n} (hu : 2*u = 1) :
    tau n u ^ 2 = (-1:ℂ)^(n/2) * n :=
  tau_sq_of_bridge hn hu (tau_eq hn hs)
end
end GS
namespace GS
open Finset Complex
open scoped Matrix ComplexConjugate
noncomputable section
variable {n:ℕ} [NeZero n]
def zeta (n:ℕ):ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / n)
def angle (n i:ℕ):ℝ := Real.pi * i / n
def root (n i:ℕ):ℂ := Complex.exp ((angle n i:ℂ) * Complex.I)
def size (n i j:ℕ):ℝ := 2 * Real.sin (angle n j - angle n i)
def F (n:ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of (fun x y => psi n (x * y))
def D (n:ℕ) [NeZero n] (u : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal (fun x => psi n (u*x^2))
theorem root_sq (n i:ℕ) : root n i ^ 2 = zeta n ^ i := by
  unfold root angle zeta
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring
theorem size_pos {i j:ℕ} (h : i < j) (h' : j < n) : 0 < size n i j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h₁ : (i:ℝ) < j := by exact_mod_cast h
  have h₂ : (j:ℝ) < n := by exact_mod_cast h'
  have hp := Real.pi_pos
  unfold size angle
  apply mul_pos two_pos
  rw [← sub_div,← mul_sub]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos hp (sub_pos.mpr h₁)) hn
  · exact (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left
      ((sub_le_self _ (Nat.cast_nonneg _)).trans_lt h₂) hp)
theorem root_diff (n i j:ℕ) :
    zeta n ^ j - zeta n ^ i =
      (Complex.I * root n j * root n i) * (size n i j:ℂ) := by
  rw [← root_sq,← root_sq]
  unfold root size
  have h (a b:ℂ) : Complex.exp (a * Complex.I) ^ 2 - Complex.exp (b * Complex.I) ^ 2 =
      Complex.I * Complex.exp (a * Complex.I) * Complex.exp (b * Complex.I) *
        (2 * Complex.sin (a-b)) := by
    have hx : Complex.exp (a * Complex.I) ^ 2 - Complex.exp (b * Complex.I) ^ 2 =
        (Complex.exp (a * Complex.I) * Complex.exp (b * Complex.I)) *
        (Complex.exp ((a-b)*Complex.I) - Complex.exp ((-(a-b))*Complex.I)) := by
      rw [mul_sub,sq,sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,
        ← Complex.exp_add,← Complex.exp_add]
      congr 2 <;> ring
    rw [hx,Complex.exp_mul_I (a-b),Complex.exp_mul_I (-(a-b)),
      Complex.cos_neg,Complex.sin_neg]
    ring
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sin,Complex.ofReal_sub,h]
omit [NeZero n] in
lemma prod_above (v : Fin n → ℂ) :
    (∏ i : Fin n,∏ j ∈ Ioi i,v j) = ∏ j,v j ^ (j:ℕ) := by
  have hu (i : Fin n) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  have hl (j : Fin n) : Iio j = univ.filter (fun i => i < j) := by ext; simp
  simp_rw [hu,prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_filter,← hl,prod_const,Fin.card_Iio]
omit [NeZero n] in
lemma odd_count (hn : Odd n) :
    (∑ i : Fin n,(i:ℕ)) = n * (n / 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k),sum_range_id]
  have he : n - 1 = 2 * (n/2) := by rw [Nat.odd_iff] at hn; omega
  rw [he,mul_left_comm,Nat.mul_div_cancel_left _ two_pos]
lemma phase (hn : Odd n) :
    (∏ i : Fin n,∏ j ∈ Ioi i,Complex.I * root n j * root n i) =
      Complex.I ^ (n * (n/2)) := by
  have he : n - 1 = 2 * (n/2) := by rw [Nat.odd_iff] at hn; omega
  simp_rw [prod_mul_distrib]
  rw [prod_above (fun _ => Complex.I),prod_above (fun j => root n j),
    prod_pow_eq_pow_sum,odd_count hn,mul_assoc,← prod_mul_distrib]
  have hv (i : Fin n) :
      root n i ^ (i:ℕ) * ∏ _j ∈ Ioi i,root n i = (zeta n ^ i.val) ^ (n/2) := by
    rw [prod_const,Fin.card_Ioi,← pow_add,show i.val+(n-1-i.val) = n-1 by omega,
      he,pow_mul,root_sq]
  simp_rw [hv]
  rw [prod_pow]
  rw [prod_pow_eq_pow_sum,odd_count hn,pow_mul (zeta n),show zeta n ^ n = 1 from
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one,one_pow,one_pow,mul_one]
def posProd (n:ℕ):ℝ := ∏ i : Fin n,∏ j ∈ Ioi i,size n i j
theorem posProd_pos (n:ℕ) [NeZero n] : 0 < posProd n := by
  exact prod_pos fun i _ => prod_pos fun j hj =>
    size_pos (show i < j from mem_Ioi.mp hj) j.isLt
theorem F_as_vandermonde (n:ℕ) [NeZero n] :
    (F n).submatrix (ZMod.finEquiv n) (ZMod.finEquiv n) =
      Matrix.vandermonde (fun i : Fin n => zeta n ^ i.val) := by
  have he (a : Fin n) : ZMod.finEquiv n a = (a.val : ZMod n) := by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ a.isLt)
    | succ n => exact (Fin.cast_val_eq_self a).symm
  ext i j
  simp only [Matrix.submatrix_apply,F,Matrix.of_apply,he,Matrix.vandermonde_apply]
  rw [← Nat.cast_mul,psi_nat,pow_mul]
  rfl
theorem det_F (hn : Odd n) :
    (F n).det = Complex.I^(n*(n/2)) * (posProd n:ℂ) := by
  have h := Matrix.det_submatrix_equiv_self (ZMod.finEquiv n).toEquiv (F n)
  change ((F n).submatrix (ZMod.finEquiv n) (ZMod.finEquiv n)).det = _ at h
  rw [← h,F_as_vandermonde,Matrix.det_vandermonde]
  simp only [root_diff,prod_mul_distrib,posProd,Complex.ofReal_prod]
  have he := phase hn
  simp only [prod_mul_distrib] at he
  rw [he]
lemma psi_neg (x : ZMod n) : psi n (-x) = star (psi n x) := by
  rw [AddChar.map_neg_eq_inv]
  change (zeta n ^ x.val)⁻¹ = conj (zeta n ^ x.val)
  rw [← inv_pow,map_pow]
  congr 1
  unfold zeta
  rw [← Complex.exp_neg,← Complex.exp_conj]
  simp [map_ofNat,neg_div]
lemma det_D_cube {u : ZMod n} (hu : 2*u = 1) : (D n u).det ^ 3 = 1 := by
  let e : ZMod n ≃ ZMod n :=
    ⟨fun x => 2*x,fun x => u*x,
      fun x => by dsimp only; rw [← mul_assoc,mul_comm u 2,hu,one_mul],
      fun x => by dsimp only; rw [← mul_assoc,hu,one_mul]⟩
  rw [D,Matrix.det_diagonal]
  have h : (∏ x : ZMod n,psi n (u*x^2)) ^ 4 = ∏ x : ZMod n,psi n (u*x^2) := by
    rw [← prod_pow]
    refine Fintype.prod_equiv e _ _ fun x => ?_
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,show e x = 2*x by rfl]
    push_cast
    ring_nf
  have hn : (∏ x : ZMod n,psi n (u*x^2)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun x _ => ((psi n).val_isUnit _).ne_zero
  rw [show 4 = 3+1 by rfl,pow_succ] at h
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)
theorem completion {u : ZMod n} (hu : 2*u = 1) :
    D n u * F n * D n u * F n * D n u = tau n u • (F n)ᴴ := by
  ext x y
  rw [D,Matrix.mul_diagonal,Matrix.mul_apply,sum_mul,Matrix.smul_apply,
    Matrix.conjTranspose_apply,smul_eq_mul,tau,sum_mul,
    ← Equiv.sum_comp (Equiv.addRight (x+y))
      (fun z : ZMod n => psi n (u*z^2) * star (F n y x))]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [F,Matrix.of_apply,← psi_neg,← AddChar.map_add_eq_mul,
    show (Equiv.addRight (x+y)) z = z+(x+y) from rfl]
  apply congrArg (psi n)
  calc
    _ = u*(z+(x+y))^2 - (2*u) * (z*x + z*y + x*y) + (x*z + z*y) := by ring
    _ = _ := by rw [hu]; ring
theorem det_relation {u : ZMod n} (hu : 2*u = 1) :
    (F n).det ^ 2 = tau n u ^ n * conj (F n).det := by
  have h := congrArg Matrix.det (completion hu)
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_conjTranspose,
    ZMod.card,Complex.star_def] at h
  rw [← h]
  calc
    _ = (D n u).det ^ 3 * (F n).det ^ 2 := by rw [det_D_cube hu,one_mul]
    _ = _ := by ring
lemma phase_nonzero (k:ℕ) : Complex.I ^ k ≠ 0 := pow_ne_zero k Complex.I_ne_zero
theorem tau_nth {u : ZMod n} (hn : Odd n) (hu : 2*u = 1) :
    tau n u ^ n = (Complex.I ^ (3*(n/2))) ^ n * (posProd n:ℂ) := by
  have hp : (posProd n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (posProd_pos n).ne'
  have hz : Complex.I ^ (n*(n/2)) * conj (Complex.I ^ (n*(n/2))) = 1 := by
    rw [map_pow,← mul_pow,Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg,one_pow]
  have hi : (Complex.I ^ (3*(n/2))) ^ n = (Complex.I ^ (n*(n/2))) ^ 3 := by
    rw [← pow_mul,← pow_mul,show 3*(n/2)*n = n*(n/2)*3 by ring]
  have h := det_relation hu
  rw [det_F hn,map_mul,Complex.conj_ofReal] at h
  have hne := mul_ne_zero (show conj (Complex.I ^ (n*(n/2))) ≠ 0 from
    (map_ne_zero _).mpr (phase_nonzero _)) hp
  apply mul_right_cancel₀ hne
  rw [← h,hi]
  calc
    _ = ((Complex.I ^ (n*(n/2))) ^ 2 * (posProd n:ℂ)^2) *
        (Complex.I ^ (n*(n/2)) * conj (Complex.I ^ (n*(n/2)))) := by rw [hz,mul_one,mul_pow]
    _ = _ := by ring
omit [NeZero n] in
lemma phase_sq (n:ℕ) : (Complex.I ^ (3*(n/2))) ^ 2 = (-1:ℂ)^(n/2) := by
  rw [← pow_mul,mul_comm _ 2,← mul_assoc,pow_mul]
  norm_num [show Complex.I ^ (2*3) = -(1:ℂ) by
    rw [pow_mul,Complex.I_sq]; norm_num]
theorem tau_eval (hn : Odd n) {u : ZMod n} (hu : 2*u=1)
    (ht : tau n u ^ 2 = (-1:ℂ)^(n/2)*n) :
    tau n u = Complex.I^(3*(n/2)) * (Real.sqrt n:ℂ) := by
  let w := Complex.I ^ (3*(n/2))
  have hw : w ≠ 0 := phase_nonzero _
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : n = 2*(n/2)+1 := by rw [Nat.odd_iff] at hn; omega
  have pe (x:ℂ) : x ^ n = (x^2)^(n/2) * x := by
    rw [← pow_mul,← pow_succ,← e]
  have hr : tau n u * (n:ℂ)^(n/2) = w * (posProd n:ℂ) := by
    have h := tau_nth hn hu
    change tau n u ^ n = w ^ n * (posProd n:ℂ) at h
    have hw2 : w^2 = (-1:ℂ)^(n/2) := phase_sq n
    rw [pe _,pe w,hw2,ht,mul_pow,mul_assoc,mul_assoc] at h
    rw [mul_comm]
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))) h
  let q:ℝ := posProd n / (n:ℝ)^(n/2)
  have hq : 0 < q := div_pos (posProd_pos n) (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)
  have hh : tau n u = w * (q:ℂ) := by
    unfold q
    rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,← mul_div_assoc]
    exact (eq_div_iff (pow_ne_zero _ hn')).mpr hr
  have hq2 : q^2 = (n:ℝ) := by
    rw [hh,mul_pow,← phase_sq n] at ht
    have hh' : (q:ℂ)^2 = (n:ℂ) := mul_left_cancel₀ (pow_ne_zero _ hw) ht
    exact_mod_cast hh'
  have hsq : Real.sqrt (n:ℝ) = q := hq2 ▸ Real.sqrt_sq hq.le
  rw [hsq]
  exact hh
theorem tau_one (hn : Odd n) (hs : Squarefree n) :
    tau n 1 = (if n%4 = 1 then (1:ℂ) else Complex.I) * (Real.sqrt n:ℂ) := by
  have hodd := Nat.odd_iff.mp hn
  have e : n = 2*(n/2)+1 := by omega
  let u : ZMod n := ((n/2:ℕ):ZMod n)+1
  have hu : 2*u = 1 := by
    have eq := congrArg (fun m:ℕ => (m : ZMod n)) e
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self] at eq
    unfold u
    calc
      _ = (2*((n/2:ℕ):ZMod n)+1)+1 := by ring
      _ = 1 := by rw [← eq,zero_add]
  have h := (tau_half hn hs u hu).symm.trans (tau_eval hn hu (tau_sq hn hs hu))
  rw [jacobiSym.at_two hn,ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega : ¬ n%2=0),pow_eq_pow_mod _ Complex.I_pow_four] at h
  have hi : Complex.I ^ 3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  have hc : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rcases hc with hc | hc | hc | hc
  · rw [if_pos (Or.inl hc),show 3*(n/2)%4=0 by omega] at h
    rw [if_pos (by omega : n%4=1)]
    simpa using h
  · rw [if_neg (by omega : ¬(n%8=1 ∨ n%8=7)),show 3*(n/2)%4=3 by omega,hi] at h
    rw [if_neg (by omega : ¬ n%4=1)]
    simpa using h
  · rw [if_neg (by omega : ¬(n%8=1 ∨ n%8=7)),show 3*(n/2)%4=2 by omega,
      Complex.I_sq] at h
    rw [if_pos (by omega : n%4=1)]
    simpa using h
  · rw [if_pos (Or.inr hc),show 3*(n/2)%4=1 by omega] at h
    rw [if_neg (by omega : ¬ n%4=1)]
    simpa using h
theorem signed_gauss (hn : Odd n) (hs : Squarefree n) :
    (∑ y : ZMod n,(jacobiSym (y.val:ℤ) n:ℂ) * psi n y) =
      (if n%4 = 1 then (1:ℂ) else Complex.I) * (Real.sqrt n:ℂ) := by
  have h := tau_one hn hs
  rw [tau_eq hn hs 1 isUnit_one] at h
  simpa only [one_mul] using h
end
end GS
namespace GS
open Finset Complex
open scoped ComplexConjugate
noncomputable section
variable {n:ℕ} [NeZero n]
def four (f : ZMod n → ℂ) (k : ZMod n):ℂ := ∑ y,f y * psi n (k*y)
theorem four_energy (f : ZMod n → ℂ) :
    (∑ k,Complex.normSq (four f k)) = ∑ x,Complex.normSq (f x) * (n:ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.mul_conj,four,map_sum,map_mul,← Complex.star_def,← psi_neg]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have hf (y : ZMod n) : (∑ k,f x * psi n (k*x) * (star (f y) * psi n (-(k*y)))) =
      (f x * star (f y)) * (if x = y then (n:ℂ) else 0) := by
    have horth := tau_orthogonal (x-y)
    simp only [sub_eq_zero] at horth
    rw [← horth,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show (x - y)*k = k*x + -(k*y) by ring,AddChar.map_add_eq_mul]
    ring
  simp_rw [hf]
  simp
def jc (y : ZMod n):ℂ := (jacobiSym (y.val:ℤ) n:ℂ)
lemma jc_mul (x y : ZMod n) : jc (x*y) = jc x * jc y := by
  have h : (x*y).val ≡ x.val*y.val [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    simp
  rw [jc,jc,jc,CJ.jacobi_congr h,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]
lemma jc_int (k:ℤ) : jc (k : ZMod n) = (jacobiSym k n:ℂ) := by
  have h : (((k : ZMod n).val:ℕ):ℤ) ≡ k [ZMOD (n:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [jc,jacobiSym.mod_left' h]
lemma jc_unit (k : ZMod n) :
    (IsUnit k → jc k ^ 2 = 1) ∧ (¬ IsUnit k → jc k = 0) := by
  have h : IsUnit k ↔ Int.gcd (k.val:ℤ) n = 1 := by
    have hh := ZMod.isUnit_iff_coprime k.val n
    rw [ZMod.natCast_zmod_val] at hh
    simpa only [Int.gcd,Int.natAbs_natCast,Nat.Coprime] using hh
  constructor
  · intro hk
    unfold jc
    exact_mod_cast jacobiSym.sq_one (h.mp hk)
  · intro hk
    rw [jc,jacobiSym.eq_zero_iff.mpr ⟨NeZero.ne n,mt h.mpr hk⟩,Int.cast_zero]
lemma four_jc_unit (hn : Odd n) (hs : Squarefree n) (k : ZMod n) (hk : IsUnit k) :
    four jc k = jc k * tau n 1 := by
  rw [tau_eq hn hs 1 isUnit_one,mul_sum,four]
  refine Fintype.sum_equiv (Units.mulLeft hk.unit) _ _ ?_
  intro y
  change jc y * _ = jc k * (jc (k*y) * psi n (1*(k*y)))
  rw [one_mul,jc_mul,← mul_assoc,← mul_assoc,← sq,(jc_unit k).1 hk,one_mul]
lemma tau_energy (hn : Odd n) (hs : Squarefree n) :
    Complex.normSq (tau n 1) = (n:ℝ) := by
  rw [tau_one hn hs,Complex.normSq_mul,Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  split <;> simp
theorem four_jc (hn : Odd n) (hs : Squarefree n) (k : ZMod n) :
    four jc k = jc k * tau n 1 := by
  have hle (j : ZMod n) :
      0 ≤ Complex.normSq (four jc j) - Complex.normSq (jc j) * (n:ℝ) := by
    by_cases h : IsUnit j
    · rw [four_jc_unit hn hs j h,Complex.normSq_mul,tau_energy hn hs,sub_self]
    · rw [(jc_unit j).2 h,Complex.normSq_zero,zero_mul,sub_zero]
      exact Complex.normSq_nonneg _
  have he := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hle j)).mp
    (by rw [sum_sub_distrib,four_energy,sub_self]) k (mem_univ _)
  by_cases hk : IsUnit k
  · exact four_jc_unit hn hs k hk
  · rw [(jc_unit k).2 hk,Complex.normSq_zero,zero_mul,sub_zero] at he
    rw [(jc_unit k).2 hk,zero_mul,Complex.normSq_eq_zero.mp he]
def oddLift (x : ZMod n) : ZMod (2*n) := (n:ZMod (2*n)) + 2*x.val
lemma oddLift_mod (x : ZMod n) : (oddLift x).val ≡ n+2*x.val [MOD 2*n] := by
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat]
  rfl
lemma oddLift_reindex (hn : Odd n) (f : ZMod (2*n) → ℂ) :
    (∑ y : ZMod (2*n),if Odd y.val then f y else 0) = ∑ x : ZMod n,f (oddLift x) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => oddLift x) ?_ ?_ ?_ (fun x _ => rfl)
  · intro x _
    have h := Nat.ModEq.of_dvd (dvd_mul_right 2 n) (oddLift_mod x)
    rw [mem_filter,Nat.odd_iff]
    refine ⟨mem_univ _,?_⟩
    rw [Nat.odd_iff] at hn
    unfold Nat.ModEq at h
    omega
  · intro x _ y _ h
    have e : n+2*x.val ≡ n+2*y.val [MOD 2*n] :=
      (oddLift_mod x).symm.trans (by rw [h]; exact oddLift_mod y)
    have ee := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_left.mpr hn).symm
      ((Nat.ModEq.refl n).add_left_cancel (Nat.ModEq.of_mul_left 2 e))
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at ee
    exact ee
  · intro y hy
    have ho := (mem_filter.mp hy).2
    let t := (y.val+n)/2
    have ht : 2*t = y.val+n := by
      rw [Nat.odd_iff] at hn ho
      unfold t
      omega
    refine ⟨(t : ZMod n),mem_univ _,?_⟩
    have e : ((t:ZMod n).val:ℕ) ≡ t [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    have he := (e.mul_left' 2).add_left n
    have h' : n+2*t ≡ y.val [MOD 2*n] := by
      rw [ht,show n+(y.val+n) = 2*n+y.val by ring]
      exact Nat.add_modEq_right_iff.mpr (dvd_refl _)
    have hh := (oddLift_mod (t:ZMod n)).trans (he.trans h')
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hh
    exact hh
lemma oddLift_psi (x : ZMod n) : psi (2*n) (oddLift x) = -1 * psi n x := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : psi n x = Complex.exp (2 * (Real.pi:ℂ) * Complex.I / n) ^ x.val := by
    simpa only [ZMod.natCast_zmod_val] using psi_nat (n := n) x.val
  rw [he,oddLift,AddChar.map_add_eq_mul,show (2:ZMod (2*n)) = ((2:ℕ) : ZMod (2*n)) by
    norm_num,← Nat.cast_mul,psi_nat,psi_nat,← Complex.exp_pi_mul_I,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  congr 2 <;> field_simp
lemma oddLift_psi_int (x : ZMod n) (k:ℤ) :
    psi (2*n) (k * oddLift x) = (-1:ℂ)^k * psi n (k*x) := by
  rw [← zsmul_eq_mul,← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow,
    AddChar.map_zsmul_eq_zpow,oddLift_psi,mul_zpow]
lemma oddLift_jacobi (x : ZMod n) :
    (jacobiSym ((oddLift x).val:ℤ) n:ℂ) = (jacobiSym 2 n:ℂ) * jc x := by
  have h : (oddLift x).val ≡ 2*x.val [MOD n] :=
    (Nat.ModEq.of_mul_left 2 (oddLift_mod x)).trans
      (Nat.add_modEq_right_iff.mpr (dvd_refl _))
  rw [CJ.jacobi_congr h,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,Int.cast_mul]
  rfl
theorem frequency (hn : Odd n) (hs : Squarefree n) (k:ℤ) :
    (∑ y : ZMod (2*n),if Odd y.val then
      (jacobiSym (y.val:ℤ) n:ℂ) * psi (2*n) (k*y) else 0) =
      (-1:ℂ)^k * (jacobiSym (2*k) n:ℂ) *
        ((if n%4 = 1 then (1:ℂ) else Complex.I) * (Real.sqrt n:ℂ)) := by
  rw [oddLift_reindex hn (fun y => (jacobiSym (y.val:ℤ) n:ℂ) * psi (2*n) (k*y))]
  calc
    _ = (-1:ℂ)^k * (jacobiSym 2 n:ℂ) * four jc (k:ZMod n) := by
      rw [four,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [oddLift_psi_int,oddLift_jacobi]
      ring
    _ = _ := by
      rw [four_jc hn hs,jc_int,tau_one hn hs,jacobiSym.mul_left,Int.cast_mul]
      ring
end
end GS
namespace CJ
open Finset
theorem field_corr {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ho : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    (∑ x : F,quadraticChar F (x+a) * quadraticChar F (x+b)) = -1 := by
  let E := (((Equiv.addRight b).trans (Equiv.inv F)).trans
    (Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr hab))).trans (Equiv.addLeft 1)
  have he (x : F) : E x = 1 + (a-b) * (x+b)⁻¹ := rfl
  have haux (x : F) : quadraticChar F (x+a) * quadraticChar F (x+b) =
      quadraticChar F (E x) - if x = -b then 1 else 0 := by
    by_cases hx : x = -b
    · subst x
      simp [he]
    have hx' : x + b ≠ 0 := fun heq => hx (eq_neg_of_add_eq_zero_left heq)
    have heq : x+a = E x * (x+b) := by rw [he]; field_simp; ring
    rw [if_neg hx,sub_zero,heq,map_mul,mul_assoc,← sq,quadraticChar_sq_one hx',mul_one]
  simp_rw [haux]
  rw [sum_sub_distrib,Equiv.sum_comp E,quadraticChar_sum_zero ho]
  simp
theorem prime_corr_off {p:ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (a b:ℕ) (hne : (a : ZMod p) ≠ (b : ZMod p)) :
    (∑ i ∈ range p,(jacobiSym ((i+a:ℕ):ℤ) p:ℝ) *
      (jacobiSym ((i+b:ℕ):ℤ) p:ℝ)) = -1 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rw [Nat.odd_iff] at ho
    omega
  have h := field_corr hchar (a : ZMod p) b hne
  have h' := congrArg (fun z:ℤ => (z:ℝ)) h
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_neg,Int.cast_one] at h'
  refine Eq.trans ?_ h'
  refine sum_bij (fun i _ => (i : ZMod p)) (fun i _ => mem_univ _) ?_ ?_ ?_
  · intro i hi j hj hij
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hij).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro x _
    exact ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
  · intro i _
    simp only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,
      Int.cast_natCast,Int.cast_add,Nat.cast_add]
theorem prime_corr {p:ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (a b:ℕ) (hab : a ≤ b) :
    |∑ i ∈ range p,(jacobiSym ((i+a:ℕ):ℤ) p:ℝ) *
      (jacobiSym ((i+b:ℕ):ℤ) p:ℝ)| ≤ (Nat.gcd p (b-a):ℝ) := by
  by_cases hd : p ∣ b-a
  · rw [Nat.gcd_eq_left hd]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro i _
    rw [abs_mul]
    exact mul_le_one₀ (jacobi_abs _ _) (abs_nonneg _) (jacobi_abs _ _)
  · have hne : (a : ZMod p) ≠ b := by
      intro he
      apply hd
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hab,he,sub_self]
    rw [prime_corr_off hp ho a b hne,(hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one]
    norm_num
end CJ
namespace CJ
open Finset
noncomputable section
def trχ (q n:ℕ):ℝ := (jacobiSym (n:ℤ) q:ℝ)
def corr (q a b:ℕ) := ∑ i ∈ range q,trχ q (i+a) * trχ q (i+b)
lemma corr_mul {m n:ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (a b:ℕ) :
    corr (m*n) a b = corr m a b * corr n a b := by
  let G := fun (i:ℕ) => (i%m,i%n)
  have hG : Set.InjOn G (range (m*n)) := by
    intro i hi j hj hij
    have h : i ≡ j [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst hij,congrArg Prod.snd hij⟩
    exact h.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range (m*n)).image G = range m ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hn)⟩
    · rw [card_image_of_injOn hG,card_product,card_range,card_range,card_range]
  let z := fun (x:ℕ × ℕ) =>
    trχ m (x.1+a) * trχ m (x.1+b) * (trχ n (x.2+a) * trχ n (x.2+b))
  have hu (i k:ℕ) : trχ (m*n) (i+k) = trχ m (i%m+k) * trχ n (i%n+k) := by
    unfold trχ
    rw [jacobiSym.mul_right' _ hm.ne' hn.ne',Int.cast_mul,
      jacobi_congr ((Nat.mod_modEq i m).add_right k),
      jacobi_congr ((Nat.mod_modEq i n).add_right k)]
  calc
    _ = ∑ i ∈ range (m*n),z (G i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [hu,hu]
      unfold z G
      ring
    _ = ∑ x ∈ range m ×ˢ range n,z x := by rw [← he,sum_image hG]
    _ = _ := by rw [sum_product]; simp only [corr,z,sum_mul,mul_sum]; rw [sum_comm]
lemma corr_le_aux {q:ℕ} (ho : Odd q) (hs : Squarefree q)
    (a b:ℕ) (hab : a ≤ b) : |corr q a b| ≤ (Nat.gcd q (b-a):ℝ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hq : q ≠ 0 := hs.ne_zero
    by_cases h1 : q = 1
    · subst q
      simp [corr,trχ,jacobiSym.one_right]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hpodd := Odd.of_dvd_nat ho hd
    obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_ne_zero (fun he => hq (by rw [he,mul_zero]))
    have hc' := Nat.coprime_of_squarefree_mul hs
    have hm' : m < p*m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    have hmi := ih m hm' (Odd.of_dvd_nat ho (dvd_mul_left _ _)) hs.of_mul_right
    rw [corr_mul hp.pos hm hc',abs_mul,Nat.gcd_comm,hc'.gcd_mul,Nat.gcd_comm _ p,
      Nat.gcd_comm _ m,Nat.cast_mul]
    exact mul_le_mul (prime_corr hp hpodd a b hab) hmi (abs_nonneg _) (Nat.cast_nonneg _)
lemma tr_affine_corr {q a:ℕ} (ho : Odd q) (hs : Squarefree q)
    (ha : Nat.Coprime q a) (b i j:ℕ) (hij : i ≤ j) :
    |∑ x ∈ range q,trχ q (a*(x+i)+b) * trχ q (a*(x+j)+b)| ≤ (Nat.gcd q (j-i):ℝ) := by
  have hq := Nat.pos_of_ne_zero hs.ne_zero
  let G := fun x:ℕ => (a*x+b)%q
  have hi : Set.InjOn G (range q) := by
    intro x hx y hy hxy
    have h : a*x+b ≡ a*y+b [MOD q] := hxy
    exact (Nat.ModEq.cancel_left_of_coprime ha (Nat.ModEq.add_right_cancel' b h)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have he : (range q).image G = range q := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hi).ge
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hq)
  have hx (x k:ℕ) : trχ q (a*(x+k)+b) = trχ q (G x + a*k) := by
    rw [mul_add,add_right_comm]
    exact congrArg Int.cast (jacobi_congr ((Nat.mod_modEq _ _).symm.add_right _))
  have h := corr_le_aux ho hs (a*i) (a*j) (Nat.mul_le_mul_left _ hij)
  rw [← Nat.mul_sub_left_distrib,ha.symm.gcd_mul_left_cancel_right,corr,← he,sum_image hi] at h
  simp_rw [hx]
  exact h
lemma gcd_interval {q:ℕ} (hq : 0 < q) (H:ℕ) :
    (∑ i ∈ range H,Nat.gcd q (H-i)) ≤ q.divisors.card * H := by
  have hc (d:ℕ) (hd : d ∈ q.divisors) :
      (∑ i ∈ range H,if d ∣ H-i then d else 0) ≤ H := by
    have hd0 := Nat.pos_of_mem_divisors hd
    let s := (range H).filter (fun i => d ∣ H-i)
    have hs : s.card ≤ H / d := by
      have hs' : s.card ≤ (Icc 1 (H / d)).card := by
        apply card_le_card_of_injOn (fun i => (H-i)/d)
        · intro i hi
          obtain ⟨hi,hdi⟩ := mem_filter.mp hi
          have hi' := mem_range.mp hi
          refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right (Nat.sub_le _ _)⟩
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hdi) hd0
        · intro i hi j hj he
          obtain ⟨hi,hdi⟩ := mem_filter.mp hi
          obtain ⟨hj,hdj⟩ := mem_filter.mp hj
          have hi' := mem_range.mp hi
          have hj' := mem_range.mp hj
          have hh := congrArg (fun k => k*d) he
          dsimp at hh
          rw [Nat.div_mul_cancel hdi,Nat.div_mul_cancel hdj] at hh
          omega
      simpa using hs'
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right d hs).trans (Nat.div_mul_le_self H d)
  calc
    _ ≤ ∑ i ∈ range H,∑ d ∈ q.divisors,if d ∣ H-i then d else 0 := by
      refine sum_le_sum fun i hi => ?_
      have hd : Nat.gcd q (H-i) ∈ q.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
      exact (le_of_eq (if_pos (Nat.gcd_dvd_right _ _)).symm).trans
        (single_le_sum (f := fun d => if d ∣ H-i then d else 0) (fun _ _ => Nat.zero_le _) hd)
    _ ≤ q.divisors.card * H := by
      rw [sum_comm]
      simpa using sum_le_sum hc
lemma divcount_cube {q:ℕ} (ho : Odd q) (hs : Squarefree q) :
    q.divisors.card ^ 3 ≤ 27 * q := by
  let w := fun p:ℕ => if p < 8 then (3:ℕ) else 1
  have hp : (∏ p ∈ q.primeFactors,w p) ≤ 27 := by
    have hc : (q.primeFactors.filter (· < 8)).card ≤ 3 := by
      have hh : q.primeFactors.filter (· < 8) ⊆ ({3,5,7}: Finset ℕ) := by
        intro p hp
        obtain ⟨hp,hp8⟩ := mem_filter.mp hp
        obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
        have h2 := hpr.two_le
        have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho hpd)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card hh).trans (by decide)
    unfold w
    rw [← prod_filter,prod_const]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) hc).trans (by decide)
  rw [Nat.card_divisors hs.ne_zero,← prod_pow]
  calc
    _ ≤ ∏ p ∈ q.primeFactors,w p * p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hpm
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hpm
      rw [Nat.factorization_eq_one_of_squarefree hs hpr hpd]
      have h2 := hpr.two_le
      have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho hpd)
      unfold w
      split <;> norm_num <;> omega
    _ ≤ _ := by rw [prod_mul_distrib,Nat.prod_primeFactors_of_squarefree hs]; exact Nat.mul_le_mul_right _ hp
lemma shift_variance {q:ℕ} (hq : 0 < q) {f:ℕ → ℝ}
    (hc : ∀ i j:ℕ,i ≤ j →
      (∑ x ∈ range q,f (x+i)*f (x+j)) ≤ (Nat.gcd q (j-i):ℝ)) (H:ℕ) :
    (∑ x ∈ range q,(∑ i ∈ range H,f (x+i))^2) ≤
      (q:ℝ) * H + (q.divisors.card:ℝ) * (H:ℝ)^2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hh : (∑ x ∈ range q,(∑ i ∈ range H,f (x+i))*f (x+H)) ≤
        (q.divisors.card:ℝ) * H := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine (sum_le_sum (fun i hi => hc i H (mem_range.mp hi).le)).trans ?_
      exact_mod_cast gcd_interval hq H
    have hd : (∑ x ∈ range q,f (x+H)^2) ≤ (q:ℝ) := by
      simpa only [sq,Nat.sub_self,Nat.gcd_zero_right] using hc H H le_rfl
    simp_rw [sum_range_succ (n := H),add_sq,sum_add_distrib,
      mul_assoc (2:ℝ),← mul_sum]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) q.divisors.card]
lemma translated_error {f:ℕ → ℝ} (hb : ∀ x,|f x| ≤ 1) (B i:ℕ) :
    |(∑ x ∈ range B,f x) - ∑ x ∈ range B,f (x+i)| ≤ 2*(i:ℝ) := by
  have he : (∑ x ∈ range B,f x) - ∑ x ∈ range B,f (x+i) =
      (∑ x ∈ range i,f x) - ∑ x ∈ range i,f (B+x) := by
    have h := sum_range_add f B i
    rw [Nat.add_comm B i,sum_range_add] at h
    simp_rw [Nat.add_comm _ i]
    linarith
  rw [he,two_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hb x).trans (by simp))
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hb (B+x)).trans (by simp))
lemma translated_error_sum {f:ℕ → ℝ} (hb : ∀ x,|f x| ≤ 1) (B H:ℕ) :
    |(H:ℝ) * (∑ x ∈ range B,f x) - ∑ x ∈ range B,∑ i ∈ range H,f (x+i)| ≤
      2*(H:ℝ)^2 := by
  have he : (H:ℝ) * (∑ x ∈ range B,f x) - ∑ x ∈ range B,∑ i ∈ range H,f (x+i) =
      ∑ i ∈ range H,((∑ x ∈ range B,f x) - ∑ x ∈ range B,f (x+i)) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm (s := range B)]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range H,2*(H:ℝ) := by
      refine sum_le_sum fun i hi => (translated_error hb B i).trans ?_
      gcongr
      exact (mem_range.mp hi).le
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
lemma shift_cauchy {q B:ℕ} (hq : 0 < q) (hB : B ≤ q) {f:ℕ → ℝ}
    (hc : ∀ i j:ℕ,i ≤ j →
      (∑ x ∈ range q,f (x+i)*f (x+j)) ≤ (Nat.gcd q (j-i):ℝ)) (H:ℕ) :
    (∑ x ∈ range B,∑ i ∈ range H,f (x+i))^2 ≤
      (q:ℝ) * ((q:ℝ) * H + (q.divisors.card:ℝ) * (H:ℝ)^2) := by
  calc
    _ ≤ (B:ℝ) * ∑ x ∈ range B,(∑ i ∈ range H,f (x+i))^2 := by
      simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using
        sum_mul_sq_le_sq_mul_sq (range B) (fun _ => (1:ℝ)) (fun x => ∑ i ∈ range H,f (x+i))
    _ ≤ _ := by
      refine mul_le_mul (by exact_mod_cast hB) ?_ (by positivity) (Nat.cast_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg (range_mono hB)
        (fun _ _ _ => sq_nonneg _)).trans (shift_variance hq hc H)
lemma variance_limit {q d u H:ℝ} (hu : 0 ≤ u) (hu3 : u ^ 3 = q)
    (hd : d ≤ 3*u) (hH : u^2 ≤ H) :
    q * (q*H + d*H^2) ≤ (2*H*u^2)^2 := by
  subst q
  have hH0 := (sq_nonneg _).trans hH
  calc
    _ = u^4*H*u^2 + (u^3*H^2)*d := by ring
    _ ≤ u^4*H*H + (u^3*H^2)*(3*u) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hH (by positivity))
        (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by ring
lemma shift_short {q B:ℕ} (hq : 0 < q) (ho : Odd q) (hs : Squarefree q)
    (hB : B ≤ q) {f:ℕ → ℝ} (hb : ∀ x,|f x| ≤ 1)
    (hc : ∀ i j:ℕ,i ≤ j →
      (∑ x ∈ range q,f (x+i)*f (x+j)) ≤ (Nat.gcd q (j-i):ℝ)) :
    |∑ x ∈ range B,f x| ≤ 6*(q:ℝ)^(2/3:ℝ) := by
  let u := (q:ℝ)^(1/3:ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  have hu3 : u^3 = (q:ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hu2 : u^2 = (q:ℝ)^(2/3:ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    norm_num
  have hd : (q.divisors.card:ℝ) ≤ 3*u := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,hu3,show (3:ℝ)^3 = 27 by norm_num]
    exact_mod_cast divcount_cube ho hs
  let H := ⌈u^2⌉₊
  have hH : u^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hH0 : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  have hH' : (H:ℝ) ≤ 2*u^2 := by
    have h : (H:ℝ) < u^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
    linarith [one_le_pow₀ hu (n := 2)]
  have hv := abs_le_of_sq_le_sq
    ((shift_cauchy hq hB hc H).trans (variance_limit hu0.le hu3 hd hH)) (by positivity)
  rw [← hu2]
  apply le_of_mul_le_mul_left _ hH0
  rw [← abs_of_pos hH0,← abs_mul,abs_of_pos hH0]
  let y := ∑ x ∈ range B,∑ i ∈ range H,f (x+i)
  calc
    _ ≤ |(H:ℝ) * (∑ x ∈ range B,f x) - y| + |y| := by
      simpa only [sub_zero] using abs_sub_le ((H:ℝ) * (∑ x ∈ range B,f x)) y 0
    _ ≤ 2*(H:ℝ)^2 + 2*H*u^2 := add_le_add (translated_error_sum hb B H) hv
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hH' hH0.le]
theorem affine_short {q a:ℕ} (hq : 1 < q) (ho : Odd q) (hs : Squarefree q)
    (ha : Nat.Coprime q a) (b B:ℕ) :
    |∑ i ∈ range B,(jacobiSym ((a*i+b:ℕ):ℤ) q:ℝ)| ≤ 6*(q:ℝ)^(2/3:ℝ) := by
  have hn := Nat.zero_lt_of_lt hq
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases hB : B < q
    · exact shift_short hn ho hs hB.le (f := fun i => trχ q (a*i+b)) (fun _ => jacobi_abs _ _)
        (fun i j hij => (le_abs_self _).trans (tr_affine_corr ho hs ha b i j hij))
    · have hlt : B - q < B := by omega
      rw [← Nat.add_sub_of_le (le_of_not_gt hB),sum_range_add,
        sum_affine hn ha,sum_zero hq ho hs,zero_add]
      refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (ih (B - q) hlt)
      intro i _
      have he : a * (q + i) + b ≡ a * i + b [MOD q] :=
        (Nat.ModEq.mul_left a (Nat.add_modEq_right_iff.mpr (dvd_refl q))).add_right b
      rw [jacobi_congr he]
end
end CJ
namespace RJ
open Finset ArithmeticFunction
noncomputable section
def residue (k r j:ℕ):ℝ :=
  if j % 4 = r then (jacobiSym (k:ℤ) j:ℝ) else 0
def coprimeTerm (k b r j:ℕ):ℝ :=
  if j.Coprime b then residue k r j else 0
def ClassControl (k:ℕ) (C:ℝ) : Prop :=
  ∀ r:ℕ,r = 1 ∨ r = 3 → ∀ T:ℕ,|∑ j ∈ Ioc 0 T,residue k r j| ≤ C
theorem periods {k:ℕ} (ho : Odd k) (hs : ¬ IsSquare k) : ClassControl k k := by
  intro r hr T
  have he : Ioc 0 T = Icc 1 T := by ext; simp only [mem_Ioc,mem_Icc]; omega
  simpa only [he,residue,sum_filter] using CJ.reciprocal_class_bound ho hs hr T
theorem even_vanish {e r:ℕ} (he : ¬Odd e) (hr : r = 1 ∨ r = 3) (k j:ℕ) :
    residue k r (e*j) = 0 := by
  refine if_neg fun heq => he (Nat.odd_mul.mp (show Odd (e*j) from Nat.odd_iff.mpr ?_)).1
  omega
theorem odd_scale {e r:ℕ} (he : Odd e) (hr : r = 1 ∨ r = 3) :
    ∃ s:ℕ,(s = 1 ∨ s = 3) ∧ ∀ k j:ℕ,0 < j →
      residue k r (e*j) = (jacobiSym (k:ℤ) e:ℝ) * residue k s j := by
  have he' := Nat.odd_iff.mp he
  have he0 : e ≠ 0 := by omega
  refine ⟨(e*r)%4,?_,?_⟩
  · rw [Nat.mul_mod]
    rcases hr with h|h <;> subst r <;> norm_num <;> omega
  intro k j hj
  have hiff : (e*j)%4 = r ↔ j%4 = (e*r)%4 := by
    rw [Nat.mul_mod,Nat.mul_mod e r]
    have hm : e%4 = 1 ∨ e%4 = 3 := by omega
    rcases hm with h|h <;> rw [h] <;> omega
  unfold residue
  by_cases hj' : j%4 = (e*r)%4
  · rw [if_pos (hiff.mpr hj'),if_pos hj',jacobiSym.mul_right' _ he0 hj.ne',Int.cast_mul]
  · rw [if_neg (mt hiff.mp hj'),if_neg hj',mul_zero]
theorem multiples {e:ℕ} (he : 0 < e) (T:ℕ) (a:ℕ → ℝ) :
    (∑ j ∈ (Ioc 0 T).filter (fun j => e ∣ j),a j) =
      ∑ i ∈ Ioc 0 (T / e),a (e*i) := by
  symm
  refine sum_bij (fun i _ => e * i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    rw [Nat.le_div_iff_mul_le he,Nat.mul_comm] at hi'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos he hi,hi'⟩,dvd_mul_right _ _⟩
  · exact fun i _ j _ h => Nat.mul_left_cancel he h
  · intro j hj
    obtain ⟨hj,⟨i,rfl⟩⟩ := mem_filter.mp hj
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hj
    have hpos : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    exact ⟨i,mem_Ioc.mpr ⟨hpos,(Nat.le_div_iff_mul_le he).mpr
      (by rwa [Nat.mul_comm])⟩,rfl⟩
theorem coprime_indicator {b j:ℕ} (hb : 0 < b) :
    (∑ e ∈ b.divisors,if e ∣ j then (moebius e:ℝ) else 0) =
      if j.Coprime b then 1 else 0 := by
  have he : b.divisors.filter (fun e => e ∣ j) = (j.gcd b).divisors := by
    ext e
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,Nat.gcd_ne_zero_right hb.ne'⟩,
      fun h => ⟨⟨h.1.2,hb.ne'⟩,h.1.1⟩⟩
  rw [← sum_filter,he]
  have h : (∑ e ∈ (j.gcd b).divisors,moebius e) = if j.Coprime b then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  exact_mod_cast h
theorem coprime_expand {b:ℕ} (hb : 0 < b) (k r T:ℕ) :
    (∑ j ∈ Ioc 0 T,coprimeTerm k b r j) =
      ∑ e ∈ b.divisors,(moebius e:ℝ) * ∑ i ∈ Ioc 0 (T/e),residue k r (e*i) := by
  calc
    _ = ∑ j ∈ Ioc 0 T,(∑ e ∈ b.divisors,if e ∣ j then (moebius e:ℝ) else 0) *
        residue k r j := by
      refine sum_congr rfl fun j _ => ?_
      rw [coprime_indicator hb]
      by_cases h : j.Coprime b <;> simp [coprimeTerm,h]
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← multiples (Nat.pos_of_mem_divisors he),sum_filter,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : e ∣ j <;> simp [h]
theorem bound_multiples {k r:ℕ} {C:ℝ} (hc : 0 < C)
    (h : ClassControl k C) (hr : r = 1 ∨ r = 3) (e T:ℕ) :
    |∑ i ∈ Ioc 0 T,residue k r (e*i)| ≤ C := by
  by_cases he : Odd e
  · obtain ⟨s,hs,he'⟩ := odd_scale he hr
    have eq : (∑ i ∈ Ioc 0 T,residue k r (e*i)) =
        (jacobiSym (k:ℤ) e:ℝ) * ∑ i ∈ Ioc 0 T,residue k s i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => he' _ _ (mem_Ioc.mp hi).1
    rw [eq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (CJ.jacobi_abs _ _)).trans (h s hs T)
  · simpa only [even_vanish he hr,sum_const_zero,abs_zero] using
      (show |∑ _i ∈ Ioc 0 T,(0:ℝ)| ≤ C by simpa using hc.le)
theorem coprime_bound {k b r:ℕ} {C:ℝ} (hc : 0 < C)
    (h : ClassControl k C) (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ Ioc 0 T,coprimeTerm k b r j| ≤ min (b.divisors.card * C) T := by
  apply le_min
  · rw [coprime_expand hb]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro e _
    have hm : |(moebius e:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := e))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (bound_multiples hc h hr _ _)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro j _
    unfold coprimeTerm residue
    split_ifs <;> first | exact CJ.jacobi_abs _ _ | norm_num
theorem bound_row {k b r:ℕ} {C:ℝ} (hc : 0 < C)
    (h : ClassControl k C) (hb : 0 < b) (hr : r = 1 ∨ r = 3) (e T:ℕ) :
    |∑ i ∈ Ioc 0 T,coprimeTerm k b r (e*i)| ≤ min (b.divisors.card * C) T := by
  by_cases he : Odd e ∧ e.Coprime b
  · obtain ⟨s,hs,he'⟩ := odd_scale he.1 hr
    have eq : (∑ i ∈ Ioc 0 T,coprimeTerm k b r (e*i)) =
        (jacobiSym (k:ℤ) e:ℝ) * ∑ i ∈ Ioc 0 T,coprimeTerm k b s i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      unfold coprimeTerm
      by_cases h' : i.Coprime b
      · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨he.2,h'⟩),if_pos h',he' k i (mem_Ioc.mp hi).1]
      · have hc' : ¬ (e*i).Coprime b := fun hc' => h' (Nat.coprime_mul_iff_left.mp hc').2
        rw [if_neg hc',if_neg h',mul_zero]
    rw [eq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (CJ.jacobi_abs _ _)).trans
      (coprime_bound hc h hb hs T)
  · have hz : (∑ i ∈ Ioc 0 T,coprimeTerm k b r (e*i)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      unfold coprimeTerm
      split
      · rename_i hcop
        exact even_vanish (fun ho => he ⟨ho,(Nat.coprime_mul_iff_left.mp hcop).1⟩) hr _ _
      · rfl
    rw [hz,abs_zero]
    exact le_min (by positivity) (by positivity)
theorem min_telescoping {x A T:ℝ} (hx : 1 ≤ x) (ha : 0 < A) (ht : 0 < T) :
    min A (T/x^2) ≤ 4*T/(Real.sqrt (T/A) + (x-1)) - 4*T/(Real.sqrt (T/A) + x) := by
  let c := Real.sqrt (T/A)
  have hc : 0 < c := by unfold c; positivity
  have he : A*c^2 = T := by
    unfold c
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ ha.ne']
  have hx0 : 0 < x := by linarith
  have h1 : 0 < c + (x-1) := by linarith
  have h2 : 0 < c + x := by linarith
  have h3 : min A (T/x^2) ≤ 4*T/(c+x)^2 := by
    rcases le_total x c with h | h
    · apply (min_le_left _ _).trans
      apply (le_div_iff₀ (by positivity : 0 < (c+x)^2)).mpr
      have hsq : (c+x)^2 ≤ (2*c)^2 := pow_le_pow_left₀ h2.le (by linarith) _
      linarith [mul_le_mul_of_nonneg_left hsq ha.le]
    · apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ (by positivity : 0 < x^2) (by positivity : 0 < (c+x)^2)).mpr
      have hsq : (c+x)^2 ≤ (2*x)^2 := pow_le_pow_left₀ h2.le (by linarith) _
      linarith [mul_le_mul_of_nonneg_left hsq ht.le]
  refine h3.trans ?_
  change _ ≤ 4*T/(c+(x-1)) - 4*T/(c+x)
  rw [div_sub_div _ _ h1.ne' h2.ne',show 4*T*(c+x)-(c+(x-1))*(4*T) = 4*T by ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith) h2.le
theorem min_sum {A T:ℝ} (ha : 0 < A) (ht : 0 < T) (N:ℕ) :
    (∑ d ∈ Ioc 0 N,min A (T/(d:ℝ)^2)) ≤ 4 * Real.sqrt (T*A) := by
  let g := fun n:ℕ => 4*T/(Real.sqrt (T/A) + n)
  have hN (n:ℕ) : (∑ d ∈ Ioc 0 n,min A (T/(d:ℝ)^2)) ≤ g 0 - g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _)]
      have hs : min A (T/((↑(n+1):ℝ))^2) ≤ g n - g (n+1) := by
        simpa only [g,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using
          min_telescoping (x := ((n+1:ℕ):ℝ)) (by exact_mod_cast Nat.succ_pos n) ha ht
      linarith
  have he : g 0 = 4 * Real.sqrt (T*A) := by
    unfold g
    rw [Nat.cast_zero,add_zero,Real.sqrt_div ht.le,Real.sqrt_mul ht.le]
    have hs := Real.sq_sqrt ht.le
    field_simp
    nlinarith
  exact (hN N).trans ((sub_le_self _ (by unfold g; positivity)).trans_eq he)
theorem squarefree_expand (k b T:ℕ) {r:ℕ} (hr : r = 1 ∨ r = 3) :
    (∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)) =
      ∑ d ∈ Ioc 0 T,(moebius d:ℝ) *
        ∑ i ∈ Ioc 0 (T / d^2),coprimeTerm k b r (d^2 * i) := by
  have he : Icc 1 T = Ioc 0 T := by ext; simp only [mem_Ioc,mem_Icc]; omega
  rw [he,sum_filter]
  trans ∑ n ∈ Ioc 0 T,∑ d ∈ (Nat.floorRoot 2 n).divisors,(moebius d:ℝ) * coprimeTerm k b r n
  · refine sum_congr rfl fun n _ => ?_
    rw [← sum_mul,← MJ.moebius_sq_sum,← Int.cast_pow,moebius_sq]
    by_cases hnr : n%4 = r
    · by_cases hno : Odd n
      · by_cases hs : Squarefree n <;> by_cases hc : n.Coprime b <;>
          simp [coprimeTerm,residue,hnr,hno,hs,hc]
      · exact False.elim (hno (Nat.odd_iff.mpr (by omega)))
    · simp [coprimeTerm,residue,hnr]
  · rw [MJ.reindex_square_divisors,he]
    simp only [Nat.zero_div,mul_sum]
theorem class_bound_of_partial {k b r:ℕ} {C:ℝ} (hc : 0 < C)
    (h : ClassControl k C) (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)| ≤ 4 * Real.sqrt (T * (b.divisors.card * C)) := by
  by_cases ht : T = 0
  · subst T
    simp
  have hcard : 0 < b.divisors.card := card_pos.mpr (Nat.nonempty_divisors.mpr hb.ne')
  rw [squarefree_expand _ _ _ hr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (min_sum (by positivity : 0 < b.divisors.card * C)
    (by positivity : 0 < (T:ℝ)) T)
  refine sum_le_sum fun d _ => ?_
  have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
  refine (bound_row hc h hb hr (d^2) (T/d^2)).trans (min_le_min le_rfl ?_)
  rw [← Nat.cast_pow]
  exact Nat.cast_div_le
theorem class_bound {k b r:ℕ} (ho : Odd k) (hs : ¬ IsSquare k)
    (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)| ≤ 4 * Real.sqrt (T * (b.divisors.card * (k:ℝ))) := by
  have hk : 0 < k := by rw [Nat.odd_iff] at ho; omega
  exact class_bound_of_partial (by positivity) (periods ho hs) hb hr T
end
end RJ
namespace RJ
open Finset
noncomputable section
def AffinePower (A α:ℝ) : Prop :=
  ∀ {q a:ℕ},1 < q → Odd q → Squarefree q → Nat.Coprime q a → ∀ b B:ℕ,
    |∑ i ∈ range B,(jacobiSym ((a*i+b:ℕ):ℤ) q:ℝ)| ≤ A * (q:ℝ)^α
theorem four_sum {r:ℕ} (hr : r = 1 ∨ r = 3) (k T:ℕ) :
    (∑ j ∈ Ioc 0 T,residue k r j) =
      ∑ i ∈ range ((T + 4 - r) / 4),(jacobiSym (k:ℤ) (4*i+r):ℝ) := by
  have he : (Ioc 0 T).filter (fun j => j % 4 = r) =
      (range ((T + 4 - r) / 4)).image (fun i:ℕ => 4 * i + r) := by
    ext i
    simp only [mem_filter,mem_Ioc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i / 4,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  have hi : Set.InjOn (fun i:ℕ => 4 * i + r) (↑(range ((T + 4 - r) / 4)) : Set ℕ) := by
    intro i _ j _ heq
    dsimp at heq
    omega
  unfold residue
  rw [← sum_filter,he,sum_image hi]
theorem affine_swap {A α:ℝ} (h : AffinePower A α)
    {q a:ℕ} (hq : 1 < q) (ho : Odd q) (hs : Squarefree q)
    (ha : Nat.Coprime q a) (hd : 4 ∣ a) {b:ℕ} (hb : Odd b) (B:ℕ) :
    |∑ i ∈ range B,(jacobiSym (q:ℤ) (a*i+b):ℝ)| ≤ A * (q:ℝ)^α := by
  have hrec (i:ℕ) :
      jacobiSym (q:ℤ) (a*i+b) =
        if q % 4 = 3 ∧ b % 4 = 3 then -jacobiSym ((a*i+b:ℕ):ℤ) q
        else jacobiSym ((a*i+b:ℕ):ℤ) q := by
    have hm : (a*i+b)%4 = b%4 := Nat.ModEq.add_right b
      (show a*i ≡ 0 [MOD 4] from Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd i)) |>.trans
        (by simp only [zero_add]; exact Nat.ModEq.refl _)
    have hb' := Nat.odd_iff.mp hb
    have hi : (a*i+b)%2 = 1 := by omega
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ho) hi,hm]
  by_cases hneg : q % 4 = 3 ∧ b % 4 = 3
  · simpa only [hrec,if_pos hneg,Int.cast_neg,sum_neg_distrib,abs_neg] using h hq ho hs ha b B
  · simpa only [hrec,if_neg hneg] using h hq ho hs ha b B
theorem odd_control {A α:ℝ} (h : AffinePower A α)
    {q:ℕ} (hq : 1 < q) (ho : Odd q) (hs : Squarefree q) :
    ClassControl q (A * (q:ℝ)^α) := by
  intro r hr T
  rw [four_sum hr]
  have hc : Nat.Coprime q 4 := Nat.Coprime.mul_right ho.coprime_two_right ho.coprime_two_right
  exact affine_swap h hq ho hs hc (dvd_refl _) (Nat.odd_iff.mpr (by omega)) _
theorem lift_square {q d:ℕ} {A α:ℝ} (hq : 0 < q) (hd : 0 < d)
    (ha : 0 < A) (hexp : 1/2 ≤ α) (h : ClassControl q (A * (q:ℝ)^α)) :
    ClassControl (d^2*q) (A * ((d^2*q:ℕ):ℝ)^α) := by
  intro r hr T
  have he (i:ℕ) (hi : i ∈ Ioc 0 T) :
      residue (d^2*q) r i = coprimeTerm q d r i := by
    unfold residue coprimeTerm
    rw [MJ.jacobi_sq_mul d q i (mem_Ioc.mp hi).1.ne']
    by_cases hc : d.Coprime i
    · rw [if_pos hc,if_pos hc.symm]
      rfl
    · rw [if_neg hc,if_neg (mt Nat.Coprime.symm hc)]
      simp
  rw [sum_congr rfl he]
  have hb := coprime_bound (by positivity) h hd hr T
  refine (hb.trans (min_le_left _ _)).trans ?_
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : (d.divisors.card:ℝ) ≤ ((d:ℝ)^2)^α := by
    rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ d)]
    have hpow : (d:ℝ) ≤ (d:ℝ)^((2:ℕ)*α) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1
        (show (1:ℝ) ≤ (2:ℕ)*α by push_cast; linarith)
    exact (Nat.cast_le.mpr (Nat.card_divisors_le_self d)).trans hpow
  rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A * (q:ℝ)^α)).trans_eq ?_
  ring
theorem odd_control_nonsquare {A α:ℝ} (h : AffinePower A α)
    (ha : 0 < A) (hexp : 1/2 ≤ α) {k:ℕ} (ho : Odd k) (hs : ¬ IsSquare k) :
    ClassControl k (A * (k:ℝ)^α) := by
  have hk : 0 < k := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨q,d,hq,hd,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hq1 : 1 < q := by
    by_contra hq'
    have he : q = 1 := by omega
    exact hs ⟨d,by rw [← heq,he,mul_one,sq]⟩
  have hqo := Odd.of_dvd_nat ho (show q ∣ k from heq ▸ dvd_mul_left q (d^2))
  rw [← heq]
  exact lift_square hq hd ha hexp (odd_control h hq1 hqo hsq)
theorem bound_power {A α:ℝ} (ha : 0 < A)
    {k b r:ℕ} (hk : 0 < k) (h : ClassControl k (A*(k:ℝ)^α))
    (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)| ≤
      4 * Real.sqrt (T * (b.divisors.card * A)) * (k:ℝ)^(α/2) := by
  refine (class_bound_of_partial (by positivity) h hb hr T).trans_eq ?_
  rw [← mul_assoc (b.divisors.card:ℝ),← mul_assoc,Real.sqrt_mul (by positivity) ((k:ℝ)^α),
    Real.sqrt_eq_rpow ((k:ℝ)^α),← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [show α * (1/2:ℝ) = α/2 by ring,mul_assoc]
theorem eight_sum {s q T:ℕ} (hs : Odd s) (hs' : s < 8) :
    (∑ i ∈ (Ioc 0 T).filter (fun i => i%8 = s),(jacobiSym ((2*q:ℕ):ℤ) i:ℝ)) =
      (jacobiSym 2 s:ℝ) * ∑ i ∈ range ((T + 8 - s) / 8),
        (jacobiSym (q:ℤ) (8*i+s):ℝ) := by
  have hs2 := Nat.odd_iff.mp hs
  have he : (Ioc 0 T).filter (fun i => i%8 = s) =
      (range ((T + 8 - s) / 8)).image (fun i:ℕ => 8*i+s) := by
    ext i
    simp only [mem_filter,mem_Ioc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i/8,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  have hi : Set.InjOn (fun i:ℕ => 8*i+s) (↑(range ((T + 8 - s) / 8)) : Set ℕ) := by
    intro i _ j _ heq
    dsimp at heq
    omega
  rw [he,sum_image hi,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : jacobiSym 2 (8*i+s) = jacobiSym 2 s := by
    have ho : Odd (8*i+s) := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two ho,jacobiSym.at_two hs,ZMod.χ₈_nat_eq_if_mod_eight,
      ZMod.χ₈_nat_eq_if_mod_eight,Nat.odd_iff.mp ho,hs2,
      show (8*i+s)%8 = s%8 by omega]
  rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,hc,Int.cast_mul]
theorem even_control_mul {A α:ℝ} (h : AffinePower A α)
    {q:ℕ} (hq : 1 < q) (ho : Odd q) (hs : Squarefree q) :
    ClassControl (2*q) (2 * A * (q:ℝ)^α) := by
  intro r hr T
  have hc : Nat.Coprime q 8 := Nat.Coprime.mul_right ho.coprime_two_right
    (Nat.Coprime.mul_right ho.coprime_two_right ho.coprime_two_right)
  have h8 (s:ℕ) (hs1 : Odd s) (hs2 : s < 8) :
      |∑ i ∈ (Ioc 0 T).filter (fun i => i%8 = s),(jacobiSym ((2*q:ℕ):ℤ) i:ℝ)| ≤
        A * (q:ℝ)^α := by
    rw [eight_sum hs1 hs2,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (CJ.jacobi_abs _ _)).trans
      (affine_swap h hq ho hs hc (by decide) hs1 _)
  have he : (Ioc 0 T).filter (fun i => i%4=r) =
      (Ioc 0 T).filter (fun i => i%8=r) ∪ (Ioc 0 T).filter (fun i => i%8=r+4) := by
    ext i
    simp only [mem_filter,mem_union,mem_Ioc]
    omega
  have hd : Disjoint ((Ioc 0 T).filter (fun i => i%8=r)) ((Ioc 0 T).filter (fun i => i%8=r+4)) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_filter] at hi hj
    omega
  unfold residue
  rw [← sum_filter,he,sum_union hd]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (h8 r (Nat.odd_iff.mpr (by omega)) (by omega))
    (h8 (r+4) (Nat.odd_iff.mpr (by omega)) (by omega))).trans_eq (by ring)
theorem control_two : ClassControl 2 1 := by
  intro r hr T
  rw [four_sum hr,Nat.cast_ofNat]
  have hopp (i:ℕ) : jacobiSym 2 (4*(i+1)+r) = -jacobiSym 2 (4*i+r) := by
    have hm : (4*i+r)%2 = 1 := by omega
    have hn : (4*(i+1)+r)%2 = 1 := by omega
    rw [jacobiSym.at_two (Nat.odd_iff.mpr hn),jacobiSym.at_two (Nat.odd_iff.mpr hm),
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₈_nat_eq_if_mod_eight,hm,hn]
    split_ifs <;> omega
  generalize (T+4-r)/4 = B
  induction B using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [sum_range_one] using (CJ.jacobi_abs 2 (4*0+r))
  | more n ih _ =>
    rw [sum_range_succ,sum_range_succ,hopp,Int.cast_neg,add_neg_cancel_right]
    exact ih
theorem ClassControl.mono {k:ℕ} {a b:ℝ} (h : ClassControl k a) (hc : a ≤ b) :
    ClassControl k b := fun r hr T => (h r hr T).trans hc
theorem control_squarefree {A α:ℝ} (h : AffinePower A α)
    (ha : 1 ≤ A) (hexp : 1/2 ≤ α) {k:ℕ} (hk : 1 < k) (hs : Squarefree k) :
    ClassControl k (2 * A * (k:ℝ)^α) := by
  have ha0 : 0 < A := by linarith
  have hα : 0 ≤ α := by linarith
  by_cases ho : Odd k
  · exact (odd_control h hk ho hs).mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨q,rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero
    (by have hn := mt Nat.odd_iff.mpr ho; omega)
  have hqo := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hs)
  by_cases hq : q = 1
  · rw [hq,mul_one]
    exact control_two.mono (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_rpow (by norm_num) hα))
  exact (even_control_mul h (by omega : 1 < q) hqo hs.of_mul_right).mono
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : q ≤ 2*q)) hα)
      (by positivity))
theorem control_nonsquare {A α:ℝ} (h : AffinePower A α)
    (ha : 1 ≤ A) (hexp : 1/2 ≤ α) {k:ℕ} (hs : ¬ IsSquare k) :
    ClassControl k (2 * A * (k:ℝ)^α) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hs ⟨0,by simp [e]⟩)
  obtain ⟨q,d,hq,hd,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hq1 : 1 < q := by
    by_contra hq'
    have he : q = 1 := by omega
    exact hs ⟨d,by rw [← heq,he,mul_one,sq]⟩
  rw [← heq]
  exact lift_square hq hd (by linarith) hexp (control_squarefree h ha hexp hq1 hsq)
end
end RJ
namespace RJ
open Finset
noncomputable section
theorem power_two_thirds : AffinePower 6 (2/3) := by
  intro q a hq ho hs ha b B
  exact CJ.affine_short hq ho hs ha b B
theorem bound_constant {A C:ℝ} (ha : 0 < A) (hc : 4 * Real.sqrt A ≤ C)
    {k b r:ℕ} (hs : ¬ IsSquare k) (h : ClassControl k (A * (k:ℝ)^(2/3:ℝ)))
    (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)| ≤
      C * Real.sqrt ((T:ℝ) * b.divisors.card) * (k:ℝ)^(1/3:ℝ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hs ⟨0,by simp [e]⟩)
  refine (bound_power ha hk h hb hr T).trans ?_
  rw [show (2/3:ℝ)/2 = 1/3 by norm_num,← mul_assoc (T:ℝ),Real.sqrt_mul (by positivity) A,
    mul_comm _ (Real.sqrt A),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
theorem class_short_odd {k b r:ℕ} (ho : Odd k) (hs : ¬ IsSquare k)
    (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)| ≤
      10 * Real.sqrt ((T:ℝ) * b.divisors.card) * (k:ℝ)^(1/3:ℝ) := by
  refine bound_constant (by norm_num : (0:ℝ) < 6) ?_ hs
    (odd_control_nonsquare power_two_thirds (by norm_num) (by norm_num) ho hs) hb hr T
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
theorem class_short {k b r:ℕ} (hs : ¬ IsSquare k)
    (hb : 0 < b) (hr : r = 1 ∨ r = 3) (T:ℕ) :
    |∑ j ∈ (Icc 1 T).filter (fun j => Odd j ∧ Squarefree j ∧ j % 4 = r ∧ j.Coprime b),
      (jacobiSym (k:ℤ) j:ℝ)| ≤
      14 * Real.sqrt ((T:ℝ) * b.divisors.card) * (k:ℝ)^(1/3:ℝ) := by
  refine bound_constant (by norm_num : (0:ℝ) < 2*6) ?_ hs
    (control_nonsquare power_two_thirds (by norm_num) (by norm_num) hs) hb hr T
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2*6)]
end
end RJ
namespace SC
open Finset
noncomputable section
def count (T b r:ℕ):ℕ :=
  ((Ioc 0 T).filter (fun n => Odd n ∧ Squarefree n ∧ n % 4 = r ∧ n.Coprime b)).card
def density (b:ℕ):ℝ :=
  ∑ e ∈ b.divisors.filter Odd,(ArithmeticFunction.moebius e:ℝ) / e
def coeff (b d:ℕ):ℝ :=
  if Odd d ∧ d.Coprime b then (ArithmeticFunction.moebius d:ℝ) / (d:ℝ)^2 else 0
def series (b:ℕ):ℝ := ∑' d:ℕ,coeff b d
theorem coeff_bound (b d:ℕ) : |coeff b d| ≤ 1 / (d:ℝ)^2 := by
  unfold coeff
  split
  · rw [abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  · rw [abs_zero]
    positivity
theorem coeff_tail (b:ℕ) {D:ℕ} (hD : 1 ≤ D) :
    Summable (coeff b) ∧ |series b - ∑ d ∈ range (D+1),coeff b d| ≤ 1 / (D:ℝ) := by
  have h : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  let f (n:ℕ):ℝ := 1 / ((n:ℝ) + D)
  rw [show 1 / (D:ℝ) = f 0 by simp [f]]
  apply SJ.remainder _ (D+1) f (fun n => by unfold f; positivity)
  intro n
  apply (coeff_bound _ _).trans
  unfold f
  push_cast
  rw [show (n:ℝ)+1+D = (n:ℝ)+(D+1) by ring]
  field_simp
  linarith
end
end SC
namespace SC
open Finset ArithmeticFunction
noncomputable section
def oddMu : ArithmeticFunction ℝ :=
  ⟨fun e => if Odd e then (moebius e:ℝ) / e else 0,by simp⟩
theorem oddMu_apply (e:ℕ) :
    oddMu e = if Odd e then (moebius e:ℝ) / e else 0 := rfl
theorem oddMu_mult : oddMu.IsMultiplicative := by
  constructor
  · simp [oddMu_apply]
  intro m n h
  simp only [oddMu_apply,Nat.odd_mul,
    isMultiplicative_moebius.2 h,Int.cast_mul,Nat.cast_mul]
  by_cases hm : Odd m
  · by_cases hn : Odd n <;> simp [hm,hn,div_mul_div_comm]
  · simp [hm]
theorem density_eq (b:ℕ) : density b = (oddMu * (zeta : ArithmeticFunction ℝ)) b := by
  rw [coe_mul_zeta_apply,density,sum_filter]
  rfl
theorem density_mul {m n:ℕ} (hc : m.Coprime n) :
    density (m*n) = density m * density n := by
  simp only [density_eq]
  exact (oddMu_mult.mul isMultiplicative_zeta.natCast).2 hc
theorem density_prime_pow {p k:ℕ} (hp : p.Prime) (hk : 0 < k) :
    density (p^k) = if Odd p then 1 - 1/(p:ℝ) else 1 := by
  rw [density_eq,coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,sum_range_succ']
  have h : (∑ i ∈ range k,oddMu (p^(i+1))) = oddMu (p^(0+1)) := by
    refine sum_eq_single_of_mem 0 (mem_range.mpr hk) ?_
    intro i _ hi
    rw [oddMu_apply,moebius_apply_prime_pow hp (by omega),if_neg (show i+1 ≠ 1 by omega)]
    simp
  rw [h,pow_zero,zero_add,pow_one,oddMu_apply,oddMu_apply,
    moebius_apply_prime hp,moebius_apply_one]
  by_cases hodd : Odd p <;> simp [hodd]
  ring
theorem rho_prime_pow_mul {p k b:ℕ} (hp : p.Prime) (hk : 0 < k) (hb : ¬ p ∣ b) :
    SJ.rho (p^k * b) = (if Odd p then (p:ℝ)/(p+1) else 1) * SJ.rho b := by
  have hc := (hp.coprime_iff_not_dvd.mpr hb).pow_left k
  have hd : Disjoint (({p} : Finset ℕ).filter (fun x => 2 < x))
      (b.primeFactors.filter (fun x => 2 < x)) := by
    apply disjoint_left.2
    intro q hq hq'
    obtain rfl := mem_singleton.mp (mem_filter.mp hq).1
    exact hb (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq').1)
  unfold SJ.rho
  rw [hc.primeFactors_mul,Nat.primeFactors_pow _ hk.ne',hp.primeFactors,
    filter_union,prod_union hd,filter_singleton]
  simp only [hp.odd_iff]
  by_cases h : 2 < p
  · rw [if_pos h,if_pos (show 3 ≤ p from h),prod_singleton]
  · rw [if_neg h,if_neg (show ¬3 ≤ p from h),prod_empty]
theorem coeff_prime_mul {p k b:ℕ} (hp : p.Prime) (hk : 0 < k) (hb : ¬ p ∣ b)
    (ho : Odd p) (d:ℕ) :
    coeff b (p*d) = (-1/(p:ℝ)^2) * coeff (p^k * b) d := by
  have hc := hp.coprime_iff_not_dvd.mpr hb
  unfold coeff
  have hc' : d.Coprime (p^k*b) ↔ p.Coprime d ∧ d.Coprime b := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hk,Nat.coprime_comm (n := d) (m := p)]
  have hodd' : Odd (p*d) ∧ (p*d).Coprime b ↔ Odd d ∧ d.Coprime b := by
    rw [Nat.odd_mul,Nat.coprime_mul_iff_left,and_iff_right ho,and_iff_right hc]
  by_cases h : p.Coprime d
  · rw [isMultiplicative_moebius.2 h,moebius_apply_prime hp,Int.cast_mul,
      Int.cast_neg,Int.cast_one,Nat.cast_mul,mul_pow]
    by_cases hh : Odd d ∧ d.Coprime b
    · rw [if_pos (hodd'.mpr hh),if_pos (show Odd d ∧ d.Coprime (p^k*b) from
        ⟨hh.1,hc'.mpr ⟨h,hh.2⟩⟩),div_mul_div_comm]
    · rw [if_neg (mt hodd'.mp hh),if_neg (show ¬(Odd d ∧ d.Coprime (p^k*b)) from fun h' => hh ⟨h'.1,(hc'.mp h'.2).2⟩),mul_zero]
  · have hs : ¬Squarefree (p*d) := fun hh => h (Nat.coprime_of_squarefree_mul hh)
    rw [moebius_eq_zero_of_not_squarefree hs,if_neg (show ¬(Odd d ∧ d.Coprime (p^k*b)) from fun h' => h ((hc'.mp h'.2).1))]
    simp
theorem series_prime_pow {p k b:ℕ} (hp : p.Prime) (hk : 0 < k) (hb : ¬ p ∣ b)
    (ho : Odd p) :
    series b = (1 - 1/(p:ℝ)^2) * series (p^k * b) := by
  let g := fun d => coeff b d - coeff (p^k * b) d
  have hi : Function.Injective (fun d => p*d) := fun i j hij => Nat.mul_left_cancel hp.pos hij
  have hs : Function.support g ⊆ Set.range (fun d => p*d) := by
    intro d hd
    by_contra h
    have nd : ¬p ∣ d := fun ⟨t,ht⟩ => h ⟨t,ht.symm⟩
    have hc := (hp.coprime_iff_not_dvd.mpr nd).symm
    apply hd
    have hc' : d.Coprime (p^k*b) ↔ d.Coprime b := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hk,and_iff_right hc]
    simp [g,coeff,hc']
  have hterm (d:ℕ) : g (p*d) = (-1/(p:ℝ)^2) * coeff (p^k*b) d := by
    have hh : ¬(p*d).Coprime (p^k*b) := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hk,Nat.coprime_comm (n := p*d) (m := p),
        hp.coprime_iff_not_dvd]
      exact fun h => h.1 (dvd_mul_right _ _)
    dsimp only [g]
    rw [coeff_prime_mul hp hk hb ho,show coeff (p^k*b) (p*d) = 0 by simp [coeff,hh],sub_zero]
  have he : series b - series (p^k*b) = (-1/(p:ℝ)^2) * series (p^k*b) := by
    unfold series
    rw [← ((coeff_tail b (D := 1) le_rfl).1.tsum_sub
      (coeff_tail (p^k*b) (D := 1) le_rfl).1),← hi.tsum_eq hs,← tsum_mul_left]
    exact tsum_congr hterm
  rw [sub_mul,one_mul]
  rw [neg_div] at he
  linarith
theorem series_two_pow (b k:ℕ) : series (2^k*b) = series b := by
  unfold series
  refine tsum_congr fun d => ?_
  by_cases ho : Odd d
  · have h := (Nat.coprime_two_left.mpr ho).symm.pow_right k
    have h' : d.Coprime (2^k*b) ↔ d.Coprime b := by
      rw [Nat.coprime_mul_iff_right,and_iff_right h]
    simp only [coeff,h']
  · simp [coeff,ho]
theorem euler {b:ℕ} (hb : 0 < b) : density b * series b = SJ.rho b * series 1 := by
  induction b using Nat.recOnPrimePow with
  | zero => omega
  | one => simp [density,SJ.rho,sum_filter]
  | prime_pow_mul b p k hp hb' hk ih =>
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have hc := (hp.coprime_iff_not_dvd.mpr hb').pow_left k
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun e => hb' (by rw [e]; exact dvd_zero _)
    rw [density_mul hc,density_prime_pow hp hk,rho_prime_pow_mul hp hk hb',
      mul_assoc _ (SJ.rho b),← ih hb0]
    by_cases ho : Odd p
    · rw [if_pos ho,if_pos ho,series_prime_pow hp hk hb' ho]
      have h : (1 - 1/(p:ℝ)) = (p:ℝ)/(p+1) * (1 - 1/(p:ℝ)^2) := by
        field_simp
        ring
      rw [h]
      ring
    · have hp2 : p = 2 := by have := hp.two_le; rw [hp.odd_iff] at ho; omega
      rw [if_neg ho,if_neg ho,hp2,series_two_pow,mul_assoc]
theorem series_pos : 0 < series 1 := by
  have h := (coeff_tail 1 (D := 2) (by decide)).2
  norm_num [sum_range_succ,coeff,show ¬ Odd (2:ℕ) by decide] at h
  linarith [(abs_le.mp h).1]
end
end SC
namespace SC
open Finset ArithmeticFunction
noncomputable section
def progression (Q s:ℕ) := (Ioc 0 Q).filter (fun j => j % 4 = s)
def hits (X e r:ℕ) := (Ioc 0 X).filter (fun l => Odd l ∧ l % 4 = r ∧ e ∣ l)
theorem progress_card (Q s:ℕ) (hs : s = 1 ∨ s = 3) :
    (progression Q s).card = (Q+4-s)/4 := by
  symm
  rw [← card_range ((Q+4-s)/4)]
  refine card_bij (fun i _ => 4*i+s) ?_ ?_ ?_
  · intro i hi
    simp only [progression,mem_filter,mem_Ioc,mem_range] at *
    omega
  · intro i _ j _ he
    omega
  · intro j hj
    simp only [progression,mem_filter,mem_Ioc] at hj
    exact ⟨j/4,mem_range.mpr (by omega),by omega⟩
theorem odd_residue {e r:ℕ} (he : Odd e) (hr : r = 1 ∨ r = 3) :
    (e*r)%4 = 1 ∨ (e*r)%4 = 3 := by
  rw [Nat.mul_mod]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp he) with h|h <;>
    rcases hr with rfl|rfl <;> rw [h] <;> decide
theorem inv_residue {e r:ℕ} (he : Odd e) (hr : r = 1 ∨ r = 3) (j:ℕ) :
    (e*j)%4 = r ↔ j%4 = (e*r)%4 := by
  rw [Nat.mul_mod e j,Nat.mul_mod e r]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp he) with h|h <;>
    rcases hr with rfl|rfl <;> rw [h] <;> omega
theorem hits_card (X:ℕ) {e r:ℕ} (he : Odd e) (hr : r = 1 ∨ r = 3) :
    (hits X e r).card = (X/e + 4 - (e*r)%4)/4 := by
  rw [← progress_card _ _ (odd_residue he hr)]
  symm
  refine card_bij (fun j _ => e*j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨h,hs⟩ := mem_filter.mp hj
    have h' := mem_Ioc.mp h
    have hjr := (inv_residue he hr j).mpr hs
    have hoj : Odd (e*j) := Nat.odd_iff.mpr (Nat.odd_mod_four_iff.mpr (hjr ▸ hr))
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos he.pos h'.1,?_⟩,hoj,hjr,dvd_mul_right _ _⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le he.pos).mp h'.2
  · exact fun _ _ _ _ heq => Nat.mul_left_cancel he.pos heq
  · intro l hl
    obtain ⟨h,_,hr',j,rfl⟩ := mem_filter.mp hl
    obtain ⟨hpos,hb⟩ := mem_Ioc.mp h
    refine ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.pos_of_mul_pos_left hpos),?_⟩,
      (inv_residue he hr j).mp hr'⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le he.pos,mul_comm]
    exact hb
theorem hits_error (T:ℕ) {d e r:ℕ} (hd : 0 < d) (he : Odd e) (hr : r = 1 ∨ r = 3) :
    |((hits (T / d^2) e r).card:ℝ) - T / (4 * (d:ℝ)^2 * e)| ≤ 1 := by
  let v := d^2 * e
  let w := (T/v+4-(e*r)%4)/4
  have hv : 0 < v := Nat.mul_pos (by positivity) he.pos
  have hw : (hits (T / d^2) e r).card = w := by
    rw [hits_card _ he hr,Nat.div_div_eq_div_mul]
  have htv := Nat.zero_le (T/v)
  have h1 : 4*w ≤ T/v + 4 := by unfold w; omega
  have h2 : T/v + 1 ≤ 4*(w+1) := by unfold w; omega
  have h3 : (4:ℝ) * w * v ≤ T + 4 * (v:ℝ) := by
    have hl : 4*w*v ≤ T + 4*v := calc
      _ ≤ (T/v+4)*v := Nat.mul_le_mul_right _ h1
      _ = v*(T/v)+4*v := by ring
      _ ≤ T + 4*v := Nat.add_le_add_right (Nat.mul_div_le T v) _
    exact_mod_cast hl
  have h4 : (T:ℝ) ≤ v*(4*((w:ℝ)+1)) := by
    exact_mod_cast (Nat.lt_mul_div_succ T hv).le.trans (Nat.mul_le_mul_left v h2)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  rw [hw,show 4 * (d:ℝ)^2 * e = 4 * (v:ℝ) by unfold v; push_cast; ring,abs_le]
  constructor <;> field_simp <;> linarith
theorem coprime_sum {l b:ℕ} (hl : Odd l) (hb : 0 < b) :
    (if l.Coprime b then (1:ℝ) else 0) =
      ∑ e ∈ b.divisors.filter Odd,if e ∣ l then (moebius e:ℝ) else 0 := by
  have hg := Nat.gcd_pos_of_pos_right l hb
  have he : (b.divisors.filter Odd).filter (fun e => e ∣ l) = (l.gcd b).divisors := by
    ext e
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.1⟩,hg.ne'⟩,
      fun h => ⟨⟨⟨h.1.2,hb.ne'⟩,hl.of_dvd_nat h.1.1⟩,h.1.1⟩⟩
  rw [← sum_filter,he,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,
    one_apply,Int.cast_ite,Int.cast_one,Int.cast_zero]
def coarse (X b r:ℕ):ℝ :=
  ∑ l ∈ (Ioc 0 X).filter Odd,if l % 4 = r ∧ l.Coprime b then 1 else 0
theorem coarse_eq (X r:ℕ) {b:ℕ} (hb : 0 < b) :
    coarse X b r = ∑ e ∈ b.divisors.filter Odd,
      (moebius e:ℝ) * (hits X e r).card := by
  calc
    _ = ∑ l ∈ (Ioc 0 X).filter Odd,∑ e ∈ b.divisors.filter Odd,
        if l % 4 = r ∧ e ∣ l then (moebius e:ℝ) else 0 := by
      refine sum_congr rfl fun l hl => ?_
      by_cases h : l % 4 = r
      · simpa only [h,true_and] using coprime_sum (mem_filter.mp hl).2 hb
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
theorem mu_bound (d:ℕ) : |(moebius d:ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))
theorem density_bound (b:ℕ) : |density b| ≤ (b.divisors.card:ℝ) := by
  unfold density
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ b.divisors.filter Odd,(1:ℝ) := by
      refine sum_le_sum fun e he => ?_
      have he' : (1:ℝ) ≤ e := by exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp he).1
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e)]
      exact (div_le_one (by linarith)).mpr ((mu_bound e).trans he')
    _ ≤ _ := by simpa using Nat.cast_le (α := ℝ) |>.mpr (card_filter_le b.divisors Odd)
theorem coarse_error (T:ℕ) {d b r:ℕ} (hd : 0 < d) (hb : 0 < b)
    (hr : r = 1 ∨ r = 3) :
    |coarse (T/d^2) b r - (T:ℝ)/4 * density b / (d:ℝ)^2| ≤ (b.divisors.card:ℝ) := by
  rw [coarse_eq _ _ hb,density,mul_sum,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ b.divisors.filter Odd,(1:ℝ) := by
      refine sum_le_sum fun e he => ?_
      rw [show (T:ℝ)/4*((moebius e:ℝ)/e)/d^2 =
        (moebius e:ℝ)*(T / (4*(d:ℝ)^2*e)) by ring,
        ← mul_sub,abs_mul]
      exact mul_le_one₀ (mu_bound e) (abs_nonneg _) (hits_error T hd (mem_filter.mp he).2 hr)
    _ ≤ _ := by simpa using Nat.cast_le (α := ℝ) |>.mpr (card_filter_le b.divisors Odd)
theorem square_preserves {d:ℕ} (hd : Odd d) (l:ℕ) : d^2*l % 4 = l % 4 := by
  rw [Nat.mul_mod,sq,Nat.mul_mod d d]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hd) with h|h <;> rw [h] <;> omega
def indices (T b:ℕ) := (Icc 1 T).filter (fun d => Odd d ∧ d.Coprime b)
theorem expand_rows (T b r:ℕ) :
    (count T b r:ℝ) =
    ∑ d ∈ indices T b,(moebius d:ℝ) * coarse (T/d^2) b r := by
  let W (m:ℕ) := if m % 4 = r ∧ m.Coprime b then (1:ℝ) else 0
  have h := MJ.reindex_full 1 0 T one_ne_zero W
  have hfilter : (Icc 1 T).filter (fun d => Odd d ∧ d.Coprime 1) =
      (Icc 1 T).filter Odd := by ext; simp
  rw [hfilter] at h
  simp only [jacobiSym.one_right,Int.cast_one,one_mul,Nat.zero_div] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [count,← sum_boole]
    refine sum_congr rfl fun m _ => ?_
    rw [BJ.moebius_indicator]
    by_cases hm : Odd m ∧ Squarefree m
    · simp [W,hm]
    · simp only [← and_assoc,hm,false_and,if_false,zero_mul]
  · have hs : indices T b = ((Icc 1 T).filter Odd).filter (fun d => d.Coprime b) := by
      rw [filter_filter]; rfl
    rw [hs,sum_filter (fun d:ℕ => d.Coprime b)]
    refine sum_congr rfl fun d hd => ?_
    have hd' : Odd d := (mem_filter.mp hd).2
    by_cases hc : d.Coprime b
    · rw [if_pos hc,coarse]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      simp only [W,square_preserves hd',Nat.coprime_mul_iff_left,
        Nat.coprime_pow_left_iff (by decide : 0 < 2),and_iff_right hc]
    · simp [W,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0 < 2),hc]
theorem expand (T b r:ℕ) :
    (count T b r:ℝ) =
    ∑ d ∈ indices T.sqrt b,(moebius d:ℝ) * coarse (T/d^2) b r := by
  rw [expand_rows]
  symm
  have sub : indices T.sqrt b ⊆ indices T b := by
    intro d hd
    obtain ⟨h,ho⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans (Nat.sqrt_le_self _)⟩,ho⟩
  apply sum_subset sub
  intro d hd he
  obtain ⟨hm,ho⟩ := mem_filter.mp hd
  have hgt : T.sqrt < d := lt_of_not_ge (fun hh =>
    he (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,hh⟩,ho⟩))
  simp [coarse,Nat.div_eq_of_lt (Nat.sqrt_lt'.mp hgt)]
theorem sum_coeff (D b:ℕ) :
    (∑ d ∈ range (D+1),coeff b d) =
    ∑ d ∈ indices D b,(moebius d:ℝ) / (d:ℝ)^2 := by
  have hi : range (D+1) = Icc 0 D := by ext x; simp
  have hj : Ioc 0 D = Icc 1 D := by ext x; simp; omega
  rw [hi,Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons,hj,indices,sum_filter]
  simp only [coeff,Nat.not_odd_zero,false_and,if_false,zero_add]
theorem truncated_error (T:ℕ) {b r:ℕ} (hb : 0 < b) (hr : r = 1 ∨ r = 3) :
    |(count T b r:ℝ) - (T:ℝ)/4 * density b * ∑ d ∈ range (T.sqrt+1),coeff b d| ≤
      (b.divisors.card:ℝ) * Real.sqrt T := by
  rw [expand,sum_coeff,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ indices T.sqrt b,(b.divisors.card:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [show (T:ℝ)/4*density b*((moebius d:ℝ)/d^2) =
        (moebius d:ℝ)*((T:ℝ)/4*density b/d^2) by ring,← mul_sub,abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _)).trans ?_
      exact coarse_error T (mem_Icc.mp (mem_filter.mp hd).1).1 hb hr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      have hc : (indices T.sqrt b).card ≤ T.sqrt := by
        unfold indices
        simpa using card_filter_le (Icc 1 T.sqrt) (fun d => Odd d ∧ d.Coprime b)
      exact mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr hc).trans Real.nat_sqrt_le_real_sqrt) (Nat.cast_nonneg _)
theorem sqrt_ratio {T:ℕ} (hT : 1 ≤ T) :
    (T:ℝ)/4 * (1 / (T.sqrt:ℝ)) ≤ Real.sqrt T := by
  have hD := Nat.sqrt_pos.mpr hT
  have hD' : (1:ℝ) ≤ T.sqrt := by exact_mod_cast hD
  have hD0 : (0:ℝ) < T.sqrt := by linarith
  have hroot : Real.sqrt T < (T.sqrt:ℝ) + 1 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt T
  have hh : Real.sqrt T ≤ 4 * T.sqrt := by linarith
  have hh' := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg T)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hh'
  field_simp
  linarith
theorem estimate {T b r:ℕ} (hT : 1 ≤ T) (hb : 0 < b) (hr : r = 1 ∨ r = 3) :
    |(count T b r:ℝ) - (T:ℝ)/4 * density b * series b| ≤
      2 * (b.divisors.card:ℝ) * Real.sqrt T := by
  have ht := (coeff_tail b (Nat.sqrt_pos.mpr hT)).2
  refine (abs_sub_le _ ((T:ℝ)/4 * density b *
    ∑ d ∈ range (T.sqrt+1),coeff b d) _).trans ?_
  rw [abs_sub_comm ((T:ℝ)/4 * density b *
    ∑ d ∈ range (T.sqrt+1),coeff b d) ((T:ℝ)/4 * density b * series b),
    ← mul_sub,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)/4)]
  refine (add_le_add (truncated_error T hb hr) (mul_le_mul
    (mul_le_mul_of_nonneg_left (density_bound b) (by positivity)) ht (abs_nonneg _)
    (by positivity))).trans ?_
  linarith [mul_le_mul_of_nonneg_left (sqrt_ratio hT) (Nat.cast_nonneg (α:=ℝ) b.divisors.card)]
theorem estimate_rho {T b r:ℕ} (hT : 1 ≤ T) (hb : 0 < b) (hr : r = 1 ∨ r = 3) :
    |(count T b r:ℝ) - (series 1 / 4) * SJ.rho b * T| ≤
      2 * (b.divisors.card:ℝ) * Real.sqrt T := by
  have h := estimate hT hb hr
  rwa [mul_assoc ((T:ℝ)/4),euler hb,
    show (T:ℝ)/4 * (SJ.rho b * series 1) = (series 1 / 4) * SJ.rho b * T by ring] at h
def classSum (T b r k:ℕ):ℝ :=
  ∑ n ∈ (Ioc 0 T).filter (fun n => Odd n ∧ Squarefree n ∧ n % 4 = r ∧ n.Coprime b),
    (jacobiSym (k:ℤ) n:ℝ)
theorem square_count (T b r:ℕ) {k:ℕ} (hs : IsSquare k) :
    classSum T b r k = (count T (b*k) r:ℝ) := by
  let s := (Ioc 0 T).filter (fun n => Odd n ∧ Squarefree n ∧ n % 4 = r ∧ n.Coprime b)
  have he : (Ioc 0 T).filter (fun n => Odd n ∧ Squarefree n ∧ n % 4 = r ∧ n.Coprime (b*k)) =
      s.filter (fun n => n.Coprime k) := by
    ext n
    simp only [s,mem_filter,Nat.coprime_mul_iff_right,and_assoc]
  rw [count,he,← sum_boole]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≠ 0 := (mem_Ioc.mp (mem_filter.mp hn).1).1.ne'
  obtain ⟨e,he'⟩ := hs
  rw [← sq] at he'
  have ha := MJ.jacobi_sq_mul e 1 n hn'
  rw [mul_one,Nat.cast_one,jacobiSym.one_left] at ha
  rw [he',ha]
  simp only [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  by_cases h : e.Coprime n
  · rw [if_pos h,if_pos h.symm,Int.cast_one]
  · simp [h,show ¬ n.Coprime e from fun hc => h hc.symm]
theorem estimate_square {T b r k:ℕ} (hT : 1 ≤ T) (hb : 0 < b) (hr : r = 1 ∨ r = 3)
    (hk : 0 < k) (hs : IsSquare k) :
    |classSum T b r k - (series 1 / 4) * SJ.rho (b*k) * T| ≤
      2 * ((b*k).divisors.card:ℝ) * Real.sqrt T := by
  rw [square_count _ _ _ hs]
  exact estimate_rho hT (Nat.mul_pos hb hk) hr
end
end SC
namespace SJ
open Finset
lemma divmem {Y X d l:ℕ} (hd : 0 < d) :
    l ∈ Ioc (Y / d) (X / d) ↔ d * l ∈ Ioc Y X := by
  rw [mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd,Nat.mul_comm l]
lemma divisor_reindex (Y X:ℕ) (f:ℕ → ℝ) :
    (∑ m ∈ Ioc Y X,(m.divisors.card:ℝ) * f m) =
      ∑ d ∈ Icc 1 X,∑ l ∈ Ioc (Y / d) (X / d),f (d * l) := by
  simp only [← nsmul_eq_mul,← sum_const]
  symm
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun x _ => ⟨x.1 * x.2,x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,l⟩ hdl
    obtain ⟨hd,hl⟩ := mem_sigma.mp hdl
    have hm := (divmem (mem_Icc.mp hd).1).mp hl
    refine mem_sigma.mpr ⟨hm,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1).ne'⟩⟩
  · rintro ⟨d,l⟩ hdl ⟨e,k⟩ _ heq
    have he : d = e := congrArg (fun x : Σ _:ℕ,ℕ => x.2) heq
    subst e
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hdl).1).1
    have hk : d * l = d * k := congrArg Sigma.fst heq
    rw [Nat.mul_left_cancel hd hk]
  · rintro ⟨m,d⟩ hmd
    obtain ⟨hm,hd⟩ := mem_sigma.mp hmd
    have hm' := mem_Ioc.mp hm
    have hpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdm := Nat.dvd_of_mem_divisors hd
    have hle : d ≤ X := (Nat.le_of_dvd (Nat.zero_lt_of_lt hm'.1) hdm).trans hm'.2
    obtain ⟨l,hl⟩ := hdm
    refine ⟨⟨d,l⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,?_⟩,?_⟩
    · exact (divmem hpos).mpr (hl ▸ hm)
    · exact congrArg (fun t => (⟨t,d⟩ : Σ _:ℕ,ℕ)) hl.symm
lemma harmonic_ub (D:ℕ) :
    (∑ e ∈ Icc 1 D,(e:ℝ)⁻¹) ≤ 1 + Real.log D := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log D
theorem divisor_mean {D:ℕ} (_hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 D,(d.divisors.card:ℝ)) ≤ (D:ℝ) * (1 + Real.log D) := by
  have h := divisor_reindex 0 D (fun _ => 1)
  simp only [mul_one,Nat.zero_div,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at h
  rw [show Icc 1 D = Ioc 0 D by ext; simp only [mem_Icc,mem_Ioc]; omega,h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_ub D) (Nat.cast_nonneg D))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← div_eq_mul_inv]
  exact avg_floor_lower _ _ (mem_Icc.mp he).1
lemma divisor_inv_tail {Y X:ℕ} (hY : 1 ≤ Y) :
    (∑ d ∈ Ioc Y X,1 / (d:ℝ)^2) ≤ 1 / (Y:ℝ) := by
  by_cases hYX : Y ≤ X
  · have h : (∑ d ∈ Ioc Y X,1 / (d:ℝ) ^ 2) ≤ 1 / (Y:ℝ) - 1 / (X:ℝ) := by
      induction X,hYX using Nat.le_induction with
      | base => simp
      | succ X hX ih =>
        have hpos : 0 < (X:ℝ) := Nat.cast_pos.mpr (hY.trans hX)
        have step : 1 / ((X:ℝ) + 1) ^ 2 ≤ 1 / (X:ℝ) - 1 / ((X:ℝ) + 1) := by
          field_simp
          linarith
        rw [sum_Ioc_succ_top hX]
        simp only [Nat.cast_succ]
        exact (add_le_add ih step).trans_eq (by ring)
    exact h.trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hYX),sum_empty]
    positivity
lemma divisor_inv_mass (X:ℕ) :
    (∑ d ∈ Ioc 0 X,1 / (d:ℝ)^2) ≤ 2 := by
  by_cases h : 1 ≤ X
  · have ht := divisor_inv_tail (Y := 1) (X := X) le_rfl
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) h]
    norm_num at ht ⊢
    linarith
  · have : X = 0 := by omega
    norm_num [this]
theorem divisor_tail {D B:ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Ioc D B,(d.divisors.card:ℝ) / (d:ℝ)^2) ≤ 4 * (1 + Real.log D) / D := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hl := Real.log_nonneg (show 1 ≤ (D:ℝ) by exact_mod_cast hD)
  by_cases hDB : D ≤ B
  · have h := divisor_reindex D B (fun d => 1 / (d:ℝ)^2)
    simp only [mul_one_div] at h
    rw [h,show Icc 1 B = Ioc 0 B by ext; simp only [mem_Icc,mem_Ioc]; omega,
      ← sum_Ioc_consecutive _ (Nat.zero_le _) hDB,
      show Ioc 0 D = Icc 1 D by ext; simp only [mem_Icc,mem_Ioc]; omega]
    refine le_trans (b := 2 / (D:ℝ) * (1 + Real.log D) + 2 * (1 / (D:ℝ))) (add_le_add ?_ ?_) ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_ub D) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      obtain ⟨hp,heD⟩ := mem_Icc.mp he
      have hu : 1 ≤ D / e := Nat.div_pos heD hp
      have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr hp
      have hu' : 1 ≤ ((D/e:ℕ):ℝ) := by exact_mod_cast hu
      have hu0 : 0 < ((D/e:ℕ):ℝ) := zero_lt_one.trans_le hu'
      have hd' : (D:ℝ) ≤ 2 * e * ((D/e:ℕ):ℝ) := by
        have hlt : (D:ℝ) < e * (((D/e:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ D hp
        nlinarith
      refine le_trans (b := (1/(e:ℝ)^2) * ∑ l ∈ Ioc (D/e) (B/e),1/(l:ℝ)^2) ?_ ?_
      · rw [mul_sum]
        exact le_of_eq (sum_congr rfl fun l _ => by rw [Nat.cast_mul,mul_pow,div_mul_div_comm,one_mul])
      · refine le_trans (mul_le_mul_of_nonneg_left (divisor_inv_tail hu) (by positivity)) ?_
        field_simp
        linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_inv_tail (X := B) hD) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      rw [Nat.div_eq_of_lt (mem_Ioc.mp he).1,mul_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_inv_mass (B/e)) (by positivity))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun l _ => by rw [Nat.cast_mul,mul_pow,div_mul_div_comm,one_mul])
    · field_simp
      linarith
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hDB),sum_empty]
    positivity
end SJ
namespace AM
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
def clip (x:ℝ) := min 1 (max 0 (x-1))
def g (x:ℝ) := clip x ^ 2 * (3-2*clip x)
def q (t:ℝ) := 1 - g (t^2)
def mass:ℝ := ∫ t in (0:ℝ)..2,q t
lemma g_cont : Continuous g := by unfold g clip; fun_prop
lemma q_cont : Continuous q := by unfold q; exact continuous_const.sub (g_cont.comp (continuous_id.pow 2))
lemma low {x:ℝ} (hx : x ≤ 1) : g x = 0 := by
  simp [g,clip,max_eq_left (sub_nonpos.mpr hx)]
lemma high {x:ℝ} (hx : 2 ≤ x) : g x = 1 := by
  have h : 1 ≤ max 0 (x-1) := le_max_of_le_right (by linarith)
  norm_num [g,clip,min_eq_left h]
lemma q_nonneg (t:ℝ) : 0 ≤ q t := by
  have h : 0 ≤ clip (t^2) := le_min zero_le_one (le_max_left _ _)
  unfold q g
  rw [show 1 - clip (t^2)^2 * (3-2*clip (t^2)) = (1-clip (t^2))^2 * (1+2*clip (t^2)) by ring]
  positivity
lemma q_zero {t:ℝ} (ht : 2 ≤ t) : q t = 0 := by
  simp [q,high (by nlinarith : 2 ≤ t^2)]
theorem mass_pos : 0 < mass := by
  have h : (∫ t in (0:ℝ)..1,q t) = 1 := by
    calc
      _ = ∫ _t in (0:ℝ)..1,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        simp [q,low (by nlinarith [ht.1,ht.2] : t^2 ≤ 1)]
      _ = _ := by simp
  have hn : 0 ≤ ∫ t in (1:ℝ)..2,q t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => q_nonneg t)
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (q_cont.intervalIntegrable 0 1) (q_cont.intervalIntegrable 1 2)]
  linarith
lemma dilation {v:ℝ} (hv : 1 ≤ v) :
    (∫ t in (0:ℝ)..2,(q t - q (t * v))) = mass * (1 - 1 / v) := by
  have hp : 0 < v := by linarith
  have he : (∫ t in (2:ℝ)..2*v,q t) = 0 := by
    have h : (∫ t in (2:ℝ)..2*v,q t) = ∫ _t in (2:ℝ)..2*v,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : 2 ≤ 2*v)] at ht
      exact q_zero ht.1
    simp [h]
  have hc : Continuous (fun t => q (t*v)) := q_cont.comp (continuous_id.mul continuous_const)
  rw [intervalIntegral.integral_sub (q_cont.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_mul_right q hp.ne',zero_mul,smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (q_cont.intervalIntegrable 0 2) (q_cont.intervalIntegrable 2 (2*v)),he]
  unfold mass
  ring
lemma rect_swap {R:ℝ} (hR : 1 ≤ R) (f:ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 2 ×ˢ Icc 1 R)) :
    (∫ t in (0:ℝ)..2,∫ v in (1:ℝ)..R,f t v) =
      ∫ v in (1:ℝ)..R,∫ t in (0:ℝ)..2,f t v := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    intervalIntegral.integral_of_le hR]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
def dual (z R t:ℝ):ℝ :=
  ∫ v in (1:ℝ)..R,(q t - q (t * Real.sqrt v)) * KJ.f (2*Real.pi*z^2) v / v
theorem dual_identity (z:ℝ) {R:ℝ} (hR : 1 ≤ R) :
    (∫ t in (0:ℝ)..2,dual z R t) = mass * KJ.Jint (2*Real.pi*z^2) R := by
  unfold dual KJ.Jint
  rw [rect_swap hR (fun t v => (q t - q (t * Real.sqrt v)) * KJ.f (2*Real.pi*z^2) v / v),
    ← intervalIntegral.integral_const_mul]
  · apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hR] at hv
    dsimp only
    rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const,
      dilation (Real.one_le_sqrt.mpr hv.1)]
    unfold KJ.H
    ring
  · have hq := q_cont
    simp only [KJ.f]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact (zero_lt_one.trans_le hx.2.1).ne'
theorem dual_limit {z:ℝ} (hz : 0 < z) :
    Tendsto (fun R => ∫ t in (0:ℝ)..2,dual z R t) atTop (𝓝 (mass * (SJ.J z / 2))) := by
  obtain ⟨L,_,h⟩ := KJ.Jint_lim (by positivity : 0 < 2*Real.pi*z^2)
  have he : SJ.J z = 2 * (L / (2 * Real.pi * z^2)^2) := by
    rw [← h.limUnder_eq]
    unfold SJ.J KJ.Jint KJ.H KJ.f
    simp only [div_mul_eq_mul_div]
  rw [he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (h.const_mul mass).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  exact (dual_identity z hR).symm
end
end AM
namespace AM
lemma g_pos (x:ℝ) : 0 ≤ g x := by
  have hx : clip x ≤ 1 := min_le_left _ _
  exact mul_nonneg (sq_nonneg _) (by linarith)
lemma g_le (x:ℝ) : g x ≤ 1 := by
  have h : 0 ≤ clip x := le_min zero_le_one (le_max_left _ _)
  apply sub_nonneg.mp
  unfold g
  rw [show 1 - clip x^2 * (3-2*clip x) = (1-clip x)^2 * (1+2*clip x) by ring]
  positivity
theorem g_mono : Monotone g := by
  intro a b hab
  have h : clip a ≤ clip b := min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have ha : 0 ≤ clip a := le_min zero_le_one (le_max_left _ _)
  have hb : 0 ≤ clip b := ha.trans h
  have h1 : clip a ≤ 1 := min_le_left _ _
  have h2 : clip b ≤ 1 := min_le_left _ _
  have h3 : 0 ≤ 3*(clip b + clip a) - 2*((clip b)^2 + clip b * clip a + (clip a)^2) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h1),mul_nonneg ha (sub_nonneg.mpr h2),
      mul_nonneg hb (sub_nonneg.mpr h1),mul_nonneg hb (sub_nonneg.mpr h2)]
  unfold g
  linarith only [mul_nonneg (sub_nonneg.mpr h) h3]
end AM
namespace AM
open Filter Finset ArithmeticFunction
open scoped Topology
noncomputable section
lemma g_mid {x:ℝ} (hx : 1 ≤ x) (hy : x ≤ 2) :
    g x = (x-1)^2 * (3-2*(x-1)) := by
  rw [g,clip,max_eq_right (by linarith),min_eq_right (by linarith)]
lemma cubic_cdf {X N:ℕ} (hX : 1 ≤ X) (hl : X ≤ N) (hh : N ≤ 2*X) :
    DJ.cubic X N = (X:ℝ)^3 * g ((N:ℝ)/X) := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have h1 : (1:ℝ) ≤ N/(X:ℝ) := (one_le_div hx).mpr (Nat.cast_le.mpr hl)
  have h2 : (N:ℝ)/X ≤ 2 := (div_le_iff₀ hx).mpr (by exact_mod_cast hh)
  rw [DJ.cubic,g_mid h1 h2]
  field_simp
theorem cubic_mass {X n m:ℕ} (hX : 1 ≤ X) (hn : n ≤ 2*X) (hm : X ≤ m) :
    DJ.mass (DJ.cubicWeight X) X n m =
      (X:ℝ)^3 * max 0 (g ((m:ℝ)/X) - g ((n:ℝ)/X)) := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hL : g ((↑(max X n):ℝ)/X) = g ((n:ℝ)/X) := by
    rcases le_total X n with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,div_self hx.ne',low le_rfl,low ((div_le_one hx).mpr (Nat.cast_le.mpr h))]
  have hU : g ((↑(min (2*X) m):ℝ)/X) = g ((m:ℝ)/X) := by
    rcases le_total m (2*X) with h|h
    · rw [min_eq_right h]
    rw [min_eq_left h,high ((le_div_iff₀ hx).mpr (by push_cast; exact le_rfl)),
      high ((le_div_iff₀ hx).mpr (by exact_mod_cast h))]
  rw [DJ.cubic_mass]
  split_ifs with h
  · have hnm : n ≤ m := by omega
    have he := g_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnm) hx.le)
    rw [max_eq_right (sub_nonneg.mpr he),cubic_cdf hX (by omega) (by omega),
      cubic_cdf hX (by omega) (by omega),hL,hU,mul_sub]
  · have hmn : m ≤ n := by omega
    have he := g_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hx.le)
    rw [max_eq_left (sub_nonpos.mpr he),mul_zero]
def weight (X n m:ℕ):ℝ := max 0 (g ((m:ℝ)/X) - g ((n:ℝ)/X)) / m
def row (X M d n:ℕ):ℝ :=
  ∑ l ∈ (Ioc 0 (M / d^2)).filter (fun l => Odd l ∧ ¬ IsSquare l),
    (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l
def part (X M d:ℕ):ℝ :=
  ((moebius d:ℤ):ℝ) / (d:ℝ)^2 *
    ∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),row X M d n
def finiteMean (X M:ℕ):ℝ := ∑ d ∈ (Ioc 0 M).filter Odd,part X M d
theorem row_formula {X:ℕ} (hX : 1 ≤ X) (M n:ℕ) (hn : 0 < n) :
    (∑ m ∈ Ioc X M,(jacobiSym (m:ℤ) n:ℝ) * ((moebius (2*m):ℤ):ℝ)^2 * weight X n m) =
    ∑ d ∈ (Ioc 0 M).filter (fun d => Odd d ∧ d.Coprime n),
      ((moebius d:ℤ):ℝ) / (d:ℝ)^2 * row X M d n := by
  rw [MJ.reindex_jacobi n X M hn.ne' hX,show Icc 1 M = Ioc 0 M by
    ext; simp only [mem_Icc,mem_Ioc]; omega]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := (mem_Ioc.mp (mem_filter.mp hd).1).1
  have he : row X M d n =
      ∑ l ∈ (Ioc (X/d^2) (M/d^2)).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l := by
    symm
    unfold row
    refine sum_subset (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)) ?_
    intro l hl hnot
    have h : l ≤ X/d^2 := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp (mem_filter.mp hl).1).2⟩,
        (mem_filter.mp hl).2⟩)
    have hu : (d:ℝ)^2*l/X ≤ 1 := by
      apply (div_le_one (Nat.cast_pos.mpr hX : 0 < (X:ℝ))).mpr
      have h' := (Nat.le_div_iff_mul_le (by positivity : 0 < d^2)).mp h
      rw [mul_comm]
      exact_mod_cast h'
    simp only [low hu,max_eq_left (sub_nonpos.mpr (g_pos _)),mul_zero,zero_div]
  rw [he,mul_sum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  unfold weight
  push_cast
  ring
theorem partial_eq {X:ℕ} (hX : 1 ≤ X) (M:ℕ) :
    (∑ n ∈ (Ioc 1 (2 * X)).filter (fun n => Odd n ∧ Squarefree n),
        ∑ m ∈ Ioc X M,DJ.mass (DJ.cubicWeight X) X n m *
          ((jacobiSym (m:ℤ) n:ℝ) * ((moebius (2*m):ℤ):ℝ)^2 / m)) =
      (X:ℝ)^3 * finiteMean X M := by
  let A := (Ioc 1 (2*X)).filter (fun n => Odd n ∧ Squarefree n)
  let B := (Ioc 0 M).filter Odd
  have he (d:ℕ) : (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n)
      = A.filter (fun n => d.Coprime n) := by simp only [A,filter_filter]
  have hb (n:ℕ) : (Ioc 0 M).filter (fun d => Odd d ∧ d.Coprime n)
      = B.filter (fun d => d.Coprime n) := by simp only [B,filter_filter]
  unfold finiteMean part
  simp_rw [he,sum_filter (s := A),mul_sum]
  rw [sum_comm (s := B) (t := A)]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hu,hv⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have h := row_formula hX M n (by omega)
  rw [hb,sum_filter] at h
  calc
    _ = (X:ℝ)^3 * (∑ m ∈ Ioc X M,(jacobiSym (m:ℤ) n:ℝ) *
          ((moebius (2*m):ℤ):ℝ)^2 * weight X n m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [cubic_mass hX hv (mem_Ioc.mp hm).1.le,weight]
      ring
    _ = _ := by
      rw [h,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      split <;> simp
def mean (X:ℕ):ℝ := DJ.completedAvg DJ.cubicWeight X / (X:ℝ)^3
theorem partial_limit {X:ℕ} (hx : 1 ≤ X) :
    Tendsto (finiteMean X) atTop (𝓝 (mean X)) := by
  refine ((DJ.completedAvg_tendsto DJ.cubicWeight X).div_const ((X:ℝ)^3)).congr' ?_
  refine Eventually.of_forall fun M => ?_
  have h : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  dsimp only
  rw [partial_eq hx,mul_div_cancel_left₀ _ (by positivity)]
end
end AM
namespace AM
open Finset
noncomputable section
lemma odd_interval_short {n:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (L B:ℕ) :
    |∑ l ∈ (Ioc L B).filter Odd,(jacobiSym (l:ℤ) n:ℝ)| ≤ 6*(n:ℝ)^(2/3:ℝ) := by
  let b := 2*((L+1)/2)+1
  let s := range ((B+1)/2 - (L+1)/2)
  have he : (Ioc L B).filter Odd = s.image (fun i:ℕ => 2*i+b) := by
    ext i
    simp only [mem_filter,mem_Ioc,Nat.odd_iff,mem_image,mem_range,b,s]
    constructor
    · intro h
      exact ⟨i / 2 - (L+1)/2,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  have hi : Set.InjOn (fun i:ℕ => 2*i+b) (↑s : Set ℕ) := by
    intro i _ j _ heq
    dsimp at heq
    omega
  rw [he,sum_image hi]
  exact CJ.affine_short hn ho hs ho.coprime_two_right b _
lemma partial_inv {a:ℕ → ℝ} {C:ℝ} {L:ℕ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (ha : ∀ B:ℕ,|∑ m ∈ Ioc L B,a m| ≤ C) (B:ℕ) :
    |∑ m ∈ Ioc L B,a m / m| ≤ C / L := by
  by_cases hLB : L ≤ B
  · have aux : |(∑ m ∈ Ioc L B,a m / m) - (∑ m ∈ Ioc L B,a m) / B| ≤
        C / L - C / B := by
      induction B,hLB using Nat.le_induction with
      | base => simp
      | succ B hB ih =>
        have hx : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B from hL.trans hB)
        have hy : (B:ℝ) ≤ ↑(B+1) := Nat.cast_le.mpr (Nat.le_succ B)
        have hz := sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hx hy)
        rw [sum_Ioc_succ_top hB,sum_Ioc_succ_top hB]
        calc
          _ = |((∑ m ∈ Ioc L B,a m / m) - (∑ m ∈ Ioc L B,a m) / B) +
                (∑ m ∈ Ioc L B,a m) * (1 / (B:ℝ) - 1 / (↑(B+1):ℝ))| := by
            congr 1
            ring
          _ ≤ _ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul,abs_of_nonneg hz]
            exact (add_le_add ih (mul_le_mul_of_nonneg_right (ha B) hz)).trans_eq (by ring)
    calc
      _ = |((∑ m ∈ Ioc L B,a m / m) - (∑ m ∈ Ioc L B,a m) / B) +
          (∑ m ∈ Ioc L B,a m) / B| := by rw [sub_add_cancel]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
        exact (add_le_add aux (div_le_div_of_nonneg_right (ha B)
          (Nat.cast_nonneg _))).trans_eq (sub_add_cancel _ _)
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty,abs_zero]
    positivity
lemma odd_inv_short {n L:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n)
    (hL : 1 ≤ L) (B:ℕ) :
    |∑ l ∈ (Ioc L B).filter Odd,(jacobiSym (l:ℤ) n:ℝ) / l| ≤ 6*(n:ℝ)^(2/3:ℝ)/L := by
  let a := fun l:ℕ => if Odd l then (jacobiSym (l:ℤ) n:ℝ) else 0
  have ha (B:ℕ) : |∑ l ∈ Ioc L B,a l| ≤ 6*(n:ℝ)^(2/3:ℝ) := by
    simpa only [a,sum_filter] using odd_interval_short hn ho hs L B
  simpa only [a,sum_filter,ite_div,zero_div] using partial_inv hL (by positivity) ha B
lemma inv_square_sum {D:ℕ} (hD : 1 ≤ D) (M:ℕ) :
    (∑ d ∈ Ioc D M,1 / (d:ℝ)^2) ≤ 1 / (D:ℝ) := by
  by_cases hDM : D ≤ M
  · have aux : (∑ d ∈ Ioc D M,1 / (d:ℝ)^2) ≤ 1 / (D:ℝ) - 1 / (M:ℝ) := by
      induction M,hDM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M from hD.trans hM)
        have hstep : 1 / ((M:ℝ)+1)^2 ≤ 1 / (M:ℝ) - 1 / ((M:ℝ)+1) := by
          field_simp
          linarith
        rw [sum_Ioc_succ_top hM,Nat.cast_add,Nat.cast_one]
        exact (add_le_add ih hstep).trans_eq (by ring)
    exact aux.trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    positivity
lemma odd_square_bound (n:ℕ) {L:ℕ} (hL : 1 ≤ L) (B:ℕ) :
    |∑ e ∈ (Ioc (Nat.sqrt L) (Nat.sqrt B)).filter (fun e => Odd e ∧ e.Coprime n),
      1 / ((e^2:ℕ):ℝ)| ≤ 2 / Real.sqrt L := by
  have hl : 1 ≤ Nat.sqrt L := Nat.sqrt_pos.mpr hL
  have hsq : Real.sqrt L ≤ 2 * (Nat.sqrt L:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' L).le.trans (Nat.pow_le_pow_left (by omega :
      (Nat.sqrt L).succ ≤ 2 * Nat.sqrt L) 2)
  simp only [Nat.cast_pow]
  rw [abs_of_nonneg (by positivity)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  refine (inv_square_sum hl (Nat.sqrt B)).trans ?_
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hl) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)),one_mul]
  exact hsq
lemma nonsquare_inv_bound {n L:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n)
    (hL : 1 ≤ L) (B:ℕ) :
    |∑ l ∈ (Ioc L B).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) / l| ≤ 6*(n:ℝ)^(2/3:ℝ)/L + 2 / Real.sqrt L := by
  have h := MJ.nonsquare_split n L B (by omega) (fun l => 1 / (l:ℝ))
  simp only [mul_one_div] at h
  rw [h]
  exact (abs_sub _ _).trans (add_le_add (odd_inv_short hn ho hs hL B)
    (odd_square_bound n hL B))
lemma one_sub_g_abs (x:ℝ) : |1 - g x| ≤ 1 := by
  have h : 0 ≤ clip x := le_min zero_le_one (le_max_left _ _)
  have h' : clip x ≤ 1 := min_le_left _ _
  have hg : 0 ≤ g x :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hp : 0 ≤ 1 - g x := by
    unfold g
    rw [show 1 - clip x^2 * (3-2*clip x) = (1-clip x)^2 * (1+2*clip x) by ring]
    positivity
  rw [abs_of_nonneg hp]
  exact sub_le_self _ hg
theorem long_tail {n L d:ℕ} {X:ℝ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n)
    (hL : 1 ≤ L) (hX : 0 < X) (hd : 2*X ≤ (d:ℝ)^2*L) (B:ℕ) :
    |∑ l ∈ (Ioc L B).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l| ≤
      6*(n:ℝ)^(2/3:ℝ)/L + 2 / Real.sqrt L := by
  calc
    _ = |(1-g ((n:ℝ)/X)) * ∑ l ∈ (Ioc L B).filter (fun l => Odd l ∧ ¬ IsSquare l),
        (jacobiSym (l:ℤ) n:ℝ) / l| := by
      rw [mul_sum]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have hll := (mem_Ioc.mp (mem_filter.mp hl).1).1.le
      have hhigh : 2 ≤ (d:ℝ)^2*l/X := (le_div_iff₀ hX).mpr
        (hd.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hll) (sq_nonneg _)))
      rw [high hhigh]
      ring
    _ ≤ _ := by
      rw [abs_mul]
      exact (mul_le_mul (one_sub_g_abs _) (nonsquare_inv_bound hn ho hs hL B)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem sum_mobius_with_short_bound {D Y M:ℕ} (hD : 1 ≤ D) {A:ℝ}
    (hA : 0 ≤ A) (F:ℕ → ℕ → ℝ)
    (hF : ∀ d n:ℕ,D < d → 1 < n → n ≤ Y → Odd n → Squarefree n → |F d n| ≤ A) :
    |∑ d ∈ (Ioc D M).filter Odd,((ArithmeticFunction.moebius d:ℤ):ℝ) / (d:ℝ)^2 *
      ∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
        F d n| ≤ (Y:ℝ) / D * A := by
  let S := fun d:ℕ => (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n)
  have hi (d:ℕ) (hd : D < d) : |∑ n ∈ S d,F d n| ≤ (Y:ℝ)*A := by
    have hc : (S d).card ≤ Y := (card_le_card (filter_subset _ _)).trans
      (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ A ?_).trans ?_
    · intro n hn
      obtain ⟨hmem,⟨ho,hs⟩,_⟩ := mem_filter.mp hn
      exact hF d n hd (mem_Ioc.mp hmem).1 (mem_Ioc.mp hmem).2 ho hs
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hA
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ (Ioc D M).filter Odd,1 / (d:ℝ)^2 * ((Y:ℝ)*A) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
      refine mul_le_mul ?_ (hi d (mem_Ioc.mp (mem_filter.mp hd).1).1)
        (abs_nonneg _) (by positivity)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ (Y:ℝ)*A by positivity)).trans_eq
        (show 1/(D:ℝ) * (Y*A) = (Y:ℝ)/D * A by ring)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (inv_square_sum hD M)
theorem long_tail_sum {D L:ℕ} {X:ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hX : 0 < X) (hd : 2*X ≤ (D:ℝ)^2*L) (Y M:ℕ) (B:ℕ → ℕ → ℕ) :
    |∑ d ∈ (Ioc D M).filter Odd,((ArithmeticFunction.moebius d:ℤ):ℝ) / (d:ℝ)^2 *
      ∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
        ∑ l ∈ (Ioc L (B d n)).filter (fun l => Odd l ∧ ¬ IsSquare l),
          (jacobiSym (l:ℤ) n:ℝ) * (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l| ≤
      (Y:ℝ)/D * (6*(Y:ℝ)^(2/3:ℝ)/L + 2 / Real.sqrt L) := by
  apply sum_mobius_with_short_bound hD (by positivity)
  intro d n hDd hn hnY ho hs
  have hd' : 2*X ≤ (d:ℝ)^2*L := by
    apply hd.trans
    gcongr
  refine (long_tail hn ho hs hL hX hd' (B d n)).trans ?_
  gcongr
end
end AM
namespace AM
open Finset
noncomputable section
def MN (z:ℝ) := if z ≤ 1 then 1/z else 1/z^2
def MS (z:ℝ) := if z ≤ 1 then 1/Real.sqrt z else 1/z^2
lemma dual_step {x p:ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p * (x+1)^p / (x+1) ≤ (x+1)^p - x^p := by
  have hx' : 0 < x+1 := by positivity
  have hm : -1 ≤ -(1 / (x+1)) := by
    rw [neg_le_neg_iff,div_le_one hx']
    linarith
  have h := rpow_one_add_le_one_add_mul_self hm hp hp'
  rw [show 1 + -(1/(x+1)) = x/(x+1) by field_simp; ring,Real.div_rpow hx hx'.le,
    div_le_iff₀ (Real.rpow_pos_of_pos hx' p)] at h
  field_simp at h ⊢
  linarith
theorem dual_head {p:ℝ} (hp : 0 < p) (hp' : p ≤ 1) (N:ℕ) :
    (∑ k ∈ Ioc 0 N,(k:ℝ)^p / k) ≤ (N:ℝ)^p / p := by
  rw [le_div_iff₀ hp]
  induction N with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ,add_mul,div_mul_eq_mul_div,mul_comm (((n:ℝ)+1)^p) p]
    linarith [dual_step (Nat.cast_nonneg n) hp.le hp']
theorem dual_tail {p:ℝ} (hp : 0 < p) (hp' : p < 1) {N:ℕ} (hN : 1 ≤ N) (B:ℕ) :
    (∑ k ∈ Ioc N B,(k:ℝ)^p / (k:ℝ)^2) ≤ ((N:ℝ)^p / N) / (1-p) := by
  have hq := sub_pos.mpr hp'
  by_cases hNB : N ≤ B
  · rw [le_div_iff₀ hq]
    refine le_trans ?_ (sub_le_self _ (show 0 ≤ (B:ℝ)^p / B by positivity))
    induction B,hNB using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr (hN.trans hn)
      have hx' : 0 < (n:ℝ)+1 := by positivity
      have hstep : ((n:ℝ)+1)^p / ((n:ℝ)+1)^2 * (1-p) ≤
          (n:ℝ)^p / n - ((n:ℝ)+1)^p / ((n:ℝ)+1) := by
        have h1 := dual_step hx.le hq.le (by linarith)
        have h2 := Real.rpow_le_rpow hx.le (show (n:ℝ) ≤ (n:ℝ)+1 by linarith) hq.le
        have he (x:ℝ) (h : 0 < x) : x^p = x / x^(1-p) := by
          rw [Real.rpow_sub h,Real.rpow_one]
          field_simp
        rw [he _ hx',he _ hx]
        field_simp
        field_simp at h1
        nlinarith [mul_le_mul_of_nonneg_left h2 hq.le]
      rw [sum_Ioc_succ_top hn,Nat.cast_succ,add_mul]
      linarith
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    positivity
theorem dual_scaled {p c:ℝ} (hp : 0 < p) (hp' : p < 1) (hc : 0 ≤ c) {N:ℕ}
    (hN : 1 ≤ N) {f:ℕ → ℝ} (hf : ∀ k,0 ≤ f k) (hf0 : f 0 = 0)
    (hlo : ∀ k:ℕ,1 ≤ k → k ≤ N → f k ≤ c * (k:ℝ)^p * (N / (k:ℝ)))
    (hhi : ∀ k:ℕ,N < k → f k ≤ c * (k:ℝ)^p * (N / (k:ℝ))^2) :
    Summable f ∧ (∑' k,f k) ≤ c * N * (N:ℝ)^p * (1/p + 1/(1-p)) := by
  have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hlo' : (∑ k ∈ Ioc 0 N,f k) ≤ c * N * ((N:ℝ)^p / p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dual_head hp hp'.le N) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    exact (hlo k (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2).trans_eq (by ring)
  have hhi' (B:ℕ) : (∑ k ∈ Ioc N B,f k) ≤
      c * (N:ℝ)^2 * (((N:ℝ)^p / N) / (1-p)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dual_tail hp hp' hN B) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    exact (hhi k (mem_Ioc.mp hk).1).trans_eq (by ring)
  have h (B:ℕ) : (∑ k ∈ range B,f k) ≤ c * N * (N:ℝ)^p * (1/p + 1/(1-p)) := by
    have hB : range B ⊆ Icc 0 (max N B) := fun k hk =>
      mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hk).le.trans (le_max_right _ _)⟩
    refine (sum_le_sum_of_subset_of_nonneg hB (fun k _ _ => hf k)).trans ?_
    rw [← Ioc_insert_left (Nat.zero_le _),sum_insert (by simp),hf0,zero_add,
      ← sum_Ioc_consecutive _ (Nat.zero_le _) (le_max_left N B)]
    refine (add_le_add hlo' (hhi' _)).trans_eq ?_
    have hq := sub_pos.mpr hp'
    field_simp
  exact ⟨summable_of_sum_range_le hf h,Real.tsum_le_of_sum_range_le hf h⟩
theorem dual_nonsquare {d:ℕ} (hd : 1 ≤ d) :
    Summable (fun k:ℕ => (k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))) ∧
    (∑' k:ℕ,(k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))) ≤ 18 * (d:ℝ)^(8/3:ℝ) := by
  let N:ℕ := 2*d^2
  let f := fun k:ℕ => (k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))
  have hn : 1 ≤ N := by unfold N; exact Nat.mul_pos (by decide) (pow_pos hd _)
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hN : (N:ℝ) = 2*(d:ℝ)^2 := by simp [N]
  have h := dual_scaled (p := 1/3) (c := 1) (by norm_num) (by norm_num) zero_le_one hn
    (f := f) (by intro k; unfold f MN; split <;> positivity)
    (by simp [f,MN]) (by
      intro k _ hk
      unfold f MN
      rw [← hN,if_pos ((div_le_one hn').mpr (Nat.cast_le.mpr hk))]
      simp) (by
      intro k hk
      unfold f MN
      rw [← hN,if_neg ((one_lt_div hn').mpr (Nat.cast_lt.mpr hk)).not_ge]
      simp [div_pow])
  refine ⟨h.1,h.2.trans ?_⟩
  rw [hN,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg d)]
  have hl : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/3:ℝ) ≤ 1)
  have he : (d:ℝ)^(8/3:ℝ) = (d:ℝ)^2 * (d:ℝ)^((2:ℕ)*(1/3:ℝ)) := by
    rw [show (8/3:ℝ) = ((2:ℕ):ℝ) + (2:ℕ)*(1/3:ℝ) by norm_num,
      Real.rpow_add (Nat.cast_pos.mpr hd),Real.rpow_natCast]
  rw [he]
  refine le_trans (b := 1*(2*(d:ℝ)^2) * (2 * (d:ℝ)^((2:ℕ)*(1/3:ℝ))) *
      (1/(1/3:ℝ)+1/(1-1/3:ℝ))) ?_ (le_of_eq (by ring))
  gcongr
theorem dual_square {d:ℕ} (hd : 1 ≤ d) :
    Summable (fun h:ℕ => Real.sqrt ((d:ℝ)*h) * MS ((h:ℝ)^2/(d:ℝ)^2)) ∧
    (∑' h:ℕ,Real.sqrt ((d:ℝ)*h) * MS ((h:ℝ)^2/(d:ℝ)^2)) ≤ 4*(d:ℝ)^2 := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let f := fun h:ℕ => Real.sqrt ((d:ℝ)*h) * MS ((h:ℝ)^2/(d:ℝ)^2)
  have h := dual_scaled (p := 1/2) (c := Real.sqrt d) (by norm_num) (by norm_num)
    (Real.sqrt_nonneg _) hd (f := f) (by intro k; unfold f MS; split <;> positivity)
    (by simp [f]) (by
      intro k _ hk
      unfold f MS
      rw [if_pos ((div_le_one (by positivity)).mpr (by gcongr)),
        Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_mul hd'.le,← Real.sqrt_eq_rpow,
        one_div_div]) (by
      intro k hk
      have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (lt_trans hd hk)
      have hx : (1:ℝ) < (k:ℝ)^2 / (d:ℝ)^2 := (one_lt_div (by positivity)).mpr (by gcongr)
      unfold f MS
      rw [if_neg hx.not_ge,Real.sqrt_mul hd'.le,← Real.sqrt_eq_rpow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_pow (d:ℝ) (k:ℝ),← one_div_div ((k:ℝ)^2) ((d:ℝ)^2)]
      apply one_div_le_one_div_of_le (by positivity)
      exact le_self_pow₀ hx.le (by decide))
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [← Real.sqrt_eq_rpow,mul_right_comm (Real.sqrt d) (d:ℝ) (Real.sqrt d),Real.mul_self_sqrt hd'.le]
  ring
end
end AM
namespace AM
open Finset
noncomputable section
lemma prefix_antitone {a w:ℕ → ℝ} {C:ℝ} {L B:ℕ} (hC : 0 ≤ C)
    (hw : Antitone w) (hw0 : ∀ n,0 ≤ w n) (hw1 : w L ≤ 1)
    (ha : ∀ t ≤ B,|∑ m ∈ Ioc L t,a m| ≤ C) :
    |∑ m ∈ Ioc L B,a m * w m| ≤ C := by
  by_cases hLB : L ≤ B
  · have aux (t:ℕ) (hlt : L ≤ t) (ht : t ≤ B) :
        |(∑ m ∈ Ioc L t,a m * w m) - (∑ m ∈ Ioc L t,a m) * w t| ≤ C * (1 - w t) := by
      induction t,hlt using Nat.le_induction with
      | base =>
        simpa only [Ioc_self,sum_empty,zero_mul,sub_zero,abs_zero] using
          mul_nonneg hC (sub_nonneg.mpr hw1)
      | succ t hT ih =>
        have hx := Nat.le_of_succ_le ht
        have hz := sub_nonneg.mpr (hw (Nat.le_succ t))
        rw [sum_Ioc_succ_top hT,sum_Ioc_succ_top hT]
        calc
          _ = |((∑ m ∈ Ioc L t,a m * w m) - (∑ m ∈ Ioc L t,a m) * w t) +
                (∑ m ∈ Ioc L t,a m) * (w t - w (t + 1))| := by congr 1; ring
          _ ≤ _ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul,abs_of_nonneg hz]
            exact (add_le_add (ih hx) (mul_le_mul_of_nonneg_right (ha t hx) hz)).trans_eq (by ring)
    calc
      _ = |((∑ m ∈ Ioc L B,a m * w m) - (∑ m ∈ Ioc L B,a m) * w B) +
          (∑ m ∈ Ioc L B,a m) * w B| := by rw [sub_add_cancel]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (hw0 _)]
        exact (add_le_add (aux B hLB le_rfl)
          (mul_le_mul_of_nonneg_right (ha B le_rfl) (hw0 B))).trans_eq (by ring)
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty,abs_zero]
    exact hC
lemma short_prefix {l d:ℕ} (ho : Odd l) (hs : ¬ IsSquare l) (hd : 0 < d) (Y:ℕ) :
    |∑ n ∈ (Ioc 0 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      (jacobiSym (l:ℤ) n:ℝ)| ≤ 20 * Real.sqrt ((Y:ℝ) * d.divisors.card) * (l:ℝ)^(1/3:ℝ) := by
  let S := fun r => (Icc 1 Y).filter (fun n =>
    Odd n ∧ Squarefree n ∧ n%4=r ∧ n.Coprime d)
  have he : (Ioc 0 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n) = S 1 ∪ S 3 := by
    ext i
    simp only [S,mem_filter,mem_union,mem_Ioc,mem_Icc,Nat.odd_iff,
      show d.Coprime i ↔ i.Coprime d from Nat.coprime_comm]
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5⟩
      have ht : i%4=1 ∨ i%4=3 := by omega
      rcases ht with h|h
      · exact Or.inl ⟨⟨h1,h2⟩,h3,h4,h,h5⟩
      · exact Or.inr ⟨⟨h1,h2⟩,h3,h4,h,h5⟩
    · rintro (⟨h1,h2,h3,_,h4⟩|⟨h1,h2,h3,_,h4⟩) <;> exact ⟨h1,⟨h2,h3⟩,h4⟩
  have hdis : Disjoint (S 1) (S 3) := by
    rw [disjoint_left]
    intro i hi hj
    exact absurd ((mem_filter.mp hi).2.2.2.1.symm.trans (mem_filter.mp hj).2.2.2.1) (by decide)
  rw [he,sum_union hdis]
  exact (abs_add_le _ _).trans ((add_le_add
    (RJ.class_short_odd ho hs hd (Or.inl rfl) Y)
    (RJ.class_short_odd ho hs hd (Or.inr rfl) Y)).trans_eq (by ring))
lemma short_weighted {l d:ℕ} (ho : Odd l) (hs : ¬ IsSquare l) (hd : 0 < d) (Y:ℕ)
    {w:ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ n,0 ≤ w n) (hw1 : w 1 ≤ 1) :
    |∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      (jacobiSym (l:ℤ) n:ℝ) * w n| ≤
      40 * Real.sqrt ((Y:ℝ) * d.divisors.card) * (l:ℝ)^(1/3:ℝ) := by
  let a := fun n:ℕ => if (Odd n ∧ Squarefree n) ∧ d.Coprime n then (jacobiSym (l:ℤ) n:ℝ) else 0
  have h (t:ℕ) (ht : t ≤ Y) :
      |∑ n ∈ Ioc 0 t,a n| ≤ 20 * Real.sqrt ((Y:ℝ) * d.divisors.card) * (l:ℝ)^(1/3:ℝ) := by
    have hp := short_prefix ho hs hd t
    rw [sum_filter] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)))
      (by norm_num)) (by positivity))
  simp only [sum_filter,← ite_zero_mul]
  refine prefix_antitone (a := a) (by positivity) hw hw0 hw1 ?_
  intro t ht
  by_cases ht1 : 1 ≤ t
  · rw [eq_sub_of_add_eq' (sum_Ioc_consecutive a (Nat.zero_le _) ht1)]
    exact (abs_sub _ _).trans ((add_le_add (h t ht) (h 1 (ht1.trans ht))).trans_eq (by ring))
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty,abs_zero]
    positivity
lemma root_sum (L:ℕ) :
    (∑ l ∈ Ioc 0 L,(l:ℝ)^(1/3:ℝ) / (l:ℝ)) ≤ 3 * (L:ℝ)^(1/3:ℝ) := by
  have cube {x:ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  induction L with
  | zero => rw [Ioc_self,sum_empty]; positivity
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    let u := ((n:ℝ) + 1)^(1/3:ℝ)
    let v := (n:ℝ)^(1/3:ℝ)
    have hu : 0 ≤ u := by unfold u; positivity
    have hv : 0 ≤ v := by unfold v; positivity
    have hu3 : u^3 = (n:ℝ) + 1 := cube (by positivity)
    have hv3 : v^3 = (n:ℝ) := cube (by positivity)
    change 3*v + u/((n:ℝ)+1) ≤ 3*u
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    have h1 : u = u*(u^3-v^3) := by rw [hu3,hv3]; ring
    rw [← hu3]
    linarith only [h1,mul_nonneg (sq_nonneg (u-v)) (mul_nonneg hu
      (show 0 ≤ 2*u+v by positivity))]
theorem short_tail {X:ℝ} {d:ℕ} (hX : 0 ≤ X) (hd : 0 < d) (Y L:ℕ) :
    |∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      ∑ l ∈ (Ioc 0 L).filter (fun l => Odd l ∧ ¬ IsSquare l),
        (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l| ≤
      120 * Real.sqrt ((Y:ℝ)*d.divisors.card) * (L:ℝ)^(1/3:ℝ) := by
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let C := 40 * Real.sqrt ((Y:ℝ) * d.divisors.card)
  have hC : 0 ≤ C := by unfold C; positivity
  have H := mul_le_mul_of_nonneg_left (root_sum L) hC
  rw [mul_sum] at H
  refine le_trans ?_ (H.trans_eq (by unfold C; ring))
  refine (sum_le_sum (g := fun l:ℕ => C * ((l:ℝ)^(1/3:ℝ) / l)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (f := fun l:ℕ => C * ((l:ℝ)^(1/3:ℝ) / l)) (filter_subset _ _) (fun _ _ _ => mul_nonneg hC (by positivity)))
  intro l hl
  obtain ⟨_,ho,hs⟩ := mem_filter.mp hl
  rw [← sum_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply short_weighted ho hs hd Y
  · exact fun i j hij => max_le_max le_rfl (sub_le_sub_left
      (g_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hX)) _)
  · exact fun n => le_max_left _ _
  · exact max_le zero_le_one ((sub_le_self _ (g_pos _)).trans (g_le _))
end
end AM
namespace AM
open Finset Filter
open scoped Topology
noncomputable section
def largeD (X:ℝ) (Y M D:ℕ):ℝ :=
  ∑ d ∈ (Ioc D M).filter Odd,((ArithmeticFunction.moebius d:ℤ):ℝ) / (d:ℝ)^2 *
    ∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      ∑ l ∈ (Ioc 0 (M / d^2)).filter (fun l => Odd l ∧ ¬ IsSquare l),
        (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l
def largeDError (Y D L:ℕ):ℝ :=
  (Y:ℝ)/D * (6*(Y:ℝ)^(2/3:ℝ)/L + 2 / Real.sqrt L) +
    (120 * Real.sqrt Y * (L:ℝ)^(1/3:ℝ)) * (4 * (1 + Real.log D) / D)
lemma split_largeD {X:ℝ} {L d:ℕ} (hX : 0 < X)
    (hh : 2*X ≤ (d:ℝ)^2 * L) (n B:ℕ) :
    (∑ l ∈ (Ioc 0 B).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l) =
    (∑ l ∈ (Ioc L B).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l) +
    ∑ l ∈ (Ioc 0 (min L B)).filter (fun l => Odd l ∧ ¬ IsSquare l),
      (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l := by
  by_cases hLB : L ≤ B
  · rw [min_eq_left hLB,add_comm,sum_filter,sum_filter,sum_filter,
      ← sum_Ioc_consecutive _ (Nat.zero_le L) hLB]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hhigh : 2 ≤ (d:ℝ)^2*l/X := (le_div_iff₀ hX).mpr
      (hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hl).1.le) (sq_nonneg _)))
    have hnon : 0 ≤ 1 - g ((n:ℝ)/X) := sub_nonneg.mpr (g_le _)
    rw [high hhigh,max_eq_right hnon]
  · rw [min_eq_right (by omega),Ioc_eq_empty_of_le (show B ≤ L by omega),
      filter_empty,sum_empty,zero_add]
lemma largeD_short {D M:ℕ} (Y L:ℕ) (hD : 1 ≤ D)
    (F:ℕ → ℝ)
    (hF : ∀ d:ℕ,0 < d → |F d| ≤
      120 * Real.sqrt ((Y:ℝ)*d.divisors.card) * ((min L (M / d^2):ℕ):ℝ)^(1/3:ℝ)) :
    |∑ d ∈ (Ioc D M).filter Odd,((ArithmeticFunction.moebius d:ℤ):ℝ) / (d:ℝ)^2 * F d|
      ≤ (120 * Real.sqrt Y * (L:ℝ)^(1/3:ℝ)) * (4 * (1 + Real.log D) / D) := by
  let C := 120 * Real.sqrt Y * (L:ℝ)^(1/3:ℝ)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ (Ioc D M).filter Odd,C * ((d.divisors.card:ℝ)/(d:ℝ)^2) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hd).1).1
      have hp : (1:ℝ) ≤ d.divisors.card := by
        exact_mod_cast (show 1 ≤ d.divisors.card from
          card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd0.ne'⟩)
      have hs : Real.sqrt d.divisors.card ≤ (d.divisors.card:ℝ) :=
        Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
      rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
      have hm : |((ArithmeticFunction.moebius d:ℤ):ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hf := hF d hd0
      rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hf
      refine (mul_le_mul (div_le_div_of_nonneg_right hm (sq_nonneg _)) hf
        (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ 1 / (d:ℝ)^2 * (120 * (Real.sqrt Y * d.divisors.card) * (L:ℝ)^(1/3:ℝ)) := by
          have hL : ((min L (M/d^2):ℕ):ℝ)^(1/3:ℝ) ≤ (L:ℝ)^(1/3:ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (min_le_left _ _)) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (by positivity))
            hL (by positivity) (by positivity)) (by positivity)
        _ = _ := by unfold C; ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ C by unfold C; positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)).trans (SJ.divisor_tail hD)
theorem largeD_bound {X:ℝ} {D L:ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hX : 0 < X) (hh : 2*X ≤ (D:ℝ)^2 * L) (Y M:ℕ) :
    |largeD X Y M D| ≤ largeDError Y D L := by
  have hlong := long_tail_sum hD hL hX hh Y M (fun d _ => M / d^2)
  have hs := largeD_short (M:=M) Y L hD (fun d =>
    ∑ n ∈ (Ioc 1 Y).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      ∑ l ∈ (Ioc 0 (min L (M / d^2))).filter (fun l => Odd l ∧ ¬ IsSquare l),
        (jacobiSym (l:ℤ) n:ℝ) * max 0 (g ((d:ℝ)^2*l/X) - g ((n:ℝ)/X)) / l)
    (fun d hd => short_tail hX.le hd Y _)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hlong hs))
  unfold largeD
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_add,← sum_add_distrib]
  have hd' := (mem_Ioc.mp (mem_filter.mp hd).1).1.le
  have hh' : 2*X ≤ (d:ℝ)^2 * L := hh.trans (by gcongr)
  exact congrArg (_ * ·) (sum_congr rfl fun n _ => split_largeD hX hh' n _)
lemma largeD_power_long {t:ℝ} (ht : 1 ≤ t) :
    (2*t^192) / t^57 * (6*(2*t^192)^(2/3:ℝ)/t^168 + 2 / Real.sqrt (t^168)) ≤
    52*t^95 := by
  have hp := zero_lt_one.trans_le ht
  have hu : (2*t^192)^(2/3:ℝ) ≤ 4*t^128 := by
    calc
      _ ≤ ((2*t^64)^3)^(2/3:ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        rw [mul_pow,← pow_mul]
        norm_num
        gcongr
        norm_num
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity),
          show ((3:ℕ):ℝ)*(2/3) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        ring
  have hs : t^40 ≤ Real.sqrt (t^168) := by
    rw [show 168 = 84*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)]
    exact pow_le_pow_right₀ ht (by decide)
  calc
    _ ≤ (2*t^192) / t^57 * (6*(4*t^128)/t^168 + 2 / t^40) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs)) (by positivity)
    _ = _ := by field_simp; ring
lemma largeD_power_short {t:ℝ} (ht : 1 ≤ t) :
    120 * Real.sqrt (2*t^192) * (t^168)^(1/3:ℝ) * (4 * (1 + Real.log (t^57)) / t^57)
      ≤ 960*(1+57*Real.log t)*t^95 := by
  have hp := zero_lt_one.trans_le ht
  have hlog := Real.log_nonneg ht
  have hs : Real.sqrt (2*t^192) ≤ 2*t^96 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul]
    norm_num
    gcongr
    norm_num
  rw [← Real.rpow_natCast_mul hp.le,
      show ((168:ℕ):ℝ)*(1/3) = ((56:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.log_pow]
  push_cast
  calc
    _ ≤ 120 * (2*t^96) * t^56 * (4*(1+57*Real.log t) / t^57) := by gcongr
    _ = _ := by field_simp; ring
lemma largeDError_power {T:ℕ} (hT : 1 ≤ T) :
    largeDError (2*T^192) (T^57) (T^168) ≤ 60000*(1+Real.log T)*(T:ℝ)^95 := by
  unfold largeDError
  push_cast
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  refine (add_le_add (largeD_power_long ht) (largeD_power_short ht)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg ht]) (by positivity)
theorem largeD_power_limit :
    Tendsto (fun T:ℕ => 60000*(1+Real.log T)*(T:ℝ)^95 / (T:ℝ)^96) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T:ℕ => 1 / (T:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun T:ℕ => Real.log T / (T:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (h1.add hlog).const_mul 60000
  rw [zero_add,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with T hT
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  field_simp
lemma largeD_power_side {t:ℝ} (ht : 2 ≤ t) :
    2 * t^192 ≤ (t^57)^2 * t^168 := by
  have h1 : 1 ≤ t := by linarith
  rw [← pow_mul,← pow_add]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t^192)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide))
theorem largeD_power_bound {T:ℕ} (hT : 2 ≤ T) (M:ℕ) :
    |largeD ((T:ℝ)^192) (2*T^192) M (T^57)| ≤ 60000*(1+Real.log T)*(T:ℝ)^95 := by
  have ht : 1 ≤ T := by omega
  refine le_trans (largeD_bound (one_le_pow₀ ht) (one_le_pow₀ ht (n := 168))
    (by positivity) ?_ _ _) (largeDError_power ht)
  push_cast
  exact largeD_power_side (by exact_mod_cast hT)
theorem largeD_limit (M:ℕ → ℕ) :
    Tendsto (fun T:ℕ => largeD ((T:ℝ)^192) (2*T^192) (M T) (T^57) / (T:ℝ)^96)
      atTop (𝓝 0) := by
  have hl := largeD_power_limit.neg
  rw [neg_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl largeD_power_limit
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with T hT
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (largeD_power_bound hT _)).1 (by positivity)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with T hT
    exact div_le_div_of_nonneg_right (abs_le.mp (largeD_power_bound hT _)).2 (by positivity)
end
end AM
namespace AM
open Finset MeasureTheory
theorem mesh_gap {r s:ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (heq : s^2 = r^2 + 1) :
    0 ≤ s-r ∧ s-r ≤ 1 ∧ (s-r)*s ≤ 1 := by
  have hrs : r ≤ s := by nlinarith
  have hc : (s-r)*s ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hrs hr]
  have h1 : 1 ≤ s := by nlinarith [sq_nonneg r]
  exact ⟨sub_nonneg.mpr hrs,by nlinarith,hc⟩
theorem root_increment {r s E z:ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (heq : s^2 = r^2 + 1) (he : 0 ≤ E) (hz : |z| ≤ E*r) (c:ℝ) :
    |z * (1/r - 1/s) + c * (1/s - 2*(s-r))| ≤ (|c|+E) / s^2 := by
  obtain ⟨hlo,hhi,hgap⟩ := mesh_gap hr hs heq
  have h₁ : |z * (1/r - 1/s)| ≤ E / s^2 := by
    rcases hr.eq_or_lt with h|h
    · have he' : z = 0 := abs_nonpos_iff.mp (by simpa [← h] using hz)
      rw [he',zero_mul,abs_zero]
      positivity
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le h (sub_nonneg.mp hlo)))]
    refine (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr
      (one_div_le_one_div_of_le h (sub_nonneg.mp hlo)))).trans ?_
    calc
      _ = E * ((s-r)*s) / s^2 := by field_simp
      _ ≤ E / s^2 := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right he hgap) (sq_nonneg _)
  have h₂ : |c * (1/s - 2*(s-r))| ≤ |c| / s^2 := by
    have hq : 1/s - 2*(s-r) = -((s-r)^2/s) := by
      field_simp
      nlinarith
    rw [abs_mul,hq,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (s-r)^2/s),show |c| / s^2 = |c| * (1 / s^2) by ring]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show (s-r)^2 ≤ s-r by nlinarith) hs.le]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
theorem sqrt_discrepancy {a:ℕ → ℝ} {c E:ℝ} (he : 0 ≤ E)
    (ha : ∀ t:ℕ,|(∑ n ∈ Ioc 0 t,a n) - c*t| ≤ E*Real.sqrt t) (t:ℕ) :
    |(∑ n ∈ Ioc 0 t,a n / Real.sqrt n) - 2*c*Real.sqrt t -
      ((∑ n ∈ Ioc 0 t,a n) - c*t) / Real.sqrt t| ≤ (|c|+E)*(harmonic t:ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hr := Real.sqrt_nonneg (t:ℝ)
    have hs : 0 < Real.sqrt (↑(t+1):ℝ) := by positivity
    have heq : Real.sqrt (↑(t+1):ℝ)^2 = Real.sqrt (t:ℝ)^2 + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    have hb := root_increment hr hs heq he (ha t) c
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hb
    rw [sum_Ioc_succ_top (Nat.zero_le _),sum_Ioc_succ_top (Nat.zero_le _),
      harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    calc
      _ = |((∑ n ∈ Ioc 0 t,a n / Real.sqrt n) - 2*c*Real.sqrt t -
              ((∑ n ∈ Ioc 0 t,a n) - c*t) / Real.sqrt t) +
          (((∑ n ∈ Ioc 0 t,a n) - c*t) *
            (1 / Real.sqrt t - 1 / Real.sqrt (↑(t+1):ℝ)) +
            c * (1 / Real.sqrt (↑(t+1):ℝ) - 2*(Real.sqrt (↑(t+1):ℝ) - Real.sqrt t)))| := by
        congr 1
        push_cast
        ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add ih hb).trans_eq (by ring))
theorem sqrt_mean {a:ℕ → ℝ} {c E:ℝ} (he : 0 ≤ E)
    (ha : ∀ t:ℕ,|(∑ n ∈ Ioc 0 t,a n) - c*t| ≤ E*Real.sqrt t) (t:ℕ) :
    |(∑ n ∈ Ioc 0 t,a n / Real.sqrt n) - 2*c*Real.sqrt t| ≤
      2*(|c|+E)*(1+Real.log ((t:ℝ)+1)) := by
  rcases eq_or_ne t 0 with h|h
  · subst t; simp; positivity
  have ht : (0:ℝ) < t := by positivity
  have hb : |((∑ n ∈ Ioc 0 t,a n) - c*t)/Real.sqrt t| ≤ E := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_iff₀ (by positivity)).mpr (ha t)
  have hh := (harmonic_le_one_add_log t).trans
    (add_le_add (le_refl (1:ℝ)) (Real.log_le_log ht (by linarith : (t:ℝ) ≤ t+1)))
  have hl : 0 ≤ Real.log ((t:ℝ)+1) := Real.log_nonneg (by linarith)
  have hi := sqrt_discrepancy he ha t
  have hb' := abs_sub_abs_le_abs_sub ((∑ n ∈ Ioc 0 t,a n / Real.sqrt n) - 2*c*Real.sqrt t) (((∑ n ∈ Ioc 0 t,a n) - c*t)/Real.sqrt t)
  refine (sub_le_iff_le_add.mp hb').trans ?_
  exact (add_le_add hi hb).trans (by nlinarith [abs_nonneg c,mul_nonneg (abs_nonneg c) hl])
theorem var_integrable {f V:ℝ → ℝ} {Z a b:ℝ}
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ Z → |f s - f t| ≤ V t - V s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) :
    IntervalIntegrable f volume a b := by
  have hm : MonotoneOn V (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx y hy hxy
    exact sub_nonneg.mp ((abs_nonneg _).trans (hv x y (ha.trans hx.1) hxy (hy.2.trans hb)))
  have hp : MonotoneOn (fun t => f t + V t) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx y hy hxy
    linarith only [(abs_le.mp (hv x y (ha.trans hx.1) hxy (hy.2.trans hb))).2]
  simpa only [add_sub_cancel_right] using
    (hp.intervalIntegrable (μ := volume)).sub hm.intervalIntegrable
theorem var_cell {f V:ℝ → ℝ} {Z a b:ℝ}
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ Z → |f s - f t| ≤ V t - V s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) :
    |(b-a)*f b - ∫ t in a..b,f t| ≤ (b-a)*(V b - V a) := by
  have hfi := var_integrable hv ha hab hb
  have hc : IntervalIntegrable (fun _ => f b) volume a b := intervalIntegrable_const
  have heq : (b-a)*f b - (∫ t in a..b,f t) = ∫ t in a..b,f b - f t := by
    rw [intervalIntegral.integral_sub hc hfi,intervalIntegral.integral_const,smul_eq_mul]
  rw [heq]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  calc
    _ ≤ ∫ _t in a..b,V b - V a := by
      refine intervalIntegral.integral_mono_on hab (hc.sub hfi).abs intervalIntegrable_const ?_
      intro t ht
      rw [abs_sub_comm]
      have ht' : V a ≤ V t := sub_nonneg.mp ((abs_nonneg _).trans
        (hv a t ha ht.1 (ht.2.trans hb)))
      exact (hv t b (ha.trans ht.1) ht.2 hb).trans (sub_le_sub_left ht' _)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
theorem weighted_grid {a u:ℕ → ℝ} {A L:ℝ} {T:ℕ} {f V:ℝ → ℝ}
    (hu : Monotone u) (hz : u 0 = 0) (hl : 0 ≤ L)
    (hp : ∀ n ≤ T,|(∑ j ∈ Ioc 0 n,a j) - A * u n| ≤ L)
    (hm : ∀ n < T,|A| * (u (n+1) - u n) ≤ L)
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ u T → |f s - f t| ≤ V t - V s) :
    |(∑ n ∈ Ioc 0 T,a n * f (u n)) - A * (∫ t in (0:ℝ)..u T,f t)| ≤
      2 * L * (|f (u T)| + (V (u T) - V 0)) := by
  have hp0 (n:ℕ) : 0 ≤ u n := hz ▸ hu (Nat.zero_le n)
  let d (n:ℕ) := (∑ j ∈ Ioc 0 n,a j) - A * u n
  let R (n:ℕ) := (∑ j ∈ Ioc 0 n,a j * f (u j)) -
    A * (∫ t in (0:ℝ)..u n,f t) - d n * f (u n)
  have hstep (n:ℕ) (hn : n < T) :
      |R (n+1) - R n| ≤ 2*L*(V (u (n+1))-V (u n)) := by
    have hxy := hu (Nat.le_succ n)
    have hy := hu (show n+1 ≤ T from hn)
    have h₁ := var_integrable hv le_rfl (hp0 n) (hxy.trans hy)
    have h₂ := var_integrable hv (hp0 n) hxy hy
    have had := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    have hd := hv _ _ (hp0 n) hxy hy
    have hV : 0 ≤ V (u (n+1)) - V (u n) := (abs_nonneg _).trans hd
    have heq : R (n+1) - R n = d n * (f (u n) - f (u (n+1))) + A *
        ((u (n+1) - u n)*f (u (n+1)) - ∫ t in u n..u (n+1),f t) := by
      dsimp only [R,d]
      rw [sum_Ioc_succ_top (Nat.zero_le _),sum_Ioc_succ_top (Nat.zero_le _),← had]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,two_mul L,add_mul]
    apply add_le_add
    · exact mul_le_mul (hp n hn.le) hd (abs_nonneg _) hl
    · refine (mul_le_mul_of_nonneg_left (var_cell hv (hp0 n) hxy hy) (abs_nonneg A)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm n hn) hV
  have hsum (n:ℕ) (h : n ≤ T) : |R n| ≤ 2*L*(V (u n) - V 0) := by
    induction n with
    | zero => simp [R,d,hz]
    | succ n ih =>
      calc
        _ = |(R (n+1) - R n) + R n| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (hstep n h)
          (ih (by omega))).trans_eq (by ring))
  have hd' : |d T * f (u T)| ≤ 2*L*|f (u T)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hp T le_rfl).trans (by linarith)) (abs_nonneg _)
  rw [mul_add,add_comm (2*L*_)]
  refine le_trans ?_ (add_le_add (hsum T le_rfl) hd')
  unfold R
  exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
theorem weighted_mean {a:ℕ → ℝ} {c E:ℝ} (he : 0 ≤ E)
    (ha : ∀ t:ℕ,|(∑ n ∈ Ioc 0 t,a n) - c*t| ≤ E*Real.sqrt t)
    {f V:ℝ → ℝ} {T:ℕ} {X:ℝ} (hX : 0 < X)
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ Real.sqrt T / Real.sqrt X →
      |f s - f t| ≤ V t - V s) :
    |(∑ n ∈ Ioc 0 T,a n / Real.sqrt n * f (Real.sqrt n / Real.sqrt X)) -
      2*c*Real.sqrt X * (∫ t in (0:ℝ)..Real.sqrt T / Real.sqrt X,f t)| ≤
      4*(|c|+E)*(1+Real.log ((T:ℝ)+1)) *
        (|f (Real.sqrt T / Real.sqrt X)| + (V (Real.sqrt T / Real.sqrt X) - V 0)) := by
  let L := 2*(|c|+E)*(1+Real.log ((T:ℝ)+1))
  let u (n:ℕ) := Real.sqrt n / Real.sqrt X
  have hx := Real.sqrt_pos.mpr hX
  have ht : 0 ≤ Real.log ((T:ℝ)+1) := Real.log_nonneg (by simp)
  have hm : Monotone u := fun i j h => div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr h)) hx.le
  have hlo : 2 * |c| ≤ L := by
    unfold L
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he)
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right ht))
  have hL : 0 ≤ L := (by positivity : (0:ℝ) ≤ 2*|c|).trans hlo
  rw [show 4*(|c|+E)*(1+Real.log ((T:ℝ)+1)) = 2*L by unfold L; ring]
  refine weighted_grid (a := fun n => a n / Real.sqrt n) (A := 2*c*Real.sqrt X)
    hm (by simp) hL ?_ ?_ hv
  · intro n hn
    rw [show 2*c*Real.sqrt X * u n = 2*c*Real.sqrt n by unfold u; field_simp]
    exact (sqrt_mean he ha n).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (Real.log_le_log (by positivity)
        (add_le_add (Nat.cast_le.mpr hn) (le_refl _)))) (by positivity))
  · intro n _
    have hgap := mesh_gap (Real.sqrt_nonneg (n:ℝ))
      (show 0 < Real.sqrt (↑(n+1):ℝ) by positivity) (by
        rw [Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
        simp)
    rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ = 2 * |c| * (Real.sqrt (↑(n+1):ℝ) - Real.sqrt n) := by field_simp
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) hgap.2.1).trans hlo
end AM
namespace AM
open Finset
noncomputable section
def classWeight (X b r k:ℕ) (f:ℝ → ℝ):ℝ :=
  ∑ n ∈ (Ioc 1 (4*X)).filter (fun n => Odd n ∧ Squarefree n ∧ n % 4 = r ∧ n.Coprime b),
    (jacobiSym (k:ℤ) n:ℝ) / Real.sqrt n * f (Real.sqrt n / Real.sqrt X)
private def aval (b r k n:ℕ):ℝ :=
  if Odd n ∧ Squarefree n ∧ n % 4 = r ∧ n.Coprime b then (jacobiSym (k:ℤ) n:ℝ) else 0
private theorem aval_one (b r k:ℕ) : |aval b r k 1| ≤ 1 := by
  unfold aval
  split
  · apply CJ.jacobi_abs
  · simp
private theorem aval_sum (T b r k:ℕ) (ht : 1 ≤ T) :
    SC.classSum T b r k = aval b r k 1 + ∑ n ∈ Ioc 1 T,aval b r k n := by
  have hh := sum_Ioc_consecutive (aval b r k) (Nat.zero_le 1) ht
  norm_num at hh
  rw [SC.classSum,sum_filter,hh]
  rfl
private theorem weighted_class {X b r k:ℕ} {f V:ℝ → ℝ} {c E:ℝ}
    (hX : 0 < X) (he : 0 ≤ E)
    (ha : ∀ T:ℕ,1 ≤ T → |SC.classSum T b r k - c*T| ≤ E*Real.sqrt T)
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 → |f s - f t| ≤ V t - V s) :
    |classWeight X b r k f - 2*c*Real.sqrt X * (∫ t in (0:ℝ)..2,f t)| ≤
      4*(|c|+(E+1))*(1+Real.log (4*(X:ℝ)+1)) * (|f 2| + (V 2 - V 0)) := by
  let a (n:ℕ) := if 1 < n then aval b r k n else 0
  have hfilter (T:ℕ) : (Ioc 0 T).filter (fun n => 1 < n) = Ioc 1 T := by
    ext; simp only [mem_filter,mem_Ioc]; omega
  have hsum (T:ℕ) : |(∑ n ∈ Ioc 0 T,a n) - c*T| ≤ (E+1)*Real.sqrt T := by
    by_cases ht : 1 ≤ T
    · have h := ha T ht
      rw [aval_sum T b r k ht] at h
      unfold a
      rw [← sum_filter,hfilter,abs_le]
      have hh := abs_le.mp (aval_one b r k)
      have hs : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr ht)
      rw [abs_le] at h
      constructor <;> linarith
    · have : T = 0 := by omega
      simp [this]
  have hratio : Real.sqrt (↑(4*X):ℝ) / Real.sqrt X = 2 := by
    push_cast
    rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_nonneg 4],
      mul_div_cancel_right₀ _ (by positivity)]
  have heq : (∑ n ∈ Ioc 0 (4*X),a n / Real.sqrt n * f (Real.sqrt n / Real.sqrt X)) =
      classWeight X b r k f := by
    unfold classWeight
    rw [sum_filter,← hfilter,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : 1 < n
    · simp only [a,if_pos hn,aval]
      split <;> simp
    · simp [a,hn]
  have h := weighted_mean (T := 4*X) (f := f) (V := V) (by positivity : 0 ≤ E+1)
    hsum (Nat.cast_pos.mpr hX : 0 < (X:ℝ)) (by rw [hratio]; exact hv)
  rw [heq,hratio] at h
  push_cast at h
  exact h
theorem class_mean_nonsquare {X b r k:ℕ} {f V:ℝ → ℝ}
    (hX : 0 < X) (hb : 0 < b) (hr : r = 1 ∨ r = 3) (hs : ¬ IsSquare k)
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 → |f s - f t| ≤ V t - V s) :
    |classWeight X b r k f| ≤
      60 * Real.sqrt (b.divisors.card:ℝ) * (k:ℝ)^(1/3:ℝ) *
      (1+Real.log (4*(X:ℝ)+1)) * (|f 2| + (V 2 - V 0)) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    exact hs ⟨0,by simp⟩)
  have hcard : 1 ≤ b.divisors.card := card_pos.mpr ⟨b,Nat.mem_divisors_self b hb.ne'⟩
  have hbase : 1 ≤ Real.sqrt (b.divisors.card:ℝ) * (k:ℝ)^(1/3:ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hcard))
      (Real.one_le_rpow (Nat.one_le_cast.mpr hk) (by norm_num))
  have hsum (T:ℕ) (_ : 1 ≤ T) :
      |SC.classSum T b r k - 0*T| ≤
        14 * Real.sqrt (b.divisors.card:ℝ) * (k:ℝ)^(1/3:ℝ) * Real.sqrt T := by
    rw [zero_mul,sub_zero,SC.classSum,show Ioc 0 T = Icc 1 T by
      ext; simp only [mem_Ioc,mem_Icc]; omega]
    refine (RJ.class_short hs hb hr T).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    ring
  have h := weighted_class hX (by positivity) hsum hv
  simp only [abs_zero,zero_add,mul_zero,zero_mul,sub_zero] at h
  have hv0 := (abs_nonneg _).trans (hv 0 2 le_rfl (by norm_num) le_rfl)
  have hl : 0 ≤ Real.log (4*(X:ℝ)+1) := Real.log_nonneg (by simp)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
theorem divisor_card_le_root {N:ℕ} (hN : 0 < N) :
    (N.divisors.card:ℝ) ≤ 2 * Real.sqrt N := by
  let s := Icc 1 N.sqrt
  have hs : N.divisors ⊆ s ∪ s.image (fun d => N / d) := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hdp := Nat.pos_of_mem_divisors hd
    by_cases h : d ≤ N.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdp,h⟩)
    have hl : 1 ≤ N/d := Nat.div_pos (Nat.le_of_dvd hN hdv) hdp
    have hu : N/d ≤ N.sqrt := by
      by_contra! hbad
      have hle := Nat.mul_le_mul (Nat.succ_le_of_lt (lt_of_not_ge h)) (Nat.succ_le_of_lt hbad)
      rw [Nat.mul_div_cancel' hdv] at hle
      exact (Nat.not_succ_le_self _) (Nat.le_sqrt.mpr hle)
    exact mem_union_right _ (mem_image.mpr ⟨N/d,mem_Icc.mpr ⟨hl,hu⟩,Nat.div_div_self hdv hN.ne'⟩)
  have hcard : N.divisors.card ≤ 2*N.sqrt := by
    have h := (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le s.card))
    simpa only [s,Nat.card_Icc,Nat.add_sub_cancel,two_mul] using h
  exact (show (N.divisors.card:ℝ) ≤ 2*(N.sqrt:ℝ) by exact_mod_cast hcard).trans
    (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))
theorem class_mean_square {X b r j:ℕ} {f V:ℝ → ℝ}
    (hX : 0 < X) (hb : 0 < b) (hr : r = 1 ∨ r = 3) (hj : 0 < j)
    (hv : ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 → |f s - f t| ≤ V t - V s) :
    |classWeight X b r (4*j^2) f -
      SC.series 1 / 2 * SJ.rho (b*j) * Real.sqrt X * (∫ t in (0:ℝ)..2,f t)| ≤
      40 * Real.sqrt (↑(b*j):ℝ) * (1+Real.log (4*(X:ℝ)+1)) *
        (|f 2| + (V 2 - V 0)) := by
  have hbj : 0 < b*j := Nat.mul_pos hb hj
  let c := SC.series 1 / 4 * SJ.rho (b*j)
  have hsum (T:ℕ) (ht : 1 ≤ T) :
      |SC.classSum T b r (4*j^2) - c*T| ≤
        4 * Real.sqrt (↑(b*j):ℝ) * Real.sqrt T := by
    have hcount : SC.count T (b*(4*j^2)) r = SC.count T (b*j) r := by
      unfold SC.count
      congr 1
      ext n
      by_cases ho : Odd n
      · have hc : n.Coprime 4 := Nat.Coprime.mul_right ho.coprime_two_right ho.coprime_two_right
        simp [ho,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by decide : 0 < 2)]
        intros
        exact hc
      · simp [ho]
    rw [SC.square_count T b r (show IsSquare (4*j^2) from ⟨2*j,by ring⟩),hcount]
    exact (SC.estimate_rho ht hbj hr).trans (mul_le_mul_of_nonneg_right
      (by linarith [divisor_card_le_root hbj]) (Real.sqrt_nonneg _))
  have hc : |c| ≤ 4 * Real.sqrt (↑(b*j):ℝ) + 1 := by
    have hh := hsum 1 le_rfl
    rw [aval_sum 1 b r _ le_rfl] at hh
    simp only [Ioc_self,sum_empty,add_zero,Nat.cast_one,mul_one,Real.sqrt_one] at hh
    have ha := abs_le.mp (aval_one b r (4*j^2))
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  have h := weighted_class hX (by positivity) hsum hv
  rw [show 2*c = SC.series 1 / 2 * SJ.rho (b*j) by unfold c; ring] at h
  have hv0 := (abs_nonneg _).trans (hv 0 2 le_rfl (by norm_num) le_rfl)
  have hl : 0 ≤ Real.log (4*(X:ℝ)+1) := Real.log_nonneg (by simp)
  have hh : 1 ≤ Real.sqrt (↑(b*j):ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hbj)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
end
end AM
namespace AM
noncomputable section
def harmonicTerm (F:ℕ → ℝ → ℝ → ℝ) (X d k:ℕ):ℝ :=
  if k = 0 then 0 else (-1:ℝ)^k *
    (classWeight X d 1 (2*k) (F 1 (k/(2*(d:ℝ)^2))) +
     classWeight X d 3 (2*k) (F 3 (k/(2*(d:ℝ)^2))))
def expectedTerm (X d h:ℕ):ℝ :=
  if h = 0 then 0 else
    (SC.series 1/4 * mass * Real.sqrt X) * (SJ.rho (d*h) * SJ.J ((h:ℝ)/d))
end
end AM
namespace AM
open Finset Filter
open scoped Topology
noncomputable section
def dualError (D:ℕ) (A:ℝ):ℝ :=
  ∑ d ∈ (Icc 1 D).filter Odd,A / (d:ℝ)^2 *
    (Real.sqrt d.divisors.card * (∑' k:ℕ,(k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))) +
      ∑' h:ℕ,Real.sqrt ((d:ℝ)*h) * MS ((h:ℝ)^2/(d:ℝ)^2))
def dualMajorant (D:ℕ) (A:ℝ):ℝ := 22*A*(D:ℝ)^(5/3:ℝ)*(1+Real.log D)
theorem dualError_nonneg (D:ℕ) {A:ℝ} (hA : 0 ≤ A) : 0 ≤ dualError D A := by
  refine sum_nonneg fun d _ => mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun k => ?_))
      (tsum_nonneg fun h => ?_))
  · unfold MN
    split <;> positivity
  · unfold MS
    split <;> positivity
lemma dualError_local {d D:ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) {A:ℝ} (hA : 0 ≤ A) :
    A / (d:ℝ)^2 *
    (Real.sqrt d.divisors.card * (∑' k:ℕ,(k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))) +
      ∑' h:ℕ,Real.sqrt ((d:ℝ)*h) * MS ((h:ℝ)^2/(d:ℝ)^2)) ≤
      (22*A*(D:ℝ)^(2/3:ℝ)) * d.divisors.card := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hcard : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast (show 1 ≤ d.divisors.card from
      card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (Nat.ne_of_gt hd)⟩)
  have hs : Real.sqrt d.divisors.card ≤ (d.divisors.card:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
  have hD : 1 ≤ (D:ℝ)^(2/3:ℝ) := Real.one_le_rpow
    (show 1 ≤ (D:ℝ) by exact_mod_cast hd.trans hdD) (by norm_num)
  have hp : (d:ℝ)^(8/3:ℝ) ≤ (d:ℝ)^2 * (D:ℝ)^(2/3:ℝ) := by
    rw [show (8/3:ℝ) = 2+2/3 by norm_num,Real.rpow_add hd',Real.rpow_two]
    gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (dual_nonsquare hd).2 (Real.sqrt_nonneg _))
    (dual_square hd).2) (by positivity : 0 ≤ A/(d:ℝ)^2)).trans ?_
  calc
    _ ≤ A/(d:ℝ)^2 * ((d.divisors.card:ℝ) * (18*((d:ℝ)^2 * (D:ℝ)^(2/3:ℝ))) +
        4*(d:ℝ)^2 * ((D:ℝ)^(2/3:ℝ) * d.divisors.card)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · gcongr
      · exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hD hcard)
    _ = _ := by field_simp; ring
theorem dualError_bound {D:ℕ} (hD : 1 ≤ D) {A:ℝ} (hA : 0 ≤ A) :
    dualError D A ≤ dualMajorant D A := by
  have h := mul_le_mul_of_nonneg_left (SJ.divisor_mean hD)
    (by positivity : 0 ≤ 22*A*(D:ℝ)^(2/3:ℝ))
  rw [mul_sum] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset Odd _) (fun _ _ _ => by positivity))
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hp,hle⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact dualError_local hp hle hA
  · unfold dualMajorant
    rw [show (5/3:ℝ) = 2/3+1 by norm_num,Real.rpow_add (Nat.cast_pos.mpr hD),Real.rpow_one]
    ring
lemma dual_log_scale {t:ℝ} (ht : 1 ≤ t) (hl : 1 ≤ Real.log t) :
    1+Real.log (4*t^192+1) ≤ 200*Real.log t := by
  have h1 : 1 ≤ t^192 := one_le_pow₀ ht
  have h := Real.log_le_log (by positivity : 0 < 4*t^192+1)
    (show 4*t^192+1 ≤ 5*t^192 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
lemma dualMajorant_scale {t:ℕ} (ht : 1 ≤ t) (hl : 1 ≤ Real.log t)
    {a:ℝ} (ha : 0 ≤ a) :
    dualMajorant (t^57) (a*(1+Real.log (4*(t:ℝ)^192+1)))/(t:ℝ)^96 ≤
      (22*a*200*58) * ((Real.log t)^2/(t:ℝ)) := by
  have hx : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hx' : 0 < (t:ℝ) := zero_lt_one.trans_le hx
  have hy : 0 ≤ Real.log (4*(t:ℝ)^192+1) := Real.log_nonneg (by nlinarith [sq_nonneg ((t:ℝ)^96)])
  have hpow : ((t:ℝ)^57)^(5/3:ℝ) = (t:ℝ)^95 := by
    rw [← Real.rpow_natCast_mul hx'.le,show ((57:ℕ):ℝ)*(5/3:ℝ) = ((95:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  unfold dualMajorant
  rw [Nat.cast_pow,hpow,Real.log_pow]
  have hlog : 1+((57:ℕ):ℝ)*Real.log t ≤ 58*Real.log t := by norm_num; linarith
  calc
    _ ≤ (22*(a*(200*Real.log t))*(t:ℝ)^95*(58*Real.log t))/(t:ℝ)^96 := by
      have hscale := dual_log_scale hx hl
      have hl' := Real.log_nonneg hx
      gcongr
    _ = _ := by field_simp
theorem dualMajorant_limit {a:ℝ} (ha : 0 ≤ a) :
    Tendsto (fun T:ℕ => dualMajorant (T^57)
      (a*(1+Real.log (4*(T:ℝ)^192+1)))/(T:ℝ)^96) atTop (𝓝 0) := by
  have ht : Tendsto (fun T:ℕ => (Real.log T)^2/(T:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hb := ht.const_mul (22*a*200*58)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
    have h : 0 ≤ Real.log (4*(t:ℝ)^192+1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
    have hy : 0 ≤ Real.log ((t^57:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast one_le_pow₀ ht)
    unfold dualMajorant
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with t ht hl
    exact dualMajorant_scale ht hl ha
theorem dualError_limit {a:ℝ} (ha : 0 ≤ a) :
    Tendsto (fun T:ℕ => dualError (T^57)
      (a*(1+Real.log (4*(T:ℝ)^192+1)))/(T:ℝ)^96) atTop (𝓝 0) := by
  have hA (t:ℕ) : 0 ≤ a*(1+Real.log (4*(t:ℝ)^192+1)) :=
    mul_nonneg ha (add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (dualMajorant_limit ha)
    (Eventually.of_forall fun t => div_nonneg (dualError_nonneg _ (hA t)) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  exact div_le_div_of_nonneg_right (dualError_bound (one_le_pow₀ ht) (hA t)) (by positivity)
end
end AM
namespace AM
open Finset
noncomputable section
def dualLift (f:ℕ → ℝ) := Function.extend (fun h:ℕ => 2*h^2) f (fun _ => 0)
lemma dualLift_inj : Function.Injective (fun h:ℕ => 2*h^2) := by
  intro i j h
  exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp (Nat.mul_left_cancel (by decide : 0 < 2) h)
lemma dualLift_at (f:ℕ → ℝ) (h:ℕ) : dualLift f (2*h^2) = f h :=
  dualLift_inj.extend_apply _ _ _
lemma dualLift_of_not (f:ℕ → ℝ) {k:ℕ} (hk : ¬ ∃ h:ℕ,k = 2*h^2) :
    dualLift f k = 0 :=
  Function.extend_apply' _ _ _ (fun ⟨h,he⟩ => hk ⟨h,he.symm⟩)
lemma dualLift_sum {f:ℕ → ℝ} (hf : Summable f) :
    Summable (dualLift f) ∧ (∑' k,dualLift f k) = ∑' h,f h := by
  have h0 : ∀ k ∉ Set.range (fun h:ℕ => 2*h^2),dualLift f k = 0 :=
    fun k hk => Function.extend_apply' _ _ _ hk
  constructor
  · apply (dualLift_inj.summable_iff h0).mp
    simpa only [Function.comp_def,dualLift_at] using hf
  · rw [← dualLift_inj.tsum_eq (f := dualLift f) (fun k hk => by
      by_contra he
      exact hk (h0 k he))]
    simp only [dualLift_at]
structure DualBounds (d:ℕ) (A:ℝ) (a b:ℕ → ℝ) : Prop where
  a0 : a 0 = 0
  b0 : b 0 = 0
  sb : Summable b
  nonsquare : ∀ k:ℕ,0 < k → (¬ ∃ h:ℕ,k = 2*h^2) →
    |a k| ≤ A * Real.sqrt d.divisors.card * (k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))
  square : ∀ h:ℕ,0 < h →
    |a (2*h^2) - b h| ≤ A * Real.sqrt ((d:ℝ)*h) * MS ((h:ℝ)^2/(d:ℝ)^2)
theorem dual_row {d:ℕ} {A:ℝ} (hd : 1 ≤ d) (hA : 0 ≤ A) {a b:ℕ → ℝ}
    (h : DualBounds d A a b) :
    Summable a ∧ |(∑' k,a k) - ∑' j,b j| ≤ A *
    (Real.sqrt d.divisors.card * (∑' k:ℕ,(k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))) +
      ∑' j:ℕ,Real.sqrt ((d:ℝ)*j) * MS ((j:ℝ)^2/(d:ℝ)^2)) := by
  let F (k:ℕ) := (k:ℝ)^(1/3:ℝ) * MN (k / (2*(d:ℝ)^2))
  let G (j:ℕ) := Real.sqrt ((d:ℝ)*j) * MS ((j:ℝ)^2/(d:ℝ)^2)
  let w (k:ℕ) := A * (Real.sqrt d.divisors.card * F k + dualLift G k)
  have hsF : Summable F := (dual_nonsquare hd).1
  have hsG : Summable G := (dual_square hd).1
  have hg := dualLift_sum hsG
  have hb := dualLift_sum h.sb
  have hw : Summable w := ((hsF.mul_left _).add hg.1).mul_left _
  have he : (∑' k,w k) = A * (Real.sqrt d.divisors.card * (∑' k,F k) + ∑' k,G k) := by
    unfold w
    rw [tsum_mul_left,(hsF.mul_left _).tsum_add hg.1,tsum_mul_left,hg.2]
  have hle (k:ℕ) : ‖a k - dualLift b k‖ ≤ w k := by
    have hp : 0 ≤ Real.sqrt d.divisors.card * F k := by unfold F MN; split <;> positivity
    rw [Real.norm_eq_abs]
    unfold w
    by_cases hk : ∃ j:ℕ,k = 2*j^2
    · obtain ⟨j,rfl⟩ := hk
      rw [dualLift_at,dualLift_at]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) hA)
      rcases eq_zero_or_pos j with rfl|hj
      · simp [G,h.a0,h.b0]
      · exact (h.square j hj).trans_eq (by unfold G; ring)
    · have hk' : 0 < k := Nat.pos_of_ne_zero (fun he => hk ⟨0,by simp [he]⟩)
      rw [dualLift_of_not _ hk,dualLift_of_not _ hk,sub_zero,add_zero]
      exact (h.nonsquare k hk' hk).trans_eq (by unfold F; ring)
  have hdif : Summable (fun k => a k - dualLift b k) := hw.of_norm_bounded hle
  have ha : Summable a := by simpa only [sub_add_cancel] using hdif.add hb.1
  refine ⟨ha,?_⟩
  rw [← hb.2,← ha.tsum_sub hb.1,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hdif.norm).trans ((hdif.norm.tsum_le_tsum hle hw).trans_eq he)
theorem dual_pack {D:ℕ} {A:ℝ} (hA : 0 ≤ A) {a b:ℕ → ℕ → ℝ}
    (h : ∀ d ∈ (Icc 1 D).filter Odd,DualBounds d A (a d) (b d)) :
    (∀ d ∈ (Icc 1 D).filter Odd,Summable (a d)) ∧
    |∑ d ∈ (Icc 1 D).filter Odd,(ArithmeticFunction.moebius d:ℝ) / (d:ℝ)^2 *
      ((∑' k,a d k) - ∑' j,b d j)| ≤ dualError D A := by
  have hh (d:ℕ) (hd : d ∈ (Icc 1 D).filter Odd) :=
    dual_row (mem_Icc.mp (mem_filter.mp hd).1).1 hA (h d hd)
  refine ⟨fun d hd => (hh d hd).1,(abs_sum_le_sum_abs _ _).trans ?_⟩
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  have hm : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  exact (mul_le_mul (div_le_div_of_nonneg_right hm (sq_nonneg _)) (hh d hd).2
    (abs_nonneg _) (by positivity)).trans_eq (by ring)
end
end AM
namespace AM
noncomputable section
theorem expected_eq (X d:ℕ) :
    (fun h => expectedTerm X d (h+1)) =
    fun h => (SC.series 1/4 * mass * Real.sqrt X) * SJ.entry d h := by
  funext h
  simp [expectedTerm,SJ.entry]
theorem expected_summable (X:ℕ) {d:ℕ} (hd : 0 < d) : Summable (expectedTerm X d) := by
  rw [← summable_nat_add_iff 1,expected_eq]
  exact (SJ.h_tail KJ.kernel_bound d hd).1.mul_left _
theorem expected_tsum (X:ℕ) {d:ℕ} (hd : 0 < d) :
    ∑' h,expectedTerm X d h =
      (SC.series 1/4 * mass * Real.sqrt X) * ∑' h,SJ.entry d h := by
  rw [(expected_summable X hd).tsum_eq_zero_add,expected_eq,tsum_mul_left]
  simp [expectedTerm]
private lemma twice_nonsquare {k:ℕ} (hk : ¬ ∃ h:ℕ,k = 2*h^2) : ¬ IsSquare (2*k) := by
  rintro ⟨a,ha⟩
  have h : 2 ∣ a * a := ⟨k,ha.symm⟩
  obtain ⟨j,rfl⟩ := or_self_iff.mp (Nat.prime_two.dvd_mul.mp h)
  exact hk ⟨j,by nlinarith⟩
private lemma ms_to_mn {z:ℝ} (hz : 0 < z) : MS z ≤ MN z := by
  unfold MS MN
  split
  · rename_i h
    exact one_div_le_one_div_of_le hz ((Real.le_sqrt hz.le hz.le).mpr (by nlinarith))
  · exact le_rfl
theorem classPack {X d:ℕ} {F:ℕ → ℝ → ℝ → ℝ} (hX : 0 < X) (hd : 0 < d)
    (hzero : ∀ r z,0 < z → F r z 2 = 0)
    (hlip : ∀ r z,0 < z → ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 →
      |F r z s - F r z t| ≤ 1000 * MS z * (t - s))
    (hav : ∀ y:ℝ,0 < y →
      (∫ t in (0:ℝ)..2,F 1 (y^2) t) + (∫ t in (0:ℝ)..2,F 3 (y^2) t) =
      mass * (SJ.J y / 2)) :
    DualBounds d (480000 * (1+Real.log (4*(X:ℝ)+1))) (harmonicTerm F X d) (expectedTerm X d) := by
  have hv (r:ℕ) (z:ℝ) (hz : 0 < z) : ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 →
      |F r z s - F r z t| ≤ (fun u => 1000 * MS z * u) t - (fun u => 1000 * MS z * u) s := by
    simpa only [mul_sub] using hlip r z hz
  have hL : 0 ≤ Real.log (4*(X:ℝ)+1) := Real.log_nonneg (by simp)
  refine ⟨by simp [harmonicTerm],by simp [expectedTerm],expected_summable X hd,?_,?_⟩
  · intro k hk hn
    let z := (k:ℝ)/(2*(d:ℝ)^2)
    have hz : 0 < z := by unfold z; positivity
    have h (r:ℕ) (hr : r = 1 ∨ r = 3) := class_mean_nonsquare hX hd hr
      (twice_nonsquare hn) (hv r z hz)
    rw [harmonicTerm,if_neg hk.ne',abs_mul,abs_neg_one_pow,one_mul]
    refine (abs_add_le _ _).trans ((add_le_add (h 1 (.inl rfl)) (h 3 (.inr rfl))).trans ?_)
    rw [hzero 1 z hz,hzero 3 z hz,Nat.cast_mul,Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
    have hm : 0 ≤ MS z := by unfold MS; split <;> positivity
    have hp : (2:ℝ)^(1/3:ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    simp only [abs_zero,zero_add,mul_zero,sub_zero]
    have ha := mul_le_mul hp (ms_to_mn hz) hm (by norm_num)
    let u := Real.sqrt d.divisors.card * (k:ℝ)^(1/3:ℝ) * (1+Real.log (4*(X:ℝ)+1))
    have hu : 0 ≤ u := by unfold u; positivity
    have hh := mul_le_mul_of_nonneg_left ha hu
    unfold u z at hh
    unfold z
    linarith only [hh]
  · intro j hj
    let y := (j:ℝ)/d
    have hy : 0 < y := by unfold y; positivity
    have hz : 0 < y^2 := pow_pos hy _
    let c := SC.series 1/2 * SJ.rho (d*j) * Real.sqrt X
    have h (r:ℕ) (hr : r = 1 ∨ r = 3) := class_mean_square hX hd hr hj (hv r (y^2) hz)
    have hz' : ((↑(2*j^2:ℕ):ℝ)/(2*(d:ℝ)^2)) = y^2 := by
      unfold y
      push_cast
      field_simp
    have ha : expectedTerm X d j =
        c * (∫ t in (0:ℝ)..2,F 1 (y^2) t) + c * (∫ t in (0:ℝ)..2,F 3 (y^2) t) := by
      rw [expectedTerm,if_neg hj.ne',← mul_add,hav y hy]
      unfold c y
      ring
    rw [harmonicTerm,if_neg (by positivity : 2*j^2 ≠ 0),pow_mul,
      show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul,hz',
      show 2*(2*j^2) = 4*j^2 by ring,ha,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (h 1 (.inl rfl)) (h 3 (.inr rfl))).trans ?_)
    rw [hzero 1 _ hz,hzero 3 _ hz,Nat.cast_mul]
    simp only [abs_zero,zero_add,mul_zero,sub_zero,y,div_pow]
    have hm : 0 ≤ MS ((j:ℝ)^2/(d:ℝ)^2) := by unfold MS; split <;> positivity
    linarith only [show 0 ≤ Real.sqrt ((d:ℝ)*j) * (1+Real.log (4*(X:ℝ)+1)) *
      MS ((j:ℝ)^2/(d:ℝ)^2) by positivity]
end
end AM
namespace AM
open Finset
noncomputable section
def squareRow (b n:ℕ):ℝ :=
  if 1 < n ∧ (Odd n ∧ Squarefree n) ∧ b.Coprime n then 1 else 0
lemma squareRow_sum {t:ℕ} (ht : 1 ≤ t) (b:ℕ) :
    (∑ n ∈ Ioc 0 t,squareRow b n) + 1 =
      (SC.count t b 1:ℝ) + (SC.count t b 3:ℝ) := by
  have hi : 1 ∈ Ioc 0 t := mem_Ioc.mpr ⟨by decide,ht⟩
  have h1 : (1:ℝ) = ∑ n ∈ Ioc 0 t,if n = 1 then 1 else 0 := by simp [hi]
  rw [h1,← sum_add_distrib,SC.count,SC.count,← sum_boole,← sum_boole,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).1
  by_cases h : n = 1
  · subst n; norm_num [squareRow]
  have h' : 1 < n := by omega
  simp only [squareRow,h',h,true_and,if_false,add_zero,Nat.coprime_comm (n := b) (m := n)]
  by_cases ho : Odd n
  · rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with hc|hc <;>
      norm_num [ho,hc,Nat.coprime_comm (n := b) (m := n)]
  · simp [ho]
lemma squareMean_le (b:ℕ) : |SC.series 1 / 2 * SJ.rho b| ≤ 1 := by
  have h := (SC.coeff_tail 1 (D := 1) le_rfl).2
  norm_num [sum_range_succ,SC.coeff] at h
  rw [abs_mul,abs_of_nonneg (SJ.rho_mem b).1,abs_of_pos (by have := SC.series_pos; positivity)]
  exact mul_le_one₀ (by linarith [(abs_le.mp h).2]) (SJ.rho_mem b).1 (SJ.rho_mem b).2
lemma square_one_le {X b:ℕ} (hX : 0 < X) (hb : 0 < b) :
    1 ≤ (b.divisors.card:ℝ) * Real.sqrt X := by
  have h : 0 < b.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h)
    (Real.one_le_sqrt.mpr (by exact_mod_cast hX))
lemma squarePrefix {X b:ℕ} (hX : 0 < X) (hb : 0 < b) (t:ℕ) (ht : t ≤ 2*X) :
    |(∑ n ∈ Ioc 0 t,squareRow b n) - SC.series 1 / 2 * SJ.rho b * t| ≤
      9 * (b.divisors.card:ℝ) * Real.sqrt X := by
  rcases t.eq_zero_or_pos with ht0|ht0
  · subst t; simp; positivity
  have hs : Real.sqrt t ≤ 2 * Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [show (t:ℝ) ≤ 2*X by exact_mod_cast ht]⟩
  have h1 := abs_le.mp (SC.estimate_rho ht0 hb (Or.inl (rfl : 1 = 1)))
  have h3 := abs_le.mp (SC.estimate_rho ht0 hb (Or.inr (rfl : 3 = 3)))
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b.divisors.card)
  have he := squareRow_sum ht0 b
  have ho := square_one_le hX hb
  rw [abs_le]
  constructor <;> linarith
theorem squareWeighted {X b:ℕ} (hX : 0 < X) (hb : 0 < b)
    {f:ℝ → ℝ} (hf : Antitone f) (h0 : f 0 ≤ 1) (h2 : 0 ≤ f 2) :
    |(∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ b.Coprime n),
      f (n / (X:ℝ))) - (SC.series 1 / 2) * SJ.rho b * X * (∫ t in (0:ℝ)..2,f t)| ≤
      18 * (b.divisors.card:ℝ) * Real.sqrt X := by
  let u (n:ℕ) := (n:ℝ)/X
  let A := (SC.series 1 / 2) * SJ.rho b * X
  let L := 9 * (b.divisors.card:ℝ) * Real.sqrt X
  have hx : 0 < (X:ℝ) := by positivity
  have hu : Monotone u := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hx.le
  have hz : u 0 = 0 := by simp [u]
  have hu2 : u (2*X) = 2 := by unfold u; push_cast; field_simp
  have hl : 0 ≤ L := by unfold L; positivity
  have hp (t:ℕ) (ht : t ≤ 2*X) :
      |(∑ n ∈ Ioc 0 t,squareRow b n) - A * u t| ≤ L := by
    rw [show A * u t = (SC.series 1 / 2) * SJ.rho b * t by unfold A u; field_simp]
    exact squarePrefix hX hb t ht
  have hm (n:ℕ) (_hn : n < 2*X) : |A| * (u (n+1) - u n) ≤ L := by
    have hd : u (n+1) - u n = 1/(X:ℝ) := by unfold u; push_cast; ring
    rw [hd,show |A| * (1/(X:ℝ)) = |SC.series 1 / 2 * SJ.rho b| by
      unfold A; rw [abs_mul,abs_of_pos hx]; field_simp]
    exact (squareMean_le b).trans (by unfold L; linarith [square_one_le hX hb])
  have hv (s t:ℝ) (_hs : 0 ≤ s) (hst : s ≤ t) (_ht : t ≤ u (2*X)) :
      |f s - f t| ≤ -f t - -f s := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hf hst))]
    linarith
  have H := weighted_grid (a := squareRow b) (f := f) (V := fun t => -f t) hu hz hl hp hm hv
  have he : (∑ n ∈ Ioc 0 (2*X),squareRow b n * f (u n)) =
      ∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ b.Coprime n),
        f (n / (X:ℝ)) := by
    have hu' : (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ b.Coprime n) =
        (Ioc 0 (2*X)).filter (fun n => 1 < n ∧ (Odd n ∧ Squarefree n) ∧ b.Coprime n) := by
      ext n
      simp only [mem_filter,mem_Ioc]
      exact ⟨fun h => ⟨⟨by have := h.1.1; omega,h.1.2⟩,h.1.1,h.2⟩,
        fun h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩⟩
    rw [hu',sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp [squareRow,u,ite_mul]
  rw [he,hu2,abs_of_nonneg h2,show f 2 + (-f 2 - -f 0) = f 0 by ring] at H
  exact H.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ 2*L) h0).trans_eq
    (by unfold L; ring))
theorem squareAverage {X b:ℕ} (hX : 0 < X) (hb : 0 < b) (z:ℝ) :
    |(∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ b.Coprime n),
      max 0 (g (z^2) - g (n / (X:ℝ)))) -
      (SC.series 1 / 2) * SJ.rho b * X * (∫ t in (0:ℝ)..2,max 0 (g (z^2) - g t))| ≤
      18 * (b.divisors.card:ℝ) * Real.sqrt X := by
  refine squareWeighted hX hb (f := fun t => max 0 (g (z^2) - g t)) ?_ ?_ (le_max_left _ _)
  · exact fun _ _ h => max_le_max le_rfl (sub_le_sub_left (g_mono h) _)
  · exact max_le zero_le_one ((sub_le_self _ (g_pos 0)).trans (g_le _))
def PS (z:ℝ) := (∫ t in (0:ℝ)..2,max 0 (g (z^2) - g t)) / z^2
end
end AM
namespace AM
open Finset MeasureTheory
noncomputable section
def psPrim (w:ℝ) := ∫ t in (0:ℝ)..w,1 - g t
def psH (z:ℝ) := ∫ t in (0:ℝ)..1,1 - g (t*z^2)
lemma psCont : Continuous (fun t => 1 - g t) := continuous_const.sub g_cont
lemma psHCont (z:ℝ) : Continuous (fun t => 1 - g (t*z^2)) :=
  continuous_const.sub (g_cont.comp (continuous_id.mul continuous_const))
lemma psH_range (z:ℝ) : 0 ≤ psH z ∧ psH z ≤ 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun t _ => sub_nonneg.mpr (g_le _)),?_⟩
  have h : psH z ≤ ∫ _t in (0:ℝ)..1,(1:ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one ((psHCont z).intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ => sub_le_self _ (g_pos _))
  simpa using h
lemma psH_eq {z:ℝ} (hz : z ≠ 0) : psH z = psPrim (z^2) / z^2 := by
  unfold psH psPrim
  rw [intervalIntegral.integral_comp_mul_right (fun t => 1-g t) (pow_ne_zero 2 hz),
    zero_mul,one_mul,smul_eq_mul,div_eq_inv_mul]
lemma psH_anti {s t:ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : psH t ≤ psH s := by
  refine intervalIntegral.integral_mono_on zero_le_one ((psHCont t).intervalIntegrable _ _)
    ((psHCont s).intervalIntegrable _ _) (fun x hx => sub_le_sub_left ?_ _)
  exact g_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2) hx.1)
lemma ps_formula (z:ℝ) : PS z = psH z - q z := by
  have hc : Continuous (fun t => max 0 (g (z^2) - g t)) :=
    continuous_const.max (continuous_const.sub g_cont)
  have hz : (∫ t in z^2..2,max 0 (g (z^2) - g t)) = 0 := by
    have he : (∫ t in z^2..2,max 0 (g (z^2) - g t)) = ∫ _t in z^2..2,(0:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => max_eq_left (sub_nonpos.mpr ?_)
      rcases le_total (z^2) 2 with h|h
      · rw [Set.uIcc_of_le h] at ht
        exact g_mono ht.1
      · rw [Set.uIcc_of_ge h] at ht
        rw [high ht.1]
        exact g_le _
    simp [he]
  have he : (∫ t in (0:ℝ)..2,max 0 (g (z^2) - g t)) = psPrim (z^2) - z^2 * q z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (z^2)) (hc.intervalIntegrable (z^2) 2),hz,add_zero]
    calc
      _ = ∫ t in (0:ℝ)..z^2,((1-g t) - q z) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (sq_nonneg _)] at ht
        dsimp [q]
        rw [max_eq_right (sub_nonneg.mpr (g_mono ht.2))]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (psCont.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const,sub_zero,smul_eq_mul,psPrim]
  unfold PS
  rw [he]
  by_cases h : z = 0
  · subst z
    norm_num [psH,q,low]
  rw [psH_eq h]
  field_simp
lemma ps_variation (s t:ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |PS s - PS t| ≤ (-psH t - q t) - (-psH s - q s) := by
  have hq : q t ≤ q s := sub_le_sub_left (g_mono (pow_le_pow_left₀ hs hst 2)) _
  rw [ps_formula s,ps_formula t,abs_le]
  constructor <;> linarith [psH_anti hs hst]
lemma ps_integrable {s t:ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : IntervalIntegrable PS volume s t :=
  var_integrable (V := fun x => -psH x - q x) (fun x y hx hxy _ => ps_variation x y hx hxy)
    hs hst le_rfl
lemma ps_prim_deriv {z:ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => psPrim (y^2) / y) (q z - PS z) z := by
  have h₁ : HasDerivAt psPrim (q z) (z^2) :=
    intervalIntegral.integral_hasDerivAt_right (psCont.intervalIntegrable _ _)
      (psCont.stronglyMeasurableAtFilter _ _) psCont.continuousAt
  have h₂ : HasDerivAt (fun y:ℝ => y^2) (2*z) z := by
    simpa using! (hasDerivAt_id' z).pow 2
  rw [ps_formula,psH_eq hz.ne',
    show q z - (psPrim (z^2)/z^2 - q z) = (q z * (2*z) * z - psPrim (z^2) * 1)/z^2
      by field_simp; ring]
  exact (h₁.comp (h := fun y:ℝ => y^2) z h₂).div (hasDerivAt_id' z) hz.ne'
lemma ps_norm {Y:ℝ} (hY : 2 ≤ Y) :
    (∫ z in (0:ℝ)..Y,PS z) = mass - psPrim (Y^2) / Y := by
  have h1 : (∫ z in (0:ℝ)..1,q z - PS z) = 1 := by
    have he : (∫ z in (0:ℝ)..1,q z - PS z) = ∫ _z in (0:ℝ)..1,(1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le zero_le_one] at hz
      have ha : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
      have h0 : (∫ t in (0:ℝ)..2,max 0 (g (z^2) - g t)) = 0 := by
        have h (t:ℝ) : max 0 (g (z^2) - g t) = 0 :=
          max_eq_left (sub_nonpos.mpr ((low ha).le.trans (g_pos _)))
        simp [h]
      dsimp only
      rw [PS,h0,zero_div,sub_zero,q,low ha,sub_zero]
    simp [he]
  have h2 : (∫ z in (0:ℝ)..Y,q z) = mass := by
    have he : (∫ z in (2:ℝ)..Y,q z) = ∫ _z in (2:ℝ)..Y,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le hY] at hz
      exact q_zero hz.1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (q_cont.intervalIntegrable 0 2) (q_cont.intervalIntegrable 2 Y),he]
    simp [mass]
  have h3 : psPrim 1 = 1 := by
    have he : psPrim 1 = ∫ _t in (0:ℝ)..1,(1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp [low ht.2]
    simp [he]
  have hi (a b:ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun z => q z - PS z) volume a b :=
    (q_cont.intervalIntegrable _ _).sub (ps_integrable ha hab)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => psPrim (y^2) / y) (f' := fun z => q z - PS z) (a := 1) (b := Y) (by
      intro z hz
      rw [Set.uIcc_of_le (by linarith : 1 ≤ Y)] at hz
      exact ps_prim_deriv (zero_lt_one.trans_le hz.1)) (hi 1 Y zero_le_one (by linarith))
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi 0 1 le_rfl zero_le_one)
    (hi 1 Y zero_le_one (by linarith))
  rw [h1,h4,one_pow,h3,div_one,
    intervalIntegral.integral_sub (q_cont.intervalIntegrable _ _)
      (ps_integrable le_rfl (by linarith)),h2] at h5
  linarith
lemma ps_nonneg (z:ℝ) : 0 ≤ PS z :=
  div_nonneg (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => le_max_left _ _))
    (sq_nonneg _)
lemma ps_upper (z:ℝ) : PS z ≤ 2 / z^2 := by
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hc : Continuous (fun t => max 0 (g (z^2) - g t)) :=
    continuous_const.max (continuous_const.sub g_cont)
  have h : (∫ t in (0:ℝ)..2,max 0 (g (z^2) - g t)) ≤ ∫ _t in (0:ℝ)..2,(1:ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun t _ =>
        max_le zero_le_one ((sub_le_self _ (g_pos t)).trans (g_le _))
  simpa using h
lemma ps_prim_range {Y:ℝ} (hY : 2 ≤ Y) : 0 ≤ psPrim (Y^2) ∧ psPrim (Y^2) ≤ 2 := by
  have he : psPrim (Y^2) = psPrim 2 := by
    have h0 : (∫ t in (2:ℝ)..Y^2,1 - g t) = ∫ _t in (2:ℝ)..Y^2,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by nlinarith : 2 ≤ Y^2)] at ht
      simp [high ht.1]
    unfold psPrim
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (psCont.intervalIntegrable 0 2) (psCont.intervalIntegrable 2 (Y^2)),h0]
    simp
  rw [he]
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sub_nonneg.mpr (g_le t)),?_⟩
  have h : psPrim 2 ≤ ∫ _t in (0:ℝ)..2,(1:ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (psCont.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ => sub_le_self _ (g_pos _))
  simpa using h
lemma ps_A_mem (d:ℕ) : 0 ≤ SJ.A d ∧ SJ.A d ≤ 1 :=
  ⟨ge_of_tendsto' (SJ.Ap_tendsto d) (fun n => (SJ.Ap_mem d n).1),
   le_of_tendsto' (SJ.Ap_tendsto d) (fun n => (SJ.Ap_mem d n).2)⟩
lemma ps_tail {X d:ℕ} (hX : 1 ≤ X) (hd : 1 ≤ d) (H:ℕ) :
    |∑ e ∈ (Ioc X H).filter Odd,SJ.rho (d*e) * PS ((d:ℝ)*e/Real.sqrt X)| ≤ 2 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ 2*(X:ℝ) * (∑ e ∈ (Ioc X H).filter Odd,1/(e:ℝ)^2) := by
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      have he0 : (0:ℝ) < e := Nat.cast_pos.mpr (lt_trans hX (mem_Ioc.mp (mem_filter.mp he).1).1)
      rw [abs_of_nonneg (mul_nonneg (SJ.rho_mem _).1 (ps_nonneg _))]
      apply (mul_le_of_le_one_left (ps_nonneg _) (SJ.rho_mem _).2).trans
      apply (ps_upper _).trans
      rw [div_pow,Real.sq_sqrt hx.le]
      field_simp
      nlinarith
    _ ≤ 2*(X:ℝ)*(1/(X:ℝ)) := mul_le_mul_of_nonneg_left (OH.tail hX) (by positivity)
    _ = 2 := by field_simp
lemma ps_weighted {X d:ℕ} (hX : 1 ≤ X) (hd : 1 ≤ d) {c:ℝ} (hc : 0 < c) :
    |(∑ e ∈ (Ioc 0 X).filter Odd,SJ.rho (d*e) * PS (c*e)) -
        SJ.A d / (2*c) * (∫ t in (0:ℝ)..c*X,PS t)| ≤ 4 * (3+Real.log X) := by
  let a (e:ℕ) := if Odd e then SJ.rho (d*e) else 0
  let u (e:ℕ) := c * e
  let V (t:ℝ) := -psH t - q t
  have hull := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
  have hl : 0 ≤ 3 + Real.log X := by linarith
  have hu : Monotone u :=
    fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc.le
  have hz : u 0 = 0 := by simp [u]
  have hp (n:ℕ) (hn : n ≤ X) :
      |(∑ j ∈ Ioc 0 n,a j) - SJ.A d / (2*c) * u n| ≤ 3 + Real.log X := by
    rcases n.eq_zero_or_pos with hn0|hn0
    · subst n; simpa [hz] using hl
    have he : SJ.A d / (2*c) * u n = (n:ℝ)/2 * SJ.A d := by unfold u; field_simp
    unfold a
    rw [he,← sum_filter,show Ioc (0:ℕ) n = Icc 1 n by ext i; simp [Nat.succ_le_iff]]
    exact (SJ.rho_average_odd hd hn0).trans
      (add_le_add le_rfl (Real.log_le_log (by positivity) (Nat.cast_le.mpr hn)))
  have hm (n:ℕ) (_hn : n < X) :
      |SJ.A d / (2*c)| * (u (n+1) - u n) ≤ 3 + Real.log X := by
    rw [abs_of_nonneg (div_nonneg (ps_A_mem d).1 (by positivity)),
      show SJ.A d / (2*c) * (u (n+1) - u n) = SJ.A d / 2 by unfold u; push_cast; field_simp; ring]
    linarith [(ps_A_mem d).2]
  have hv (s t:ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (_ht : t ≤ u X) :
      |PS s - PS t| ≤ V t - V s := ps_variation s t hs hst
  have h := weighted_grid hu hz hl hp hm hv
  have hb : |PS (u X)| + (V (u X) - V 0) ≤ 2 := by
    rw [abs_of_nonneg (ps_nonneg _),ps_formula]
    unfold V
    have hq : q 0 ≤ 1 := sub_le_self _ (g_pos _)
    linarith [(psH_range 0).2,q_nonneg (u X)]
  have he : (∑ n ∈ Ioc 0 X,a n * PS (u n)) =
      ∑ n ∈ (Ioc 0 X).filter Odd,SJ.rho (d*n) * PS (c*n) := by
    simp only [sum_filter,a,u,ite_mul,zero_mul]
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(3 + Real.log X))).trans_eq
    (by ring))
theorem ps_average {X d H:ℕ} (hX : 4 ≤ X) (hd : 1 ≤ d) (hH : X ≤ H) :
    |(∑ e ∈ (Ioc 0 H).filter Odd,SJ.rho (d*e) * PS ((d:ℝ)*e/Real.sqrt X)) -
      SJ.A d * mass * Real.sqrt X / (2*d)| ≤ 24 * (1 + Real.log X) := by
  let c := (d:ℝ) / Real.sqrt X
  have hx : 1 ≤ X := by omega
  have hx' : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : 0 < (X:ℝ) := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  have hs : 2 ≤ Real.sqrt X := by
    nlinarith [Real.sq_sqrt hx0.le,Real.sqrt_nonneg (X:ℝ)]
  have hs0 : 0 < Real.sqrt X := by linarith
  have hc : 0 < c := div_pos hd0 hs0
  have hcX : c*X = d*Real.sqrt X := by
    unfold c
    field_simp
    rw [Real.sq_sqrt hx0.le]
  have hY : 2 ≤ c*X := by rw [hcX]; nlinarith
  have hw := ps_weighted hx hd hc
  rw [ps_norm hY,mul_sub,show SJ.A d / (2*c) * mass =
    SJ.A d * mass * Real.sqrt X / (2*d) by unfold c; field_simp] at hw
  have herr : SJ.A d / (2*c) * (psPrim ((c*X)^2) / (c*X)) ≤ 1 := by
    rw [show SJ.A d / (2*c) * (psPrim ((c*X)^2) / (c*X)) =
      SJ.A d * psPrim ((c*X)^2) / (2*(d:ℝ)^2) by
      rw [hcX]; unfold c; field_simp]
    apply (div_le_one (by positivity)).mpr
    exact ((mul_le_of_le_one_left (ps_prim_range hY).1 (ps_A_mem d).2).trans
      (ps_prim_range hY).2).trans (by nlinarith)
  have herr' : 0 ≤ SJ.A d / (2*c) * (psPrim ((c*X)^2) / (c*X)) :=
    mul_nonneg (div_nonneg (ps_A_mem d).1 (by positivity))
      (div_nonneg (ps_prim_range hY).1 (by positivity))
  have he : (Ioc 0 H).filter Odd = (Ioc 0 X).filter Odd ∪ (Ioc X H).filter Odd := by
    rw [← filter_union]
    congr 1
    ext i
    simp only [mem_union,mem_Ioc]
    omega
  have hdj : Disjoint ((Ioc 0 X).filter Odd) ((Ioc X H).filter Odd) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (not_lt.mpr (mem_Ioc.mp (mem_filter.mp hi).1).2) (mem_Ioc.mp (mem_filter.mp hj).1).1
  have he' (e:ℕ) : c * e = (d:ℝ)*e / Real.sqrt X := by unfold c; ring
  simp only [he'] at hw herr herr'
  have ht := abs_le.mp (ps_tail hx hd H)
  have hl := Real.log_nonneg (show 1 ≤ (X:ℝ) by linarith)
  rw [he,sum_union hdj,abs_le]
  constructor <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2]
end
end AM
namespace AM
open Finset
noncomputable section
lemma divisors_sqrt (n:ℕ) : (n.divisors.card:ℝ) ≤ 2 * Real.sqrt n := by
  let S := Ioc 0 n.sqrt
  have hs : n.divisors ⊆ S ∪ S.image (fun x => n/x) := by
    intro x hx
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hx
    by_cases h : x ≤ n.sqrt
    · exact mem_union_left _ (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hx,h⟩)
    · have hl : n/x ≤ n.sqrt := by
        by_contra! ht
        have hle : (n.sqrt+1) * (n.sqrt+1) ≤ n/x*x :=
          Nat.mul_le_mul ht (lt_of_not_ge h)
        rw [Nat.div_mul_cancel hd] at hle
        exact (Nat.not_succ_le_self _) (Nat.le_sqrt.mpr hle)
      exact mem_union_right _ (mem_image.mpr ⟨n/x,mem_Ioc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_mem_divisors hx),hl⟩,
        Nat.div_div_self hd hn⟩)
  have h : n.divisors.card ≤ 2 * n.sqrt := by
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    simpa [S,two_mul] using (Nat.add_le_add_left
      (card_image_le (s := S) (f := fun x => n/x)) S.card)
  exact (Nat.cast_le.mpr h).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))
lemma sq_tail_bound {X d:ℕ} (hX : 0 < X) (hd : 1 ≤ d) (hdX : d^2 ≤ X) (H:ℕ) :
    (∑ e ∈ Ioc ⌊Real.sqrt X / d⌋₊ H,
      36 * Real.sqrt d * Real.sqrt X / (d:ℝ)^2 * (Real.sqrt e / (e:ℝ)^2)) ≤
      144 * (X:ℝ)^(1/4:ℝ) / d := by
  let N := ⌊Real.sqrt X / d⌋₊
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : 1 ≤ N := by
    rw [Nat.one_le_floor_iff,le_div_iff₀ hd',one_mul]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hdX)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by linarith
  have hN : Real.sqrt X ≤ 4 * (d:ℝ) * N := by
    have h := Nat.lt_floor_add_one (Real.sqrt X / d)
    have he : Real.sqrt X / d ≤ 4 * (N:ℝ) := h.le.trans (by change (N:ℝ)+1 ≤ _; linarith)
    linarith [(div_le_iff₀ hd').mp he]
  have ht : Real.sqrt (Real.sqrt X) ≤ 2 * Real.sqrt d * Real.sqrt N := by
    refine (Real.sqrt_le_sqrt hN).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
    rw [show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
  have hw : (X:ℝ)^(1/4:ℝ) = Real.sqrt (Real.sqrt X) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hu := dual_tail (p := 1/2) (by norm_num) (by norm_num) hn H
  simp only [← Real.sqrt_eq_rpow,Real.sqrt_div_self] at hu
  rw [← mul_sum,hw]
  refine (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 36 * Real.sqrt d * Real.sqrt X / (d:ℝ)^2)).trans ?_
  have hr : 0 < Real.sqrt (Real.sqrt X) := by positivity
  have hl := mul_le_mul_of_nonneg_left ht (mul_nonneg hr.le (Real.sqrt_nonneg d))
  have hu2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)
  have hstep : Real.sqrt d * Real.sqrt X ≤ 2 * Real.sqrt (Real.sqrt X) * d * Real.sqrt N := by
    calc
      _ = Real.sqrt (Real.sqrt X) * Real.sqrt d * Real.sqrt (Real.sqrt X) := by rw [mul_comm _ (Real.sqrt d),mul_assoc,Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      _ ≤ _ := hl.trans_eq (by linarith only [congrArg (fun z => 2 * Real.sqrt (Real.sqrt X) * z * Real.sqrt N) hu2])
  field_simp
  linarith only [hstep]
def sqPart (X d e:ℕ):ℝ :=
  (∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ (d*e).Coprime n),
    max 0 (g (((d:ℝ)*e/Real.sqrt X)^2) - g (n/(X:ℝ)))) / ((d:ℝ)*e)^2
lemma squareError_term {X d e:ℕ} (hX : 0 < X) (hd : 0 < d) (he : 0 < e) :
    |sqPart X d e - SC.series 1 / 2 * (SJ.rho (d*e) * PS ((d:ℝ)*e/Real.sqrt X))| ≤
      36 * Real.sqrt d * Real.sqrt X / (d:ℝ)^2 * (Real.sqrt e / (e:ℝ)^2) := by
  have hz := squareAverage hX (Nat.mul_pos hd he) ((d:ℝ)*e/Real.sqrt X)
  unfold sqPart PS
  let p := ∫ t in (0:ℝ)..2,max 0 (g (((d:ℝ)*e/Real.sqrt X)^2) - g t)
  have hh : SC.series 1 / 2 * (SJ.rho (d*e) * (p / ((d:ℝ)*e/Real.sqrt X)^2)) =
      SC.series 1 / 2 * SJ.rho (d*e) * X * p / ((d:ℝ)*e)^2 := by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_div_eq_mul_div]
    ring
  rw [hh,← sub_div,abs_div,abs_of_nonneg (sq_nonneg ((d:ℝ)*e))]
  have hc := divisors_sqrt (d*e)
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)] at hc
  refine (div_le_div_of_nonneg_right hz (sq_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0:ℝ) ≤ 18)) (Real.sqrt_nonneg X)) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow]
  ring
lemma squareError_zero {X d e:ℕ} (hX : 0 < X) (hd : 0 < d)
    (he : e ≤ ⌊Real.sqrt X / d⌋₊) :
    sqPart X d e - SC.series 1 / 2 * (SJ.rho (d*e) * PS ((d:ℝ)*e/Real.sqrt X)) = 0 := by
  have hh := (Nat.cast_le.mpr he).trans (Nat.floor_le
    (show (0:ℝ) ≤ Real.sqrt X / d by positivity))
  have hl : (d:ℝ)*e/Real.sqrt X ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hh
  have hg := low (show ((d:ℝ)*e/Real.sqrt X)^2 ≤ 1 from pow_le_one₀ (by positivity) hl)
  have ht (t:ℝ) : max 0 (g (((d:ℝ)*e/Real.sqrt X)^2) - g t) = 0 := by
    rw [hg,zero_sub,max_eq_left (neg_nonpos.mpr (g_pos _))]
  simp only [sqPart,PS,ht,sum_const_zero,intervalIntegral.integral_zero,zero_div,
    mul_zero,sub_zero]
theorem squareError {X d:ℕ} (hX : 4 ≤ X) (hd : 1 ≤ d) (hdX : d^2 ≤ X) (H:ℕ) :
    |(∑ e ∈ (Ioc 0 H).filter Odd,
      (∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ (d*e).Coprime n),
        max 0 (g (((d:ℝ)*e/Real.sqrt X)^2) - g (n/(X:ℝ)))) / ((d:ℝ)*e)^2) -
      SC.series 1 / 2 * ∑ e ∈ (Ioc 0 H).filter Odd,
        SJ.rho (d*e)*PS ((d:ℝ)*e/Real.sqrt X)| ≤ 144 * (X:ℝ)^(1/4:ℝ) / d := by
  have hx : 0 < X := by omega
  let N := ⌊Real.sqrt X / d⌋₊
  have hs : (Ioc N H).filter Odd ⊆ (Ioc 0 H).filter Odd :=
    filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  rw [mul_sum,← sum_sub_distrib,← sum_subset hs]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (sq_tail_bound hx hd hdX H)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset Odd _) (fun _ _ _ => by positivity))
    exact sum_le_sum fun e he => squareError_term hx hd
      ((Nat.zero_le N).trans_lt (mem_Ioc.mp (mem_filter.mp he).1).1)
  · intro e he he'
    have hn : e ≤ N := le_of_not_gt (fun h => he' (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp (mem_filter.mp he).1).2⟩,(mem_filter.mp he).2⟩))
    exact squareError_zero hx hd hn
end
end AM
namespace AM
open Finset Filter ArithmeticFunction
open scoped Topology
noncomputable section
def squareErrorTerm (X D:ℕ):ℝ :=
  (144 * (X:ℝ)^(1/4:ℝ) + 24*D) * (1 + Real.log X)
theorem squareCorrection {X D:ℕ} (hX : 4 ≤ X) (hD : 1 ≤ D) (hDX : D^2 ≤ X)
    (H:ℕ → ℕ) (hH : ∀ d ∈ (Ioc 0 D).filter Odd,X ≤ H d) :
    |(∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ) * ∑ e ∈ (Ioc 0 (H d)).filter Odd,sqPart X d e) -
      SC.series 1 / 4 * mass * Real.sqrt X *
        ∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ) / d * SJ.A d| ≤ squareErrorTerm X D := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hxs := Real.log_nonneg hx
  have hu : |SC.series 1 / 2| ≤ 1 := by simpa [SJ.rho] using squareMean_le 1
  have hh := OH.upper hx (N:=D) (by simpa using (le_self_pow₀ hD (by decide : 2 ≠ 0)).trans hDX)
  let S := (Ioc 0 D).filter Odd
  have hs : (S.card:ℝ) ≤ D := by exact_mod_cast (show S.card ≤ D by
    simpa using card_filter_le (Ioc 0 D) Odd)
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ S,(144 * (X:ℝ)^(1/4:ℝ) * (d:ℝ)⁻¹ + 24 * (1 + Real.log X)) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Ioc.mp (mem_filter.mp hd).1
      have hdn := (Nat.pow_le_pow_left hd2 2).trans hDX
      have h1 := squareError hX hd1 hdn (H d)
      have h2 := ps_average hX hd1 (hH d hd)
      have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
      rw [show SC.series 1 / 4 * mass * Real.sqrt X * ((moebius d:ℝ) / d * SJ.A d) =
        (moebius d:ℝ) * (SC.series 1 / 2 * (SJ.A d * mass * Real.sqrt X / (2*d))) by ring,
        ← mul_sub,abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
      rw [← div_eq_mul_inv]
      refine (abs_sub_le _ (SC.series 1 / 2 *
        ∑ e ∈ (Ioc 0 (H d)).filter Odd,SJ.rho (d*e)*PS ((d:ℝ)*e/Real.sqrt X)) _).trans
        (add_le_add h1 ?_)
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h2
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity :
        0 ≤ 144 * (X:ℝ)^(1/4:ℝ))) (mul_le_mul_of_nonneg_right hs (by positivity :
        0 ≤ 24 * (1 + Real.log X)))).trans_eq (by unfold squareErrorTerm; ring)
theorem squareError_limit :
    Tendsto (fun T:ℕ => squareErrorTerm (T^192) (T^57) / (T:ℝ)^96) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds largeD_power_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with T hT
    have hl := Real.log_nonneg (show (1:ℝ) ≤ ↑(T^192:ℕ) by exact_mod_cast one_le_pow₀ hT)
    unfold squareErrorTerm
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with T hT
    have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
    have hl := Real.log_nonneg ht
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold squareErrorTerm
    rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      show ((192:ℕ):ℝ)*(1/4) = ((48:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.log_pow]
    push_cast
    have hp1 := pow_le_pow_right₀ ht (by decide : 48 ≤ 95)
    have hp2 := pow_le_pow_right₀ ht (by decide : 57 ≤ 95)
    refine (mul_le_mul (show 144 * (T:ℝ)^48 + 24 * (T:ℝ)^57 ≤ 168 * (T:ℝ)^95 by linarith)
      (show 1 + 192 * Real.log T ≤ 192 * (1 + Real.log T) by linarith)
      (by positivity) (by positivity)).trans ?_
    linarith only [show 0 ≤ (1+Real.log T)*(T:ℝ)^95 by positivity]
end
end AM
namespace AM
open Filter Finset ArithmeticFunction
open scoped Topology
noncomputable section
def predX (X D:ℕ):ℝ :=
  (∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ)/(d:ℝ)^2 * (∑' h,expectedTerm X d h)) -
  SC.series 1/4 * mass * Real.sqrt X * ∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ)/d * SJ.A d
theorem predX_eq (X D:ℕ) :
    predX X D = SC.series 1/4 * mass * Real.sqrt X *
      ∑ n ∈ range ((D+1)/2),SJ.term n := by
  unfold predX
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  symm
  refine sum_bij (fun n _ => 2*n+1) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by rw [mem_range] at hn; omega),⟨n,rfl⟩⟩
  · intro i _ j _ h
    omega
  · intro d hd
    obtain ⟨h,n,rfl⟩ := mem_filter.mp hd
    exact ⟨n,mem_range.mpr (by rw [mem_Ioc] at h; omega),rfl⟩
  · intro n _
    rw [expected_tsum X (by omega : 0 < 2*n+1),SJ.term,SJ.wt,SJ.bracket]
    ring
theorem root_192 (T:ℕ) : Real.sqrt (↑(T^192:ℕ):ℝ) = (T:ℝ)^96 := by
  rw [Nat.cast_pow,show (192:ℕ) = 96*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
theorem predX_limit :
    Tendsto (fun T:ℕ => predX (T^192) (T^57) / (T:ℝ)^96)
      atTop (𝓝 (SC.series 1/4 * mass * SJ.Z)) := by
  have hd := SJ.outer_from_E KJ.kernel_bound
    (SJ.largeE KJ.kernel_bound (KJ.unit_mass KJ.fresnel) KJ.variation)
  have hs : HasSum SJ.term SJ.Z := (SJ.outer_tail hd).1.hasSum
  have ht : Tendsto (fun T:ℕ => (T^57+1)/2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with T hT
    have hp := Nat.le_self_pow (by decide : 57 ≠ 0) T
    omega
  refine ((hs.tendsto_sum_nat.comp ht).const_mul (SC.series 1/4 * mass)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  dsimp only [Function.comp]
  rw [predX_eq,root_192,mul_right_comm _ ((T:ℝ)^96),mul_div_cancel_right₀ _ (by positivity)]
theorem finish (hm : Tendsto (fun T:ℕ => mean (T^192) / (T:ℝ)^96)
    atTop (𝓝 (SC.series 1/4 * mass * SJ.Z))) :
    ¬ (type_of% @OMA.S_mo_438479.main) := by
  have hz : SJ.Z < 0 := by
    by_contra! h
    exact NC.negative.not_ge (show 0 ≤ SJ.K by unfold SJ.K; positivity)
  let c := SC.series 1/4 * mass * SJ.Z
  have hc : c < 0 := mul_neg_of_pos_of_neg (mul_pos (div_pos SC.series_pos (by norm_num)) mass_pos) hz
  apply DJ.from_cubic (δ := -(c/2)) (by linarith)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨T,h,hn,ht⟩ := ((hm.eventually (gt_mem_nhds (show c < c/2 by linarith))).and
    ((eventually_ge_atTop N).and (eventually_gt_atTop (0:ℕ)))).exists
  refine ⟨T^192,hn.trans (Nat.le_self_pow (by decide) _),?_⟩
  rw [neg_neg,root_192]
  change mean (T^192) / (T:ℝ)^96 < c / 2 at h
  rw [div_lt_iff₀ (by positivity),mean,div_lt_iff₀ (by positivity),mul_comm (c/2 * _)] at h
  exact h.le
end
end AM
namespace AM
open Filter MeasureTheory
open scoped Topology
noncomputable section
def osc (r:ℕ) (z v:ℝ) :=
  if r = 1 then Real.cos (2*Real.pi*z*v) else Real.sin (2*Real.pi*z*v)
def oscP (r:ℕ) (z v:ℝ) :=
  if r = 1 then Real.sin (2*Real.pi*z*v)/(2*Real.pi*z)
  else -Real.cos (2*Real.pi*z*v)/(2*Real.pi*z)
def oscQ (r:ℕ) (z v:ℝ) := -osc r z v / (2*Real.pi*z)^2
def baseF (r:ℕ) (z:ℝ) :=
  limUnder atTop (fun R:ℝ => ∫ v in (1:ℝ)..R,osc r z v / v)
lemma osc_cont (r:ℕ) (z:ℝ) : Continuous (osc r z) := by
  unfold osc
  by_cases h : r = 1 <;> simp only [h,if_true,if_false] <;> fun_prop
lemma oscP_cont (r:ℕ) (z:ℝ) : Continuous (oscP r z) := by
  unfold oscP
  by_cases h : r = 1 <;> simp only [h,if_true,if_false] <;> fun_prop
lemma oscQ_cont (r:ℕ) (z:ℝ) : Continuous (oscQ r z) :=
  (osc_cont r z).neg.div_const _
lemma osc_abs (r:ℕ) (z v:ℝ) : |osc r z v| ≤ 1 := by
  unfold osc
  split
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _
lemma osc_freq_ge {z:ℝ} (hz : 0 < z) : z ≤ 2*Real.pi*z := by
  exact le_mul_of_one_le_left hz.le (by linarith [Real.pi_gt_d2])
lemma oscP_abs (r:ℕ) {z:ℝ} (hz : 0 < z) (v:ℝ) : |oscP r z v| ≤ 1/z := by
  unfold oscP
  split
  · rw [abs_div,abs_of_pos (show 0 < 2*Real.pi*z by positivity)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
      (one_div_le_one_div_of_le hz (osc_freq_ge hz))
  · rw [abs_div,abs_neg,abs_of_pos (show 0 < 2*Real.pi*z by positivity)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)).trans
      (one_div_le_one_div_of_le hz (osc_freq_ge hz))
lemma oscQ_abs (r:ℕ) {z:ℝ} (hz : 0 < z) (v:ℝ) : |oscQ r z v| ≤ 1/z^2 := by
  rw [oscQ,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (2*Real.pi*z))]
  exact (div_le_div_of_nonneg_right (osc_abs _ _ _) (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hz.le (osc_freq_ge hz) _))
lemma oscP_deriv (r:ℕ) {z:ℝ} (hz : 0 < z) (v:ℝ) :
    HasDerivAt (oscP r z) (osc r z v) v := by
  unfold oscP
  have h := hasDerivAt_const_mul (x := v) (2*Real.pi*z)
  by_cases hr : r = 1
  · simp only [osc,hr,if_true]
    exact (h.sin.div_const (2*Real.pi*z)).congr_deriv (by field_simp)
  · simp only [osc,hr,if_false]
    exact (h.cos.neg.div_const (2*Real.pi*z)).congr_deriv (by field_simp)
lemma oscQ_deriv (r:ℕ) {z:ℝ} (hz : 0 < z) (v:ℝ) :
    HasDerivAt (oscQ r z) (oscP r z v) v := by
  unfold oscQ osc
  have h := hasDerivAt_const_mul (x := v) (2*Real.pi*z)
  by_cases hr : r = 1
  · simp only [oscP,hr,if_true]
    exact (h.cos.neg.div_const ((2*Real.pi*z)^2)).congr_deriv (by field_simp)
  · simp only [oscP,hr,if_false]
    exact (h.sin.neg.div_const ((2*Real.pi*z)^2)).congr_deriv (by field_simp)
end
end AM
namespace AM
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
def p (u:ℝ) := 6 * clip u * (1-clip u)
def profile (t v:ℝ) := if 1 ≤ v then (g (t^2*v) - g (t^2))/v else 0
def trunc (r:ℕ) (z t R:ℝ) :=
  ∫ v in (1:ℝ)..R,(g (t^2*v) - g (t^2)) * osc r z v / v
def mode (r:ℕ) (z t:ℝ) := limUnder atTop (trunc r z t)
lemma p_low {u:ℝ} (hu : u ≤ 1) : p u = 0 := by
  simp [p,clip,max_eq_left (sub_nonpos.mpr hu)]
lemma p_high {u:ℝ} (hu : 2 ≤ u) : p u = 0 := by
  have h : 1 ≤ max 0 (u-1) := le_max_of_le_right (by linarith)
  norm_num [p,clip,min_eq_left h]
lemma p_mid {u:ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) : p u = 6*(u-1)*(2-u) := by
  rw [p,clip,max_eq_right (by linarith),min_eq_right (by linarith)]
  ring
lemma p_cont : Continuous p := by unfold p clip; fun_prop
lemma p_abs (u:ℝ) : |p u| ≤ 2 := by
  have h : 0 ≤ clip u := le_min zero_le_one (le_max_left _ _)
  have h' : clip u ≤ 1 := min_le_left _ _
  rw [p,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h'))]
  nlinarith [sq_nonneg (2*clip u-1)]
theorem profile_cont (t:ℝ) : Continuous (profile t) := by
  have hg := g_cont
  have hc : Continuous (fun v => (g (t^2*v) - g (t^2)) / max 1 v) := by
    apply Continuous.div
    · exact (hg.comp (continuous_const.mul continuous_id)).sub continuous_const
    · fun_prop
    · intro v; exact (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have h := hc.if_le continuous_const continuous_const continuous_id
    (show ∀ v:ℝ,1 = v → (g (t^2*v)-g (t^2)) / max 1 v = 0 from by
      intro v hv; rw [← hv]; simp)
  refine Continuous.congr h ?_
  intro v
  by_cases hv : 1 ≤ v <;> simp [profile,hv]
end
end AM
namespace AM
noncomputable section
def fourRow (n d:ℕ) (t:ℝ) :=
  1/((d:ℝ)^2 * Real.sqrt n) * ∑' k:ℕ,(-1:ℝ)^(k+1) *
    (jacobiSym (2*(↑k+1)) n:ℝ) * mode (n%4) (((k:ℝ)+1)/(2*(d:ℝ)^2)) t
open Filter
lemma row_MS_summable {d:ℕ} (hd : 0 < d) :
    Summable fun k:ℕ => MS (((k:ℝ)+1)/(2*(d:ℝ)^2)) := by
  have h : Summable fun k:ℕ => MS ((k:ℝ)/(2*(d:ℝ)^2)) := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left ((2*(d:ℝ)^2)^2))
    filter_upwards [eventually_gt_atTop (2*d^2)] with k hk
    have hz : 1 < (k:ℝ)/(2*(d:ℝ)^2) := (one_lt_div (by positivity)).mpr
      (by exact_mod_cast hk)
    rw [MS,if_neg hz.not_ge,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_pow,one_div_div]
    exact le_of_eq (by ring)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h
lemma row_term_bound (n k:ℕ) {x c:ℝ} (hx : |x| ≤ c) :
    ‖(-1:ℝ)^(k+1) * (jacobiSym (2*(↑k+1)) n:ℝ) * x‖ ≤ c := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (CJ.jacobi_abs _ _)).trans hx
theorem row_summable (n:ℕ) {d:ℕ} (hd : 0 < d) (t:ℝ)
    (hm : ∀ z:ℝ,0 < z → |mode (n%4) z t| ≤ 2000*MS z) :
    Summable fun k:ℕ => (-1:ℝ)^(k+1) * (jacobiSym (2*(↑k+1)) n:ℝ) *
      mode (n%4) (((k:ℝ)+1)/(2*(d:ℝ)^2)) t := by
  apply Summable.of_norm_bounded ((row_MS_summable hd).mul_left 2000)
  exact fun k => row_term_bound n k (hm _ (by positivity))
end
end AM
namespace AM
open Filter Set MeasureTheory
theorem p_primitive (x:ℝ) : (∫ u in (1:ℝ)..x,p u) = g x := by
  have h (y:ℝ) (ha : 1 ≤ y) (hb : y ≤ 2) :
      (∫ u in (1:ℝ)..y,p u) = g y := by
    let f := fun u:ℝ => (u-1)^2 * (3-2*(u-1))
    have hd : ∀ u ∈ uIcc 1 y,HasDerivAt f (p u) u := by
      intro u hu
      rw [uIcc_of_le ha] at hu
      have d := (hasDerivAt_id' u).sub_const 1
      rw [p_mid hu.1 (hu.2.trans hb)]
      exact ((d.pow 2).mul ((d.const_mul 2).const_sub 3)).congr_deriv (by simp only [Pi.pow_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (p_cont.intervalIntegrable _ _),
      g_mid ha hb]
    simp [f]
  rcases le_total x 1 with hx|hx
  · rw [low hx,intervalIntegral.integral_symm]
    have e : (∫ u in x..1,p u) = (∫ _u in x..1,(0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hx] at hu
      exact p_low hu.2
    simp [e]
  rcases le_total x 2 with h'|h'
  · exact h x hx h'
  rw [← intervalIntegral.integral_add_adjacent_intervals (p_cont.intervalIntegrable 1 2)
    (p_cont.intervalIntegrable 2 x),h 2 (by norm_num) le_rfl,high le_rfl,high h']
  have e : (∫ u in (2:ℝ)..x,p u) = (∫ _u in (2:ℝ)..x,(0:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le h'] at hu
    exact p_high hu.1
  simp [e]
theorem g_deriv (x:ℝ) : HasDerivAt g (p x) x := by
  have h := (p_cont.integral_hasStrictDerivAt 1 x).hasDerivAt
  rw [show (fun t => ∫ u in (1:ℝ)..t,p u) = g by exact funext p_primitive] at h
  exact h
end AM
namespace AM
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
lemma osc_integrable {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) {f:ℝ → ℝ}
    (hf : Continuous f) (k:ℕ) : IntervalIntegrable (fun x => f x / x^k) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.continuousOn.div (continuousOn_id.pow k)
    (fun _ hx => pow_ne_zero _ (ha.trans_le hx.1).ne')
lemma osc_parts {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) {f P:ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ v,HasDerivAt P (f v) v) (k:ℕ) :
    (∫ v in a..b,f v / v^(k+1)) =
    P b / b^(k+1) - P a / a^(k+1) +
      (∫ v in a..b,((k:ℝ)+1)*P v / v^(k+2)) := by
  have hp' : Continuous P := continuous_iff_continuousAt.mpr fun v => (hp v).continuousAt
  rw [← sub_eq_iff_eq_add,← intervalIntegral.integral_sub (osc_integrable ha hab hf _)
    (osc_integrable ha hab (f := fun v => ((k:ℝ)+1)*P v) (continuous_const.mul hp') (k+2))]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => P v / v^(k+1)) ?_
    ((osc_integrable ha hab hf (k+1)).sub
      (osc_integrable ha hab (f := fun v => ((k:ℝ)+1)*P v) (continuous_const.mul hp') (k+2)))
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx0 : 0 < x := ha.trans_le hx.1
  refine ((hp x).fun_div ((hasDerivAt_id' x).fun_pow (k+1)) (by positivity)).congr_deriv ?_
  simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
  field_simp
lemma osc_correction_bound {a b C:ℝ} (ha : 0 < a) (hab : a ≤ b)
    {P:ℝ → ℝ} (hp : Continuous P) (hb : ∀ v,|P v| ≤ C) (k:ℕ) :
    |∫ v in a..b,((k:ℝ)+1)*P v / v^(k+2)| ≤ C / a^(k+1) - C / b^(k+1) := by
  have hc := osc_parts ha hab (f := fun _ => (0:ℝ)) (P := fun _ => C)
    continuous_const (fun v => hasDerivAt_const v C) k
  simp only [zero_div,intervalIntegral.integral_zero] at hc
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab
    (osc_integrable ha hab (f := fun v => ((k:ℝ)+1)*P v) (continuous_const.mul hp) (k+2)).abs
    (osc_integrable ha hab (f := fun _ => ((k:ℝ)+1)*C) continuous_const (k+2)) ?_).trans_eq
      (by linarith)
  intro v hv
  have hv0 := ha.trans_le hv.1
  simp only [abs_div,abs_mul,abs_of_pos (show 0 < (k:ℝ)+1 by positivity),
    abs_of_pos (show 0 < v^(k+2) by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb _) (by positivity)) (by positivity)
lemma osc_parts_bound {a b C:ℝ} (ha : 0 < a) (hab : a ≤ b) {f P:ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ v,HasDerivAt P (f v) v) (hb : ∀ v,|P v| ≤ C) (k:ℕ) :
    |∫ v in a..b,f v / v^(k+1)| ≤ 2*C / a^(k+1) := by
  have hp' : Continuous P := continuous_iff_continuousAt.mpr fun v => (hp v).continuousAt
  have h (x:ℝ) (hx : 0 < x) : |P x / x^(k+1)| ≤ C / x^(k+1) := by
    rw [abs_div,abs_of_pos (pow_pos hx _)]
    exact div_le_div_of_nonneg_right (hb x) (by positivity)
  rw [osc_parts ha hab hf hp k]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (h b (ha.trans_le hab)) (h a ha)))
    (osc_correction_bound ha hab hp' hb k)).trans_eq (by ring))
lemma osc_tail (r:ℕ) {z a b:ℝ} (hz : 0 < z) (ha : 0 < a) (hab : a ≤ b) :
    |∫ v in a..b,osc r z v / v| ≤ 2 / z / a := by
  simpa only [Nat.zero_add,pow_one,mul_one_div] using
    osc_parts_bound ha hab (osc_cont r z) (oscP_deriv r hz) (oscP_abs r hz) 0
lemma osc_int (r:ℕ) (z:ℝ) {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun v => osc r z v / v) volume a b := by
  simpa only [pow_one] using osc_integrable ha hab (osc_cont r z) 1
theorem baseF_lim (r:ℕ) {z:ℝ} (hz : 0 < z) :
    Tendsto (fun R:ℝ => ∫ v in (1:ℝ)..R,osc r z v / v) atTop (𝓝 (baseF r z)) := by
  let F := fun R:ℝ => ∫ v in (1:ℝ)..R,osc r z v / v
  have h : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have ht : Tendsto (fun R:ℝ => 2/z/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
      (ht.eventually (gt_mem_nhds hε)))
    have hd (a b:ℝ) (ha : R ≤ a) (hab : a ≤ b) : dist (F b) (F a) < ε := by
      obtain ⟨ha1,haε⟩ := hR a ha
      rw [Real.dist_eq,show F b - F a = ∫ v in a..b,osc r z v / v from
        intervalIntegral.integral_interval_sub_left (osc_int r z zero_lt_one (ha1.trans hab))
          (osc_int r z zero_lt_one ha1)]
      exact (osc_tail r hz (zero_lt_one.trans_le ha1) hab).trans_lt haε
    refine ⟨R,fun a ha b hb => ?_⟩
    rcases le_total a b with hab|hab
    · rw [dist_comm]
      exact hd a b ha hab
    · exact hd b a hb hab
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete h
  exact (show baseF r z = L from hL.limUnder_eq).symm ▸ hL
theorem baseF_abs (r:ℕ) {z:ℝ} (hz : 0 < z) : |baseF r z| ≤ 2/z := by
  refine le_of_tendsto (baseF_lim r hz).abs ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  simpa only [div_one] using osc_tail r hz zero_lt_one hR
theorem baseF_abs_sqrt (r:ℕ) {z:ℝ} (hz : 0 < z) : |baseF r z| ≤ 3 / Real.sqrt z := by
  have hs := Real.sqrt_pos.mpr hz
  rcases le_total 1 z with h|h
  · refine (baseF_abs r hz).trans ?_
    have hsz : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨hz.le,by nlinarith⟩
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hs hsz).trans
      (div_le_div_of_nonneg_right (by norm_num) hs.le)
  let a := 1 / Real.sqrt z
  have ha : 1 ≤ a := (one_le_div hs).mpr (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using h⟩)
  have hap := zero_lt_one.trans_le ha
  have hh : |∫ v in (1:ℝ)..a,osc r z v / v| ≤ a - 1 := by
    refine (intervalIntegral.abs_integral_le_integral_abs ha).trans ?_
    refine (intervalIntegral.integral_mono_on ha (osc_int r z zero_lt_one ha).abs
      (intervalIntegrable_const (c := (1:ℝ))) ?_).trans_eq (by simp)
    intro v hv
    have hv0 := zero_lt_one.trans_le hv.1
    rw [abs_div,abs_of_pos hv0,div_le_one hv0]
    exact (osc_abs _ _ _).trans hv.1
  refine le_of_tendsto (baseF_lim r hz).abs ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  rw [← intervalIntegral.integral_add_adjacent_intervals (osc_int r z zero_lt_one ha)
    (osc_int r z hap hR)]
  refine (abs_add_le _ _).trans ((add_le_add hh (osc_tail r hz hap hR)).trans ?_)
  have he : 2 / z / a = 2 / Real.sqrt z := by
    unfold a
    field_simp
    exact Real.sq_sqrt hz.le
  rw [he]
  unfold a
  rw [show 1 / Real.sqrt z - 1 + 2 / Real.sqrt z = 3 / Real.sqrt z - 1 by ring]
  exact sub_le_self _ zero_le_one
lemma oscP_integral_lim (r:ℕ) {z:ℝ} (hz : 0 < z) :
    Tendsto (fun R:ℝ => ∫ v in (1:ℝ)..R,oscP r z v / v^2) atTop
      (𝓝 (baseF r z + oscP r z 1)) := by
  have h0 : Tendsto (fun R:ℝ => oscP r z R / R) atTop (𝓝 0) := by
    have ht : Tendsto (fun R:ℝ => 1/z/|R|) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop
    apply squeeze_zero_norm _ ht
    intro R
    rw [Real.norm_eq_abs,abs_div]
    exact div_le_div_of_nonneg_right (oscP_abs _ hz _) (abs_nonneg _)
  have h := ((baseF_lim r hz).sub h0).add_const (oscP r z 1)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have he := osc_parts zero_lt_one hR (osc_cont r z) (oscP_deriv r hz) 0
  norm_num at he
  rw [he]
  ring
theorem baseF_plus_abs (r:ℕ) {z:ℝ} (hz : 0 < z) :
    |baseF r z + oscP r z 1| ≤ 1/z := by
  refine le_of_tendsto (oscP_integral_lim r hz).abs ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have h := osc_correction_bound zero_lt_one hR (oscP_cont r z) (oscP_abs r hz) 0
  norm_num at h
  rw [one_div]
  exact h.trans (sub_le_self _ (show 0 ≤ z⁻¹ / R by positivity))
theorem baseF_plus_abs_sq (r:ℕ) {z:ℝ} (hz : 0 < z) :
    |baseF r z + oscP r z 1| ≤ 2/z^2 := by
  refine le_of_tendsto (oscP_integral_lim r hz).abs ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  simpa only [one_pow,div_one,mul_one_div] using
    osc_parts_bound zero_lt_one hR (oscP_cont r z) (oscQ_deriv r hz) (oscQ_abs r hz) 1
end
end AM
namespace AM
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
lemma trunc_int (r:ℕ) (z t:ℝ) {a b:ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun v => (g (t^2*v) - g (t^2)) * osc r z v / v) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hc : Continuous (fun v => (g (t^2*v) - g (t^2)) * osc r z v) :=
    ((g_cont.comp (continuous_const.mul continuous_id)).sub continuous_const).mul (osc_cont _ _)
  exact hc.continuousOn.div continuousOn_id
    (fun _ hv => (zero_lt_one.trans_le (ha.trans hv.1)).ne')
lemma trunc_cont (r:ℕ) (z:ℝ) {R:ℝ} (hR : 1 ≤ R) :
    Continuous (fun t => trunc r z t R) := by
  let f := fun t v:ℝ => (g (t^2*v) - g (t^2)) * osc r z v / max 1 v
  have hc : Continuous (Function.uncurry f) := by
    have hg := g_cont
    have ho := osc_cont r z
    unfold Function.uncurry f
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro v; exact (zero_lt_one.trans_le (le_max_left _ _)).ne'
  refine Continuous.congr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hc 1 R) ?_
  intro t
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hR] at hv
  exact congrArg ((g (t^2*v) - g (t^2)) * osc r z v / ·) (max_eq_right hv.1)
lemma trunc_zero (r:ℕ) (z R:ℝ) : trunc r z 0 R = 0 := by simp [trunc]
theorem mode_zero (r:ℕ) (z:ℝ) : mode r z 0 = 0 := by
  have h : Tendsto (trunc r z 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (trunc_zero _ _ _).symm)
  exact h.limUnder_eq
theorem mode_right (r:ℕ) (z:ℝ) {t:ℝ} (ht : 2 ≤ t^2) : mode r z t = 0 := by
  have h : Tendsto (trunc r z t) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    symm
    calc
      _ = ∫ _v in (1:ℝ)..R,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hR] at hv
        have htv := ht.trans (le_mul_of_one_le_right (sq_nonneg _) hv.1)
        simp [high ht,high htv]
      _ = _ := by simp
  exact h.limUnder_eq
lemma trunc_split (r:ℕ) (z:ℝ) {t a R:ℝ} (ha : 1 ≤ a) (ha' : 2 ≤ t^2*a)
    (hR : a ≤ R) : trunc r z t R = trunc r z t a +
      (1-g (t^2)) * (∫ v in a..R,osc r z v / v) := by
  unfold trunc
  rw [← intervalIntegral.integral_add_adjacent_intervals (trunc_int r z t le_rfl ha)
    (trunc_int r z t ha hR),← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hR] at hv
  have htv := ha'.trans (mul_le_mul_of_nonneg_left hv.1 (sq_nonneg _))
  simp only [high htv,mul_div_assoc]
theorem trunc_limit (r:ℕ) {z:ℝ} (hz : 0 < z) (t:ℝ) :
    Tendsto (trunc r z t) atTop (𝓝 (mode r z t)) := by
  by_cases ht : t = 0
  · subst t
    rw [mode_zero]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (trunc_zero _ _ _).symm)
  let a := max 1 (2/t^2)
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 2 ≤ t^2*a := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mp (le_max_right _ _)
  let I := ∫ v in (1:ℝ)..a,osc r z v / v
  have h : Tendsto (trunc r z t) atTop
      (𝓝 (trunc r z t a + (1-g (t^2)) * (baseF r z - I))) := by
    refine ((((baseF_lim r hz).sub_const I).const_mul (1-g (t^2))).const_add _).congr' ?_
    filter_upwards [eventually_ge_atTop a] with R hR
    unfold I
    rw [intervalIntegral.integral_interval_sub_left (osc_int r z zero_lt_one (ha.trans hR))
      (osc_int r z zero_lt_one ha)]
    exact (trunc_split r z ha ha' hR).symm
  rw [mode,h.limUnder_eq]
  exact h
lemma trunc_head_abs (r:ℕ) (z t:ℝ) {R:ℝ} (hR : 1 ≤ R) :
    |trunc r z t R| ≤ (R-1) * t^2 := by
  unfold trunc
  refine (intervalIntegral.abs_integral_le_integral_abs hR).trans ?_
  refine (intervalIntegral.integral_mono_on hR (trunc_int r z t le_rfl hR).abs
    (intervalIntegrable_const (c := t^2)) ?_).trans_eq (by simp)
  intro v hv
  have hv0 := zero_lt_one.trans_le hv.1
  have hnon := sub_nonneg.mpr (g_mono (le_mul_of_one_le_right (sq_nonneg t) hv.1))
  rw [abs_div,abs_mul,abs_of_nonneg hnon,abs_of_pos hv0,div_le_iff₀ hv0]
  refine (mul_le_of_le_one_right hnon (osc_abs _ _ _)).trans ?_
  refine (sub_le_self _ (g_pos _)).trans ?_
  rcases le_total (t^2*v) 1 with ht|ht
  · rw [low ht]; positivity
  · exact (g_le _).trans ht
lemma trunc_abs (r:ℕ) {z:ℝ} (hz : 0 < z) (t:ℝ) {R:ℝ} (hR : 1 ≤ R) :
    |trunc r z t R| ≤ 2 + 2 / z := by
  by_cases ht : t = 0
  · rw [ht,trunc_zero,abs_zero]; positivity
  let a := max 1 (2/t^2)
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 2 ≤ t^2*a := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mp (le_max_right _ _)
  have ha2 : (a-1) * t^2 ≤ 2 := by
    have hh : a ≤ 2/t^2 + 1 := max_le (by linarith [show 0 ≤ 2/t^2 by positivity])
      (by linarith)
    exact (le_div_iff₀ (sq_pos_of_ne_zero ht)).mp (by linarith)
  rcases le_total R a with h|h
  · refine (trunc_head_abs r z t hR).trans ?_
    exact ((mul_le_mul_of_nonneg_right (sub_le_sub h (le_refl 1)) (sq_nonneg _)).trans
      ha2).trans (le_add_of_nonneg_right (by positivity))
  rw [trunc_split r z ha ha' h]
  refine (abs_add_le _ _).trans (add_le_add ((trunc_head_abs r z t ha).trans ha2) ?_)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (g_le _))]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (g_pos _))).trans ?_
  exact (osc_tail r hz (zero_lt_one.trans_le ha) h).trans
    (div_le_self (by positivity) ha)
theorem mode_integral_lim (r:ℕ) {z:ℝ} (hz : 0 < z) :
    Tendsto (fun R => ∫ t in (0:ℝ)..2,trunc r z t R) atTop
      (𝓝 (∫ t in (0:ℝ)..2,mode r z t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun R t => trunc r z t R) (fun _ => 2 + 2/z) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact (trunc_cont r z hR).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    refine Eventually.of_forall fun t _ => ?_
    rw [Real.norm_eq_abs]
    exact trunc_abs r hz t hR
  · exact Eventually.of_forall fun t _ => trunc_limit r hz t
theorem trunc_dual (y t:ℝ) {R:ℝ} (hR : 1 ≤ R) :
    trunc 1 (y^2) t R + trunc 3 (y^2) t R = dual y R t := by
  unfold trunc dual
  rw [← intervalIntegral.integral_add (trunc_int 1 (y^2) t le_rfl hR)
    (trunc_int 3 (y^2) t le_rfl hR)]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hR] at hv
  simp only [q,mul_pow,Real.sq_sqrt (zero_le_one.trans hv.1),KJ.f,osc,
    if_true,show ¬ (3:ℕ) = 1 from by decide,if_false]
  ring
theorem mode_integral {y:ℝ} (hy : 0 < y) :
    (∫ t in (0:ℝ)..2,mode 1 (y^2) t) + (∫ t in (0:ℝ)..2,mode 3 (y^2) t) =
      mass * (SJ.J y / 2) := by
  have hy' := sq_pos_of_pos hy
  refine tendsto_nhds_unique
    ((mode_integral_lim 1 hy').add (mode_integral_lim 3 hy')) ((dual_limit hy).congr' ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  rw [← intervalIntegral.integral_add ((trunc_cont 1 (y^2) hR).intervalIntegrable _ _)
    ((trunc_cont 3 (y^2) hR).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr (fun t _ => (trunc_dual y t hR).symm)
end
end AM
namespace AM
open MeasureTheory Set
noncomputable section
def pulse (r:ℕ) (z t R:ℝ) := ∫ v in (1:ℝ)..R,p (t^2*v) * osc r z v
lemma pulse_bound {a b C:ℝ} (hab : a ≤ b) (f:ℝ → ℝ)
    (h : ∀ x ∈ Icc a b,|f x| ≤ C) :
    |∫ x in a..b,f x| ≤ C * (b-a) := by
  rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  apply h
  rw [← uIcc_of_le hab]
  exact uIoc_subset_uIcc hx
lemma pulse_ibp {a b:ℝ} {u u' v v':ℝ → ℝ}
    (hu : ∀ x,HasDerivAt u (u' x) x) (hv : ∀ x,HasDerivAt v (v' x) x)
    (hu' : Continuous u') (hv' : Continuous v') :
    (∫ x in a..b,u x * v' x) =
      u b * v b - u a * v a - ∫ x in a..b,u' x * v x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x _ => (hu x).continuousAt.continuousWithinAt)
    (fun x _ => (hv x).continuousAt.continuousWithinAt)
    (fun x _ => hu x) (fun x _ => hv x)
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
lemma pulse_local (r:ℕ) {z s a b:ℝ} (hz : 0 < z) (hs : 0 < s) (hs' : s ≤ 2)
    (hab : a ≤ b) (hsa : 1 ≤ s*a) (hsb : s*b = 2) :
    let J := ∫ x in a..b,p (s*x) * osc r z x
    |J| ≤ 4/s ∧ |J + p (s*a) * oscP r z a| ≤ 20/z ∧
      |J + p (s*a) * oscP r z a| ≤ 200/z^2 := by
  dsimp only
  let u := fun x:ℝ => 6*(s*x-1)*(2-s*x)
  let v := fun x:ℝ => 6*s*(3-2*(s*x))
  let w := fun _:ℝ => -12*s^2
  have hu (x:ℝ) : HasDerivAt u (v x) x := by
    have h := hasDerivAt_const_mul (x := x) s
    exact (((h.sub_const 1).const_mul 6).mul (h.const_sub 2)).congr_deriv
      (by unfold v; ring)
  have hv (x:ℝ) : HasDerivAt v (w x) x := by
    have h := hasDerivAt_const_mul (x := x) s
    exact (((h.const_mul 2).const_sub 3).const_mul (6*s)).congr_deriv
      (by unfold w; ring)
  have hmid (x:ℝ) (hx : x ∈ Icc a b) : 1 ≤ s*x ∧ s*x ≤ 2 :=
    ⟨hsa.trans (mul_le_mul_of_nonneg_left hx.1 hs.le),
      (mul_le_mul_of_nonneg_left hx.2 hs.le).trans_eq hsb⟩
  have hp (x:ℝ) (hx : x ∈ Icc a b) : p (s*x) = u x :=
    p_mid (hmid x hx).1 (hmid x hx).2
  have hvb (x:ℝ) (hx : x ∈ Icc a b) : |v x| ≤ 6*s := by
    obtain ⟨h1,h2⟩ := hmid x hx
    unfold v
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*s)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hlen : s*(b-a) ≤ 2 := by rw [mul_sub,hsb]; linarith
  have ha' : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb' : b ∈ Icc a b := ⟨hab,le_rfl⟩
  constructor
  · refine (pulse_bound hab _ (C := 2) (fun x _ => ?_)).trans ?_
    · rw [abs_mul]
      exact (mul_le_mul (p_abs _) (osc_abs _ _ _) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one _)
    · rw [le_div_iff₀ hs]
      linarith
  have hfirst : (∫ x in a..b,p (s*x) * osc r z x) + p (s*a) * oscP r z a =
      -(∫ x in a..b,v x * oscP r z x) := by
    have hi : (∫ x in a..b,p (s*x) * osc r z x) = ∫ x in a..b,u x * osc r z x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      dsimp only
      rw [hp x hx]
    rw [hi,pulse_ibp hu (oscP_deriv r hz) (by unfold v; fun_prop) (osc_cont r z),
      ← hp b hb',p_high hsb.ge,hp a ha']
    ring
  rw [hfirst,abs_neg]
  constructor
  · refine (pulse_bound hab _ (C := 6*s*(1/z)) (fun x hx => ?_)).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (hvb x hx) (oscP_abs r hz x) (abs_nonneg _) (by positivity)
    · field_simp
      linarith
  · have hq (x:ℝ) (hx : x ∈ Icc a b) : |v x * oscQ r z x| ≤ 6*s*(1/z^2) := by
      rw [abs_mul]
      exact mul_le_mul (hvb x hx) (oscQ_abs r hz x) (abs_nonneg _) (by positivity)
    have hw : |∫ x in a..b,w x * oscQ r z x| ≤ (12*s^2 * (1/z^2)) * (b-a) := by
      refine pulse_bound hab _ fun x _ => ?_
      rw [abs_mul,show w x = -(12*s^2) by unfold w; ring,abs_neg,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (oscQ_abs r hz _) (by positivity)
    rw [pulse_ibp hv (oscQ_deriv r hz) (by unfold w; fun_prop) (oscP_cont r z)]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (hq _ hb') (hq _ ha'))) hw).trans ?_)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlen hs.le]
lemma pulse_vanish {a b s:ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b,p (s*x) = 0) (r:ℕ) (z:ℝ) :
    (∫ x in a..b,p (s*x) * osc r z x) = 0 := by
  calc
    _ = ∫ _x in a..b,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      simp [h x hx]
    _ = 0 := by simp
lemma pulse_estimates (r:ℕ) {z t R:ℝ} (hz : 0 < z) (ht : 0 < t)
    (hR : 1 ≤ R) (hRt : 2 ≤ t^2*R) :
    |pulse r z t R| ≤ 4/t^2 ∧ |pulse r z t R + p (t^2) * oscP r z 1| ≤ 20/z ∧
    |pulse r z t R + p (t^2) * oscP r z 1| ≤ 200/z^2 := by
  have hs : 0 < t^2 := sq_pos_of_pos ht
  by_cases hhi : 2 ≤ t^2
  · have he : pulse r z t R = 0 := pulse_vanish hR
      (fun x hx => p_high (hhi.trans (le_mul_of_one_le_right hs.le hx.1))) r z
    rw [he,p_high hhi,zero_mul,zero_add,abs_zero]
    exact ⟨by positivity,by positivity,by positivity⟩
  let a := max 1 (1/t^2)
  let b := 2/t^2
  have h1a : 1 ≤ a := le_max_left _ _
  have hab : a ≤ b := max_le ((le_div_iff₀ hs).mpr (by linarith))
    (div_le_div_of_nonneg_right (by norm_num) hs.le)
  have hbR : b ≤ R := (div_le_iff₀ hs).mpr (by linarith)
  have hsa : 1 ≤ t^2*a := by
    rw [mul_comm,← div_le_iff₀ hs]
    exact le_max_right _ _
  have hsb : t^2*b = 2 := by unfold b; field_simp
  have hright : (∫ x in b..R,p (t^2*x)*osc r z x) = 0 :=
    pulse_vanish hbR (fun x hx => p_high (hsb.ge.trans
      (mul_le_mul_of_nonneg_left hx.1 hs.le))) r z
  have hleft : (∫ x in (1:ℝ)..a,p (t^2*x)*osc r z x) = 0 ∧
      p (t^2) * oscP r z 1 = p (t^2*a) * oscP r z a := by
    by_cases h : t^2 ≤ 1
    · have he : t^2 * a = 1 := by
        rw [show a = 1/t^2 from max_eq_right ((le_div_iff₀ hs).mpr (by linarith))]
        field_simp
      exact ⟨pulse_vanish h1a (fun x hx => p_low
        ((mul_le_mul_of_nonneg_left hx.2 hs.le).trans_eq he)) r z,
        by rw [p_low h,p_low he.le,zero_mul,zero_mul]⟩
    · have he : a = 1 := max_eq_left ((div_le_iff₀ hs).mpr (by linarith))
      simp [he]
  have hc : Continuous (fun x => p (t^2*x) * osc r z x) :=
    (p_cont.comp (continuous_const.mul continuous_id)).mul (osc_cont _ _)
  unfold pulse
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 1 a) (hc.intervalIntegrable a R),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b R),
    hleft.1,hright,zero_add,add_zero,hleft.2]
  exact pulse_local r hz hs (le_of_not_ge hhi) hab hsa hsb
theorem pulse_abs (r:ℕ) {z t R:ℝ} (hz : 0 < z) (ht : 0 < t)
    (hR : 1 ≤ R) (hRt : 2 ≤ t^2*R) :
    |pulse r z t R| ≤ 4/t^2 :=
  (pulse_estimates r hz ht hR hRt).1
theorem pulse_first (r:ℕ) {z t R:ℝ} (hz : 0 < z) (ht : 0 < t)
    (hR : 1 ≤ R) (hRt : 2 ≤ t^2*R) :
    |pulse r z t R + p (t^2) * oscP r z 1| ≤ 20/z :=
  (pulse_estimates r hz ht hR hRt).2.1
theorem pulse_second (r:ℕ) {z t R:ℝ} (hz : 0 < z) (ht : 0 < t)
    (hR : 1 ≤ R) (hRt : 2 ≤ t^2*R) :
    |pulse r z t R + p (t^2) * oscP r z 1| ≤ 200/z^2 :=
  (pulse_estimates r hz ht hR hRt).2.2
end
end AM
namespace AM
theorem pulse_bound_MS (r:ℕ) {z t R:ℝ} (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 2)
    (hR : 1 ≤ R) (hRt : 2 ≤ t^2*R) :
    |2*t * (pulse r z t R - p (t^2)*baseF r z)| ≤ 1000*MS z := by
  have he : |pulse r z t R - p (t^2)*baseF r z| ≤
      |pulse r z t R + p (t^2)*oscP r z 1| + 2*|baseF r z + oscP r z 1| := by
    rw [show pulse r z t R - p (t^2)*baseF r z =
        (pulse r z t R + p (t^2)*oscP r z 1) - p (t^2)*(baseF r z + oscP r z 1) by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (p_abs _) (abs_nonneg _)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*t)]
  unfold MS
  split
  · have hs := Real.sqrt_pos.mpr hz
    rcases le_total t (Real.sqrt z) with h|h
    · have hu := he.trans (add_le_add (pulse_first r hz ht hR hRt)
        (mul_le_mul_of_nonneg_left (baseF_plus_abs r hz) (by norm_num)))
      refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*t)).trans ?_
      field_simp
      nlinarith [Real.sq_sqrt hz.le,mul_le_mul_of_nonneg_right h hs.le]
    · have hu := (abs_sub (pulse r z t R) (p (t^2)*baseF r z)).trans
        (add_le_add (pulse_abs r hz ht hR hRt) (show |p (t^2)*baseF r z| ≤ 2*(3/Real.sqrt z) by
          rw [abs_mul]
          exact mul_le_mul (p_abs _) (baseF_abs_sqrt r hz) (abs_nonneg _) (by norm_num)))
      refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*t)).trans ?_
      field_simp
      nlinarith
  · have hu := he.trans (add_le_add (pulse_second r hz ht hR hRt)
      (mul_le_mul_of_nonneg_left (baseF_plus_abs_sq r hz) (by norm_num)))
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*t)).trans ?_
    field_simp
    linarith
end AM
namespace AM
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
lemma var_swap {s t R:ℝ} (hst : s ≤ t) (hR : 1 ≤ R) (f:ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s t ×ˢ Icc 1 R)) :
    (∫ u in s..t,∫ v in (1:ℝ)..R,f u v) =
      ∫ v in (1:ℝ)..R,∫ u in s..t,f u v := by
  simp only [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hR]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
lemma delta_g (s t v:ℝ) (hv : 0 < v) :
    (∫ u in s..t,2*u * (p (u^2*v) - p (u^2)/v)) =
      ((g (t^2*v)-g (t^2)) - (g (s^2*v)-g (s^2))) / v := by
  rw [sub_div]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u:ℝ => (g (u^2*v) - g (u^2))/v)
  · intro u _
    have h := (hasDerivAt_id' u).fun_pow 2
    have h1 := (g_deriv (u^2*v)).comp u (h.mul_const v)
    have h2 := (g_deriv (u^2)).comp u h
    exact ((h1.sub h2).div_const v).congr_deriv (by field_simp; ring)
  · have hp := p_cont
    apply Continuous.intervalIntegrable
    fun_prop
lemma trunc_diff (r:ℕ) (z:ℝ) {s t R:ℝ} (hst : s ≤ t) (hR : 1 ≤ R) :
    trunc r z t R - trunc r z s R =
    ∫ u in s..t,2*u * (pulse r z u R - p (u^2)*(∫ v in (1:ℝ)..R,osc r z v/v)) := by
  have ho := osc_cont r z
  have hp := p_cont
  have hg := g_cont
  have hn : ∀ x ∈ uIcc 1 R,(x:ℝ) ≠ 0 := fun x hx =>
    (zero_lt_one.trans_le (show x ∈ Icc 1 R by rwa [uIcc_of_le hR] at hx).1).ne'
  have hi (x:ℝ) : IntervalIntegrable
      (fun v => (g (x^2*v) - g (x^2)) * osc r z v / v) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := exact hn)
  let f (u v:ℝ) := 2*u * (p (u^2*v) - p (u^2)/v) * osc r z v
  calc
    _ = ∫ v in (1:ℝ)..R,∫ u in s..t,f u v := by
      unfold trunc
      rw [← intervalIntegral.integral_sub (hi t) (hi s)]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hR] at hv
      dsimp only [f]
      rw [intervalIntegral.integral_mul_const,delta_g s t v (zero_lt_one.trans_le hv.1)]
      ring
    _ = ∫ u in s..t,∫ v in (1:ℝ)..R,f u v := by
      symm
      apply var_swap hst hR
      have hx : ∀ x ∈ Icc s t ×ˢ Icc 1 R,x.2 ≠ 0 :=
        fun x hx => (zero_lt_one.trans_le hx.2.1).ne'
      unfold f
      fun_prop (disch := exact hx)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only [f,pulse]
      have ha : Continuous (fun v => p (u^2*v) * osc r z v) := by fun_prop
      have hb : ContinuousOn (fun v => p (u^2) * (osc r z v/v)) (uIcc 1 R) := by
        fun_prop (disch := exact hn)
      rw [← intervalIntegral.integral_const_mul (p (u^2)),
        ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) hb.intervalIntegrable,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      ring
theorem trunc_dilate (r:ℕ) {z t:ℝ} (ht : 0 < t) (hu : t ≤ 1)
    {R:ℝ} (hR : 1 ≤ R) :
    trunc r z t R = trunc r (z/t^2) 1 (t^2*R) := by
  have hsq : t^2 ≤ 1 := by nlinarith
  have hp : 0 < t^2 := by positivity
  have hg := g_cont
  have ho := osc_cont r (z/t^2)
  let f (v:ℝ) := (g v - g 1) * osc r (z/t^2) v / v
  have hh {x:ℝ} (hx : t^2 ≤ x) : IntervalIntegrable f volume (t^2) x := by
    have hn : ∀ v ∈ uIcc (t^2) x,v ≠ 0 := fun v hv =>
      (hp.trans_le (show v ∈ Icc (t^2) x by rwa [uIcc_of_le hx] at hv).1).ne'
    apply ContinuousOn.intervalIntegrable
    unfold f
    fun_prop (disch := exact hn)
  have he : (∫ v in (t^2)..1,f v) = 0 := by
    have h : (∫ v in (t^2)..1,f v) = ∫ _v in (t^2)..1,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hsq] at hv
      simp [f,low hv.2,low le_rfl]
    simp [h]
  have hc : (∫ v in (t^2)..t^2*R,f v) = ∫ v in (1:ℝ)..t^2*R,f v := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hh hsq).symm
      (hh (le_mul_of_one_le_right hp.le hR))
    rwa [intervalIntegral.integral_symm,he,neg_zero,zero_add] at h
  calc
    _ = ∫ v in (1:ℝ)..R,t^2 * f (t^2*v) := by
      unfold trunc
      apply intervalIntegral.integral_congr
      intro v _
      have e : osc r (z/t^2) (t^2*v) = osc r z v := by
        unfold osc
        rw [show 2*Real.pi*(z/t^2)*(t^2*v)=2*Real.pi*z*v by field_simp]
      dsimp only [f]
      rw [e,low hsq,low le_rfl]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hp.ne',
        mul_one,smul_eq_mul,mul_inv_cancel_left₀ hp.ne',hc]
      simp only [trunc,one_pow,one_mul,f]
end
end AM
namespace AM
open Filter Finset
open scoped Topology
noncomputable section
def phys (n d:ℕ) (t:ℝ) (B:ℕ):ℝ :=
  1/(n:ℝ) * ∑ l ∈ (Ioc 0 B).filter Odd,(jacobiSym (l:ℤ) n:ℝ) * profile t ((d:ℝ)^2*l/n)
def fullRow (n d:ℕ) (t:ℝ) := limUnder atTop (phys n d t)
lemma profile_max (t v:ℝ) : profile t v = max 0 (g (t^2*v) - g (t^2)) / v := by
  unfold profile
  split
  · next h => rw [max_eq_right (sub_nonneg.mpr (g_mono (le_mul_of_one_le_right (sq_nonneg _) h)))]
  · next h =>
      rw [max_eq_left (sub_nonpos.mpr (g_mono (mul_le_of_le_one_right (sq_nonneg _)
        (not_le.mp h).le))),zero_div]
lemma phys_tail {n d L B:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (hd : 1 ≤ d)
    (hL : 1 ≤ L) (hB : L ≤ B) (t:ℝ) :
    |phys n d t B - phys n d t L| ≤ 12 * (n:ℝ)^(2/3:ℝ) / L := by
  let a (l:ℕ) := if Odd l then (jacobiSym (l:ℤ) n:ℝ) / l else 0
  let w (l:ℕ) := 1 - max 0 (g (t^2 * ((d:ℝ)^2*l/n)) - g (t^2))
  let C := 6 * (n:ℝ)^(2/3:ℝ) / L
  have hC : 0 ≤ C := by unfold C; positivity
  have hw : Antitone w := by
    intro i j hij
    apply sub_le_sub_left
    apply max_le_max le_rfl
    apply sub_le_sub_right
    apply g_mono
    gcongr
  have hw0 (l:ℕ) : 0 ≤ w l :=
    sub_nonneg.mpr (max_le zero_le_one ((sub_le_self _ (g_pos _)).trans (g_le _)))
  have hw1 : w L ≤ 1 := sub_le_self _ (le_max_left _ _)
  have ha (D:ℕ) (_hD : D ≤ B) : |∑ l ∈ Ioc L D,a l| ≤ C := by
    simpa only [a,sum_filter] using odd_inv_short hn ho hs hL D
  have hh := prefix_antitone hC hw hw0 hw1 ha
  have he : Ioc 0 B = Ioc 0 L ∪ Ioc L B := by
    ext i
    simp only [mem_Ioc,mem_union]
    omega
  have hdj : Disjoint (Ioc 0 L) (Ioc L B) :=
    disjoint_left.mpr fun _ h h' => (not_lt.mpr (mem_Ioc.mp h).2) (mem_Ioc.mp h').1
  have hid : phys n d t B - phys n d t L =
      ((∑ l ∈ Ioc L B,a l) - ∑ l ∈ Ioc L B,a l * w l) / (d:ℝ)^2 := by
    unfold phys
    rw [he,filter_union,sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdj),
      mul_add,add_sub_cancel_left,sum_filter,mul_sum,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun l hl => ?_
    by_cases h : Odd l
    · simp only [h,if_true,profile_max,a,w]
      rw [div_div_eq_mul_div]
      field_simp
      ring
    · simp [h,a]
  rw [hid,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ hd')).trans
  exact (abs_sub _ _).trans ((add_le_add (ha B le_rfl) hh).trans_eq (by unfold C; ring))
lemma phys_small {n:ℕ} {ε:ℝ} (hε : 0 < ε) :
    ∃ L:ℕ,1 ≤ L ∧ 12 * (n:ℝ)^(2/3:ℝ) / L < ε := by
  have h : Tendsto (fun L:ℕ => 12 * (n:ℝ)^(2/3:ℝ) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds hε))).exists
lemma phys_limit {n d:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (hd : 1 ≤ d)
    (t:ℝ) : Tendsto (phys n d t) atTop (𝓝 (fullRow n d t)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨L,hL,h⟩ := phys_small (n := n) hε
  refine ⟨L,fun B hB => ?_⟩
  rw [Real.dist_eq]
  exact (phys_tail hn ho hs hd hL hB t).trans_lt h
theorem fullRow_limit {n d:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (hd : 1 ≤ d)
    (t:ℝ) : Tendsto (fun M:ℕ =>
      1/(n:ℝ) * ∑ l ∈ (Ioc 0 (M/d^2)).filter Odd,(jacobiSym (l:ℤ) n:ℝ) *
        profile t ((d:ℝ)^2*l/n)) atTop (𝓝 (fullRow n d t)) := by
  have h : Tendsto (fun M:ℕ => M/d^2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    exact (eventually_ge_atTop (i*d^2)).mono fun M hM =>
      (Nat.le_div_iff_mul_le (by positivity)).mpr hM
  exact (phys_limit hn ho hs hd t).comp h
lemma phys_zero {n d:ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (hd : 1 ≤ d) :
    Tendsto (fullRow n d) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L,hL,h⟩ := phys_small (n := n) (half_pos hε)
  have hc : Continuous (fun t => phys n d t L) := by
    unfold phys
    apply continuous_const.mul
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    simp_rw [profile_max]
    exact (continuous_const.max
      ((g_cont.comp ((continuous_id.pow 2).mul continuous_const)).sub
        (g_cont.comp (continuous_id.pow 2)))).div_const _
  have hz : phys n d 0 L = 0 := by simp [phys,profile_max]
  have hh : Tendsto (fun t => phys n d t L) (𝓝 0) (𝓝 0) := by
    simpa only [hz] using (hc.tendsto 0)
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)] with t ht
  have hb : |fullRow n d t - phys n d t L| ≤ 12 * (n:ℝ)^(2/3:ℝ)/L :=
    le_of_tendsto ((phys_limit hn ho hs hd t).sub tendsto_const_nhds).abs
      ((eventually_ge_atTop L).mono fun B hB => phys_tail hn ho hs hd hL hB t)
  apply (dist_triangle _ (phys n d t L) _).trans_lt
  simp only [Real.dist_eq] at ht ⊢
  linarith
lemma phys_cut_compact {n d:ℕ} {t s:ℝ} (hn : 1 < n) (hd : 1 ≤ d)
    (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∀ᶠ l:ℕ in atTop,profile t ((d:ℝ)^2*l/n) -
      (1-g (t^2)) * profile s ((d:ℝ)^2*l/n) = 0 := by
  let v := fun l:ℕ => (d:ℝ)^2*l/n
  have hv : Tendsto v atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < (d:ℝ)^2)).atTop_div_const
      (by positivity)
  have hvt := hv.const_mul_atTop (by positivity : 0 < t^2)
  have hvs := hv.const_mul_atTop (by positivity : 0 < s^2)
  filter_upwards [hv.eventually (eventually_ge_atTop 1),hvt.eventually (eventually_ge_atTop 2),
    hvs.eventually (eventually_ge_atTop 2)] with l h h1 h2
  change profile t (v l) - (1-g (t^2)) * profile s (v l) = 0
  rw [profile,profile,if_pos h,if_pos h,high h1,high h2,low (show s^2 ≤ 1 by nlinarith)]
  ring
lemma fullRow_diff {n d:ℕ} {t s:ℝ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n)
    (hd : 1 ≤ d) (ht : 0 < t) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    1/(n:ℝ) * (∑' l:ℕ,if Odd l then (jacobiSym (l:ℤ) n:ℝ) *
      (profile t ((d:ℝ)^2*l/n) - (1-g (t^2))*profile s ((d:ℝ)^2*l/n)) else 0) =
      fullRow n d t - (1-g (t^2))*fullRow n d s := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (phys_cut_compact hn hd ht hs0 hs1)
  apply tendsto_nhds_unique tendsto_const_nhds
    (((phys_limit hn ho hs hd t).sub ((phys_limit hn ho hs hd s).const_mul (1-g (t^2)))).congr' ?_)
  filter_upwards [eventually_ge_atTop L] with B hB
  rw [tsum_eq_sum (s := Ioc 0 B),← sum_filter]
  · unfold phys
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun l _ => by ring
  · intro l hl
    by_cases h : Odd l
    · have h' : B < l := by
        have := h.pos
        simp only [mem_Ioc] at hl
        omega
      rw [if_pos h,hL l (hB.trans h'.le),mul_zero]
    · rw [if_neg h]
theorem cutRow_limit {n d:ℕ} {t:ℝ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n)
    (hd : 1 ≤ d) (ht : 0 < t) :
    Tendsto (fun s:ℝ => 1/(n:ℝ) * (∑' l:ℕ,if Odd l then (jacobiSym (l:ℤ) n:ℝ) *
      (profile t ((d:ℝ)^2*l/n) - (1-g (t^2))*profile s ((d:ℝ)^2*l/n)) else 0))
      (𝓝[>] 0) (𝓝 (fullRow n d t)) := by
  have hz := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (phys_zero hn ho hs hd)
  have h := (tendsto_const_nhds (x := fullRow n d t)).sub (hz.const_mul (1-g (t^2)))
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s hs0 hs1
  exact (fullRow_diff hn ho hs hd ht hs0 (le_of_lt hs1)).symm
end
end AM
namespace AM
open Finset ArithmeticFunction
noncomputable section
def ordinary (X M D:ℕ):ℝ :=
  ∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ) *
    ∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      1/(n:ℝ) * ∑ l ∈ (Ioc 0 (M/d^2)).filter Odd,
        (jacobiSym (l:ℤ) n:ℝ) * profile (Real.sqrt n / Real.sqrt X) ((d:ℝ)^2*l/n)
def subtracted (X M D:ℕ):ℝ :=
  ∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ) *
    ∑ e ∈ (Ioc 0 (Nat.sqrt (M/d^2))).filter Odd,sqPart X d e
lemma profile_ratio {X n:ℕ} (hx : 0 < X) (hn : 0 < n) (y:ℝ) :
    max 0 (g (y/X) - g (n/(X:ℝ))) / y =
      1/(n:ℝ) * profile (Real.sqrt n / Real.sqrt X) (y/n) := by
  have hp : (0:ℝ) < n := by positivity
  have he : (Real.sqrt n / Real.sqrt X)^2 = (n:ℝ)/X := by
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hu : (n:ℝ)/X * (y/n) = y/X := by field_simp
  unfold profile
  rw [he,hu]
  split_ifs with h
  · have hl := g_mono (div_le_div_of_nonneg_right ((one_le_div hp).mp h)
      (Nat.cast_nonneg (α:=ℝ) X))
    rw [max_eq_right (sub_nonneg.mpr hl),div_div_eq_mul_div]
    field_simp
  · have hl := g_mono (div_le_div_of_nonneg_right
      ((div_lt_one hp).mp (lt_of_not_ge h)).le (Nat.cast_nonneg (α:=ℝ) X))
    rw [max_eq_left (sub_nonpos.mpr hl),zero_div,mul_zero]
lemma scaled_row {X n:ℕ} (hx : 0 < X) (hn : 0 < n) (M d:ℕ) :
    1/(d:ℝ)^2 * row X M d n =
      1/(n:ℝ) * (∑ l ∈ (Ioc 0 (M/d^2)).filter Odd,
        (jacobiSym (l:ℤ) n:ℝ) * profile (Real.sqrt n / Real.sqrt X) ((d:ℝ)^2*l/n)) -
      ∑ e ∈ (Ioc 0 (Nat.sqrt (M/d^2))).filter (fun e => Odd e ∧ e.Coprime n),
        max 0 (g (((d:ℝ)*e/Real.sqrt X)^2) - g (n/(X:ℝ))) / ((d:ℝ)*e)^2 := by
  let V := fun l:ℕ => max 0 (g ((d:ℝ)^2*l/X) - g (n/(X:ℝ))) / ((d:ℝ)^2*l)
  have h := MJ.nonsquare_split n 0 (M/d^2) hn.ne' V
  rw [Nat.sqrt_zero] at h
  calc
    _ = ∑ l ∈ (Ioc 0 (M/d^2)).filter (fun l => Odd l ∧ ¬ IsSquare l),
        (jacobiSym (l:ℤ) n:ℝ) * V l := by
      rw [row,mul_sum]
      exact sum_congr rfl fun l _ => by unfold V; ring
    _ = _ := by
      rw [h,mul_sum]
      congr 1
      · refine sum_congr rfl fun l _ => ?_
        unfold V
        rw [profile_ratio hx hn,mul_left_comm]
      · refine sum_congr rfl fun e _ => ?_
        unfold V
        rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,Nat.cast_pow]
lemma part_split {X:ℕ} (hx : 0 < X) (M d:ℕ) :
    part X M d =
      (moebius d:ℝ) *
        (∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
          1/(n:ℝ) * ∑ l ∈ (Ioc 0 (M/d^2)).filter Odd,
            (jacobiSym (l:ℤ) n:ℝ) * profile (Real.sqrt n / Real.sqrt X) ((d:ℝ)^2*l/n)) -
      (moebius d:ℝ) * ∑ e ∈ (Ioc 0 (Nat.sqrt (M/d^2))).filter Odd,sqPart X d e := by
  let S := (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n)
  let B := (Ioc 0 (Nat.sqrt (M/d^2))).filter Odd
  have hsq : (∑ e ∈ B,sqPart X d e) =
      ∑ n ∈ S,∑ e ∈ (Ioc 0 (Nat.sqrt (M/d^2))).filter (fun e => Odd e ∧ e.Coprime n),
        max 0 (g (((d:ℝ)*e/Real.sqrt X)^2) - g (n/(X:ℝ))) / ((d:ℝ)*e)^2 := by
    have hs (e:ℕ) : (Ioc 1 (2*X)).filter
        (fun n => (Odd n ∧ Squarefree n) ∧ (d*e).Coprime n) =
        S.filter (fun n => e.Coprime n) := by
      simp only [S,filter_filter,Nat.coprime_mul_iff_left,and_assoc]
    have hb (n:ℕ) : (Ioc 0 (Nat.sqrt (M/d^2))).filter (fun e => Odd e ∧ e.Coprime n) =
        B.filter (fun e => e.Coprime n) := by simp only [B,filter_filter]
    simp_rw [sqPart,hs,sum_div,sum_filter (s:=S),hb,sum_filter (s:=B)]
    rw [sum_comm]
  rw [part,hsq,← mul_sub,← sum_sub_distrib,← mul_one_div (moebius d:ℝ),mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun n hn => scaled_row hx
    (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hn).1).1) M d
theorem finiteMean_split {X D M:ℕ} (hx : 0 < X) (hd : D ≤ M) :
    finiteMean X M = largeD X (2*X) M D + ordinary X M D - subtracted X M D := by
  have h : finiteMean X M =
      (∑ d ∈ (Ioc 0 D).filter Odd,part X M d) + largeD X (2*X) M D := by
    change _ = _ + ∑ d ∈ (Ioc D M).filter Odd,part X M d
    rw [finiteMean,sum_filter,sum_filter,sum_filter,sum_Ioc_consecutive _ (Nat.zero_le _) hd]
  rw [h,add_comm,add_sub_assoc,ordinary,subtracted,← sum_sub_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun d _ => part_split hx M d)
end
end AM
namespace AM
open Filter Finset ArithmeticFunction
open scoped Topology
noncomputable section
theorem subtracted_bound {X D M:ℕ} (hX : 4 ≤ X) (hD : 1 ≤ D) (hDX : D^2 ≤ X)
    (hM : X^2 * D^2 ≤ M) :
    |subtracted X M D - SC.series 1 / 4 * mass * Real.sqrt X *
        ∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ) / d * SJ.A d| ≤ squareErrorTerm X D := by
  refine squareCorrection hX hD hDX (fun d => Nat.sqrt (M / d^2)) ?_
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hd).1
  rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (by positivity),← sq]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)).trans hM
theorem mean_error {T:ℕ} (hT : 2 ≤ T) {z:ℝ}
    (hz : Tendsto (fun M => ordinary (T^192) M (T^57)) atTop (𝓝 z)) :
    |mean (T^192) - (z - SC.series 1/4 * mass * Real.sqrt (↑(T^192:ℕ)) *
      ∑ d ∈ (Ioc 0 (T^57)).filter Odd,(moebius d:ℝ)/d * SJ.A d)| ≤
        60000*(1+Real.log T)*(T:ℝ)^95 + squareErrorTerm (T^192) (T^57) := by
  let X := T^192
  let D := T^57
  let c := SC.series 1/4 * mass * Real.sqrt X *
    ∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ)/d * SJ.A d
  have ht : 1 ≤ T := by omega
  have hX : 4 ≤ X := (Nat.pow_le_pow_left hT 2).trans (pow_le_pow_right₀ ht (by decide : 2 ≤ 192))
  have hD : 1 ≤ D := one_le_pow₀ ht
  have hDX : D^2 ≤ X := by
    unfold D X
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by decide)
  have hx : 1 ≤ X := by omega
  refine le_of_tendsto ((partial_limit hx).sub (hz.sub_const c)).abs ?_
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (X^2*D^2)] with M hM hM'
  change |finiteMean X M - (ordinary X M D - c)| ≤ _
  rw [finiteMean_split hx hM,show largeD X (2*X) M D + ordinary X M D - subtracted X M D -
      (ordinary X M D - c) = largeD X (2*X) M D - (subtracted X M D - c) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ (subtracted_bound hX hD hDX hM'))
  unfold X D
  rw [Nat.cast_pow]
  exact largeD_power_bound hT M
end
end AM
namespace GS
open Filter MeasureTheory Asymptotics Finset
open scoped FourierTransform
noncomputable section
lemma fourier_dilate (f:ℝ → ℂ) {b:ℝ} (hb : 0 < b) (k:ℝ) :
    𝓕 (fun t => f (b*t)) k = (b:ℂ)⁻¹ * 𝓕 f (k/b) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_mul_left
    (fun t:ℝ => Complex.exp (((-2*Real.pi*t*(k/b):ℝ):ℂ)*Complex.I) • f t) b
  rw [abs_of_pos (inv_pos.mpr hb),Complex.real_smul,Complex.ofReal_inv] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show -2*Real.pi*(b*t)*(k/b) = -2*Real.pi*t*k by field_simp]
variable {q:ℕ} [NeZero q]
lemma psi_exp (y : ZMod q) (k:ℤ) :
    fourier k (((y.val:ℝ) / q:ℝ) : UnitAddCircle) = psi q (k*y) := by
  have he : psi q y = Complex.exp (2 * (Real.pi:ℂ) * Complex.I / q) ^ y.val := by
    simpa only [ZMod.natCast_zmod_val] using psi_nat (n := q) y.val
  rw [fourier_coe_apply,← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow,
    he,← Complex.exp_nat_mul,← Complex.exp_int_mul]
  push_cast
  congr 1
  ring
lemma residue_tsum (g:ℤ → ℂ) (hg : Summable g) (q:ℕ) [NeZero q] :
    (∑' l:ℤ,g l) = ∑ y : ZMod q,∑' t:ℤ,g (t*q + y.val) := by
  let e : ZMod q × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl ℤ) (ZMod.finEquiv q).toEquiv.symm).trans
      (Int.divModEquiv q).symm)
  have he (y : ZMod q) (t:ℤ) : e (y,t) = t*q + y.val := by
    change (Int.divModEquiv q).symm (t,(ZMod.finEquiv q).symm y) = _
    rw [Int.divModEquiv_symm_apply]
    have hv : ((ZMod.finEquiv q).symm y).val = y.val := by
      cases q with
      | zero => exact ((NeZero.ne 0) rfl).elim
      | succ n => rfl
    simp only [hv]
  have hs : Summable (g ∘ e) := e.summable_iff.mpr hg
  rw [← e.tsum_eq g]
  exact hs.tsum_prod.trans (by simp only [tsum_fintype,Function.comp_apply,he])
lemma compact_evzero (f:ℝ → ℂ) (hf : HasCompactSupport f) {b:ℝ} (hb : 0 < b) :
    (fun t => f (b*t)) =ᶠ[cocompact ℝ] 0 := by
  exact (hasCompactSupport_iff_eventuallyEq.mp
    (hf.comp_homeomorph (Homeomorph.mulLeft₀ b hb.ne'))).filter_mono cocompact_le_coclosedCompact
lemma residue_summable (f:ℝ → ℂ) (hf : HasCompactSupport f) {b:ℝ} (hb : 0 < b)
    (a : ZMod q → ℂ) :
    Summable fun l:ℤ => a l * f (b*((l:ℝ)/q)) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h := (compact_evzero f hf (div_pos hb hq)).comp_tendsto Int.tendsto_coe_cofinite
  apply summable_of_hasFiniteSupport
  change ∀ᶠ l:ℤ in cofinite,a l * f (b*((l:ℝ)/q)) = 0
  filter_upwards [h] with l hl
  change f (b / q * l) = 0 at hl
  rw [show b*((l:ℝ)/q) = b / q * l by ring,hl,mul_zero]
lemma poisson_profile (f:ℝ → ℂ) (hc : Continuous f) (hf : HasCompactSupport f)
    {b:ℝ} (hb : 0 < b) (hs : Summable fun k:ℤ => 𝓕 f (k/b)) (y : ZMod q) :
    (∑' t:ℤ,f (b*((y.val:ℝ)/q + t))) =
      ∑' k:ℤ,(b:ℂ)⁻¹ * 𝓕 f (k/b) * psi q (k*y) := by
  have hsum : Summable fun k:ℤ => 𝓕 (fun t => f (b*t)) k := by
    simp_rw [fourier_dilate f hb]
    exact hs.mul_left _
  have ho : (fun t => f (b*t)) =O[cocompact ℝ] (fun x:ℝ => |x| ^ (-(2:ℝ))) :=
    (compact_evzero f hf hb).trans_isBigO (isBigO_zero _ _)
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (show Continuous (fun t => f (b*t)) by fun_prop) one_lt_two ho hsum ((y.val:ℝ)/q)
  simp only [fourier_dilate f hb,psi_exp] at h
  exact h
theorem poisson_periodic (f:ℝ → ℂ) (hc : Continuous f) (hf : HasCompactSupport f)
    {b:ℝ} (hb : 0 < b) (hs : Summable fun k:ℤ => 𝓕 f (k/b)) (a : ZMod q → ℂ) :
    (∑' l:ℤ,a l * f (b*((l:ℝ)/q))) =
      (b:ℂ)⁻¹ * ∑' k:ℤ,(∑ y : ZMod q,a y * psi q (k*y)) * 𝓕 f (k/b) := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let v (y : ZMod q) (k:ℤ) := a y * ((b:ℂ)⁻¹ * 𝓕 f (k/b) * psi q (k*y))
  have hv (y : ZMod q) (_ : y ∈ univ) : Summable (v y) := by
    apply Summable.mul_left
    apply Summable.of_norm_bounded (hs.mul_left (b:ℂ)⁻¹).norm
    intro k
    rw [norm_mul _ (psi q _),AddChar.norm_apply,mul_one]
  rw [residue_tsum _ (residue_summable f hf hb a) q]
  calc
    _ = ∑ y : ZMod q,∑' k:ℤ,v y k := by
      refine sum_congr rfl fun y _ => ?_
      unfold v
      rw [tsum_mul_left,← poisson_profile f hc hf hb hs y,← tsum_mul_left]
      refine tsum_congr fun t => ?_
      push_cast
      rw [ZMod.natCast_self,ZMod.natCast_zmod_val,mul_zero,zero_add,
        show ((t:ℝ)*q + y.val) / q = (y.val:ℝ)/q + t by field_simp; ring]
    _ = _ := by
      rw [← Summable.tsum_finsetSum hv,← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [sum_mul,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      unfold v
      ring
variable {n:ℕ} [NeZero n]
def oddJC (n:ℕ) [NeZero n] (y : ZMod (2*n)):ℂ :=
  if Odd y.val then (jacobiSym (y.val:ℤ) n:ℂ) else 0
lemma oddJC_int (l:ℤ) :
    oddJC n l = if Odd l then (jacobiSym l n:ℂ) else 0 := by
  have h : (((l:ZMod (2*n)).val:ℕ):ℤ) ≡ l [ZMOD ((2*n:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  push_cast at h
  have hn := Int.ModEq.of_dvd (dvd_mul_left (n:ℤ) 2) h
  have hp := Int.ModEq.of_dvd (dvd_mul_right (2:ℤ) n) h
  have ho : Odd (l:ZMod (2*n)).val ↔ Odd l := by
    rw [Nat.odd_iff,Int.odd_iff]
    unfold Int.ModEq at hp
    omega
  simp only [oddJC,ho,jacobiSym.mod_left' hn]
theorem poisson_jacobi (hn : Odd n) (hs : Squarefree n) {d:ℕ} (hd : 0 < d)
    (f:ℝ → ℂ) (hc : Continuous f) (hf : HasCompactSupport f)
    (hF : Summable fun k:ℤ => 𝓕 f (k/(2*(d:ℝ)^2))) :
    (∑' l:ℤ,if Odd l then (jacobiSym l n:ℂ) * f ((d:ℝ)^2*l/n) else 0) =
      1/(2*(d:ℂ)^2) * ∑' k:ℤ,(-1:ℂ)^k * (jacobiSym (2*k) n:ℂ) *
        ((if n%4 = 1 then (1:ℂ) else Complex.I) * (Real.sqrt n:ℂ)) *
        𝓕 f (k/(2*(d:ℝ)^2)) := by
  have h := poisson_periodic f hc hf (b := 2*(d:ℝ)^2) (by positivity) hF (oddJC n)
  rw [one_div]
  calc
    _ = ∑' l:ℤ,oddJC n l * f (2*(d:ℝ)^2 * ((l:ℝ)/((2*n:ℕ):ℝ))) := by
      refine tsum_congr fun l => ?_
      rw [oddJC_int,ite_mul,zero_mul]
      push_cast
      rw [show 2*(d:ℝ)^2 * ((l:ℝ)/(2*n)) = (d:ℝ)^2*l/n by ring]
    _ = _ := by
      rw [h]
      push_cast
      congr 1
      refine tsum_congr fun k => ?_
      simp only [oddJC,ite_mul,zero_mul,frequency hn hs k]
end
end GS
namespace GS
open Filter MeasureTheory Finset
open scoped FourierTransform ComplexConjugate
noncomputable section
lemma fourier_real_neg (f:ℝ → ℝ) (w:ℝ) :
    𝓕 (fun t => (f t:ℂ)) (-w) = conj (𝓕 (fun t => (f t:ℂ)) w) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul,smul_eq_mul,map_mul,← Complex.exp_conj,map_mul,
    Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal,mul_neg,
    Complex.ofReal_neg,neg_mul,mul_neg]
lemma tsum_conj_pair {g:ℤ → ℂ} (hg : Summable g) (hz : g 0 = 0)
    (hc : ∀ k,g (-k) = conj (g k)) :
    (∑' k,g k) = ↑(2 * ∑' j:ℕ,(g (↑j+1)).re) := by
  have hp := hg.comp_injective (i := fun j:ℕ => (↑j+1:ℤ))
    (by intro i j h; dsimp only at h; omega)
  have hm := hg.comp_injective (i := fun j:ℕ => -(↑j+1:ℤ))
    (by intro i j h; dsimp only at h; omega)
  simp only [Function.comp_def] at hp hm
  rw [tsum_of_add_one_of_neg_add_one (f := g) hp hm,hz,add_zero,← hp.tsum_add hm,
    ← tsum_mul_left,Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [hc,Complex.add_conj]
variable {n:ℕ} [NeZero n]
def coeffJC (n:ℕ) [NeZero n] (k:ℤ):ℂ :=
  ∑ y : ZMod (2*n),oddJC n y * psi (2*n) (k*y)
lemma coeffJC_eq (hn : Odd n) (hs : Squarefree n) (k:ℤ) :
    coeffJC n k = (-1:ℂ)^k * (jacobiSym (2*k) n:ℂ) *
        ((if n%4 = 1 then (1:ℂ) else Complex.I) * (Real.sqrt n:ℂ)) := by
  simp only [coeffJC,oddJC,ite_mul,zero_mul,frequency hn hs k]
lemma coeffJC_neg (k:ℤ) : coeffJC n (-k) = conj (coeffJC n k) := by
  simp only [coeffJC,Int.cast_neg,neg_mul,psi_neg,Complex.star_def,
    map_sum,map_mul,oddJC,apply_ite,map_intCast,map_zero]
lemma coeffJC_summable {G:ℤ → ℂ} (hg : Summable G) (n:ℕ) [NeZero n] :
    Summable fun k => coeffJC n k * G k := by
  simp_rw [coeffJC,sum_mul,mul_assoc]
  refine summable_sum fun y _ => Summable.mul_left _ ?_
  apply Summable.of_norm_bounded hg.norm
  intro k
  rw [norm_mul,AddChar.norm_apply,one_mul]
lemma coeffJC_re (hn : Odd n) (hs : Squarefree n) (k:ℕ) (z:ℂ) :
    (coeffJC n (↑k+1) * z).re =
      Real.sqrt n * ((-1:ℝ)^(k+1) * (jacobiSym (2*(↑k+1)) n:ℝ) *
        (if n%4 = 1 then z.re else -z.im)) := by
  rw [coeffJC_eq hn hs,show (-1:ℂ)^((k:ℤ)+1) = (-1:ℂ)^(k+1) by
    rw [← zpow_natCast,Nat.cast_add,Nat.cast_one]]
  have hr : (-1:ℂ)^(k+1) * (jacobiSym (2*(↑k+1)) n:ℂ) =
      ↑((-1:ℝ)^(k+1) * (jacobiSym (2*(↑k+1)) n:ℝ)) := by push_cast; rfl
  rw [hr,mul_assoc,Complex.re_ofReal_mul,mul_comm _ (↑(Real.sqrt n):ℂ),
    mul_assoc (↑(Real.sqrt n):ℂ),Complex.re_ofReal_mul]
  split <;> simp only [one_mul,Complex.I_mul_re] <;> ring
omit [NeZero n] in
lemma odd_nat_tsum (f:ℝ → ℝ) (hz : ∀ x,x ≤ 0 → f x = 0) (d:ℕ) :
    (∑' l:ℤ,if Odd l then (jacobiSym l n:ℂ) * (f ((d:ℝ)^2*l/n):ℂ) else 0) =
      ↑(∑' l:ℕ,if Odd l then (jacobiSym (l:ℤ) n:ℝ) * f ((d:ℝ)^2*l/n) else 0) := by
  rw [Complex.ofReal_tsum]
  let g (l:ℤ) := if Odd l then (jacobiSym l n:ℂ) * (f ((d:ℝ)^2*l/n):ℂ) else 0
  have h : Function.support g ⊆ Set.range ((↑):ℕ → ℤ) := by
    intro l hl
    by_cases hl0 : 0 ≤ l
    · exact ⟨l.toNat,Int.toNat_of_nonneg hl0⟩
    have hl' : (l:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hl0
    have he : f ((d:ℝ)^2*l/n) = 0 := hz _ (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl') (Nat.cast_nonneg _))
    exact (hl (by simp [g,he])).elim
  rw [← (show Function.Injective ((↑):ℕ → ℤ) from Int.ofNat_injective).tsum_eq h]
  refine tsum_congr fun l => ?_
  simp only [g,Int.odd_coe_nat,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Complex.ofReal_mul,Complex.ofReal_intCast,Int.cast_natCast]
theorem paired (hn : Odd n) (hs : Squarefree n) (hn1 : 1 < n) {d:ℕ} (hd : 0 < d)
    (f:ℝ → ℝ) (hc : Continuous f) (hf : HasCompactSupport f) (hz : ∀ x,x ≤ 0 → f x = 0)
    (hF : Summable fun k:ℤ => 𝓕 (fun t => (f t:ℂ)) (k/(2*(d:ℝ)^2))) :
    (1/(n:ℝ)) * (∑' l:ℕ,if Odd l then
      (jacobiSym (l:ℤ) n:ℝ) * f ((d:ℝ)^2*l/n) else 0) =
      1/((d:ℝ)^2 * Real.sqrt n) * ∑' k:ℕ,(-1:ℝ)^(k+1) *
        (jacobiSym (2*(↑k+1)) n:ℝ) *
        (if n%4 = 1 then (𝓕 (fun t => (f t:ℂ)) (((k:ℝ)+1)/(2*(d:ℝ)^2))).re
         else -(𝓕 (fun t => (f t:ℂ)) (((k:ℝ)+1)/(2*(d:ℝ)^2))).im) := by
  let G (k:ℤ) := 𝓕 (fun t => (f t:ℂ)) (k/(2*(d:ℝ)^2))
  have hp := poisson_jacobi hn hs hd (fun t => (f t:ℂ))
    (Complex.continuous_ofReal.comp hc) (hf.comp_left Complex.ofReal_zero) hF
  rw [odd_nat_tsum f hz] at hp
  simp_rw [← coeffJC_eq hn hs] at hp
  have hzero : coeffJC n 0 * G 0 = 0 := by
    rw [coeffJC_eq hn hs,mul_zero,jacobiSym.zero_left hn1,
      Int.cast_zero,mul_zero,zero_mul,zero_mul]
  have hneg (k:ℤ) : coeffJC n (-k) * G (-k) = conj (coeffJC n k * G k) := by
    rw [coeffJC_neg,map_mul]
    unfold G
    rw [Int.cast_neg,neg_div,fourier_real_neg]
  have he := tsum_conj_pair (coeffJC_summable hF n) hzero hneg
  simp_rw [coeffJC_re hn hs,Int.cast_add,Int.cast_natCast,Int.cast_one] at he
  rw [tsum_mul_left] at he
  rw [he] at hp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,hp,Complex.ofReal_mul]
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsqr : (Real.sqrt n:ℂ)^2 = (n:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  have hne : (Real.sqrt n:ℂ) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hsqr
    exact hn' hsqr.symm
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp
  rw [hsqr]
end
end GS
namespace AM
open Filter Set MeasureTheory
open scoped Topology
lemma mode_pos_lip (r:ℕ) {z s t:ℝ} (hz : 0 < z) (hs : 0 < s)
    (hst : s ≤ t) (ht : t ≤ 2) :
    |mode r z s - mode r z t| ≤ 1000 * MS z * (t-s) := by
  let err (R:ℝ) := baseF r z - (∫ v in (1:ℝ)..R,osc r z v/v)
  have hlim : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self] using (baseF_lim r hz).const_sub (baseF r z)
  have hu := (((hlim.abs.const_mul (8:ℝ)).const_add (1000 * MS z)).mul_const (t-s))
  rw [abs_zero,mul_zero,add_zero] at hu
  rw [abs_sub_comm]
  apply le_of_tendsto_of_tendsto ((trunc_limit r hz t).sub (trunc_limit r hz s)).abs hu
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2 / s^2)] with R hR hr
  have hr' := (div_le_iff₀ (by positivity : 0 < s^2)).mp hr
  rw [trunc_diff r z hst hR]
  apply pulse_bound hst
  intro u hu
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
  have h1 := hs.trans_le hlo
  have h2 := hhi.trans ht
  have h3 : 2 ≤ u^2 * R := by
    rw [mul_comm]
    exact hr'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hlo 2) (zero_le_one.trans hR))
  have he : 2*u*(pulse r z u R - p (u^2) * (∫ v in (1:ℝ)..R,osc r z v/v)) =
      2*u*(pulse r z u R - p (u^2)*baseF r z) + (2*u*p (u^2))*err R := by
    unfold err; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (pulse_bound_MS r hz h1 h2 hR h3) ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*u)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (by linarith : 2*u ≤ 4) (p_abs (u^2)) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num : (4:ℝ)*2 = 8)) (abs_nonneg _)
lemma mode_dilate (r:ℕ) {z t:ℝ} (hz : 0 < z) (ht : 0 < t) (hu : t ≤ 1) :
    mode r z t = mode r (z/t^2) 1 := by
  have hh : Tendsto (fun x:ℝ => t^2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  apply tendsto_nhds_unique (trunc_limit r hz t)
  refine ((trunc_limit r (by positivity : 0 < z/t^2) 1).comp hh).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  exact (trunc_dilate r ht hu hR).symm
lemma mode_small (r:ℕ) {z:ℝ} (hz : 0 < z) :
    Tendsto (mode r z) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun t:ℝ => 1000*(t^2)^2/z^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t:ℝ => 1000*(t^2)^2/z^2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun t => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (by norm_num : (0:ℝ) < 1)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr hz))]
    with t ht h1 ht'
  have ht0 : 0 < t := ht
  have htz := Real.sq_lt.mpr ⟨by linarith [Real.sqrt_pos.mpr hz],ht'⟩
  have hz' : 1 < z / t^2 := (one_lt_div (by positivity : 0 < t^2)).mpr htz
  have hh := mode_pos_lip r (zero_lt_one.trans hz') (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)≤2) le_rfl
  rw [mode_right _ _ (by norm_num : (2:ℝ) ≤ 2^2),sub_zero,MS,if_neg hz'.not_ge] at hh
  rw [Real.norm_eq_abs,mode_dilate r hz ht0 (le_of_lt h1)]
  exact hh.trans_eq (by field_simp; ring)
theorem mode_lip (r:ℕ) (z:ℝ) (hz : 0 < z) (s t:ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 2) :
    |mode r z s - mode r z t| ≤ 1000 * MS z * (t-s) := by
  rcases hs.eq_or_lt with e|h
  · subst s
    rcases hst.eq_or_lt with e|h
    · subst t; simp
    rw [mode_zero,sub_zero]
    have hm := ((mode_small r hz).sub_const (mode r z t)).abs
    have hi : Tendsto (fun s:ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hb := (hi.const_sub t).const_mul (1000*MS z)
    rw [sub_zero] at hb
    apply le_of_tendsto_of_tendsto hm hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with u hu hut
    exact mode_pos_lip r hz hu (le_of_lt hut) ht
  exact mode_pos_lip r hz h hst ht
end AM
namespace AM
open Filter MeasureTheory Set
open scoped FourierTransform Topology
noncomputable section
def cut (t s v:ℝ) := profile t v - (1-g (t^2))*profile s v
lemma cut_cont (t s:ℝ) : Continuous (cut t s) :=
  (profile_cont t).sub (continuous_const.mul (profile_cont s))
lemma cut_low (t s:ℝ) {v:ℝ} (hv : v ≤ 1) : cut t s v = 0 := by
  rcases hv.eq_or_lt with h|h
  · simp [h,cut,profile]
  · simp [cut,profile,h.not_ge]
def cutBound (t s:ℝ) := max 1 (max (2/t^2) (2/s^2))
lemma cut_high {t s v:ℝ} (ht : 0 < t) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hv : cutBound t s ≤ v) : cut t s v = 0 := by
  rw [cutBound,max_le_iff,max_le_iff] at hv
  have h₁ := (div_le_iff₀ (by positivity : 0 < t^2)).mp hv.2.1
  have h₂ := (div_le_iff₀ (by positivity : 0 < s^2)).mp hv.2.2
  rw [cut,profile,profile,if_pos hv.1,if_pos hv.1,high (by linarith : 2 ≤ t^2*v),
    high (by linarith : 2 ≤ s^2*v),low (by nlinarith : s^2 ≤ 1)]
  ring
lemma cut_compact {t s:ℝ} (ht : 0 < t) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    HasCompactSupport (cut t s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)) (b := cutBound t s))
  intro v hv
  exact ⟨le_of_not_ge (fun h => hv (cut_low t s h)),
    le_of_not_ge (fun h => hv (cut_high ht hs0 hs1 h))⟩
lemma cut_trunc (t s:ℝ) (r:ℕ) (z:ℝ) {R:ℝ} (hR : 1 ≤ R) :
    (∫ v in (1:ℝ)..R,cut t s v * osc r z v) =
      trunc r z t R - (1-g (t^2))*trunc r z s R := by
  have ht (x:ℝ) : (∫ v in (1:ℝ)..R,profile x v * osc r z v) = trunc r z x R := by
    unfold trunc
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hR] at hv
    dsimp only
    rw [profile,if_pos hv.1]
    ring
  have hi (x:ℝ) : IntervalIntegrable (fun v => profile x v * osc r z v) volume 1 R := ((profile_cont x).mul (osc_cont r z)).intervalIntegrable 1 R
  simp_rw [cut,sub_mul (profile t _),mul_assoc (1-g (t^2))]
  rw [intervalIntegral.integral_sub (hi t) ((hi s).const_mul _),
    intervalIntegral.integral_const_mul,ht t,ht s]
lemma cut_integral {t s:ℝ} (ht : 0 < t) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (z:ℝ) {R:ℝ} (hR : cutBound t s ≤ R) :
    𝓕 (fun v => (cut t s v:ℂ)) z =
      ↑(trunc 1 z t R - (1-g (t^2))*trunc 1 z s R) -
      ↑(trunc 3 z t R - (1-g (t^2))*trunc 3 z s R) * Complex.I := by
  have h1 : 1 ≤ R := (le_max_left _ _).trans hR
  let j (r:ℕ) (v:ℝ) := ((cut t s v * osc r z v:ℝ):ℂ)
  have hj (r:ℕ) : IntervalIntegrable (j r) volume 1 R :=
    (Complex.continuous_ofReal.comp ((cut_cont t s).mul (osc_cont r z))).intervalIntegrable _ _
  have he (r:ℕ) : (∫ v in (1:ℝ)..R,j r v) =
      ↑(trunc r z t R - (1-g (t^2))*trunc r z s R) := by
    rw [← cut_trunc t s r z h1,← intervalIntegral.integral_ofReal]
  rw [← he 1,← he 3,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (hj 1) ((hj 3).mul_const _),
    intervalIntegral.integral_of_le h1,Real.fourier_real_eq_integral_exp_smul]
  let f (v:ℝ) := Complex.exp (↑(-2*Real.pi*v*z) * Complex.I) • (cut t s v:ℂ)
  have hf : ∀ v ∉ Ioc 1 R,f v = 0 := by
    intro v hv
    have h : cut t s v = 0 := by
      by_cases hv' : 1 < v
      · exact cut_high ht hs0 hs1 (hR.trans (le_of_not_ge (fun he => hv ⟨hv',he⟩)))
      · exact cut_low t s (le_of_not_gt hv')
    simp [f,h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hf]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only [f,j]
  rw [smul_eq_mul,show -2*Real.pi*v*z = -(2*Real.pi*z*v) by ring,
    Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  norm_num only [osc,if_true,show ¬(3:ℕ) = 1 by decide,if_false,
    Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin]
  ring
variable (hl : ∀ r z,0 < z → ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 →
    |mode r z s - mode r z t| ≤ 1000*MS z*(t-s))
  (hlim : ∀ r {z:ℝ},0 < z → ∀ t,Tendsto (trunc r z t) atTop (𝓝 (mode r z t)))
include hlim in
lemma cut_fourier {t s:ℝ} (ht : 0 < t) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {z:ℝ} (hz : 0 < z) :
    𝓕 (fun v => (cut t s v:ℂ)) z =
      ↑(mode 1 z t - (1-g (t^2))*mode 1 z s) -
      ↑(mode 3 z t - (1-g (t^2))*mode 3 z s) * Complex.I := by
  have h (r:ℕ) := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((hlim r hz t).sub ((hlim r hz s).const_mul (1-g (t^2))))
  refine tendsto_nhds_unique tendsto_const_nhds
    (((h 1).sub ((h 3).mul_const Complex.I)).congr' ?_)
  filter_upwards [eventually_ge_atTop (cutBound t s)] with R hR
  exact (cut_integral ht hs0 hs1 z hR).symm
include hlim in
lemma cut_mode_zero (r:ℕ) {z:ℝ} (hz : 0 < z) {x:ℝ} (hx : x = 0 ∨ 2 ≤ x) :
    mode r z x = 0 := by
  apply tendsto_nhds_unique (hlim r hz x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  symm
  have h : (∫ v in (1:ℝ)..R,(g (x^2*v)-g (x^2))*osc r z v / v) =
      ∫ _v in (1:ℝ)..R,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hR] at hv
    rcases hx with he|he
    · simp [he]
    have hvx : 2 ≤ x^2*v :=
      (show 2 ≤ x^2 by nlinarith).trans (le_mul_of_one_le_right (sq_nonneg _) hv.1)
    simp [high hvx,high (by nlinarith : 2 ≤ x^2)]
  simp [trunc,h]
lemma cut_MS_pos {z:ℝ} (hz : 0 < z) : 0 ≤ MS z := by
  unfold MS
  split <;> positivity
include hl hlim in
lemma cut_mode_bound (r:ℕ) {z t:ℝ} (hz : 0 < z) (ht : 0 < t) :
    |mode r z t| ≤ 2000*MS z := by
  have hms := cut_MS_pos hz
  rcases le_total t 2 with h|h
  · have hb := hl r z hz 0 t le_rfl ht.le h
    rw [cut_mode_zero hlim r hz (Or.inl rfl),zero_sub,abs_neg,sub_zero] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
  · rw [cut_mode_zero hlim r hz (Or.inr h),abs_zero]
    positivity
include hl hlim in
lemma cut_mode_pair_bound (r:ℕ) {z t s:ℝ} (hz : 0 < z) (ht : 0 < t) (hs : 0 < s) :
    |mode r z t - (1-g (t^2))*mode r z s| ≤ 4000*MS z := by
  have h1 : |1-g (t^2)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (g_le _))]
    exact sub_le_self _ (g_pos _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₂ := mul_le_mul_of_nonneg_right h1 (abs_nonneg (mode r z s))
  linarith [cut_mode_bound hl hlim r hz ht,cut_mode_bound hl hlim r hz hs]
include hl hlim in
lemma cut_summable {d:ℕ} (hd : 0 < d) {t s:ℝ} (ht : 0 < t)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Summable fun k:ℤ => 𝓕 (fun v => (cut t s v:ℂ)) (k/(2*(d:ℝ)^2)) := by
  have hp (z:ℝ) (hz : 0 < z) :
      ‖𝓕 (fun v => (cut t s v:ℂ)) z‖ ≤ 8000 * MS z := by
    rw [cut_fourier hlim ht hs0 hs1 hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [cut_mode_pair_bound hl hlim 1 hz ht hs0,cut_mode_pair_bound hl hlim 3 hz ht hs0]
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_nat_add_iff 1).mp
    apply Summable.of_norm_bounded ((row_MS_summable hd).mul_left 8000)
    intro k
    push_cast
    exact hp _ (by positivity)
  · apply Summable.of_norm_bounded ((row_MS_summable hd).mul_left 8000)
    intro k
    push_cast
    rw [neg_div,GS.fourier_real_neg,Complex.norm_conj]
    exact hp _ (by positivity)
variable {n:ℕ} [NeZero n]
include hl hlim in
theorem paired_cut (hn : Odd n) (hs : Squarefree n) (hn1 : 1 < n) {d:ℕ} (hd : 0 < d)
    {t s:ℝ} (ht : 0 < t) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1/(n:ℝ)) * (∑' l:ℕ,if Odd l then
      (jacobiSym (l:ℤ) n:ℝ) * cut t s ((d:ℝ)^2*l/n) else 0) =
      1/((d:ℝ)^2 * Real.sqrt n) * ∑' k:ℕ,(-1:ℝ)^(k+1) *
        (jacobiSym (2*(↑k+1)) n:ℝ) *
        (mode (n%4) (((k:ℝ)+1)/(2*(d:ℝ)^2)) t -
         (1-g (t^2))*mode (n%4) (((k:ℝ)+1)/(2*(d:ℝ)^2)) s) := by
  rw [GS.paired hn hs hn1 hd (cut t s) (cut_cont _ _) (cut_compact ht hs0 hs1)
    (fun _ h => cut_low t s (h.trans zero_le_one)) (cut_summable hl hlim hd ht hs0 hs1)]
  congr 1
  refine tsum_congr fun k => ?_
  rw [cut_fourier hlim ht hs0 hs1 (by positivity)]
  have hr := Nat.odd_iff.mp hn
  rcases (show n%4 = 1 ∨ n%4 = 3 by omega) with h|h <;> simp [h]
include hl hlim in
lemma cut_small_limit (r:ℕ) {z:ℝ} (hz : 0 < z) :
    Tendsto (mode r z) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun x:ℝ => 1000*MS z*x) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x:ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.const_mul (1000*MS z)
  apply squeeze_zero_norm' _ hp
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ)<2))] with x hx hx'
  have he := hl r z hz 0 x le_rfl (le_of_lt hx) hx'
  rw [cut_mode_zero hlim r hz (Or.inl rfl),zero_sub,abs_neg,sub_zero] at he
  exact he
include hl hlim in
theorem cut_limit (hn : Odd n) (hs : Squarefree n) (hn1 : 1 < n) {d:ℕ} (hd : 0 < d)
    {t:ℝ} (ht : 0 < t) :
    Tendsto (fun s:ℝ => (1/(n:ℝ)) * (∑' l:ℕ,if Odd l then
      (jacobiSym (l:ℤ) n:ℝ) * cut t s ((d:ℝ)^2*l/n) else 0))
    (𝓝[>] 0) (𝓝 (fourRow n d t)) := by
  let z (k:ℕ) := ((k:ℝ)+1)/(2*(d:ℝ)^2)
  let a (k:ℕ) := (-1:ℝ)^(k+1) * (jacobiSym (2*(↑k+1)) n:ℝ)
  let f (s:ℝ) (k:ℕ) := a k *
    (mode (n%4) (z k) t - (1-g (t^2))*mode (n%4) (z k) s)
  have hz (k:ℕ) : 0 < z k := by unfold z; positivity
  have h : Tendsto (fun s => ∑' k,f s k) (𝓝[>] 0)
      (𝓝 (∑' k,a k * mode (n%4) (z k) t)) := by
    apply tendsto_tsum_of_dominated_convergence ((row_MS_summable hd).mul_left 4000)
    · intro k
      simpa only [mul_zero,sub_zero] using
        (((cut_small_limit hl hlim (n%4) (hz k)).const_mul
          (1-g (t^2))).const_sub (mode (n%4) (z k) t)).const_mul (a k)
    · filter_upwards [self_mem_nhdsWithin] with s hs0 k
      exact row_term_bound n k (cut_mode_pair_bound hl hlim _ (hz k) ht hs0)
  apply (h.const_mul (1/((d:ℝ)^2 * Real.sqrt n))).congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs0 hs1
  exact (paired_cut hl hlim hn hs hn1 hd ht hs0 hs1).symm
end
end AM
namespace AM
open Finset
noncomputable section
def freqSeq (X d n k:ℕ) := (1 / Real.sqrt n) * ((-1:ℝ)^(k+1) *
    (jacobiSym (2*(↑k+1)) n:ℝ) * mode (n%4) (((k:ℝ)+1)/(2*(d:ℝ)^2))
    (Real.sqrt n / Real.sqrt X))
lemma freqSeq_row (X d n:ℕ) :
    fourRow n d (Real.sqrt n / Real.sqrt X) = 1/(d:ℝ)^2 * ∑' k,freqSeq X d n k := by
  unfold fourRow freqSeq
  rw [tsum_mul_left]
  ring
lemma freqSeq_class {X:ℕ} (hX : 0 < X) (d k:ℕ) :
    (∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      freqSeq X d n k) = harmonicTerm mode X d (k+1) := by
  let P := fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n
  have he : (Ioc 1 (2*X)).filter P ⊆ (Ioc 1 (4*X)).filter P := by
    intro n hn
    simp only [mem_filter,mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1,by omega⟩,hn.2⟩
  have hv (n:ℕ) (hn : n ∈ (Ioc 1 (4*X)).filter P) (hn' : n ∉ (Ioc 1 (2*X)).filter P) :
      freqSeq X d n k = 0 := by
    have h2 : 2*X ≤ n := by
      simp only [mem_filter,mem_Ioc] at hn hn'
      exact le_of_not_ge fun h => hn' ⟨⟨hn.1.1,h⟩,hn.2⟩
    have ht : 2 ≤ (Real.sqrt n / Real.sqrt X)^2 := by
      rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
        le_div_iff₀ (Nat.cast_pos.mpr hX)]
      exact_mod_cast h2
    rw [freqSeq,mode_right _ _ ht,mul_zero,mul_zero]
  rw [sum_subset he hv,harmonicTerm,if_neg (Nat.succ_ne_zero _),classWeight,classWeight,
    sum_filter,sum_filter,sum_filter,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : P n
  · rw [if_pos hp]
    obtain ⟨⟨ho,hs⟩,hc⟩ := hp
    have hc' := hc.symm
    have hr : n%4 = 1 ∨ n%4 = 3 := by rw [Nat.odd_iff] at ho; omega
    rcases hr with h|h <;> norm_num [h,ho,hs,freqSeq] <;> rw [if_pos hc'] <;> ring
  · have hh (r:ℕ) : ¬ (Odd n ∧ Squarefree n ∧ n%4 = r ∧ n.Coprime d) :=
      fun h => hp ⟨⟨h.1,h.2.1⟩,h.2.2.2.symm⟩
    rw [if_neg hp,if_neg (hh 1),if_neg (hh 3),add_zero,mul_zero]
theorem sum_fourRow {X d:ℕ} (hX : 0 < X) (hd : 0 < d)
    (hl : ∀ r z,0 < z → ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 →
      |mode r z s - mode r z t| ≤ 1000*MS z*(t-s)) :
    (∑ n ∈ (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n),
      fourRow n d (Real.sqrt n / Real.sqrt X)) =
        1/(d:ℝ)^2 * ∑' k:ℕ,harmonicTerm mode X d k := by
  let S := (Ioc 1 (2*X)).filter (fun n => (Odd n ∧ Squarefree n) ∧ d.Coprime n)
  have hs (n:ℕ) (_hn : n ∈ S) : Summable (freqSeq X d n) := by
    let t := Real.sqrt n / Real.sqrt X
    have ht : 0 ≤ t := by unfold t; positivity
    refine (row_summable n hd t ?_).mul_left (1 / Real.sqrt n)
    intro z hz
    have hm : 0 ≤ MS z := by unfold MS; split <;> positivity
    rcases le_total t 2 with h|h
    · have hv := hl (n%4) z hz 0 t le_rfl ht h
      rw [mode_zero,zero_sub,abs_neg,sub_zero] at hv
      exact hv.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
    · rw [mode_right _ _ (show 2 ≤ t^2 by nlinarith),abs_zero]
      positivity
  have hsum : Summable (harmonicTerm mode X d) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_sum hs).congr (fun k => freqSeq_class hX d k)
  rw [hsum.tsum_eq_zero_add,show harmonicTerm mode X d 0 = 0 by simp [harmonicTerm],
    zero_add,← tsum_congr (freqSeq_class hX d),Summable.tsum_finsetSum hs,mul_sum]
  exact sum_congr rfl (fun n _ => freqSeq_row X d n)
end
end AM
namespace AM
open Finset Filter ArithmeticFunction
open scoped Topology
noncomputable section
variable (hor : ∀ X D:ℕ,0 < X → Tendsto (fun M => ordinary X M D) atTop
    (𝓝 (∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ)/(d:ℝ)^2 * ∑' k,harmonicTerm mode X d k)))
    (hzero : ∀ r z,0 < z → mode r z 2 = 0)
    (hlip : ∀ r z,0 < z → ∀ s t,0 ≤ s → s ≤ t → t ≤ 2 →
      |mode r z s - mode r z t| ≤ 1000 * MS z * (t - s))
    (hav : ∀ y:ℝ,0 < y →
      (∫ t in (0:ℝ)..2,mode 1 (y^2) t) + (∫ t in (0:ℝ)..2,mode 3 (y^2) t) =
      mass * (SJ.J y / 2))
include hor hzero hlip hav
theorem predX_error {T:ℕ} (hT : 2 ≤ T) :
    |mean (T^192) - predX (T^192) (T^57)| ≤
      60000*(1+Real.log T)*(T:ℝ)^95 + squareErrorTerm (T^192) (T^57) +
      dualError (T^57) (480000*(1+Real.log (4*(T:ℝ)^192+1))) := by
  have hx : 0 < T^192 := by positivity
  have h := mean_error hT (hor _ _ hx)
  have hl : 0 ≤ Real.log (4*(↑(T^192:ℕ):ℝ)+1) := Real.log_nonneg (by simp)
  have hA : 0 ≤ 480000 * (1+Real.log (4*(↑(T^192:ℕ):ℝ)+1)) := by positivity
  have hd := (dual_pack (D := T^57) hA (a := harmonicTerm mode (T^192)) (b := expectedTerm (T^192))
    (fun d hd => classPack hx (mem_Icc.mp (mem_filter.mp hd).1).1 hzero hlip hav)).2
  rw [show Icc 1 (T^57) = Ioc 0 (T^57) by ext; simp only [mem_Icc,mem_Ioc]; omega,
    Nat.cast_pow] at hd
  simp only [mul_sub,sum_sub_distrib] at hd
  unfold predX
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [sub_sub_sub_cancel_right]
  exact hd
theorem mean_limit :
    Tendsto (fun T:ℕ => mean (T^192) / (T:ℝ)^96)
      atTop (𝓝 (SC.series 1/4 * mass * SJ.Z)) := by
  have he := (largeD_power_limit.add squareError_limit).add
    (dualError_limit (by norm_num : (0:ℝ) ≤ 480000))
  rw [zero_add,zero_add] at he
  have hl := predX_limit.sub he
  have hu := predX_limit.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with T hT
    rw [← add_div,← add_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp
      (predX_error hor hzero hlip hav hT)).1]) (by positivity)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with T hT
    rw [← add_div,← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp
      (predX_error hor hzero hlip hav hT)).2]) (by positivity)
theorem from_ordinary : ¬ (type_of% @OMA.S_mo_438479.main) :=
  finish (mean_limit hor hzero hlip hav)
end
end AM
namespace AM
open Filter Finset ArithmeticFunction
open scoped Topology
theorem row_poisson {n d:ℕ} {t:ℝ}
    (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (hd : 1 ≤ d) (ht : 0 < t) :
    fullRow n d t = fourRow n d t := by
  let : NeZero n := ⟨by omega⟩
  exact tendsto_nhds_unique (cutRow_limit hn ho hs hd ht)
    (cut_limit mode_lip trunc_limit ho hs hn hd ht)
theorem ordinary_limit (X D:ℕ) (hx : 0 < X) :
    Tendsto (fun M => ordinary X M D) atTop
      (𝓝 (∑ d ∈ (Ioc 0 D).filter Odd,(moebius d:ℝ)/(d:ℝ)^2 *
        ∑' k,harmonicTerm mode X d k)) := by
  unfold ordinary
  apply tendsto_finsetSum
  intro d hd
  have hp := (mem_Ioc.mp (mem_filter.mp hd).1).1
  rw [div_eq_mul_one_div,mul_assoc,← sum_fourRow hx hp mode_lip]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro n hn
  obtain ⟨hn',⟨ho,hs⟩,_⟩ := mem_filter.mp hn
  have h := (mem_Ioc.mp hn').1
  have ht : 0 < Real.sqrt n / Real.sqrt X := by positivity
  rw [← row_poisson h ho hs hp ht]
  exact fullRow_limit h ho hs hp _
theorem negative_average :
    Tendsto (fun T:ℕ => mean (T^192) / (T:ℝ)^96)
      atTop (𝓝 (SC.series 1/4 * mass * SJ.Z)) :=
  mean_limit ordinary_limit (fun r z _ => mode_right r z (by norm_num))
    mode_lip (fun _ h => mode_integral h)
end AM
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438479.main) := by
  exact AM.finish AM.negative_average
