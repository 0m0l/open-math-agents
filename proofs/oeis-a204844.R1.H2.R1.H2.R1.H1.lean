import OMAReductions.R_oeis_a204844_R1_H2_R1_H2_R1

-- Step oeis-a204844.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a204844.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ p : ℕ, IsCircularPrime p →     7 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 12 → False
--
-- Kernel certificate. A circular prime with >= 2 digits uses only the digits 1, 3, 7, 9:
-- a digit 0 makes some rotation divisible by 10, and a digit 2 or 5 forces that rotation to be
-- 2 or 5, so the next rotation is 2 * 10^m or 5 * 10^m. Rotate so that the largest digit sits at
-- index 0, then enumerate the rest: about 5.9M strings of length 7..12, checked by
-- `decide +kernel` in chunks. On values, rotation is `rho v = v / 10 + (v % 10) * 10^(k-1)`.
-- A string is excluded once some rotation `v > 21700` has `gcd v M != 1`, where `M` is a product
-- of primes <= 21700, so `M ∣ 21700!` and `v` is not prime. Stage 1 uses the primes <= 1000;
-- stage 2 uses those in (1000, 21700] and is needed for 301 strings, e.g. 11111111111 = 21649 * 513239.

namespace OMA.A204844Circ
open OMA.S_oeis_a204844

def M1 : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

def M2 : ℕ := 0x265563e6470059e9d4f48d32c91f73952160f330c985c0b1fdf718400e593d4a64e21f353fe2acc61fa6758c25796cb0e6aa9b3df91d2d52f7d4c9c6b997e33e277a694fd3c282f18eff1740acf7d99730b6f96c1604314531928ca9ce27411fda3d3ca2835f5e1134c01254928ca27ed5356d780a79a69ac8a1495b94cd0e9aa2f01df3868368ef1558f1bc2ea7b29040e452c37e9b068b8b0534d8a4b2041bee3327c1b49676063058f032be24fc976c078b2f60831b04d6c13f8be1d40717575b399beb667c21329b1978271a7b627035932fa803f14eff685f9f6815b9cfd64bc7d05d19ff0786a016323ef701e6da570cddabc7d2ba3b5ac21ed7c4dfe5ec24de5459eb604a801d98e15cc644223fd3b4c7e00269dfa33fc8db909c2cdf0f40e9c7e67d1d1ac4f2da3af4e6e435faa20b40f198a50f47d87b3ede7a5fd1d52243f8411439461c16224f4fbb21180031fefec1168e2f3fcc7fd936c52dfa124a84c2cd77536b54fa2816f34cb2a446740435d45e6934301177f01e79c97b4fd44d620c6104349f845624fe7cc10499904175f5b635c9c3c165b571509d25f5b9deaa6c7db25b6d610555080519c1268231235971a70b45657b5e72a585aa0863f4af92efeca591acdd86c1824add8fc95765b6b258d5d96ab33b9052cf0e03cf3410abe9fe068057559cb5685e19b373e1a4b32198a05b143f877ae316e6a7f6e514669f96e6621707df7de1f0fd0e6a138f4c1dd8e8c67ea6396f555b50e56b39afb8571e8ac8c732113d405a84af1bf8ce89f478937ca93d3eec8b3b15263b4367c05aad5b9eeda2ef606f73ca4c71977cc01693ccd9429c75b2f53b33509e693122e7aed0e8ef0d4a23d2d8f362379390eff643c54dfe7bf7a707f12192c7da1dbbc0097fc83a1b85837b29d286fb96e145df24ab59afb8a3471083731f2623d033d4f07eb1098426374439639f290739a3e67f1f1674e1c904beadec253105daf5d23d2ea5cce62076ad436d1ad8d1040291dac6d9fc6062bc7e0f26a4ec23ef548d55ab358f88075082aabf1c5b444616a85201c590cb51a8d5d232b27e157f206c1ccc2e5b115d149f564abb51befc8cb6a772acf8d6692e10abefbaebf2369c492313cb5da82f85d109fcc2673a28b858f74cc96bfe42b3face9adf22143da6a5b37cfa17b06c2117fb8b4aed2a947a1633e120d7c8a11a0405504fe9261c728e0b716311fdb29eb32201e2196c270882592039bf2b56db0fbe32cf25859c1c5e01e62ffe360ecb4ad167a60b6f8920369e7f357d828a563592cbfc0fe786ead0894d00c82b1aa9ae7a441b8ae963d290af8ceb9e78a07fc76861088578c0e2b6ee3777739bf2aa1ceb5fe5d4b6f4b6a49ac32763d9053636caf3ddef56f853b396c7c3234bf14918b994508cd9e1fab5b1546ffe28a1a756067deebdf121dc72852db458dbfa226145d75e01ab67c91239cd1a326e7d76e0becbe8db6b978ae871bc2538b0b9d532cb3cad9b0ac46d3486637c92b28aa3c9e27a59ca5445a5c12201f6180955e665c319bd4659ad92beea2335291bd18acb861838b1d88dcae028535db3145d76524bac2ac507fe8b03af1499bfe48b564dfa70a53ee5fd8167a8e036f542d5ea02bf5191531c2ea8c7f620a0742723fee0736bfab08b79b455946a3339005c95f92b142b8ba9897ca69af81f83c75915d1790c160609a4a4124bdf533dcd94517e3e348c37d33b2686c741e6e9dc2067370e6166de8f644d60078e08cbf3fb677309c0b5ef0f2eb4d18331a3185b4d45e76ea6a6892afeb692cbf7a2aa1a825cac20aca786b135994850676a10bdeeb6f4a3214ab26fcf8fe1b5f8bb9665f9dcfb90a12fdb5a111d397c4a99fa72beda1ccf2ed511f508e77d087b1d79f5a44e7c44053e9a51741819902c33ce7cf9de0f6a8db069602d8ac025d21088fa8ebcd7ade0cb7447c5dfa8271085354482831ab00f010cf7ad99fdd6f48d1865524af34bc27600566b268a5c86f98047830e4d8675ddd447197ceebd51f04946aae4997acdaf6eb56073a7047ad52997e02966aaa05881d7919d87a75961258dd52eb9f3d16eb96decc135c58d57b084495c1a1ff5ec27106f8145b1aede6134406242310004e90fd75a8c350920a148226660076099f4ab1ee5e5c7faa048d782510f37e1440e6d78c6a0ff63e8efc5229198aad893d0ffc681797a185295959eb800a72e425d1ae3fb78d02ef64587719b52df86aa42d6581c46b3a622457f543066e9c782eae786bc6969dceea8db078680eb4a00acd8d73d13d275bcd5e6cebc5088842eb697082cc023fae1ec2ec71ac6685d68a153864785a94eff30f38200e398f52ade43729e167277c16b9063be0330d34d9038c423592a60ef02a040a00a3e26c06414c51dadae31f1684fd12867d051e89477c4ccc7874c513c414c5799fcad051250d79a4fb8d6e2c4b1856ab765aa76f2b01ee5b06289266b4e7a2e835d9b8a4b57094d6206c9d24cd1cef31e4cd17486e9d37aa5702906a32082cf7d17163fba3f9007ea5f933753b3a172f87b400380024a134d3800cf6a4ec0c5bb764d1f1c90bd7651def9b246054442c3e563b97eedd901298f2fe3872d614a785ec7c48fa4d53205ff8774cc6596cf8ca0bd9aae7b79a1212f5029b4bd18da56ec25910916363dd1cc88ac68decd91b9d4a5eeb9e1f5115e3da012989c3132a23ad4dc51213c4a40b482f5c63195b5ca941ac6867ddaffa0c3e59b38fefbac2ea49f0a37b96609f2fad16d4443ce2e03b13c5acd1d43f678f546615fb0ab8b188cbdcb11ab44dc9524a05fbfe050a41828ed1402692740f93d161a1a4819ee3f602a948a289b24d2b8227d3fd5b6e631b479622dc5a5581198a8c16564f626e8a6b13d632cc9e3f455670b29cfe5f3656858d1634c734c2708c7c442b4a0c886ca426ebc791ed5f10dea074ea1a4a9e3eccf841b681ed3c830cdea55f92ee3c1fcbb77100bd3b0da95cdb6ac6d1b153a1d3a3af169dd57888c1abde007c8c32b12d1426ba06c106e923cb25d4d991f58290b732a941038016b9128928b9b8601ebd15b0517d1ace271eaef97b233f4f567255500a1a680bb05747eff7d51eb39350bd214ecee7a3692ed39f3470f63522c951af37a11bf5c6add48ee994ff1c1a264170a7f6df465ee4447e5dab11380e92a08d3913e05b88fadcad6aea2a7a7d340e02463d2486654b288c544aa2d1bdc58d59b355a0af5de14c0bf0332dc39e7426e77d7d90b2a6220777e280aecb1d2b0ea3a64c522c359cc867f3e4332cb87af805dd7846040d0d91695751861eb88492b3c23714b8ca4cac0da6e85882b04deb2afdf0a83b2375e2b597f657b86fabcc1c3f27f9d34106d7309e2112011ed8905248ebebf2d0f812f676b72133aa371d9d990b8898f35ba25bf48c91672aa83ff3634ae045cfa321dc5364ef9c7826d685d04630b3869b6af6a361af25562b92e6c72cf46093778836a629dd8317d168e46254645cf10a499cda72ea4bd0982b67b2227865a88a9823a9019a71429e2d086442eb44abc39a1b7d41f48ee7dfe7ff6ad1ea58bbac9aea75fec28dce18cfe66baa6b6304716fe574e9b3326d423bcc811457b9ac6e236201c2a407f7ca640a6bc9e8f413c57aff1aaff5b056da282bbe4e3458489573451aed40fa078ab0324b9de47a46780cbc93b476bdcefa9ae73d7d83b688a5bda268ca22ab135942a37bb84905c2264814b70746f7391efaaa58c68be3981ec99b91786439b5d600d9dfc7457c3a46585371285a5f427843fc11fb6e8ae8a648a4e7635a9920c46129077c8aec7cdb8898cd26201d394270e8b0f8d9c885e6a7fd36a50b38c3016d2efffc9e376d050abd501e0547cd864a64d48206a0d26a5af601e897c893aeb0b08775d425aa59a5fc4b714b5494510835a6a8274e9f1d897581ba75f33bc06c09e2efda632462cb62b5641137595de6957ca6c8e10f55d84495f43ecc5fab44569dcaad4e0372b3afb5d5e62393a5332498593690b8d12b9d28641672fe1d87faeb30aa504e66b84be317b9085d7ec810146f0fce85e4129ffb2990a25419692cf7f02d01750d22d7b3e499daf72e93313d3eda7b27aab39dd45e32cf1395bd9fbbd599e714fc34677f0947b480d5d58e0aaff8a4d0305f2331356f5ab959dbb9de89f06618a99689e4543248a724c9cacc3bb41f0c9e08b8316e1c655885ac3dfcc558644d7f4b05c43c927a1ad544f790568919860d9536929a14551555930e70fb4922e6a3a3da203e98165b1823a9ba1155cfc94d29ee8733f380a51cae805ca842eba4a6b60e5c21899239bb5dad03cfbf7684fb994274465adec22d56140d04ab1440d38ad2dafa5ffb9aff5b9be20c5930071d932f920c8e67b565b26acdc505c6ddde557feff8b289228aec2429f76d6208a38af56604db22d180bac53d3296856a3f0f09eccdee4c2aed4085f638287bf08ca8a3eecf5aa57ec697c931f83353c8510518990d0dba1827a8019ebf89aea40ee55ca43bdfed096a352617903421565f6deef9e7346e1aa2376d7ff0348b120b24149d64dfbf29eb91731c464300f6df69534e14452fa6389f2ea009f09dc63ab5b1ef3acfb189ff2bb106b9d138af7db23e29b93b5681ce903adb30f3e0f5b486234ad128f8240d5990a9a9954ccd2a01ee34bf260b7a43c64757004cc65bd96878b94d13c090c361c4aa51e7cbc1719c5967e5781ac4f04a10c390faa85008d0b46f79d03143d400177b97bd095853e372b6081408e6d56414437ca058d0e361f131dc58ee9eba0222e3f1c7d1cb8937ea62faab98fd58f655d121aecd745aefe8a77c26b7a3153e28642a95d3598ae0e07636d554d82313771fe79e348fdd34c54e0c8cd3351abf992a2b6e832899a34aecdc7207569328d3cebf08d1a36bad341fa1590d999c1964086b3311841f1ad97529a04fdda8664592df296525089f5bdba32e1edb133341b2fdbee6e9976fea42ecd65142a4b36ac9057fdb1afa14abc6b4d2430e1c976e61f2e06431c7e060ad0c07b6084c47009710656a06d2fd6e67ba93fb56581820bc3f5e8941b286d3d1dc43df7486e5e0a24007f5acc782caee05e1eff308a709b9c30f19bc3ab4e3615f648ce3ca44da713b4eda5239e5e05728a1e531d333ccde16703c7500e32eca5a8b93a352fe53d10e548821e2eb20f5085


/-- Left rotation of a little-endian `k`-digit list, as a map on values (`pw = 10^(k-1)`). -/
def rho (pw v : ℕ) : ℕ := v / 10 + v % 10 * pw

/-- `v > 21700` shares a factor with `M`. -/
def tst (M v : ℕ) : Bool := Nat.blt 21700 v && !(Nat.beq (Nat.gcd v M) 1)

/-- One of `n` successive rotations of `v` passes `tst M`. -/
def anyRot (pw M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, v => tst M v || anyRot pw M n (rho pw v)

def leafOk (k pw v : ℕ) : Bool := anyRot pw M1 k v || anyRot pw M2 k v

/-- Every digit string over `ds` of length `n`, placed above `base` at scale `p`, gives a good leaf. -/
def chk (k pw : ℕ) (ds : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, base, _ => leafOk k pw base
  | n + 1, base, p => ds.all (fun d => chk k pw ds n (base + d * p) (10 * p))

lemma chk_cons (k pw : ℕ) (ds : List ℕ) (n base p : ℕ)
    (h : ∀ d ∈ ds, chk k pw ds n (base + d * p) (10 * p) = true) :
    chk k pw ds (n + 1) base p = true := by
  simp only [chk, List.all_eq_true]
  exact h

lemma tst_sound {M v : ℕ} (hM : M ∣ Nat.factorial 21700) (h : tst M v = true) : ¬ v.Prime := by
  intro hp
  simp only [tst, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  have h2 : Nat.gcd v M ≠ 1 := by
    intro h3
    rw [h3] at h
    simp at h
  rcases Nat.coprime_or_dvd_of_prime hp M with hc | hd
  · exact h2 hc
  · have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hM)
    omega

lemma rotate_one_val (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (hne : l ≠ []) :
    Nat.ofDigits 10 (l.rotate 1) = rho (10 ^ (l.length - 1)) (Nat.ofDigits 10 l) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a < 10 := hl a (by simp)
  simp only [List.rotate_cons_succ, List.rotate_zero, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_nil, List.length_cons, rho, Nat.add_sub_cancel]
  have h1 : (a + 10 * Nat.ofDigits 10 t) / 10 = Nat.ofDigits 10 t := by omega
  have h2 : (a + 10 * Nat.ofDigits 10 t) % 10 = a := by omega
  rw [h1, h2]
  push_cast
  ring

lemma anyRot_sound (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (hne : l ≠ []) {M : ℕ}
    (hM : M ∣ Nat.factorial 21700) :
    ∀ n v j, anyRot (10 ^ (l.length - 1)) M n v = true → v = Nat.ofDigits 10 (l.rotate j) →
      ∃ i, ¬ (Nat.ofDigits 10 (l.rotate i)).Prime := by
  intro n
  induction n with
  | zero => intro v j h; simp [anyRot] at h
  | succ n ih =>
    intro v j h hv
    simp only [anyRot, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨j, hv ▸ tst_sound hM h⟩
    · refine ih _ (j + 1) h ?_
      have hl' : ∀ d ∈ l.rotate j, d < 10 := fun d hd => hl d (List.mem_rotate.1 hd)
      have hne' : l.rotate j ≠ [] := by simpa [List.rotate_eq_nil_iff] using hne
      rw [hv, ← List.rotate_rotate, rotate_one_val _ hl' hne', List.length_rotate]

lemma M1_dvd : M1 ∣ Nat.factorial 21700 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
lemma M2_dvd : M2 ∣ Nat.factorial 21700 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

lemma leaf_sound (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (hne : l ≠ [])
    (h : leafOk l.length (10 ^ (l.length - 1)) (Nat.ofDigits 10 l) = true) :
    ∃ i, ¬ (Nat.ofDigits 10 (l.rotate i)).Prime := by
  simp only [leafOk, Bool.or_eq_true] at h
  rcases h with h | h
  · exact anyRot_sound l hl hne M1_dvd _ _ 0 h (by simp)
  · exact anyRot_sound l hl hne M2_dvd _ _ 0 h (by simp)

lemma chk_sound (k pw : ℕ) (ds : List ℕ) :
    ∀ n base p, chk k pw ds n base p = true → ∀ t : List ℕ, t.length = n →
      (∀ d ∈ t, d ∈ ds) → leafOk k pw (base + p * Nat.ofDigits 10 t) = true := by
  intro n
  induction n with
  | zero =>
    intro base p h t ht _
    rw [List.length_eq_zero_iff.mp ht]
    simpa [chk] using h
  | succ n ih =>
    intro base p h t ht hds
    cases t with
    | nil => simp at ht
    | cons d t' =>
      simp only [chk, List.all_eq_true] at h
      have := ih _ _ (h d (hds d (by simp))) t' (by simpa using ht)
        (fun x hx => hds x (by simp [hx]))
      convert this using 2
      simp only [Nat.ofDigits_cons]
      ring

/-- All digits of a circular prime with at least two digits lie in `{1,3,7,9}`. -/
lemma digits_good (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (hlen : 2 ≤ l.length)
    (hc : ∀ i, (Nat.ofDigits 10 (l.rotate i)).Prime) :
    ∀ d ∈ l, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hne : l.rotate j ≠ [] := by
    intro h
    rw [List.rotate_eq_nil_iff] at h
    simp [h] at hlen
  obtain ⟨a, t, hr⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = l[j] := by
    have h0 : (l.rotate j)[0]'(by simp [List.length_rotate]; omega) = l[j] := by
      rw [List.getElem_rotate]
      congr 1
      simp [Nat.mod_eq_of_lt hj]
    simp only [hr, List.getElem_cons_zero] at h0
    exact h0
  have hlt : a < 10 := by rw [ha]; exact hl _ (List.getElem_mem _)
  have htl : t.length + 1 = l.length := by
    have := congrArg List.length hr
    simp [List.length_rotate] at this
    omega
  have P1 := hc j
  have P2 := hc (j + 1)
  rw [hr] at P1
  rw [← List.rotate_rotate, hr] at P2
  simp only [List.rotate_cons_succ, List.rotate_zero, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_nil] at P1 P2
  push_cast at P1 P2
  rw [← ha]
  set x := Nat.ofDigits 10 t
  have hpos : 1 ≤ t.length := by omega
  have hpow : 10 ∣ 10 ^ t.length := dvd_pow_self 10 (by omega)
  by_contra hbad
  have key : (2 ∣ a + 10 * x ∧ a % 2 = 0) ∨ (5 ∣ a + 10 * x ∧ a = 5) := by omega
  rcases key with ⟨h2, hae⟩ | ⟨h5, hae⟩
  · rcases P1.eq_one_or_self_of_dvd 2 h2 with h | h
    · omega
    · have hx : x = 0 := by omega
      have ha2 : a = 2 := by omega
      rw [hx, ha2] at P2
      have : 2 ∣ 0 + 10 ^ t.length * (2 + 10 * 0) := ⟨10 ^ t.length, by ring⟩
      rcases P2.eq_one_or_self_of_dvd 2 this with h' | h'
      · omega
      · obtain ⟨c, hc⟩ := hpow
        rw [hc] at h'
        omega
  · rcases P1.eq_one_or_self_of_dvd 5 h5 with h | h
    · omega
    · have hx : x = 0 := by omega
      rw [hx, hae] at P2
      have : 5 ∣ 0 + 10 ^ t.length * (5 + 10 * 0) := ⟨10 ^ t.length, by ring⟩
      rcases P2.eq_one_or_self_of_dvd 5 this with h' | h'
      · omega
      · obtain ⟨c, hc⟩ := hpow
        rw [hc] at h'
        omega

set_option maxRecDepth 100000 in
theorem f1 : chk 7 1000000 [1, 3, 7, 9] 6 9 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f2 : chk 7 1000000 [1, 3, 7] 6 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f3 : chk 7 1000000 [1, 3] 6 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f4 : chk 7 1000000 [1] 6 1 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f5 : chk 8 10000000 [1, 3, 7, 9] 7 9 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f6 : chk 8 10000000 [1, 3, 7] 7 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f7 : chk 8 10000000 [1, 3] 7 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f8 : chk 8 10000000 [1] 7 1 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f9 : chk 9 100000000 [1, 3, 7, 9] 8 9 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f10 : chk 9 100000000 [1, 3, 7] 8 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f11 : chk 9 100000000 [1, 3] 8 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f12 : chk 9 100000000 [1] 8 1 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f13 : chk 10 1000000000 [1, 3, 7, 9] 8 19 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f14 : chk 10 1000000000 [1, 3, 7, 9] 8 39 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f15 : chk 10 1000000000 [1, 3, 7, 9] 8 79 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f16 : chk 10 1000000000 [1, 3, 7, 9] 8 99 100 = true := by decide +kernel

theorem f17 : chk 10 1000000000 [1, 3, 7, 9] 9 9 10 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f13
  · exact f14
  · exact f15
  · exact f16

set_option maxRecDepth 100000 in
theorem f18 : chk 10 1000000000 [1, 3, 7] 9 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f19 : chk 10 1000000000 [1, 3] 9 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f20 : chk 10 1000000000 [1] 9 1 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f21 : chk 11 10000000000 [1, 3, 7, 9] 8 119 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f22 : chk 11 10000000000 [1, 3, 7, 9] 8 319 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f23 : chk 11 10000000000 [1, 3, 7, 9] 8 719 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f24 : chk 11 10000000000 [1, 3, 7, 9] 8 919 1000 = true := by decide +kernel

theorem f25 : chk 11 10000000000 [1, 3, 7, 9] 9 19 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f21
  · exact f22
  · exact f23
  · exact f24

set_option maxRecDepth 100000 in
theorem f26 : chk 11 10000000000 [1, 3, 7, 9] 8 139 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f27 : chk 11 10000000000 [1, 3, 7, 9] 8 339 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f28 : chk 11 10000000000 [1, 3, 7, 9] 8 739 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f29 : chk 11 10000000000 [1, 3, 7, 9] 8 939 1000 = true := by decide +kernel

theorem f30 : chk 11 10000000000 [1, 3, 7, 9] 9 39 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f26
  · exact f27
  · exact f28
  · exact f29

set_option maxRecDepth 100000 in
theorem f31 : chk 11 10000000000 [1, 3, 7, 9] 8 179 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f32 : chk 11 10000000000 [1, 3, 7, 9] 8 379 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f33 : chk 11 10000000000 [1, 3, 7, 9] 8 779 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f34 : chk 11 10000000000 [1, 3, 7, 9] 8 979 1000 = true := by decide +kernel

theorem f35 : chk 11 10000000000 [1, 3, 7, 9] 9 79 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f31
  · exact f32
  · exact f33
  · exact f34

set_option maxRecDepth 100000 in
theorem f36 : chk 11 10000000000 [1, 3, 7, 9] 8 199 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f37 : chk 11 10000000000 [1, 3, 7, 9] 8 399 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f38 : chk 11 10000000000 [1, 3, 7, 9] 8 799 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f39 : chk 11 10000000000 [1, 3, 7, 9] 8 999 1000 = true := by decide +kernel

theorem f40 : chk 11 10000000000 [1, 3, 7, 9] 9 99 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f36
  · exact f37
  · exact f38
  · exact f39

theorem f41 : chk 11 10000000000 [1, 3, 7, 9] 10 9 10 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f25
  · exact f30
  · exact f35
  · exact f40

set_option maxRecDepth 100000 in
theorem f42 : chk 11 10000000000 [1, 3, 7] 10 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f43 : chk 11 10000000000 [1, 3] 10 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f44 : chk 11 10000000000 [1] 10 1 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f45 : chk 12 100000000000 [1, 3, 7, 9] 8 1119 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f46 : chk 12 100000000000 [1, 3, 7, 9] 8 3119 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f47 : chk 12 100000000000 [1, 3, 7, 9] 8 7119 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f48 : chk 12 100000000000 [1, 3, 7, 9] 8 9119 10000 = true := by decide +kernel

theorem f49 : chk 12 100000000000 [1, 3, 7, 9] 9 119 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f45
  · exact f46
  · exact f47
  · exact f48

set_option maxRecDepth 100000 in
theorem f50 : chk 12 100000000000 [1, 3, 7, 9] 8 1319 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f51 : chk 12 100000000000 [1, 3, 7, 9] 8 3319 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f52 : chk 12 100000000000 [1, 3, 7, 9] 8 7319 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f53 : chk 12 100000000000 [1, 3, 7, 9] 8 9319 10000 = true := by decide +kernel

theorem f54 : chk 12 100000000000 [1, 3, 7, 9] 9 319 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f50
  · exact f51
  · exact f52
  · exact f53

set_option maxRecDepth 100000 in
theorem f55 : chk 12 100000000000 [1, 3, 7, 9] 8 1719 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f56 : chk 12 100000000000 [1, 3, 7, 9] 8 3719 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f57 : chk 12 100000000000 [1, 3, 7, 9] 8 7719 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f58 : chk 12 100000000000 [1, 3, 7, 9] 8 9719 10000 = true := by decide +kernel

theorem f59 : chk 12 100000000000 [1, 3, 7, 9] 9 719 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f55
  · exact f56
  · exact f57
  · exact f58

set_option maxRecDepth 100000 in
theorem f60 : chk 12 100000000000 [1, 3, 7, 9] 8 1919 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f61 : chk 12 100000000000 [1, 3, 7, 9] 8 3919 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f62 : chk 12 100000000000 [1, 3, 7, 9] 8 7919 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f63 : chk 12 100000000000 [1, 3, 7, 9] 8 9919 10000 = true := by decide +kernel

theorem f64 : chk 12 100000000000 [1, 3, 7, 9] 9 919 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f60
  · exact f61
  · exact f62
  · exact f63

theorem f65 : chk 12 100000000000 [1, 3, 7, 9] 10 19 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f49
  · exact f54
  · exact f59
  · exact f64

set_option maxRecDepth 100000 in
theorem f66 : chk 12 100000000000 [1, 3, 7, 9] 8 1139 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f67 : chk 12 100000000000 [1, 3, 7, 9] 8 3139 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f68 : chk 12 100000000000 [1, 3, 7, 9] 8 7139 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f69 : chk 12 100000000000 [1, 3, 7, 9] 8 9139 10000 = true := by decide +kernel

theorem f70 : chk 12 100000000000 [1, 3, 7, 9] 9 139 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f66
  · exact f67
  · exact f68
  · exact f69

set_option maxRecDepth 100000 in
theorem f71 : chk 12 100000000000 [1, 3, 7, 9] 8 1339 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f72 : chk 12 100000000000 [1, 3, 7, 9] 8 3339 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f73 : chk 12 100000000000 [1, 3, 7, 9] 8 7339 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f74 : chk 12 100000000000 [1, 3, 7, 9] 8 9339 10000 = true := by decide +kernel

theorem f75 : chk 12 100000000000 [1, 3, 7, 9] 9 339 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f71
  · exact f72
  · exact f73
  · exact f74

set_option maxRecDepth 100000 in
theorem f76 : chk 12 100000000000 [1, 3, 7, 9] 8 1739 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f77 : chk 12 100000000000 [1, 3, 7, 9] 8 3739 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f78 : chk 12 100000000000 [1, 3, 7, 9] 8 7739 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f79 : chk 12 100000000000 [1, 3, 7, 9] 8 9739 10000 = true := by decide +kernel

theorem f80 : chk 12 100000000000 [1, 3, 7, 9] 9 739 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f76
  · exact f77
  · exact f78
  · exact f79

set_option maxRecDepth 100000 in
theorem f81 : chk 12 100000000000 [1, 3, 7, 9] 8 1939 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f82 : chk 12 100000000000 [1, 3, 7, 9] 8 3939 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f83 : chk 12 100000000000 [1, 3, 7, 9] 8 7939 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f84 : chk 12 100000000000 [1, 3, 7, 9] 8 9939 10000 = true := by decide +kernel

theorem f85 : chk 12 100000000000 [1, 3, 7, 9] 9 939 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f81
  · exact f82
  · exact f83
  · exact f84

theorem f86 : chk 12 100000000000 [1, 3, 7, 9] 10 39 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f70
  · exact f75
  · exact f80
  · exact f85

set_option maxRecDepth 100000 in
theorem f87 : chk 12 100000000000 [1, 3, 7, 9] 8 1179 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f88 : chk 12 100000000000 [1, 3, 7, 9] 8 3179 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f89 : chk 12 100000000000 [1, 3, 7, 9] 8 7179 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f90 : chk 12 100000000000 [1, 3, 7, 9] 8 9179 10000 = true := by decide +kernel

theorem f91 : chk 12 100000000000 [1, 3, 7, 9] 9 179 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f87
  · exact f88
  · exact f89
  · exact f90

set_option maxRecDepth 100000 in
theorem f92 : chk 12 100000000000 [1, 3, 7, 9] 8 1379 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f93 : chk 12 100000000000 [1, 3, 7, 9] 8 3379 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f94 : chk 12 100000000000 [1, 3, 7, 9] 8 7379 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f95 : chk 12 100000000000 [1, 3, 7, 9] 8 9379 10000 = true := by decide +kernel

theorem f96 : chk 12 100000000000 [1, 3, 7, 9] 9 379 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f92
  · exact f93
  · exact f94
  · exact f95

set_option maxRecDepth 100000 in
theorem f97 : chk 12 100000000000 [1, 3, 7, 9] 8 1779 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f98 : chk 12 100000000000 [1, 3, 7, 9] 8 3779 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f99 : chk 12 100000000000 [1, 3, 7, 9] 8 7779 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f100 : chk 12 100000000000 [1, 3, 7, 9] 8 9779 10000 = true := by decide +kernel

theorem f101 : chk 12 100000000000 [1, 3, 7, 9] 9 779 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f97
  · exact f98
  · exact f99
  · exact f100

set_option maxRecDepth 100000 in
theorem f102 : chk 12 100000000000 [1, 3, 7, 9] 8 1979 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f103 : chk 12 100000000000 [1, 3, 7, 9] 8 3979 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f104 : chk 12 100000000000 [1, 3, 7, 9] 8 7979 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f105 : chk 12 100000000000 [1, 3, 7, 9] 8 9979 10000 = true := by decide +kernel

theorem f106 : chk 12 100000000000 [1, 3, 7, 9] 9 979 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f102
  · exact f103
  · exact f104
  · exact f105

theorem f107 : chk 12 100000000000 [1, 3, 7, 9] 10 79 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f91
  · exact f96
  · exact f101
  · exact f106

set_option maxRecDepth 100000 in
theorem f108 : chk 12 100000000000 [1, 3, 7, 9] 8 1199 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f109 : chk 12 100000000000 [1, 3, 7, 9] 8 3199 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f110 : chk 12 100000000000 [1, 3, 7, 9] 8 7199 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f111 : chk 12 100000000000 [1, 3, 7, 9] 8 9199 10000 = true := by decide +kernel

theorem f112 : chk 12 100000000000 [1, 3, 7, 9] 9 199 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f108
  · exact f109
  · exact f110
  · exact f111

set_option maxRecDepth 100000 in
theorem f113 : chk 12 100000000000 [1, 3, 7, 9] 8 1399 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f114 : chk 12 100000000000 [1, 3, 7, 9] 8 3399 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f115 : chk 12 100000000000 [1, 3, 7, 9] 8 7399 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f116 : chk 12 100000000000 [1, 3, 7, 9] 8 9399 10000 = true := by decide +kernel

theorem f117 : chk 12 100000000000 [1, 3, 7, 9] 9 399 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f113
  · exact f114
  · exact f115
  · exact f116

set_option maxRecDepth 100000 in
theorem f118 : chk 12 100000000000 [1, 3, 7, 9] 8 1799 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f119 : chk 12 100000000000 [1, 3, 7, 9] 8 3799 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f120 : chk 12 100000000000 [1, 3, 7, 9] 8 7799 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f121 : chk 12 100000000000 [1, 3, 7, 9] 8 9799 10000 = true := by decide +kernel

theorem f122 : chk 12 100000000000 [1, 3, 7, 9] 9 799 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f118
  · exact f119
  · exact f120
  · exact f121

set_option maxRecDepth 100000 in
theorem f123 : chk 12 100000000000 [1, 3, 7, 9] 8 1999 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f124 : chk 12 100000000000 [1, 3, 7, 9] 8 3999 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f125 : chk 12 100000000000 [1, 3, 7, 9] 8 7999 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f126 : chk 12 100000000000 [1, 3, 7, 9] 8 9999 10000 = true := by decide +kernel

theorem f127 : chk 12 100000000000 [1, 3, 7, 9] 9 999 1000 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f123
  · exact f124
  · exact f125
  · exact f126

theorem f128 : chk 12 100000000000 [1, 3, 7, 9] 10 99 100 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f112
  · exact f117
  · exact f122
  · exact f127

theorem f129 : chk 12 100000000000 [1, 3, 7, 9] 11 9 10 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact f65
  · exact f86
  · exact f107
  · exact f128

set_option maxRecDepth 100000 in
theorem f130 : chk 12 100000000000 [1, 3, 7] 10 17 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f131 : chk 12 100000000000 [1, 3, 7] 10 37 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f132 : chk 12 100000000000 [1, 3, 7] 10 77 100 = true := by decide +kernel

theorem f133 : chk 12 100000000000 [1, 3, 7] 11 7 10 = true := by
  apply chk_cons
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact f130
  · exact f131
  · exact f132

set_option maxRecDepth 100000 in
theorem f134 : chk 12 100000000000 [1, 3] 11 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem f135 : chk 12 100000000000 [1] 11 1 10 = true := by decide +kernel

lemma core (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (hne : l ≠ [])
    (hcall : ∀ i, (Nat.ofDigits 10 (l.rotate i)).Prime) (m : ℕ) (ds : List ℕ) (hm : m ∈ l)
    (hds : ∀ d ∈ l, d ∈ ds)
    (hchk : chk l.length (10 ^ (l.length - 1)) ds (l.length - 1) m 10 = true) : False := by
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
  have hne' : l.rotate j ≠ [] := by simpa [List.rotate_eq_nil_iff] using hne
  obtain ⟨a, t, hr⟩ := List.exists_cons_of_ne_nil hne'
  have ha : a = m := by
    have h0 : (l.rotate j)[0]'(by simp [List.length_rotate]; exact List.length_pos_of_ne_nil hne)
        = l[j] := by
      rw [List.getElem_rotate]
      congr 1
      simp [Nat.mod_eq_of_lt hj]
    simp only [hr, List.getElem_cons_zero] at h0
    rw [h0, hjm]
  have htl : t.length = l.length - 1 := by
    have := congrArg List.length hr
    simp [List.length_rotate] at this
    omega
  have hleaf := chk_sound _ _ ds _ m 10 hchk t htl
    (fun d hd => hds d (List.mem_rotate.1 (by rw [hr]; exact List.mem_cons_of_mem _ hd)))
  have hv : Nat.ofDigits 10 (l.rotate j) = m + 10 * Nat.ofDigits 10 t := by
    rw [hr, Nat.ofDigits_cons, ha]
  obtain ⟨i, hi⟩ := leaf_sound (l.rotate j) (fun d hd => hl d (List.mem_rotate.1 hd)) hne'
    (by rw [List.length_rotate, hv]; exact hleaf)
  rw [List.rotate_rotate] at hi
  exact hi (hcall _)

theorem no_circ (p : ℕ) (hc : IsCircularPrime p) (h7 : 7 ≤ (Nat.digits 10 p).length)
    (h12 : (Nat.digits 10 p).length ≤ 12) : False := by
  set l := Nat.digits 10 p with hl_def
  have hl : ∀ d ∈ l, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hne : l ≠ [] := by
    intro h
    rw [h] at h7
    simp at h7
  have hcall : ∀ i, (Nat.ofDigits 10 (l.rotate i)).Prime := by
    intro i
    rw [← List.rotate_mod]
    exact hc _ (Nat.mod_lt _ (List.length_pos_of_ne_nil hne))
  have hgood := digits_good l hl (by omega) hcall
  have key : ∀ m ds, m ∈ l → (∀ d ∈ l, d ∈ ds) →
      chk l.length (10 ^ (l.length - 1)) ds (l.length - 1) m 10 = true → False :=
    fun m ds hm hds hchk => core l hl hne hcall m ds hm hds hchk
  have hk : l.length = 7 ∨ l.length = 8 ∨ l.length = 9 ∨ l.length = 10 ∨ l.length = 11 ∨
      l.length = 12 := by omega
  by_cases h9 : 9 ∈ l
  · apply key 9 [1, 3, 7, 9] h9 (fun d hd => by rcases hgood d hd with h | h | h | h <;> simp [h])
    rcases hk with hk | hk | hk | hk | hk | hk <;> rw [hk]
    · exact f1
    · exact f5
    · exact f9
    · exact f17
    · exact f41
    · exact f129
  by_cases h7' : 7 ∈ l
  · apply key 7 [1, 3, 7] h7' (fun d hd => by
      rcases hgood d hd with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · subst h; exact absurd hd h9)
    rcases hk with hk | hk | hk | hk | hk | hk <;> rw [hk]
    · exact f2
    · exact f6
    · exact f10
    · exact f18
    · exact f42
    · exact f133
  by_cases h3 : 3 ∈ l
  · apply key 3 [1, 3] h3 (fun d hd => by
      rcases hgood d hd with h | h | h | h
      · simp [h]
      · simp [h]
      · subst h; exact absurd hd h7'
      · subst h; exact absurd hd h9)
    rcases hk with hk | hk | hk | hk | hk | hk <;> rw [hk]
    · exact f3
    · exact f7
    · exact f11
    · exact f19
    · exact f43
    · exact f134
  have h1 : 1 ∈ l := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil l hne
    rcases hgood d hd with h | h | h | h
    · subst h; exact hd
    · subst h; exact absurd hd h3
    · subst h; exact absurd hd h7'
    · subst h; exact absurd hd h9
  apply key 1 [1] h1 (fun d hd => by
    rcases hgood d hd with h | h | h | h
    · simp [h]
    · subst h; exact absurd hd h3
    · subst h; exact absurd hd h7'
    · subst h; exact absurd hd h9)
  rcases hk with hk | hk | hk | hk | hk | hk <;> rw [hk]
  · exact f4
  · exact f8
  · exact f12
  · exact f20
  · exact f44
  · exact f135

end OMA.A204844Circ

theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1_H2_R1.H1 := by
  intro p hc h7 h12
  exact OMA.A204844Circ.no_circ p hc h7 h12
