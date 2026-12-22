import OMAReductions.R_oeis_a211165_R1

open OMA.S_oeis_a211165 Finset

-- Reading the divisors in descending order, the smaller divisors must cover
-- every sum up to one less than the next divisor.
private def complete : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ ds.sum + 1) && complete ds

private theorem complete_sums (ds : List ℕ) (hnd : ds.Nodup) (hc : complete ds = true)
    (k : ℕ) (hk : k ≤ ds.sum) : ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [complete, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hd, htail⟩ := List.nodup_cons.mp hnd
    have hsub : ds.toFinset ⊆ (d :: ds).toFinset := by
      intro v hv
      simp only [List.mem_toFinset] at hv ⊢
      exact List.mem_cons_of_mem _ hv
    by_cases hkle : k ≤ ds.sum
    · obtain ⟨s, hs, hsum⟩ := ih htail hc.2 k hkle
      exact ⟨s, hs.trans hsub, hsum⟩
    · have hdle : d ≤ k := by omega
      have hsmall : k - d ≤ ds.sum := by simp only [List.sum_cons] at hk; omega
      obtain ⟨s, hs, hsum⟩ := ih htail hc.2 (k - d) hsmall
      have hdout : d ∉ s := fun hh => hd (List.mem_toFinset.mp (hs hh))
      refine ⟨insert d s, insert_subset_iff.mpr ⟨by simp, hs.trans hsub⟩, ?_⟩
      rw [sum_insert hdout, hsum, Nat.add_sub_of_le hdle]

private def descendingDivisors (m : ℕ) : List ℕ :=
  (List.range' 1 m).reverse.filter (fun d => decide (d ∣ m))

private theorem descendingDivisors_toFinset {m : ℕ} (hm : 0 < m) :
    (descendingDivisors m).toFinset = m.divisors := by
  ext d
  simp only [descendingDivisors, List.mem_toFinset, List.mem_filter, List.mem_reverse,
    List.mem_range'_1, decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · intro h
    exact ⟨h.2, by omega⟩
  · intro h
    have hd0 := Nat.pos_of_dvd_of_pos h.1 hm
    have hdle := Nat.le_of_dvd hm h.1
    exact ⟨⟨by omega, by omega⟩, h.1⟩

private def practicalCheck (m : ℕ) : Bool :=
  decide (0 < m) && complete (descendingDivisors m)

private theorem practical_of_check {m : ℕ} (h : practicalCheck m = true) : Practical m := by
  simp only [practicalCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro k hk
  let ds := descendingDivisors m
  have hds : ds.Nodup :=
    List.Nodup.filter _ (List.nodup_reverse.mpr List.nodup_range')
  have hset : ds.toFinset = m.divisors := descendingDivisors_toFinset h.1
  have hsum : ds.sum = ∑ d ∈ m.divisors, d := by
    simpa [hset] using (List.sum_toFinset (id : ℕ → ℕ) hds).symm
  simpa only [hset] using complete_sums ds hds h.2 k (hsum ▸ hk)

private def firstPrimes : Array ℕ :=
  #[3, 127, 19, 89, 197, 41, 79, 31, 7, 1409, 521, 449, 701, 271, 17, 307]

private def firstPrime (i : ℕ) : ℕ := firstPrimes[i]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem firstPrimesChecked :
    ∀ i : Fin 16, (firstPrime i).Prime ∧ practicalCheck (firstPrime i - 1) = true ∧
      practicalCheck (firstPrime i + 1) = true := by
  decide +kernel

-- The factorial test lets the kernel check primality without trial division up to each square root.
private def trialProduct : ℕ := 0x72f97c62c1249eac15d7e3d3f543b60c784d1ca26d6875d24000000000000

private theorem trialProduct_eq : trialProduct = (55 : ℕ).factorial := by decide +kernel

private def fastPrime (n : ℕ) : Bool :=
  if n ≤ 55 then decide n.Prime else n.gcd trialProduct == 1

private theorem fastPrime_spec {n : ℕ} (hn : n < 56 ^ 2) :
    fastPrime n = true ↔ n.Prime := by
  by_cases hsmall : n ≤ 55
  · simp [fastPrime, hsmall]
  · rw [fastPrime, if_neg hsmall, beq_iff_eq, trialProduct_eq]
    change n.Coprime (55 : ℕ).factorial ↔ n.Prime
    constructor
    · intro hcop
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hdiv
      have hroot : n.sqrt < 56 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hn)
      have hg : d ∣ n.gcd (55 : ℕ).factorial :=
        Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (by omega))
      rw [show n.gcd (55 : ℕ).factorial = 1 from hcop] at hg
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)


-- Each 9-bit entry records the first-prime index and the Fibonacci index.
-- The low five bits give the Fibonacci index. Each word stores 64 entries.
private def witnessWords : Array ℕ := #[
  0x51180a090200c0200051014249039194809040188843028240803008008e09040188843029000803008008240040180e43029000803008000b000200c020002c000803008000200,
  0x588010200510c8240041240e4305900960603aa40a660200c02000282408030080016633098014460582410492210c824062f000e462528c10062210c0a090200c020023a8d4206,
  0x200c0200059304a06120300a090200c0200139309629140309409040a4482310880962903830166304018140c02880080300800160c12818482302824080300800420912ba44823,
  0x2210c824015a000e0c06b301006050300a400200c02000598c1a060508c0a090200c020005824566052918544c040a4500c2082410800390c4e40258180e0c029300803008000a20,
  0x108804a061208c0a090200c0200238b04a291208c1a09041b08843208b09629038301a66040188843028b0080300800162c12818482302824080300800164c128a44823068241029,
  0x168a4500c068241c6c36a244e2c16a00500c058b010600508c4220159240e26059304a061208c0a200200c0200340249680140301a2c338a4140c06998104922098162c129800e0c,
  0x2210c1c2c26a300e264413010061208c0a200200c0200069305a06140300a830200c0200070b05bac140301acc129b048230708057a905098164c128a44823070805680369a41c4c,
  0x69985c4932a24162c168a45ca906a8c9c6c24225100915ab0500c153309a8c051181c86041248826071004a800388c1a20508189069028240803008001a2c169b0500c3402410ac,
  0x66818140c02c000803008001ca625a30500c4428c4aa01208c1c0916d80ca26058b04a601208c1a20041b08843208b05a8c03aa494cc170191b030299808030080016631718014c6,
  0x800540f0413c884320824564f0393c8e0f1681814460283c0803008001c0f4083c0f060598c5c06140300a090200c020013b005b6035898944c040a44823108805ae9039a41a2c,
  0x598c5a6037098542c1293c1423068245c49329a4162c3093d4a465203c10292210c820915c3c0ea92383c5a06140300a660200c020005900c24f038981a09128184823028800803,
  0x12a30482310880962f14032880f338a5906f06999542f32898160f128bc480c108805c2f368bc4e661593cca26058b04a291208c1c2025ba50a694203cce8005030940f26924ca6f,
  0x39180aec0200c020002900080300800544c16818d68f02a0c0803008001c0f438bc500c0683cd429429bc1c83408bcd6266503c4acf12030422015ab0da69139305a29358999486,
  0x5900c24f039bc1a0926818da6f028b0080300800940f04124144306900562f03a25482c26818148f028240803008008e091593d16460683c106c2210c8209040bc0e430703d0206,
  0x170bcda261383c4a8c12030422012bbc482305880c2604589951431293c1423108805c2f569a4942c168bcdc6f5203c5ca0242bc1609258bc148f058b09a49621198266045308843,
  0x140300a830200c020007130202928099948612ab0482310880202f1403054ec08230d68f073b020ac08098544c128a4482310880ce29369a41c66168bc500c05930c229140304fe0,
  0x68b0204f05118e009040bc8843208b09a8003919100f040188843028240803008001a86080189046028240803008008240080bc0e460683c10062210c0a400200c02005803c2006,
  0x200c0200058b04a4f0508c42201712460690598c206052aa4940f26a80606f3402420e9182a416631718014460699810492210c1640269800ea92528c5c062430c0a090200c0200,
  0x1208c42200820060691503dd629050301cec27124a14f07298962f14031204c128a4482307024210f18098160f080a4480c1088010c91810c4e40080bc0e0c2550c4a061208c0a20,
  0x2b30080300800422015ab0a0691503c204f241bc1a09159b060890720c202f469181a0f040a4604320900564f03c18166316818500c02a180803008004e0f0813cd626251304a29,
  0x40a0014463828c10491810c8209080bc0ee3150b05c06241180a090200c0200058b0c26003918e00904018604302900080300800942c04018500c029000803008004e2c408181426,
  0x328981663081804823108809a8c471a41c66258bc60a9059305a29643181a66171b060890598c5a2f05030946635124cac30598c566052898942c12a301423108254e2f181a48e83,
  0x4220c10802210c1c0f50a800e0c06824d406182240ae00200c020048130102912030422015c3c0e690703d0e06140300a0f0200c020007080968014030e00f084804823108809cac,
  0x2692414c606a985649182241ca326a80906f068245c6c241bc160915980dc4606b30104f0510c8240041240e43150b1020603c0c0a0f0200c020002824080300800544c268a4d646,
  0x89a422ec66b24500c344985c2f474a44e2c080a51626651984b2c1208c162030980500c058b09a605730c4ec0170bd1626250b0202f1208c1a20171b0da69540b09c2f054a41663,
  0x729856ac0523c1a0f169242289070245d2c42b8c8e4c080a490462882410290890c824016ab00e0c1503c1006088300a400200c020013d184a060888c0a200200c0200070802120,
  0x17018606902b800803008001a2c04124884306900966c03a2416633081822c602824080300800162c15980dc4625218104f2210c1a40271b00e890720c5a060540c0a0f0200c0200,
  0x888c0a200200c02000598c5a2f35b18624c170a414c3343009649182a4944c338a4500c1883cd4a0241bc1609308bc140c188b04a490888c4220044b08826189004aa00388c4209,
  0x71309a29468981b83129b0482310880210f050301a0f16924228913a9856c9280981c4c128a4222310824568c429a48e6608200500c0598c10602210c1c40172000e26153002006,
  0x38924602618a0c4a4f1208c420915a802269238250e4f459181a0f041b088432090010800390c820f338180f03029300803008000a2c0200c020018a1820ef088301c8335200a0a9,
  0x51bc1c091712516e323a985acf529194866042806043058245a2f03b18166330819884602b000803008006240268a40ea9253312206182bc0a2c0200c02000683c5c49051bc4e86,
  0x153b010492210c1c40553240f060583c20062423c0a090200c0200239985a2f14030166304180220c139009c2f038984ec0080181423028800803008001c2038ba46069188b05ca0,
  0x200c02000693010292210c1a40041b00e430703cce06038300a0f0200c02000298c080300801948608124480c07080d480371a44e8340a009026480244a8c0888c4220168bc1446,
  0x241bc160930980500c0598c5c60051181a09040bc6026209004a290388c422004018884302824080300800622c08018144602a18080300800544012a000e23108245c06089a40a09,
  0x293008030080042201693c500c0583c5a60140304e66170bcca260583c202f0888c422012a30482310880e2e9181a4162c1718014c63420c964936b0cd04c258a4146f069989a49,
  0x8200906f38024562946b8c8e2c1593c1446151301029140308240352000f061383c2006140300a090200c02001088020ac180981aec041b0220c07080d4c9039a41c4c25819e026,
  0x458988ee012a3014230688010492210c162c158bc0ec6380b10e06242bc0a090200c020018a0c9a8037119200f043a4884305900564f03b181b6343818d66f02a180803008001c0f,
  0x108805c2f181a4164c308a4228f28a8c9c8c089bc54090813c500c238b0cecf089181c66040bc60260583c4a290388c422026818606902a98080300800622c1728090e6068245c6c,
  0x168a55c8928e18e2ac284a41c0f16c3c500c4403c568c08cbc4e660833cca260593020291208c1c2040a00da6907301622f08830954315a30db2f13c985ae935898a286084801423,
  0x3c18540f26818d70302bb0080300800634343c3cdd6f0683ce22918225082c27202cb2918b305d6014030e146158bd16af0750c9aef35899608612bbc4823070809c4f471a41a4c,
  0x608245a4f282a48ee048948224606848102f2210c820f080bc0e52188492206182bc0a120200c0200520485c122439a6009174b10aaf188b1024f371181b83041b0884320900e2ac,
  0x200c020007048202f328981663041804823108812252039a520c01681916a902c00080300800d0120813d1cb2540b0ce8c051bc1c1217124cab20583cc26052ac8a2a317148226f,
  0x52918620f040a4224305824c260039c8620f16818500c028480803008004e40508c80e26580244a061208c0a200200c02009213010292210c8240271480e723403c5a06140300a09,
  0x58b04a290388c4212040186043029000803008001663268195c9202a18080300801088312a001423068494e32181a4161208180dc721528c5c320530ca209158bda0a907298ce4f,
  0x17148a0920583cc22f08830624c158a4da7213848202f35898942c080c8140c10848d449681a44e0f758a4142628a8c4a491208c420925c80500c23a8cce52089181a09040bc8826,
  0x140301b86159b1167213c30203214030a21212a304823070805680880981a0f081b0222310880e252369a45483168c8d6b228bb05632089c8d0122593cca8f05930c22908a250866,
  0xb1028045919a20f040c86043209002080039c8542c26818d69202bb00803008001d836593cd66f069309a2956a25602c58b3ca0721883c5a29,
]

private def witnessCode (n : ℕ) : ℕ :=
  let i := n - 6
  ((witnessWords[i / 64]?.getD 0) >>> (9 * (i % 64))) % 512

private def primeIndex (n : ℕ) : ℕ := witnessCode n / 32
private def fibIndex (n : ℕ) : ℕ := witnessCode n % 32

private def twin (n : ℕ) : ℕ :=
  n - (firstPrime (primeIndex n) + Nat.fastFib (fibIndex n))

private abbrev WitnessValid (n : ℕ) : Prop :=
  primeIndex n < 16 ∧ firstPrime (primeIndex n) + Nat.fastFib (fibIndex n) ≤ n ∧
    fastPrime (twin n) = true ∧ fastPrime (twin n + 2) = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedBlock (b : ℕ) (hb : b < 47) :
    ∀ i : Fin 64, 64 * b + (i : ℕ) < 2995 → WitnessValid (6 + (64 * b + (i : ℕ))) := by
  interval_cases b <;> decide +kernel

private theorem witness_valid (n : ℕ) (hn : 6 ≤ n) (hN : n ≤ 3000) : WitnessValid n := by
  have hidx : 64 * ((n - 6) / 64) + (n - 6) % 64 = n - 6 := by omega
  have h := checkedBlock ((n - 6) / 64) (by omega)
    ⟨(n - 6) % 64, by omega⟩
    (by change 64 * ((n - 6) / 64) + (n - 6) % 64 < 2995; omega)
  simpa only [hidx, show 6 + (n - 6) = n by omega] using h

theorem OMA.solution : OMA.R_oeis_a211165_R1.H1 := by
  intro n hn hN
  have hfset : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite :=
    ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_le_nat n))).subset (by
      rintro ⟨p, q, f⟩ h
      have hs : p + q + f = n := h.1
      change p ≤ n ∧ q ≤ n ∧ f ≤ n
      omega)
  apply (Set.ncard_pos hfset).mpr
  obtain ⟨hi, hle, hq, hq2⟩ := witness_valid n hn hN
  obtain ⟨hp, hm, hplus⟩ := firstPrimesChecked ⟨primeIndex n, hi⟩
  have hqn : twin n ≤ n := Nat.sub_le _ _
  have hqPrime : (twin n).Prime := (fastPrime_spec (by omega)).mp hq
  have hq2Prime : (twin n + 2).Prime := (fastPrime_spec (by omega)).mp hq2
  refine ⟨⟨firstPrime (primeIndex n), twin n, Nat.fastFib (fibIndex n)⟩, ?_⟩
  refine ⟨?_, hp, practical_of_check hm, practical_of_check hplus,
    hqPrime, hq2Prime,
    ⟨fibIndex n, (Nat.fastFib_eq _).symm⟩⟩
  change firstPrime (primeIndex n) + twin n + Nat.fastFib (fibIndex n) = n
  unfold twin
  omega
