import OMAReductions.R_oeis_a137998_R2

-- For the finite step of reductions/oeis-a137998.R2.lean (Apache-2.0).

/-!
The exponent is written as ten plus a twelve-digit base-five number. At each
level a digit of the residue is constant on every extension, so a hit
discharges an entire subtree. The four multipliers advance the current
residue by one through four times the stride, modulo ten to the 38th.
-/

private abbrev M : Nat := 100000000000000000000000000000000000000

private def hit (d : Nat) : Bool := (Nat.shiftRight 278 d) % 2 == 1

private def hit3 (x : Nat) : Bool := (Nat.shiftRight 2919434954760394255206649922389056758838088853391259902971532569709912818226984707803660342243126249325827063784336545881739195778687300679350402617032182378876553653036449387318422436305297730670408813866332054164444896319167644515977668981604851987533950697624181047474611719291657373770884826791190 x) % 2 == 1

private def grouped : Nat → Nat → Bool
  | 0, x => hit (x % 10)
  | k+1, x => hit3 (x % 1000) || grouped k (x / 1000)

private def five (p1 p2 p3 p4 : Nat) (f : Nat → Bool) (x : Nat) : Bool :=
  f x && f ((x * p1) % M) && f ((x * p2) % M) && f ((x * p3) % M) && f ((x * p4) % M)


private def layer (place p1 p2 p3 p4 : ℕ) (f : ℕ → Bool) : ℕ → Bool :=
  five p1 p2 p3 p4 (fun x ↦ hit ((x / place) % 10) || f x)

private def terminal (x : ℕ) : Bool := grouped 8 (x / 10^13)

private def layer12 := layer 1000000000000
  25034587581307674928810748081787109376 40633805341299327249877756081787109376
  62688649173354979570944764081787109376 3199119077474631892011772081787109376

private def sieve12 := layer12 terminal

private def layer11 := layer 100000000000
  61139264145200433071957141681787109376 25781757439903403536170543281787109376
  13914475777488934000383944881787109376 41633419157957024464597346481787109376

private def sieve11 := layer11 sieve12

private def layer10 := layer 10000000000
  42721719540313499900586420401787109376 72533140188962279593429100721787109376
  68654025839326361686271781041787109376 6413144491405746179114461361787109376

private def sieve10 := layer10 sieve11

private def layer9 := layer 1000000000
  22394465726629493874312276145787109376 44526642863947577236880812209787109376
  13290157449334272695449348273787109376 87687639626789580250017884337787109376

private def sieve9 := layer9 sieve10

private def layer8 := layer 100000000
  12507919522616427893377447294587109376 17423507279407577662851154507387109376
  19308180204905471916164861720187109376 39977959340262110653318568932987109376

private def sieve8 := layer8 sieve9

private def layer7 := layer 10000000
  20112175538998220106163281524347109376 63105175636401743383936422966907109376
  15072361793919808441063164409467109376 90249932579881631277543505852027109376

private def sieve7 := layer7 sieve8

private def layer6 := layer 1000000
  17863656548104638413079360370299109376 1713868445210132337589124658811109376
  1336685713147138109273032947323109376 1967760613102289456131085235835109376

private def sieve6 := layer6 sieve7

private def layer5 := layer 100000
  86263597879792176338220932619489509376 71481132164147186514169090917191909376
  58546038224598392605412214974894309376 16063210686391511681774304792596709376

private def sieve5 := layer5 sieve6

private def layer4 := layer 10000
  60071009217256545885393053328527589376 42167660429831652624386837205668069376
  58880434182538386715523683713208549376 822842770817965453762184851149029376

private def sieve4 := layer4 sieve5

private def layer3 := layer 1000
  1267650600228229401496703205376 62092341162602522202993782792835301376
  50636140449354381299763336706183397376 29645353280137831435903171972747493376

private def sieve3 := layer3 sieve4

private def layer2 := layer 100
  1048576 1099511627776
  1152921504606846976 1208925819614629174706176

private def sieve2 := layer2 sieve3

private def layer1 := layer 10
  16 256
  4096 65536

private def sieve1 := layer1 sieve2

private def Good (x : ℕ) : Prop := ∃ j < 38, x / 10^j % 10 ∈ ([1,2,4,8] : List ℕ)

private theorem hit_spec : ∀ d < 10, hit d = true → d ∈ ([1,2,4,8] : List ℕ) := by
  decide +kernel

private theorem hit3_spec : ∀ u < 1000, hit3 u = true →
    ∃ i < 3, u / 10^i % 10 ∈ ([1,2,4,8] : List ℕ) := by
  decide +kernel

private theorem grouped_spec {k x : ℕ} (h : grouped k x = true) :
    ∃ i < 3*k+1, x / 10^i % 10 ∈ ([1,2,4,8] : List ℕ) := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, by decide, by simpa using hit_spec _ (Nat.mod_lt _ (by decide)) h⟩
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with low | more
    · obtain ⟨i, hi, hd⟩ := hit3_spec _ (Nat.mod_lt _ (by decide)) low
      have dvd : 10^i * 10 ∣ 1000 := by
        rw [← pow_succ]
        exact pow_dvd_pow 10 (by omega : i+1 ≤ 3)
      rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,
        Nat.mod_mul_right_div_self] at hd
      exact ⟨i, by omega, hd⟩
    · obtain ⟨i, hi, hd⟩ := ih more
      refine ⟨3+i, by omega, ?_⟩
      simpa only [Nat.div_div_eq_div_mul, pow_add, show (10:ℕ)^3=1000 by decide] using hd

private abbrev A : ℕ := 274877906944

private def Valid (b p : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ x < M, A ∣ x → f x = true → ∀ q < b, Good ((x * p ^ q) % M)

private theorem finish (p : ℕ) : Valid 1 p terminal := by
  intro x hx _ h q hq
  have : q = 0 := by omega
  obtain ⟨i, hi, hd⟩ := grouped_spec (k := 8) (x := x / 10^13) h
  refine ⟨13+i, by omega, ?_⟩
  simpa [this, Nat.mod_eq_of_lt hx, Nat.div_div_eq_div_mul, pow_add] using hd

private theorem prune {p b : ℕ} {g : ℕ → Bool} (k : ℕ) (hk : k < 38)
    (period : p ≡ 1 [MOD 5^(k+1)]) (v : Valid b p g) :
    Valid b p (fun x ↦ hit ((x / 10^k) % 10) || g x) := by
  intro x hx ha h q hq
  rcases Bool.or_eq_true_iff.mp h with low | more
  · have dvdA : 2^(k+1) ∣ A := pow_dvd_pow 2 (by omega : k+1 ≤ 38)
    obtain ⟨z, hz⟩ := dvdA.trans ha
    have e : x * p^q ≡ x [MOD 10^(k+1)] := by
      have he := ((period.pow q).mul_left z).mul_left' (2^(k+1))
      simpa only [one_pow, mul_one, ← mul_assoc, ← mul_pow, show (2:ℕ)*5=10 by decide, hz] using he
    have dm : 10^(k+1) ∣ M := pow_dvd_pow 10 (by omega : k+1 ≤ 38)
    have eq : ((x*p^q)%M) % (10^k*10) = x % (10^k*10) := by
      rw [← pow_succ, Nat.mod_mod_of_dvd _ dm]
      exact e
    refine ⟨k, hk, ?_⟩
    rw [← Nat.mod_mul_right_div_self, eq, Nat.mod_mul_right_div_self]
    exact hit_spec _ (Nat.mod_lt _ (by decide)) low
  · exact v x hx ha more q hq

private theorem branch {p b : ℕ} {f : ℕ → Bool} (v : Valid b (p^5%M) f) :
    Valid (5*b) p (five p (p^2%M) (p^3%M) (p^4%M) f) := by
  intro x hx ha h q hq
  simp only [five, Bool.and_eq_true, Nat.mul_mod_mod] at h
  have child (r : ℕ) (hr : r < 5) : f ((x * p^r)%M) = true := by
    interval_cases r <;> (try simp only [pow_zero, pow_one, mul_one, Nat.mod_eq_of_lt hx]) <;> tauto
  let r := q % 5
  let t := q / 5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  have ht : t < b := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [mul_comm] using hq)
  have hA : A ∣ (x * p^r) % M :=
    (Nat.dvd_mod_iff (by decide : A ∣ M)).2 (dvd_mul_of_dvd_left ha _)
  have result := v _ (Nat.mod_lt _ (by decide)) hA (child r hr) t ht
  have e : (x * p^r)%M * (p^5%M)^t ≡ x * p^q [MOD M] := by
    have step := (Nat.mod_modEq (x * p^r) M).mul ((Nat.mod_modEq (p^5) M).pow t)
    rwa [mul_assoc, ← pow_mul, ← pow_add, show r+5*t=q from Nat.mod_add_div _ _] at step
  exact e ▸ result

private theorem layerValid (p b k : ℕ) (f : ℕ → Bool) (hk : k < 38)
    (per : p^5%M ≡ 1 [MOD 5^(k+1)]) (v : Valid b (p^5%M) f) :
    Valid (5*b) p (layer (10^k) p (p^2%M) (p^3%M) (p^4%M) f) :=
  branch (p := p) (b := b) (f := fun x ↦ hit ((x / 10^k) % 10) || f x)
    (prune k hk per v)

private theorem valid12 : Valid 5 25034587581307674928810748081787109376 sieve12 :=
  layerValid 25034587581307674928810748081787109376 1 12 _ (by decide) (by decide +kernel) (finish _)

private theorem valid11 : Valid 25 61139264145200433071957141681787109376 sieve11 :=
  layerValid 61139264145200433071957141681787109376 5 11 _ (by decide) (by decide +kernel) valid12

private theorem valid10 : Valid 125 42721719540313499900586420401787109376 sieve10 :=
  layerValid 42721719540313499900586420401787109376 25 10 _ (by decide) (by decide +kernel) valid11

private theorem valid9 : Valid 625 22394465726629493874312276145787109376 sieve9 :=
  layerValid 22394465726629493874312276145787109376 125 9 _ (by decide) (by decide +kernel) valid10

private theorem valid8 : Valid 3125 12507919522616427893377447294587109376 sieve8 :=
  layerValid 12507919522616427893377447294587109376 625 8 _ (by decide) (by decide +kernel) valid9

private theorem valid7 : Valid 15625 20112175538998220106163281524347109376 sieve7 :=
  layerValid 20112175538998220106163281524347109376 3125 7 _ (by decide) (by decide +kernel) valid8

private theorem valid6 : Valid 78125 17863656548104638413079360370299109376 sieve6 :=
  layerValid 17863656548104638413079360370299109376 15625 6 _ (by decide) (by decide +kernel) valid7

private theorem valid5 : Valid 390625 86263597879792176338220932619489509376 sieve5 :=
  layerValid 86263597879792176338220932619489509376 78125 5 _ (by decide) (by decide +kernel) valid6

private theorem valid4 : Valid 1953125 60071009217256545885393053328527589376 sieve4 :=
  layerValid 60071009217256545885393053328527589376 390625 4 _ (by decide) (by decide +kernel) valid5

private theorem valid3 : Valid 9765625 1267650600228229401496703205376 sieve3 :=
  layerValid 1267650600228229401496703205376 1953125 3 _ (by decide) (by decide +kernel) valid4

private theorem valid2 : Valid 48828125 1048576 sieve2 :=
  layerValid 1048576 9765625 2 _ (by decide) (by decide +kernel) valid3

private theorem valid1 : Valid 244140625 16 sieve1 :=
  layerValid 16 48828125 1 _ (by decide) (by decide +kernel) valid2


private theorem layerMono (place a b c d : ℕ) {f g : ℕ → Bool}
    (h : ∀ n, f n = true → g n = true) (n : ℕ) :
    layer place a b c d f n = true → layer place a b c d g n = true := by
  simp only [layer, five, Bool.and_eq_true, Bool.or_eq_true]
  grind

private def prefixCheck (f : ℕ → Bool) := layer1 (layer2 (layer3 (layer4 f)))

private theorem prefixMono {f g : ℕ → Bool} (h : ∀ n, f n = true → g n = true) :
    ∀ n, prefixCheck f n = true → prefixCheck g n = true :=
  layerMono _ _ _ _ _ (layerMono _ _ _ _ _ (layerMono _ _ _ _ _ (layerMono _ _ _ _ _ h)))

/- The surviving classes modulo 625 are represented by their initial residues.
Each attached certificate checks just the remaining eight base-five digits. -/
private abbrev Seed := { x : ℕ // sieve5 x = true }

set_option maxHeartbeats 6000000 in
private def seeds0 : List Seed := [
  ⟨79228162514264337593543950336, by decide +kernel⟩,
  ⟨1267650600228229401496703205376, by decide +kernel⟩,
  ⟨39736838950479151006397215279002157056, by decide +kernel⟩,
  ⟨72630771322662657637687111424552206336, by decide +kernel⟩,
  ⟨30229402019930943462534319453394436096, by decide +kernel⟩,
  ⟨83670432318895095400549111254310977536, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds1 : List Seed := [
  ⟨69984665640564039457584007913129639936, by decide +kernel⟩,
  ⟨47717440463976893159497012533375533056, by decide +kernel⟩,
  ⟨50636140449354381299763336706183397376, by decide +kernel⟩,
  ⟨90100488888732861290034376435130433536, by decide +kernel⟩,
  ⟨41607822219725780640550022962086936576, by decide +kernel⟩,
  ⟨64069663027716481187399048043939495936, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds2 : List Seed := [
  ⟨69782628260078158650252906047844909056, by decide +kernel⟩,
  ⟨29645353280137831435903171972747493376, by decide +kernel⟩,
  ⟨64932998233037501529828597054346100736, by decide +kernel⟩,
  ⟨36883288499266264815757728270805630976, by decide +kernel⟩,
  ⟨73949692994620685343654997219864477696, by decide +kernel⟩,
  ⟨13302774714984450425759043258192756736, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds3 : List Seed := [
  ⟨12844395439751206812144692131084107776, by decide +kernel⟩,
  ⟨88165232576308943909041185557531590656, by decide +kernel⟩,
  ⟨70299539535089640714543502728087207936, by decide +kernel⟩,
  ⟨50622971634693868322994787923259293696, by decide +kernel⟩,
  ⟨29677132122730441323862712594345230336, by decide +kernel⟩,
  ⟨20530795262202600666732583009015300096, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds4 : List Seed := [
  ⟨88251994674360264950082874192246603776, by decide +kernel⟩,
  ⟨92510636636227827221215793215130566656, by decide +kernel⟩,
  ⟨82722978874323768631243063073425063936, by decide +kernel⟩,
  ⟨33143507682501017145381579984990109696, by decide +kernel⟩,
  ⟨92919480386659639727225896311829037056, by decide +kernel⟩,
  ⟨88876036706973599091474545756168257536, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds5 : List Seed := [
  ⟨65056824778255072212653118189025099776, by decide +kernel⟩,
  ⟨35886601981690748037476461291163877376, by decide +kernel⟩,
  ⟨38221723324821405531849499257419595776, by decide +kernel⟩,
  ⟨98859815495632935288783334250628775936, by decide +kernel⟩,
  ⟨14350380272583623832617294363807973376, by decide +kernel⟩,
  ⟨66521544040371494407003426519343169536, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds6 : List Seed := [
  ⟨18137515120832847169904606880198557696, by decide +kernel⟩,
  ⟨60190958901472126868316500692677165056, by decide +kernel⟩,
  ⟨42167660429831652624386837205668069376, by decide +kernel⟩,
  ⟨19364012917984605619526140822066036736, by decide +kernel⟩,
  ⟨14996912064944617579072807182486470656, by decide +kernel⟩,
  ⟨27351818013153603882218219464583806976, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds7 : List Seed := [
  ⟨33046581877161501565826926935273373696, by decide +kernel⟩,
  ⟨75437183658467465148948790552744165376, by decide +kernel⟩,
  ⟨80764219762832432152244594446314766336, by decide +kernel⟩,
  ⟨63906376986273529501741633684526596096, by decide +kernel⟩,
  ⟨22502031780376472027866138952425537536, by decide +kernel⟩,
  ⟨60032508486023552445858223238808600576, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds8 : List Seed := [
  ⟨47618240632529468232290856967157579776, by decide +kernel⟩,
  ⟨9018093451230071413602199639148199936, by decide +kernel⟩,
  ⟨9772419813960161833755551216431005696, by decide +kernel⟩,
  ⟨45304927693165937003804520022389293056, by decide +kernel⟩,
  ⟨68983831207677967583314011706544357376, by decide +kernel⟩,
  ⟨24362026383283540067071200091004993536, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds9 : List Seed := [
  ⟨89792422132536641073139201456079896576, by decide +kernel⟩,
  ⟨78830046740949908011306010433632075776, by decide +kernel⟩,
  ⟨5943214893171428950699778511718055936, by decide +kernel⟩,
  ⟨99271421064843145022272603017818669056, by decide +kernel⟩,
  ⟨15740681597522011228581960985268453376, by decide +kernel⟩,
  ⟨49697165870468846196415120486732660736, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds10 : List Seed := [
  ⟨86396683853908034902071938983422590976, by decide +kernel⟩,
  ⟨80817065607310958886662076098932637696, by decide +kernel⟩,
  ⟨88134586835711788560135828835491905536, by decide +kernel⟩,
  ⟨413493190419727789712076165429067776, by decide +kernel⟩,
  ⟨5854256747450314166291498349841350656, by decide +kernel⟩,
  ⟨98689727347280426570623577559385767936, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds11 : List Seed := [
  ⟨29971431370035732386778931905687453696, by decide +kernel⟩,
  ⟨77924265409971185684831010039147790336, by decide +kernel⟩,
  ⟨44657907871625041085073925589587460096, by decide +kernel⟩,
  ⟨63525657364690554009350978702751563776, by decide +kernel⟩,
  ⟨38247474630284131713910471630778269696, by decide +kernel⟩,
  ⟨86497370300856002836668794684682797056, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds12 : List Seed := [
  ⟨64969446144487405088884575177692676096, by decide +kernel⟩,
  ⟨1862918471291451469190214535690059776, by decide +kernel⟩,
  ⟨88224934556563484849899810983757479936, by decide +kernel⟩,
  ⟨12180429578111157051819963520496173056, by decide +kernel⟩,
  ⟨91039551943299284254570579952324837376, by decide +kernel⟩,
  ⟨68076156061892907537527755560542273536, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds13 : List Seed := [
  ⟨89218496990286520600444088968676376576, by decide +kernel⟩,
  ⟨74700086678625131261034418800244555776, by decide +kernel⟩,
  ⟨44880570376602323151670492827207335936, by decide +kernel⟩,
  ⟨93530763462305632493923763837128933376, by decide +kernel⟩,
  ⟨92637319731148475368873567245331070976, by decide +kernel⟩,
  ⟨46610956690662145555067347073012596736, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds14 : List Seed := [
  ⟨18478604952148193555853611059596230656, by decide +kernel⟩,
  ⟨88365883999000804776390900106160766976, by decide +kernel⟩,
  ⟨46660859907296364097126834834501533696, by decide +kernel⟩,
  ⟨25410451076472141887414756483149070336, by decide +kernel⟩,
  ⟨57162080795972525602568587162635206656, by decide +kernel⟩,
  ⟨33492683768966554257558313634612903936, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds15 : List Seed := [
  ⟨42981370254022517873573316024709677056, by decide +kernel⟩,
  ⟨32727710651228800214782815589258756096, by decide +kernel⟩,
  ⟨23643370419660803436525049428140097536, by decide +kernel⟩,
  ⟨78293926714572854984400790850241560576, by decide +kernel⟩,
  ⟨32498659945988123043666582894622539776, by decide +kernel⟩,
  ⟨32178220277631789733176581982766759936, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds16 : List Seed := [
  ⟨31844114876971953460476822602379165696, by decide +kernel⟩,
  ⟨35912577233941985809046069521003053056, by decide +kernel⟩,
  ⟨45928435638196810596878156124479553536, by decide +kernel⟩,
  ⟨34854970211148969550050497991672856576, by decide +kernel⟩,
  ⟨85244125741894913750982116357257035776, by decide +kernel⟩,
  ⟨23802814126315466214271837104595009536, by decide +kernel⟩]

set_option maxHeartbeats 6000000 in
private def seeds17 : List Seed := [
  ⟨94968552613760278834779266777639550976, by decide +kernel⟩,
  ⟨91191505962102107255876721211600797696, by decide +kernel⟩,
  ⟨26534732323701121136801323469877805056, by decide +kernel⟩,
  ⟨86263597879792176338220932619489509376, by decide +kernel⟩,
  ⟨71150650060068501647040150864486465536, by decide +kernel⟩,
  ⟨64037386389183046773232879760085876736, by decide +kernel⟩]

private def seeds : List Seed :=
  seeds0 ++ seeds1 ++ seeds2 ++ seeds3 ++ seeds4 ++ seeds5 ++
  seeds6 ++ seeds7 ++ seeds8 ++ seeds9 ++ seeds10 ++ seeds11 ++
  seeds12 ++ seeds13 ++ seeds14 ++ seeds15 ++ seeds16 ++ seeds17

private def covered (x : ℕ) := seeds.any (fun a ↦ a.val == x)

private theorem coverage : prefixCheck covered (16^10) = true := by decide +kernel

private theorem certificate : sieve1 (16^10) = true := by
  apply prefixMono (f := covered) (g := sieve5) _ _ coverage
  intro n hn
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hn
  exact (beq_iff_eq.mp ha) ▸ a.property

private theorem small : ∀ n < 10, n ≠ 4 →
    ∃ j < 38, (16^n % 10^38 / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a137998_R2.H1 := by
  intro n hn h4
  by_cases h : n < 10
  · exact small n h h4
  · obtain ⟨q, rfl⟩ : ∃ q, n = 10+q := ⟨n-10, by omega⟩
    simpa only [Good, pow_add, show (10:ℕ)^38=M by decide] using
      valid1 (16^10) (by decide) (by decide) certificate q (by omega)
