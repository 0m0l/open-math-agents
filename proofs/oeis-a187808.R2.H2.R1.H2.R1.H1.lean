import OMAReductions.R_oeis_a187808_R2_H2_R1_H2_R1

/-!
Each eleven-bit entry is a witness for the two assertions at its index. The
larger primes are proved by coprimality with a checked common multiple of
1 through 5524 and the bound of 5524 squared. A second common multiple through
61 handles smaller primes above 61. The natural-number primality decider
checks values at most 61.
-/

namespace A187808Certificate

open OMA.S_oeis_a187808

private def exceptions : Finset ℕ := {9, 191, 329, 641, 711, 979}

private def Holds (n : ℕ) : Prop :=
  0 < a n ∧ (n ∉ exceptions →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
      Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

private def commonMultiple : ℕ := 21269420874552242917856273363040634906383761822449580730381344762935638475837606793892629647164003198520972516025661112161085354685122687026937795157435624350984445326556932449006520887533116178656710932251323271931336971202557143272544262216378069074303307106276700344724244718206603604801653772814363925496352005965102032285414237440698356659713023493558356498334881879696702475005853691184356408716307640692280016378951087846920924541748653199221599492309586652010179988204120176527684531612699658403141815886347248596624244528409190141396173707669254684763421442985666577981838700119548353512133086096036812696230614367268363781090406021847075109648823813569548480842168313983593849298930749728428857956931410336758549873660708969611536978623233403175142889436019484275165510895502927122119031952658368583648938300398949294808677123492418250484854847124187879704936279565037815781573692442691574122070565014599939299811787789796343899138182248666655642868447868582944979244690775883589539787677931222336098067882643364992083987076643045559253539600759013692814385449342411562244105489429951741923523326813884949151478126953100667497064453812095403817925254560950628761742027722749049944875978281278248180372413171756307354262842385544694946406674443342730055194724005826417571877998234669559161963847584810000774744659424942917519981064525346116735665661280870736457859626008625254686523672592890282774936730435286037382964795453491237949433872923572546791909542720290787632768038909982920049458758351293012592806070377017992757870243919121760834285593268650246544326741777610924763133522321507101681830230900271774261195777514788126879597033569150584553272801415105056558671694962931743608511054338661847321864828582781587645135551375309690287405832015931823144130869400517852086189543154809448181394435877312866694438126807998982711712683491933673157245410769092639808304812355233404185015392942032235510018953714579040642179709313830465579077232310346011643450531200817906307651475691670390288691358586177978786171786319410456155577429051349572641195134528162145085915030452653544813889746088758889463294316164894568587715821683858895540870929092252564277544730886495022858819527438816278779733487068263409604725621190581264172660782787530516872004961510262482290639692045374165504216410742464714044024956111193990097587334009120456947152272672022132970197003551531473939018018406841193049600000

private def smallCommonMultiple : ℕ := 591133442051411133755680800

private def dividesThrough (f : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (f % (k + 1) == 0) && dividesThrough f k

private theorem dividesThrough_sound {f k d : ℕ} (h : dividesThrough f k = true)
    (hd : 0 < d) (hk : d ≤ k) : d ∣ f := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [dividesThrough, Bool.and_eq_true, beq_iff_eq] at h
    rcases lt_or_eq_of_le hk with hl | rfl
    · exact ih h.2 (by omega)
    · exact Nat.dvd_of_mod_eq_zero h.1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem allDivisors : dividesThrough commonMultiple 5524 = true := by decide

private theorem allSmallDivisors : dividesThrough smallCommonMultiple 61 = true := by decide

private def primeCheck (bound f p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ bound ^ 2 ∧ p.Coprime f)

private theorem primeCheck_sound {bound f p : ℕ} (hdvd : dividesThrough f bound = true)
    (h : primeCheck bound f p = true) : p.Prime := by
  obtain ⟨hl, hh, hc⟩ : 2 ≤ p ∧ p ≤ bound ^ 2 ∧ p.Coprime f :=
    of_decide_eq_true h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hl, fun d hd hdp dvd => ?_⟩
  have hs : p.sqrt ≤ bound := calc
    p.sqrt ≤ (bound ^ 2).sqrt := Nat.sqrt_le_sqrt hh
    _ = bound := by rw [pow_two, Nat.sqrt_eq]
  have hdiv := Nat.dvd_gcd dvd (dividesThrough_sound hdvd (by omega) (hdp.trans hs))
  rw [hc.gcd_eq_one] at hdiv
  have he := Nat.dvd_one.mp hdiv
  omega

private def smallPrimeCheck (p : ℕ) : Bool :=
  if p ≤ 61 then decide p.Prime else primeCheck 61 smallCommonMultiple p

private theorem smallPrimeCheck_sound {p : ℕ} (h : smallPrimeCheck p = true) : p.Prime := by
  by_cases hp : p ≤ 61
  · exact of_decide_eq_true (by simpa only [smallPrimeCheck, if_pos hp] using h)
  · exact primeCheck_sound allSmallDivisors (by simpa only [smallPrimeCheck, if_neg hp] using h)

private def checked (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | size + 1, packed =>
    let k := packed % 2048
    decide (k < n) && (smallPrimeCheck (2 * k + 3) &&
      ((decide (n ∈ exceptions) || (decide (0 < k) && smallPrimeCheck (2 * k - 3))) &&
        (primeCheck 5524 commonMultiple (n * (n - k) - 1) &&
          (primeCheck 5524 commonMultiple (n * (n + k) - 1) &&
            checked (n + 1) size (packed / 2048)))))

private theorem checked_sound {size n packed m : ℕ} (h : checked n size packed = true)
    (hl : n ≤ m) (hh : m < n + size) : Holds m := by
  induction size generalizing n packed with
  | zero => omega
  | succ size ih =>
    simp only [checked, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hk, hp, he, hminus, hplus, htail⟩ := h
    rcases eq_or_lt_of_le hl with heq | hl
    · subst m
      let k := packed % 2048
      have hlt : k < n := of_decide_eq_true hk
      have hpr : Nat.Prime (2 * k + 3) := smallPrimeCheck_sound hp
      have hlow : Nat.Prime (n * (n - k) - 1) := primeCheck_sound allDivisors hminus
      have hhigh : Nat.Prime (n * (n + k) - 1) := primeCheck_sound allDivisors hplus
      constructor
      · exact Finset.card_pos.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpr, hlow, hhigh⟩⟩
      · intro hex
        obtain ⟨hk0, hpm⟩ := he.resolve_left (fun hn => hex (of_decide_eq_true hn))
        exact ⟨k, of_decide_eq_true hk0, hlt, smallPrimeCheck_sound hpm, hpr, hlow, hhigh⟩
    · exact ih htail (by omega) (by omega)

private def checkedChunks : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (len, packed) :: rest => checked n len packed && checkedChunks (n + len) rest

private theorem checkedChunks_sound {chunks : List (ℕ × ℕ)} {n m : ℕ}
    (h : checkedChunks n chunks = true) (hl : n ≤ m)
    (hh : m < n + (chunks.map Prod.fst).sum) : Holds m := by
  induction chunks generalizing n with
  | nil => simp at hh; omega
  | cons entry rest ih =>
    rcases entry with ⟨len, packed⟩
    simp only [checkedChunks, Bool.and_eq_true] at h
    simp only [List.map_cons, List.sum_cons] at hh
    rcases lt_or_ge m (n + len) with hb | hb
    · exact checked_sound h.1 hl hb
    · exact ih h.2 hb (by omega)

private theorem prependChecked {n : ℕ} {entry : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (h : checked n entry.1 entry.2 = true)
    (ht : checkedChunks (n + entry.1) rest = true) :
    checkedChunks n (entry :: rest) = true := by
  rcases entry with ⟨len, packed⟩
  simp [checkedChunks, h, ht]

private def chunk0 : ℕ × ℕ := (64, 0xb010c0a06104c0ac1182301a1841584300a1fc040350461cc068730380341a00702c1fc0883703801c03805104034088c100e0343f82b06a01c118610380d4028110080ac388230321840684d06a10c0e0190e20340b103)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block0 : checked 641 chunk0.1 chunk0.2 = true := by decide

private def chunk1 : ℕ × ℕ := (64, 0x460dc0b0fd01a044088110321340681102229c088110b00340886103208c1307f0682741187f0220ac13023022304608110b010c0a0c10400140207f056154068a7040304088350221fc0380d0681240880d04c0143889b)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block1 : checked 705 chunk1.1 chunk1.2 = true := by decide

private def chunk2 : ℕ × ℕ := (64, 0x1a2740b00d046014308110225b40406104c1341b8070680640b0110141840c82b02c0440b03700808c1902b032184028c102c1c47402300a1840c80d01a0640881902c0d40384306a1c40880d0102bc131310221c40289d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block2 : checked 769 chunk2.1 chunk2.2 = true := by decide

private def chunk3 : ℕ × ℕ := (64, 0x10044020350100341302b00a2740e03702c0140681101a01c0b0070220140681100e0440384300a1fc5906101a10c042150140d4088850221cc08819032a0c1902b02201c1300d04c01c0b0110080d40c8110220d410005)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block3 : checked 833 chunk3.1 chunk3.2 = true := by decide

private def chunk4 : ℕ × ℕ := (64, 0x1a2741580d0401541300502210c268c10220340681901a1544e82b0568540882b008154038230100440b01101a1fc2c01101046c460110320344d80d13a034020710222240207f0642740200d01a0340287f01413403805)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block4 : checked 897 chunk4.1 chunk4.2 = true := by decide

private def chunk5 : ℕ × ℕ := (64, 0x6a0d41300d0080341581900879c6087f0c40ac15ba90281cc0682301a10c1002b04010c118350105e402011010044038c1010014068350101541307100e1241304d04c0340880d00a0d40a01102c0341300d04c2746d19d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block5 : checked 961 chunk5.1 chunk5.2 = true := by decide

private def chunk6 : ℕ × ℕ := (64, 0x681841304d0220ac040110100d4040350100dc0b04d01ab240282b00e0440200509a0140682b04c2743880504c2742687302c0d40880d00e1c444811010034190df01046c0b01104c014068110280d40202b02201c02037)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block6 : checked 1025 chunk6.1 chunk6.2 = true := by decide

private def chunk7 : ℕ × ℕ := (64, 0x461340509d02249c3082b00e2bc0b0350e213428037010044088370e62140884d01a0446f80702c08c0500d038274039270c21cc388110680d40684301a0340e0050c20640b0710281c40881102c1340885500a37c130a7)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block7 : checked 1089 chunk7.1 chunk7.2 = true := by decide

private def chunk8 : ℕ × ℕ := (64, 0x400343081100a10c0200d0101340209b0680d43fa6901a044088231120dc308df0220d40b04302808c218110082240b0110460343085500e0141a011032184068070e60444280d06a3040389d0682741181900801c04023)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block8 : checked 1153 chunk8.1 chunk8.2 = true := by decide

private def chunk9 : ℕ × ℕ := (64, 0x2c0d41a0350ec0441585500e46c068070643f4608110080dc0389d00a0ac4e80d04c01c02043104134020890101541301113a0443103501029c0b0610fe08c0881900a0ac08a650280340889d0fe0ac0403500829c13005)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block9 : checked 1217 chunk9.1 chunk9.2 = true := by decide

private def chunk10 : ℕ × ℕ := (64, 0x1027406871022994130430100640689d0380ac0500d02201c088fd0b00140b09d00e0ac0e073010044268070321340681104c0ac0389d02c0dc0683504c044038190220340b00d0100d40e01100e0643082303804408843)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block10 : checked 1281 chunk10.1 chunk10.2 = true := by decide

private def chunk11 : ℕ × ℕ := (64, 0x140140b00709a0440cb7d010304050df01a0648800d0223f45384d23e0341002b0221540c91b01a1840b02300e0443b04301a37c1304d01001c2182313a0340b3a90100ac1000501a214038af0101fc3989d06422402035)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block11 : checked 1345 chunk11.1 chunk11.2 = true := by decide

private def chunk12 : ℕ × ℕ := (64, 0x141fc0409d136044088350560d4050350101fc06811220154088110108540880702c0645380d1120d40289d0221fc0381104c0143b04d02c04404035056064040350400644100d0101340405500e1549504300e1fc0500d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block12 : checked 1409 chunk12.1 chunk12.2 = true := by decide

private def chunk13 : ℕ × ℕ := (64, 0x4c0dc5e0fd01a2140e0a702210c0209d0ec1cc0883504c0340500d0c41541a819056854130710380640880d00808c0684d0642741587f11201c040610223042181104610c040710681541304d0141fc0292705651408835)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block13 : checked 1473 chunk13.1 chunk13.2 = true := by decide

private def chunk14 : ℕ × ℕ := (64, 0x100d4118430080d4020610462741a89d04c1340687105626c0b08900829c0c835008134130190566740b00d00a1cc3f87102210c1a8070140441307f01a0140383505610c0501100a1cc0407f0ec29c0402b01404408823)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block14 : checked 1537 chunk14.1 chunk14.2 = true := by decide

private def chunk15 : ℕ × ℕ := (64, 0x4c1cc308110560ac5394504c0dc6083500a044020070100341a0230860d40c89d06a274028053e20d40689b02c0d4130350640ac0b0110081cc11a651640d4088050561343087f0100446d07f09a0440200d01001453811)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block15 : checked 1601 chunk15.1 chunk15.2 = true := by decide

private def chunk16 : ℕ × ℕ := (64, 0x100ac0208501a184130c101a0d4068550c20d43f87101a10c0507f0640145900700e0640404d00a2740880714e30402019032184020710680d40201100e01c0c8c113a0441902b13a08c1a8c10c20ac0a09d02206406819)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block16 : checked 1665 chunk16.1 chunk16.2 = true := by decide

private def chunk17 : ℕ × ℕ := (64, 0x460341303503808c130050e21fc1011b0280341a1450221fc068610220ac0202b0106740694513a2741300d0100441307f0fe1840b0b90102741902b00e0d43f80d02c0d41b86109ab241a89d0c23f40209b032a1c0200d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block17 : checked 1729 chunk17.1 chunk17.2 = true := by decide

private def chunk18 : ℕ × ℕ := (64, 0xe208c1584d00e1840891b0461843f81901a1340284d04c0ac578710fe1840b07f0149941901104c0d40201901a1cc1189d0320d40b02b0101cc3886100a0d40459306a1541a8710080341a0fd00837c1a0230080640e02b)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block18 : checked 1793 chunk18.1 chunk18.2 = true := by decide

private def chunk19 : ℕ × ℕ := (64, 0x136304088110101fc068230280440280d02c1c4068370080143f8350221c4028371be0d40884302279c118c103837c130550080440419d0280342806101a0148d8070283040502b02c0440882304c46c0c8710560d405023)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block19 : checked 1857 chunk19.1 chunk19.2 = true := by decide

private def chunk20 : ℕ × ℕ := (64, 0x100640a02b0323040680702210c0e0350381840a00d0400143b00709a2740e03504c46c038350400340201101401c3084d0aa26c0401102c29c4e87106829c028350220443b00502c18413011022674158230400440c84d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block20 : checked 1921 chunk20.1 chunk20.2 = true := by decide

private def chunk21 : ℕ × ℕ := (64, 0x5601c0411b0680dc0882b1722240891b04001c0680d0fe2741323300e4c41594504c0ac0b00d01a8cc040b909a1cc1a8610221c43b09d01a274131790400640a06102c1fc0682b068134088350100340c8890101c459127)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block21 : checked 1985 chunk21.1 chunk21.2 = true := by decide

private def chunk22 : ℕ × ℕ := (64, 0x2837c1a83501a0145381900e0440528304c0ac0a00d0680441a8890a01841a02b01a2740382b04c3041182b00a01c388110100343b0df00a2740e07104c01c13011022274068610220ac4283506a044388890321fc13071)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block22 : checked 2049 chunk22.1 chunk22.2 = true := by decide

private def chunk23 : ℕ × ℕ := (64, 0x220d43f82b0462240c97904c064130370ec08c0401100e0440a0050222740b04d00e0d41a84d0640348f8110080ac0b0710860440685504c014068230c401c06d93046274068610080d41580d010a1c2c02301a0dc08811)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block23 : checked 2113 chunk23.1 chunk23.2 = true := by decide

private def chunk24 : ℕ × ℕ := (64, 0x221fc10037010044068b90140441904d04c8843b06101010c0411f0565e40282309a49c0e0050fe10c0a08506a08c60871068274100351040d41180503810c740111820d4158610e20ac0e05505610c3899d28a0ac13127)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block24 : checked 2177 chunk24.1 chunk24.2 = true := by decide

private def chunk25 : ℕ × ℕ := (64, 0x2f21540b07102210c3991b3ce18406823010b9c0b02b02204408823008274310350681fc118350ec10d28061010034088c10220640b0850680443b11f056b242681114e034308110640440504d13a064ec02b02208c08811)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block25 : checked 2241 chunk25.1 chunk25.2 = true := by decide

private def chunk26 : ℕ × ℕ := (64, 0x280141303500e0dc0b0df01447c0a07301004410019056b9c1a07f0640d40884d0fe1c40506128b64c0b04301a1342c0a70100ac050070b01540409d0100140391f00996c089270680443f81906a1c40c89d01a0344e811)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block26 : checked 2305 chunk26.1 chunk26.2 = true := by decide

private def chunk27 : ℕ × ℕ := (64, 0x2829c0c84d1720dc3b01909a0d41902b0380440b03702c0140b22101a47c1a59306a1c40401905610c0289d010034038730381cc0e0a70148cc0223305608c6081902c0440e02b06488c158110388546f83706a18405035)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block27 : checked 2369 chunk27.1 chunk27.2 = true := by decide

private def chunk28 : ℕ × ℕ := (64, 0x681c40381102c0d40a0710221cdd20b913a1340421506a0d4068430220ac1303504c1340a04309a1340680501a76c040350080440a01133808c06a530282240887106410c0884d04c01c3b1f10568cc0880d02cea41302b)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block28 : checked 2433 chunk28.1 chunk28.2 = true := by decide

private def chunk29 : ℕ × ℕ := (64, 0x225e4068c10080dc1301104c1fc0c8610680141a0110ec2bc190fd008a1c2c0a70400ac0383506a0d4040610640341a07101a29c1a0110382741589b1fa1cc1a8df00a034089790321c426a150ec0341a0111b40d405023)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block29 : checked 2497 chunk29.1 chunk29.2 = true := by decide

private def chunk30 : ℕ × ℕ := (64, 0x400dc068890560d40e0190560340884303201c040850380643083506a304218610b01840507301001c158b90100441a59302c1fc1a81900813408a29038304088370e206415811014a1c020fd02c154fe01122026c04011)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block30 : checked 2561 chunk30.1 chunk30.2 = true := by decide

private def chunk31 : ℕ × ℕ := (64, 0x9a0dc068610220d44137d18229c0e0550ec304068890380441a04d0101fc020fd05601c268110100444602b0380440b09b01046c0684d0460448f8190080d4068110fe9940b16d51808c0409d06e0440887f0c210c3f837)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block31 : checked 2625 chunk31.1 chunk31.2 = true := by decide

private def chunk32 : ℕ × ℕ := (64, 0x6447c0682b0222741a8434521cc040df0100ac3080d0e24c4158350a03f4028110e2034158615182e41a80d0a06745385506a0640200d0460ac2a86100a2743107f01a0141187103201c088350560ac3b0890102741002b)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block32 : checked 2689 chunk32.1 chunk32.2 = true := by decide

private def chunk33 : ℕ × ℕ := (64, 0x221cc0680d0381fc050fd0a0184608192900641186100a1c40c8550fe0ac3f80701504c8822302c1841a0430c208c038430322741302b22001c0689b0b00ac0e03504c1540400d14e0340c80d0ecdf44487109a06460823)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block33 : checked 2753 chunk33.1 chunk33.2 = true := by decide

private def chunk34 : ℕ × ℕ := (64, 0x460d42a8b9022274020370460ac0281118208c130230685e45e1e706879c0e01906a0ac1001904610c130430561340e01102226c0287f1cc0340e01904c154448fd0561340b00d022304038c12202740282b02801c13085)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block34 : checked 2817 chunk34.1 chunk34.2 = true := by decide

private def chunk35 : ℕ × ℕ := (64, 0x1fa0ac0b00d04c1fc0e07325c064088550280441307101a154308a70401840c87f00b2dc398110ec7c40881100e37c0c83501a0640b03504c0d41180d00e9940e011374064038070aa1341a04d0400ac0888901a10c0ca15)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block35 : checked 2881 chunk35.1 chunk35.2 = true := by decide

private def chunk36 : ℕ × ℕ := (64, 0x102e40e1453380140c8610646740407f01a1cc1302b00e10c218070680441a0071120440380d0101841306102c0dc0b07f04c2140b2e70ecba40889d09a29c1a82b00a2740c89b1fa514131270641341582b0fe0643b011)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block36 : checked 2945 chunk36.1 chunk36.2 = true := by decide

private def chunk37 : ℕ × ℕ := (64, 0xa10c3984d0e28840387f022224130710100d4a40432681840402b00a1fc0684d0c2184a40a704c1341a01101a5e41583501a0ac0401104c10c100c10e608c6087f0680340384d0380441a0fd0ec1cc130730380d4a280d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block37 : checked 3009 chunk37.1 chunk37.2 = true := by decide

private def chunk38 : ℕ × ℕ := (64, 0x14e0340202b0e60d4028350101342182b068df4068110a00442187f13a0341580d06a0d41901109a1cc308070fe0441019d01a01c5c8110b0014608350a0d04130430a01340880d0e20440e28706a1c40507300e0646f927)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block38 : checked 3073 chunk38.1 chunk38.2 = true := by decide

private def chunk39 : ℕ × ℕ := (64, 0x863f40281904c214388fd0462240b07104c0453282b0c21840b08504c184130432201c40b02300a3f40880d01a01c1301104c3040b0610a02740500d01a08c1a8350282240e0a701a18415a8301a08c3986108622406ba7)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block39 : checked 3137 chunk39.1 chunk39.2 = true := by decide

private def chunk40 : ℕ × ℕ := (64, 0x101fc1a82b04c29c1307301a1844e80d02837c2a8110b004402055022214068c104c0342684d010154130350221c40209d0562e40211b06a08c0cd3f04c79c1303504c08c1a8070140341b88904d0ac1303702c08c068c1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block40 : checked 3201 chunk40.1 chunk40.2 = true := by decide

private def chunk41 : ℕ × ℕ := (64, 0x4c0ac3f87105608c0884302246c088110c40d42682b06410c0280d04c08c13011164044050c10220340288904c49c4e91b10410c1584300e0ac088730560446f807038304038350101cc3883506e01c1a00d10403408861)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block41 : checked 3265 chunk41.1 chunk41.2 = true := by decide

private def chunk42 : ℕ × ℕ := (64, 0x321340509d00a0d42186102c0d4538890221c40392704c154880c10687c40899d0c20ac388350b0064398710682744e88505608c0201102c8cc1302b02c5141a07313a2740884d0101840401101a0ac020610100ac0c811)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block42 : checked 3329 chunk42.1 chunk42.2 = true := by decide

private def chunk43 : ℕ × ℕ := (64, 0x4c044068110283041a0350320443f83502279c1584301a1c48804d0080341007302830408ac904c154309275d8014068c10220342687f0100dc04011028b9c0682b0401fc3b1db0ec044939e70380340a00d13a1844e811)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block43 : checked 3393 chunk43.1 chunk43.2 = true := by decide

private def chunk44 : ℕ × ℕ := (64, 0x6a0d44d84d01a0d40694501a0d40684d0681cc1a82301a10c2689d1360ac1316d02c1341a04d04c034020fd064014020050c208c0e19d00a0d4158110860ac1a83704c1fc1189d0220dc1304d0e210c0887f06a0ac04005)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block44 : checked 3457 chunk44.1 chunk44.2 = true := by decide

private def chunk45 : ℕ × ℕ := (64, 0x1a1540b03509a034041272201cc0e07f09a034131e70460640682350e2141b8df02c0d40683500e18438871046184130610561fc0e0710e21fc0c8c113a0d40b0351821340b11b104fbc0e09d0320440b02304c18413061)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block45 : checked 3521 chunk45.1 chunk45.2 = true := by decide

private def chunk46 : ℕ × ℕ := (64, 0x680340884d0080340a0431360ac038190100440b00700a1c40202b056044020611820d40c81101a29c0888504c1844e88906a1c40406101a08c0400501a064040110e20ac0e0110680343b0550640341a8110321fc158a7)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block46 : checked 3585 chunk46.1 chunk46.2 = true := by decide

private def chunk47 : ℕ × ℕ := (64, 0xe62247e82b01008c02019010ab4740c10101fc0b1e704c0ac0883706a3f44101106a1540200704c03419305040a1c9385501a0141a0230141843989d022154088890220ac1591f0e21c40c81102c1fc388b90107c405011)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block47 : checked 3649 chunk47.1 chunk47.2 = true := by decide

private def chunk48 : ℕ × ℕ := (64, 0x2c0d46f8230401840a01104649c0e005022184218710e23f4538350402740b2870228541584d068064100050e2134088350a05e41926506808c0888904c0343f87f0102140389d04006426a8701401c0b01102c1cc1a061)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block48 : checked 3713 chunk48.1 chunk48.2 = true := by decide

private def chunk49 : ℕ × ℕ := (64, 0x380d40502b0220441a8370321fc0411b01a0ac2180d2900140401102c0440884314e674b80a7014134130df0140641a09d04c01c2a8110680440b03501a2241582b1183041917900a034158af14e1840880d22029c53823)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block49 : checked 3777 chunk49.1 chunk49.2 = true := by decide

private def chunk50 : ℕ × ℕ := (64, 0x560dc0b0110320d41302305608c1a01100a29c590110640643f8111be0dc1309d02c034028730221cc0e02b0220440884d0220ac268b933826c1319d0081840b0230ec1840201104c0442c01106e1841a0b90e20140b04d)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block50 : checked 3841 chunk50.1 chunk50.2 = true := by decide

private def chunk51 : ℕ × ℕ := (64, 0x100d4042530fe1fc11ca901a79c0c9450fe5143084d0fe184020110460ac130370400641309d00a8a40419d022b9c0e02b022044118df01401c1302b0c2044398df04c2240c81103801c6d02306e1841589d04c10c08855)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block51 : checked 3905 chunk51.1 chunk51.2 = true := by decide

private def chunk52 : ℕ × ℕ := (64, 0x2c0ac068610280acce00702c1540380d1041840382b25c08c4e87f0e601c5389d0652dc950430083042c00d1180441000d06a0dc043ef04088c2a8fd0380ac0405504c154130110281341b8610221fc3b00d0401fc0a0c1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block52 : checked 3969 chunk52.1 chunk52.2 = true := by decide

private def chunk53 : ℕ × ℕ := (64, 0x5060d4130070101c41583517229c608731120ac042230143040b0df0ec79c0403702c0ac0500701429c0400d0c2064038430088cc0507301a1fc130110103040880704649c0b0710220342807f1041fc0c82b0228a404037)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block53 : checked 4033 chunk53.1 chunk53.2 = true := by decide

private def chunk54 : ℕ × ℕ := (64, 0x1a0443987f0380440e0550e2134130430e601c040610222743080d0e20d40409b0681cc1a04d104274042e706ea0c3100d0682240a28301029c0e00d42a514219790108cc1a8c10ec01c2c02b2e00d41a08900eb2413023)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block54 : checked 4097 chunk54.1 chunk54.2 = true := by decide

private def chunk55 : ℕ × ℕ := (64, 0xb01fc0884d0aad04130230088cc1583501a0ac1307118208c088110380d4088c104688c388df0fe0440881901a10c2804302249c100050222741a04304c0d43889d038044f880d04c304050c10100441a86142a29c19061)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block55 : checked 4161 chunk55.1 chunk55.2 = true := by decide

private def chunk56 : ℕ × ℕ := (64, 0x4c1fc5904306a1cc4e81100829c0c8370b00dc0402304c1840b01106808c15873022304068350080ac0686104c0341a0890fe6743084d00a044388190e20141309d01a01c26835008064130610381341309d09a5143f843)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block56 : checked 4225 chunk56.1 chunk56.2 = true := by decide

private def chunk57 : ℕ × ℕ := (64, 0x101fc1a0c106a0ac040192541841307f0140343892704c01c10073032184038890145b41317904013403ac9068a1c1309b1120d41012706410c3091b0460d42c01104c1cc158430fe0d4038fd0561cc040a7028184219f1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block57 : checked 4289 chunk57.1 chunk57.2 = true := by decide

private def chunk58 : ℕ × ℕ := (64, 0x338184039e70401c41300d0aa01c088350b00341a89d00eb240c80501a0140402300e0440680d0c226c0409d0ec304a40610381fc0411f010224308350680340e09d03229c950df0fe1540502b04c1c4190613b010c10061)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block58 : checked 4353 chunk58.1 chunk58.2 = true := by decide

private def chunk59 : ℕ × ℕ := (64, 0x4c29c118110681cc7e8190e21340200d0560140b1db3b02e41a179022a1c0285516410c1000d0a0b244284d01a1542187f0080d41309d01a10c11a3306a1cc08837010c14020df010044020a70680d40e007010a1c3089b)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block59 : checked 4417 chunk59.1 chunk59.2 = true := by decide

private def chunk60 : ℕ × ℕ := (64, 0xe20d42811b04601c5380503803404071104034132290694fc0e0113ce1cc03a33046224130a7178ab4130110c20ac038890560dc268350b02243983501a0ac0c83516449c971e7104df41a02b0141cc0b0230221840b223)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block60 : checked 4481 chunk60.1 chunk60.2 = true := by decide

private def chunk61 : ℕ × ℕ := (64, 0xe61844e80504c1541189d0141c40281102201c3b00506a1840406104c01c388374ca304538610320440884300e0641304d16403498ba913a1c4130110c21843b04d25c47c0684d11208c1a82b04c3043987101a1c404145)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block61 : checked 4545 chunk61.1 chunk61.2 = true := by decide

private def chunk62 : ℕ × ℕ := (64, 0x220440299d1641841300701b1bc02a8702c10c0b07106a15408807040214020df0b00640880d0860640b02b0101842681102c304269790101fc1007f04c1fc1017903829c0c86100e1fc1a0070080340881104c29c3087f)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block62 : checked 4609 chunk62.1 chunk62.2 = true := by decide

private def chunk63 : ℕ × ℕ := (64, 0x6810c6087100a0442181106879c088190e21c41300d01446c5e02b0100dc1a127022134158a70381fc0b00513a2e41b80d2841344d99d04c0442c00706e46c027190221cc0e09d02c0d4308430103f41a0730080ac21873)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block63 : checked 4673 chunk63.1 chunk63.2 = true := by decide

private def chunk64 : ℕ × ℕ := (64, 0x3201c1301108608c068350461340506102246c1301101010c2c2c900a2240a179040854021450108cc0a11f1046741a8610082744287f01a9940c82b01a0341307306437c1953904c1cc0403509a0ac190df04079c41019)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block64 : checked 4737 chunk64.1 chunk64.2 = true := by decide

private def chunk65 : ℕ × ℕ := (64, 0xb01fc06835022044190730400441a09b00aa1c21835022034218df3ce1541586104c0440c8190b010c0687302c034102831040ac0b06104c1c44480d10a2140e061022274132e902c0d44488506829c740c11125140402b)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block65 : checked 4801 chunk65.1 chunk65.2 = true := by decide

private def chunk66 : ℕ × ℕ := (64, 0x1641cc1005506a06406871022c1406acb06ab9c0406113a304118c102c0440402b0222742a91b0641840c819008274158050e61c40e0710461fc3082b0561843f80d04c29c028190381543081900a0444128301406413005)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block66 : checked 4865 chunk66.1 chunk66.2 = true := by decide

private def chunk67 : ℕ × ℕ := (64, 0x1479c0b07104c37c0385504c1fc0c8a700e0d40280d14e0d4130610640440c8c11040643083501a064590710aa1840401904c0dc0881909a2141311f01a01c448190865140cb050868a40e0110080341303706403415871)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block67 : checked 4929 chunk67.1 chunk67.2 = true := by decide

private def chunk68 : ℕ × ℕ := (8, 0x1079c2c0350561cc97007)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block68 : checked 4993 chunk68.1 chunk68.2 = true := by decide

private def data : List (ℕ × ℕ) := [
  chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7,
  chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15,
  chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23,
  chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31,
  chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39,
  chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47,
  chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54, chunk55,
  chunk56, chunk57, chunk58, chunk59, chunk60, chunk61, chunk62, chunk63,
  chunk64, chunk65, chunk66, chunk67, chunk68
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified : checkedChunks 641 data = true := by
  refine prependChecked block0 ?_
  refine prependChecked block1 ?_
  refine prependChecked block2 ?_
  refine prependChecked block3 ?_
  refine prependChecked block4 ?_
  refine prependChecked block5 ?_
  refine prependChecked block6 ?_
  refine prependChecked block7 ?_
  refine prependChecked block8 ?_
  refine prependChecked block9 ?_
  refine prependChecked block10 ?_
  refine prependChecked block11 ?_
  refine prependChecked block12 ?_
  refine prependChecked block13 ?_
  refine prependChecked block14 ?_
  refine prependChecked block15 ?_
  refine prependChecked block16 ?_
  refine prependChecked block17 ?_
  refine prependChecked block18 ?_
  refine prependChecked block19 ?_
  refine prependChecked block20 ?_
  refine prependChecked block21 ?_
  refine prependChecked block22 ?_
  refine prependChecked block23 ?_
  refine prependChecked block24 ?_
  refine prependChecked block25 ?_
  refine prependChecked block26 ?_
  refine prependChecked block27 ?_
  refine prependChecked block28 ?_
  refine prependChecked block29 ?_
  refine prependChecked block30 ?_
  refine prependChecked block31 ?_
  refine prependChecked block32 ?_
  refine prependChecked block33 ?_
  refine prependChecked block34 ?_
  refine prependChecked block35 ?_
  refine prependChecked block36 ?_
  refine prependChecked block37 ?_
  refine prependChecked block38 ?_
  refine prependChecked block39 ?_
  refine prependChecked block40 ?_
  refine prependChecked block41 ?_
  refine prependChecked block42 ?_
  refine prependChecked block43 ?_
  refine prependChecked block44 ?_
  refine prependChecked block45 ?_
  refine prependChecked block46 ?_
  refine prependChecked block47 ?_
  refine prependChecked block48 ?_
  refine prependChecked block49 ?_
  refine prependChecked block50 ?_
  refine prependChecked block51 ?_
  refine prependChecked block52 ?_
  refine prependChecked block53 ?_
  refine prependChecked block54 ?_
  refine prependChecked block55 ?_
  refine prependChecked block56 ?_
  refine prependChecked block57 ?_
  refine prependChecked block58 ?_
  refine prependChecked block59 ?_
  refine prependChecked block60 ?_
  refine prependChecked block61 ?_
  refine prependChecked block62 ?_
  refine prependChecked block63 ?_
  refine prependChecked block64 ?_
  refine prependChecked block65 ?_
  refine prependChecked block66 ?_
  refine prependChecked block67 ?_
  refine prependChecked block68 ?_
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem holdsInRange (n : ℕ) (hl : 641 ≤ n) (hh : n ≤ 5000) : Holds n := by
  have size : (data.map Prod.fst).sum = 4360 := by decide
  exact checkedChunks_sound verified hl (by rw [size]; omega)

theorem finite : OMA.R_oeis_a187808_R2_H2_R1_H2_R1.H1 := by
  constructor
  · intro n hl hh
    exact (holdsInRange n hl hh).1
  · intro n hl hh hex
    exact (holdsInRange n hl hh).2 hex

end A187808Certificate

theorem OMA.solution : OMA.R_oeis_a187808_R2_H2_R1_H2_R1.H1 :=
  A187808Certificate.finite
