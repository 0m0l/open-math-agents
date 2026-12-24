import OMAStatements.S_oeis_a322043

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a322043
open PowerSeries

private lemma coeff_mul_one_sub_pow_gt (F : PowerSeries ℤ) {k m : ℕ} (hkm : k < m) (r : ℕ) :
    coeff k (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r) = coeff k F := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

private lemma coeff_prod_Icc_extend {k M : ℕ} (hkM : k ≤ M) :
    coeff k (∏ m ∈ Finset.Icc 1 k, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) =
      coeff k (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = k + d := ⟨M - k, by omega⟩
  clear hkM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, show k + (d + 1) = (k + d) + 1 by omega,
        Finset.prod_Icc_succ_top (by omega),
        coeff_mul_one_sub_pow_gt _ (by omega) 15]

private def subShift (m : ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (· - ·) v (List.replicate m 0 ++ v)

private lemma subShift_length (m : ℕ) (v : List ℤ) :
    (subShift m v).length = v.length := by
  simp [subShift]

private lemma subShift_spec (m : ℕ) (v : List ℤ) (F : PowerSeries ℤ)
    (hlen : v.length = 54)
    (hv : ∀ i < 54, v[i]? = some (coeff i F)) :
    ∀ i < 54, (subShift m v)[i]? = some (coeff i (F * ((1 : PowerSeries ℤ) - X ^ m))) := by
  intro i hi
  have hvi : v[i]? = some (coeff i F) := hv i hi
  have hi_v : i < v.length := by omega
  have hget_v : v[i] = coeff i F := by
    rw [List.getElem?_eq_getElem hi_v] at hvi
    injection hvi
  rw [subShift, List.getElem?_eq_getElem (by simp [hi_v]), List.getElem_zipWith]
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hget_v]
  congr 1
  congr 1
  by_cases hmi : m ≤ i
  · rw [if_pos hmi, List.getElem_append_right (by simp [hmi])]
    simp only [List.length_replicate]
    have hvim := hv (i - m) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hvim
    injection hvim
  · rw [if_neg hmi, List.getElem_append_left (by simp; omega)]
    simp

private def powStep (m : ℕ) : ℕ → List ℤ → List ℤ
  | 0, v => v
  | r + 1, v => subShift m (powStep m r v)

private lemma powStep_length (m r : ℕ) (v : List ℤ) :
    (powStep m r v).length = v.length := by
  induction r with
  | zero => rfl
  | succ r ih => rw [powStep, subShift_length, ih]

private lemma powStep_spec (m r : ℕ) (v : List ℤ) (F : PowerSeries ℤ)
    (hlen : v.length = 54)
    (hv : ∀ i < 54, v[i]? = some (coeff i F)) :
    ∀ i < 54, (powStep m r v)[i]? =
      some (coeff i (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r)) := by
  induction r with
  | zero =>
    intro i hi
    simpa [powStep] using hv i hi
  | succ r ih =>
    intro i hi
    rw [powStep, pow_succ, ← mul_assoc]
    exact subShift_spec m (powStep m r v) (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r)
      (by rw [powStep_length, hlen]) ih i hi

private def initVec54 : List ℤ := 1 :: List.replicate 53 0

private def eta15Vec : ℕ → List ℤ
  | 0 => initVec54
  | m + 1 => powStep (m + 1) 15 (eta15Vec m)

private def eta15Run : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, v => v
  | k + 1, m, v => eta15Run k (m + 1) (powStep (m + 1) 15 v)

private lemma eta15Vec_add (a b : ℕ) :
    eta15Vec (a + b) = eta15Run b a (eta15Vec a) := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + 1) + b by omega, ih (a + 1)]
    rfl

private lemma eta15Vec_length (M : ℕ) : (eta15Vec M).length = 54 := by
  induction M with
  | zero => simp [eta15Vec, initVec54]
  | succ m ih => rw [eta15Vec, powStep_length, ih]

private lemma eta15Vec_spec (M : ℕ) :
    ∀ i < 54, (eta15Vec M)[i]? =
      some (coeff i (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 15)) := by
  induction M with
  | zero =>
    intro i hi
    have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [hIcc, Finset.prod_empty, eta15Vec, initVec54]
    rcases i with _ | i
    · simp
    · simp only [List.getElem?_cons_succ, List.getElem?_replicate, show i < 53 by omega,
        ite_true, coeff_one, if_neg (Nat.succ_ne_zero i)]
  | succ m ih =>
    intro i hi
    rw [eta15Vec, Finset.prod_Icc_succ_top (by omega)]
    exact powStep_spec (m + 1) 15 (eta15Vec m)
      (∏ j ∈ Finset.Icc 1 m, ((1 : PowerSeries ℤ) - X ^ j) ^ 15)
      (eta15Vec_length m) ih i hi

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_2 : eta15Vec 2 = ([1, -15, 90, -230, -105, 2247, -4900, -2340, 28275, -37245, -48750, 188370, -93275, -385035, 632400, 189008, -1402470, 903930, 1506260, -2521260, -142506, 3223350, -2035800, -2035800, 3223350, -142506, -2521260, 1506260, 903930, -1402470, 189008, 632400, -385035, -93275, 188370, -48750, -37245, 28275, -2340, -4900, 2247, -105, -230, 90, -15, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_4 : eta15Vec 4 = ([1, -15, 90, -245, 105, 1122, -2695, 1335, 2325, -3380, 11775, -31395, 8760, 54075, -38235, 67280, -264135, 5955, 548660, -85395, 287175, -1905720, -679575, 3474435, 1577680, 2454753, -10876785, -9582580, 12266745, 17020455, 26013712, -38671155, -67695180, -105635, 69993315, 172982394, -30716215, -260593905, -225660420, 38330075, 651346284, 405187545, -398892365, -1041792780, -858999855, 1148958059, 1968178380, 877834425, -1836552900, -3848451555, -605875101, 3555070870, 5443698585, 1083486495] : List ℤ) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, eta15Vec_add 2 2, eta15Vec_2]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_6 : eta15Vec 6 = ([1, -15, 90, -245, 105, 1107, -2485, 210, 4650, -1280, -6525, -9150, 35340, -7875, -57060, 56610, 15915, -21810, -139445, 188580, 241905, -563370, 139200, 202500, 62770, -598170, 407160, 2079975, -2817345, -729030, 795028, 955050, -1233255, 1348375, 11162040, -11459742, -9184555, -2748390, 5000505, 2819095, 11907594, 58307310, -35922440, -58766160, -59246340, -12515036, 26791560, 98471760, 317307570, -9171810, -233626962, -445518820, -364584435, -117512505] : List ℤ) := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, eta15Vec_add 4 2, eta15Vec_4]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_8 : eta15Vec 8 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2405, -4200, -7050, 17160, 12795, -22830, -17640, -28455, 88215, 61030, -90135, -170895, -10640, 425775, 29625, -340785, -539445, 312825, 1119825, -19455, -1137765, -1823372, 1897725, 2622660, -339595, -3881835, -2544945, 5810765, 3585150, -1595655, -11469895, -434880, 13295235, 8966895, -8139525, -23010600, 10759843, 16809105, 8893005, -36205720, -21566085, 35766933, 47783770, 14170830, -83534670] : List ℤ) := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, eta15Vec_add 6 2, eta15Vec_6]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_10 : eta15Vec 10 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8175, 19485, 14895, -41010, 3030, 5895, 12390, 24310, 7590, 4035, -169340, -58200, 294285, 265440, -270435, -290325, -257855, -49455, 821010, 667098, 338100, -2248950, -1984420, 2001540, 2754120, 1854455, -1448250, -4622730, -4959090, 2346690, 9818865, 10105620, -8267325, -19804125, -4181905, 6930225, 24870660, 17262130, -14250375, -42047076, -31449955, 31886925, 77185260] : List ℤ) := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, eta15Vec_add 8 2, eta15Vec_8]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_12 : eta15Vec 12 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13770, -38685, 5130, -12285, 33060, 58660, -68235, -32565, -73190, 124380, 123285, -244080, 114240, 244725, -277595, -324555, -151905, 481848, 1023600, -222525, -582000, -1746885, -570930, 3013525, -178800, 270510, 1929285, -1233510, -4043340, -6018225, 2203275, 11513040, 6967170, 826125, -13677765, -22042505, 6500130, 10722774, 10394295, 23311440, 8972715] : List ℤ) := by
  rw [show (12 : ℕ) = 10 + 2 from rfl, eta15Vec_add 10 2, eta15Vec_10]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_14 : eta15Vec 14 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 4005, -9960, 35160, 40480, -47565, 1785, -149015, 87780, 219435, -61380, -58335, -257145, 94780, 184950, -51630, 135573, -238065, -79725, 507585, 132690, -478905, -1154600, -378675, 2024385, 1561630, 369090, -1749615, -3076030, -1296870, 915060, 3789420, 2314950, -29475, 167695, 990405, -5016576, -9635855, -6482670, 5054040] : List ℤ) := by
  rw [show (14 : ℕ) = 12 + 2 from rfl, eta15Vec_add 12 2, eta15Vec_12]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_16 : eta15Vec 16 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34035, 42805, -45465, -16395, -128345, 122130, 143610, -97980, 37815, -74445, -77795, -316800, 319170, 652728, -150090, -451545, -634065, 204315, 321930, 1053025, 117435, -2290590, 50680, 1711665, 970785, -834280, -477120, 38235, -4262255, -326970, 6589800, 4858290, -605070, -6411786, -6039305, -5573745, 8404755] : List ℤ) := by
  rw [show (16 : ℕ) = 14 + 2 from rfl, eta15Vec_add 14 2, eta15Vec_14]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_18 : eta15Vec 18 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46590, -14070, -126245, 103950, 164280, -63630, -38010, -111045, 18355, -134100, 146595, 150978, 220710, 65730, -547665, -159855, -832020, 1099105, 1038285, -154140, 258040, -2275260, -136080, 361445, 932205, 1868685, -355130, -556245, -2972970, -1558305, 1625805, 5706489, 2205365, -2333520, -3807495] : List ℤ) := by
  rw [show (18 : ℕ) = 16 + 2 from rfl, eta15Vec_add 16 2, eta15Vec_16]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_20 : eta15Vec 20 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127370, 106275, 166380, -81810, -17340, -76695, -57470, -170700, 242745, 333678, 48135, -436020, -176865, 357420, -745620, 735055, -117240, -100410, 1166590, -164355, 191295, -3696655, -463410, 3392460, 1458280, 1127355, -376920, -2198880, -4849590, -62556, 2924465, 6018480, 11655] : List ℤ) := by
  rw [show (20 : ℕ) = 18 + 2 from rfl, eta15Vec_add 18 2, eta15Vec_18]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_22 : eta15Vec 22 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165255, -79485, -15240, -94875, -36800, -136350, 166920, 297078, 144285, -253320, -349440, -144330, -374820, 1252330, -30840, -464460, 11065, -110505, 1098270, -1578100, -148335, -691185, 182680, 2579955, 1147740, -187230, -1849455, -849981, -4862005, -161865, 3818130] : List ℤ) := by
  rw [show (22 : ℕ) = 20 + 2 from rfl, eta15Vec_add 20 2, eta15Vec_20]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_24 : eta15Vec 24 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16365, -92550, -34700, -154530, 187590, 331428, 68460, -289920, -253290, 38370, -547395, 750580, 339960, 52815, 97465, -474555, -57255, -1524250, 758640, 1427490, 496180, -1496040, -140160, 1239825, -204780, 1090494, -2150620, -621240, -3564255] : List ℤ) := by
  rw [show (24 : ℕ) = 22 + 2 from rfl, eta15Vec_add 22 2, eta15Vec_22]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_26 : eta15Vec 26 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35825, -152205, 189690, 313248, 89130, -255570, -329115, 1770, -451245, 933280, 167385, -448935, 468265, 42720, 29145, -1888300, -396885, 1481340, 1403155, 622635, 173340, -2836050, -1494255, 2525199, -518245, 1293690, -732855] : List ℤ) := by
  rw [show (26 : ℕ) = 24 + 2 from rfl, eta15Vec_add 24 2, eta15Vec_24]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_28 : eta15Vec 28 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188565, 315573, 91230, -273750, -308445, 36120, -527070, 896680, 263535, -266235, 295690, -459030, 399945, -1371025, -310485, 1117290, 247630, 676485, 1080315, -717375, -1180755, -1550676, -1807720, 2728515, 897945] : List ℤ) := by
  rw [show (28 : ℕ) = 26 + 2 from rfl, eta15Vec_add 26 2, eta15Vec_26]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_30 : eta15Vec 30 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90105, -271425, -306345, 17940, -506400, 931030, 187710, -302835, 391840, -276330, 227370, -1872775, 60315, 1634565, 334030, 312435, -75210, -663525, -273780, 567999, -1494220, -1347360, -391530] : List ℤ) := by
  rw [show (30 : ℕ) = 28 + 2 from rfl, eta15Vec_add 28 2, eta15Vec_28]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_32 : eta15Vec 32 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307470, 20265, -504300, 912850, 208380, -268485, 316015, -312930, 323520, -1690075, -112260, 1132815, 704830, 829710, 11190, -1027575, -1429305, 621849, -587245, 771315, -78030] : List ℤ) := by
  rw [show (32 : ℕ) = 30 + 2 from rfl, eta15Vec_add 30 2, eta15Vec_30]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_34 : eta15Vec 34 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505425, 915175, 210480, -286665, 336685, -278580, 247695, -1726675, -16110, 1315515, 532255, 327960, 381990, -510300, -1342905, 257799, -1742770, 825165, 828945] : List ℤ) := by
  rw [show (34 : ℕ) = 32 + 2 from rfl, eta15Vec_add 32 2, eta15Vec_32]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_36 : eta15Vec 36 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209355, -284340, 338785, -296760, 268365, -1692325, -91935, 1278915, 628405, 510660, 209415, -1012050, -972105, 775074, -1656370, 461115, -326580] : List ℤ) := by
  rw [show (36 : ℕ) = 34 + 2 from rfl, eta15Vec_add 34 2, eta15Vec_34]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_38 : eta15Vec 38 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337660, -294435, 270465, -1710505, -71265, 1313265, 552580, 474060, 305565, -829350, -1144680, 273324, -1285570, 978390, -240180] : List ℤ) := by
  rw [show (38 : ℕ) = 36 + 2 from rfl, eta15Vec_add 36 2, eta15Vec_36]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_40 : eta15Vec 40 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269340, -1708180, -69165, 1295085, 573250, 508410, 229740, -865950, -1048530, 456024, -1458145, 476640, 130620] : List ℤ) := by
  rw [show (40 : ℕ) = 38 + 2 from rfl, eta15Vec_add 38 2, eta15Vec_38]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_42 : eta15Vec 42 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70290, 1297410, 575350, 490230, 250410, -831600, -1124355, 419424, -1361995, 659340, -41955] : List ℤ) := by
  rw [show (42 : ℕ) = 40 + 2 from rfl, eta15Vec_add 40 2, eta15Vec_40]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_44 : eta15Vec 44 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70305, 1297620, 574225, 492555, 252510, -849780, -1103685, 453774, -1437820, 622740, 54195] : List ℤ) := by
  rw [show (44 : ℕ) = 42 + 2 from rfl, eta15Vec_add 42 2, eta15Vec_42]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_46 : eta15Vec 46 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70305, 1297620, 574210, 492765, 251385, -847455, -1101585, 435594, -1417150, 657090, -21630] : List ℤ) := by
  rw [show (46 : ℕ) = 44 + 2 from rfl, eta15Vec_add 44 2, eta15Vec_44]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_48 : eta15Vec 48 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70305, 1297620, 574210, 492765, 251370, -847245, -1102710, 437919, -1415050, 638910, -960] : List ℤ) := by
  rw [show (48 : ℕ) = 46 + 2 from rfl, eta15Vec_add 46 2, eta15Vec_46]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_50 : eta15Vec 50 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70305, 1297620, 574210, 492765, 251370, -847245, -1102725, 438129, -1416175, 641235, 1140] : List ℤ) := by
  rw [show (50 : ℕ) = 48 + 2 from rfl, eta15Vec_add 48 2, eta15Vec_48]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_52 : eta15Vec 52 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70305, 1297620, 574210, 492765, 251370, -847245, -1102725, 438129, -1416190, 641445, 15] : List ℤ) := by
  rw [show (52 : ℕ) = 50 + 2 from rfl, eta15Vec_add 50 2, eta15Vec_50]
  decide

set_option maxHeartbeats 2000000 in
private lemma eta15Vec_53 : eta15Vec 53 = ([1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130, 337645, -294225, 269325, -1707970, -70305, 1297620, 574210, 492765, 251370, -847245, -1102725, 438129, -1416190, 641445, 0] : List ℤ) := by
  rw [show (53 : ℕ) = 52 + 1 from rfl, eta15Vec_add 52 1, eta15Vec_52]
  decide

private lemma eta15Vec_53_check :
    (∀ k : Fin 53, (eta15Vec 53)[k.1]? ≠ some 0) ∧
      (eta15Vec 53)[53]? = some 0 := by
  rw [eta15Vec_53]
  decide

private lemma not_Z_lt_53 {k : ℕ} (hk : k < 53) : ¬ Z k := by
  unfold Z
  rw [coeff_prod_Icc_extend (M := 53) (by omega)]
  intro h0
  have hspec := eta15Vec_spec 53 k (by omega)
  rw [h0] at hspec
  exact eta15Vec_53_check.1 ⟨k, hk⟩ hspec

private lemma Z_53 : Z 53 := by
  unfold Z
  have hspec := eta15Vec_spec 53 53 (by omega)
  rw [eta15Vec_53_check.2] at hspec
  injection hspec with h
  exact h.symm

private def qSeq (m : ℕ) : ℕ := 53 + 429 * m * (m + 1) / 2

private lemma two_mul_qSeq (m : ℕ) : 2 * qSeq m = 106 + 429 * m * (m + 1) := by
  unfold qSeq
  have hdvd : 2 ∣ 429 * m * (m + 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.even_mul_succ_self m).two_dvd 429
  have hmul := Nat.two_mul_div_two_of_even (even_iff_two_dvd.mpr hdvd)
  omega

private lemma qSeq_strictMono : StrictMono qSeq := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h1 := two_mul_qSeq m
  have h2 := two_mul_qSeq (m + 1)
  have hlt : 2 * qSeq m < 2 * qSeq (m + 1) := by
    rw [h1, h2]
    nlinarith
  omega

private lemma strictMono_eq_of_same_pred {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ k, f k = m) :
    ∀ k, Nat.nth p k = f k := by
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem hf.injective ?_
    intro k
    exact (hp (f k)).mpr ⟨k, rfl⟩
  have hg_mono : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hg_mem : ∀ k, p (Nat.nth p k) := Nat.nth_mem_of_infinite hinf
  have hg_surj : ∀ m, p m → ∃ j, Nat.nth p j = m := by
    let _ : DecidablePred p := Classical.decPred p
    intro m hm
    exact ⟨Nat.count p m, Nat.nth_count hm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j₁, hj₁⟩ := (hp (Nat.nth p k)).mp (hg_mem k)
    have hkj₁ : k ≤ j₁ := by
      by_contra hlt
      have hlt' : j₁ < k := by omega
      have heq := ih j₁ hlt'
      rw [hj₁] at heq
      exact absurd (hg_mono.injective heq) (by omega)
    have hle₁ : f k ≤ Nat.nth p k := by
      rw [← hj₁]
      exact hf.monotone hkj₁
    obtain ⟨j₂, hj₂⟩ := hg_surj (f k) ((hp (f k)).mpr ⟨k, rfl⟩)
    have hkj₂ : k ≤ j₂ := by
      by_contra hlt
      have hlt' : j₂ < k := by omega
      have heq := ih j₂ hlt'
      rw [hj₂] at heq
      exact absurd (hf.injective heq) (by omega)
    have hle₂ : Nat.nth p k ≤ f k := by
      rw [← hj₂]
      exact hg_mono.monotone hkj₂
    omega

private lemma closed_from_a (ha_succ : ∀ m : ℕ, a (m + 1) = qSeq m) :
    ∀ n : ℕ, 1 ≤ n → 2 * (a n : ℤ) = 429 * (n : ℤ) ^ 2 - 429 * (n : ℤ) + 106 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [ha_succ m]
  have h2 := congrArg (Nat.cast (R := ℤ)) (two_mul_qSeq m)
  push_cast at h2 ⊢
  linarith

private lemma rec_from_closed
    (hclosed : ∀ n : ℕ, 1 ≤ n → 2 * (a n : ℤ) = 429 * (n : ℤ) ^ 2 - 429 * (n : ℤ) + 106) :
    ∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have c0 := hclosed (m + 4) (Nat.succ_pos _)
  have c1 := hclosed (m + 3) (Nat.succ_pos _)
  have c2 := hclosed (m + 2) (Nat.succ_pos _)
  have c3 := hclosed (m + 1) (Nat.succ_pos _)
  simp only [show m + 4 - 1 = m + 3 from rfl,
    show m + 4 - 2 = m + 2 from rfl,
    show m + 4 - 3 = m + 1 from rfl]
  push_cast at c0 c1 c2 c3
  linarith

private lemma ogf_from_a
    (ha_succ : ∀ m : ℕ, a (m + 1) = qSeq m)
    (hrec : ∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X * (53 + 323 * X + 53 * X ^ 2) := by
  set F : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have hlhs :
      F * (1 - X) ^ 3 =
        F + (-3 : ℤ) • (F * X ^ 1) + (3 : ℤ) • (F * X ^ 2) + (-1 : ℤ) • (F * X ^ 3) := by
    simp only [zsmul_eq_mul]
    ring
  have hrhs :
      (X * (53 + 323 * X + 53 * X ^ 2) : PowerSeries ℚ) =
        (53 : ℤ) • X ^ 1 + (323 : ℤ) • X ^ 2 + (53 : ℤ) • X ^ 3 := by
    simp only [zsmul_eq_mul]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn4 : 4 ≤ n
  · have hr : (a n : ℚ) = 3 * (a (n - 1) : ℚ) - 3 * (a (n - 2) : ℚ) + (a (n - 3) : ℚ) := by
      exact_mod_cast hrec n (by omega)
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
      show n - 3 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, ite_true, ite_false]
    norm_num
    linarith
  · have ha1 : a 1 = 53 := by rw [ha_succ 0]; decide
    have ha2 : a 2 = 482 := by rw [ha_succ 1]; decide
    have ha3 : a 3 = 1340 := by rw [ha_succ 2]; decide
    interval_cases n <;> simp [ha1, ha2, ha3] <;> norm_num

private lemma egf_from_a (ha_succ : ∀ m : ℕ, a (m + 1) = qSeq m) :
    PowerSeries.mk (fun n => (a (n + 1) : ℚ) / (n.factorial : ℚ)) =
      PowerSeries.C (1 / 2 : ℚ) * exp ℚ * (106 + 858 * X + 429 * X ^ 2) := by
  have hrhs_egf :
      PowerSeries.C (1 / 2 : ℚ) * exp ℚ * (106 + 858 * X + 429 * X ^ 2) =
        PowerSeries.C (53 : ℚ) * exp ℚ +
          PowerSeries.C (429 : ℚ) * (exp ℚ * X ^ 1) +
          PowerSeries.C (429 / 2 : ℚ) * (exp ℚ * X ^ 2) := by
    have h53 : PowerSeries.C (53 : ℚ) = PowerSeries.C (1 / 2 : ℚ) * 106 := by
      rw [← map_ofNat (PowerSeries.C (R := ℚ)) 106, ← map_mul]; norm_num
    have h429 : PowerSeries.C (429 : ℚ) = PowerSeries.C (1 / 2 : ℚ) * 858 := by
      rw [← map_ofNat (PowerSeries.C (R := ℚ)) 858, ← map_mul]; norm_num
    have h429_2 : PowerSeries.C (429 / 2 : ℚ) = PowerSeries.C (1 / 2 : ℚ) * 429 := by
      rw [← map_ofNat (PowerSeries.C (R := ℚ)) 429, ← map_mul]; norm_num
    rw [h53, h429, h429_2]
    ring
  rw [hrhs_egf]
  ext n
  simp only [coeff_mk, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply]
  match n with
  | 0 =>
    have ha1 : a 1 = 53 := by rw [ha_succ 0]; decide
    simp [ha1]
  | 1 =>
    have ha2 : a 2 = 482 := by rw [ha_succ 1]; decide
    simp [ha2]
    norm_num
  | m + 2 =>
    rw [show m + 2 + 1 = m + 3 from rfl]
    have h2a : 2 * (a (m + 3) : ℚ) = 106 + 429 * ((m : ℚ) + 2) * ((m : ℚ) + 3) := by
      rw [ha_succ (m + 2)]
      have hq := congrArg (Nat.cast (R := ℚ)) (two_mul_qSeq (m + 2))
      push_cast at hq
      linarith
    simp only [show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, ite_true]
    have hf1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hm_ne : (m.factorial : ℚ) ≠ 0 := by positivity
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hm2_ne : ((m : ℚ) + 2) ≠ 0 := by positivity
    rw [hf2, hf1]
    field_simp
    linarith

private lemma main_from_hyps
    (h₁ : ∀ m : ℕ, 0 < m → Z (53 + 429 * m * (m + 1) / 2))
    (h₂ : ∀ k : ℕ, 53 < k → Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2) :
    type_of% @OMA.S_oeis_a322043.main := by
  have hZ_iff : ∀ k : ℕ, Z k ↔ ∃ m : ℕ, qSeq m = k := by
    intro k
    constructor
    · intro hZk
      rcases lt_trichotomy k 53 with hlt | rfl | hgt
      · exact False.elim (not_Z_lt_53 hlt hZk)
      · exact ⟨0, rfl⟩
      · obtain ⟨m, rfl⟩ := h₂ k hgt hZk
        exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Z_53
      · exact h₁ m hm
  have hnth : ∀ m : ℕ, Nat.nth Z m = qSeq m :=
    strictMono_eq_of_same_pred qSeq_strictMono hZ_iff
  have ha_succ : ∀ m : ℕ, a (m + 1) = qSeq m := by
    intro m
    unfold a
    simpa using hnth m
  have hclosed := closed_from_a ha_succ
  have hrec := rec_from_closed hclosed
  exact ⟨ogf_from_a ha_succ hrec, hclosed, hrec, egf_from_a ha_succ⟩

namespace OMA.R_oeis_a322043_R1

/-- Heim–Neuhauser–Weiße vanishing family: every `53 + 429 * m * (m + 1) / 2` (`m > 0`) is a zero coefficient of `∏_{j ≥ 1} (1 - x^j)^15`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → OMA.S_oeis_a322043.Z (53 + 429 * m * (m + 1) / 2)

/-- Lehmer-type completeness for `η(τ)^15`: every zero coefficient strictly above `53` belongs to `53 + 429 * m * (m + 1) / 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 53 < k → OMA.S_oeis_a322043.Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322043.main :=
  main_from_hyps

end OMA.R_oeis_a322043_R1
