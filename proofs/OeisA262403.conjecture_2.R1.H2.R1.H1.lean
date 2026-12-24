import OMAReductions.R_OeisA262403_conjecture_2_R1_H2_R1

-- Step OeisA262403.conjecture_2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA262403.conjecture_2.R1.H2.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 4 < n → n ≤ 727 → OeisA262403.a n = 1 →     n ∈ ({5, 6, 7, 10, 12, 32, 38, 445, 727} : Finset ℕ)

/-! The packed table `words` of the prime counts `π(T(i))` for `i ≤ 727` (up to `T(727) = 264628`), and
`value`, `pairs`, `pairs_eq`, `locate`, `indexOf`, are taken from the merged certificate
`proofs/OeisA262403.conjecture_2.R1.H1.lean` (Pantelis Papageorgiou, PR #6533, shortened by futurum-dev).
The table is re-certified here with a lighter kernel count: above a bound `B`, a number below `(B+1)^2` is
prime exactly when it is coprime to `B!`, and `cnt` adds `1 / gcd (s + j) B!` over an interval.
For each unlisted `n` with `4 < n ≤ 727`, `witnesses[n]` packs two indices `k₁ < k₂` (as `k₁ + 1024 * k₂`)
whose partners `m = indexOf (π(T(n)) - π(T(k)))` give two decompositions, so `a n ≥ 2`. -/
namespace A262403Certificate
open OeisA262403

private def words : Array ℕ := #[
  19231450782760683968084954268349733401619062436295080381587882633164215245635415496388672697778393296114321757007683919978034582166504754468045952385024,
  62399935636153742255816266187534146847141294759489498022690716164469643201386699157889473518824979349722833130919515141311139800917481520206066074648675,
  126232020246755364501085771234417470294685376700120615660039400655119421047844779590883296018263831810300144784893745526183339607191929702734773990195512,
  209090968727505241937256961086075651041596706132110817214663160879838491244023933446361968281409718480032410386979614594863668545996472788291444260471413,
  310567616617471469187386054774031408430716361509475758269111175195954755682428625037649083299233233046574168800554195500261671451049145534773531776713739,
  429843597534331617737604283392915910278976999410115267790879994325803856845171000983067618886557789004076240367846331351218782836249705331609397900674556,
  564463840426236084662420683224981139171397685626720825082844570667677129299599453379128148791315296928550092694137929769198452112127511689463454554982474,
  716678807578419699572871931153293116346464009226202079079137529792462413921706744111793276239507661149174522007871298658853504722679827368115830455995101,
  884647219897166111970316288715120146984799025004960148893761602816241716562667441757628290766360178389437953035521600608073502633249209255857775582449093,
  1068778257451673628335968369832205279255823636744010591993894145619193831444230339044379176811040611931794330831608845061639889490442393509641837893980416,
  1271322366919005949016125061325255164203492172636404091843045024938652516994560084442635556212133499728475523516336329072089337524730445011537025514935430,
  1485323565161218102593217908933248725106792978376000256173719910895141535652883714468978845440205501777449899686027415334388804987817303096895046875682915,
  1717124049603524298961994694989866285560627682788998034643904968879335160154072118060322384375480283840619770085997279055183375358961689687310646179404927,
  1964064218472841147536309007846865644801735617499482333735377967736973859045893513100675186357005043212823074236349522027389499834688589221339489123705069,
  2223484373220736969295428998987248887378356922937504173498894555985034286343584176126870384715018778013376992987487456675704051468993080155538223755109801,
  2502545161943007215798695785394504720632620932013149082947022064978166137527053086516922646031626434848265387119088391037571537097084509749815969877731997,
  2792858415065800111899637534214688720172032311312000194504261433756531334358865137724011757255999130678568349976656309813363510883697271714338576684167151,
  3098106743850560830450043677893708079070925168351476643521623561262115360115481470073343149445236407666563909687144270213895104049198348860526426057225597,
  3417880965104341868531550900986063023032458497819956016079035690730154604440339199095743216865321443327488389145975195429442710998786139699388850517392209,
  3752385665741851572155157988979536670427060663228985131848210961176794305668425990257567633231505334378308245303100109823404130838752462220536749656523125,
  4103462159197231222573834864085662185644847644003571527406458594139741327742953269443952865111806834062500484150476130919638243938250214425255412086228951,
  4466200281513922509668794415532460509682422281483090599352546990738600640701701755737358229574188679664497027225299705662325393449211586422993744799682193,
  13946872725543551478447245258001647701854828592952107912336292839571911025342539161373792434472970350018388440470914]
private def value (i : ℕ) := (words[i/32]! >>> (16*(i%32))) % 65536

/-- `cnt M s l` sums `1 / gcd (s + j) M` for `j < l`. -/
private noncomputable def cnt (M s l : ℕ) : ℕ :=
  Nat.rec 0 (fun j acc => Nat.add acc (Nat.div 1 (Nat.gcd (Nat.add s j) M))) l

private theorem prime_iff (B n : ℕ) (hB : 1 ≤ B) (h1 : B < n) (h2 : n < (B+1)^2) :
    Nat.gcd n (Nat.factorial B) = 1 ↔ n.Prime := by
  constructor
  · intro hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ B := by
      by_contra hc'
      have := Nat.pow_le_pow_left (show B + 1 ≤ n.minFac by omega) 2
      omega
    have hd := Nat.dvd_factorial (Nat.minFac_pos n) hb
    have := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [hc] at this
    exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one this
  · exact fun hp => hp.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬ n ≤ B) ((hp.dvd_factorial).mp hd))

private theorem count_cnt (B s l : ℕ) (hB : 1 ≤ B) (h1 : B < s) (h2 : s + l ≤ (B+1)^2) :
    Nat.count Nat.Prime (s + l) = Nat.count Nat.Prime s + cnt (Nat.factorial B) s l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hstep : cnt (Nat.factorial B) s (l+1) =
        cnt (Nat.factorial B) s l + 1 / Nat.gcd (s + l) (Nat.factorial B) := rfl
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), hstep, Nat.add_assoc]
    congr 1
    have key := prime_iff B (s+l) hB (by omega) (by omega)
    have hpos : 0 < Nat.gcd (s + l) (Nat.factorial B) := Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos B)
    by_cases hp : (s + l).Prime
    · rw [if_pos hp, key.mpr hp]
    · rw [if_neg hp, Nat.div_eq_of_lt]
      have : Nat.gcd (s + l) (Nat.factorial B) ≠ 1 := fun h => hp (key.mp h)
      omega

private theorem tri_succ (i : ℕ) : Nat.triangular (i+1) + 1 = Nat.triangular i + 1 + (i+1) := by
  unfold Nat.triangular
  rw [show (i+1)*(i+1+1) = i*(i+1) + (i+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide)]
  omega

private theorem tri_le (i j : ℕ) (h : i ≤ j) : Nat.triangular i ≤ Nat.triangular j := by
  unfold Nat.triangular
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private noncomputable def verify (B i : ℕ) : Bool :=
  value (i+1) == value i + cnt (Nat.factorial B) (Nat.triangular i + 1) (i+1)

set_option maxRecDepth 4000 in
private theorem verified_small : ∀ i < 32, 7 ≤ i → verify 22 i = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem verified_big : ∀ i < 727, 32 ≤ i → verify 514 i = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem base : ∀ i < 8, Nat.count Nat.Prime (Nat.triangular i + 1) = value i := by decide +kernel

private theorem step (B i : ℕ) (hB : 1 ≤ B) (h1 : B < Nat.triangular i + 1)
    (h2 : Nat.triangular (i+1) + 1 ≤ (B+1)^2) (hv : verify B i = true) :
    Nat.count Nat.Prime (Nat.triangular (i+1) + 1) = Nat.count Nat.Prime (Nat.triangular i + 1) +
      (value (i+1) - value i) := by
  unfold verify at hv
  have hv' := beq_iff_eq.mp hv
  rw [tri_succ] at h2 ⊢
  rw [count_cnt B _ _ hB h1 h2]
  omega

private theorem table_eq (i : ℕ) (hi : i ≤ 727) : primeCountTriangular i = value i := by
  change Nat.count Nat.Prime (Nat.triangular i + 1) = value i
  induction i with
  | zero => exact base 0 (by decide)
  | succ i ih =>
    by_cases h7 : i + 1 < 8
    · exact base (i+1) h7
    have ih' := ih (by omega)
    by_cases h32 : i < 32
    · have hv := verified_small i h32 (by omega)
      have hl := tri_le 7 i (by omega)
      have hu := tri_le (i+1) 32 (by omega)
      have e1 : Nat.triangular 7 = 28 := by decide
      have e2 : Nat.triangular 32 = 528 := by decide
      have hs := step 22 i (by decide) (by omega) (show _ ≤ 529 by omega) hv
      unfold verify at hv
      have hv' := beq_iff_eq.mp hv
      omega
    · have hv := verified_big i (by omega) (by omega)
      have hl := tri_le 32 i (by omega)
      have hu := tri_le (i+1) 727 (by omega)
      have e1 : Nat.triangular 32 = 528 := by decide
      have e2 : Nat.triangular 727 = 264628 := by decide
      have hs := step 514 i (by decide) (by omega) (show _ ≤ 265225 by omega) hv
      unfold verify at hv
      have hv' := beq_iff_eq.mp hv
      omega

private def pairs (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 2 (n-2), ((Finset.Icc (k+1) (n-1)).filter (fun m =>
    value n = value k + value m)).card

private theorem pairs_eq (n : ℕ) (hn : n ≤ 727) : a n = pairs n := by
  unfold a pairs
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_Icc.mp hk
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro m hm
  have h' := Finset.mem_Icc.mp hm
  rw [table_eq n hn, table_eq k (by omega), table_eq m (by omega)]

private def locate (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | fuel+1, l, r =>
    let m := (l+r)/2
    if value m < x then locate x fuel (m+1) r else locate x fuel l m

private def indexOf (x : ℕ) := locate x 10 0 727

private def witnesses : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 3074, 5123, 0, 4098, 0, 5123, 5123, 5123, 6146, 5124, 7171, 5123, 9220, 6148, 6148, 6148, 6148, 6148, 6148, 6148, 12295, 11273, 8197, 13316, 0, 6147, 7173, 13317, 19470,
  13323, 0, 8197, 14340, 11270, 26644, 8197, 23557, 9222, 9221, 9222, 18446, 27668, 27666, 10248, 14340, 12293, 15367, 19466, 13318, 13319, 16390, 16397, 18441, 10247, 15370, 13318, 26648, 21518,
  16397, 9223, 11271, 20488, 24583, 14346, 29705, 37908, 27665, 18448, 29703, 11271, 11271, 13317, 22536, 14348, 12296, 15367, 16396, 16392, 49192, 12295, 22547, 12296, 22547, 50224, 40980, 16391,
  25608, 15372, 52243, 25608, 22540, 12296, 20489, 17416, 17416, 23560, 20493, 31773, 21522, 49169, 22539, 17414, 18444, 59419, 25614, 33820, 13320, 29713, 21513, 28681, 15370, 14344, 53257, 28685,
  35857, 15371, 16393, 36889, 28690, 29718, 48164, 14345, 22546, 22542, 23568, 35856, 33802, 57377, 67647, 20491, 16393, 51224, 40971, 16393, 31768, 43018, 52244, 75820, 20491, 16393, 20489, 16395,
  69660, 36873, 30744, 36883, 31760, 50186, 40991, 37909, 26646, 41995, 16393, 30732, 30746, 46096, 26640, 57369, 29707, 43037, 21520, 20489, 16395, 48153, 65591, 72731, 74797, 28691, 97307, 43020,
  39959, 32779, 22538, 48172, 66571, 60471, 26635, 51230, 27666, 31762, 23570, 35851, 39968, 24588, 19468, 39953, 54287, 42000, 25617, 49197, 34835, 42008, 23564, 65576, 60435, 57392, 33810, 33804,
  19468, 90156, 45068, 34841, 30733, 19467, 60450, 46118, 41995, 43046, 24587, 29721, 66620, 35866, 20492, 19468, 82973, 55308, 52257, 87081, 52249, 37913, 58380, 30740, 66590, 20493, 26637, 39948,
  81995, 43019, 39951, 30746, 47116, 33813, 148613, 78875, 81956, 66586, 35852, 19468, 81990, 86072, 71734, 26645, 36885, 32780, 67615, 48148, 58413, 28686, 139352, 70677, 38945, 38934, 28694, 20492,
  43045, 43030, 32781, 96327, 112722, 26636, 107604, 67611, 32789, 67633, 156774, 47142, 58383, 33819, 32795, 32789, 37902, 70706, 38934, 58390, 29711, 83014, 79932, 37914, 27670, 62487, 122918, 69675,
  139279, 70697, 36888, 36887, 61480, 148494, 26645, 33808, 104495, 93235, 80910, 22542, 70684, 52272, 86091, 57378, 29710, 28685, 45072, 24591, 30743, 40974, 42000, 96320, 58383, 84018, 69662, 36888,
  75841, 35854, 73743, 79930, 63503, 116751, 66596, 179355, 92184, 66590, 80912, 29709, 105489, 100427, 23567, 55325, 56351, 31759, 24592, 85072, 33818, 118867, 134175, 152699, 114703, 69669, 44069,
  95297, 73742, 48151, 201784, 122896, 75790, 31768, 83004, 31759, 108574, 43038, 37905, 49179, 53262, 106597, 23567, 65584, 62521, 48144, 52262, 95307, 124997, 55313, 117833, 107536, 45094, 74818,
  62479, 114764, 81951, 67601, 38945, 143417, 67646, 121960, 57361, 75840, 52264, 107622, 56358, 45082, 45094, 55313, 73773, 85064, 116819, 56365, 113731, 72721, 57372, 112656, 104464, 65595, 85009,
  160888, 26642, 88139, 47131, 89106, 115739, 105572, 54320, 135268, 47121, 213092, 67601, 40977, 51245, 119905, 27665, 74769, 34833, 86072, 74817, 58409, 89102, 40977, 33810, 67603, 63524, 185466,
  49194, 84009, 79942, 94226, 64547, 49171, 119908, 59419, 59418, 60470, 55344, 97308, 65554, 109626, 78907, 232475, 48169, 58394, 93202, 0, 128087, 81947, 100432, 49193, 116847, 143389, 101453, 50220,
  100436, 26642, 119856, 119906, 28691, 29715, 83002, 87108, 91155, 36881, 142400, 129043, 222256, 108640, 45075, 101412, 207996, 51229, 56356, 102493, 66603, 115761, 45085, 149583, 56363, 50219,
  154737, 57374, 80946, 61490, 116801, 76837, 57381, 51228, 140317, 66578, 51237, 117844, 120893, 139386, 149534, 77843, 147507, 219240, 246959, 202933, 116773, 248045, 184358, 143379, 119869, 37917,
  99421, 245887, 47142, 54292, 110630, 65556, 52242, 120889, 150557, 208046, 74803, 232493, 100398, 145437, 104525, 131197, 121909, 70709, 115759, 70715, 66581, 80948, 182404, 85029, 86055, 65556,
  145455, 102447, 60435, 59420, 75828, 97317, 97343, 139363, 31765, 74791, 74791, 264288, 30739, 154769, 137286, 106550, 55344, 91176, 238632, 141402, 68628, 92208, 175251, 55316, 39956, 305305, 61461,
  238705, 29716, 217182, 31763, 91176, 213196, 108566, 313523, 55343, 66614, 82984, 72751, 143380, 48149, 88097, 177217, 61487, 47123, 66590, 33814, 158752, 182319, 66598, 136277, 72736, 105571,
  123959, 50197, 135255, 84036, 69687, 69664, 258110, 144467, 30741, 63544, 142356, 68627, 50207, 64553, 112690, 100403, 217267, 94292, 158759, 164996, 69652, 62514, 33813, 96324, 113706, 236760,
  58388, 82987, 70688, 31765, 64561, 106530, 87108, 81982, 75809, 64545, 208065, 193593, 130069, 182313, 87109, 130151, 188501, 113714, 43030, 97337, 81962, 106586, 163925, 70705, 295024, 87089,
  276565, 81970, 81969, 33813, 118847, 141393, 92181, 176180, 124000, 155769, 167959, 136314, 159887, 67628, 79944, 108585, 72726, 133170, 100396, 108646, 43029, 58389, 150665, 165938, 33814, 133234,
  223308, 315648, 45078, 73751, 73771, 104546, 90155, 60467, 105494, 125996, 53270, 141405, 95297, 276557, 187569, 284767, 289001, 46102, 69676, 128043, 122900, 126998, 96279, 135280, 105529, 149591,
  173106, 118849, 122932, 60438, 78901, 85036, 146539, 75812, 101421, 87062, 75844, 81942, 61485, 68643, 116771, 169005, 141358, 36887, 88109, 193557, 93237, 108580, 98349, 93264, 181333, 139289,
  46116, 131178, 188535, 68642, 117870, 306420, 116796, 120905, 208969, 45078, 198700, 102490, 0]

private def good (n k : ℕ) : Bool :=
  decide (2 ≤ k) && decide (k < indexOf (value n - value k)) && decide (indexOf (value n - value k) < n) &&
    decide (value n = value k + value (indexOf (value n - value k)))

private def listed (n : ℕ) : Bool :=
  n == 5 || n == 6 || n == 7 || n == 10 || n == 12 || n == 32 || n == 38 || n == 445 || n == 727

private def check (n : ℕ) : Bool :=
  decide (n ≤ 4) || decide (727 < n) || listed n ||
    (good n (witnesses[n]! % 1024) && good n (witnesses[n]! / 1024) &&
      decide (witnesses[n]! % 1024 < witnesses[n]! / 1024))

private theorem good_spec (n k : ℕ) (h : good n k = true) : k ∈ Finset.Icc 2 (n-2) ∧
    1 ≤ ((Finset.Icc (k+1) (n-1)).filter (fun m => value n = value k + value m)).card := by
  unfold good at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, Finset.card_pos.mpr
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h4⟩⟩⟩

private theorem two_le (n k₁ k₂ : ℕ) (h₁ : good n k₁ = true) (h₂ : good n k₂ = true) (hk : k₁ < k₂) :
    2 ≤ pairs n := by
  obtain ⟨m₁, c₁⟩ := good_spec n k₁ h₁
  obtain ⟨m₂, c₂⟩ := good_spec n k₂ h₂
  unfold pairs
  set f := fun k => ((Finset.Icc (k+1) (n-1)).filter (fun m => value n = value k + value m)).card with hf
  calc 2 ≤ f k₁ + f k₂ := by simp only [hf]; omega
    _ = ∑ k ∈ {k₁, k₂}, f k := (Finset.sum_pair (Nat.ne_of_lt hk)).symm
    _ ≤ ∑ k ∈ Finset.Icc 2 (n-2), f k := by
      apply Finset.sum_le_sum_of_subset
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact m₁
      · rw [Finset.mem_singleton.mp hx]; exact m₂

set_option maxRecDepth 8000 in
private theorem chunk0 : ∀ i : Fin 73, check (0 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk1 : ∀ i : Fin 73, check (73 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk2 : ∀ i : Fin 73, check (146 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk3 : ∀ i : Fin 73, check (219 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk4 : ∀ i : Fin 73, check (292 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk5 : ∀ i : Fin 73, check (365 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk6 : ∀ i : Fin 73, check (438 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk7 : ∀ i : Fin 73, check (511 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk8 : ∀ i : Fin 73, check (584 + i.val) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem chunk9 : ∀ i : Fin 73, check (657 + i.val) = true := by decide +kernel

private theorem check_all (n : ℕ) (hn : n < 728) : check n = true := by
  have h := Nat.div_add_mod n 73
  have hr := Nat.mod_lt n (show 73 > 0 by decide)
  have hq : n / 73 < 10 := by omega
  rw [← h]
  generalize n / 73 = q at hq
  generalize n % 73 = r at hr
  interval_cases q
  · exact chunk0 ⟨r, hr⟩
  · exact chunk1 ⟨r, hr⟩
  · exact chunk2 ⟨r, hr⟩
  · exact chunk3 ⟨r, hr⟩
  · exact chunk4 ⟨r, hr⟩
  · exact chunk5 ⟨r, hr⟩
  · exact chunk6 ⟨r, hr⟩
  · exact chunk7 ⟨r, hr⟩
  · exact chunk8 ⟨r, hr⟩
  · exact chunk9 ⟨r, hr⟩

theorem not_one (n : ℕ) (h4 : 4 < n) (h727 : n ≤ 727)
    (hn : n ∉ ({5, 6, 7, 10, 12, 32, 38, 445, 727} : Finset ℕ)) : a n ≠ 1 := by
  have hc := check_all n (by omega)
  have hl : listed n = false := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [listed, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  unfold check at hc
  rw [hl] at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false] at hc
  rcases hc with hc | ⟨⟨g₁, g₂⟩, hk⟩
  · omega
  · rw [pairs_eq n h727]
    have := two_le n _ _ g₁ g₂ hk
    omega

end A262403Certificate

theorem OMA.solution : OMA.R_OeisA262403_conjecture_2_R1_H2_R1.H1 := by
  intro n h4 h727 ha
  by_contra hn
  exact A262403Certificate.not_one n h4 h727 hn ha
