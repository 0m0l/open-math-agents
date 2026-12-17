import OMAReductions.R_oeis_a233439_R1
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
Finite certificates for A233439.

The first 3000 primes are checked in blocks of 100.
Witness indices are encoded in base 100.
Large primality certificates use a batch gcd check.

Reduction credit: @goldjoshua81-dev.
Apache-2.0.
-/

namespace A233439Certificate

private theorem primeFromBatch
    {q B M P : ℕ}
    (hq : 2 ≤ q)
    (hs : q.sqrt ≤ B)
    (hcover : ∀ m : ℕ, 0 < m → m ≤ B → m ∣ M)
    (hg : Nat.gcd P M = 1)
    (hqp : q ∣ P) :
    q.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hq, ?_⟩
  intro m hm hms hd
  have hmp : m ∣ P := dvd_trans hd hqp
  have hmm : m ∣ M :=
    hcover m (by omega) (hms.trans hs)
  have hmd : m ∣ Nat.gcd P M :=
    Nat.dvd_gcd hmp hmm
  rw [hg] at hmd
  have hle : m ≤ 1 :=
    Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hmd
  omega

private def smallPrime (n : ℕ) : Bool :=
  if n ≤ 200 then
    decide (Nat.Prime n)
  else
    decide (Nat.gcd n (Nat.factorial 200) = 1)

private theorem smallPrime_spec
    (n : ℕ) (hn : n ≤ 32768) :
    smallPrime n = true ↔ n.Prime := by
  by_cases h : n ≤ 200
  · simp [smallPrime, h]
  · rw [smallPrime, if_neg h]
    constructor
    · intro he
      have hs : n.sqrt < 201 :=
        Nat.sqrt_lt.mpr (by omega)
      exact primeFromBatch
        (q := n)
        (B := 200)
        (M := Nat.factorial 200)
        (P := n)
        (by omega)
        (by omega)
        (fun m hm hmB => Nat.dvd_factorial hm hmB)
        (of_decide_eq_true he)
        (dvd_refl n)
    · intro hp
      have hc : n.Coprime (Nat.factorial 200) :=
        hp.coprime_factorial_of_lt (by omega)
      have hg : Nat.gcd n (Nat.factorial 200) = 1 := hc
      simpa only [decide_eq_true_eq] using hg

private def scan (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 =>
      if smallPrime a = true then
        a :: scan (a + 1) t
      else
        scan (a + 1) t

private theorem scan_length
    (a t : ℕ) (h : a + t ≤ 32768) :
    Nat.count Nat.Prime (a + t) =
      Nat.count Nat.Prime a + (scan a t).length := by
  induction t generalizing a with
  | zero =>
      simp [scan]
  | succ t ih =>
      have ha : a ≤ 32768 := by omega
      have h' : a + 1 + t ≤ 32768 := by omega
      have hrec := ih (a + 1) h'
      have he : a + (t + 1) = a + 1 + t := by omega
      rw [he, hrec]
      by_cases hp : smallPrime a = true
      · have hpa : a.Prime :=
          (smallPrime_spec a ha).mp hp
        rw [Nat.count_succ, if_pos hpa]
        simp only [scan, if_pos hp, List.length_cons]
        omega
      · have hpa : ¬ a.Prime :=
          fun hh => hp ((smallPrime_spec a ha).mpr hh)
        rw [Nat.count_succ, if_neg hpa]
        simp only [scan, if_neg hp, Nat.add_zero]

private theorem scan_nth
    (a t i : ℕ)
    (h : a + t ≤ 32768)
    (hi : i < (scan a t).length) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime a + i) =
      (scan a t).getD i 0 := by
  induction t generalizing a i with
  | zero =>
      simp [scan] at hi
  | succ t ih =>
      have ha : a ≤ 32768 := by omega
      have h' : a + 1 + t ≤ 32768 := by omega
      by_cases hp : smallPrime a = true
      · have hpa : a.Prime :=
          (smallPrime_spec a ha).mp hp
        simp only [scan, if_pos hp] at hi ⊢
        cases i with
        | zero =>
            simpa only [Nat.add_zero, List.getD_cons_zero]
              using (Nat.nth_count hpa)
        | succ i =>
            have hi' : i < (scan (a + 1) t).length := by
              simpa only [
                List.length_cons,
                Nat.succ_lt_succ_iff
              ] using hi
            have hc :
                Nat.count Nat.Prime (a + 1) =
                  Nat.count Nat.Prime a + 1 :=
              Nat.count_succ_eq_succ_count hpa
            have he :
                Nat.count Nat.Prime a + (i + 1) =
                  Nat.count Nat.Prime (a + 1) + i := by
              omega
            rw [he, List.getD_cons_succ]
            exact ih (a + 1) i h' hi'
      · have hpa : ¬ a.Prime :=
          fun hh => hp ((smallPrime_spec a ha).mpr hh)
        simp only [scan, if_neg hp] at hi ⊢
        have hc :
            Nat.count Nat.Prime (a + 1) =
              Nat.count Nat.Prime a :=
          Nat.count_succ_eq_count hpa
        rw [← hc]
        exact ih (a + 1) i h' hi

private def starts : List ℕ :=
  [2, 547, 1229, 1993, 2749, 3581, 4421,
   5281, 6143, 7001, 7927, 8837, 9739,
   10663, 11677, 12569, 13513, 14533,
   15413, 16411, 17393, 18329, 19427,
   20359, 21391, 22343, 23327, 24317,
   25409, 26407, 27457]

private def start (b : ℕ) : ℕ :=
  starts.getD b 0

private def block (b : ℕ) : List ℕ :=
  scan (start b) (start (b + 1) - start b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem blockInfo (b : ℕ) (hb : b < 30) :
    start b ≤ start (b + 1) ∧
    start (b + 1) ≤ 32768 ∧
    (block b).length = 100 := by
  interval_cases b <;> decide

private theorem count_start (b : ℕ) (hb : b ≤ 30) :
    Nat.count Nat.Prime (start b) = b * 100 := by
  induction b with
  | zero =>
      decide
  | succ b ih =>
      have hI := blockInfo b (by omega)
      have hsum :
          start b + (start (b + 1) - start b) =
            start (b + 1) := by
        omega
      have hbound :
          start b + (start (b + 1) - start b) ≤ 32768 := by
        omega
      have he :=
        scan_length
          (start b)
          (start (b + 1) - start b)
          hbound
      change
        Nat.count Nat.Prime
          (start b + (start (b + 1) - start b)) =
          Nat.count Nat.Prime (start b) +
            (block b).length at he
      rw [hsum, hI.2.2, ih (by omega)] at he
      omega

private theorem block_nth
    (b i : ℕ) (hb : b < 30) (hi : i < 100) :
    Nat.nth Nat.Prime (b * 100 + i) =
      (block b).getD i 0 := by
  have hI := blockInfo b hb
  have hbound :
      start b + (start (b + 1) - start b) ≤ 32768 := by
    omega
  have hlen :
      i < (scan (start b)
        (start (b + 1) - start b)).length := by
    change i < (block b).length
    simpa only [hI.2.2] using hi
  have he :=
    scan_nth
      (start b)
      (start (b + 1) - start b)
      i hbound hlen
  change
    Nat.nth Nat.Prime
      (Nat.count Nat.Prime (start b) + i) =
        (block b).getD i 0 at he
  rw [count_start b (by omega)] at he
  exact he

/-!
Balanced product of the interval
a + 1 through a + 2^d.
-/

private def coverProd : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | d + 1, a =>
      coverProd d a *
        coverProd d (a + 2 ^ d)

private theorem dvd_coverProd
    (d a m : ℕ)
    (hlo : a < m)
    (hhi : m ≤ a + 2 ^ d) :
    m ∣ coverProd d a := by
  induction d generalizing a with
  | zero =>
      have he : m = a + 1 := by
        simp at hhi
        omega
      simp [coverProd, ← he]
  | succ d ih =>
      rw [coverProd]
      by_cases hh : m ≤ a + 2 ^ d
      · exact dvd_mul_of_dvd_left (ih a hlo hh) _
      · have hhi' :
            m ≤ (a + 2 ^ d) + 2 ^ d := by
          rw [pow_succ] at hhi
          omega
        exact dvd_mul_of_dvd_right
          (ih (a + 2 ^ d) (by omega) hhi') _

private theorem dvd_list_prod
    {x : ℕ} {xs : List ℕ}
    (hx : x ∈ xs) :
    x ∣ xs.prod := by
  induction xs with
  | nil =>
      simp at hx
  | cons a xs ih =>
      simp only [List.mem_cons] at hx
      rw [List.prod_cons]
      rcases hx with h | h
      · subst a
        exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih h) _

/-!
The r-th base-100 digit of the b-th entry
is a witness j for n = 100*b+r+1.
The first three digits are unused.
-/

private def witnessCodes : List ℕ :=
  [
  10030602010507030702030406020102090102040102010203030406101403021703020105060301020604070503070306010310010404040102010303030601031503050303010304070501020102030302030310080102010102030502010201000000,
  8020310170103100210050320010403061215010704030407200110121401020108030105060201040705100411090103030104020206080901031111171201090401100103030110010103050206010604030306061305020106030305011609090204,
  3020203071012021101121503070206061010010216030309050603160402080308110201090304061901151101020103070303040708270215030111030404110303010601040102032602051705060303020105140203150206030611020303010315,
  21030303180501050304030403060312030203070106020308101108180201080311090107140305020210022406180611020306011103060304030408040805030901030303050212040603060602010203030403061003040617010903050501042603,
  7060311090304030204020204031816140619040703150305030705090301070103030103140120030702210703080405030303030302010501020102020706030401030501031028030803131113400603120703010511030109050702300304120403,
  2080931050301120506010312050113060205030104020437160107020103030201151101250703080505030321100206030903020316031702051002091210050803050206200609020118100304022201031103030203082142011205200410140502,
  8031802010608020105030406061503070307500414010407040905010211070603030728070303090202070409170202030309010602090411020305150901030216031007011303050903180211040203251203210527080307010303011604020221,
  2061201020103102006150902121022022002010306030202012004011902090305100107020203020301020103100212020406010616150306013414010307220902120501040703010418660201021602060103050604031603100314181104020301,
  6070204050501030303030303020305030301070610153302100306020904020209040301211609010114100102020102120130070104200101040401030802030211010507081105061303031103171704030811070407140816010610042302010702,
  2110205130304020103110422010405070806041703072110010614050316091103070747041210152004010203080414020105032006120103042206011110040101031011150603061301010519060314091001032701010502150904250301020307,
  6101404053006080301090303130204090106091704030603040801071011091402010304100708020706021903020101060205030409031105160105090634060902040302041404110718041702041502070403020803010302031203060703080303,
  7011002070604040201070624021804091001180803020301110706033303050701110703080420030303041608282203020705060403030111020803320507020703070415071012070402072602061101030403120208030118131107020308040302,
  1062004132011220404010103020503050706390606020402031727122703060223050203210205020517042303090412020407020705010407130306060804020143191006030301020144090301101401030204010203050102050803070206020310,
  5140603080625180526040308022905010303031405010314060403063219020501020103080203052403030717023603010907100706030220030305052311060304030721130232240601040305010608220119071114020308320502050306040363,
  18030729230617170112070311220602040224010203030609120324110103020108022211090301040921080407060103091103031608030701020909020701030124021528190207031210030601020503010502012115233613020411050306122003,
  15061003050107030203010817350108090921011501140201270303030308030302100705100832180103080104031301110317020116020302071814060705121509100208020101230203141502011103110506030109050704040211020105020107,
  2020203040911070611040701030808030106091103041101031303190523020905011708181301100812020101100327080302020703141603030612020301010102390306030306030102060713132303130309101006080508331531031012061203,
  21030303011014020801050634320603040307010103201707091502060203080903070108050803031401150306031801050206111305160212060804170620110613021027080303010207091955050301030219040805070703124223020304060209,
  20100201030905232517101909140303100104191111170428150126030103021004051501011102013539093008090302050217120204100503080303011003050301030913044912213902020313041304040102161517110304060902102312051607,
  3040401020503050318070201020310011102011005020113092307010303170309021605010911052517260302060712091506170103260306070512020309010806130809160606030313010620030506010302110312020331050704071229020717,
  5160418070116070602010412222703033501030709032213021207032606030501020112061807042103170506010706430405021216030304300519414607060303360306031203150206020107100708022405060905110203040417012415220313,
  1080304031306040301050201030608010302011603160303031609020934191207020602070302010102011707030310010801050505120919030102010704100205011007100614200204011503030307031305070203030614170916011723030104,
  3110903032009100202030225030819281203201305071403120307050303030303231122030227010420310510040415130506102102020503130603121703031105310108130803010803130402031224370101020604230206030923041613081412,
  5170313191109041002010507080802070603070902040309010710300509140540010419041311011404061803060304030603030701172104150101030814050101030617030201030808031514061213021801072216200501010803041101030304,
  4060601130704120612020302302015030704020101070103070403050324050306030507200104090207201004020402010113180506190404030501140316290503070112060204050303100508040303060203080611080303010304030203050315,
  1040705090228061203050906180207042713040205010701200608140804100301110506080110020102213302020103071006121503041203160301074001110203050114040207012103012909190208140134010107022010070203040712030330,
  4050601130314080203043304030814090609060912190301061002081319040105070421221602102102010209270201020408030103050606100302020107060101060334030201261002010304040216030601061738062704150102070618130203,
  3381304050118010302010306030703062637030705081011101102220509030306080516021622010312050201060705030406070511020107010302150403070304101807282016050106081909090104072213031416070802010403010303041608,
  17020337210511330506041803011403100409270409140110020116070514091603020106104703041002081501141903031103220203030203011002130403030111041608131515060422131101030223030407100803390203070707030312010303,
  19012123093304051401160206020103030601140310010608040308060829020303160503070612021502032706040323280108041103152710202812150303010108030401061107031001051807060318131801020602100203080105051717110303
  ]

private def witness (b r : ℕ) : ℕ :=
  witnessCodes.getD b 0 / 100 ^ r % 100

private def qVal (b r : ℕ) : ℕ :=
  let j := witness b r
  let p :=
    if j ≤ r then
      (block b).getD (r - j) 0
    else
      (block (b - 1)).getD (100 + r - j) 0
  p ^ 2 + 4 * ((block 0).getD (j - 1) 0) ^ 2

private def mkRow (b r : ℕ) : ℕ × ℕ × ℕ :=
  (r, witness b r, qVal b r)

private def rows (b : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 100).map (mkRow b)

private def rowOK
    (b : ℕ) (x : ℕ × ℕ × ℕ) : Bool :=
  if b * 100 + x.1 + 1 ≤ 3 then
    true
  else
    decide
      (0 < x.2.1 ∧
       x.2.1 ≤ 66 ∧
       x.2.1 < b * 100 + x.1 + 1) &&
    (if x.2.2 ≤ 32768 then
       smallPrime x.2.2
     else
       decide (x.2.2 < 32769 * 32769))

private def rowFactor
    (b : ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  if b * 100 + x.1 + 1 ≤ 3 ∨
      x.2.2 ≤ 32768 then
    1
  else
    x.2.2

private def certBlock (b : ℕ) : Prop :=
  (rows b).all (rowOK b) = true ∧
  Nat.gcd
    ((rows b).map (rowFactor b)).prod
    (coverProd 15 0) = 1

/-!
Separate certificate checks keep the
heartbeat budgets local.
-/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem certBlocks0
    (b : ℕ) (hb : b < 5) :
    certBlock b := by
  interval_cases b <;> unfold certBlock <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem certBlocks1
    (b : ℕ) (hl : 5 ≤ b) (hb : b < 10) :
    certBlock b := by
  interval_cases b <;> unfold certBlock <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem certBlocks2
    (b : ℕ) (hl : 10 ≤ b) (hb : b < 15) :
    certBlock b := by
  interval_cases b <;> unfold certBlock <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem certBlocks3
    (b : ℕ) (hl : 15 ≤ b) (hb : b < 20) :
    certBlock b := by
  interval_cases b <;> unfold certBlock <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem certBlocks4
    (b : ℕ) (hl : 20 ≤ b) (hb : b < 25) :
    certBlock b := by
  interval_cases b <;> unfold certBlock <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem certBlocks5
    (b : ℕ) (hl : 25 ≤ b) (hb : b < 30) :
    certBlock b := by
  interval_cases b <;> unfold certBlock <;> decide

private theorem certBlocks
    (b : ℕ) (hb : b < 30) :
    certBlock b := by
  by_cases h0 : b < 5
  · exact certBlocks0 b h0
  by_cases h1 : b < 10
  · exact certBlocks1 b (by omega) h1
  by_cases h2 : b < 15
  · exact certBlocks2 b (by omega) h2
  by_cases h3 : b < 20
  · exact certBlocks3 b (by omega) h3
  by_cases h4 : b < 25
  · exact certBlocks4 b (by omega) h4
  exact certBlocks5 b (by omega) hb

private theorem row_sound
    (b r : ℕ)
    (hb : b < 30)
    (hr : r < 100)
    (hn : 3 < b * 100 + r + 1) :
    (0 < witness b r ∧
     witness b r ≤ 66 ∧
     witness b r < b * 100 + r + 1) ∧
     (qVal b r).Prime := by
  have hc := certBlocks b hb
  change
    (rows b).all (rowOK b) = true ∧
    Nat.gcd
      ((rows b).map (rowFactor b)).prod
      (coverProd 15 0) = 1 at hc
  have hmem : mkRow b r ∈ rows b := by
    unfold rows
    exact List.mem_map.mpr
      ⟨r, List.mem_range.mpr hr, rfl⟩
  have hrow :=
    List.all_eq_true.mp hc.1 (mkRow b r) hmem
  have hbad : ¬ b * 100 + r + 1 ≤ 3 := by
    omega
  change
    (if b * 100 + r + 1 ≤ 3 then
       true
     else
       decide
         (0 < witness b r ∧
          witness b r ≤ 66 ∧
          witness b r < b * 100 + r + 1) &&
       (if qVal b r ≤ 32768 then
          smallPrime (qVal b r)
        else
          decide (qVal b r < 32769 * 32769))) =
      true at hrow
  simp only [
    if_neg hbad,
    Bool.and_eq_true,
    decide_eq_true_eq
  ] at hrow
  refine ⟨hrow.1, ?_⟩
  by_cases hq : qVal b r ≤ 32768
  · apply (smallPrime_spec (qVal b r) hq).mp
    simpa only [if_pos hq] using hrow.2
  · have hbound :
        qVal b r < 32769 * 32769 := by
      simpa only [
        if_neg hq,
        decide_eq_true_eq
      ] using hrow.2
    have hroot :
        (qVal b r).sqrt < 32769 :=
      Nat.sqrt_lt.mpr hbound
    have hFactor :
        rowFactor b (mkRow b r) = qVal b r := by
      change
        (if b * 100 + r + 1 ≤ 3 ∨
            qVal b r ≤ 32768 then
           1
         else
           qVal b r) = qVal b r
      apply if_neg
      intro hh
      exact hh.elim hbad hq
    have hm :
        qVal b r ∈
          (rows b).map (rowFactor b) :=
      List.mem_map.mpr
        ⟨mkRow b r, hmem, hFactor⟩
    have hd :
        qVal b r ∣
          ((rows b).map (rowFactor b)).prod :=
      dvd_list_prod hm
    refine primeFromBatch
      (q := qVal b r)
      (B := 32768)
      (M := coverProd 15 0)
      (P := ((rows b).map (rowFactor b)).prod)
      (by omega)
      (by omega)
      ?_ hc.2 hd
    intro m hm1 hm2
    exact dvd_coverProd 15 0 m hm1 (by
      change m ≤ 32768
      exact hm2)

private theorem q_correct
    (b r : ℕ)
    (hb : b < 30)
    (hr : r < 100)
    (hj :
      0 < witness b r ∧
      witness b r ≤ 66 ∧
      witness b r < b * 100 + r + 1) :
    qVal b r =
      Nat.nth Nat.Prime
        (b * 100 + r + 1 - witness b r - 1) ^ 2 +
      4 * Nat.nth Nat.Prime
        (witness b r - 1) ^ 2 := by
  let j := witness b r
  change
    0 < j ∧ j ≤ 66 ∧
      j < b * 100 + r + 1 at hj
  change
    (if j ≤ r then
       (block b).getD (r - j) 0
     else
       (block (b - 1)).getD (100 + r - j) 0) ^ 2 +
      4 * ((block 0).getD (j - 1) 0) ^ 2 =
    Nat.nth Nat.Prime
      (b * 100 + r + 1 - j - 1) ^ 2 +
      4 * Nat.nth Nat.Prime (j - 1) ^ 2
  have hsmall :
      Nat.nth Nat.Prime (j - 1) =
        (block 0).getD (j - 1) 0 := by
    simpa only [Nat.zero_mul, Nat.zero_add]
      using block_nth 0 (j - 1)
        (by decide) (by omega)
  rw [hsmall]
  by_cases hjr : j ≤ r
  · rw [if_pos hjr]
    have hbig :
        Nat.nth Nat.Prime (b * 100 + (r - j)) =
          (block b).getD (r - j) 0 :=
      block_nth b (r - j) hb (by omega)
    have he :
        b * 100 + r + 1 - j - 1 =
          b * 100 + (r - j) := by
      omega
    rw [he, hbig]
  · rw [if_neg hjr]
    have hbpos : 0 < b := by
      by_contra! h0
      have he : b = 0 := by omega
      subst b
      omega
    have hbig :=
      block_nth
        (b - 1)
        (100 + r - j)
        (by omega)
        (by omega)
    have he :
        b * 100 + r + 1 - j - 1 =
          (b - 1) * 100 + (100 + r - j) := by
      omega
    rw [he, hbig]

theorem finite_result
    (n : ℕ)
    (hn : 3 < n)
    (hnmax : n ≤ 3000) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      (Nat.nth Nat.Prime (k - 1) ^ 2 +
        4 * Nat.nth Nat.Prime (n - k - 1) ^ 2).Prime := by
  let b := (n - 1) / 100
  let r := (n - 1) % 100
  have hdecomp : n = b * 100 + r + 1 := by
    dsimp [b, r]
    have h := Nat.mod_add_div (n - 1) 100
    omega
  have hb : b < 30 := by
    omega
  have hr : r < 100 := by
    dsimp [r]
    exact Nat.mod_lt _ (by decide)
  let j := witness b r
  have hc :=
    row_sound b r hb hr (by omega)
  change
    (0 < j ∧ j ≤ 66 ∧
      j < b * 100 + r + 1) ∧
      (qVal b r).Prime at hc
  have hjpos : 0 < j := hc.1.1
  have hjlt : j < n := by
    have := hc.1.2.2
    omega
  refine ⟨n - j, by omega, by omega, ?_⟩
  have hq := q_correct b r hb hr hc.1
  have hp := hc.2
  rw [hq, ← hdecomp] at hp
  have he : n - (n - j) - 1 = j - 1 := by
    omega
  rw [he]
  exact hp

end A233439Certificate

theorem OMA.solution :
    OMA.R_oeis_a233439_R1.H1 := by
  intro n hn hnmax
  exact A233439Certificate.finite_result n hn hnmax
