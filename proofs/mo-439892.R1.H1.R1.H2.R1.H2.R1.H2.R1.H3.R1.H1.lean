import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step mo-439892.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction mo-439892.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Every p with p % 6 = 1 in the range is written as p + 1 = q + r, where q runs through a
-- fixed list of primes q % 6 = 1 just above 1500. A number x with 1501 < x < 1501 ^ 2 that is
-- coprime to 1500! is prime, so both summands are certified by one gcd each. The check runs in
-- 21 kernel chunks over all n % 6 = 1 in the range (prime or not).

namespace M439892SH1

/-- The constant `1500!`. -/
def F : ℕ :=
  48119977967797748601669900935813797818348080406726138081308559411630575189001095591292230585206733851868464009619343585194052091124618166270271481881393331431627962810299844149333789044689395510487167879769325303699470467829234399263326545652860748605075746366928323606645492277541120083438086727369377887676000211405318480244354207419604864176969950581435222198851194568984095705945549589054568321792338919149442985919957734792959402499096845643020401869381175603964424333222114125974374817804242633309769804293952870034619354125014210045647664063240162007560108665290568646128342557147350985358724154623253371867470765120422073867963935775258692109753041762094343569050497470353531764481503174750911858230906998361066084787758316110585736013365377431860738572261325738233656835271947352695180865573043834027955539012765489372645042504406597752357481931532872356635411224578334040522294746402829585458478708778346379431862368824819009177091444034885941394319343910223168655869761799669075059527608502465593181398566214786801211651657222004123456498258513120359126022843038535083709796101565934859483203933443308601475813108363074118562404412420191947127585482919172173045961122122701434297870691932154082986945954748251105782181586397275820342101470457300633590139512919549474113721711616912519714191760699935509810254849967087635936181176363954224186031346682928878492872249485456690138831610135377916327940503701400290125509132140782614640495733518048670983360134097860364762638658894873174499870133559364805443430831459505987809215393353387232078177562975021460595422358573128085417162336030235138652735438053034531962620811566019896879275257163988352090874930346115518331202927263708446729394381879888839549731876978682249320628599631628662375508826209854754631984276392670919216923002770077734756077549035942976209159416211581439461484509549370357486770276807687544580164314647595031368948490282897173328013518435758700056425922638411889496527975846052717958044813737086806600171993703579485864029383208714528950303253881360812631162134750100307772634337467012820470715650810714689905121432259528505483053930402217400686061612471659630192434864094539828085677465383026128353771071152304197549798870706139893609140045659756285435787771636258253666592102151236142132724425850991205720020493660580896600891888594659612927724357866265934517615841298789154462249169688860092640284756382431746120357767933119589280468687348061788072986362788582227019465263474828590646048451070702923434422714349595857654843699542321849363652767771978314681013589442955219879702008068934096624650625769705233333462826013860098698155180331145365652453482955497979915586438474687345677874451117702250441711504844638414485210092261397271970571029038581873069951161330495772310508760528249706514238384269808639507080418298318311361373628512041716415196868334254119137139589149597210032153545941114666530498906529240798164804007394775927836045668573993316428972539932745757171947402454257142633700815922407278403640595355142075599446056337986717212316223257763412164180899532722039383244462511410346646148863397237096276822656157561194665545757017429842404840309758925618650507921043007241637877939825811059339138925526124514467627126548126795078784022672860886251974581362141782786407402896309678008909663263987018538107050886193489012497405005820727271232733728141775132722013860591169620692789290456794698409808557447756701311883266010859016027592252397754508251628808293537776536569608111330584797160694847898923196743970244451842702266403326317319092117151143971679500042590269255093130215984418097418435474300467281949798227102529873732749027992079700287275900856241172902880909546551703263202853584498085358955307673717177961902081098618729046348849060249600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem hF : Nat.factorial 1500 = F := by decide +kernel

/-- Certified primality test for `1501 < x < 1501 ^ 2`. -/
def good (x : ℕ) : Bool := 1501 < x && x < 2253001 && Nat.gcd x F == 1

theorem good_prime (x : ℕ) (h : good x = true) : x.Prime := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx1 : x ≠ 1 := by omega
  have hm := Nat.minFac_prime hx1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  have hle : x.minFac ≤ 1500 := by
    by_contra hc
    push_neg at hc
    have h5 : 1501 * 1501 ≤ x.minFac * x.minFac := Nat.mul_le_mul hc hc
    have h6 : x.minFac * x.minFac ≤ x := by rw [← sq]; exact hsq
    exact absurd ((h5.trans h6).trans_lt h2) (by norm_num)
  have hdF : x.minFac ∣ F := by
    rw [← hF]
    exact Nat.dvd_factorial hm.pos hle
  have hg : x.minFac ∣ Nat.gcd x F := Nat.dvd_gcd (Nat.minFac_dvd x) hdF
  rw [h3] at hg
  exact hm.one_lt.ne' (Nat.dvd_one.mp hg)

/-- Small summands: primes `q % 6 = 1` above 1500. -/
def QL : List ℕ := [1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347]

def ok (n : ℕ) : Bool := QL.any (fun q => good q && good (n + 1 - q))

theorem ok_sound (n : ℕ) (h : ok n = true) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = n + 1 := by
  simp only [ok, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨q, _, h1, h2⟩ := h
  have hpos : 1501 < n + 1 - q := by
    have h2' := h2
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2'
    exact h2'.1.1
  exact ⟨q, n + 1 - q, good_prime q h1, good_prime _ h2, by omega⟩
theorem c0 : (List.range' 1000003 4096 6).all ok = true := by decide +kernel
theorem c1 : (List.range' 1024579 4096 6).all ok = true := by decide +kernel
theorem c2 : (List.range' 1049155 4096 6).all ok = true := by decide +kernel
theorem c3 : (List.range' 1073731 4096 6).all ok = true := by decide +kernel
theorem c4 : (List.range' 1098307 4096 6).all ok = true := by decide +kernel
theorem c5 : (List.range' 1122883 4096 6).all ok = true := by decide +kernel
theorem c6 : (List.range' 1147459 4096 6).all ok = true := by decide +kernel
theorem c7 : (List.range' 1172035 4096 6).all ok = true := by decide +kernel
theorem c8 : (List.range' 1196611 4096 6).all ok = true := by decide +kernel
theorem c9 : (List.range' 1221187 4096 6).all ok = true := by decide +kernel
theorem c10 : (List.range' 1245763 4096 6).all ok = true := by decide +kernel
theorem c11 : (List.range' 1270339 4096 6).all ok = true := by decide +kernel
theorem c12 : (List.range' 1294915 4096 6).all ok = true := by decide +kernel
theorem c13 : (List.range' 1319491 4096 6).all ok = true := by decide +kernel
theorem c14 : (List.range' 1344067 4096 6).all ok = true := by decide +kernel
theorem c15 : (List.range' 1368643 4096 6).all ok = true := by decide +kernel
theorem c16 : (List.range' 1393219 4096 6).all ok = true := by decide +kernel
theorem c17 : (List.range' 1417795 4096 6).all ok = true := by decide +kernel
theorem c18 : (List.range' 1442371 4096 6).all ok = true := by decide +kernel
theorem c19 : (List.range' 1466947 4096 6).all ok = true := by decide +kernel
theorem c20 : (List.range' 1491523 1413 6).all ok = true := by decide +kernel

theorem all_ok (n : ℕ) (hlo : 1000000 < n) (hhi : n ≤ 1500000) (h6 : n % 6 = 1) : ok n = true := by
  rcases Nat.lt_or_ge n 1024579 with h0 | h0
  · exact List.all_eq_true.mp c0 n (by first | exact List.mem_range'.mpr ⟨(n - 1000003) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1000003) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1049155 with h1 | h1
  · exact List.all_eq_true.mp c1 n (by first | exact List.mem_range'.mpr ⟨(n - 1024579) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1024579) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1073731 with h2 | h2
  · exact List.all_eq_true.mp c2 n (by first | exact List.mem_range'.mpr ⟨(n - 1049155) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1049155) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1098307 with h3 | h3
  · exact List.all_eq_true.mp c3 n (by first | exact List.mem_range'.mpr ⟨(n - 1073731) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1073731) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1122883 with h4 | h4
  · exact List.all_eq_true.mp c4 n (by first | exact List.mem_range'.mpr ⟨(n - 1098307) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1098307) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1147459 with h5 | h5
  · exact List.all_eq_true.mp c5 n (by first | exact List.mem_range'.mpr ⟨(n - 1122883) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1122883) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1172035 with h6 | h6
  · exact List.all_eq_true.mp c6 n (by first | exact List.mem_range'.mpr ⟨(n - 1147459) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1147459) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1196611 with h7 | h7
  · exact List.all_eq_true.mp c7 n (by first | exact List.mem_range'.mpr ⟨(n - 1172035) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1172035) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1221187 with h8 | h8
  · exact List.all_eq_true.mp c8 n (by first | exact List.mem_range'.mpr ⟨(n - 1196611) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1196611) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1245763 with h9 | h9
  · exact List.all_eq_true.mp c9 n (by first | exact List.mem_range'.mpr ⟨(n - 1221187) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1221187) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1270339 with h10 | h10
  · exact List.all_eq_true.mp c10 n (by first | exact List.mem_range'.mpr ⟨(n - 1245763) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1245763) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1294915 with h11 | h11
  · exact List.all_eq_true.mp c11 n (by first | exact List.mem_range'.mpr ⟨(n - 1270339) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1270339) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1319491 with h12 | h12
  · exact List.all_eq_true.mp c12 n (by first | exact List.mem_range'.mpr ⟨(n - 1294915) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1294915) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1344067 with h13 | h13
  · exact List.all_eq_true.mp c13 n (by first | exact List.mem_range'.mpr ⟨(n - 1319491) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1319491) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1368643 with h14 | h14
  · exact List.all_eq_true.mp c14 n (by first | exact List.mem_range'.mpr ⟨(n - 1344067) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1344067) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1393219 with h15 | h15
  · exact List.all_eq_true.mp c15 n (by first | exact List.mem_range'.mpr ⟨(n - 1368643) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1368643) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1417795 with h16 | h16
  · exact List.all_eq_true.mp c16 n (by first | exact List.mem_range'.mpr ⟨(n - 1393219) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1393219) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1442371 with h17 | h17
  · exact List.all_eq_true.mp c17 n (by first | exact List.mem_range'.mpr ⟨(n - 1417795) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1417795) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1466947 with h18 | h18
  · exact List.all_eq_true.mp c18 n (by first | exact List.mem_range'.mpr ⟨(n - 1442371) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1442371) / 6, by omega, by omega⟩))
  rcases Nat.lt_or_ge n 1491523 with h19 | h19
  · exact List.all_eq_true.mp c19 n (by first | exact List.mem_range'.mpr ⟨(n - 1466947) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1466947) / 6, by omega, by omega⟩))
  exact List.all_eq_true.mp c20 n (by first | exact List.mem_range'.mpr ⟨(n - 1491523) / 6, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(n - 1491523) / 6, by omega, by omega⟩))

end M439892SH1

theorem OMA.solution : OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro _ p _ h6 _ hlo hhi
  exact M439892SH1.ok_sound p (M439892SH1.all_ok p hlo hhi h6)
