import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
The first 2560 Proth rungs certify the range through 10^22 without analytic inputs.
For the rest, the two inputs are Platt and Trudgian's finite RH verification
(arXiv:2004.09765, Theorem 1) and the conditional estimate of Johnston
(arXiv:2109.02249, Theorem 4.1, Table 2, a = 1 and K = 1.19).
The numerical condition in Johnston's estimate is proved below, as are the
prime-power budget and the endpoint conversion to the parent window.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1

open scoped Chebyshev

/-- The critical line for zeros through height 3 * 10^12. -/
def H1 : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
    ρ.im ≤ 3 * 10 ^ 12 → ρ.re = 1 / 2

/-- Johnston's conditional Chebyshev error estimate, on the range used here. -/
def H2 : Prop :=
  ∀ T : ℝ, 0 < T →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      ρ.im ≤ T → ρ.re = 1 / 2) →
    ∀ y : ℝ, 10 ^ 18 ≤ y → y ≤ 10 ^ 27 →
      (119 / 100) * Real.sqrt (y / (Real.log y) ^ 3) ≤ T →
      |ψ y - y| ≤ Real.sqrt y * (Real.log y) ^ 2

section ProthLadder

/-- Bounded repeated squaring; the exponent loses a bit at each step. -/
private def powMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else
      let b := powMod m a f (e / 2)
      ((b * b) % m * a ^ (e % 2)) % m

private theorem powMod_eq (m a f e : ℕ) (he : e < 2 ^ f) :
    powMod m a f e = a ^ e % m := by
  induction f generalizing e with
  | zero =>
    have hzero : e = 0 := by simpa using he
    simp [powMod, hzero]
  | succ f ih =>
    by_cases hzero : e = 0
    · simp [powMod, hzero]
    have hhalf : e / 2 < 2 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by
      simpa only [pow_succ] using he)
    have hpow : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
      calc
        a ^ e = a ^ (e / 2 * 2 + e % 2) := by congr 1; omega
        _ = _ := by rw [pow_add, pow_mul, pow_two]
    simp only [powMod, if_neg hzero, ih _ hhalf, Nat.mod_mul_mod, Nat.mul_mod_mod]
    exact congrArg (· % m) hpow.symm

/-- A modular certificate for a Proth candidate with the fixed two-power. -/
private theorem prime_of_proth_test {k : ℕ} (hk : 0 < k) (hk' : k < 2 ^ 45)
    (htest : 3 ^ (k * 2 ^ 44) % (k * 2 ^ 45 + 1) = k * 2 ^ 45) :
    (k * 2 ^ 45 + 1).Prime := by
  let n := k * 2 ^ 45 + 1
  change n.Prime
  have hn : 1 < n := by
    dsimp [n]
    omega
  by_contra hcomp
  have hd := Nat.minFac_dvd n
  have hp := Nat.minFac_prime hn.ne'
  have hp2 : n.minFac ≠ 2 := by
    intro he
    rw [he, Nat.dvd_iff_mod_eq_zero] at hd
    dsimp [n] at hd
    omega
  have hdiv : n ∣ (3 ^ k) ^ (2 ^ 44) + 1 := by
    change (k * 2 ^ 45 + 1) ∣ (3 ^ k) ^ (2 ^ 44) + 1
    rw [← pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, htest,
      Nat.mod_eq_of_lt hn, Nat.mod_self]
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 (dvd_trans hd hdiv)
  change n.minFac = j * 2 ^ 45 + 1 at hj
  have hjpos : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    simp [hz, hp.ne_one] at hj
  have hmin : 2 ^ 45 + 1 ≤ n.minFac := by
    norm_num1 at hj ⊢
    omega
  have hlarge : (2 ^ 45 + 1 : ℕ) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hmin 2
  have hsmall : n < (2 ^ 45 + 1 : ℕ) ^ 2 := by
    dsimp [n]
    norm_num1 at hk' ⊢
    omega
  exact (not_lt_of_ge (hlarge.trans (Nat.minFac_sq_le_self (zero_lt_one.trans hn) hcomp))) hsmall

/--
Proth offsets in 40 blocks of 64. Each offset occupies 11 bits, least
significant first in each word. They are only hints: every modular residue
is checked by the kernel. The stride and offset budget are as in the lattice
used by the formalized ladder in calr3/ternary-goldbach.
-/
private def offsetWords : Array ℕ := #[
  0x1c1480c0230f200c0a01605a0140080904c0581381701a0a8010010000200200c00a0401801a10a0302504907e0981b84b0f407c0781403824c1c00a0c60ec0b00905e0d03481117603c118130001e85001507609404874,
  0x740f842034094060230440c01600419e0441702702e0f40c00e0ce018028c40060200802a03422c1383e0b0054160160360442601809404c810320260782501001214c068030402684c86b0560e40a0040ae1c40080f,
  0x68090178040b405c1d01e02e0100c00800e0b408858108068080030220340f0051340900883404808c038300ac04c0002604a0540a00a0841580800002801c1200b0140303587304e200038030040c42282002015c19022,
  0x521c00783502600c0580d0720a4158180640a0120260aa1083e8010000e01e800010034120620620a81a81f07e050080331c604015011110078040610481940380300a1003600b05000c0d0820360e01400604604c0780e,
  0x1e0d4140120c40403c03b0200180e80d03605c0802402e1b42280203e09c3401f0c00500503603a0280a8470501980885b1980c80684b01c0100183b02c0300a00d06c11c0502d01c0880182f00206c130a00300e005066,
  0x3e0482b00a02a038110240880284f8620f80cc0586d072158230840460340186b0500fc0e80401e0380805701001c0300b04a114310130060d4008120ac0ac060080c203c040580a81040080907c04c1980e1040600d02b,
  0x9a04c2580e0980d8268070721940383300a04c1b07a020048358040363500801508e04c1982601409c0401c0540140080005e0644681d008108130160ba1ac0084b0160b82d002038018118070241942d85100a1302b80e,
  0x9c08c1280f02201c0d81a05c06c568370300740980602e06401868026000418010e40e00b04804601c210410080241608b00c0740980304c01c000290da0480a01f04823c1100305e010150cb00e0b40d0310f60200c83c,
  0x201831034048044098300461840783805600c2200103002c0e0180040a02101709200c088100900ec668270b20340300204400c7f0160cc0683200c0521841e00e00e0241001003c0382180c1182a42a0170a405402804,
  0x340b81803513a0240a03100c08c290030b2088018020140002501f0c61880e0030e80287203e01a0780700d03c02c0681b01001c0180b07a0600702e1741281400901007c000260c800c0b8250060f80f83003a0700d82f,
  0x60146080f022154000380e60f025007018104668000820f40901a0500006a00d00c0140985707c0d00302001a0780701c03c0082c0000280e81982906209c2501602a2182481208e028240bf0920fc1003101205c0f82a,
  0x501501480700603800866016034060110320e44004f0ba014290330220940a81d01a060058a30fc0502485d1781b40f0080982c40280d1320980b00f08208813814008048070100000382f0480341540482c0560c008804,
  0x220d00c01a026114418040061880981507c1601808601a030070280300140381e076010150200020b40b82b02a068320330ac118198320020180d0a90780081580005201009014020144370250720381b83f03a14813829,
  0x660740c87b02e11815005074030058251321f40f81201c0700c0380fe0300400702a2842d80307c1000181d0201681a84601e26c4580c0881a80f01707400c0702b0ea00814036010058030080981ec160160060800c830,
  0x18e0c02e0040660380e00f0a61240a8230c20d8028d6048080128001300c4048680321081183a04835c2180f02e0e80000500809c1006a05a1c4020090100040182c18209010001006020440060460c4060440200240e834,
  0x70034138200020240103a1084040680f0222200480b0260181181f00c1100380006404013817074348340040120202303f0a007c0301d03e03c040280181642002401001001841008030100010540741280602e01c39002,
  0x181ac410270100a01c81409e090070430f61041882703a1900782301400c1c0400000b0800060340c41501702c0300a01c1081103684e01007c6c0770d40241489418608c020030160b819814020054058130180380b00f,
  0x44018268220e420c0383c05801c0901709e00c0400100c04417012022028078380140180401f0060200801b016010000a400e0cc148190360d42180301c0043f04a0aa1e03b80d05408c158330280581802f04a03067010,
  0x2206463014008000340a303c0680b12c06a1cc1201102c0900404903c0141702d0340281e00b074060370220b41a02784b0ca0f44984a03806c2c82b1380200f81500a0101803208c0301003d0900d42900907004c1e02c,
  0x5a11c200480e2028000320260003b8640180b01a0420760dc2882003203c1302e0360740e05a01602804868056378100190480c87104b0220a02580e03209016028012140038271360043301a17c1201300d13e0501880c,
  0x10a00c0b8010360e01106602e10c0002c0740481d8400120a40f81e148328030110620d80a0310780a40208401c040138260440a8130010120500f8030760101f82902c0cc0404302a1880204209a1e40180e0980240e834,
  0x1004c618110140601a83404e1c41401200a184030530020303b80d04e0200e0c90822502e80507a00c100070003500080301c0dc0481700e1741c00a0c008c170750d00a04802f02c0600e83107e2841281500413c0a80e,
  0x6013405003046040168320260780b80a0e4194380120a0220018320e02c42e01005a0d40500000a1781382f0800cc1d80109c0bc0500006a0281501d0080302e02e02a0500984b05e0040484d00e03c0581900600808000,
  0x4a090058340360144b8030040341e02005c0b42681602a02c1a0180fa0400901400806c1180100032c0380606a2440184d0202ac0880d12c0800f8270700a00302c032054190190a817c0080f064088078110020303e81c,
  0x221303c0350b60901180a0660140085a0040ac2106806e0301d8340660201a05405e040378020bc0fc1906717a02c0f81b02819c1f8530200001002b0cc0380c82701c0644680e02c06c1300402a0bc1280602802807817,
  0xa226c0803307c0342e8110200300b81300605c140030460584b0290020480100d036050218090160c40001d0020f01d8c703c0ec410510881540905601403c028310360742c02a0040ac0481709e0900884002a0501e85d,
  0x6e0480401f0120981101e08e0280781d14009c1d81304e0e00c82d0280400f00e0141140581c07802c0380c06404c0180502000c0d03a168008170690700880d82300e0480b80401808c050270040280c03b00e0a832837,
  0xd01541b10702c0301f0430301700e02a05e04c7f8a70aa1082081604801400887040100030650440b41002e0a80e00b09900a10c0781d0800b42c82807e170008000282440180206e0d81781c00c0b00204507c1601b00e,
  0x7e008110360520341b01d0921140101007e0800b0030940ac1680801a0600d0160c00802300601c0342403b0920a80e81605a0d41d0330222a40301407a0cc1004c0120680c860016034030050440180104f02a03802018,
  0x2c240028010180800083001019c0f077008150358040b41100202a0580880909201409c3108b08a0f80508a00a0d02581a02606c0400100c020020750401541b0080a41681780a0783740501b0341600184700807801004,
  0x8804c420290500780101f0c0038020090040400300b08006c3581f02a0c8098510401543902603e0000a0190241940f8000a604c030290920b40102803002c200330a02980a85f05c2340e83706011c218270ca0640301a,
  0x361700800f00a10c1b04104a02411825048074068ea0941482b81d008138370130241dc5602d0280402284403806c2500701802c0985d00a10c0a8110020004001f09011c068060b80881b00500806c0a0a90180b00b093,
  0xb00cc0880106c0a41d0510160ac1380804403c1a801144308188000b20580006201a1800281f15605c0684e01c0dc2e84400e03c0700702a0082d80305e0c40001403e0d8538880900381104e02e1188b82301a00c01004,
  0x3401c0000e09e06c2c82e0240380e03301c118030170200000e82e0540bc3680f03a1c00600e0140602e03102a0bc038330d6034228170e61680d0490600c8368180220400183206203c4301c0f002c308360700045e86e,
  0x3c1102794d0880040a8050ce2dc058010ea2781a00c01c0d0030380980001a81c024008500030341480601d05018c0880a0061642180c0160340482c04a2ac0e8250f60f81a00301001c0901d02000c0101c01208c14006,
  0x221c2e00102a020098630ac22c0003e0740183a0040360381702a18401c0c01402c0f00280d09c050098270100280d80e0081440883102a26c068421240286001705627c3104009c05c1100604c1484b01a0b60780e801,
  0x1c2ec000110bc000130070000a40500c1f0130048500bc00c160490120e00504500a010198020c203c1f03d07e0a43385a01c1487080509e138010130b40bc0382d0040c41b04a0742e80a01c0600800384509a0881801d,
  0x3002c170060100100d86b0561383100a144098128450520401380803e0301f02e05a020038000b20ac0a80b00203c1600703c1d01e85706a004030680a4114088250000c83087805e0ac078200ce0780585203600803809,
  0x20180a0400840440f80302801c0d8410080244480100c128110570d60b81201407a0480280405a0e00b0361900e80183e00e12c2e0340180082606301c0f45d01d02600c0102e0600142c0390ac0880d82f14c0600284f,
  0x761782b82c02c1980281c066170038450a61240f03e0b60242380700c074020ae0e215430059092018280040060680b01501019c30005014114028100d20080500c02e0581381a00e00c268191020440681202807c01835
]

private def rungOffset (j : ℕ) : ℕ :=
  ((offsetWords[j / 64]?.getD 0) >>> (11 * (j % 64))) % 2048

private def coefficient (j : ℕ) : ℕ := 111616 * (j + 1) - rungOffset j

private def testRung (j : ℕ) : Bool :=
  let k := coefficient j
  decide (powMod (k * 2 ^ 45 + 1) 3 90 (k * 2 ^ 44) = k * 2 ^ 45)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem checkedRungs :
    (List.range 40).all (fun b => (List.range 64).all (fun j => testRung (64 * b + j))) =
      true := by
  decide +kernel

private theorem certified_rung (j : ℕ) (hj : j < 2560) :
    ∃ p, Nat.Prime p ∧ (111616 * (j + 1) - 2047) * 2 ^ 45 + 1 ≤ p ∧
      p ≤ 111616 * (j + 1) * 2 ^ 45 + 1 := by
  let k := coefficient j
  have ht : rungOffset j < 2048 := Nat.mod_lt _ (by decide)
  have hklo : 111616 * (j + 1) - 2047 ≤ k := by
    dsimp [k, coefficient]
    omega
  have hkhi : k ≤ 111616 * (j + 1) := Nat.sub_le _ _
  have hk : 0 < k := by omega
  have hk' : k < 2 ^ 45 := by
    norm_num1
    omega
  have hExp : k * 2 ^ 44 < 2 ^ 90 := by
    norm_num1 at hk' ⊢
    omega
  have hb : j / 64 ∈ List.range 40 := List.mem_range.mpr (by omega)
  have hr : j % 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkedRungs _ hb) _ hr
  rw [show 64 * (j / 64) + j % 64 = j by omega] at h
  have hmod : powMod (k * 2 ^ 45 + 1) 3 90 (k * 2 ^ 44) = k * 2 ^ 45 :=
    of_decide_eq_true h
  rw [powMod_eq _ _ _ _ hExp] at hmod
  refine ⟨k * 2 ^ 45 + 1, prime_of_proth_test hk hk' hmod, ?_, ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hklo) _
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hkhi) _

/-- The stride plus the full offset budget fits in the parent window. -/
private theorem grid_padding (i : ℕ) :
    (i + 1) * (111616 * 2 ^ 45) ≤
      (111616 * i - 2047) * 2 ^ 45 + 1 + (4 * 10 ^ 18 - 4) := by
  have hpay : 111616 * i ≤ (111616 * i - 2047) + 2047 := by omega
  have hconst : (2047 + 111616) * 2 ^ 45 ≤ 1 + (4 * 10 ^ 18 - 4 : ℕ) := by norm_num
  calc
    _ = 111616 * i * 2 ^ 45 + 111616 * 2 ^ 45 := by ring
    _ ≤ ((111616 * i - 2047) + 2047) * 2 ^ 45 + 111616 * 2 ^ 45 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hpay) _
    _ = (111616 * i - 2047) * 2 ^ 45 + (2047 + 111616) * 2 ^ 45 := by ring
    _ ≤ (111616 * i - 2047) * 2 ^ 45 + (1 + (4 * 10 ^ 18 - 4)) :=
      Nat.add_le_add_left hconst _
    _ = _ := by rw [Nat.add_assoc]

/-- The lattice windows, including the first and last, cover the low band. -/
theorem initial_range {x : ℕ} (hx : 4 * 10 ^ 18 ≤ x) (hx' : x ≤ 10 ^ 22) :
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4) := by
  let d : ℕ := 111616 * 2 ^ 45
  let i : ℕ := (x - 1) / d
  have hd : 0 < d := by norm_num [d]
  have hx0 : 1 ≤ x := (by norm_num : 1 ≤ 4 * (10 : ℕ) ^ 18).trans hx
  have hi : 1 ≤ i := (Nat.le_div_iff_mul_le hd).2 (by
    norm_num [d] at hx ⊢
    omega)
  have hi' : i < 2561 := (Nat.div_lt_iff_lt_mul hd).2 (by
    norm_num [d] at hx' ⊢
    omega)
  let j := i - 1
  have hji : j + 1 = i := Nat.sub_add_cancel hi
  have hj : j < 2560 := by
    apply Nat.lt_of_succ_lt_succ
    change j + 1 < 2561
    rwa [hji]
  have hdown : i * d + 1 ≤ x := by
    calc
      i * d + 1 ≤ (x - 1) + 1 :=
        Nat.add_le_add_right (Nat.div_mul_le_self (x - 1) d) _
      _ = x := Nat.sub_add_cancel hx0
  have hup : x ≤ (i + 1) * d := by
    have h : x - 1 < (i + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self i)
    exact (Nat.sub_add_cancel hx0).symm.le.trans (Nat.succ_le_of_lt h)
  have hleft : 111616 * (j + 1) * 2 ^ 45 + 1 ≤ x := by
    calc
      111616 * (j + 1) * 2 ^ 45 + 1 = i * d + 1 := by rw [hji]; dsimp [d]; ring
      _ ≤ x := hdown
  have hright : x ≤ (111616 * (j + 1) - 2047) * 2 ^ 45 + 1 + (4 * 10 ^ 18 - 4) := by
    rw [hji]
    exact hup.trans (grid_padding i)
  obtain ⟨p, hp, hlo, hhi⟩ := certified_rung j hj
  exact ⟨p, hp, hhi.trans hleft, hright.trans (Nat.add_le_add_right hlo _)⟩

end ProthLadder

/-- If theta rises between two integer endpoints, a new prime entered its sum. -/
theorem prime_of_theta_sub_pos {a b : ℕ} (hab : a ≤ b) (h : 0 < θ b - θ a) :
    ∃ p : ℕ, Nat.Prime p ∧ a < p ∧ p ≤ b := by
  by_contra hn
  have he : Nat.primesLE a = Nat.primesLE b := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨ha, hp⟩
      exact ⟨ha.trans hab, hp⟩
    · rintro ⟨hb, hp⟩
      exact ⟨le_of_not_gt (fun ha => hn ⟨p, hp, ha, hb⟩), hp⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, he,
    sub_self] at h
  exact (lt_irrefl _ h)

private theorem sqrt_cap {y : ℝ} (hy : y ≤ 10 ^ 27) :
    Real.sqrt y ≤ 4 * 10 ^ 13 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num, hy.trans (by norm_num)⟩

private theorem log_cap {y : ℝ} (hy : 0 < y) (hY : y ≤ 10 ^ 27) :
    Real.log y ≤ 90 := by
  calc
    Real.log y ≤ Real.log ((2 : ℝ) ^ 90) := Real.log_le_log hy (hY.trans (by norm_num))
    _ = 90 * Real.log 2 := by simp [Real.log_pow]
    _ ≤ 90 := by linarith [Real.log_two_lt_d9]

private theorem log_floor {y : ℝ} (hy : 10 ^ 18 ≤ y) : 10 ≤ Real.log y := by
  calc
    10 ≤ 20 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log ((2 : ℝ) ^ 20) := by simp [Real.log_pow]
    _ ≤ Real.log y := Real.log_le_log (by positivity) ((by norm_num : (2 : ℝ) ^ 20 ≤ 10 ^ 18).trans hy)

/-- Uniform upper bound for the contribution of proper prime powers. -/
theorem prime_power_budget {y : ℝ} (hy : 1 ≤ y) (hY : y ≤ 10 ^ 27) :
    ψ y - θ y ≤ 8 * 10 ^ 15 := by
  have hprod := mul_le_mul (sqrt_cap hY) (log_cap (by linarith) hY)
    (Real.log_nonneg hy) (by positivity : 0 ≤ (4 : ℝ) * 10 ^ 13)
  linarith only [Chebyshev.psi_sub_theta_le hy, hprod]

/-- A psi increment above the total proper-prime-power budget gives a prime. -/
theorem prime_of_psi_jump {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (hB : b ≤ 10 ^ 27)
    (h : 8 * 10 ^ 15 < ψ b - ψ a) : ∃ p : ℕ, Nat.Prime p ∧ a < p ∧ p ≤ b := by
  apply prime_of_theta_sub_pos hab
  have hpow := prime_power_budget (y := b) (by exact_mod_cast hb) (by exact_mod_cast hB)
  linarith only [h, hpow, Chebyshev.theta_le_psi (a : ℝ)]

/-- The height condition in Johnston's estimate holds uniformly on this band. -/
private theorem height_sufficient {y : ℝ} (hy : 10 ^ 18 ≤ y) (hY : y ≤ 10 ^ 27) :
    (119 / 100) * Real.sqrt (y / (Real.log y) ^ 3) ≤ 3 * 10 ^ 12 := by
  have hl := log_floor hy
  have hlpos : 0 < Real.log y := by linarith
  have hdiv : y / (Real.log y) ^ 3 ≤ 10 ^ 24 := by
    apply (div_le_iff₀ (pow_pos hlpos 3)).2
    calc
      y ≤ 10 ^ 27 := hY
      _ = 10 ^ 24 * (10 : ℝ) ^ 3 := by norm_num
      _ ≤ 10 ^ 24 * (Real.log y) ^ 3 := by gcongr
  have hs : Real.sqrt (y / (Real.log y) ^ 3) ≤ 10 ^ 12 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hdiv.trans ?_⟩
    norm_num
  linarith only [hs]

private theorem psi_error (h₁ : H1) (h₂ : H2) {y : ℝ} (hy : 10 ^ 18 ≤ y)
    (hY : y ≤ 10 ^ 27) : |ψ y - y| ≤ 4 * 10 ^ 17 := by
  refine (h₂ (3 * 10 ^ 12) (by norm_num) h₁ y hy hY (height_sufficient hy hY)).trans ?_
  have hpos : 0 < y := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ y)
  calc
    Real.sqrt y * (Real.log y) ^ 2 ≤ (4 * 10 ^ 13) * (90 : ℝ) ^ 2 := by
      gcongr
      · exact sqrt_cap hY
      · exact log_cap hpos hY
    _ ≤ 4 * 10 ^ 17 := by norm_num

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1.H3 := by
  intro h₁ h₂ x hx hX
  by_cases hlo : x ≤ 10 ^ 22
  · exact initial_range hx hlo
  let a : ℕ := x - (4 * 10 ^ 18 - 4)
  have ha : 10 ^ 18 ≤ a := by
    dsimp [a]
    norm_num1 at hlo ⊢
    omega
  have hab : a ≤ x := Nat.sub_le _ _
  have hx1 : 10 ^ 18 ≤ x := ha.trans hab
  have haa : a ≤ 10 ^ 27 := hab.trans hX
  have hd : (x : ℝ) - (a : ℝ) = 4 * 10 ^ 18 - 4 := by
    have he : x = a + 3999999999999999996 := by
      dsimp [a]
      norm_num1 at hx ⊢
      omega
    have hr : (x : ℝ) = (a : ℝ) + 3999999999999999996 := by exact_mod_cast he
    linarith only [hr]
  have hu := abs_le.mp (psi_error h₁ h₂ (y := x) (by exact_mod_cast hx1) (by exact_mod_cast hX))
  have hl := abs_le.mp (psi_error h₁ h₂ (y := a) (by exact_mod_cast ha) (by exact_mod_cast haa))
  have hjump : 8 * 10 ^ 15 < ψ x - ψ a := by
    linarith only [hu.1, hl.2, hd]
  obtain ⟨p, hp, hpa, hpx⟩ := prime_of_psi_jump hab (by omega) hX hjump
  refine ⟨p, hp, hpx, ?_⟩
  dsimp [a] at hpa
  norm_num1 at hpa ⊢
  omega

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1
