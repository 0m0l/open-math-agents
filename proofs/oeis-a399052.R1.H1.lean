import OMAReductions.R_oeis_a399052_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-!
# Prime offsets for the first 40 odd primorials

The offsets are witnesses, not necessarily the least ones. For the larger
primes, each row certifies Lucas's criterion using a factorization of `p - 1`.
The factors are either small primes or certified by earlier rows. All the
modular arithmetic and the identification of the first forty primes are
checked by kernel computation.
-/

namespace OMA.OeisA399052Certificate

open OMA.S_oeis_a399052

/-- Repeated squaring. The fuel bounds the number of bits in the exponent. -/
private def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let t := modPow m a f (e / 2)
      ((t * t) % m * (if e % 2 = 1 then a else 1)) % m

private theorem modPow_correct (m a f e : ℕ) (h : e < 2 ^ f) :
    modPow m a f e = a ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [modPow, he]
  | succ f ih =>
    have h' : e / 2 < 2 ^ f := by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using h)
    by_cases hz : e = 0
    · simp [modPow, hz]
    rw [modPow, if_neg hz, ih _ h']
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    by_cases he : e % 2 = 1
    · simp only [if_pos he, ← pow_add, ← pow_succ]
      rw [show e / 2 + e / 2 + 1 = e by omega]
    · simp only [if_neg he, mul_one, ← pow_add]
      rw [show e / 2 + e / 2 = e by omega]

private structure Row where
  p : ℕ
  a : ℕ
  factors : List ℕ

private def rowValid (known : List ℕ) (r : Row) : Bool :=
  decide (1 < r.p) && decide (r.p < 2 ^ 256) && decide (r.factors.prod = r.p - 1) &&
  decide (modPow r.p r.a 256 (r.p - 1) = 1) &&
  r.factors.all (fun q => known.contains q && decide (modPow r.p r.a 256 ((r.p - 1) / q) ≠ 1))

private theorem row_sound {known : List ℕ} (hknown : ∀ q ∈ known, q.Prime)
    {r : Row} (hr : rowValid known r = true) : r.p.Prime := by
  simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hr
  rcases hr with ⟨⟨⟨⟨hp, hbound⟩, hprod⟩, hfull⟩, htests⟩
  have hpw (e : ℕ) (he : e ≤ r.p) :
      ((r.a : ZMod r.p) ^ e = 1) ↔ modPow r.p r.a 256 e = 1 := by
    rw [modPow_correct _ _ _ _ (he.trans_lt hbound), ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality r.p (r.a : ZMod r.p) ((hpw _ (by omega)).2 hfull)
  intro q hq hqd
  have hmem : q ∈ r.factors := by
    apply mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    · exact fun b hb => Nat.prime_iff.mp (hknown b (htests b hb).1)
    · rwa [hprod]
  intro htest
  exact (htests q hmem).2 ((hpw _ ((Nat.div_le_self _ _).trans (by omega))).1 htest)

private def valid (known : List ℕ) : List Row → Bool
  | [] => true
  | r :: rs => rowValid known r && valid (r.p :: known) rs

private theorem valid_sound {known : List ℕ} {rows : List Row}
    (hknown : ∀ p ∈ known, p.Prime) (h : valid known rows = true) :
    ∀ p ∈ rows.map Row.p ++ known, p.Prime := by
  induction rows generalizing known with
  | nil => simpa using hknown
  | cons r rs ih =>
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨hr, hrs⟩ := h
    have hp := row_sound hknown hr
    have hnext : ∀ p ∈ r.p :: known, p.Prime := by
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hmem
      · exact hp
      · exact hknown _ hmem
    intro p hmem
    apply ih hnext hrs p
    simp only [List.map_cons, List.mem_append, List.mem_cons] at hmem ⊢
    tauto

private def small : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   281, 283, 307, 311, 313, 317, 331, 337, 347, 349, 367, 373, 379, 401,
   409, 421, 431, 433, 439, 443, 479, 487, 491, 509, 521, 547, 557, 571,
   593, 601, 607, 641, 653, 659, 661, 677, 709, 719, 727, 733, 743, 751,
   757, 821, 863, 911, 929, 937, 967, 983]

private def block1 : List Row := [
  ⟨1163, 5, [2, 7, 83]⟩,
  ⟨1877, 2, [2, 2, 7, 67]⟩,
  ⟨15017, 3, [2, 2, 2, 1877]⟩,
  ⟨255259, 2, [2, 3, 3, 3, 29, 163]⟩,
  ⟨80831, 7, [2, 5, 59, 137]⟩,
  ⟨4849861, 2, [2, 2, 3, 5, 80831]⟩,
  ⟨3491, 2, [2, 5, 349]⟩,
  ⟨6983, 5, [2, 3491]⟩,
  ⟨111546443, 2, [2, 7, 7, 163, 6983]⟩,
  ⟨3917, 2, [2, 2, 11, 89]⟩,
  ⟨103231, 3, [2, 3, 3, 5, 31, 37]⟩,
  ⟨3234846617, 3, [2, 2, 2, 3917, 103231]⟩
]

private def known1 : List ℕ := (block1.map Row.p).reverse ++ small

private def block2 : List Row := [
  ⟨696497, 3, [2, 2, 2, 2, 101, 431]⟩,
  ⟨100280245067, 2, [2, 193, 373, 696497]⟩,
  ⟨279221, 3, [2, 2, 5, 23, 607]⟩,
  ⟨987325457, 3, [2, 2, 2, 2, 13, 17, 279221]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨3710369067407, 5, [2, 1879, 987325457]⟩,
  ⟨1434911, 11, [2, 5, 43, 47, 71]⟩,
  ⟨2178194899, 2, [2, 3, 11, 23, 1434911]⟩,
  ⟨8712779597, 2, [2, 2, 2178194899]⟩,
  ⟨152125131763621, 10, [2, 2, 3, 3, 5, 97, 8712779597]⟩,
  ⟨5009, 3, [2, 2, 2, 2, 313]⟩,
  ⟨32708771, 2, [2, 5, 653, 5009]⟩
]

private def known2 : List ℕ := (block2.map Row.p).reverse ++ known1

private def block3 : List Row := [
  ⟨303013, 2, [2, 2, 3, 3, 19, 443]⟩,
  ⟨6541380665835181, 10, [2, 2, 3, 5, 11, 303013, 32708771]⟩,
  ⟨41077, 2, [2, 2, 3, 3, 7, 163]⟩,
  ⟨13062487, 6, [2, 3, 53, 41077]⟩,
  ⟨746573381999, 7, [2, 17, 41, 41, 13062487]⟩,
  ⟨203067959903729, 3, [2, 2, 2, 2, 17, 746573381999]⟩,
  ⟨307444891294245707, 2, [2, 757, 203067959903729]⟩,
  ⟨1789, 6, [2, 2, 3, 149]⟩,
  ⟨661931, 2, [2, 5, 37, 1789]⟩,
  ⟨13266257, 3, [2, 2, 2, 2, 17, 17, 19, 151]⟩,
  ⟨5623, 5, [2, 3, 937]⟩,
  ⟨16294579238595022531, 10, [2, 3, 5, 11, 5623, 661931, 13266257]⟩
]

private def known3 : List ℕ := (block3.map Row.p).reverse ++ known2

private def block4 : List Row := [
  ⟨1319, 13, [2, 659]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨30391, 3, [2, 3, 5, 1013]⟩,
  ⟨1499, 2, [2, 7, 107]⟩,
  ⟨2999, 17, [2, 1499]⟩,
  ⟨16584670422942077, 2, [2, 2, 7, 13, 379, 1319, 2999, 30391]⟩,
  ⟨1811, 6, [2, 5, 181]⟩,
  ⟨3623, 5, [2, 1811]⟩,
  ⟨961380175077106319537, 3, [2, 2, 2, 2, 3623, 16584670422942077]⟩,
  ⟨40231, 3, [2, 3, 3, 3, 5, 149]⟩,
  ⟨482773, 5, [2, 2, 3, 40231]⟩,
  ⟨1931093, 2, [2, 2, 482773]⟩
]

private def known4 : List ℕ := (block4.map Row.p).reverse ++ known3

private def block5 : List Row := [
  ⟨2583907, 2, [2, 3, 13, 157, 211]⟩,
  ⟨878528381, 2, [2, 2, 5, 17, 2583907]⟩,
  ⟨3960405941549, 2, [2, 2, 7, 7, 23, 878528381]⟩,
  ⟨7920811883099, 2, [2, 3960405941549]⟩,
  ⟨58644190679703485491639, 3, [2, 3, 3, 3, 71, 1931093, 7920811883099]⟩,
  ⟨7561, 13, [2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨2177569, 29, [2, 2, 2, 2, 2, 3, 3, 7561]⟩,
  ⟨8710277, 2, [2, 2, 2177569]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨1434929, 3, [2, 2, 2, 2, 11, 31, 263]⟩,
  ⟨15913, 5, [2, 2, 2, 3, 3, 13, 17]⟩,
  ⟨95479, 17, [2, 3, 15913]⟩
]

private def known5 : List ℕ := (block5.map Row.p).reverse ++ known4

private def block6 : List Row := [
  ⟨381917, 2, [2, 2, 95479]⟩,
  ⟨3929160775540133527939931, 6, [2, 5, 7, 11, 1069, 381917, 1434929, 8710277]⟩,
  ⟨10601, 3, [2, 2, 2, 5, 5, 53]⟩,
  ⟨467641, 14, [2, 2, 2, 3, 3, 3, 5, 433]⟩,
  ⟨9914924483, 2, [2, 10601, 467641]⟩,
  ⟨19829848967, 5, [2, 9914924483]⟩,
  ⟨6673, 5, [2, 2, 2, 2, 3, 139]⟩,
  ⟨332134701213545411, 6, [2, 5, 251, 6673, 19829848967]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨16477, 2, [2, 2, 3, 1373]⟩,
  ⟨278970415063349480483707873, 5, [2, 2, 2, 2, 2, 3, 3, 3, 59, 16477, 332134701213545411]⟩,
  ⟨9859, 2, [2, 3, 31, 53]⟩
]

private def known6 : List ℕ := (block6.map Row.p).reverse ++ known5

private def block7 : List Row := [
  ⟨28057, 5, [2, 2, 2, 3, 7, 167]⟩,
  ⟨872724245228039, 14, [2, 7, 19, 29, 409, 9859, 28057]⟩,
  ⟨8821, 2, [2, 2, 3, 3, 5, 7, 7]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨440894717, 2, [2, 2, 233, 367, 1289]⟩,
  ⟨20364840299624512075310661739, 2, [2, 3, 8821, 440894717, 872724245228039]⟩,
  ⟨31123, 3, [2, 3, 3, 7, 13, 19]⟩,
  ⟨43738272329, 3, [2, 2, 2, 97, 1811, 31123]⟩,
  ⟨172503746065577, 3, [2, 2, 2, 17, 29, 43738272329]⟩,
  ⟨636541, 7, [2, 2, 3, 5, 103, 103]⟩,
  ⟨788638423367811987230167783, 5, [2, 3, 3, 7, 7, 17, 479, 636541, 172503746065577]⟩,
  ⟨1608822383670336453949542277321, 103, [2, 2, 2, 3, 5, 17, 788638423367811987230167783]⟩
]

private def known7 : List ℕ := (block7.map Row.p).reverse ++ known6

private def block8 : List Row := [
  ⟨22193, 3, [2, 2, 2, 2, 19, 73]⟩,
  ⟨66041, 3, [2, 2, 2, 5, 13, 127]⟩,
  ⟨2377477, 2, [2, 2, 3, 3, 66041]⟩,
  ⟨7253, 2, [2, 2, 7, 7, 37]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨30389, 2, [2, 2, 71, 107]⟩,
  ⟨60779, 2, [2, 30389]⟩,
  ⟨121559, 7, [2, 60779]⟩,
  ⟨1701827, 5, [2, 7, 121559]⟩,
  ⟨51054811, 2, [2, 3, 5, 1701827]⟩,
  ⟨3905519847039329237, 2, [2, 2, 421, 6263, 7253, 51054811]⟩,
  ⟨3008431889438965567471995877, 2, [2, 2, 3, 3, 3, 3, 2377477, 3905519847039329237]⟩
]

private def known8 : List ℕ := (block8.map Row.p).reverse ++ known7

private def block9 : List Row := [
  ⟨133532257844637925677812008996523, 2, [2, 22193, 3008431889438965567471995877]⟩,
  ⟨78347, 2, [2, 43, 911]⟩,
  ⟨2037023, 5, [2, 13, 78347]⟩,
  ⟨187406117, 2, [2, 2, 23, 2037023]⟩,
  ⟨9181, 2, [2, 2, 3, 3, 3, 5, 17]⟩,
  ⟨91811, 2, [2, 5, 9181]⟩,
  ⟨15607871, 11, [2, 5, 17, 91811]⟩,
  ⟨16915685726833, 15, [2, 2, 2, 2, 3, 67, 337, 15607871]⟩,
  ⟨5176199832410899, 2, [2, 3, 3, 17, 16915685726833]⟩,
  ⟨22549, 2, [2, 2, 3, 1879]⟩,
  ⟨90197, 2, [2, 2, 22549]⟩,
  ⟨125013043, 3, [2, 3, 3, 7, 11, 90197]⟩
]

private def known9 : List ℕ := (block9.map Row.p).reverse ++ known8

private def block10 : List Row := [
  ⟨11884370948172775385325268800679163, 2, [2, 7, 7, 125013043, 187406117, 5176199832410899]⟩,
  ⟨51859, 3, [2, 3, 3, 43, 67]⟩,
  ⟨179137141, 2, [2, 2, 3, 5, 7, 7, 13, 43, 109]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨4349, 2, [2, 2, 1087]⟩,
  ⟨5415079069, 2, [2, 2, 3, 3, 3, 3, 3, 3, 7, 61, 4349]⟩,
  ⟨13472716723673, 3, [2, 2, 2, 311, 5415079069]⟩,
  ⟨568549, 2, [2, 2, 3, 3, 17, 929]⟩,
  ⟨6822589, 6, [2, 2, 3, 568549]⟩,
  ⟨1152783981972759212376551073665878051, 2, [2, 3, 3, 3, 5, 5, 51859, 6822589, 179137141, 13472716723673]⟩,
  ⟨12037, 5, [2, 2, 3, 17, 59]⟩,
  ⟨120371, 2, [2, 5, 12037]⟩
]

private def known10 : List ℕ := (block10.map Row.p).reverse ++ known9

private def block11 : List Row := [
  ⟨2347, 3, [2, 3, 17, 23]⟩,
  ⟨41246567603, 2, [2, 73, 2347, 120371]⟩,
  ⟨1398283, 3, [2, 3, 241, 967]⟩,
  ⟨3347, 2, [2, 7, 239]⟩,
  ⟨4193327668097, 3, [2, 2, 2, 2, 2, 2, 2, 7, 3347, 1398283]⟩,
  ⟨628999150214551, 3, [2, 3, 5, 5, 4193327668097]⟩,
  ⟨518881119431080595515825061, 2, [2, 2, 5, 41246567603, 628999150214551]⟩,
  ⟨1019, 2, [2, 509]⟩,
  ⟨28048616971, 2, [2, 3, 5, 11, 239, 349, 1019]⟩,
  ⟨116431182179248680450031658440253681849, 3, [2, 2, 2, 28048616971, 518881119431080595515825061]⟩,
  ⟨3011, 2, [2, 5, 7, 43]⟩,
  ⟨18131, 7, [2, 5, 7, 7, 37]⟩
]

private def known11 : List ℕ := (block11.map Row.p).reverse ++ known10

private def block12 : List Row := [
  ⟨36263, 5, [2, 18131]⟩,
  ⟨5665747, 12, [2, 3, 31, 83, 367]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨3221, 10, [2, 2, 5, 7, 23]⟩,
  ⟨212587, 5, [2, 3, 11, 3221]⟩,
  ⟨850349, 2, [2, 2, 212587]⟩,
  ⟨7489, 7, [2, 2, 2, 2, 2, 2, 3, 3, 13]⟩,
  ⟨296429599, 3, [2, 3, 3, 3, 733, 7489]⟩,
  ⟨3005162005140368023, 3, [2, 3, 1987, 850349, 296429599]⟩,
  ⟨11992411764462614086353260819346129198367, 5, [2, 3, 29, 131, 283, 3011, 36263, 5665747, 3005162005140368023]⟩,
  ⟨4657, 15, [2, 2, 2, 2, 3, 97]⟩,
  ⟨10169, 3, [2, 2, 2, 31, 41]⟩
]

private def known12 : List ℕ := (block12.map Row.p).reverse ++ known11

private def block13 : List Row := [
  ⟨2293, 2, [2, 2, 3, 191]⟩,
  ⟨9173, 2, [2, 2, 2293]⟩,
  ⟨373120949, 2, [2, 2, 9173, 10169]⟩,
  ⟨5897, 3, [2, 2, 2, 11, 67]⟩,
  ⟨1130951237434043, 2, [2, 257, 5897, 373120949]⟩,
  ⟨10533679825460676503, 5, [2, 4657, 1130951237434043]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨6619, 2, [2, 3, 1103]⟩,
  ⟨17449404941, 2, [2, 2, 5, 11, 23, 521, 6619]⟩,
  ⟨735225779173222184690603205293, 2, [2, 2, 17449404941, 10533679825460676503]⟩,
  ⟨31069, 2, [2, 2, 3, 3, 863]⟩,
  ⟨124277, 2, [2, 2, 31069]⟩
]

private def known13 : List ℕ := (block13.map Row.p).reverse ++ known12

private def block14 : List Row := [
  ⟨10639, 6, [2, 3, 3, 3, 197]⟩,
  ⟨106391, 23, [2, 5, 10639]⟩,
  ⟨1283188058797499707239798907670035824197533, 5, [2, 2, 3, 11, 106391, 124277, 735225779173222184690603205293]⟩,
  ⟨20129, 3, [2, 2, 2, 2, 2, 17, 37]⟩,
  ⟨675751, 3, [2, 3, 5, 5, 5, 17, 53]⟩,
  ⟨111593, 3, [2, 2, 2, 13, 29, 37]⟩,
  ⟨6053, 2, [2, 2, 17, 89]⟩,
  ⟨50581, 2, [2, 2, 3, 3, 5, 281]⟩,
  ⟨612333587, 2, [2, 6053, 50581]⟩,
  ⟨600099154665785790742559163983, 5, [2, 7, 107, 431, 20129, 111593, 675751, 612333587]⟩,
  ⟨9697, 10, [2, 2, 2, 2, 2, 3, 101]⟩,
  ⟨155153, 3, [2, 2, 2, 2, 9697]⟩
]

private def known14 : List ℕ := (block14.map Row.p).reverse ++ known13

private def block15 : List Row := [
  ⟨4033979, 2, [2, 13, 155153]⟩,
  ⟨3797, 2, [2, 2, 13, 73]⟩,
  ⟨22783, 3, [2, 3, 3797]⟩,
  ⟨139867498408927468089138080936033904837498617, 3, [2, 2, 2, 317, 22783, 4033979, 600099154665785790742559163983]⟩,
  ⟨39821, 2, [2, 2, 5, 11, 181]⟩,
  ⟨187951, 3, [2, 3, 5, 5, 7, 179]⟩,
  ⟨10881134828167, 3, [2, 3, 17, 557, 1019, 187951]⟩,
  ⟨7029213098995883, 2, [2, 17, 19, 10881134828167]⟩,
  ⟨2039, 7, [2, 1019]⟩,
  ⟨57330262035410421749, 2, [2, 2, 2039, 7029213098995883]⟩,
  ⟨1423, 3, [2, 3, 3, 79]⟩,
  ⟨5693, 2, [2, 2, 1423]⟩
]

private def known15 : List ℕ := (block15.map Row.p).reverse ++ known14

private def block16 : List Row := [
  ⟨110854703590671994192246444275074297, 3, [2, 2, 2, 67, 5693, 15913, 39821, 57330262035410421749]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨6703, 5, [2, 3, 1117]⟩,
  ⟨69684389, 2, [2, 2, 23, 113, 6703]⟩,
  ⟨15805027320208803894072603145771831246637344519, 3, [2, 3, 11, 31, 69684389, 110854703590671994192246444275074297]⟩,
  ⟨3691, 2, [2, 3, 3, 5, 41]⟩,
  ⟨1283, 2, [2, 641]⟩,
  ⟨9471107, 2, [2, 1283, 3691]⟩,
  ⟨26863, 5, [2, 3, 11, 11, 37]⟩,
  ⟨5441, 3, [2, 2, 2, 2, 2, 2, 5, 17]⟩,
  ⟨7870330327, 3, [2, 3, 491, 491, 5441]⟩,
  ⟨8342550146621, 2, [2, 2, 5, 53, 7870330327]⟩
]

private def known16 : List ℕ := (block16.map Row.p).reverse ++ known15

private def block17 : List Row := [
  ⟨2437, 2, [2, 2, 3, 7, 29]⟩,
  ⟨1432957, 5, [2, 2, 3, 7, 7, 2437]⟩,
  ⟨5731829, 2, [2, 2, 1432957]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨129629, 3, [2, 2, 23, 1409]⟩,
  ⟨29912626042560754511899272927701, 3, [2, 2, 5, 5, 11, 41, 107, 129629, 5731829, 8342550146621]⟩,
  ⟨59825252085121509023798545855403, 2, [2, 29912626042560754511899272927701]⟩,
  ⟨2007238469666518094547220599513022568322942624703, 5, [2, 3, 31, 709, 26863, 9471107, 59825252085121509023798545855403]⟩,
  ⟨3946177, 5, [2, 2, 2, 2, 2, 2, 3, 3, 13, 17, 31]⟩,
  ⟨151217502641, 3, [2, 2, 2, 2, 5, 479, 3946177]⟩,
  ⟨4391, 14, [2, 5, 439]⟩,
  ⟨94642393303, 5, [2, 3, 3, 3, 17, 53, 443, 4391]⟩
]

private def known17 : List ℕ := (block17.map Row.p).reverse ++ known16

private def block18 : List Row := [
  ⟨85869518155481779279339, 2, [2, 3, 94642393303, 151217502641]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨3779, 2, [2, 1889]⟩,
  ⟨1050563, 2, [2, 139, 3779]⟩,
  ⟨115561931, 2, [2, 5, 11, 1050563]⟩,
  ⟨3907, 2, [2, 3, 3, 7, 31]⟩,
  ⟨130660761739, 2, [2, 3, 13, 13, 13, 43, 59, 3907]⟩,
  ⟨9791, 11, [2, 5, 11, 89]⟩,
  ⟨19583, 5, [2, 9791]⟩,
  ⟨262948239526313870385685898536205956450305483726949, 2, [2, 2, 3, 863, 19583, 115561931, 130660761739, 85869518155481779279339]⟩,
  ⟨7229, 2, [2, 2, 13, 139]⟩,
  ⟨361451, 2, [2, 5, 5, 7229]⟩
]

private def known18 : List ℕ := (block18.map Row.p).reverse ++ known17

private def block19 : List Row := [
  ⟨719557, 2, [2, 2, 3, 61, 983]⟩,
  ⟨7195571, 2, [2, 5, 719557]⟩,
  ⟨489298829, 2, [2, 2, 17, 7195571]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨23021, 2, [2, 2, 5, 1151]⟩,
  ⟨1795639, 3, [2, 3, 13, 23021]⟩,
  ⟨81049, 7, [2, 2, 2, 3, 11, 307]⟩,
  ⟨141835751, 7, [2, 5, 5, 5, 7, 81049]⟩,
  ⟨30241, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨134639, 13, [2, 7, 59, 163]⟩,
  ⟨1884947, 2, [2, 7, 134639]⟩,
  ⟨13985038057572181, 6, [2, 2, 3, 3, 5, 29, 47, 30241, 1884947]⟩
]

private def known19 : List ℕ := (block19.map Row.p).reverse ++ known18

private def block20 : List Row := [
  ⟨1398503805757218101, 2, [2, 2, 5, 5, 13985038057572181]⟩,
  ⟨63871223696230475274413490023, 5, [2, 7, 23, 141835751, 1398503805757218101]⟩,
  ⟨36023908815105000242838968099460216033691851270505489, 7, [2, 2, 2, 2, 3, 37, 361451, 1795639, 489298829, 63871223696230475274413490023]⟩,
  ⟨192853, 2, [2, 2, 3, 3, 11, 487]⟩,
  ⟨901009217, 3, [2, 2, 2, 2, 2, 2, 73, 192853]⟩,
  ⟨389287, 3, [2, 3, 3, 3, 3, 3, 3, 3, 89]⟩,
  ⟨151043357, 2, [2, 2, 97, 389287]⟩,
  ⟨531440645700901267523013193, 5, [2, 2, 2, 3, 3, 3, 7, 19, 181, 751, 151043357, 901009217]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨2063, 5, [2, 1031]⟩,
  ⟨53639, 11, [2, 13, 2063]⟩,
  ⟨3181, 7, [2, 2, 3, 5, 53]⟩
]

private def known20 : List ℕ := (block20.map Row.p).reverse ++ known19

private def block21 : List Row := [
  ⟨11865131, 2, [2, 5, 373, 3181]⟩,
  ⟨2281, 7, [2, 2, 2, 3, 5, 19]⟩,
  ⟨36497, 3, [2, 2, 2, 2, 2281]⟩,
  ⟨12841, 21, [2, 2, 2, 3, 5, 107]⟩,
  ⟨2439791, 7, [2, 5, 19, 12841]⟩,
  ⟨4879583, 5, [2, 2439791]⟩,
  ⟨5007323325299595033754616565824970028683167326600217311, 15, [2, 3, 5, 17, 163, 36497, 53639, 4879583, 11865131, 531440645700901267523013193]⟩,
  ⟨50839, 3, [2, 3, 37, 229]⟩,
  ⟨304728967, 3, [2, 3, 3, 3, 3, 37, 50839]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨47777, 3, [2, 2, 2, 2, 2, 1493]⟩,
  ⟨32392807, 5, [2, 3, 113, 47777]⟩
]

private def known21 : List ℕ := (block21.map Row.p).reverse ++ known20

private def block22 : List Row := [
  ⟨267713, 3, [2, 2, 2, 2, 2, 2, 47, 89]⟩,
  ⟨22487893, 2, [2, 2, 3, 7, 267713]⟩,
  ⟨39293, 2, [2, 2, 11, 19, 47]⟩,
  ⟨60118291, 2, [2, 3, 3, 5, 17, 39293]⟩,
  ⟨4328516953, 7, [2, 2, 2, 3, 3, 60118291]⟩,
  ⟨2969, 3, [2, 2, 2, 7, 53]⟩,
  ⟨184199, 13, [2, 7, 59, 223]⟩,
  ⟨2210389, 2, [2, 2, 3, 184199]⟩,
  ⟨44769218807, 5, [2, 13, 19, 41, 2210389]⟩,
  ⟨1329198106379831, 7, [2, 5, 2969, 44769218807]⟩,
  ⟨175454150042137693, 2, [2, 2, 3, 11, 1329198106379831]⟩,
  ⟨17741857121375200297287193362108701509524157531, 2, [2, 3, 5, 1069, 22487893, 32392807, 4328516953, 175454150042137693]⟩
]

private def known22 : List ℕ := (block22.map Row.p).reverse ++ known21

private def block23 : List Row := [
  ⟨746091175469639660029437868307920534273791931663432265827, 2, [2, 3, 23, 304728967, 17741857121375200297287193362108701509524157531]⟩,
  ⟨11657, 3, [2, 2, 2, 31, 47]⟩,
  ⟨8221, 2, [2, 2, 3, 5, 137]⟩,
  ⟨40496647, 3, [2, 3, 821, 8221]⟩,
  ⟨7369, 7, [2, 2, 2, 3, 307]⟩,
  ⟨229583, 7, [2, 191, 601]⟩,
  ⟨935780309, 2, [2, 2, 1019, 229583]⟩,
  ⟨41609, 3, [2, 2, 2, 7, 743]⟩,
  ⟨83219, 2, [2, 41609]⟩,
  ⟨38946493, 2, [2, 2, 3, 3, 13, 83219]⟩,
  ⟨1196361882696086965313650293011, 2, [2, 5, 11, 7369, 38946493, 40496647, 935780309]⟩,
  ⟨13463, 5, [2, 53, 127]⟩
]

private def known23 : List ℕ := (block23.map Row.p).reverse ++ known22

private def block24 : List Row := [
  ⟨114769409327, 5, [2, 11, 13, 41, 727, 13463]⟩,
  ⟨8362904754432926831517416650966405243724511250912177, 5, [2, 2, 2, 2, 3, 199, 547, 11657, 114769409327, 1196361882696086965313650293011]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨561307, 2, [2, 3, 17, 5503]⟩,
  ⟨112659767495915588664445118114496000675342581681178272048137, 5, [2, 2, 2, 3, 561307, 8362904754432926831517416650966405243724511250912177]⟩,
  ⟨8353, 5, [2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨7547, 2, [2, 7, 7, 7, 11]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨2473, 5, [2, 2, 2, 3, 103]⟩,
  ⟨39569, 3, [2, 2, 2, 2, 2473]⟩,
  ⟨111029, 2, [2, 2, 41, 677]⟩,
  ⟨52757, 2, [2, 2, 11, 11, 109]⟩
]

private def known24 : List ℕ := (block24.map Row.p).reverse ++ known23

private def block25 : List Row := [
  ⟨123581, 2, [2, 2, 5, 37, 167]⟩,
  ⟨988649, 3, [2, 2, 2, 123581]⟩,
  ⟨723691069, 6, [2, 2, 3, 61, 988649]⟩,
  ⟨296734315713146692991, 7, [2, 5, 7, 52757, 111029, 723691069]⟩,
  ⟨6317550354415460293369680789467, 2, [2, 11, 37, 661, 39569, 296734315713146692991]⟩,
  ⟨151621208505971047040872338947209, 7, [2, 2, 2, 3, 6317550354415460293369680789467]⟩,
  ⟨1079846246979525797025092797982022499, 13, [2, 3, 1187, 151621208505971047040872338947209]⟩,
  ⟨162991992519089623802967506927406475999061, 2, [2, 2, 5, 7547, 1079846246979525797025092797982022499]⟩,
  ⟨11909, 2, [2, 2, 13, 229]⟩,
  ⟨95273, 3, [2, 2, 2, 11909]⟩,
  ⟨2417, 3, [2, 2, 2, 2, 151]⟩,
  ⟨47745419, 2, [2, 7, 17, 83, 2417]⟩
]

private def known25 : List ℕ := (block25.map Row.p).reverse ++ known24

private def block26 : List Row := [
  ⟨62279784990453403216589613960380110372563521820075170989, 2, [2, 2, 3, 7, 95273, 47745419, 162991992519089623802967506927406475999061]⟩,
  ⟨17687583496858747420317883543975872106028785323944988711217979, 2, [2, 17, 8353, 62279784990453403216589613960380110372563521820075170989]⟩,
  ⟨1657, 11, [2, 2, 2, 3, 3, 23]⟩,
  ⟨165701, 2, [2, 2, 5, 5, 1657]⟩,
  ⟨25243, 2, [2, 3, 7, 601]⟩,
  ⟨2411, 6, [2, 5, 241]⟩,
  ⟨2083, 2, [2, 3, 347]⟩,
  ⟨449929, 11, [2, 2, 2, 3, 3, 3, 2083]⟩,
  ⟨612053293, 5, [2, 2, 3, 1289, 39569]⟩,
  ⟨174637, 13, [2, 2, 3, 3, 3, 3, 7, 7, 11]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨48157, 5, [2, 2, 3, 4013]⟩
]

private def known26 : List ℕ := (block26.map Row.p).reverse ++ known25

private def block27 : List Row := [
  ⟨3178363, 2, [2, 3, 11, 48157]⟩,
  ⟨72655104862220977, 5, [2, 2, 2, 2, 3, 3, 3, 3, 101, 174637, 3178363]⟩,
  ⟨2881123343762849301752401538083537, 10, [2, 2, 2, 2, 3, 3, 449929, 612053293, 72655104862220977]⟩,
  ⟨263962758508864727327951524116137492867, 2, [2, 19, 2411, 2881123343762849301752401538083537]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨5419747, 2, [2, 3, 3, 211, 1427]⟩,
  ⟨2819, 2, [2, 1409]⟩,
  ⟨614543, 5, [2, 109, 2819]⟩,
  ⟨3516688809027063051803012659423460795162878139721629, 2, [2, 2, 614543, 5419747, 263962758508864727327951524116137492867]⟩,
  ⟨2883076109987975829511815017668067153282692007803033159928034413, 2, [2, 2, 7, 7, 25243, 165701, 3516688809027063051803012659423460795162878139721629]⟩,
  ⟨1321, 13, [2, 2, 2, 3, 5, 11]⟩,
  ⟨29063, 10, [2, 11, 1321]⟩
]

private def known27 : List ℕ := (block27.map Row.p).reverse ++ known26

private def block28 : List Row := [
  ⟨9137, 3, [2, 2, 2, 2, 571]⟩,
  ⟨767509, 6, [2, 2, 3, 7, 9137]⟩,
  ⟨70297, 5, [2, 2, 2, 3, 29, 101]⟩,
  ⟨3359, 11, [2, 23, 73]⟩,
  ⟨6719, 11, [2, 3359]⟩,
  ⟨2821981, 2, [2, 2, 3, 5, 7, 6719]⟩,
  ⟨35400123939180001503353, 3, [2, 2, 2, 29063, 70297, 767509, 2821981]⟩,
  ⟨143053, 2, [2, 2, 3, 7, 13, 131]⟩,
  ⟨36049357, 6, [2, 2, 3, 3, 7, 143053]⟩,
  ⟨144197429, 2, [2, 2, 36049357]⟩,
  ⟨10067, 2, [2, 7, 719]⟩,
  ⟨80537, 3, [2, 2, 2, 10067]⟩
]

private def known28 : List ℕ := (block28.map Row.p).reverse ++ known27

private def block29 : List Row := [
  ⟨18523511, 13, [2, 5, 23, 80537]⟩,
  ⟨38767648929146517131538440137009052755871, 13, [2, 5, 41, 18523511, 144197429, 35400123939180001503353]⟩,
  ⟨9029, 2, [2, 2, 37, 61]⟩,
  ⟨18059, 2, [2, 9029]⟩,
  ⟨3470080408309, 6, [2, 2, 3, 3, 3, 3, 71, 8353, 18059]⟩,
  ⟨14437, 5, [2, 2, 3, 3, 401]⟩,
  ⟨191145881, 3, [2, 2, 2, 5, 331, 14437]⟩,
  ⟨481473710367991963528473107950567214598209565303106537707981750317, 2, [2, 2, 31, 151, 191145881, 3470080408309, 38767648929146517131538440137009052755871]⟩,
  ⟨18401, 3, [2, 2, 2, 2, 2, 5, 5, 23]⟩,
  ⟨58309, 6, [2, 2, 3, 43, 113]⟩,
  ⟨1587287599, 3, [2, 3, 13, 349, 58309]⟩,
  ⟨34920327179, 2, [2, 11, 1587287599]⟩
]

private def known29 : List ℕ := (block29.map Row.p).reverse ++ known28

private def block30 : List Row := [
  ⟨3375611, 7, [2, 5, 7, 7, 83, 83]⟩,
  ⟨96516901374050342861979631, 3, [2, 3, 5, 241, 269, 421, 3375611, 34920327179]⟩,
  ⟨1021, 10, [2, 2, 3, 5, 17]⟩,
  ⟨841279516602740928378450888293375891016803, 2, [2, 23, 157, 227, 283, 1021, 18401, 96516901374050342861979631]⟩,
  ⟨157649, 3, [2, 2, 2, 2, 59, 167]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨166417, 5, [2, 2, 2, 2, 3, 3467]⟩,
  ⟨57529, 7, [2, 2, 2, 3, 3, 17, 47]⟩,
  ⟨402041470671216380395915859037784188268608238234566227548416073, 5, [2, 2, 2, 3, 79, 167, 57529, 157649, 166417, 841279516602740928378450888293375891016803]⟩,
  ⟨83294951893662609690425847675448128125490254797437431023480842004141, 2, [2, 2, 3, 3, 5, 1151, 402041470671216380395915859037784188268608238234566227548416073]⟩
]

private def known30 : List ℕ := (block30.map Row.p).reverse ++ known29

private def certified : List ℕ := known30

private def witnesses : Array (ℕ × ℕ × ℕ) := #[
  (2, 2, 3),
  (3, 2, 5),
  (5, 2, 17),
  (7, 2, 107),
  (11, 8, 1163),
  (13, 2, 15017),
  (17, 4, 255259),
  (19, 16, 4849861),
  (23, 8, 111546443),
  (29, 2, 3234846617),
  (31, 2, 100280245067),
  (37, 2, 3710369067407),
  (41, 16, 152125131763621),
  (43, 166, 6541380665835181),
  (47, 2, 307444891294245707),
  (53, 166, 16294579238595022531),
  (59, 2, 961380175077106319537),
  (61, 4, 58644190679703485491639),
  (67, 386, 3929160775540133527939931),
  (71, 178, 278970415063349480483707873),
  (73, 4, 20364840299624512075310661739),
  (79, 256, 1608822383670336453949542277321),
  (83, 128, 133532257844637925677812008996523),
  (89, 8, 11884370948172775385325268800679163),
  (97, 16, 1152783981972759212376551073665878051),
  (101, 314, 116431182179248680450031658440253681849),
  (103, 262, 11992411764462614086353260819346129198367),
  (107, 298, 1283188058797499707239798907670035824197533),
  (109, 2, 139867498408927468089138080936033904837498617),
  (113, 1024, 15805027320208803894072603145771831246637344519),
  (127, 838, 2007238469666518094547220599513022568322942624703),
  (131, 634, 262948239526313870385685898536205956450305483726949),
  (137, 334, 36023908815105000242838968099460216033691851270505489),
  (139, 766, 5007323325299595033754616565824970028683167326600217311),
  (149, 622, 746091175469639660029437868307920534273791931663432265827),
  (151, 2182, 112659767495915588664445118114496000675342581681178272048137),
  (157, 3044, 17687583496858747420317883543975872106028785323944988711217979),
  (163, 8, 2883076109987975829511815017668067153282692007803033159928034413),
  (167, 4682, 481473710367991963528473107950567214598209565303106537707981750317),
  (173, 9286, 83294951893662609690425847675448128125490254797437431023480842004141)
]

private def entry (i : Fin 40) : ℕ × ℕ × ℕ :=
  (witnesses[i.val]?).getD (0, 0, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small_check : small.all (fun p => decide p.Prime) = true := by
  decide +kernel

private theorem known0_sound : ∀ p ∈ small, p.Prime := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp small_check p hp)

private theorem known_extend {known : List ℕ} {block : List Row}
    (hknown : ∀ p ∈ known, p.Prime) (hblock : valid known block = true) :
    ∀ p ∈ (block.map Row.p).reverse ++ known, p.Prime := by
  intro p hp
  exact valid_sound hknown hblock p (by simpa using hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block1_check : valid small block1 = true := by
  decide +kernel

private theorem known1_sound : ∀ p ∈ known1, p.Prime :=
  known_extend known0_sound block1_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block2_check : valid known1 block2 = true := by
  decide +kernel

private theorem known2_sound : ∀ p ∈ known2, p.Prime :=
  known_extend known1_sound block2_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block3_check : valid known2 block3 = true := by
  decide +kernel

private theorem known3_sound : ∀ p ∈ known3, p.Prime :=
  known_extend known2_sound block3_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block4_check : valid known3 block4 = true := by
  decide +kernel

private theorem known4_sound : ∀ p ∈ known4, p.Prime :=
  known_extend known3_sound block4_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block5_check : valid known4 block5 = true := by
  decide +kernel

private theorem known5_sound : ∀ p ∈ known5, p.Prime :=
  known_extend known4_sound block5_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block6_check : valid known5 block6 = true := by
  decide +kernel

private theorem known6_sound : ∀ p ∈ known6, p.Prime :=
  known_extend known5_sound block6_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block7_check : valid known6 block7 = true := by
  decide +kernel

private theorem known7_sound : ∀ p ∈ known7, p.Prime :=
  known_extend known6_sound block7_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block8_check : valid known7 block8 = true := by
  decide +kernel

private theorem known8_sound : ∀ p ∈ known8, p.Prime :=
  known_extend known7_sound block8_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block9_check : valid known8 block9 = true := by
  decide +kernel

private theorem known9_sound : ∀ p ∈ known9, p.Prime :=
  known_extend known8_sound block9_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block10_check : valid known9 block10 = true := by
  decide +kernel

private theorem known10_sound : ∀ p ∈ known10, p.Prime :=
  known_extend known9_sound block10_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block11_check : valid known10 block11 = true := by
  decide +kernel

private theorem known11_sound : ∀ p ∈ known11, p.Prime :=
  known_extend known10_sound block11_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block12_check : valid known11 block12 = true := by
  decide +kernel

private theorem known12_sound : ∀ p ∈ known12, p.Prime :=
  known_extend known11_sound block12_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block13_check : valid known12 block13 = true := by
  decide +kernel

private theorem known13_sound : ∀ p ∈ known13, p.Prime :=
  known_extend known12_sound block13_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block14_check : valid known13 block14 = true := by
  decide +kernel

private theorem known14_sound : ∀ p ∈ known14, p.Prime :=
  known_extend known13_sound block14_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block15_check : valid known14 block15 = true := by
  decide +kernel

private theorem known15_sound : ∀ p ∈ known15, p.Prime :=
  known_extend known14_sound block15_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block16_check : valid known15 block16 = true := by
  decide +kernel

private theorem known16_sound : ∀ p ∈ known16, p.Prime :=
  known_extend known15_sound block16_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block17_check : valid known16 block17 = true := by
  decide +kernel

private theorem known17_sound : ∀ p ∈ known17, p.Prime :=
  known_extend known16_sound block17_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block18_check : valid known17 block18 = true := by
  decide +kernel

private theorem known18_sound : ∀ p ∈ known18, p.Prime :=
  known_extend known17_sound block18_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block19_check : valid known18 block19 = true := by
  decide +kernel

private theorem known19_sound : ∀ p ∈ known19, p.Prime :=
  known_extend known18_sound block19_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block20_check : valid known19 block20 = true := by
  decide +kernel

private theorem known20_sound : ∀ p ∈ known20, p.Prime :=
  known_extend known19_sound block20_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block21_check : valid known20 block21 = true := by
  decide +kernel

private theorem known21_sound : ∀ p ∈ known21, p.Prime :=
  known_extend known20_sound block21_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block22_check : valid known21 block22 = true := by
  decide +kernel

private theorem known22_sound : ∀ p ∈ known22, p.Prime :=
  known_extend known21_sound block22_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block23_check : valid known22 block23 = true := by
  decide +kernel

private theorem known23_sound : ∀ p ∈ known23, p.Prime :=
  known_extend known22_sound block23_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block24_check : valid known23 block24 = true := by
  decide +kernel

private theorem known24_sound : ∀ p ∈ known24, p.Prime :=
  known_extend known23_sound block24_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block25_check : valid known24 block25 = true := by
  decide +kernel

private theorem known25_sound : ∀ p ∈ known25, p.Prime :=
  known_extend known24_sound block25_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block26_check : valid known25 block26 = true := by
  decide +kernel

private theorem known26_sound : ∀ p ∈ known26, p.Prime :=
  known_extend known25_sound block26_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block27_check : valid known26 block27 = true := by
  decide +kernel

private theorem known27_sound : ∀ p ∈ known27, p.Prime :=
  known_extend known26_sound block27_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block28_check : valid known27 block28 = true := by
  decide +kernel

private theorem known28_sound : ∀ p ∈ known28, p.Prime :=
  known_extend known27_sound block28_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block29_check : valid known28 block29 = true := by
  decide +kernel

private theorem known29_sound : ∀ p ∈ known29, p.Prime :=
  known_extend known28_sound block29_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block30_check : valid known29 block30 = true := by
  decide +kernel

private theorem known30_sound : ∀ p ∈ known30, p.Prime :=
  known_extend known29_sound block30_check

private theorem certified_sound : ∀ p ∈ certified, p.Prime := known30_sound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem witness_check : ∀ i : Fin 40,
    (entry i).1.Prime ∧ Nat.count Nat.Prime (entry i).1 = i.val ∧
    0 < (entry i).2.1 ∧ (entry i).2.1 % 2 = 0 ∧
    (entry i).2.1 < (entry i).1 ^ 2 ∧
    primorial (entry i).1 / 2 + (entry i).2.1 = (entry i).2.2 ∧
    (entry i).2.2 ∈ certified := by
  decide +kernel

private theorem finite_witness : OMA.R_oeis_a399052_R1.H1 := by
  intro n hn h40
  let i : Fin 40 := ⟨n - 1, by omega⟩
  obtain ⟨hp, hi, hpos, heven, hbd, hadd, hmem⟩ := witness_check i
  have hprime : prime n = (entry i).1 := by
    unfold prime
    change Nat.count Nat.Prime (entry i).1 = n - 1 at hi
    rw [← hi]
    exact Nat.nth_count hp
  refine ⟨(entry i).2.1, ⟨hpos, Nat.even_iff.mpr heven, ?_⟩, by simpa only [hprime] using hbd⟩
  rw [oddPrimorial, hprime, hadd]
  exact certified_sound _ hmem

end OMA.OeisA399052Certificate

theorem OMA.solution : OMA.R_oeis_a399052_R1.H1 := by
  exact OMA.OeisA399052Certificate.finite_witness
