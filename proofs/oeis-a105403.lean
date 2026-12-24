import OMAStatements.S_oeis_a105403
import Mathlib.NumberTheory.LucasPrimality

/-!
# Disproof of OEIS A105403 (Schoenfield's conjecture)

We exhibit a fifth term above `10^16`: the consecutive primes
`p = 17156653171081601` and `q = 17156653171081759` (gap `158 = 2 * 79`).
Both `p - 1` and `q - 1` are `79`-smooth and divisible by `79`:
* `p - 1 = 2^7 * 5^2 * 11 * 19 * 31 * 43 * 47 * 71 * 73 * 79`
* `q - 1 = 2 * 3^5 * 17 * 23^4 * 29 * 41 * 79^2`
So `gpf (p - 1) = 79 = gpf (q - 1)`.
Primality of `p` and `q` is certified via Lucas primality with base `a = 3`
using explicit modular squaring/multiplication chains (zero kernel recursion).
Compositeness of all 157 integers strictly between `p` and `q` is certified
by divisibility by `2` for odd offsets and an explicit divisor list for even offsets.
Finally, `n := Nat.count Nat.Prime p + 1` satisfies `n > 217` (witnessed by 217
primes below `1328 < p`), `prime n = p`, and `prime (n + 1) = q`,
contradicting equality with `{2, 30, 53, 217}`.
-/

private def pVal : ℕ := 17156653171081601
private def qVal : ℕ := 17156653171081759

private def pFactors : List ℕ := [2, 5, 11, 19, 31, 43, 47, 71, 73, 79]
private def qFactors : List ℕ := [2, 3, 17, 23, 29, 41, 79]

private theorem pow_sq_mod {a e e' r r' m : ℕ} (h : a ^ e % m = r)
    (he : e + e = e') (hs : (r * r) % m = r') : a ^ e' % m = r' := by
  rw [← he, pow_add, Nat.mul_mod, h, hs]

private theorem pow_mul_mod {a e1 e2 e3 r1 r2 r' m : ℕ} (h1 : a ^ e1 % m = r1)
    (h2 : a ^ e2 % m = r2) (he : e1 + e2 = e3) (hs : (r1 * r2) % m = r') : a ^ e3 % m = r' := by
  rw [← he, pow_add, Nat.mul_mod, h1, h2, hs]

private theorem zmod_pow_eq_one_of_mod {m a e : ℕ} (h : a ^ e % m = 1) :
    (a : ZMod m) ^ e = 1 := by
  have : ((a ^ e : ℕ) : ZMod m) = ((a ^ e % m : ℕ) : ZMod m) := (ZMod.natCast_mod (a ^ e) m).symm
  rw [Nat.cast_pow] at this
  rw [this, h, Nat.cast_one]

private theorem zmod_pow_ne_one_of_mod {m a e r : ℕ} (h : a ^ e % m = r)
    (h1 : 1 < r) (h2 : r < m) : (a : ZMod m) ^ e ≠ 1 := by
  intro hcast
  have hmod : ((a ^ e % m : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, hcast, Nat.cast_one]
  rw [h, ZMod.natCast_eq_natCast_iff] at hmod
  have h3 := Nat.ModEq.eq_of_lt_of_lt hmod h2 (by omega)
  omega

private theorem p_s0 : 3 ^ 1 % pVal = 3 := by decide
private theorem p_s1 : 3 ^ 2 % pVal = 9 := pow_sq_mod p_s0 (by decide) (by decide)
private theorem p_s2 : 3 ^ 4 % pVal = 81 := pow_sq_mod p_s1 (by decide) (by decide)
private theorem p_s3 : 3 ^ 8 % pVal = 6561 := pow_sq_mod p_s2 (by decide) (by decide)
private theorem p_s4 : 3 ^ 16 % pVal = 43046721 := pow_sq_mod p_s3 (by decide) (by decide)
private theorem p_s5 : 3 ^ 32 % pVal = 1853020188851841 := pow_sq_mod p_s4 (by decide) (by decide)
private theorem p_s6 : 3 ^ 64 % pVal = 6454865626256965 := pow_sq_mod p_s5 (by decide) (by decide)
private theorem p_s7 : 3 ^ 128 % pVal = 96397954928472 := pow_sq_mod p_s6 (by decide) (by decide)
private theorem p_s8 : 3 ^ 256 % pVal = 15661594208259666 := pow_sq_mod p_s7 (by decide) (by decide)
private theorem p_s9 : 3 ^ 512 % pVal = 4333048608994815 := pow_sq_mod p_s8 (by decide) (by decide)
private theorem p_s10 : 3 ^ 1024 % pVal = 1135697284438619 := pow_sq_mod p_s9 (by decide) (by decide)
private theorem p_s11 : 3 ^ 2048 % pVal = 4199673739849030 := pow_sq_mod p_s10 (by decide) (by decide)
private theorem p_s12 : 3 ^ 4096 % pVal = 9396471745849835 := pow_sq_mod p_s11 (by decide) (by decide)
private theorem p_s13 : 3 ^ 8192 % pVal = 2742326947675310 := pow_sq_mod p_s12 (by decide) (by decide)
private theorem p_s14 : 3 ^ 16384 % pVal = 2253480920147625 := pow_sq_mod p_s13 (by decide) (by decide)
private theorem p_s15 : 3 ^ 32768 % pVal = 547162712268848 := pow_sq_mod p_s14 (by decide) (by decide)
private theorem p_s16 : 3 ^ 65536 % pVal = 13069653900954186 := pow_sq_mod p_s15 (by decide) (by decide)
private theorem p_s17 : 3 ^ 131072 % pVal = 8634176147962272 := pow_sq_mod p_s16 (by decide) (by decide)
private theorem p_s18 : 3 ^ 262144 % pVal = 5715151990550749 := pow_sq_mod p_s17 (by decide) (by decide)
private theorem p_s19 : 3 ^ 524288 % pVal = 3922030931123380 := pow_sq_mod p_s18 (by decide) (by decide)
private theorem p_s20 : 3 ^ 1048576 % pVal = 4504883898030094 := pow_sq_mod p_s19 (by decide) (by decide)
private theorem p_s21 : 3 ^ 2097152 % pVal = 2164237754909718 := pow_sq_mod p_s20 (by decide) (by decide)
private theorem p_s22 : 3 ^ 4194304 % pVal = 6385199428957313 := pow_sq_mod p_s21 (by decide) (by decide)
private theorem p_s23 : 3 ^ 8388608 % pVal = 14133596730874432 := pow_sq_mod p_s22 (by decide) (by decide)
private theorem p_s24 : 3 ^ 16777216 % pVal = 11978763366245032 := pow_sq_mod p_s23 (by decide) (by decide)
private theorem p_s25 : 3 ^ 33554432 % pVal = 12078294891040172 := pow_sq_mod p_s24 (by decide) (by decide)
private theorem p_s26 : 3 ^ 67108864 % pVal = 7098260030699073 := pow_sq_mod p_s25 (by decide) (by decide)
private theorem p_s27 : 3 ^ 134217728 % pVal = 13148875494102680 := pow_sq_mod p_s26 (by decide) (by decide)
private theorem p_s28 : 3 ^ 268435456 % pVal = 10492532304007239 := pow_sq_mod p_s27 (by decide) (by decide)
private theorem p_s29 : 3 ^ 536870912 % pVal = 8597054964571232 := pow_sq_mod p_s28 (by decide) (by decide)
private theorem p_s30 : 3 ^ 1073741824 % pVal = 16254905489190652 := pow_sq_mod p_s29 (by decide) (by decide)
private theorem p_s31 : 3 ^ 2147483648 % pVal = 2124178161927043 := pow_sq_mod p_s30 (by decide) (by decide)
private theorem p_s32 : 3 ^ 4294967296 % pVal = 7448503856451635 := pow_sq_mod p_s31 (by decide) (by decide)
private theorem p_s33 : 3 ^ 8589934592 % pVal = 7373327996277132 := pow_sq_mod p_s32 (by decide) (by decide)
private theorem p_s34 : 3 ^ 17179869184 % pVal = 3216917700606160 := pow_sq_mod p_s33 (by decide) (by decide)
private theorem p_s35 : 3 ^ 34359738368 % pVal = 8794263534637683 := pow_sq_mod p_s34 (by decide) (by decide)
private theorem p_s36 : 3 ^ 68719476736 % pVal = 13236756984759607 := pow_sq_mod p_s35 (by decide) (by decide)
private theorem p_s37 : 3 ^ 137438953472 % pVal = 6424852977282890 := pow_sq_mod p_s36 (by decide) (by decide)
private theorem p_s38 : 3 ^ 274877906944 % pVal = 10863592758020437 := pow_sq_mod p_s37 (by decide) (by decide)
private theorem p_s39 : 3 ^ 549755813888 % pVal = 2422721956716848 := pow_sq_mod p_s38 (by decide) (by decide)
private theorem p_s40 : 3 ^ 1099511627776 % pVal = 2897008227478724 := pow_sq_mod p_s39 (by decide) (by decide)
private theorem p_s41 : 3 ^ 2199023255552 % pVal = 3312804788274832 := pow_sq_mod p_s40 (by decide) (by decide)
private theorem p_s42 : 3 ^ 4398046511104 % pVal = 6441066176075796 := pow_sq_mod p_s41 (by decide) (by decide)
private theorem p_s43 : 3 ^ 8796093022208 % pVal = 2315849507061143 := pow_sq_mod p_s42 (by decide) (by decide)
private theorem p_s44 : 3 ^ 17592186044416 % pVal = 6199015814601898 := pow_sq_mod p_s43 (by decide) (by decide)
private theorem p_s45 : 3 ^ 35184372088832 % pVal = 798540369130012 := pow_sq_mod p_s44 (by decide) (by decide)
private theorem p_s46 : 3 ^ 70368744177664 % pVal = 13592475428570527 := pow_sq_mod p_s45 (by decide) (by decide)
private theorem p_s47 : 3 ^ 140737488355328 % pVal = 13529724903700778 := pow_sq_mod p_s46 (by decide) (by decide)
private theorem p_s48 : 3 ^ 281474976710656 % pVal = 137521593130129 := pow_sq_mod p_s47 (by decide) (by decide)
private theorem p_s49 : 3 ^ 562949953421312 % pVal = 7443620614161247 := pow_sq_mod p_s48 (by decide) (by decide)
private theorem p_s50 : 3 ^ 1125899906842624 % pVal = 333464702219826 := pow_sq_mod p_s49 (by decide) (by decide)
private theorem p_s51 : 3 ^ 2251799813685248 % pVal = 773401553083905 := pow_sq_mod p_s50 (by decide) (by decide)
private theorem p_s52 : 3 ^ 4503599627370496 % pVal = 3025825876404443 := pow_sq_mod p_s51 (by decide) (by decide)
private theorem p_s53 : 3 ^ 9007199254740992 % pVal = 7874126157638201 := pow_sq_mod p_s52 (by decide) (by decide)

private theorem p_pow_full : 3 ^ 17156653171081600 % pVal = 1 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 384 % pVal = 14941269237091539 := pow_mul_mod a0 p_s8 (by decide) (by decide)
  have a2 : 3 ^ 262528 % pVal = 713769058855857 := pow_mul_mod a1 p_s18 (by decide) (by decide)
  have a3 : 3 ^ 786816 % pVal = 5882698704473902 := pow_mul_mod a2 p_s19 (by decide) (by decide)
  have a4 : 3 ^ 4981120 % pVal = 1636893350178438 := pow_mul_mod a3 p_s22 (by decide) (by decide)
  have a5 : 3 ^ 13369728 % pVal = 12410788266545295 := pow_mul_mod a4 p_s23 (by decide) (by decide)
  have a6 : 3 ^ 30146944 % pVal = 3395060873421557 := pow_mul_mod a5 p_s24 (by decide) (by decide)
  have a7 : 3 ^ 164364672 % pVal = 1979815860410107 := pow_mul_mod a6 p_s27 (by decide) (by decide)
  have a8 : 3 ^ 432800128 % pVal = 43650300806939 := pow_mul_mod a7 p_s28 (by decide) (by decide)
  have a9 : 3 ^ 2580283776 % pVal = 5154467602768542 := pow_mul_mod a8 p_s31 (by decide) (by decide)
  have a10 : 3 ^ 11170218368 % pVal = 6769610279636070 := pow_mul_mod a9 p_s33 (by decide) (by decide)
  have a11 : 3 ^ 148609171840 % pVal = 16064599172049307 := pow_mul_mod a10 p_s37 (by decide) (by decide)
  have a12 : 3 ^ 423487078784 % pVal = 12943392570523042 := pow_mul_mod a11 p_s38 (by decide) (by decide)
  have a13 : 3 ^ 973242892672 % pVal = 10952248415212370 := pow_mul_mod a12 p_s39 (by decide) (by decide)
  have a14 : 3 ^ 2072754520448 % pVal = 247048308389873 := pow_mul_mod a13 p_s40 (by decide) (by decide)
  have a15 : 3 ^ 4271777776000 % pVal = 9120213965418194 := pow_mul_mod a14 p_s41 (by decide) (by decide)
  have a16 : 3 ^ 21863963820416 % pVal = 15970075751351817 := pow_mul_mod a15 p_s44 (by decide) (by decide)
  have a17 : 3 ^ 57048335909248 % pVal = 14483921813592152 := pow_mul_mod a16 p_s45 (by decide) (by decide)
  have a18 : 3 ^ 127417080086912 % pVal = 4162642792797260 := pow_mul_mod a17 p_s46 (by decide) (by decide)
  have a19 : 3 ^ 268154568442240 % pVal = 83731161641819 := pow_mul_mod a18 p_s47 (by decide) (by decide)
  have a20 : 3 ^ 1394054475284864 % pVal = 6961988170879315 := pow_mul_mod a19 p_s50 (by decide) (by decide)
  have a21 : 3 ^ 3645854288970112 % pVal = 9801977090862320 := pow_mul_mod a20 p_s51 (by decide) (by decide)
  have a22 : 3 ^ 8149453916340608 % pVal = 6798550976305875 := pow_mul_mod a21 p_s52 (by decide) (by decide)
  have a23 : 3 ^ 17156653171081600 % pVal = 1 := pow_mul_mod a22 p_s53 (by decide) (by decide)
  exact a23

private theorem p_pow_2 : 3 ^ 8578326585540800 % pVal = 17156653171081600 := by
  have a0 : 3 ^ 64 % pVal = 6454865626256965 := p_s6
  have a1 : 3 ^ 192 % pVal = 11785157605557086 := pow_mul_mod a0 p_s7 (by decide) (by decide)
  have a2 : 3 ^ 131264 % pVal = 11258865972460480 := pow_mul_mod a1 p_s17 (by decide) (by decide)
  have a3 : 3 ^ 393408 % pVal = 9034649951402488 := pow_mul_mod a2 p_s18 (by decide) (by decide)
  have a4 : 3 ^ 2490560 % pVal = 16207012869731225 := pow_mul_mod a3 p_s21 (by decide) (by decide)
  have a5 : 3 ^ 6684864 % pVal = 13739570961521160 := pow_mul_mod a4 p_s22 (by decide) (by decide)
  have a6 : 3 ^ 15073472 % pVal = 1517521734983896 := pow_mul_mod a5 p_s23 (by decide) (by decide)
  have a7 : 3 ^ 82182336 % pVal = 5193482123941268 := pow_mul_mod a6 p_s26 (by decide) (by decide)
  have a8 : 3 ^ 216400064 % pVal = 71727006908710 := pow_mul_mod a7 p_s27 (by decide) (by decide)
  have a9 : 3 ^ 1290141888 % pVal = 14390378245209956 := pow_mul_mod a8 p_s30 (by decide) (by decide)
  have a10 : 3 ^ 5585109184 % pVal = 1650475588407517 := pow_mul_mod a9 p_s32 (by decide) (by decide)
  have a11 : 3 ^ 74304585920 % pVal = 12417830744200861 := pow_mul_mod a10 p_s36 (by decide) (by decide)
  have a12 : 3 ^ 211743539392 % pVal = 13429671920932488 := pow_mul_mod a11 p_s37 (by decide) (by decide)
  have a13 : 3 ^ 486621446336 % pVal = 13875471910455757 := pow_mul_mod a12 p_s38 (by decide) (by decide)
  have a14 : 3 ^ 1036377260224 % pVal = 9992739485691579 := pow_mul_mod a13 p_s39 (by decide) (by decide)
  have a15 : 3 ^ 2135888888000 % pVal = 3185151346183568 := pow_mul_mod a14 p_s40 (by decide) (by decide)
  have a16 : 3 ^ 10931981910208 % pVal = 12947305653358344 := pow_mul_mod a15 p_s43 (by decide) (by decide)
  have a17 : 3 ^ 28524167954624 % pVal = 6362776059641932 := pow_mul_mod a16 p_s44 (by decide) (by decide)
  have a18 : 3 ^ 63708540043456 % pVal = 12331272845426767 := pow_mul_mod a17 p_s45 (by decide) (by decide)
  have a19 : 3 ^ 134077284221120 % pVal = 1041884143124096 := pow_mul_mod a18 p_s46 (by decide) (by decide)
  have a20 : 3 ^ 697027237642432 % pVal = 11768505391327260 := pow_mul_mod a19 p_s49 (by decide) (by decide)
  have a21 : 3 ^ 1822927144485056 % pVal = 3325095207134592 := pow_mul_mod a20 p_s50 (by decide) (by decide)
  have a22 : 3 ^ 4074726958170304 % pVal = 15641196343523116 := pow_mul_mod a21 p_s51 (by decide) (by decide)
  have a23 : 3 ^ 8578326585540800 % pVal = 17156653171081600 := pow_mul_mod a22 p_s52 (by decide) (by decide)
  exact a23

private theorem p_pow_5 : 3 ^ 3431330634216320 % pVal = 1976573826278456 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 384 % pVal = 14941269237091539 := pow_mul_mod a0 p_s8 (by decide) (by decide)
  have a2 : 3 ^ 896 % pVal = 10294371078195717 := pow_mul_mod a1 p_s9 (by decide) (by decide)
  have a3 : 3 ^ 4992 % pVal = 399715806181045 := pow_mul_mod a2 p_s12 (by decide) (by decide)
  have a4 : 3 ^ 13184 % pVal = 15888019533790274 := pow_mul_mod a3 p_s13 (by decide) (by decide)
  have a5 : 3 ^ 78720 % pVal = 8211357087787841 := pow_mul_mod a4 p_s16 (by decide) (by decide)
  have a6 : 3 ^ 209792 % pVal = 15970225579626330 := pow_mul_mod a5 p_s17 (by decide) (by decide)
  have a7 : 3 ^ 471936 % pVal = 427013913029359 := pow_mul_mod a6 p_s18 (by decide) (by decide)
  have a8 : 3 ^ 996224 % pVal = 14183583221425055 := pow_mul_mod a7 p_s19 (by decide) (by decide)
  have a9 : 3 ^ 9384832 % pVal = 2840478675341486 := pow_mul_mod a8 p_s23 (by decide) (by decide)
  have a10 : 3 ^ 26162048 % pVal = 8330419521297826 := pow_mul_mod a9 p_s24 (by decide) (by decide)
  have a11 : 3 ^ 59716480 % pVal = 13836266380578355 := pow_mul_mod a10 p_s25 (by decide) (by decide)
  have a12 : 3 ^ 193934208 % pVal = 6476973000654293 := pow_mul_mod a11 p_s27 (by decide) (by decide)
  have a13 : 3 ^ 730805120 % pVal = 1972501754643754 := pow_mul_mod a12 p_s29 (by decide) (by decide)
  have a14 : 3 ^ 1804546944 % pVal = 8698868707401898 := pow_mul_mod a13 p_s30 (by decide) (by decide)
  have a15 : 3 ^ 3952030592 % pVal = 12193902618254904 := pow_mul_mod a14 p_s31 (by decide) (by decide)
  have a16 : 3 ^ 12541965184 % pVal = 12447918600564623 := pow_mul_mod a15 p_s33 (by decide) (by decide)
  have a17 : 3 ^ 29721834368 % pVal = 17124811851859380 := pow_mul_mod a16 p_s34 (by decide) (by decide)
  have a18 : 3 ^ 304599741312 % pVal = 3821940295590226 := pow_mul_mod a17 p_s38 (by decide) (by decide)
  have a19 : 3 ^ 854355555200 % pVal = 8622819934284593 := pow_mul_mod a18 p_s39 (by decide) (by decide)
  have a20 : 3 ^ 18446541599616 % pVal = 799066525614899 := pow_mul_mod a19 p_s44 (by decide) (by decide)
  have a21 : 3 ^ 53630913688448 % pVal = 10561726866137083 := pow_mul_mod a20 p_s45 (by decide) (by decide)
  have a22 : 3 ^ 1179530820531072 % pVal = 14473732476733929 := pow_mul_mod a21 p_s50 (by decide) (by decide)
  have a23 : 3 ^ 3431330634216320 % pVal = 1976573826278456 := pow_mul_mod a22 p_s51 (by decide) (by decide)
  exact a23

private theorem p_pow_11 : 3 ^ 1559695742825600 % pVal = 2943309776196311 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 1152 % pVal = 331145639411674 := pow_mul_mod a0 p_s10 (by decide) (by decide)
  have a2 : 3 ^ 5248 % pVal = 14316303556386704 := pow_mul_mod a1 p_s12 (by decide) (by decide)
  have a3 : 3 ^ 13440 % pVal = 11198194917286528 := pow_mul_mod a2 p_s13 (by decide) (by decide)
  have a4 : 3 ^ 29824 % pVal = 5715363018476752 := pow_mul_mod a3 p_s14 (by decide) (by decide)
  have a5 : 3 ^ 95360 % pVal = 5958425970908892 := pow_mul_mod a4 p_s16 (by decide) (by decide)
  have a6 : 3 ^ 357504 % pVal = 244763221864237 := pow_mul_mod a5 p_s18 (by decide) (by decide)
  have a7 : 3 ^ 1406080 % pVal = 8990450605017114 := pow_mul_mod a6 p_s20 (by decide) (by decide)
  have a8 : 3 ^ 3503232 % pVal = 3195740903800579 := pow_mul_mod a7 p_s21 (by decide) (by decide)
  have a9 : 3 ^ 11891840 % pVal = 8246961747141387 := pow_mul_mod a8 p_s23 (by decide) (by decide)
  have a10 : 3 ^ 45446272 % pVal = 8090793044659840 := pow_mul_mod a9 p_s25 (by decide) (by decide)
  have a11 : 3 ^ 112555136 % pVal = 4770671237987637 := pow_mul_mod a10 p_s26 (by decide) (by decide)
  have a12 : 3 ^ 380990592 % pVal = 15206588765091419 := pow_mul_mod a11 p_s28 (by decide) (by decide)
  have a13 : 3 ^ 917861504 % pVal = 9831035146477756 := pow_mul_mod a12 p_s29 (by decide) (by decide)
  have a14 : 3 ^ 1991603328 % pVal = 1492324961109286 := pow_mul_mod a13 p_s30 (by decide) (by decide)
  have a15 : 3 ^ 4139086976 % pVal = 9152252142977271 := pow_mul_mod a14 p_s31 (by decide) (by decide)
  have a16 : 3 ^ 38498825344 % pVal = 9086926371386111 := pow_mul_mod a15 p_s35 (by decide) (by decide)
  have a17 : 3 ^ 588254639232 % pVal = 3295195812784696 := pow_mul_mod a16 p_s39 (by decide) (by decide)
  have a18 : 3 ^ 2787277894784 % pVal = 17081677473425519 := pow_mul_mod a17 p_s41 (by decide) (by decide)
  have a19 : 3 ^ 11583370916992 % pVal = 3945591710220268 := pow_mul_mod a18 p_s43 (by decide) (by decide)
  have a20 : 3 ^ 152320859272320 % pVal = 6111503829375188 := pow_mul_mod a19 p_s47 (by decide) (by decide)
  have a21 : 3 ^ 433795835982976 % pVal = 10369207385020857 := pow_mul_mod a20 p_s48 (by decide) (by decide)
  have a22 : 3 ^ 1559695742825600 % pVal = 2943309776196311 := pow_mul_mod a21 p_s50 (by decide) (by decide)
  exact a22

private theorem p_pow_19 : 3 ^ 902981745846400 % pVal = 9384310302908385 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 2176 % pVal = 4553093302181654 := pow_mul_mod a0 p_s11 (by decide) (by decide)
  have a2 : 3 ^ 10368 % pVal = 2002012927746701 := pow_mul_mod a1 p_s13 (by decide) (by decide)
  have a3 : 3 ^ 75904 % pVal = 14764691554329528 := pow_mul_mod a2 p_s16 (by decide) (by decide)
  have a4 : 3 ^ 206976 % pVal = 3378608177756622 := pow_mul_mod a3 p_s17 (by decide) (by decide)
  have a5 : 3 ^ 1255552 % pVal = 1482386481304057 := pow_mul_mod a4 p_s20 (by decide) (by decide)
  have a6 : 3 ^ 3352704 % pVal = 2711950960090073 := pow_mul_mod a5 p_s21 (by decide) (by decide)
  have a7 : 3 ^ 36907136 % pVal = 1068153320222822 := pow_mul_mod a6 p_s25 (by decide) (by decide)
  have a8 : 3 ^ 305342592 % pVal = 13334570396609836 := pow_mul_mod a7 p_s28 (by decide) (by decide)
  have a9 : 3 ^ 1379084416 % pVal = 13221378345064639 := pow_mul_mod a8 p_s30 (by decide) (by decide)
  have a10 : 3 ^ 3526568064 % pVal = 12628966448273839 := pow_mul_mod a9 p_s31 (by decide) (by decide)
  have a11 : 3 ^ 7821535360 % pVal = 107288356261129 := pow_mul_mod a10 p_s32 (by decide) (by decide)
  have a12 : 3 ^ 282699442304 % pVal = 14556696641471858 := pow_mul_mod a11 p_s38 (by decide) (by decide)
  have a13 : 3 ^ 1382211070080 % pVal = 15210757635732223 := pow_mul_mod a12 p_s40 (by decide) (by decide)
  have a14 : 3 ^ 5780257581184 % pVal = 10445113801580748 := pow_mul_mod a13 p_s42 (by decide) (by decide)
  have a15 : 3 ^ 23372443625600 % pVal = 799802193365010 := pow_mul_mod a14 p_s44 (by decide) (by decide)
  have a16 : 3 ^ 58556815714432 % pVal = 15599281609486118 := pow_mul_mod a15 p_s45 (by decide) (by decide)
  have a17 : 3 ^ 340031792425088 % pVal = 7121724198258580 := pow_mul_mod a16 p_s48 (by decide) (by decide)
  have a18 : 3 ^ 902981745846400 % pVal = 9384310302908385 := pow_mul_mod a17 p_s49 (by decide) (by decide)
  exact a18

private theorem p_pow_31 : 3 ^ 553440424873600 % pVal = 177695173119976 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 640 % pVal = 1279353206342161 := pow_mul_mod a0 p_s9 (by decide) (by decide)
  have a2 : 3 ^ 1664 % pVal = 13140970475732328 := pow_mul_mod a1 p_s10 (by decide) (by decide)
  have a3 : 3 ^ 3712 % pVal = 7462311286984725 := pow_mul_mod a2 p_s11 (by decide) (by decide)
  have a4 : 3 ^ 20096 % pVal = 2895562419234390 := pow_mul_mod a3 p_s14 (by decide) (by decide)
  have a5 : 3 ^ 52864 % pVal = 4434119161374521 := pow_mul_mod a4 p_s15 (by decide) (by decide)
  have a6 : 3 ^ 118400 % pVal = 7016211433829303 := pow_mul_mod a5 p_s16 (by decide) (by decide)
  have a7 : 3 ^ 380544 % pVal = 5769161233878095 := pow_mul_mod a6 p_s18 (by decide) (by decide)
  have a8 : 3 ^ 904832 % pVal = 5347570878611727 := pow_mul_mod a7 p_s19 (by decide) (by decide)
  have a9 : 3 ^ 3001984 % pVal = 5292910436800355 := pow_mul_mod a8 p_s21 (by decide) (by decide)
  have a10 : 3 ^ 7196288 % pVal = 14842123057227028 := pow_mul_mod a9 p_s22 (by decide) (by decide)
  have a11 : 3 ^ 15584896 % pVal = 1462175554213100 := pow_mul_mod a10 p_s23 (by decide) (by decide)
  have a12 : 3 ^ 32362112 % pVal = 6976856224253325 := pow_mul_mod a11 p_s24 (by decide) (by decide)
  have a13 : 3 ^ 65916544 % pVal = 6788638456469461 := pow_mul_mod a12 p_s25 (by decide) (by decide)
  have a14 : 3 ^ 602787456 % pVal = 4370174757150595 := pow_mul_mod a13 p_s29 (by decide) (by decide)
  have a15 : 3 ^ 1676529280 % pVal = 6628220328619230 := pow_mul_mod a14 p_s30 (by decide) (by decide)
  have a16 : 3 ^ 3824012928 % pVal = 5637123618254932 := pow_mul_mod a15 p_s31 (by decide) (by decide)
  have a17 : 3 ^ 8118980224 % pVal = 6280078914197838 := pow_mul_mod a16 p_s32 (by decide) (by decide)
  have a18 : 3 ^ 42478718592 % pVal = 507189440504184 := pow_mul_mod a17 p_s35 (by decide) (by decide)
  have a19 : 3 ^ 111198195328 % pVal = 1957391294619391 := pow_mul_mod a18 p_s36 (by decide) (by decide)
  have a20 : 3 ^ 386076102272 % pVal = 15909865499810703 := pow_mul_mod a19 p_s38 (by decide) (by decide)
  have a21 : 3 ^ 1485587730048 % pVal = 12058757461171649 := pow_mul_mod a20 p_s40 (by decide) (by decide)
  have a22 : 3 ^ 3684610985600 % pVal = 10121609807346293 := pow_mul_mod a21 p_s41 (by decide) (by decide)
  have a23 : 3 ^ 8082657496704 % pVal = 11772038504424474 := pow_mul_mod a22 p_s42 (by decide) (by decide)
  have a24 : 3 ^ 25674843541120 % pVal = 786471200091682 := pow_mul_mod a23 p_s44 (by decide) (by decide)
  have a25 : 3 ^ 60859215629952 % pVal = 14982883892197271 := pow_mul_mod a24 p_s45 (by decide) (by decide)
  have a26 : 3 ^ 131227959807616 % pVal = 10852926567410019 := pow_mul_mod a25 p_s46 (by decide) (by decide)
  have a27 : 3 ^ 271965448162944 % pVal = 422032456876677 := pow_mul_mod a26 p_s47 (by decide) (by decide)
  have a28 : 3 ^ 553440424873600 % pVal = 177695173119976 := pow_mul_mod a27 p_s48 (by decide) (by decide)
  exact a28

private theorem p_pow_43 : 3 ^ 398991934211200 % pVal = 1366046912977300 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 1152 % pVal = 331145639411674 := pow_mul_mod a0 p_s10 (by decide) (by decide)
  have a2 : 3 ^ 17536 % pVal = 16099002867020624 := pow_mul_mod a1 p_s14 (by decide) (by decide)
  have a3 : 3 ^ 50304 % pVal = 9823148788440700 := pow_mul_mod a2 p_s15 (by decide) (by decide)
  have a4 : 3 ^ 115840 % pVal = 2517682682800132 := pow_mul_mod a3 p_s16 (by decide) (by decide)
  have a5 : 3 ^ 8504448 % pVal = 13839616017880922 := pow_mul_mod a4 p_s23 (by decide) (by decide)
  have a6 : 3 ^ 75613312 % pVal = 14943229283249218 := pow_mul_mod a5 p_s26 (by decide) (by decide)
  have a7 : 3 ^ 209831040 % pVal = 12108845169420883 := pow_mul_mod a6 p_s27 (by decide) (by decide)
  have a8 : 3 ^ 2357314688 % pVal = 1648797529385539 := pow_mul_mod a7 p_s31 (by decide) (by decide)
  have a9 : 3 ^ 6652281984 % pVal = 4768016721698048 := pow_mul_mod a8 p_s32 (by decide) (by decide)
  have a10 : 3 ^ 144091235456 % pVal = 9068687606141314 := pow_mul_mod a9 p_s37 (by decide) (by decide)
  have a11 : 3 ^ 418969142400 % pVal = 401838266092179 := pow_mul_mod a10 p_s38 (by decide) (by decide)
  have a12 : 3 ^ 968724956288 % pVal = 1011766402950096 := pow_mul_mod a11 p_s39 (by decide) (by decide)
  have a13 : 3 ^ 3167748211840 % pVal = 12459184231142038 := pow_mul_mod a12 p_s41 (by decide) (by decide)
  have a14 : 3 ^ 11963841234048 % pVal = 10332542584554727 := pow_mul_mod a13 p_s43 (by decide) (by decide)
  have a15 : 3 ^ 47148213322880 % pVal = 1998048236747973 := pow_mul_mod a14 p_s45 (by decide) (by decide)
  have a16 : 3 ^ 117516957500544 % pVal = 805622578701924 := pow_mul_mod a15 p_s46 (by decide) (by decide)
  have a17 : 3 ^ 398991934211200 % pVal = 1366046912977300 := pow_mul_mod a16 p_s48 (by decide) (by decide)
  exact a17

private theorem p_pow_47 : 3 ^ 365035173852800 % pVal = 4905221782761542 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 640 % pVal = 1279353206342161 := pow_mul_mod a0 p_s9 (by decide) (by decide)
  have a2 : 3 ^ 1664 % pVal = 13140970475732328 := pow_mul_mod a1 p_s10 (by decide) (by decide)
  have a3 : 3 ^ 5760 % pVal = 13507410587476577 := pow_mul_mod a2 p_s12 (by decide) (by decide)
  have a4 : 3 ^ 13952 % pVal = 4323828495660017 := pow_mul_mod a3 p_s13 (by decide) (by decide)
  have a5 : 3 ^ 145024 % pVal = 11979016920542038 := pow_mul_mod a4 p_s17 (by decide) (by decide)
  have a6 : 3 ^ 407168 % pVal = 8303591844125272 := pow_mul_mod a5 p_s18 (by decide) (by decide)
  have a7 : 3 ^ 931456 % pVal = 7958586777938227 := pow_mul_mod a6 p_s19 (by decide) (by decide)
  have a8 : 3 ^ 1980032 % pVal = 2018157943857341 := pow_mul_mod a7 p_s20 (by decide) (by decide)
  have a9 : 3 ^ 6174336 % pVal = 7480737803574063 := pow_mul_mod a8 p_s22 (by decide) (by decide)
  have a10 : 3 ^ 14562944 % pVal = 3813892649800360 := pow_mul_mod a9 p_s23 (by decide) (by decide)
  have a11 : 3 ^ 31340160 % pVal = 13453238401488666 := pow_mul_mod a10 p_s24 (by decide) (by decide)
  have a12 : 3 ^ 64894592 % pVal = 13514060127278989 := pow_mul_mod a11 p_s25 (by decide) (by decide)
  have a13 : 3 ^ 132003456 % pVal = 16447050122616869 := pow_mul_mod a12 p_s26 (by decide) (by decide)
  have a14 : 3 ^ 266221184 % pVal = 3965339721141915 := pow_mul_mod a13 p_s27 (by decide) (by decide)
  have a15 : 3 ^ 534656640 % pVal = 7929400772676544 := pow_mul_mod a14 p_s28 (by decide) (by decide)
  have a16 : 3 ^ 1608398464 % pVal = 823154480952205 := pow_mul_mod a15 p_s30 (by decide) (by decide)
  have a17 : 3 ^ 5903365760 % pVal = 11239139244438175 := pow_mul_mod a16 p_s32 (by decide) (by decide)
  have a18 : 3 ^ 14493300352 % pVal = 2056924701445243 := pow_mul_mod a17 p_s33 (by decide) (by decide)
  have a19 : 3 ^ 31673169536 % pVal = 313255867427377 := pow_mul_mod a18 p_s34 (by decide) (by decide)
  have a20 : 3 ^ 66032907904 % pVal = 6146437466609579 := pow_mul_mod a19 p_s35 (by decide) (by decide)
  have a21 : 3 ^ 134752384640 % pVal = 8923838437676386 := pow_mul_mod a20 p_s36 (by decide) (by decide)
  have a22 : 3 ^ 272191338112 % pVal = 289141233156137 := pow_mul_mod a21 p_s37 (by decide) (by decide)
  have a23 : 3 ^ 547069245056 % pVal = 14704266389532651 := pow_mul_mod a22 p_s38 (by decide) (by decide)
  have a24 : 3 ^ 1096825058944 % pVal = 12414220702571514 := pow_mul_mod a23 p_s39 (by decide) (by decide)
  have a25 : 3 ^ 2196336686720 % pVal = 4299280115311760 := pow_mul_mod a24 p_s40 (by decide) (by decide)
  have a26 : 3 ^ 4395359942272 % pVal = 2650846736539989 := pow_mul_mod a25 p_s41 (by decide) (by decide)
  have a27 : 3 ^ 13191452964480 % pVal = 14836816958739531 := pow_mul_mod a26 p_s43 (by decide) (by decide)
  have a28 : 3 ^ 83560197142144 % pVal = 11465293380823826 := pow_mul_mod a27 p_s46 (by decide) (by decide)
  have a29 : 3 ^ 365035173852800 % pVal = 4905221782761542 := pow_mul_mod a28 p_s48 (by decide) (by decide)
  exact a29

private theorem p_pow_71 : 3 ^ 241643002409600 % pVal = 8925357213451395 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 640 % pVal = 1279353206342161 := pow_mul_mod a0 p_s9 (by decide) (by decide)
  have a2 : 3 ^ 4736 % pVal = 16084115506194808 := pow_mul_mod a1 p_s12 (by decide) (by decide)
  have a3 : 3 ^ 12928 % pVal = 12450740760506053 := pow_mul_mod a2 p_s13 (by decide) (by decide)
  have a4 : 3 ^ 144000 % pVal = 10347136116305877 := pow_mul_mod a3 p_s17 (by decide) (by decide)
  have a5 : 3 ^ 1192576 % pVal = 15727224187269481 := pow_mul_mod a4 p_s20 (by decide) (by decide)
  have a6 : 3 ^ 5386880 % pVal = 15412952936111271 := pow_mul_mod a5 p_s22 (by decide) (by decide)
  have a7 : 3 ^ 22164096 % pVal = 1291604597619123 := pow_mul_mod a6 p_s24 (by decide) (by decide)
  have a8 : 3 ^ 89272960 % pVal = 5308751488408220 := pow_mul_mod a7 p_s26 (by decide) (by decide)
  have a9 : 3 ^ 626143872 % pVal = 6513643927497322 := pow_mul_mod a8 p_s29 (by decide) (by decide)
  have a10 : 3 ^ 1699885696 % pVal = 119413972805116 := pow_mul_mod a9 p_s30 (by decide) (by decide)
  have a11 : 3 ^ 3847369344 % pVal = 14014329321307828 := pow_mul_mod a10 p_s31 (by decide) (by decide)
  have a12 : 3 ^ 8142336640 % pVal = 15759010463374495 := pow_mul_mod a11 p_s32 (by decide) (by decide)
  have a13 : 3 ^ 25322205824 % pVal = 14527038083721263 := pow_mul_mod a12 p_s34 (by decide) (by decide)
  have a14 : 3 ^ 300200112768 % pVal = 6244856476464769 := pow_mul_mod a13 p_s38 (by decide) (by decide)
  have a15 : 3 ^ 849955926656 % pVal = 716216121408054 := pow_mul_mod a14 p_s39 (by decide) (by decide)
  have a16 : 3 ^ 1949467554432 % pVal = 2058096072971790 := pow_mul_mod a15 p_s40 (by decide) (by decide)
  have a17 : 3 ^ 4148490809984 % pVal = 13030880571758271 := pow_mul_mod a16 p_s41 (by decide) (by decide)
  have a18 : 3 ^ 12944583832192 % pVal = 11493420336954078 := pow_mul_mod a17 p_s43 (by decide) (by decide)
  have a19 : 3 ^ 30536769876608 % pVal = 13142128226391252 := pow_mul_mod a18 p_s44 (by decide) (by decide)
  have a20 : 3 ^ 100905514054272 % pVal = 1420840707961470 := pow_mul_mod a19 p_s46 (by decide) (by decide)
  have a21 : 3 ^ 241643002409600 % pVal = 8925357213451395 := pow_mul_mod a20 p_s47 (by decide) (by decide)
  exact a21

private theorem p_pow_73 : 3 ^ 235022646179200 % pVal = 10424277997671872 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 384 % pVal = 14941269237091539 := pow_mul_mod a0 p_s8 (by decide) (by decide)
  have a2 : 3 ^ 1408 % pVal = 7220936506978927 := pow_mul_mod a1 p_s10 (by decide) (by decide)
  have a3 : 3 ^ 5504 % pVal = 4700022148442488 := pow_mul_mod a2 p_s12 (by decide) (by decide)
  have a4 : 3 ^ 13696 % pVal = 8417597319896440 := pow_mul_mod a3 p_s13 (by decide) (by decide)
  have a5 : 3 ^ 30080 % pVal = 7349268793529913 := pow_mul_mod a4 p_s14 (by decide) (by decide)
  have a6 : 3 ^ 62848 % pVal = 1625141052918760 := pow_mul_mod a5 p_s15 (by decide) (by decide)
  have a7 : 3 ^ 193920 % pVal = 5562853718287994 := pow_mul_mod a6 p_s17 (by decide) (by decide)
  have a8 : 3 ^ 456064 % pVal = 3195422453611691 := pow_mul_mod a7 p_s18 (by decide) (by decide)
  have a9 : 3 ^ 1504640 % pVal = 15139749198380805 := pow_mul_mod a8 p_s20 (by decide) (by decide)
  have a10 : 3 ^ 5698944 % pVal = 13217395939030358 := pow_mul_mod a9 p_s22 (by decide) (by decide)
  have a11 : 3 ^ 22476160 % pVal = 13535505787432696 := pow_mul_mod a10 p_s24 (by decide) (by decide)
  have a12 : 3 ^ 156693888 % pVal = 991252099474663 := pow_mul_mod a11 p_s27 (by decide) (by decide)
  have a13 : 3 ^ 425129344 % pVal = 3935316030970387 := pow_mul_mod a12 p_s28 (by decide) (by decide)
  have a14 : 3 ^ 962000256 % pVal = 7236144815151320 := pow_mul_mod a13 p_s29 (by decide) (by decide)
  have a15 : 3 ^ 2035742080 % pVal = 13586615761853551 := pow_mul_mod a14 p_s30 (by decide) (by decide)
  have a16 : 3 ^ 276913649024 % pVal = 11345840538304264 := pow_mul_mod a15 p_s38 (by decide) (by decide)
  have a17 : 3 ^ 826669462912 % pVal = 87451230512099 := pow_mul_mod a16 p_s39 (by decide) (by decide)
  have a18 : 3 ^ 1926181090688 % pVal = 14007138192927683 := pow_mul_mod a17 p_s40 (by decide) (by decide)
  have a19 : 3 ^ 6324227601792 % pVal = 11374436071883559 := pow_mul_mod a18 p_s42 (by decide) (by decide)
  have a20 : 3 ^ 23916413646208 % pVal = 7278521572749177 := pow_mul_mod a19 p_s44 (by decide) (by decide)
  have a21 : 3 ^ 94285157823872 % pVal = 16461170449668910 := pow_mul_mod a20 p_s46 (by decide) (by decide)
  have a22 : 3 ^ 235022646179200 % pVal = 10424277997671872 := pow_mul_mod a21 p_s47 (by decide) (by decide)
  exact a22

private theorem p_pow_79 : 3 ^ 217172824950400 % pVal = 4343405177757832 := by
  have a0 : 3 ^ 128 % pVal = 96397954928472 := p_s7
  have a1 : 3 ^ 640 % pVal = 1279353206342161 := pow_mul_mod a0 p_s9 (by decide) (by decide)
  have a2 : 3 ^ 1664 % pVal = 13140970475732328 := pow_mul_mod a1 p_s10 (by decide) (by decide)
  have a3 : 3 ^ 132736 % pVal = 6684318039562368 := pow_mul_mod a2 p_s17 (by decide) (by decide)
  have a4 : 3 ^ 394880 % pVal = 12715623390978210 := pow_mul_mod a3 p_s18 (by decide) (by decide)
  have a5 : 3 ^ 1443456 % pVal = 1399771153009728 := pow_mul_mod a4 p_s20 (by decide) (by decide)
  have a6 : 3 ^ 18220672 % pVal = 14149061897613328 := pow_mul_mod a5 p_s24 (by decide) (by decide)
  have a7 : 3 ^ 85329536 % pVal = 14313906152180214 := pow_mul_mod a6 p_s26 (by decide) (by decide)
  have a8 : 3 ^ 219547264 % pVal = 12741390398697551 := pow_mul_mod a7 p_s27 (by decide) (by decide)
  have a9 : 3 ^ 487982720 % pVal = 861530711307974 := pow_mul_mod a8 p_s28 (by decide) (by decide)
  have a10 : 3 ^ 1024853632 % pVal = 5387241833649245 := pow_mul_mod a9 p_s29 (by decide) (by decide)
  have a11 : 3 ^ 2098595456 % pVal = 8434148807727764 := pow_mul_mod a10 p_s30 (by decide) (by decide)
  have a12 : 3 ^ 19278464640 % pVal = 5536286773238910 := pow_mul_mod a11 p_s34 (by decide) (by decide)
  have a13 : 3 ^ 569034278528 % pVal = 3783785299353908 := pow_mul_mod a12 p_s39 (by decide) (by decide)
  have a14 : 3 ^ 1668545906304 % pVal = 3211123320583908 := pow_mul_mod a13 p_s40 (by decide) (by decide)
  have a15 : 3 ^ 6066592417408 % pVal = 7546145356485949 := pow_mul_mod a14 p_s42 (by decide) (by decide)
  have a16 : 3 ^ 76435336595072 % pVal = 12854674601630886 := pow_mul_mod a15 p_s46 (by decide) (by decide)
  have a17 : 3 ^ 217172824950400 % pVal = 4343405177757832 := pow_mul_mod a16 p_s47 (by decide) (by decide)
  exact a17

private theorem q_s0 : 3 ^ 1 % qVal = 3 := by decide
private theorem q_s1 : 3 ^ 2 % qVal = 9 := pow_sq_mod q_s0 (by decide) (by decide)
private theorem q_s2 : 3 ^ 4 % qVal = 81 := pow_sq_mod q_s1 (by decide) (by decide)
private theorem q_s3 : 3 ^ 8 % qVal = 6561 := pow_sq_mod q_s2 (by decide) (by decide)
private theorem q_s4 : 3 ^ 16 % qVal = 43046721 := pow_sq_mod q_s3 (by decide) (by decide)
private theorem q_s5 : 3 ^ 32 % qVal = 1853020188851841 := pow_sq_mod q_s4 (by decide) (by decide)
private theorem q_s6 : 3 ^ 64 % qVal = 9146500876959355 := pow_sq_mod q_s5 (by decide) (by decide)
private theorem q_s7 : 3 ^ 128 % qVal = 11278982901375902 := pow_sq_mod q_s6 (by decide) (by decide)
private theorem q_s8 : 3 ^ 256 % qVal = 10750054643001178 := pow_sq_mod q_s7 (by decide) (by decide)
private theorem q_s9 : 3 ^ 512 % qVal = 12228239105441800 := pow_sq_mod q_s8 (by decide) (by decide)
private theorem q_s10 : 3 ^ 1024 % qVal = 6381993637523096 := pow_sq_mod q_s9 (by decide) (by decide)
private theorem q_s11 : 3 ^ 2048 % qVal = 6961474260448509 := pow_sq_mod q_s10 (by decide) (by decide)
private theorem q_s12 : 3 ^ 4096 % qVal = 17102341687318933 := pow_sq_mod q_s11 (by decide) (by decide)
private theorem q_s13 : 3 ^ 8192 % qVal = 15484958272062076 := pow_sq_mod q_s12 (by decide) (by decide)
private theorem q_s14 : 3 ^ 16384 % qVal = 3008805944576718 := pow_sq_mod q_s13 (by decide) (by decide)
private theorem q_s15 : 3 ^ 32768 % qVal = 13223738088109145 := pow_sq_mod q_s14 (by decide) (by decide)
private theorem q_s16 : 3 ^ 65536 % qVal = 8753152671634933 := pow_sq_mod q_s15 (by decide) (by decide)
private theorem q_s17 : 3 ^ 131072 % qVal = 14776303567372203 := pow_sq_mod q_s16 (by decide) (by decide)
private theorem q_s18 : 3 ^ 262144 % qVal = 14788505268476676 := pow_sq_mod q_s17 (by decide) (by decide)
private theorem q_s19 : 3 ^ 524288 % qVal = 14377222127734831 := pow_sq_mod q_s18 (by decide) (by decide)
private theorem q_s20 : 3 ^ 1048576 % qVal = 6539128609462787 := pow_sq_mod q_s19 (by decide) (by decide)
private theorem q_s21 : 3 ^ 2097152 % qVal = 16442663873131386 := pow_sq_mod q_s20 (by decide) (by decide)
private theorem q_s22 : 3 ^ 4194304 % qVal = 4174145586725491 := pow_sq_mod q_s21 (by decide) (by decide)
private theorem q_s23 : 3 ^ 8388608 % qVal = 5849656802144075 := pow_sq_mod q_s22 (by decide) (by decide)
private theorem q_s24 : 3 ^ 16777216 % qVal = 10217631869106700 := pow_sq_mod q_s23 (by decide) (by decide)
private theorem q_s25 : 3 ^ 33554432 % qVal = 6204217287155173 := pow_sq_mod q_s24 (by decide) (by decide)
private theorem q_s26 : 3 ^ 67108864 % qVal = 2266241465507332 := pow_sq_mod q_s25 (by decide) (by decide)
private theorem q_s27 : 3 ^ 134217728 % qVal = 10304675251434077 := pow_sq_mod q_s26 (by decide) (by decide)
private theorem q_s28 : 3 ^ 268435456 % qVal = 14010276738455339 := pow_sq_mod q_s27 (by decide) (by decide)
private theorem q_s29 : 3 ^ 536870912 % qVal = 16733914400016096 := pow_sq_mod q_s28 (by decide) (by decide)
private theorem q_s30 : 3 ^ 1073741824 % qVal = 2034891233999946 := pow_sq_mod q_s29 (by decide) (by decide)
private theorem q_s31 : 3 ^ 2147483648 % qVal = 14444274219246572 := pow_sq_mod q_s30 (by decide) (by decide)
private theorem q_s32 : 3 ^ 4294967296 % qVal = 12899060982261565 := pow_sq_mod q_s31 (by decide) (by decide)
private theorem q_s33 : 3 ^ 8589934592 % qVal = 7165633537189161 := pow_sq_mod q_s32 (by decide) (by decide)
private theorem q_s34 : 3 ^ 17179869184 % qVal = 13180941034860239 := pow_sq_mod q_s33 (by decide) (by decide)
private theorem q_s35 : 3 ^ 34359738368 % qVal = 15434682364838384 := pow_sq_mod q_s34 (by decide) (by decide)
private theorem q_s36 : 3 ^ 68719476736 % qVal = 3120507016899847 := pow_sq_mod q_s35 (by decide) (by decide)
private theorem q_s37 : 3 ^ 137438953472 % qVal = 7142820123745332 := pow_sq_mod q_s36 (by decide) (by decide)
private theorem q_s38 : 3 ^ 274877906944 % qVal = 2202593696359016 := pow_sq_mod q_s37 (by decide) (by decide)
private theorem q_s39 : 3 ^ 549755813888 % qVal = 11830616847570543 := pow_sq_mod q_s38 (by decide) (by decide)
private theorem q_s40 : 3 ^ 1099511627776 % qVal = 4224179052292759 := pow_sq_mod q_s39 (by decide) (by decide)
private theorem q_s41 : 3 ^ 2199023255552 % qVal = 2604114175518163 := pow_sq_mod q_s40 (by decide) (by decide)
private theorem q_s42 : 3 ^ 4398046511104 % qVal = 1632494734230972 := pow_sq_mod q_s41 (by decide) (by decide)
private theorem q_s43 : 3 ^ 8796093022208 % qVal = 11170705458334949 := pow_sq_mod q_s42 (by decide) (by decide)
private theorem q_s44 : 3 ^ 17592186044416 % qVal = 16578995743137313 := pow_sq_mod q_s43 (by decide) (by decide)
private theorem q_s45 : 3 ^ 35184372088832 % qVal = 8307485194650358 := pow_sq_mod q_s44 (by decide) (by decide)
private theorem q_s46 : 3 ^ 70368744177664 % qVal = 2696155111627703 := pow_sq_mod q_s45 (by decide) (by decide)
private theorem q_s47 : 3 ^ 140737488355328 % qVal = 7357702081458858 := pow_sq_mod q_s46 (by decide) (by decide)
private theorem q_s48 : 3 ^ 281474976710656 % qVal = 10488210603830074 := pow_sq_mod q_s47 (by decide) (by decide)
private theorem q_s49 : 3 ^ 562949953421312 % qVal = 7396581305531251 := pow_sq_mod q_s48 (by decide) (by decide)
private theorem q_s50 : 3 ^ 1125899906842624 % qVal = 7666785678600817 := pow_sq_mod q_s49 (by decide) (by decide)
private theorem q_s51 : 3 ^ 2251799813685248 % qVal = 4931675945829192 := pow_sq_mod q_s50 (by decide) (by decide)
private theorem q_s52 : 3 ^ 4503599627370496 % qVal = 15798513452699091 := pow_sq_mod q_s51 (by decide) (by decide)
private theorem q_s53 : 3 ^ 9007199254740992 % qVal = 6261778361069560 := pow_sq_mod q_s52 (by decide) (by decide)

private theorem q_pow_full : 3 ^ 17156653171081758 % qVal = 1 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 6 % qVal = 729 := pow_mul_mod a0 q_s2 (by decide) (by decide)
  have a2 : 3 ^ 14 % qVal = 4782969 := pow_mul_mod a1 q_s3 (by decide) (by decide)
  have a3 : 3 ^ 30 % qVal = 205891132094649 := pow_mul_mod a2 q_s4 (by decide) (by decide)
  have a4 : 3 ^ 542 % qVal = 9003571238752631 := pow_mul_mod a3 q_s9 (by decide) (by decide)
  have a5 : 3 ^ 262686 % qVal = 3644811557735100 := pow_mul_mod a4 q_s18 (by decide) (by decide)
  have a6 : 3 ^ 786974 % qVal = 4297241228251735 := pow_mul_mod a5 q_s19 (by decide) (by decide)
  have a7 : 3 ^ 4981278 % qVal = 14919687259286071 := pow_mul_mod a6 q_s22 (by decide) (by decide)
  have a8 : 3 ^ 13369886 % qVal = 4761085184249722 := pow_mul_mod a7 q_s23 (by decide) (by decide)
  have a9 : 3 ^ 30147102 % qVal = 3843114723767956 := pow_mul_mod a8 q_s24 (by decide) (by decide)
  have a10 : 3 ^ 164364830 % qVal = 16463670501624301 := pow_mul_mod a9 q_s27 (by decide) (by decide)
  have a11 : 3 ^ 432800286 % qVal = 15886901103968882 := pow_mul_mod a10 q_s28 (by decide) (by decide)
  have a12 : 3 ^ 2580283934 % qVal = 1519147356600930 := pow_mul_mod a11 q_s31 (by decide) (by decide)
  have a13 : 3 ^ 11170218526 % qVal = 7355370629664967 := pow_mul_mod a12 q_s33 (by decide) (by decide)
  have a14 : 3 ^ 148609171998 % qVal = 5149535609904527 := pow_mul_mod a13 q_s37 (by decide) (by decide)
  have a15 : 3 ^ 423487078942 % qVal = 2698322599687554 := pow_mul_mod a14 q_s38 (by decide) (by decide)
  have a16 : 3 ^ 973242892830 % qVal = 648856331041585 := pow_mul_mod a15 q_s39 (by decide) (by decide)
  have a17 : 3 ^ 2072754520606 % qVal = 2961572467606125 := pow_mul_mod a16 q_s40 (by decide) (by decide)
  have a18 : 3 ^ 4271777776158 % qVal = 9029093608376947 := pow_mul_mod a17 q_s41 (by decide) (by decide)
  have a19 : 3 ^ 21863963820574 % qVal = 12685782432318540 := pow_mul_mod a18 q_s44 (by decide) (by decide)
  have a20 : 3 ^ 57048335909406 % qVal = 13485743505180904 := pow_mul_mod a19 q_s45 (by decide) (by decide)
  have a21 : 3 ^ 127417080087070 % qVal = 3344726762325351 := pow_mul_mod a20 q_s46 (by decide) (by decide)
  have a22 : 3 ^ 268154568442398 % qVal = 11780887515409996 := pow_mul_mod a21 q_s47 (by decide) (by decide)
  have a23 : 3 ^ 1394054475285022 % qVal = 4045680232614359 := pow_mul_mod a22 q_s50 (by decide) (by decide)
  have a24 : 3 ^ 3645854288970270 % qVal = 515309293561138 := pow_mul_mod a23 q_s51 (by decide) (by decide)
  have a25 : 3 ^ 8149453916340766 % qVal = 4691729672154339 := pow_mul_mod a24 q_s52 (by decide) (by decide)
  have a26 : 3 ^ 17156653171081758 % qVal = 1 := pow_mul_mod a25 q_s53 (by decide) (by decide)
  exact a26

private theorem q_pow_2 : 3 ^ 8578326585540879 % qVal = 17156653171081758 := by
  have a0 : 3 ^ 1 % qVal = 3 := q_s0
  have a1 : 3 ^ 3 % qVal = 27 := pow_mul_mod a0 q_s1 (by decide) (by decide)
  have a2 : 3 ^ 7 % qVal = 2187 := pow_mul_mod a1 q_s2 (by decide) (by decide)
  have a3 : 3 ^ 15 % qVal = 14348907 := pow_mul_mod a2 q_s3 (by decide) (by decide)
  have a4 : 3 ^ 271 % qVal = 11686375357648016 := pow_mul_mod a3 q_s8 (by decide) (by decide)
  have a5 : 3 ^ 131343 % qVal = 4545098384885579 := pow_mul_mod a4 q_s17 (by decide) (by decide)
  have a6 : 3 ^ 393487 % qVal = 4342208104784714 := pow_mul_mod a5 q_s18 (by decide) (by decide)
  have a7 : 3 ^ 2490639 % qVal = 5458633614898738 := pow_mul_mod a6 q_s21 (by decide) (by decide)
  have a8 : 3 ^ 6684943 % qVal = 10803605175074967 := pow_mul_mod a7 q_s22 (by decide) (by decide)
  have a9 : 3 ^ 15073551 % qVal = 8138045281947733 := pow_mul_mod a8 q_s23 (by decide) (by decide)
  have a10 : 3 ^ 82182415 % qVal = 14087165684453382 := pow_mul_mod a9 q_s26 (by decide) (by decide)
  have a11 : 3 ^ 216400143 % qVal = 12641778899053849 := pow_mul_mod a10 q_s27 (by decide) (by decide)
  have a12 : 3 ^ 1290141967 % qVal = 1956011075140386 := pow_mul_mod a11 q_s30 (by decide) (by decide)
  have a13 : 3 ^ 5585109263 % qVal = 1743286976886819 := pow_mul_mod a12 q_s32 (by decide) (by decide)
  have a14 : 3 ^ 74304585999 % qVal = 5242469123860181 := pow_mul_mod a13 q_s36 (by decide) (by decide)
  have a15 : 3 ^ 211743539471 % qVal = 9887854997855516 := pow_mul_mod a14 q_s37 (by decide) (by decide)
  have a16 : 3 ^ 486621446415 % qVal = 2857073037071614 := pow_mul_mod a15 q_s38 (by decide) (by decide)
  have a17 : 3 ^ 1036377260303 % qVal = 1000340928381737 := pow_mul_mod a16 q_s39 (by decide) (by decide)
  have a18 : 3 ^ 2135888888079 % qVal = 13347842800155528 := pow_mul_mod a17 q_s40 (by decide) (by decide)
  have a19 : 3 ^ 10931981910287 % qVal = 3732165196466505 := pow_mul_mod a18 q_s43 (by decide) (by decide)
  have a20 : 3 ^ 28524167954703 % qVal = 16700863751311376 := pow_mul_mod a19 q_s44 (by decide) (by decide)
  have a21 : 3 ^ 63708540043535 % qVal = 2409613632399017 := pow_mul_mod a20 q_s45 (by decide) (by decide)
  have a22 : 3 ^ 134077284221199 % qVal = 12418055261498369 := pow_mul_mod a21 q_s46 (by decide) (by decide)
  have a23 : 3 ^ 697027237642511 % qVal = 8144147865053551 := pow_mul_mod a22 q_s49 (by decide) (by decide)
  have a24 : 3 ^ 1822927144485135 % qVal = 12934468211708579 := pow_mul_mod a23 q_s50 (by decide) (by decide)
  have a25 : 3 ^ 4074726958170383 % qVal = 2382842162870188 := pow_mul_mod a24 q_s51 (by decide) (by decide)
  have a26 : 3 ^ 8578326585540879 % qVal = 17156653171081758 := pow_mul_mod a25 q_s52 (by decide) (by decide)
  exact a26

private theorem q_pow_3 : 3 ^ 5718884390360586 % qVal = 3100013234138746 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 10 % qVal = 59049 := pow_mul_mod a0 q_s3 (by decide) (by decide)
  have a2 : 3 ^ 522 % qVal = 10385579085938926 := pow_mul_mod a1 q_s9 (by decide) (by decide)
  have a3 : 3 ^ 1546 % qVal = 5007311537925594 := pow_mul_mod a2 q_s10 (by decide) (by decide)
  have a4 : 3 ^ 5642 % qVal = 8926207059017559 := pow_mul_mod a3 q_s12 (by decide) (by decide)
  have a5 : 3 ^ 22026 % qVal = 16818118018132158 := pow_mul_mod a4 q_s14 (by decide) (by decide)
  have a6 : 3 ^ 87562 % qVal = 9971629604032851 := pow_mul_mod a5 q_s16 (by decide) (by decide)
  have a7 : 3 ^ 611850 % qVal = 341684247194886 := pow_mul_mod a6 q_s19 (by decide) (by decide)
  have a8 : 3 ^ 1660426 % qVal = 4105583164400983 := pow_mul_mod a7 q_s20 (by decide) (by decide)
  have a9 : 3 ^ 10049034 % qVal = 6897381458995654 := pow_mul_mod a8 q_s23 (by decide) (by decide)
  have a10 : 3 ^ 144266762 % qVal = 1213584514328542 := pow_mul_mod a9 q_s27 (by decide) (by decide)
  have a11 : 3 ^ 2291750410 % qVal = 6055682246010865 := pow_mul_mod a10 q_s31 (by decide) (by decide)
  have a12 : 3 ^ 6586717706 % qVal = 14951220381253752 := pow_mul_mod a11 q_s32 (by decide) (by decide)
  have a13 : 3 ^ 15176652298 % qVal = 4203342821208257 := pow_mul_mod a12 q_s33 (by decide) (by decide)
  have a14 : 3 ^ 49536390666 % qVal = 10359323786189121 := pow_mul_mod a13 q_s35 (by decide) (by decide)
  have a15 : 3 ^ 324414297610 % qVal = 4073057160534231 := pow_mul_mod a14 q_s38 (by decide) (by decide)
  have a16 : 3 ^ 1423925925386 % qVal = 11035143436009771 := pow_mul_mod a15 q_s40 (by decide) (by decide)
  have a17 : 3 ^ 19016111969802 % qVal = 5412980579422570 := pow_mul_mod a16 q_s44 (by decide) (by decide)
  have a18 : 3 ^ 89384856147466 % qVal = 12506521358673569 := pow_mul_mod a17 q_s46 (by decide) (by decide)
  have a19 : 3 ^ 1215284762990090 % qVal = 1421076455842166 := pow_mul_mod a18 q_s50 (by decide) (by decide)
  have a20 : 3 ^ 5718884390360586 % qVal = 3100013234138746 := pow_mul_mod a19 q_s52 (by decide) (by decide)
  exact a20

private theorem q_pow_17 : 3 ^ 1009214892416574 % qVal = 13662150655876534 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 6 % qVal = 729 := pow_mul_mod a0 q_s2 (by decide) (by decide)
  have a2 : 3 ^ 14 % qVal = 4782969 := pow_mul_mod a1 q_s3 (by decide) (by decide)
  have a3 : 3 ^ 30 % qVal = 205891132094649 := pow_mul_mod a2 q_s4 (by decide) (by decide)
  have a4 : 3 ^ 62 % qVal = 16266636249512603 := pow_mul_mod a3 q_s5 (by decide) (by decide)
  have a5 : 3 ^ 574 % qVal = 7670217204351729 := pow_mul_mod a4 q_s9 (by decide) (by decide)
  have a6 : 3 ^ 1598 % qVal = 7077437598789284 := pow_mul_mod a5 q_s10 (by decide) (by decide)
  have a7 : 3 ^ 3646 % qVal = 4557594989415378 := pow_mul_mod a6 q_s11 (by decide) (by decide)
  have a8 : 3 ^ 7742 % qVal = 9296162974792883 := pow_mul_mod a7 q_s12 (by decide) (by decide)
  have a9 : 3 ^ 138814 % qVal = 7272471199755211 := pow_mul_mod a8 q_s17 (by decide) (by decide)
  have a10 : 3 ^ 663102 % qVal = 2342070786866904 := pow_mul_mod a9 q_s19 (by decide) (by decide)
  have a11 : 3 ^ 2760254 % qVal = 10308051020347183 := pow_mul_mod a10 q_s21 (by decide) (by decide)
  have a12 : 3 ^ 19537470 % qVal = 3721744658160272 := pow_mul_mod a11 q_s24 (by decide) (by decide)
  have a13 : 3 ^ 53091902 % qVal = 3149434302938983 := pow_mul_mod a12 q_s25 (by decide) (by decide)
  have a14 : 3 ^ 120200766 % qVal = 12467994377243855 := pow_mul_mod a13 q_s26 (by decide) (by decide)
  have a15 : 3 ^ 657071678 % qVal = 16983013164937597 := pow_mul_mod a14 q_s29 (by decide) (by decide)
  have a16 : 3 ^ 138096025150 % qVal = 9799926238389032 := pow_mul_mod a15 q_s37 (by decide) (by decide)
  have a17 : 3 ^ 412973932094 % qVal = 152266475954964 := pow_mul_mod a16 q_s38 (by decide) (by decide)
  have a18 : 3 ^ 962729745982 % qVal = 15741730171176286 := pow_mul_mod a17 q_s39 (by decide) (by decide)
  have a19 : 3 ^ 2062241373758 % qVal = 15141298574050796 := pow_mul_mod a18 q_s40 (by decide) (by decide)
  have a20 : 3 ^ 6460287884862 % qVal = 8324351081457595 := pow_mul_mod a19 q_s42 (by decide) (by decide)
  have a21 : 3 ^ 24052473929278 % qVal = 7367648544243956 := pow_mul_mod a20 q_s44 (by decide) (by decide)
  have a22 : 3 ^ 164789962284606 % qVal = 7506632294172344 := pow_mul_mod a21 q_s47 (by decide) (by decide)
  have a23 : 3 ^ 446264938995262 % qVal = 14851796992462480 := pow_mul_mod a22 q_s48 (by decide) (by decide)
  have a24 : 3 ^ 1009214892416574 % qVal = 13662150655876534 := pow_mul_mod a23 q_s49 (by decide) (by decide)
  exact a24

private theorem q_pow_23 : 3 ^ 745941442220946 % qVal = 14305386343684177 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 18 % qVal = 387420489 := pow_mul_mod a0 q_s4 (by decide) (by decide)
  have a2 : 3 ^ 146 % qVal = 9744644164634803 := pow_mul_mod a1 q_s7 (by decide) (by decide)
  have a3 : 3 ^ 402 % qVal = 3739828408716747 := pow_mul_mod a2 q_s8 (by decide) (by decide)
  have a4 : 3 ^ 914 % qVal = 11605103862614165 := pow_mul_mod a3 q_s9 (by decide) (by decide)
  have a5 : 3 ^ 5010 % qVal = 8851485505699675 := pow_mul_mod a4 q_s12 (by decide) (by decide)
  have a6 : 3 ^ 21394 % qVal = 11536161423236895 := pow_mul_mod a5 q_s14 (by decide) (by decide)
  have a7 : 3 ^ 54162 % qVal = 11598033011693766 := pow_mul_mod a6 q_s15 (by decide) (by decide)
  have a8 : 3 ^ 119698 % qVal = 4754310554670238 := pow_mul_mod a7 q_s16 (by decide) (by decide)
  have a9 : 3 ^ 250770 % qVal = 17003529182776405 := pow_mul_mod a8 q_s17 (by decide) (by decide)
  have a10 : 3 ^ 512914 % qVal = 881322267811945 := pow_mul_mod a9 q_s18 (by decide) (by decide)
  have a11 : 3 ^ 1037202 % qVal = 2740293233999721 := pow_mul_mod a10 q_s19 (by decide) (by decide)
  have a12 : 3 ^ 3134354 % qVal = 1384175928755798 := pow_mul_mod a11 q_s21 (by decide) (by decide)
  have a13 : 3 ^ 11522962 % qVal = 3240658894672911 := pow_mul_mod a12 q_s23 (by decide) (by decide)
  have a14 : 3 ^ 45077394 % qVal = 10029486573226813 := pow_mul_mod a13 q_s25 (by decide) (by decide)
  have a15 : 3 ^ 112186258 % qVal = 6826644741407162 := pow_mul_mod a14 q_s26 (by decide) (by decide)
  have a16 : 3 ^ 8702120850 % qVal = 14073959586725093 := pow_mul_mod a15 q_s33 (by decide) (by decide)
  have a17 : 3 ^ 25881990034 % qVal = 16412294416162375 := pow_mul_mod a16 q_s34 (by decide) (by decide)
  have a18 : 3 ^ 60241728402 % qVal = 5399208662363984 := pow_mul_mod a17 q_s35 (by decide) (by decide)
  have a19 : 3 ^ 197680681874 % qVal = 6973993479026062 := pow_mul_mod a18 q_s37 (by decide) (by decide)
  have a20 : 3 ^ 472558588818 % qVal = 1449360953100905 := pow_mul_mod a19 q_s38 (by decide) (by decide)
  have a21 : 3 ^ 2671581844370 % qVal = 13793051293636392 := pow_mul_mod a20 q_s41 (by decide) (by decide)
  have a22 : 3 ^ 7069628355474 % qVal = 10016008465856309 := pow_mul_mod a21 q_s42 (by decide) (by decide)
  have a23 : 3 ^ 42254000444306 % qVal = 9784406767720090 := pow_mul_mod a22 q_s45 (by decide) (by decide)
  have a24 : 3 ^ 182991488799634 % qVal = 714113452660323 := pow_mul_mod a23 q_s47 (by decide) (by decide)
  have a25 : 3 ^ 745941442220946 % qVal = 14305386343684177 := pow_mul_mod a24 q_s49 (by decide) (by decide)
  exact a25

private theorem q_pow_29 : 3 ^ 591608730037302 % qVal = 5843419747696829 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 6 % qVal = 729 := pow_mul_mod a0 q_s2 (by decide) (by decide)
  have a2 : 3 ^ 22 % qVal = 31381059609 := pow_mul_mod a1 q_s4 (by decide) (by decide)
  have a3 : 3 ^ 54 % qVal = 2083975394060447 := pow_mul_mod a2 q_s5 (by decide) (by decide)
  have a4 : 3 ^ 1078 % qVal = 6151911683644349 := pow_mul_mod a3 q_s10 (by decide) (by decide)
  have a5 : 3 ^ 3126 % qVal = 1054790971631030 := pow_mul_mod a4 q_s11 (by decide) (by decide)
  have a6 : 3 ^ 11318 % qVal = 3113563350798542 := pow_mul_mod a5 q_s13 (by decide) (by decide)
  have a7 : 3 ^ 76854 % qVal = 12442527291215579 := pow_mul_mod a6 q_s16 (by decide) (by decide)
  have a8 : 3 ^ 207926 % qVal = 16013495613429083 := pow_mul_mod a7 q_s17 (by decide) (by decide)
  have a9 : 3 ^ 1256502 % qVal = 1489183776094666 := pow_mul_mod a8 q_s20 (by decide) (by decide)
  have a10 : 3 ^ 3353654 % qVal = 1400626842891390 := pow_mul_mod a9 q_s21 (by decide) (by decide)
  have a11 : 3 ^ 70462518 % qVal = 12111154133628168 := pow_mul_mod a10 q_s26 (by decide) (by decide)
  have a12 : 3 ^ 607333430 % qVal = 12770514968443707 := pow_mul_mod a11 q_s29 (by decide) (by decide)
  have a13 : 3 ^ 2754817078 % qVal = 16612968416533308 := pow_mul_mod a12 q_s31 (by decide) (by decide)
  have a14 : 3 ^ 71474293814 % qVal = 2203414931590894 := pow_mul_mod a13 q_s36 (by decide) (by decide)
  have a15 : 3 ^ 2270497549366 % qVal = 13165671844707321 := pow_mul_mod a14 q_s41 (by decide) (by decide)
  have a16 : 3 ^ 11066590571574 % qVal = 11315710593421610 := pow_mul_mod a15 q_s43 (by decide) (by decide)
  have a17 : 3 ^ 28658776615990 % qVal = 16385324996198680 := pow_mul_mod a16 q_s44 (by decide) (by decide)
  have a18 : 3 ^ 591608730037302 % qVal = 5843419747696829 := pow_mul_mod a17 q_s49 (by decide) (by decide)
  exact a18

private theorem q_pow_41 : 3 ^ 418454955392238 % qVal = 7449689140561638 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 6 % qVal = 729 := pow_mul_mod a0 q_s2 (by decide) (by decide)
  have a2 : 3 ^ 14 % qVal = 4782969 := pow_mul_mod a1 q_s3 (by decide) (by decide)
  have a3 : 3 ^ 46 % qVal = 16971309717377637 := pow_mul_mod a2 q_s5 (by decide) (by decide)
  have a4 : 3 ^ 110 % qVal = 1379344888809505 := pow_mul_mod a3 q_s6 (by decide) (by decide)
  have a5 : 3 ^ 238 % qVal = 4051672830323017 := pow_mul_mod a4 q_s7 (by decide) (by decide)
  have a6 : 3 ^ 1262 % qVal = 6869975163363943 := pow_mul_mod a5 q_s10 (by decide) (by decide)
  have a7 : 3 ^ 3310 % qVal = 7576908389910597 := pow_mul_mod a6 q_s11 (by decide) (by decide)
  have a8 : 3 ^ 7406 % qVal = 11144925284718900 := pow_mul_mod a7 q_s12 (by decide) (by decide)
  have a9 : 3 ^ 15598 % qVal = 7756432722291904 := pow_mul_mod a8 q_s13 (by decide) (by decide)
  have a10 : 3 ^ 31982 % qVal = 7102103531954843 := pow_mul_mod a9 q_s14 (by decide) (by decide)
  have a11 : 3 ^ 556270 % qVal = 6382277442512351 := pow_mul_mod a10 q_s19 (by decide) (by decide)
  have a12 : 3 ^ 1604846 % qVal = 12627500647290324 := pow_mul_mod a11 q_s20 (by decide) (by decide)
  have a13 : 3 ^ 3701998 % qVal = 15238075120234392 := pow_mul_mod a12 q_s21 (by decide) (by decide)
  have a14 : 3 ^ 7896302 % qVal = 14058096063017675 := pow_mul_mod a13 q_s22 (by decide) (by decide)
  have a15 : 3 ^ 16284910 % qVal = 6041495333462987 := pow_mul_mod a14 q_s23 (by decide) (by decide)
  have a16 : 3 ^ 49839342 % qVal = 16557464188204003 := pow_mul_mod a15 q_s25 (by decide) (by decide)
  have a17 : 3 ^ 586710254 % qVal = 12522076829425326 := pow_mul_mod a16 q_s29 (by decide) (by decide)
  have a18 : 3 ^ 4881677550 % qVal = 11080203866158096 := pow_mul_mod a17 q_s32 (by decide) (by decide)
  have a19 : 3 ^ 22061546734 % qVal = 7122638296431027 := pow_mul_mod a18 q_s34 (by decide) (by decide)
  have a20 : 3 ^ 90781023470 % qVal = 1976181558805756 := pow_mul_mod a19 q_s36 (by decide) (by decide)
  have a21 : 3 ^ 640536837358 % qVal = 836482933763192 := pow_mul_mod a20 q_s39 (by decide) (by decide)
  have a22 : 3 ^ 5038583348462 % qVal = 10464759379616934 := pow_mul_mod a21 q_s42 (by decide) (by decide)
  have a23 : 3 ^ 13834676370670 % qVal = 3032675068845775 := pow_mul_mod a22 q_s43 (by decide) (by decide)
  have a24 : 3 ^ 31426862415086 % qVal = 16777871289280456 := pow_mul_mod a23 q_s44 (by decide) (by decide)
  have a25 : 3 ^ 66611234503918 % qVal = 14485202930949856 := pow_mul_mod a24 q_s45 (by decide) (by decide)
  have a26 : 3 ^ 136979978681582 % qVal = 15030032264222741 := pow_mul_mod a25 q_s46 (by decide) (by decide)
  have a27 : 3 ^ 418454955392238 % qVal = 7449689140561638 := pow_mul_mod a26 q_s48 (by decide) (by decide)
  exact a27

private theorem q_pow_79 : 3 ^ 217172824950402 % qVal = 11078233128817238 := by
  have a0 : 3 ^ 2 % qVal = 9 := q_s1
  have a1 : 3 ^ 130 % qVal = 15727580256974323 := pow_mul_mod a0 q_s7 (by decide) (by decide)
  have a2 : 3 ^ 642 % qVal = 2134313526853201 := pow_mul_mod a1 q_s9 (by decide) (by decide)
  have a3 : 3 ^ 1666 % qVal = 6800262396509217 := pow_mul_mod a2 q_s10 (by decide) (by decide)
  have a4 : 3 ^ 132738 % qVal = 14230720194853002 := pow_mul_mod a3 q_s17 (by decide) (by decide)
  have a5 : 3 ^ 394882 % qVal = 11576651092471388 := pow_mul_mod a4 q_s18 (by decide) (by decide)
  have a6 : 3 ^ 1443458 % qVal = 15540126296225102 := pow_mul_mod a5 q_s20 (by decide) (by decide)
  have a7 : 3 ^ 18220674 % qVal = 1003060904404374 := pow_mul_mod a6 q_s24 (by decide) (by decide)
  have a8 : 3 ^ 85329538 % qVal = 13208119045250225 := pow_mul_mod a7 q_s26 (by decide) (by decide)
  have a9 : 3 ^ 219547266 % qVal = 5420956451183496 := pow_mul_mod a8 q_s27 (by decide) (by decide)
  have a10 : 3 ^ 487982722 % qVal = 7589066367306534 := pow_mul_mod a9 q_s28 (by decide) (by decide)
  have a11 : 3 ^ 1024853634 % qVal = 10715758836635621 := pow_mul_mod a10 q_s29 (by decide) (by decide)
  have a12 : 3 ^ 2098595458 % qVal = 14936355633112468 := pow_mul_mod a11 q_s30 (by decide) (by decide)
  have a13 : 3 ^ 19278464642 % qVal = 3634581028682535 := pow_mul_mod a12 q_s34 (by decide) (by decide)
  have a14 : 3 ^ 569034278530 % qVal = 3028854040197301 := pow_mul_mod a13 q_s39 (by decide) (by decide)
  have a15 : 3 ^ 1668545906306 % qVal = 8179763164642346 := pow_mul_mod a14 q_s40 (by decide) (by decide)
  have a16 : 3 ^ 6066592417410 % qVal = 3969137494820718 := pow_mul_mod a15 q_s42 (by decide) (by decide)
  have a17 : 3 ^ 76435336595074 % qVal = 7327584108737729 := pow_mul_mod a16 q_s46 (by decide) (by decide)
  have a18 : 3 ^ 217172824950402 % qVal = 11078233128817238 := pow_mul_mod a17 q_s47 (by decide) (by decide)
  exact a18

private def isPrimeAuxF : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d = 0 then false
    else isPrimeAuxF fuel n (d + 1)

private theorem isPrimeAuxF_spec : ∀ fuel n d,
    isPrimeAuxF fuel n d = true → ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)
  | 0, _, _, h => by cases h
  | fuel + 1, n, d, h => by
    unfold isPrimeAuxF at h
    by_cases hgt : d * d > n
    · intro k hk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · by_cases hmod : n % d = 0
      · simp [hgt, hmod] at h
      · simp only [hgt, hmod, ↓reduceIte] at h
        intro k hk hsq
        by_cases hkd : k = d
        · subst hkd; exact fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact isPrimeAuxF_spec fuel n (d + 1) h k (by omega) hsq

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeAuxF 40 n 2

private theorem isPrimeB_prime {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms => ?_⟩
  exact isPrimeAuxF_spec 40 n 2 h.2 m hm (Nat.le_sqrt.mp hms)

private theorem dvd_mem_of_prime_prod_list {r : ℕ} (hr : r.Prime) :
    ∀ {xs : List ℕ}, xs.all isPrimeB = true → r ∣ xs.prod → r ∈ xs
  | [], _, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hr.two_le; omega)
  | x :: xs, hall, hdvd => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.prod_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hx : x.Prime := isPrimeB_prime hall.1
      have hrx : r = x := (Nat.prime_dvd_prime_iff_eq hr hx).mp h1
      exact hrx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem x (dvd_mem_of_prime_prod_list hr hall.2 h2)

private theorem prime_dvd_pSub1 {r : ℕ} (hr : r.Prime) (hd : r ∣ pVal - 1) :
    r ∈ pFactors := by
  have hdvd : r ∣ [2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 19, 31, 43, 47, 71, 73, 79].prod := by
    convert hd using 1
    decide
  have hmem := dvd_mem_of_prime_prod_list hr (by decide) hdvd
  have hsub : ∀ x ∈ [2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 19, 31, 43, 47, 71, 73, 79], x ∈ pFactors := by
    decide
  exact hsub r hmem

private theorem prime_dvd_qSub1 {r : ℕ} (hr : r.Prime) (hd : r ∣ qVal - 1) :
    r ∈ qFactors := by
  have hdvd : r ∣ [2, 3, 3, 3, 3, 3, 17, 23, 23, 23, 23, 29, 41, 79, 79].prod := by
    convert hd using 1
    decide
  have hmem := dvd_mem_of_prime_prod_list hr (by decide) hdvd
  have hsub : ∀ x ∈ [2, 3, 3, 3, 3, 3, 17, 23, 23, 23, 23, 29, 41, 79, 79], x ∈ qFactors := by
    decide
  exact hsub r hmem

private theorem pVal_prime : pVal.Prime := by
  have : NeZero pVal := ⟨by decide⟩
  refine lucas_primality pVal ((3 : ℕ) : ZMod pVal) ?_ ?_
  · rw [show pVal - 1 = 17156653171081600 from rfl]
    exact zmod_pow_eq_one_of_mod (m := pVal) (a := 3) (e := 17156653171081600) p_pow_full
  · intro r hr hd
    have hmem : r ∈ pFactors := prime_dvd_pSub1 hr hd
    simp only [pFactors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · rw [show r = 2 from h, show (pVal - 1) / 2 = 8578326585540800 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 8578326585540800) p_pow_2 (by decide) (by decide)
    · rw [show r = 5 from h, show (pVal - 1) / 5 = 3431330634216320 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 3431330634216320) p_pow_5 (by decide) (by decide)
    · rw [show r = 11 from h, show (pVal - 1) / 11 = 1559695742825600 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 1559695742825600) p_pow_11 (by decide) (by decide)
    · rw [show r = 19 from h, show (pVal - 1) / 19 = 902981745846400 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 902981745846400) p_pow_19 (by decide) (by decide)
    · rw [show r = 31 from h, show (pVal - 1) / 31 = 553440424873600 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 553440424873600) p_pow_31 (by decide) (by decide)
    · rw [show r = 43 from h, show (pVal - 1) / 43 = 398991934211200 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 398991934211200) p_pow_43 (by decide) (by decide)
    · rw [show r = 47 from h, show (pVal - 1) / 47 = 365035173852800 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 365035173852800) p_pow_47 (by decide) (by decide)
    · rw [show r = 71 from h, show (pVal - 1) / 71 = 241643002409600 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 241643002409600) p_pow_71 (by decide) (by decide)
    · rw [show r = 73 from h, show (pVal - 1) / 73 = 235022646179200 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 235022646179200) p_pow_73 (by decide) (by decide)
    · rw [show r = 79 from h, show (pVal - 1) / 79 = 217172824950400 from rfl]; exact zmod_pow_ne_one_of_mod (m := pVal) (a := 3) (e := 217172824950400) p_pow_79 (by decide) (by decide)

private theorem qVal_prime : qVal.Prime := by
  have : NeZero qVal := ⟨by decide⟩
  refine lucas_primality qVal ((3 : ℕ) : ZMod qVal) ?_ ?_
  · rw [show qVal - 1 = 17156653171081758 from rfl]
    exact zmod_pow_eq_one_of_mod (m := qVal) (a := 3) (e := 17156653171081758) q_pow_full
  · intro r hr hd
    have hmem : r ∈ qFactors := prime_dvd_qSub1 hr hd
    simp only [qFactors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h
    · rw [show r = 2 from h, show (qVal - 1) / 2 = 8578326585540879 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 8578326585540879) q_pow_2 (by decide) (by decide)
    · rw [show r = 3 from h, show (qVal - 1) / 3 = 5718884390360586 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 5718884390360586) q_pow_3 (by decide) (by decide)
    · rw [show r = 17 from h, show (qVal - 1) / 17 = 1009214892416574 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 1009214892416574) q_pow_17 (by decide) (by decide)
    · rw [show r = 23 from h, show (qVal - 1) / 23 = 745941442220946 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 745941442220946) q_pow_23 (by decide) (by decide)
    · rw [show r = 29 from h, show (qVal - 1) / 29 = 591608730037302 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 591608730037302) q_pow_29 (by decide) (by decide)
    · rw [show r = 41 from h, show (qVal - 1) / 41 = 418454955392238 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 418454955392238) q_pow_41 (by decide) (by decide)
    · rw [show r = 79 from h, show (qVal - 1) / 79 = 217172824950402 from rfl]; exact zmod_pow_ne_one_of_mod (m := qVal) (a := 3) (e := 217172824950402) q_pow_79 (by decide) (by decide)

private theorem gpf_pVal : OMA.S_oeis_a105403.gpf (pVal - 1) = 79 := by
  have hne : pVal - 1 ≠ 0 := by decide
  have h79p : (79 : ℕ).Prime := isPrimeB_prime (by decide)
  have h79d : 79 ∣ pVal - 1 := by decide
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hmem : r ∈ pFactors := prime_dvd_pSub1 hrp hrd
    have hle : pFactors.all (fun x => decide (x ≤ 79)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hle r hmem)
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨h79p, h79d, hne⟩)

private theorem gpf_qVal : OMA.S_oeis_a105403.gpf (qVal - 1) = 79 := by
  have hne : qVal - 1 ≠ 0 := by decide
  have h79p : (79 : ℕ).Prime := isPrimeB_prime (by decide)
  have h79d : 79 ∣ qVal - 1 := by decide
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hmem : r ∈ qFactors := prime_dvd_qSub1 hrp hrd
    have hle : qFactors.all (fun x => decide (x ≤ 79)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hle r hmem)
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨h79p, h79d, hne⟩)

private def oddWits : List ℕ := [
  157, 3, 53, 91583, 3, 7, 5, 3, 13, 45131, 3, 5, 7,
  3, 31, 11, 3, 1361, 17, 3, 23, 5, 3, 463, 8503283, 3,
  5, 19, 3, 37, 3294541, 3, 23993, 7, 3, 17, 5, 3, 79,
  121763, 3, 5, 103, 3, 59, 31, 3, 7, 11, 3, 22433, 5,
  3, 337, 7, 3, 5, 41, 3, 11, 13, 3, 101, 29, 3,
  19, 5, 3, 7, 17, 3, 5, 2129, 3, 67, 7, 3, 3023
]

private def checkWits : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, off => decide (1 < d ∧ d < pVal + off ∧ (pVal + off) % d = 0) && checkWits ds (off + 2)

private theorem checkWits_spec : ∀ (ds : List ℕ) (off : ℕ), checkWits ds off = true →
    ∀ k < ds.length, ¬ (pVal + off + 2 * k).Prime
  | [], _, _, k, hk => by simp at hk
  | d :: ds, off, h, k, hk => by
    simp only [checkWits, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.1.2.2) with h1 | h2 <;> omega
    | succ k' =>
      have hk' : k' < ds.length := by simp at hk; omega
      have hsub := checkWits_spec ds (off + 2) h.2 k' hk'
      convert hsub using 2
      omega

private theorem between_not_prime {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 158) :
    ¬ (pVal + i).Prime := by
  by_cases hpar : i % 2 = 1
  · intro hp
    have hd : 2 ∣ pVal + i := by
      have hpmod : pVal % 2 = 1 := by decide
      omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2
    · omega
    · have : 2 < pVal := by decide
      omega
  · have hok : checkWits oddWits 2 = true := by decide
    have hlen : oddWits.length = 78 := rfl
    have hk : i / 2 - 1 < oddWits.length := by omega
    have hsub := checkWits_spec oddWits 2 hok (i / 2 - 1) hk
    convert hsub using 2
    omega

private theorem count_add_comp : ∀ i, i ≤ 157 →
    Nat.count Nat.Prime (pVal + 1 + i) = Nat.count Nat.Prime (pVal + 1)
  | 0, _ => by simp
  | i + 1, hi => by
    have hnp : ¬ (pVal + (i + 1)).Prime := between_not_prime (by omega) (by omega)
    have hstep : pVal + 1 + (i + 1) = (pVal + 1 + i) + 1 := by omega
    rw [hstep, Nat.count_succ]
    have hnp' : ¬ (pVal + 1 + i).Prime := by convert hnp using 2; omega
    simp only [hnp', ↓reduceIte, Nat.add_zero]
    exact count_add_comp i (by omega)

private theorem count_qVal : Nat.count Nat.Prime qVal = Nat.count Nat.Prime pVal + 1 := by
  have hq : qVal = pVal + 1 + 157 := by decide
  rw [hq, count_add_comp 157 (le_refl _), Nat.count_succ]
  simp only [pVal_prime, ↓reduceIte]

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

private theorem isSorted_pairwise : ∀ {l : List ℕ}, isSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := isSorted_pairwise h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, htail⟩
    rcases List.mem_cons.mp hc with rfl | hcre
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 c hcre)

private def psC0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173
]
private def psC1 : List ℕ := [
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409
]
private def psC2 : List ℕ := [
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
  607, 613, 617, 619, 631, 641, 643, 647, 653, 659
]
private def psC3 : List ℕ := [
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941
]
private def psC4 : List ℕ := [
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
  1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223
]
private def psC5 : List ℕ := [
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
  1321, 1327
]

private theorem psC0_ok :
    psC0.Pairwise (· < ·) ∧ psC0.all (fun x => decide (0 ≤ x ∧ x < 174) && isPrimeB x) = true ∧ psC0.length = 40 :=
  ⟨isSorted_pairwise (by decide), by decide, rfl⟩
private theorem psC1_ok :
    psC1.Pairwise (· < ·) ∧ psC1.all (fun x => decide (174 ≤ x ∧ x < 410) && isPrimeB x) = true ∧ psC1.length = 40 :=
  ⟨isSorted_pairwise (by decide), by decide, rfl⟩
private theorem psC2_ok :
    psC2.Pairwise (· < ·) ∧ psC2.all (fun x => decide (410 ≤ x ∧ x < 660) && isPrimeB x) = true ∧ psC2.length = 40 :=
  ⟨isSorted_pairwise (by decide), by decide, rfl⟩
private theorem psC3_ok :
    psC3.Pairwise (· < ·) ∧ psC3.all (fun x => decide (660 ≤ x ∧ x < 942) && isPrimeB x) = true ∧ psC3.length = 40 :=
  ⟨isSorted_pairwise (by decide), by decide, rfl⟩
private theorem psC4_ok :
    psC4.Pairwise (· < ·) ∧ psC4.all (fun x => decide (942 ≤ x ∧ x < 1224) && isPrimeB x) = true ∧ psC4.length = 40 :=
  ⟨isSorted_pairwise (by decide), by decide, rfl⟩
private theorem psC5_ok :
    psC5.Pairwise (· < ·) ∧ psC5.all (fun x => decide (1224 ≤ x ∧ x < 1328) && isPrimeB x) = true ∧ psC5.length = 17 :=
  ⟨isSorted_pairwise (by decide), by decide, rfl⟩

private theorem count_pVal_ge : 217 ≤ Nat.count Nat.Prime pVal := by
  have hS0 : psC0.toFinset ⊆ (Finset.Ico 0 174).filter Nat.Prime := by
    intro x hx
    have hx' := List.all_eq_true.mp psC0_ok.2.1 x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx'.1, isPrimeB_prime hx'.2⟩
  have hC0 : 40 ≤ ((Finset.Ico 0 174).filter Nat.Prime).card := by
    calc 40 = psC0.length := psC0_ok.2.2.symm
      _ = psC0.toFinset.card := (List.toFinset_card_of_nodup (psC0_ok.1.imp ne_of_lt)).symm
      _ ≤ _ := Finset.card_le_card hS0
  have hS1 : psC1.toFinset ⊆ (Finset.Ico 174 410).filter Nat.Prime := by
    intro x hx
    have hx' := List.all_eq_true.mp psC1_ok.2.1 x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx'.1, isPrimeB_prime hx'.2⟩
  have hC1 : 40 ≤ ((Finset.Ico 174 410).filter Nat.Prime).card := by
    calc 40 = psC1.length := psC1_ok.2.2.symm
      _ = psC1.toFinset.card := (List.toFinset_card_of_nodup (psC1_ok.1.imp ne_of_lt)).symm
      _ ≤ _ := Finset.card_le_card hS1
  have hS2 : psC2.toFinset ⊆ (Finset.Ico 410 660).filter Nat.Prime := by
    intro x hx
    have hx' := List.all_eq_true.mp psC2_ok.2.1 x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx'.1, isPrimeB_prime hx'.2⟩
  have hC2 : 40 ≤ ((Finset.Ico 410 660).filter Nat.Prime).card := by
    calc 40 = psC2.length := psC2_ok.2.2.symm
      _ = psC2.toFinset.card := (List.toFinset_card_of_nodup (psC2_ok.1.imp ne_of_lt)).symm
      _ ≤ _ := Finset.card_le_card hS2
  have hS3 : psC3.toFinset ⊆ (Finset.Ico 660 942).filter Nat.Prime := by
    intro x hx
    have hx' := List.all_eq_true.mp psC3_ok.2.1 x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx'.1, isPrimeB_prime hx'.2⟩
  have hC3 : 40 ≤ ((Finset.Ico 660 942).filter Nat.Prime).card := by
    calc 40 = psC3.length := psC3_ok.2.2.symm
      _ = psC3.toFinset.card := (List.toFinset_card_of_nodup (psC3_ok.1.imp ne_of_lt)).symm
      _ ≤ _ := Finset.card_le_card hS3
  have hS4 : psC4.toFinset ⊆ (Finset.Ico 942 1224).filter Nat.Prime := by
    intro x hx
    have hx' := List.all_eq_true.mp psC4_ok.2.1 x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx'.1, isPrimeB_prime hx'.2⟩
  have hC4 : 40 ≤ ((Finset.Ico 942 1224).filter Nat.Prime).card := by
    calc 40 = psC4.length := psC4_ok.2.2.symm
      _ = psC4.toFinset.card := (List.toFinset_card_of_nodup (psC4_ok.1.imp ne_of_lt)).symm
      _ ≤ _ := Finset.card_le_card hS4
  have hS5 : psC5.toFinset ⊆ (Finset.Ico 1224 1328).filter Nat.Prime := by
    intro x hx
    have hx' := List.all_eq_true.mp psC5_ok.2.1 x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx'.1, isPrimeB_prime hx'.2⟩
  have hC5 : 17 ≤ ((Finset.Ico 1224 1328).filter Nat.Prime).card := by
    calc 17 = psC5.length := psC5_ok.2.2.symm
      _ = psC5.toFinset.card := (List.toFinset_card_of_nodup (psC5_ok.1.imp ne_of_lt)).symm
      _ ≤ _ := Finset.card_le_card hS5
  have hmerge : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ((Finset.Ico a b).filter Nat.Prime).card + ((Finset.Ico b c).filter Nat.Prime).card =
      ((Finset.Ico a c).filter Nat.Prime).card := by
    intro a b c hab hbc
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico hab hbc]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
    omega
  have hM01 := hmerge 0 174 410 (by decide) (by decide)
  have hM02 := hmerge 0 410 660 (by decide) (by decide)
  have hM03 := hmerge 0 660 942 (by decide) (by decide)
  have hM04 := hmerge 0 942 1224 (by decide) (by decide)
  have hM05 := hmerge 0 1224 1328 (by decide) (by decide)
  have hEnd : ((Finset.Ico 0 1328).filter Nat.Prime).card ≤ Nat.count Nat.Prime pVal := by
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card; intro x hx; have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hx'.1).2 (by decide)), hx'.2⟩
  omega

private theorem disproof_of_consec {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcnt : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1)
    (hge : 217 ≤ Nat.count Nat.Prime p)
    (hgpf : OMA.S_oeis_a105403.gpf (p - 1) = OMA.S_oeis_a105403.gpf (q - 1)) :
    ¬ (type_of% @OMA.S_oeis_a105403.main) := by
  intro hmain
  have h1 : OMA.S_oeis_a105403.prime (Nat.count Nat.Prime p + 1) = p := by
    unfold OMA.S_oeis_a105403.prime; rw [Nat.add_sub_cancel]; exact Nat.nth_count hp
  have h2 : OMA.S_oeis_a105403.prime (Nat.count Nat.Prime p + 1 + 1) = q := by
    unfold OMA.S_oeis_a105403.prime; rw [Nat.add_sub_cancel, ← hcnt]; exact Nat.nth_count hq
  have hmem : Nat.count Nat.Prime p + 1 ∈ {n : ℕ | 1 ≤ n ∧
      OMA.S_oeis_a105403.gpf (OMA.S_oeis_a105403.prime n - 1) =
      OMA.S_oeis_a105403.gpf (OMA.S_oeis_a105403.prime (n + 1) - 1)} := by
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [h1, h2, hgpf]
  have hmem2 : Nat.count Nat.Prime p + 1 ∈ ({2, 30, 53, 217} : Set ℕ) := by
    rw [← hmain]; exact hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem2
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105403.main) :=
  disproof_of_consec pVal_prime qVal_prime count_qVal count_pVal_ge (gpf_pVal.trans gpf_qVal.symm)
