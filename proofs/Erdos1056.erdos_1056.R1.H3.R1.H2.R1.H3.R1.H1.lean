import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H3.R1.H1: the case k = 15 of Erdos problem 1056.
-- The prime p = 34614961 and sixteen boundaries; each of the fifteen interval products is 1 mod p.

/-!
The boundaries are q + 1 for sixteen values q with the same q! modulo p = 34614961 (the smallest such
prime, OEIS A060427). The fifteen intervals hold 34348895 numbers in all. The kernel multiplies them
modulo p: `leaf a` is the product of the 64 numbers from `a` on (sixteen at a time, in pairs
(a + i)(a + 15 - i) = a (a + 15) + i (15 - i)), `T d a` joins `2 ^ d` leaves by halving, and `G a n`
takes the last `n < 64` numbers of an interval one at a time. Each is proved congruent to the
`Finset.Ico` product once; the 170 evaluations are `decide +kernel` checks.
-/

namespace E1056K15


/-- `acc` times eight factors `t + i * (15 - i)`; with `t = a * (a + 15)` these are the sixteen numbers `a, ..., a + 15` in pairs -/
def blk (acc t : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul acc t) (Nat.add t 14)) (Nat.add t 26))
    (Nat.add t 36)) (Nat.add t 44)) (Nat.add t 50)) (Nat.add t 54)) (Nat.add t 56)

def q (a : ℕ) : ℕ := Nat.mul a (Nat.add a 15)

/-- the product of the 64 numbers `a, ..., a + 63` modulo p -/
def leaf (a : ℕ) : ℕ :=
  Nat.mod (blk (blk (blk (blk 1 (q a)) (q (Nat.add a 16))) (q (Nat.add a 32))) (q (Nat.add a 48))) 34614961

/-- the product of the `64 * 2 ^ d` numbers from `a` on, modulo p, by halving -/
def T : ℕ → ℕ → ℕ
  | 0, a => leaf a
  | d + 1, a => Nat.mod (Nat.mul (T d a) (T d (Nat.add a (Nat.shiftLeft 64 d)))) 34614961

/-- the product of the `n` numbers from `a` on, modulo p -/
def G (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.mod (Nat.mul (G a n) (Nat.add a n)) 34614961


def c0 : PLift (T 11 45567 = 9281342) := ⟨by decide +kernel⟩
def c1 : PLift (T 10 176639 = 31255309) := ⟨by decide +kernel⟩
def c2 : PLift (T 9 242175 = 3278487) := ⟨by decide +kernel⟩
def c3 : PLift (T 8 274943 = 10683616) := ⟨by decide +kernel⟩
def c4 : PLift (T 0 291327 = 26471992) := ⟨by decide +kernel⟩
def c5 : PLift (G 291391 54 = 15675965) := ⟨by decide +kernel⟩
def c6 : PLift (T 13 291445 = 16639283) := ⟨by decide +kernel⟩
def c7 : PLift (T 12 815733 = 32752801) := ⟨by decide +kernel⟩
def c8 : PLift (T 9 1077877 = 7292752) := ⟨by decide +kernel⟩
def c9 : PLift (T 7 1110645 = 2580691) := ⟨by decide +kernel⟩
def c10 : PLift (T 3 1118837 = 33155698) := ⟨by decide +kernel⟩
def c11 : PLift (T 2 1119349 = 6931340) := ⟨by decide +kernel⟩
def c12 : PLift (G 1119605 40 = 27941360) := ⟨by decide +kernel⟩
def c13 : PLift (T 13 1119645 = 31094172) := ⟨by decide +kernel⟩
def c14 : PLift (T 13 1643933 = 14347183) := ⟨by decide +kernel⟩
def c15 : PLift (T 13 2168221 = 8351755) := ⟨by decide +kernel⟩
def c16 : PLift (T 13 2692509 = 11924330) := ⟨by decide +kernel⟩
def c17 : PLift (T 11 3216797 = 30580535) := ⟨by decide +kernel⟩
def c18 : PLift (T 10 3347869 = 2788532) := ⟨by decide +kernel⟩
def c19 : PLift (T 8 3413405 = 11661444) := ⟨by decide +kernel⟩
def c20 : PLift (T 7 3429789 = 30917143) := ⟨by decide +kernel⟩
def c21 : PLift (T 3 3437981 = 29071330) := ⟨by decide +kernel⟩
def c22 : PLift (T 2 3438493 = 31922955) := ⟨by decide +kernel⟩
def c23 : PLift (T 1 3438749 = 1033431) := ⟨by decide +kernel⟩
def c24 : PLift (T 0 3438877 = 1646883) := ⟨by decide +kernel⟩
def c25 : PLift (G 3438941 59 = 18010646) := ⟨by decide +kernel⟩
def c26 : PLift (T 11 3439000 = 8155556) := ⟨by decide +kernel⟩
def c27 : PLift (T 9 3570072 = 6384058) := ⟨by decide +kernel⟩
def c28 : PLift (T 7 3602840 = 28482136) := ⟨by decide +kernel⟩
def c29 : PLift (T 5 3611032 = 28353280) := ⟨by decide +kernel⟩
def c30 : PLift (T 4 3613080 = 8574968) := ⟨by decide +kernel⟩
def c31 : PLift (T 3 3614104 = 24312420) := ⟨by decide +kernel⟩
def c32 : PLift (G 3614616 45 = 10035052) := ⟨by decide +kernel⟩
def c33 : PLift (T 13 3614661 = 20029540) := ⟨by decide +kernel⟩
def c34 : PLift (T 12 4138949 = 17109543) := ⟨by decide +kernel⟩
def c35 : PLift (T 9 4401093 = 29083665) := ⟨by decide +kernel⟩
def c36 : PLift (T 7 4433861 = 9001116) := ⟨by decide +kernel⟩
def c37 : PLift (T 6 4442053 = 21733074) := ⟨by decide +kernel⟩
def c38 : PLift (T 5 4446149 = 18933897) := ⟨by decide +kernel⟩
def c39 : PLift (T 3 4448197 = 15448411) := ⟨by decide +kernel⟩
def c40 : PLift (T 1 4448709 = 12261247) := ⟨by decide +kernel⟩
def c41 : PLift (G 4448837 13 = 9349075) := ⟨by decide +kernel⟩
def c42 : PLift (T 13 4448850 = 18438747) := ⟨by decide +kernel⟩
def c43 : PLift (T 13 4973138 = 3171181) := ⟨by decide +kernel⟩
def c44 : PLift (T 12 5497426 = 25561062) := ⟨by decide +kernel⟩
def c45 : PLift (T 6 5759570 = 15113962) := ⟨by decide +kernel⟩
def c46 : PLift (T 5 5763666 = 12757689) := ⟨by decide +kernel⟩
def c47 : PLift (T 4 5765714 = 12899534) := ⟨by decide +kernel⟩
def c48 : PLift (T 2 5766738 = 34369549) := ⟨by decide +kernel⟩
def c49 : PLift (T 0 5766994 = 17319190) := ⟨by decide +kernel⟩
def c50 : PLift (G 5767058 46 = 8541127) := ⟨by decide +kernel⟩
def c51 : PLift (T 13 5767104 = 22695554) := ⟨by decide +kernel⟩
def c52 : PLift (T 13 6291392 = 28429517) := ⟨by decide +kernel⟩
def c53 : PLift (T 13 6815680 = 25444284) := ⟨by decide +kernel⟩
def c54 : PLift (T 13 7339968 = 27414120) := ⟨by decide +kernel⟩
def c55 : PLift (T 13 7864256 = 3729194) := ⟨by decide +kernel⟩
def c56 : PLift (T 13 8388544 = 7413348) := ⟨by decide +kernel⟩
def c57 : PLift (T 13 8912832 = 15554628) := ⟨by decide +kernel⟩
def c58 : PLift (T 13 9437120 = 18541084) := ⟨by decide +kernel⟩
def c59 : PLift (T 13 9961408 = 33298234) := ⟨by decide +kernel⟩
def c60 : PLift (T 13 10485696 = 25892919) := ⟨by decide +kernel⟩
def c61 : PLift (T 11 11009984 = 24221757) := ⟨by decide +kernel⟩
def c62 : PLift (T 10 11141056 = 31486227) := ⟨by decide +kernel⟩
def c63 : PLift (T 9 11206592 = 5407813) := ⟨by decide +kernel⟩
def c64 : PLift (T 5 11239360 = 15810887) := ⟨by decide +kernel⟩
def c65 : PLift (T 3 11241408 = 24910641) := ⟨by decide +kernel⟩
def c66 : PLift (T 2 11241920 = 32046885) := ⟨by decide +kernel⟩
def c67 : PLift (T 1 11242176 = 34432363) := ⟨by decide +kernel⟩
def c68 : PLift (G 11242304 33 = 33786103) := ⟨by decide +kernel⟩
def c69 : PLift (T 12 11242337 = 21242910) := ⟨by decide +kernel⟩
def c70 : PLift (T 11 11504481 = 1716247) := ⟨by decide +kernel⟩
def c71 : PLift (T 9 11635553 = 2102514) := ⟨by decide +kernel⟩
def c72 : PLift (T 7 11668321 = 5921180) := ⟨by decide +kernel⟩
def c73 : PLift (T 6 11676513 = 27021932) := ⟨by decide +kernel⟩
def c74 : PLift (T 5 11680609 = 8802180) := ⟨by decide +kernel⟩
def c75 : PLift (T 4 11682657 = 13680662) := ⟨by decide +kernel⟩
def c76 : PLift (T 3 11683681 = 26716312) := ⟨by decide +kernel⟩
def c77 : PLift (T 2 11684193 = 21554375) := ⟨by decide +kernel⟩
def c78 : PLift (T 0 11684449 = 22845795) := ⟨by decide +kernel⟩
def c79 : PLift (G 11684513 29 = 17087761) := ⟨by decide +kernel⟩
def c80 : PLift (T 13 11684542 = 32022154) := ⟨by decide +kernel⟩
def c81 : PLift (T 13 12208830 = 2908825) := ⟨by decide +kernel⟩
def c82 : PLift (T 10 12733118 = 8409086) := ⟨by decide +kernel⟩
def c83 : PLift (T 5 12798654 = 19417884) := ⟨by decide +kernel⟩
def c84 : PLift (T 0 12800702 = 16741182) := ⟨by decide +kernel⟩
def c85 : PLift (G 12800766 26 = 32327650) := ⟨by decide +kernel⟩
def c86 : PLift (T 13 12800792 = 2108406) := ⟨by decide +kernel⟩
def c87 : PLift (T 13 13325080 = 7286172) := ⟨by decide +kernel⟩
def c88 : PLift (T 13 13849368 = 12521834) := ⟨by decide +kernel⟩
def c89 : PLift (T 13 14373656 = 27408898) := ⟨by decide +kernel⟩
def c90 : PLift (T 13 14897944 = 8535961) := ⟨by decide +kernel⟩
def c91 : PLift (T 13 15422232 = 28908310) := ⟨by decide +kernel⟩
def c92 : PLift (T 13 15946520 = 21959489) := ⟨by decide +kernel⟩
def c93 : PLift (T 13 16470808 = 454022) := ⟨by decide +kernel⟩
def c94 : PLift (T 13 16995096 = 24892649) := ⟨by decide +kernel⟩
def c95 : PLift (T 13 17519384 = 8410309) := ⟨by decide +kernel⟩
def c96 : PLift (T 13 18043672 = 17872337) := ⟨by decide +kernel⟩
def c97 : PLift (T 11 18567960 = 15500923) := ⟨by decide +kernel⟩
def c98 : PLift (T 10 18699032 = 27439107) := ⟨by decide +kernel⟩
def c99 : PLift (T 8 18764568 = 21201406) := ⟨by decide +kernel⟩
def c100 : PLift (T 5 18780952 = 33433954) := ⟨by decide +kernel⟩
def c101 : PLift (T 4 18783000 = 13316184) := ⟨by decide +kernel⟩
def c102 : PLift (T 3 18784024 = 4217148) := ⟨by decide +kernel⟩
def c103 : PLift (T 2 18784536 = 18036195) := ⟨by decide +kernel⟩
def c104 : PLift (G 18784792 19 = 16704661) := ⟨by decide +kernel⟩
def c105 : PLift (T 13 18784811 = 18999375) := ⟨by decide +kernel⟩
def c106 : PLift (T 13 19309099 = 31131093) := ⟨by decide +kernel⟩
def c107 : PLift (T 9 19833387 = 7643265) := ⟨by decide +kernel⟩
def c108 : PLift (T 8 19866155 = 27855716) := ⟨by decide +kernel⟩
def c109 : PLift (T 7 19882539 = 17661951) := ⟨by decide +kernel⟩
def c110 : PLift (T 6 19890731 = 10521071) := ⟨by decide +kernel⟩
def c111 : PLift (T 5 19894827 = 8278183) := ⟨by decide +kernel⟩
def c112 : PLift (T 3 19896875 = 7654331) := ⟨by decide +kernel⟩
def c113 : PLift (G 19897387 25 = 3785589) := ⟨by decide +kernel⟩
def c114 : PLift (T 10 19897412 = 6940166) := ⟨by decide +kernel⟩
def c115 : PLift (T 6 19962948 = 6180232) := ⟨by decide +kernel⟩
def c116 : PLift (T 5 19967044 = 7601799) := ⟨by decide +kernel⟩
def c117 : PLift (T 2 19969092 = 13220123) := ⟨by decide +kernel⟩
def c118 : PLift (T 1 19969348 = 24625195) := ⟨by decide +kernel⟩
def c119 : PLift (T 0 19969476 = 5452515) := ⟨by decide +kernel⟩
def c120 : PLift (G 19969540 12 = 24193751) := ⟨by decide +kernel⟩
def c121 : PLift (T 13 19969552 = 21214113) := ⟨by decide +kernel⟩
def c122 : PLift (T 13 20493840 = 26738755) := ⟨by decide +kernel⟩
def c123 : PLift (T 13 21018128 = 4908563) := ⟨by decide +kernel⟩
def c124 : PLift (T 13 21542416 = 22060407) := ⟨by decide +kernel⟩
def c125 : PLift (T 13 22066704 = 12221097) := ⟨by decide +kernel⟩
def c126 : PLift (T 13 22590992 = 15287927) := ⟨by decide +kernel⟩
def c127 : PLift (T 13 23115280 = 11489448) := ⟨by decide +kernel⟩
def c128 : PLift (T 10 23639568 = 23305988) := ⟨by decide +kernel⟩
def c129 : PLift (T 9 23705104 = 17128611) := ⟨by decide +kernel⟩
def c130 : PLift (T 8 23737872 = 20518461) := ⟨by decide +kernel⟩
def c131 : PLift (T 7 23754256 = 32273576) := ⟨by decide +kernel⟩
def c132 : PLift (T 1 23762448 = 13886820) := ⟨by decide +kernel⟩
def c133 : PLift (T 0 23762576 = 23525372) := ⟨by decide +kernel⟩
def c134 : PLift (G 23762640 29 = 27590554) := ⟨by decide +kernel⟩
def c135 : PLift (T 13 23762669 = 21085309) := ⟨by decide +kernel⟩
def c136 : PLift (T 13 24286957 = 9326841) := ⟨by decide +kernel⟩
def c137 : PLift (T 13 24811245 = 32607516) := ⟨by decide +kernel⟩
def c138 : PLift (T 13 25335533 = 5359527) := ⟨by decide +kernel⟩
def c139 : PLift (T 13 25859821 = 7850350) := ⟨by decide +kernel⟩
def c140 : PLift (T 13 26384109 = 23541934) := ⟨by decide +kernel⟩
def c141 : PLift (T 13 26908397 = 27826421) := ⟨by decide +kernel⟩
def c142 : PLift (T 13 27432685 = 19450773) := ⟨by decide +kernel⟩
def c143 : PLift (T 13 27956973 = 31142256) := ⟨by decide +kernel⟩
def c144 : PLift (T 13 28481261 = 32160994) := ⟨by decide +kernel⟩
def c145 : PLift (T 13 29005549 = 22169062) := ⟨by decide +kernel⟩
def c146 : PLift (T 13 29529837 = 25374719) := ⟨by decide +kernel⟩
def c147 : PLift (T 13 30054125 = 3902400) := ⟨by decide +kernel⟩
def c148 : PLift (T 13 30578413 = 29435618) := ⟨by decide +kernel⟩
def c149 : PLift (T 13 31102701 = 25151685) := ⟨by decide +kernel⟩
def c150 : PLift (T 13 31626989 = 28524046) := ⟨by decide +kernel⟩
def c151 : PLift (T 13 32151277 = 15389820) := ⟨by decide +kernel⟩
def c152 : PLift (T 13 32675565 = 25703114) := ⟨by decide +kernel⟩
def c153 : PLift (T 12 33199853 = 34480884) := ⟨by decide +kernel⟩
def c154 : PLift (T 9 33461997 = 13665049) := ⟨by decide +kernel⟩
def c155 : PLift (T 7 33494765 = 32382826) := ⟨by decide +kernel⟩
def c156 : PLift (T 5 33502957 = 19871048) := ⟨by decide +kernel⟩
def c157 : PLift (T 3 33505005 = 6723995) := ⟨by decide +kernel⟩
def c158 : PLift (T 2 33505517 = 8262160) := ⟨by decide +kernel⟩
def c159 : PLift (G 33505773 22 = 17681098) := ⟨by decide +kernel⟩
def c160 : PLift (T 13 33505795 = 33032877) := ⟨by decide +kernel⟩
def c161 : PLift (T 12 34030083 = 12428165) := ⟨by decide +kernel⟩
def c162 : PLift (T 10 34292227 = 2643584) := ⟨by decide +kernel⟩
def c163 : PLift (T 9 34357763 = 33916819) := ⟨by decide +kernel⟩
def c164 : PLift (T 5 34390531 = 32155103) := ⟨by decide +kernel⟩
def c165 : PLift (T 4 34392579 = 15200213) := ⟨by decide +kernel⟩
def c166 : PLift (T 3 34393603 = 5584304) := ⟨by decide +kernel⟩
def c167 : PLift (T 2 34394115 = 10481097) := ⟨by decide +kernel⟩
def c168 : PLift (T 0 34394371 = 21103493) := ⟨by decide +kernel⟩
def c169 : PLift (G 34394435 27 = 29276779) := ⟨by decide +kernel⟩

theorem blk_eq (acc t : ℕ) : blk acc t =
    acc * (t * (t + 14) * (t + 26) * (t + 36) * (t + 44) * (t + 50) * (t + 54) * (t + 56)) := by
  simp only [blk, Nat.mul_eq, Nat.add_eq]
  ring

theorem prod16 (a : ℕ) : ∏ n ∈ Finset.Ico a (a + 16), n =
    q a * (q a + 14) * (q a + 26) * (q a + 36) * (q a + 44) * (q a + 50) * (q a + 54) * (q a + 56) := by
  rw [Finset.prod_Ico_eq_prod_range]
  have e : a + 16 - a = 16 := by omega
  rw [e]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, q, Nat.mul_eq, Nat.add_eq]
  ring

theorem blk_q (acc a : ℕ) : blk acc (q a) = acc * ∏ n ∈ Finset.Ico a (a + 16), n := by
  rw [blk_eq, prod16]

theorem leaf_eq (a : ℕ) : leaf a = (∏ n ∈ Finset.Ico a (a + 64), n) % 34614961 := by
  have h1 := Finset.prod_Ico_consecutive (fun n : ℕ => n) (show a ≤ a + 16 by omega)
    (show a + 16 ≤ a + 32 by omega)
  have h2 := Finset.prod_Ico_consecutive (fun n : ℕ => n) (show a ≤ a + 32 by omega)
    (show a + 32 ≤ a + 48 by omega)
  have h3 := Finset.prod_Ico_consecutive (fun n : ℕ => n) (show a ≤ a + 48 by omega)
    (show a + 48 ≤ a + 64 by omega)
  have e1 : a + 16 + 16 = a + 32 := by omega
  have e2 : a + 32 + 16 = a + 48 := by omega
  have e3 : a + 48 + 16 = a + 64 := by omega
  have k1 := blk_q 1 a
  have k2 := blk_q (blk 1 (q a)) (a + 16)
  have k3 := blk_q (blk (blk 1 (q a)) (q (a + 16))) (a + 32)
  have k4 := blk_q (blk (blk (blk 1 (q a)) (q (a + 16))) (q (a + 32))) (a + 48)
  rw [e1] at k2
  rw [e2] at k3
  rw [e3] at k4
  show (blk (blk (blk (blk 1 (q a)) (q (a + 16))) (q (a + 32))) (q (a + 48))) % 34614961 = _
  rw [k4, k3, k2, k1, ← h3, ← h2, ← h1, one_mul]

/-- `Seg a b r`: the numbers from `a` up to `b - 1` have product `r` modulo p -/
def Seg (a b r : ℕ) : Prop := a ≤ b ∧ (∏ n ∈ Finset.Ico a b, n) ≡ r [MOD 34614961]

theorem Seg.comp {a b c r s : ℕ} (h1 : Seg a b r) (h2 : Seg b c s) : Seg a c (r * s % 34614961) := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← Finset.prod_Ico_consecutive (fun n : ℕ => n) h1.1 h2.1]
  exact (Nat.ModEq.mul h1.2 h2.2).trans (Nat.mod_modEq _ _).symm

theorem T_seg : ∀ (d a : ℕ), Seg a (a + 64 * 2 ^ d) (T d a)
  | 0, a => by
    refine ⟨by omega, ?_⟩
    show _ ≡ leaf a [MOD 34614961]
    rw [leaf_eq]
    exact (Nat.mod_modEq _ _).symm
  | d + 1, a => by
    have h1 := T_seg d a
    have h2 := T_seg d (a + 64 * 2 ^ d)
    have e : a + 64 * 2 ^ d + 64 * 2 ^ d = a + 64 * 2 ^ (d + 1) := by
      rw [pow_succ]
      omega
    rw [e] at h2
    have h3 := h1.comp h2
    have e2 : T (d + 1) a = T d a * T d (a + 64 * 2 ^ d) % 34614961 := by
      have e3 : Nat.shiftLeft 64 d = 64 * 2 ^ d := Nat.shiftLeft_eq 64 d
      show (T d a * T d (a + Nat.shiftLeft 64 d)) % 34614961 = _
      rw [e3]
    rw [e2]
    exact h3

theorem G_seg (a : ℕ) : ∀ n : ℕ, Seg a (a + n) (G a n)
  | 0 => by
    refine ⟨by omega, ?_⟩
    simp [G, Nat.ModEq]
  | n + 1 => by
    have h1 := G_seg a n
    refine ⟨by omega, ?_⟩
    have e : a + (n + 1) = a + n + 1 := by omega
    rw [e, Finset.prod_Ico_succ_top (by omega : a ≤ a + n)]
    show _ ≡ (G a n * (a + n)) % 34614961 [MOD 34614961]
    exact (Nat.ModEq.mul_right _ h1.2).trans (Nat.mod_modEq _ _).symm

theorem segT {d a b r : ℕ} (c : T d a = r) (hb : a + 64 * 2 ^ d = b) : Seg a b r := by
  rw [← c, ← hb]
  exact T_seg d a

theorem segG {a n b r : ℕ} (c : G a n = r) (hb : a + n = b) : Seg a b r := by
  rw [← c, ← hb]
  exact G_seg a n

theorem Seg.one {a b r : ℕ} (h : Seg a b r) (hr : r = 1) :
    (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD 34614961] := by
  rw [← hr]
  exact h.2


theorem s0 : Seg 45567 176639 9281342 := segT c0.down (by norm_num)
theorem s1 : Seg 176639 242175 31255309 := segT c1.down (by norm_num)
theorem s2 : Seg 242175 274943 3278487 := segT c2.down (by norm_num)
theorem s3 : Seg 274943 291327 10683616 := segT c3.down (by norm_num)
theorem s4 : Seg 291327 291391 26471992 := segT c4.down (by norm_num)
theorem s5 : Seg 291391 291445 15675965 := segG c5.down (by norm_num)
theorem I0 : (∏ n ∈ Finset.Ico 45567 291445, n) ≡ 1 [MOD 34614961] :=
  Seg.one (((((s0.comp s1).comp s2).comp s3).comp s4).comp s5) (by norm_num)

theorem s6 : Seg 291445 815733 16639283 := segT c6.down (by norm_num)
theorem s7 : Seg 815733 1077877 32752801 := segT c7.down (by norm_num)
theorem s8 : Seg 1077877 1110645 7292752 := segT c8.down (by norm_num)
theorem s9 : Seg 1110645 1118837 2580691 := segT c9.down (by norm_num)
theorem s10 : Seg 1118837 1119349 33155698 := segT c10.down (by norm_num)
theorem s11 : Seg 1119349 1119605 6931340 := segT c11.down (by norm_num)
theorem s12 : Seg 1119605 1119645 27941360 := segG c12.down (by norm_num)
theorem I1 : (∏ n ∈ Finset.Ico 291445 1119645, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((s6.comp s7).comp s8).comp s9).comp s10).comp s11).comp s12) (by norm_num)

theorem s13 : Seg 1119645 1643933 31094172 := segT c13.down (by norm_num)
theorem s14 : Seg 1643933 2168221 14347183 := segT c14.down (by norm_num)
theorem s15 : Seg 2168221 2692509 8351755 := segT c15.down (by norm_num)
theorem s16 : Seg 2692509 3216797 11924330 := segT c16.down (by norm_num)
theorem s17 : Seg 3216797 3347869 30580535 := segT c17.down (by norm_num)
theorem s18 : Seg 3347869 3413405 2788532 := segT c18.down (by norm_num)
theorem s19 : Seg 3413405 3429789 11661444 := segT c19.down (by norm_num)
theorem s20 : Seg 3429789 3437981 30917143 := segT c20.down (by norm_num)
theorem s21 : Seg 3437981 3438493 29071330 := segT c21.down (by norm_num)
theorem s22 : Seg 3438493 3438749 31922955 := segT c22.down (by norm_num)
theorem s23 : Seg 3438749 3438877 1033431 := segT c23.down (by norm_num)
theorem s24 : Seg 3438877 3438941 1646883 := segT c24.down (by norm_num)
theorem s25 : Seg 3438941 3439000 18010646 := segG c25.down (by norm_num)
theorem I2 : (∏ n ∈ Finset.Ico 1119645 3439000, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((((((s13.comp s14).comp s15).comp s16).comp s17).comp s18).comp s19).comp s20).comp s21).comp s22).comp s23).comp s24).comp s25) (by norm_num)

theorem s26 : Seg 3439000 3570072 8155556 := segT c26.down (by norm_num)
theorem s27 : Seg 3570072 3602840 6384058 := segT c27.down (by norm_num)
theorem s28 : Seg 3602840 3611032 28482136 := segT c28.down (by norm_num)
theorem s29 : Seg 3611032 3613080 28353280 := segT c29.down (by norm_num)
theorem s30 : Seg 3613080 3614104 8574968 := segT c30.down (by norm_num)
theorem s31 : Seg 3614104 3614616 24312420 := segT c31.down (by norm_num)
theorem s32 : Seg 3614616 3614661 10035052 := segG c32.down (by norm_num)
theorem I3 : (∏ n ∈ Finset.Ico 3439000 3614661, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((s26.comp s27).comp s28).comp s29).comp s30).comp s31).comp s32) (by norm_num)

theorem s33 : Seg 3614661 4138949 20029540 := segT c33.down (by norm_num)
theorem s34 : Seg 4138949 4401093 17109543 := segT c34.down (by norm_num)
theorem s35 : Seg 4401093 4433861 29083665 := segT c35.down (by norm_num)
theorem s36 : Seg 4433861 4442053 9001116 := segT c36.down (by norm_num)
theorem s37 : Seg 4442053 4446149 21733074 := segT c37.down (by norm_num)
theorem s38 : Seg 4446149 4448197 18933897 := segT c38.down (by norm_num)
theorem s39 : Seg 4448197 4448709 15448411 := segT c39.down (by norm_num)
theorem s40 : Seg 4448709 4448837 12261247 := segT c40.down (by norm_num)
theorem s41 : Seg 4448837 4448850 9349075 := segG c41.down (by norm_num)
theorem I4 : (∏ n ∈ Finset.Ico 3614661 4448850, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((s33.comp s34).comp s35).comp s36).comp s37).comp s38).comp s39).comp s40).comp s41) (by norm_num)

theorem s42 : Seg 4448850 4973138 18438747 := segT c42.down (by norm_num)
theorem s43 : Seg 4973138 5497426 3171181 := segT c43.down (by norm_num)
theorem s44 : Seg 5497426 5759570 25561062 := segT c44.down (by norm_num)
theorem s45 : Seg 5759570 5763666 15113962 := segT c45.down (by norm_num)
theorem s46 : Seg 5763666 5765714 12757689 := segT c46.down (by norm_num)
theorem s47 : Seg 5765714 5766738 12899534 := segT c47.down (by norm_num)
theorem s48 : Seg 5766738 5766994 34369549 := segT c48.down (by norm_num)
theorem s49 : Seg 5766994 5767058 17319190 := segT c49.down (by norm_num)
theorem s50 : Seg 5767058 5767104 8541127 := segG c50.down (by norm_num)
theorem I5 : (∏ n ∈ Finset.Ico 4448850 5767104, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((s42.comp s43).comp s44).comp s45).comp s46).comp s47).comp s48).comp s49).comp s50) (by norm_num)

theorem s51 : Seg 5767104 6291392 22695554 := segT c51.down (by norm_num)
theorem s52 : Seg 6291392 6815680 28429517 := segT c52.down (by norm_num)
theorem s53 : Seg 6815680 7339968 25444284 := segT c53.down (by norm_num)
theorem s54 : Seg 7339968 7864256 27414120 := segT c54.down (by norm_num)
theorem s55 : Seg 7864256 8388544 3729194 := segT c55.down (by norm_num)
theorem s56 : Seg 8388544 8912832 7413348 := segT c56.down (by norm_num)
theorem s57 : Seg 8912832 9437120 15554628 := segT c57.down (by norm_num)
theorem s58 : Seg 9437120 9961408 18541084 := segT c58.down (by norm_num)
theorem s59 : Seg 9961408 10485696 33298234 := segT c59.down (by norm_num)
theorem s60 : Seg 10485696 11009984 25892919 := segT c60.down (by norm_num)
theorem s61 : Seg 11009984 11141056 24221757 := segT c61.down (by norm_num)
theorem s62 : Seg 11141056 11206592 31486227 := segT c62.down (by norm_num)
theorem s63 : Seg 11206592 11239360 5407813 := segT c63.down (by norm_num)
theorem s64 : Seg 11239360 11241408 15810887 := segT c64.down (by norm_num)
theorem s65 : Seg 11241408 11241920 24910641 := segT c65.down (by norm_num)
theorem s66 : Seg 11241920 11242176 32046885 := segT c66.down (by norm_num)
theorem s67 : Seg 11242176 11242304 34432363 := segT c67.down (by norm_num)
theorem s68 : Seg 11242304 11242337 33786103 := segG c68.down (by norm_num)
theorem I6 : (∏ n ∈ Finset.Ico 5767104 11242337, n) ≡ 1 [MOD 34614961] :=
  Seg.one (((((((((((((((((s51.comp s52).comp s53).comp s54).comp s55).comp s56).comp s57).comp s58).comp s59).comp s60).comp s61).comp s62).comp s63).comp s64).comp s65).comp s66).comp s67).comp s68) (by norm_num)

theorem s69 : Seg 11242337 11504481 21242910 := segT c69.down (by norm_num)
theorem s70 : Seg 11504481 11635553 1716247 := segT c70.down (by norm_num)
theorem s71 : Seg 11635553 11668321 2102514 := segT c71.down (by norm_num)
theorem s72 : Seg 11668321 11676513 5921180 := segT c72.down (by norm_num)
theorem s73 : Seg 11676513 11680609 27021932 := segT c73.down (by norm_num)
theorem s74 : Seg 11680609 11682657 8802180 := segT c74.down (by norm_num)
theorem s75 : Seg 11682657 11683681 13680662 := segT c75.down (by norm_num)
theorem s76 : Seg 11683681 11684193 26716312 := segT c76.down (by norm_num)
theorem s77 : Seg 11684193 11684449 21554375 := segT c77.down (by norm_num)
theorem s78 : Seg 11684449 11684513 22845795 := segT c78.down (by norm_num)
theorem s79 : Seg 11684513 11684542 17087761 := segG c79.down (by norm_num)
theorem I7 : (∏ n ∈ Finset.Ico 11242337 11684542, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((((s69.comp s70).comp s71).comp s72).comp s73).comp s74).comp s75).comp s76).comp s77).comp s78).comp s79) (by norm_num)

theorem s80 : Seg 11684542 12208830 32022154 := segT c80.down (by norm_num)
theorem s81 : Seg 12208830 12733118 2908825 := segT c81.down (by norm_num)
theorem s82 : Seg 12733118 12798654 8409086 := segT c82.down (by norm_num)
theorem s83 : Seg 12798654 12800702 19417884 := segT c83.down (by norm_num)
theorem s84 : Seg 12800702 12800766 16741182 := segT c84.down (by norm_num)
theorem s85 : Seg 12800766 12800792 32327650 := segG c85.down (by norm_num)
theorem I8 : (∏ n ∈ Finset.Ico 11684542 12800792, n) ≡ 1 [MOD 34614961] :=
  Seg.one (((((s80.comp s81).comp s82).comp s83).comp s84).comp s85) (by norm_num)

theorem s86 : Seg 12800792 13325080 2108406 := segT c86.down (by norm_num)
theorem s87 : Seg 13325080 13849368 7286172 := segT c87.down (by norm_num)
theorem s88 : Seg 13849368 14373656 12521834 := segT c88.down (by norm_num)
theorem s89 : Seg 14373656 14897944 27408898 := segT c89.down (by norm_num)
theorem s90 : Seg 14897944 15422232 8535961 := segT c90.down (by norm_num)
theorem s91 : Seg 15422232 15946520 28908310 := segT c91.down (by norm_num)
theorem s92 : Seg 15946520 16470808 21959489 := segT c92.down (by norm_num)
theorem s93 : Seg 16470808 16995096 454022 := segT c93.down (by norm_num)
theorem s94 : Seg 16995096 17519384 24892649 := segT c94.down (by norm_num)
theorem s95 : Seg 17519384 18043672 8410309 := segT c95.down (by norm_num)
theorem s96 : Seg 18043672 18567960 17872337 := segT c96.down (by norm_num)
theorem s97 : Seg 18567960 18699032 15500923 := segT c97.down (by norm_num)
theorem s98 : Seg 18699032 18764568 27439107 := segT c98.down (by norm_num)
theorem s99 : Seg 18764568 18780952 21201406 := segT c99.down (by norm_num)
theorem s100 : Seg 18780952 18783000 33433954 := segT c100.down (by norm_num)
theorem s101 : Seg 18783000 18784024 13316184 := segT c101.down (by norm_num)
theorem s102 : Seg 18784024 18784536 4217148 := segT c102.down (by norm_num)
theorem s103 : Seg 18784536 18784792 18036195 := segT c103.down (by norm_num)
theorem s104 : Seg 18784792 18784811 16704661 := segG c104.down (by norm_num)
theorem I9 : (∏ n ∈ Finset.Ico 12800792 18784811, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((((((((((((s86.comp s87).comp s88).comp s89).comp s90).comp s91).comp s92).comp s93).comp s94).comp s95).comp s96).comp s97).comp s98).comp s99).comp s100).comp s101).comp s102).comp s103).comp s104) (by norm_num)

theorem s105 : Seg 18784811 19309099 18999375 := segT c105.down (by norm_num)
theorem s106 : Seg 19309099 19833387 31131093 := segT c106.down (by norm_num)
theorem s107 : Seg 19833387 19866155 7643265 := segT c107.down (by norm_num)
theorem s108 : Seg 19866155 19882539 27855716 := segT c108.down (by norm_num)
theorem s109 : Seg 19882539 19890731 17661951 := segT c109.down (by norm_num)
theorem s110 : Seg 19890731 19894827 10521071 := segT c110.down (by norm_num)
theorem s111 : Seg 19894827 19896875 8278183 := segT c111.down (by norm_num)
theorem s112 : Seg 19896875 19897387 7654331 := segT c112.down (by norm_num)
theorem s113 : Seg 19897387 19897412 3785589 := segG c113.down (by norm_num)
theorem I10 : (∏ n ∈ Finset.Ico 18784811 19897412, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((s105.comp s106).comp s107).comp s108).comp s109).comp s110).comp s111).comp s112).comp s113) (by norm_num)

theorem s114 : Seg 19897412 19962948 6940166 := segT c114.down (by norm_num)
theorem s115 : Seg 19962948 19967044 6180232 := segT c115.down (by norm_num)
theorem s116 : Seg 19967044 19969092 7601799 := segT c116.down (by norm_num)
theorem s117 : Seg 19969092 19969348 13220123 := segT c117.down (by norm_num)
theorem s118 : Seg 19969348 19969476 24625195 := segT c118.down (by norm_num)
theorem s119 : Seg 19969476 19969540 5452515 := segT c119.down (by norm_num)
theorem s120 : Seg 19969540 19969552 24193751 := segG c120.down (by norm_num)
theorem I11 : (∏ n ∈ Finset.Ico 19897412 19969552, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((s114.comp s115).comp s116).comp s117).comp s118).comp s119).comp s120) (by norm_num)

theorem s121 : Seg 19969552 20493840 21214113 := segT c121.down (by norm_num)
theorem s122 : Seg 20493840 21018128 26738755 := segT c122.down (by norm_num)
theorem s123 : Seg 21018128 21542416 4908563 := segT c123.down (by norm_num)
theorem s124 : Seg 21542416 22066704 22060407 := segT c124.down (by norm_num)
theorem s125 : Seg 22066704 22590992 12221097 := segT c125.down (by norm_num)
theorem s126 : Seg 22590992 23115280 15287927 := segT c126.down (by norm_num)
theorem s127 : Seg 23115280 23639568 11489448 := segT c127.down (by norm_num)
theorem s128 : Seg 23639568 23705104 23305988 := segT c128.down (by norm_num)
theorem s129 : Seg 23705104 23737872 17128611 := segT c129.down (by norm_num)
theorem s130 : Seg 23737872 23754256 20518461 := segT c130.down (by norm_num)
theorem s131 : Seg 23754256 23762448 32273576 := segT c131.down (by norm_num)
theorem s132 : Seg 23762448 23762576 13886820 := segT c132.down (by norm_num)
theorem s133 : Seg 23762576 23762640 23525372 := segT c133.down (by norm_num)
theorem s134 : Seg 23762640 23762669 27590554 := segG c134.down (by norm_num)
theorem I12 : (∏ n ∈ Finset.Ico 19969552 23762669, n) ≡ 1 [MOD 34614961] :=
  Seg.one (((((((((((((s121.comp s122).comp s123).comp s124).comp s125).comp s126).comp s127).comp s128).comp s129).comp s130).comp s131).comp s132).comp s133).comp s134) (by norm_num)

theorem s135 : Seg 23762669 24286957 21085309 := segT c135.down (by norm_num)
theorem s136 : Seg 24286957 24811245 9326841 := segT c136.down (by norm_num)
theorem s137 : Seg 24811245 25335533 32607516 := segT c137.down (by norm_num)
theorem s138 : Seg 25335533 25859821 5359527 := segT c138.down (by norm_num)
theorem s139 : Seg 25859821 26384109 7850350 := segT c139.down (by norm_num)
theorem s140 : Seg 26384109 26908397 23541934 := segT c140.down (by norm_num)
theorem s141 : Seg 26908397 27432685 27826421 := segT c141.down (by norm_num)
theorem s142 : Seg 27432685 27956973 19450773 := segT c142.down (by norm_num)
theorem s143 : Seg 27956973 28481261 31142256 := segT c143.down (by norm_num)
theorem s144 : Seg 28481261 29005549 32160994 := segT c144.down (by norm_num)
theorem s145 : Seg 29005549 29529837 22169062 := segT c145.down (by norm_num)
theorem s146 : Seg 29529837 30054125 25374719 := segT c146.down (by norm_num)
theorem s147 : Seg 30054125 30578413 3902400 := segT c147.down (by norm_num)
theorem s148 : Seg 30578413 31102701 29435618 := segT c148.down (by norm_num)
theorem s149 : Seg 31102701 31626989 25151685 := segT c149.down (by norm_num)
theorem s150 : Seg 31626989 32151277 28524046 := segT c150.down (by norm_num)
theorem s151 : Seg 32151277 32675565 15389820 := segT c151.down (by norm_num)
theorem s152 : Seg 32675565 33199853 25703114 := segT c152.down (by norm_num)
theorem s153 : Seg 33199853 33461997 34480884 := segT c153.down (by norm_num)
theorem s154 : Seg 33461997 33494765 13665049 := segT c154.down (by norm_num)
theorem s155 : Seg 33494765 33502957 32382826 := segT c155.down (by norm_num)
theorem s156 : Seg 33502957 33505005 19871048 := segT c156.down (by norm_num)
theorem s157 : Seg 33505005 33505517 6723995 := segT c157.down (by norm_num)
theorem s158 : Seg 33505517 33505773 8262160 := segT c158.down (by norm_num)
theorem s159 : Seg 33505773 33505795 17681098 := segG c159.down (by norm_num)
theorem I13 : (∏ n ∈ Finset.Ico 23762669 33505795, n) ≡ 1 [MOD 34614961] :=
  Seg.one ((((((((((((((((((((((((s135.comp s136).comp s137).comp s138).comp s139).comp s140).comp s141).comp s142).comp s143).comp s144).comp s145).comp s146).comp s147).comp s148).comp s149).comp s150).comp s151).comp s152).comp s153).comp s154).comp s155).comp s156).comp s157).comp s158).comp s159) (by norm_num)

theorem s160 : Seg 33505795 34030083 33032877 := segT c160.down (by norm_num)
theorem s161 : Seg 34030083 34292227 12428165 := segT c161.down (by norm_num)
theorem s162 : Seg 34292227 34357763 2643584 := segT c162.down (by norm_num)
theorem s163 : Seg 34357763 34390531 33916819 := segT c163.down (by norm_num)
theorem s164 : Seg 34390531 34392579 32155103 := segT c164.down (by norm_num)
theorem s165 : Seg 34392579 34393603 15200213 := segT c165.down (by norm_num)
theorem s166 : Seg 34393603 34394115 5584304 := segT c166.down (by norm_num)
theorem s167 : Seg 34394115 34394371 10481097 := segT c167.down (by norm_num)
theorem s168 : Seg 34394371 34394435 21103493 := segT c168.down (by norm_num)
theorem s169 : Seg 34394435 34394462 29276779 := segG c169.down (by norm_num)
theorem I14 : (∏ n ∈ Finset.Ico 33505795 34394462, n) ≡ 1 [MOD 34614961] :=
  Seg.one (((((((((s160.comp s161).comp s162).comp s163).comp s164).comp s165).comp s166).comp s167).comp s168).comp s169) (by norm_num)

/-- the sixteen boundaries -/
def bd : Fin (15 + 1) → ℕ := ![45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462]

theorem bd_mono : StrictMono bd := by
  rw [Fin.strictMono_iff_lt_succ]
  decide

theorem bd_all : Erdos1056.AllModProdEqualsOne 34614961 bd := by
  intro i
  fin_cases i
  · exact I0
  · exact I1
  · exact I2
  · exact I3
  · exact I4
  · exact I5
  · exact I6
  · exact I7
  · exact I8
  · exact I9
  · exact I10
  · exact I11
  · exact I12
  · exact I13
  · exact I14

end E1056K15

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1.H1 :=
  ⟨34614961, by norm_num, E1056K15.bd, E1056K15.bd_mono, E1056K15.bd_all⟩
