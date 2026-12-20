import OMAReductions.R_oeis_a230121_R3_H1_R1

-- Reduction oeis-a230121.R3.H1.R1.H4.R1 of step oeis-a230121.R3.H1.R1.H4
-- Credit: @minimumnz

namespace OMA.R_oeis_a230121_R3_H1_R1_H4_R1

open OMA.R_oeis_a230121_R3_H1_R1

/- With t = z+d² the triangular identity is a sum of two squares.
The bound on d puts that sum just above a known square, so neither
coordinate in any representation can be too small. -/
private theorem bounds (n k d u v : ℕ) (hk : k*(k+1)=2*(n+3)) (hd : 2 ≤ d)
    (hdk : 3*d^3 ≤ k) (h : 8*d^2*n + 12*d^2*(d^2+1) + 2 = u^2+v^2) :
    2*d^2+1 < u ∧ u ≤ d*(2*k+1) := by
  have he : u^2+v^2+13*d^2 = (d*(2*k+1))^2+12*d^4+2 := by
    nlinarith only [h,congrArg (fun x : ℕ => 4*d^2*x) hk]
  have hh : ∀ x : ℕ, x^2 ≤ u^2+v^2 → x ≤ d*(2*k+1) := by
    intro x hx
    by_contra! hlt
    have hle := Nat.pow_le_pow_left (show d*(2*k+1)+1 ≤ x by omega) 2
    nlinarith only [he,hx,hle,Nat.mul_le_mul_left d hdk,hd, Nat.zero_le (d^2)]
  refine ⟨?_,hh u (by omega)⟩
  have hv := Nat.pow_le_pow_left (hh v (by omega)) 2
  by_contra! hu
  have hs : 4 ≤ d^2 := by nlinarith
  nlinarith only [he,hv,Nat.pow_le_pow_left hu 2,Nat.mul_le_mul_left (d^2) hs,hs]

private theorem from_squares (n k d u v : ℕ) (hlarge : 70 ≤ k)
    (hk : k*(k+1)=2*(n+3)) (hd : 2 ≤ d) (hdk : 3*d^3 ≤ k)
    (h : 8*d^2*n + 12*d^2*(d^2+1) + 2 = u^2+v^2) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  obtain ⟨lu,hu⟩ := bounds n k d u v hk hd hdk h
  obtain ⟨lv,hv⟩ := bounds n k d v u hk hd hdk (by rw [add_comm (v^2),h])
  have parity : ∀ x : ℕ, x^2%4=x%2 := by
    intro x
    rw [sq,Nat.mul_mod]
    have : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
    rcases this with h'|h'|h'|h' <;> rw [h'] <;> omega
  have pu := parity u
  have pv := parity v
  have hmod : 4*(2*(d^2*n)+3*(d^2*(d^2+1)))+2=u^2+v^2 := by nlinarith only [h]
  let x := (u-2*d^2-1)/2
  let y := (v-2*d^2-1)/2
  have hx : 0 < x ∧ u = 2*x+2*d^2+1 := by dsimp [x]; omega
  have hy : 0 < y ∧ v = 2*y+2*d^2+1 := by dsimp [y]; omega
  have small : 12*d ≤ k := by
    nlinarith only [hdk,Nat.mul_le_mul_left d (show 4 ≤ d^2 by nlinarith)]
  have hn : 2*(d*(2*k+1)) ≤ n := by
    nlinarith only [hk,small,Nat.mul_le_mul_right k small,hlarge,Nat.zero_le (k^2)]
  let z := n-(x+y)
  have hz : x+y+z=n ∧ x ≤ z ∧ y ≤ z := by dsimp [z]; omega
  have he : x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = (z+d^2)*(z+d^2+1)/2 := by
    rw [hx.2,hy.2,← hz.1] at h
    have eq : x*(x+1)+y*(y+1)+z*(z+1)=(z+d^2)*(z+d^2+1) := by
      nlinarith only [h]
    have := twiceTri x
    have h₂ := twiceTri y
    have h₃ := twiceTri z
    have h₄ := twiceTri (z+d^2)
    omega
  rcases le_total x y with hxy|hyx
  · exact ⟨x,y,z,z+d^2,hx.1,hxy,hz.2.2,hz.1,he⟩
  · exact ⟨y,x,z,z+d^2,hy.1,hyx,hz.2.1,by omega,by omega⟩

/- The tables use @damred's family verifier from the parent reduction.
The coefficients come from the null leading vector A and its orthogonal
linear term B in the centered polynomial in k+1/2. We searched the norms
4, 8/25, and 2116/169 for B in the form X²+Y²+Z²-T². Each row below
is independently checked against the original coefficient equations. -/

set_option maxHeartbeats 4000000 in
private theorem rows91 (n k : ℕ) (hl : 91 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (hr : k%91 = 14 ∨ k%91 = 63 ∨ k%91 = 84) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have he : k = 91*(k/91-1) + (91 + k%91) := by omega
  rw [he] at hk
  generalize k % 91 = r at hr hk
  rcases hr with rfl | rfl | rfl
  · exact family n (k/91-1) 91 105 420 988 566 1680 3630 1948 6181 14583 8610 6419 15057 8846 hk (by decide)
  · exact family n (k/91-1) 91 154 2142 7008 5720 2170 7510 6486 3969 13601 11658 5005 17041 14516 hk (by decide)
  · exact family n (k/91-1) 91 175 700 2930 3036 861 3459 3470 6720 25552 24288 6811 25949 24722 hk (by decide)

set_option maxHeartbeats 4000000 in
private theorem rows95 (n k : ℕ) (hl : 95 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (hr : k%95 = 0 ∨ k%95 = 19 ∨ k%95 = 75 ∨ k%95 = 94) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have he : k = 95*(k/95-1) + (95 + k%95) := by omega
  rw [he] at hk
  generalize k % 95 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl
  · exact family n (k/95-1) 95 95 418 796 376 1121 2285 1162 7486 15064 7576 7581 15257 7674 hk (by decide)
  · exact family n (k/95-1) 95 114 1672 4074 2480 1881 4531 2726 5472 13150 7898 6023 14493 8716 hk (by decide)
  · exact family n (k/95-1) 95 170 1672 5958 5306 1881 6755 6062 5472 19682 17696 6023 21645 19444 hk (by decide)
  · exact family n (k/95-1) 95 189 418 1712 1750 1121 4441 4396 7486 29852 29758 7581 30229 30132 hk (by decide)

set_option maxHeartbeats 4000000 in
private theorem test43 : ∀ i : Fin 43, (i.val = 20 ∨ ∀ t : Fin 43, ((i.val*(i.val+1)+43-3)^2 + t.val^2)%43 ≠ 6) ∨
    (i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 7 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 35 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 42) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem rows43 (n k : ℕ) (hl : 43 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (hr : k%43 = 0 ∨ k%43 = 2 ∨ k%43 = 3 ∨ k%43 = 7 ∨ k%43 = 10 ∨ k%43 = 11 ∨ k%43 = 13 ∨ k%43 = 15 ∨ k%43 = 16 ∨ k%43 = 18 ∨ k%43 = 19 ∨ k%43 = 21 ∨ k%43 = 22 ∨ k%43 = 23 ∨ k%43 = 24 ∨ k%43 = 26 ∨ k%43 = 27 ∨ k%43 = 29 ∨ k%43 = 31 ∨ k%43 = 32 ∨ k%43 = 35 ∨ k%43 = 39 ∨ k%43 = 40 ∨ k%43 = 42) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have he : k = 43*(k/43-1) + (43 + k%43) := by omega
  rw [he] at hk
  generalize k % 43 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/43-1) 43 43 172 302 126 301 679 376 1376 2760 1384 1419 2857 1440 hk (by decide)
  · exact family n (k/43-1) 43 45 129 339 212 688 1464 776 1032 2110 1076 1247 2589 1344 hk (by decide)
  · exact family n (k/43-1) 43 46 430 914 484 430 1000 576 989 2085 1096 1161 2485 1330 hk (by decide)
  · exact family n (k/43-1) 43 50 301 697 400 602 1480 906 946 2166 1238 1161 2713 1586 hk (by decide)
  · exact family n (k/43-1) 43 53 172 474 320 301 679 376 1376 3448 2160 1419 3545 2216 hk (by decide)
  · exact family n (k/43-1) 43 54 172 390 216 301 833 570 1376 3464 2178 1419 3583 2262 hk (by decide)
  · exact family n (k/43-1) 43 56 301 717 420 602 1606 1068 946 2536 1698 1161 3085 2050 hk (by decide)
  · exact family n (k/43-1) 43 58 172 404 228 301 793 520 1376 3834 2668 1419 3935 2728 hk (by decide)
  · exact family n (k/43-1) 43 59 430 1174 798 430 1260 918 989 2683 1818 1161 3187 2188 hk (by decide)
  · exact family n (k/43-1) 43 61 129 435 356 688 1976 1416 1032 2878 2004 1247 3517 2480 hk (by decide)
  · exact family n (k/43-1) 43 62 430 1234 882 430 1320 1008 989 2821 2010 1161 3349 2416 hk (by decide)
  · exact family n (k/43-1) 43 64 172 562 454 301 833 570 1376 4152 3130 1419 4271 3214 hk (by decide)
  · exact family n (k/43-1) 43 65 516 1602 1240 645 1895 1388 688 2136 1656 1075 3273 2492 hk (by decide)
  · exact family n (k/43-1) 43 66 430 1346 1050 430 1260 918 989 3113 2448 1161 3617 2818 hk (by decide)
  · exact family n (k/43-1) 43 67 129 339 212 688 2152 1680 1032 3314 2658 1247 3965 3152 hk (by decide)
  · exact family n (k/43-1) 43 69 430 1406 1146 430 1320 1008 989 3251 2670 1161 3779 3076 hk (by decide)
  · exact family n (k/43-1) 43 70 172 628 564 301 1013 850 1376 4422 3550 1419 4579 3694 hk (by decide)
  · exact family n (k/43-1) 43 72 301 1089 978 602 2006 1668 946 3140 2604 1161 3881 3244 hk (by decide)
  · exact family n (k/43-1) 43 74 172 642 594 301 973 780 1376 4792 4170 1419 4931 4284 hk (by decide)
  · exact family n (k/43-1) 43 75 172 558 446 301 1127 1048 1376 4808 4200 1419 4969 4352 hk (by decide)
  · exact family n (k/43-1) 43 78 301 1109 1018 602 2132 1884 946 3510 3254 1161 4253 3896 hk (by decide)
  · exact family n (k/43-1) 43 82 430 1666 1612 430 1580 1446 989 3849 3742 1161 4481 4324 hk (by decide)
  · exact family n (k/43-1) 43 83 129 435 356 688 2664 2576 1032 4082 4034 1247 4893 4800 hk (by decide)
  · exact family n (k/43-1) 43 85 172 730 768 301 1127 1048 1376 5496 5488 1419 5657 5640 hk (by decide)

set_option maxHeartbeats 4000000 in
private theorem test67 : ∀ i : Fin 67, (∀ t : Fin 67, ((i.val*(i.val+1)+67-3)^2 + t.val^2)%67 ≠ 6) ∨
    (i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 17 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 24 ∨ i.val = 26 ∨ i.val = 30 ∨ i.val = 32 ∨ i.val = 34 ∨ i.val = 36 ∨ i.val = 40 ∨ i.val = 42 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 46 ∨ i.val = 49 ∨ i.val = 52 ∨ i.val = 54 ∨ i.val = 56 ∨ i.val = 60 ∨ i.val = 61 ∨ i.val = 63 ∨ i.val = 64 ∨ i.val = 66) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem rows67 (n k : ℕ) (hl : 67 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (hr : k%67 = 0 ∨ k%67 = 2 ∨ k%67 = 3 ∨ k%67 = 5 ∨ k%67 = 6 ∨ k%67 = 10 ∨ k%67 = 12 ∨ k%67 = 14 ∨ k%67 = 17 ∨ k%67 = 20 ∨ k%67 = 21 ∨ k%67 = 22 ∨ k%67 = 24 ∨ k%67 = 26 ∨ k%67 = 30 ∨ k%67 = 32 ∨ k%67 = 34 ∨ k%67 = 36 ∨ k%67 = 40 ∨ k%67 = 42 ∨ k%67 = 44 ∨ k%67 = 45 ∨ k%67 = 46 ∨ k%67 = 49 ∨ k%67 = 52 ∨ k%67 = 54 ∨ k%67 = 56 ∨ k%67 = 60 ∨ k%67 = 61 ∨ k%67 = 63 ∨ k%67 = 64 ∨ k%67 = 66) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have he : k = 67*(k/67-1) + (67 + k%67) := by omega
  rw [he] at hk
  generalize k % 67 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/67-1) 67 67 402 744 338 1206 2366 1158 2881 5935 3054 3149 6431 3284 hk (by decide)
  · exact family n (k/67-1) 67 69 201 527 328 670 1310 636 3618 7476 3860 3685 7607 3926 hk (by decide)
  · exact family n (k/67-1) 67 70 536 1134 598 1273 2777 1510 2680 5536 2856 3015 6295 3286 hk (by decide)
  · exact family n (k/67-1) 67 72 201 545 352 670 1370 696 3618 7800 4202 3685 7937 4274 hk (by decide)
  · exact family n (k/67-1) 67 73 469 943 468 2010 4386 2390 2010 4520 2538 2881 6367 3518 hk (by decide)
  · exact family n (k/67-1) 67 77 402 864 458 1206 2726 1538 2881 6795 4004 3149 7371 4314 hk (by decide)
  · exact family n (k/67-1) 67 79 536 1278 760 1273 3119 1906 2680 6256 3648 3015 7105 4186 hk (by decide)
  · exact family n (k/67-1) 67 81 201 555 374 670 1716 1094 3618 8650 5168 3685 8835 5296 hk (by decide)
  · exact family n (k/67-1) 67 84 402 910 506 1206 3132 2030 2881 7281 4598 3149 7977 5052 hk (by decide)
  · exact family n (k/67-1) 67 87 268 780 558 1876 4790 3054 2345 6155 4038 3015 7837 5094 hk (by decide)
  · exact family n (k/67-1) 67 88 804 2108 1380 1608 4350 2938 2077 5401 3508 2747 7247 4780 hk (by decide)
  · exact family n (k/67-1) 67 89 402 1178 854 1206 3132 2030 2881 7683 5120 3149 8379 5574 hk (by decide)
  · exact family n (k/67-1) 67 91 804 2212 1518 1608 4290 2858 2077 5759 3990 2747 7513 5138 hk (by decide)
  · exact family n (k/67-1) 67 93 268 828 630 1876 5126 3498 2345 6575 4608 3015 8377 5820 hk (by decide)
  · exact family n (k/67-1) 67 97 201 651 518 670 2036 1542 3618 10378 7440 3685 10595 7616 hk (by decide)
  · exact family n (k/67-1) 67 99 469 1479 1160 2010 5860 4268 2010 5994 4466 2881 8511 6286 hk (by decide)
  · exact family n (k/67-1) 67 101 469 1335 944 2010 6066 4574 2010 6200 4778 2881 8775 6682 hk (by decide)
  · exact family n (k/67-1) 67 103 201 555 374 670 1984 1464 3618 11330 8868 3685 11515 8996 hk (by decide)
  · exact family n (k/67-1) 67 107 268 780 558 1876 6130 5004 2345 7495 5988 3015 9713 7824 hk (by decide)
  · exact family n (k/67-1) 67 109 804 2644 2172 1608 5154 4126 2077 6875 5686 2747 8989 7354 hk (by decide)
  · exact family n (k/67-1) 67 111 402 1234 938 1206 4104 3488 2881 9603 8000 3149 10515 8778 hk (by decide)
  · exact family n (k/67-1) 67 112 804 2716 2292 1608 5298 4360 2077 7061 5998 2747 9235 7762 hk (by decide)
  · exact family n (k/67-1) 67 113 268 828 630 1876 6466 5568 2345 7915 6678 3015 10253 8718 hk (by decide)
  · exact family n (k/67-1) 67 116 402 1502 1394 1206 4104 3488 2881 10005 8684 3149 10917 9462 hk (by decide)
  · exact family n (k/67-1) 67 119 201 651 518 670 2304 1976 3618 13058 11780 3685 13275 11956 hk (by decide)
  · exact family n (k/67-1) 67 121 536 1938 1750 1273 4519 4006 2680 9824 9000 3015 10985 10006 hk (by decide)
  · exact family n (k/67-1) 67 123 402 1548 1484 1206 4510 4214 2881 10491 9548 3149 11523 10542 hk (by decide)
  · exact family n (k/67-1) 67 127 469 1871 1860 2010 7540 7068 2010 7674 7322 2881 10919 10346 hk (by decide)
  · exact family n (k/67-1) 67 128 201 661 526 670 2650 2616 3618 13908 13364 3685 14173 13628 hk (by decide)
  · exact family n (k/67-1) 67 130 536 2082 2020 1273 4861 4636 2680 10544 10368 3015 11795 11536 hk (by decide)
  · exact family n (k/67-1) 67 131 201 679 556 670 2710 2736 3618 14232 13994 3685 14503 14270 hk (by decide)
  · exact family n (k/67-1) 67 133 402 1668 1724 1206 4870 4914 2881 11351 11178 3149 12463 12332 hk (by decide)

set_option maxHeartbeats 4000000 in
private theorem test83 : ∀ i : Fin 83, (∀ t : Fin 83, ((i.val*(i.val+1)+83-3)^2 + t.val^2)%83 ≠ 6) ∨
    (i.val = 4 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 35 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 47 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 59 ∨ i.val = 60 ∨ i.val = 64 ∨ i.val = 65 ∨ i.val = 66 ∨ i.val = 67 ∨ i.val = 68 ∨ i.val = 69 ∨ i.val = 70 ∨ i.val = 71 ∨ i.val = 72 ∨ i.val = 74 ∨ i.val = 78) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem rows83 (n k : ℕ) (hl : 83 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (hr : k%83 = 4 ∨ k%83 = 8 ∨ k%83 = 10 ∨ k%83 = 11 ∨ k%83 = 12 ∨ k%83 = 13 ∨ k%83 = 14 ∨ k%83 = 15 ∨ k%83 = 16 ∨ k%83 = 17 ∨ k%83 = 18 ∨ k%83 = 22 ∨ k%83 = 23 ∨ k%83 = 25 ∨ k%83 = 26 ∨ k%83 = 28 ∨ k%83 = 29 ∨ k%83 = 30 ∨ k%83 = 31 ∨ k%83 = 32 ∨ k%83 = 35 ∨ k%83 = 37 ∨ k%83 = 38 ∨ k%83 = 39 ∨ k%83 = 41 ∨ k%83 = 43 ∨ k%83 = 44 ∨ k%83 = 45 ∨ k%83 = 47 ∨ k%83 = 50 ∨ k%83 = 51 ∨ k%83 = 52 ∨ k%83 = 53 ∨ k%83 = 54 ∨ k%83 = 56 ∨ k%83 = 57 ∨ k%83 = 59 ∨ k%83 = 60 ∨ k%83 = 64 ∨ k%83 = 65 ∨ k%83 = 66 ∨ k%83 = 67 ∨ k%83 = 68 ∨ k%83 = 69 ∨ k%83 = 70 ∨ k%83 = 71 ∨ k%83 = 72 ∨ k%83 = 74 ∨ k%83 = 78) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have he : k = 83*(k/83-1) + (83 + k%83) := by omega
  rw [he] at hk
  generalize k % 83 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/83-1) 83 87 166 376 208 1826 3970 2154 4897 10179 5288 5229 10931 5714 hk (by decide)
  · exact family n (k/83-1) 83 91 996 2086 1086 2241 5067 2860 3652 8036 4420 4399 9725 5376 hk (by decide)
  · exact family n (k/83-1) 83 93 996 2134 1138 2241 5175 2984 3652 8212 4614 4399 9937 5612 hk (by decide)
  · exact family n (k/83-1) 83 94 498 1164 676 1909 4213 2320 4482 10310 5928 4897 11197 6402 hk (by decide)
  · exact family n (k/83-1) 83 95 996 2182 1190 2241 5283 3110 3652 8388 4814 4399 10149 5854 hk (by decide)
  · exact family n (k/83-1) 83 96 332 646 300 913 2233 1360 5644 13140 7646 5727 13343 7772 hk (by decide)
  · exact family n (k/83-1) 83 97 498 1072 570 2905 6779 3952 3486 8334 4978 4565 10795 6382 hk (by decide)
  · exact family n (k/83-1) 83 98 332 932 636 2656 6294 3726 3901 9125 5334 4731 11123 6538 hk (by decide)
  · exact family n (k/83-1) 83 99 332 730 396 2656 6504 3978 3901 9283 5520 4731 11357 6816 hk (by decide)
  · exact family n (k/83-1) 83 100 166 376 208 1826 4302 2530 4897 12005 7356 5229 12757 7782 hk (by decide)
  · exact family n (k/83-1) 83 101 498 1370 928 1909 4643 2820 4482 10836 6548 4897 11867 7190 hk (by decide)
  · exact family n (k/83-1) 83 105 1162 3090 2048 2573 6439 4026 3154 7984 5050 4233 10711 6776 hk (by decide)
  · exact family n (k/83-1) 83 106 249 785 594 1992 5118 3286 4648 11776 7456 5063 12863 8170 hk (by decide)
  · exact family n (k/83-1) 83 108 249 717 508 1992 5072 3224 4648 12222 8034 5063 13251 8672 hk (by decide)
  · exact family n (k/83-1) 83 109 1909 4931 3180 1992 5232 3434 2988 8014 5370 4067 10765 7124 hk (by decide)
  · exact family n (k/83-1) 83 111 249 735 536 1992 5216 3410 4648 12558 8480 5063 13617 9156 hk (by decide)
  · exact family n (k/83-1) 83 112 498 1252 780 2905 7829 5272 3486 9594 6598 4565 12445 8482 hk (by decide)
  · exact family n (k/83-1) 83 113 166 480 344 1826 5114 3576 4897 13247 8956 5229 14207 9650 hk (by decide)
  · exact family n (k/83-1) 83 114 332 1060 828 2656 7318 5038 3901 10629 7238 4731 12947 8858 hk (by decide)
  · exact family n (k/83-1) 83 115 249 759 572 1992 5408 3666 4648 13006 9096 5063 14105 9824 hk (by decide)
  · exact family n (k/83-1) 83 118 249 777 598 1992 5552 3864 4648 13342 9574 5063 14471 10342 hk (by decide)
  · exact family n (k/83-1) 83 120 498 1294 826 1909 5569 4060 4482 13140 9628 4897 14329 10482 hk (by decide)
  · exact family n (k/83-1) 83 121 249 875 744 1992 5838 4276 4648 13456 9736 5063 14693 10660 hk (by decide)
  · exact family n (k/83-1) 83 122 166 516 398 1826 5510 4152 4897 14309 10450 5229 15341 11252 hk (by decide)
  · exact family n (k/83-1) 83 124 332 1062 844 2656 7832 5770 3901 11773 8880 4731 14179 10624 hk (by decide)
  · exact family n (k/83-1) 83 126 166 480 344 1826 5446 4056 4897 15073 11596 5229 16033 12290 hk (by decide)
  · exact family n (k/83-1) 83 127 249 619 360 1992 6114 4690 4648 14432 11200 5063 15685 12148 hk (by decide)
  · exact family n (k/83-1) 83 128 498 1694 1426 1909 5885 4534 4482 13752 10546 4897 15053 11568 hk (by decide)
  · exact family n (k/83-1) 83 130 249 717 508 1992 6400 5136 4648 14546 11380 5063 15907 12496 hk (by decide)
  · exact family n (k/83-1) 83 133 249 735 536 1992 6544 5370 4648 14882 11910 5063 16273 13076 hk (by decide)
  · exact family n (k/83-1) 83 134 332 932 636 2656 8618 6988 3901 12777 10460 4731 15439 12596 hk (by decide)
  · exact family n (k/83-1) 83 135 166 516 398 1826 5842 4668 4897 16135 13288 5229 17167 14090 hk (by decide)
  · exact family n (k/83-1) 83 136 498 1736 1506 2905 9601 7930 3486 11322 9190 4565 14945 12232 hk (by decide)
  · exact family n (k/83-1) 83 137 249 759 572 1992 6736 5690 4648 15330 12638 5063 16761 13872 hk (by decide)
  · exact family n (k/83-1) 83 139 1909 6523 5568 1992 6720 5666 2988 9914 8220 4067 13637 11432 hk (by decide)
  · exact family n (k/83-1) 83 140 249 777 598 1992 6880 5936 4648 15666 13200 5063 17127 14486 hk (by decide)
  · exact family n (k/83-1) 83 142 249 709 480 1992 6834 5860 4648 16112 13960 5063 17515 15148 hk (by decide)
  · exact family n (k/83-1) 83 143 1162 3882 3236 2573 8999 7866 3154 10940 9484 4233 14687 12740 hk (by decide)
  · exact family n (k/83-1) 83 147 498 1618 1300 1909 6811 6072 4482 16056 14378 4897 17515 15662 hk (by decide)
  · exact family n (k/83-1) 83 148 166 620 574 1826 6654 6058 4897 17377 15414 5229 18617 16572 hk (by decide)
  · exact family n (k/83-1) 83 149 332 1262 1194 2656 9432 8370 3901 14123 12780 4731 17029 15324 hk (by decide)
  · exact family n (k/83-1) 83 150 332 1060 828 2656 9642 8748 3901 14281 13068 4731 17263 15748 hk (by decide)
  · exact family n (k/83-1) 83 151 498 1916 1836 2905 10651 9760 3486 12582 11350 4565 16595 15082 hk (by decide)
  · exact family n (k/83-1) 83 152 332 1346 1350 913 3245 2878 5644 20724 19022 5727 21019 19286 hk (by decide)
  · exact family n (k/83-1) 83 153 996 3794 3608 2241 8163 7430 3652 13524 12518 4399 16245 14998 hk (by decide)
  · exact family n (k/83-1) 83 154 498 1824 1666 1909 7241 6862 4482 16582 15336 4897 18185 16884 hk (by decide)
  · exact family n (k/83-1) 83 155 996 3842 3700 2241 8271 7628 3652 13700 12846 4399 16457 15392 hk (by decide)
  · exact family n (k/83-1) 83 157 996 3890 3792 2241 8379 7828 3652 13876 13180 4399 16669 15792 hk (by decide)
  · exact family n (k/83-1) 83 161 166 620 574 1826 6986 6678 4897 19203 18824 5229 20443 19982 hk (by decide)

/-- Finite search in the first ten periods of the original restrictions. -/
def H1 : Prop := ∀ n k : ℕ, 70 ≤ k → (k % 15 = 4 ∨ k % 15 = 10) →
    k*(k+1) = 2*(n+3) → (4*n+13).Prime →
    (k % 13 = 1 ∨ k % 13 = 6 ∨ k % 13 = 11) →
    (k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14) →
    (k % 31 = 4 ∨ k % 31 = 5 ∨ k % 31 = 10 ∨ k % 31 = 11 ∨ k % 31 = 14 ∨
      k % 31 = 16 ∨ k % 31 = 19 ∨ k % 31 = 20 ∨ k % 31 = 25 ∨ k % 31 = 26) →
    (k % 35 = 5 ∨ k % 35 = 15 ∨ k % 35 = 19 ∨ k % 35 = 29) →
    ((k%43) = 20 ∨ ∀ t : Fin 43, (((k%43)*((k%43)+1)+43-3)^2 + t.val^2)%43 ≠ 6) →
    (∀ t : Fin 67, (((k%67)*((k%67)+1)+67-3)^2 + t.val^2)%67 ≠ 6) →
    (∀ t : Fin 83, (((k%83)*((k%83)+1)+83-3)^2 + t.val^2)%83 ≠ 6) →
    k < 8039850 →
    ∃ d u v : ℕ, 2 ≤ d ∧ 3*d^3 ≤ k ∧
      8*d^2*n+12*d^2*(d^2+1)+2 = u^2+v^2

/-- A sieve on one quartic in a short interval for all larger parameters. -/
def H2 : Prop := ∀ n k : ℕ, 70 ≤ k → (k % 15 = 4 ∨ k % 15 = 10) →
    k*(k+1) = 2*(n+3) → (4*n+13).Prime →
    (k % 13 = 1 ∨ k % 13 = 6 ∨ k % 13 = 11) →
    (k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14) →
    (k % 31 = 4 ∨ k % 31 = 5 ∨ k % 31 = 10 ∨ k % 31 = 11 ∨ k % 31 = 14 ∨
      k % 31 = 16 ∨ k % 31 = 19 ∨ k % 31 = 20 ∨ k % 31 = 25 ∨ k % 31 = 26) →
    (k % 35 = 5 ∨ k % 35 = 15 ∨ k % 35 = 19 ∨ k % 35 = 29) →
    ((k%43) = 20 ∨ ∀ t : Fin 43, (((k%43)*((k%43)+1)+43-3)^2 + t.val^2)%43 ≠ 6) →
    (∀ t : Fin 67, (((k%67)*((k%67)+1)+67-3)^2 + t.val^2)%67 ≠ 6) →
    (∀ t : Fin 83, (((k%83)*((k%83)+1)+83-3)^2 + t.val^2)%83 ≠ 6) →
    8039850 ≤ k →
    ∃ d : ℕ, 2 ≤ d ∧ 3*d^3 ≤ k ∧
      ∀ q ∈ (8*d^2*n+12*d^2*(d^2+1)+2).primeFactors, q%4=3 →
        Even (padicValNat q (8*d^2*n+12*d^2*(d^2+1)+2))

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a230121_R3_H1_R1.H4 := by
  intro h1 h2 n k hl h15 hk hp h13 h19 h31 h35
  have h95 : 95 ≤ k := by
    by_contra! hlt
    have hh : k=70 ∨ k=79 ∨ k=85 ∨ k=94 := by clear h31 h19 h35 h13; omega
    rcases hh with rfl|rfl|rfl|rfl
    · exact (by decide : ¬ (70%13=1 ∨ 70%13=6 ∨ 70%13=11)) h13
    · exact (by decide : ¬ (79%19=0 ∨ 79%19=4 ∨ 79%19=5 ∨ 79%19=8 ∨ 79%19=9 ∨ 79%19=10 ∨ 79%19=13 ∨ 79%19=14 ∨ 79%19=18)) h19
    · exact (by decide : ¬ (85%13=1 ∨ 85%13=6 ∨ 85%13=11)) h13
    · exact (by decide : ¬ (94%13=1 ∨ 94%13=6 ∨ 94%13=11)) h13
  by_cases ha : k%35=0
  · apply rows91 n k (le_trans (by decide) h95) hk
    have tab : ∀ i : Fin 91, i.val%7 = 0 → (i.val%13 = 1 ∨ i.val%13 = 6 ∨ i.val%13 = 11) →
        i.val=14 ∨ i.val=63 ∨ i.val=84 := by decide
    apply tab ⟨k%91, Nat.mod_lt _ (by decide)⟩
    · change k%91%7=0
      rw [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 91), ← Nat.mod_mod_of_dvd k (by decide : 7 ∣ 35), ha]
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 13 ∣ 91)] using h13
  by_cases hb : k%19=0 ∨ k%19=18
  · apply rows95 n k h95 hk
    have tab : ∀ i : Fin 95, (i.val%5=4 ∨ i.val%5=0) → (i.val%19=0 ∨ i.val%19=18) →
        i.val=0 ∨ i.val=19 ∨ i.val=75 ∨ i.val=94 := by decide
    apply tab ⟨k%95,Nat.mod_lt _ (by decide)⟩
    · change k%95%5=4 ∨ k%95%5=0
      rw [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 95), ← Nat.mod_mod_of_dvd k (by decide : 5 ∣ 15)]
      rcases h15 with hh|hh <;> rw [hh] <;> decide
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 19 ∣ 95)] using hb
  have h19' : k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14 := by clear h31 h13 h35 h15; omega
  have h35' : k%35=5 ∨ k%35=15 ∨ k%35=19 ∨ k%35=29 := h35.resolve_left ha
  rcases test43 ⟨k%43,Nat.mod_lt _ (by decide)⟩ with h43|hr
  case inr => exact rows43 n k (le_trans (by decide) h95) hk hr
  rcases test67 ⟨k%67,Nat.mod_lt _ (by decide)⟩ with h67|hr
  case inr => exact rows67 n k (le_trans (by decide) h95) hk hr
  rcases test83 ⟨k%83,Nat.mod_lt _ (by decide)⟩ with h83|hr
  case inr => exact rows83 n k (le_trans (by decide) h95) hk hr

  rcases lt_or_ge k 8039850 with hlt|hge
  · obtain ⟨d,u,v,hd,hs,he⟩ := h1 n k hl h15 hk hp h13 h19' h31 h35' h43 h67 h83 hlt
    exact from_squares n k d u v hl hk hd hs he
  · obtain ⟨d,hd,hs,hf⟩ := h2 n k hl h15 hk hp h13 h19' h31 h35' h43 h67 h83 hge
    obtain ⟨u,v,he⟩ := Nat.eq_sq_add_sq_iff.mpr hf
    exact from_squares n k d u v hl hk hd hs he

end OMA.R_oeis_a230121_R3_H1_R1_H4_R1
