import OMAStatements.S_oeis_a066023

namespace LittleMimir.A066023.SquareGap

private def residue (n h : ℤ) : ℤ :=
  h^7+7*n^2*h^6+21*n^4*h^5+35*n^6*h^4-35*n*h^3-21*n^3*h^2-7*n^5*h+2

/-- Seventh powers expanded around the square, with powers of the base
reduced using `n^7 = -1` modulo `n^7+1`. -/
theorem residue_dvd {n h : ℤ} (hh : n^7+1 ∣ (n^2+h)^7+1) :
    n^7+1 ∣ residue n h := by
  obtain ⟨q,hq⟩ := hh
  refine ⟨q-(n^7-1+7*n^5*h+21*n^3*h^2+35*n*h^3),?_⟩
  unfold residue
  linear_combination hq

private theorem term_bound {n d c : ℤ} {e f : ℕ}
    (hn : 1≤n) (hd : 1≤d) (hdn : d≤n)
    (hcn : c≤n) (hef : 1+e+(f-4)≤6) :
    c*n^e*d^f ≤ n^6*d^4 := by
  have hn0 : 0≤n := by omega
  have hd0 : 0≤d := by omega
  calc
    c*n^e*d^f ≤ n*n^e*d^f := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcn (pow_nonneg hn0 e))
        (pow_nonneg hd0 f)
    _ ≤ n*n^e*d^(4+(f-4)) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by omega)) (by positivity)
    _ = n*n^e*(d^4*d^(f-4)) := by rw [pow_add]
    _ ≤ n*n^e*(d^4*n^(f-4)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hdn _) (pow_nonneg hd0 4))
        (by positivity)
    _ = n^(1+e+(f-4))*d^4 := by rw [pow_add,pow_add,pow_one]; ring
    _ ≤ n^6*d^4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn hef) (pow_nonneg hd0 4)

private theorem signed_term {n h c : ℤ} {e f : ℕ}
    (hn : 1≤n) (hd : 1≤|h|) (hdn : |h|≤n)
    (hcn : |c|≤n) (hef : 1+e+(f-4)≤6) :
    |c*n^e*h^f| ≤ n^6*h^4 := by
  have hpow : |h|^4=h^4 := by
    rw [← abs_pow,abs_of_nonneg]
    positivity
  have hn0 : 0≤n := by omega
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hn0,← hpow]
  exact term_bound hn hd hdn hcn hef

/-- A genuine candidate lies more than a fourth-root scale from the square.
The estimate applies on both sides of the square and includes its equality case. -/
theorem fourth_power_gap {n h : ℤ} (hn : 2≤n) (hh : n^7+1 ∣ (n^2+h)^7+1) :
    n < 42*h^4 := by
  have hR := residue_dvd hh
  have hn0 : 0≤n := by omega
  have hN : 2<n^7+1 := by
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) hn 7
    norm_num at hb
    omega
  by_cases hz : h=0
  · subst h
    norm_num [residue] at hR
    have := Int.le_of_dvd (by norm_num : (0:ℤ)<2) hR
    omega
  by_contra! hbad
  have hd : 1≤|h| := by have := abs_pos.mpr hz; omega
  have hd4 : 1≤|h|^4 := one_le_pow₀ hd
  have hpow : |h|^4=h^4 := by
    rw [← abs_pow,abs_of_nonneg]
    positivity
  rw [hpow] at hd4
  have hn42 : 42≤n := by linarith
  have hd4' : |h|≤h^4 := by
    rw [← hpow]
    simpa only [pow_one] using (pow_le_pow_right₀ hd (by decide : 1≤4))
  have hdn : |h|≤n := by linarith
  have hn1 : 1≤n := by omega
  have h7 := abs_le.mp (signed_term (c:=1) (e:=0) (f:=7) hn1 hd hdn (by simp; omega) (by decide))
  have h6 := abs_le.mp (signed_term (c:=7) (e:=2) (f:=6) hn1 hd hdn (by norm_num; omega) (by decide))
  have h5 := abs_le.mp (signed_term (c:=21) (e:=4) (f:=5) hn1 hd hdn (by norm_num; omega) (by decide))
  have h3 := abs_le.mp (signed_term (c:=(-35)) (e:=1) (f:=3) hn1 hd hdn (by norm_num; omega) (by decide))
  have h2 := abs_le.mp (signed_term (c:=(-21)) (e:=3) (f:=2) hn1 hd hdn (by norm_num; omega) (by decide))
  have h1 := abs_le.mp (signed_term (c:=(-7)) (e:=5) (f:=1) hn1 hd hdn (by norm_num; omega) (by decide))
  have h0 := abs_le.mp (signed_term (c:=2) (e:=0) (f:=0) hn1 hd hdn (by norm_num; omega) (by decide))
  have hmass : 0<n^6*h^4 := mul_pos (by positivity) (by omega)
  have hRpos : 0<residue n h := by
    unfold residue
    nlinarith only [h7.1,h6.1,h5.1,h3.1,h2.1,h1.1,h0.1,hmass]
  have hRbound : residue n h≤42*n^6*h^4 := by
    unfold residue
    nlinarith only [h7.2,h6.2,h5.2,h3.2,h2.2,h1.2,h0.2]
  have hRsmall : residue n h<n^7+1 := by
    have hm := mul_le_mul_of_nonneg_left hbad (pow_nonneg hn0 6)
    nlinarith only [hm,hRbound]
  exact (not_le_of_gt hRsmall) (Int.le_of_dvd hRpos hR)

theorem candidate_fourth_power_gap {n m : ℤ} (hn : 2≤n) (hm : n^7+1 ∣ m^7+1) :
    n < 42*(m-n^2)^4 := by
  apply fourth_power_gap hn
  rwa [add_sub_cancel]

/-- The distance from the square is coprime to the odd part of the modulus. -/
theorem candidate_square_gcd_dvd_two {n m : ℤ} (hm : n^7+1 ∣ m^7+1) :
    (Int.gcd (n^7+1) (m-n^2):ℤ) ∣ 2 := by
  let h := m-n^2
  have hh : n^7+1 ∣ (n^2+h)^7+1 := by simpa [h] using hm
  have hd : (Int.gcd (n^7+1) h:ℤ) ∣ residue n h :=
    (Int.gcd_dvd_left _ _).trans (residue_dvd hh)
  have htail : h ∣ residue n h-2 := by
    refine ⟨h^6+7*n^2*h^5+21*n^4*h^4+35*n^6*h^3-35*n*h^2-21*n^3*h-7*n^5,?_⟩
    unfold residue
    ring
  have htwo := dvd_sub hd ((Int.gcd_dvd_right (n^7+1) h).trans htail)
  rwa [sub_sub_cancel] at htwo

end LittleMimir.A066023.SquareGap

namespace LittleMimir.A066023.LowerEndpoint

private def dividedDifference (n m : ℤ) : ℤ :=
  m^6 + m^5*n + m^4*n^2 + m^3*n^3 + m^2*n^4 + m*n^5 + n^6

private theorem divided_difference_identity (n m : ℤ) :
    m^7-n^7=(m-n)*dividedDifference n m := by
  unfold dividedDifference
  ring

private theorem divided_difference_upper {n m : ℤ} (hn : 0≤n) (hm : n < m) :
    dividedDifference n m < 7*m^6 := by
  obtain ⟨h,hh,rfl⟩ : ∃ h : ℤ, 0 < h ∧ m=n+h := ⟨m-n,by omega,by ring⟩
  unfold dividedDifference
  rw [←sub_pos]
  ring_nf
  positivity

/-- An all-scale restriction at the lower endpoint, weighted by exactly the
part of the original modulus common to the displacement. -/
theorem gap_gcd_lower_bound {n m : ℤ} (hn : 2≤n) (hm : n < m)
    (h : n^7+1∣m^7+1) : n^7+1 < 7*(Int.gcd (n^7+1) (m-n):ℤ)*m^6 := by
  let M := n^7+1
  let H := m-n
  let G : ℤ := Int.gcd M H
  let P := dividedDifference n m
  have hnPos : 0 < n := by omega
  have hmPos : 0 < m := by omega
  have hM : 0 < M := by dsimp [M]; positivity
  have hG : 0 < G := by
    change 0 < ((Int.gcd M H : ℕ) : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left H hM.ne'
  have hP : 0 < P := by dsimp [P,dividedDifference]; positivity
  have hHP : M∣H*P := by
    change n^7+1∣(m-n)*dividedDifference n m
    rw [←divided_difference_identity]
    have hd := dvd_sub h (dvd_refl (n^7+1))
    rwa [show m^7+1-(n^7+1)=m^7-n^7 by ring] at hd
  have hGP : M∣G*P := by
    have hBezout := Int.gcd_eq_gcd_ab M H
    change G=M*Int.gcdA M H+H*Int.gcdB M H at hBezout
    rw [hBezout,show (M*Int.gcdA M H+H*Int.gcdB M H)*P =
      M*(Int.gcdA M H*P)+Int.gcdB M H*(H*P) by ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hHP _)
  have hlo : M≤G*P := Int.le_of_dvd (by positivity) hGP
  have hhi := mul_lt_mul_of_pos_left (divided_difference_upper hnPos.le hm) hG
  change M < 7*G*m^6
  change G*P < G*(7*m^6) at hhi
  nlinarith only [hlo,hhi]

/-- The quotient and its positive index in unshifted scaled coordinates.
Below the square, the index lies strictly below the seventh power of the
reduced denominator and the quotient is bracketed by successive integers. -/
theorem below_square_chart {n m d a b : ℤ} (hn : 2≤n) (hm : n < m) (hsq : m < n^2)
    (hd : 0 < d) (hN : n=d*a) (hM : m=d*b) (hDiv : n^7+1∣m^7+1) :
    ∃ k j : ℤ, m^7+1=(n^7+1)*k ∧ k=1+d^7*j ∧
      0 < j ∧ j < a^7 ∧ b^7-j*n^7=a^7+j ∧
      k*n^7 < m^7 ∧ m^7 < (k+1)*n^7 ∧ d*n < m := by
  obtain ⟨k,hk⟩ := hDiv
  have hnPos : 0 < n := by omega
  have hmPos : 0 < m := by omega
  have ha : 0 < a := (mul_pos_iff_of_pos_left hd).mp (hN ▸ hnPos)
  have hd7 : 0 < d^7 := by positivity
  have hn7 : 0 < n^7 := by positivity
  have hn71 : 1≤n^7 := by simpa using (one_le_pow₀ (by omega : (1:ℤ)≤n) : 1≤n^7)
  have hM7 : n^7 < m^7 := pow_lt_pow_left₀ hm hnPos.le (by decide)
  have hklo : 1 < k := by
    by_contra! hbad
    have hmul := mul_le_mul_of_nonneg_left hbad (show 0≤n^7+1 by positivity)
    nlinarith only [hk,hM7,hmul]
  have hPowUpper : m^7 < (n^2)^7 := pow_lt_pow_left₀ hsq hmPos.le (by decide)
  have hkhi : k < n^7 := by
    by_contra! hbad
    have hmul := mul_le_mul_of_nonneg_left hbad (show 0≤n^7+1 by positivity)
    nlinarith only [hk,hPowUpper,hmul,hn71]
  let j := b^7-a^7*k
  have hkIndex : k=1+d^7*j := by
    have h := hk
    rw [hN,hM,mul_pow,mul_pow] at h
    dsimp [j]
    linear_combination -h
  have hjlo : 0 < j := (mul_pos_iff_of_pos_left hd7).mp (by linarith only [hkIndex,hklo])
  have hnScale : n^7=d^7*a^7 := by rw [hN,mul_pow]
  have hjhi : j < a^7 := lt_of_mul_lt_mul_left
    (show d^7*j < d^7*a^7 by linarith only [hnScale,hkhi,hkIndex]) hd7.le
  have hForm : b^7-j*n^7=a^7+j := by
    have hJ : j=b^7-a^7*k := rfl
    linear_combination -hJ+a^7*hkIndex-j*hnScale
  have hK1 : k*n^7 < m^7 := by nlinarith only [hk,hklo]
  have hK2 : m^7 < (k+1)*n^7 := by nlinarith only [hk,hkhi]
  have hScale : d*n < m := by
    by_contra! hDN
    have hP := pow_le_pow_left₀ hmPos.le hDN 7
    rw [mul_pow] at hP
    have hj1 : 1≤j := by omega
    have hDj := mul_le_mul_of_nonneg_left hj1 hd7.le
    have hDk : d^7 < k := by linarith only [hDj,hkIndex]
    have hLower := mul_lt_mul_of_pos_right hDk hn7
    nlinarith only [hP,hLower,hK1]
  exact ⟨k,j,hk,hkIndex,hjlo,hjhi,hForm,hK1,hK2,hScale⟩

/-- In particular no below-square candidate is an integer multiple of the base. -/
theorem no_multiple_below_square {n m : ℤ} (hn : 2≤n) (hm : n < m) (hsq : m < n^2)
    (hDiv : n^7+1∣m^7+1) : ¬n∣m := by
  rintro ⟨b,hb⟩
  obtain ⟨_,j,_,_,hjlo,hjhi,_,_,_,_⟩ := below_square_chart hn hm hsq
    (d := n) (a := 1) (by omega) (by ring) hb hDiv
  norm_num at hjhi
  omega

private theorem next_seventh_lower {x : ℤ} (hx : 0≤x) :
    7*x^6 ≤ (x+1)^7-x^7 := by
  rw [←sub_nonneg]
  ring_nf
  positivity

/-- When the reduced denominator is small relative to the common scale,
a perfect seventh power cannot be the positive index. -/
theorem index_not_perfect_seventh {n d a b j : ℤ} (hn : 2≤n) (hd : 0 < d)
    (hN : n=d*a) (hb : 0 < b) (hsmall : a≤3*d^6) (hj : 0 < j) (hjhi : j < a^7)
    (hForm : b^7-j*n^7=a^7+j) : ¬∃ s : ℕ, j=(s:ℤ)^7 := by
  rintro ⟨s,hs⟩
  have ha : 0 < a := (mul_pos_iff_of_pos_left hd).mp (hN ▸ (show 0 < n by omega))
  have hsPos : (0:ℤ) < s := by
    have h0 : s≠0 := by rintro rfl; norm_num at hs; omega
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hsn : n≤(s:ℤ)*n := by
    nlinarith only [mul_nonneg (show 0≤(s:ℤ)-1 by omega) (show 0≤n by omega)]
  have hsn0 : 0≤(s:ℤ)*n := by positivity
  rw [hs,←mul_pow] at hForm
  have hdiff : ((s:ℤ)*n)^7 < b^7 := by
    have ha7 : 0 < a^7 := by positivity
    nlinarith only [hForm,ha7,show 0 < (s:ℤ)^7 by positivity]
  have hNext : (s:ℤ)*n+1≤b := by
    by_contra! hbad
    have hLE := pow_le_pow_left₀ hb.le (show b≤(s:ℤ)*n by omega) 7
    exact (not_lt_of_ge hLE) hdiff
  have hLift := pow_le_pow_left₀ (show 0≤(s:ℤ)*n+1 by omega) hNext 7
  have hStep := next_seventh_lower hsn0
  have hSn6 := pow_le_pow_left₀ (show 0≤n by omega) hsn 6
  have hScale := mul_le_mul_of_nonneg_right hsmall (show 0≤a^6 by positivity)
  have hN6 : n^6=d^6*a^6 := by rw [hN,mul_pow]
  have hN6Pos : 0 < n^6 := by positivity
  nlinarith only [hForm,hLift,hStep,hSn6,hScale,hN6,hN6Pos,hjhi,hs]

end LittleMimir.A066023.LowerEndpoint

namespace LittleMimir.A066023.LowerEndpoint

theorem reduced_index_coprime {n a b j : ℤ} (hcop : IsCoprime a b)
    (hForm : b^7-j*n^7=a^7+j) : IsCoprime (a*b) j := by
  obtain ⟨x,y,hxy⟩ := (show IsCoprime (a^7) (b^7) from hcop.pow_left.pow_right)
  have hA : IsCoprime (a^7) j :=
    ⟨x+y,y*(1+n^7),by linear_combination hxy-y*hForm⟩
  have hB : IsCoprime (b^7) j :=
    ⟨x+y,-x*(1+n^7),by linear_combination hxy+x*hForm⟩
  exact (hA.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 7≠0))).mul_left
    (hB.of_isCoprime_of_dvd_left (dvd_pow_self b (by decide : 7≠0)))

end LittleMimir.A066023.LowerEndpoint

namespace LM.OeisA066023

theorem quadratic_gap_remainder (n h : ℤ) :
    (h + 3 * n ^ 3) * ((n ^ 3 - h) ^ 7 + 1) =
      (n ^ 7 + 1) * (3 * n ^ 17 - 20 * n ^ 14 * h + 56 * n ^ 11 * h ^ 2 -
        3 * n ^ 10 - 84 * n ^ 8 * h ^ 3 + 20 * n ^ 7 * h +
        70 * n ^ 5 * h ^ 4 - 56 * n ^ 4 * h ^ 2 + 3 * n ^ 3 -
        28 * n ^ 2 * h ^ 5 + 84 * n * h ^ 3 - 20 * h) +
      (21 * h - h ^ 8 - 84 * n * h ^ 3 + 28 * n ^ 2 * h ^ 5 +
        4 * n ^ 3 * h ^ 7 + 56 * n ^ 4 * h ^ 2 - 70 * (n ^ 5 * h ^ 4)) := by
  ring

theorem universal_quadratic_gap (n h : ℤ) (hh : 0 < h)
    (hd : n ^ 7 + 1 ∣ (n ^ 3 - h) ^ 7 + 1) :
    n < 9 * h ^ 2 := by
  by_contra! hlarge
  have hh1 : 1 ≤ h := by omega
  have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh1
  have hn9 : 9 ≤ n := by omega
  have hn : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hsquare : h ^ 2 ≤ n := by omega
  have hhhn : h ≤ n := (by
    rw [pow_two]
    exact le_mul_of_one_le_right hh.le hh1 : h ≤ h ^ 2).trans hsquare
  have hN3 : n ≤ n ^ 3 := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one]
    exact le_mul_of_one_le_right hn.le (one_le_pow₀ hn1)
  have hN5 : n ^ 2 ≤ n ^ 5 := by
    rw [show (5 : ℕ) = 2 + 3 by norm_num, pow_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn1)
  let B : ℤ := n ^ 5 * h ^ 4
  let S : ℤ := 21 * h - h ^ 8 - 84 * n * h ^ 3 + 28 * n ^ 2 * h ^ 5 +
      4 * n ^ 3 * h ^ 7 + 56 * n ^ 4 * h ^ 2 - 70 * B
  have hBp : 0 < B := by dsimp [B]; positivity
  have h1pos : h ≤ B := by
    have hd14 : h ≤ h ^ 4 := by
      rw [show (4 : ℕ) = 1 + 3 by norm_num, pow_add, pow_one]
      exact le_mul_of_one_le_right hh.le (one_le_pow₀ hh1)
    calc
      h ≤ h ^ 4 := hd14
      _ ≤ 1 * h ^ 4 := by ring_nf; exact le_refl _
      _ ≤ B := by dsimp [B]; gcongr; exact one_le_pow₀ hn1
  have h2pos : n ^ 2 * h ^ 5 ≤ B := by
    calc
      n ^ 2 * h ^ 5 = (n ^ 2 * h ^ 4) * h := by ring
      _ ≤ (n ^ 2 * h ^ 4) * n ^ 3 := by gcongr; exact hhhn.trans hN3
      _ = B := by dsimp [B]; ring
  have h3pos : n ^ 3 * h ^ 7 ≤ B := by
    have h3 : h ^ 3 ≤ n ^ 2 := by
      rw [pow_succ h 2, pow_two n]
      gcongr
    calc
      n ^ 3 * h ^ 7 = (n ^ 3 * h ^ 4) * h ^ 3 := by ring
      _ ≤ (n ^ 3 * h ^ 4) * n ^ 2 := by gcongr
      _ = B := by dsimp [B]; ring
  have h4pos : 56 * n ^ 4 * h ^ 2 ≤ 7 * B := by
    have h8 : 8 ≤ n * h ^ 2 := (by omega : 8 ≤ n).trans
      (le_mul_of_one_le_right hn.le hh2)
    calc
      56 * n ^ 4 * h ^ 2 = (7 * n ^ 4 * h ^ 2) * 8 := by ring
      _ ≤ (7 * n ^ 4 * h ^ 2) * (n * h ^ 2) := by gcongr
      _ = 7 * B := by dsimp [B]; ring
  have hSneg : S < 0 := by
    dsimp [S]
    linarith [show 0 ≤ h ^ 8 by positivity, show 0 ≤ 84 * n * h ^ 3 by positivity]
  have h1neg : h ^ 8 ≤ B := by
    have h4 : h ^ 4 ≤ n ^ 2 := by
      rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]
      gcongr
    calc
      h ^ 8 = h ^ 4 * h ^ 4 := by ring
      _ ≤ n ^ 5 * h ^ 4 := by gcongr; exact h4.trans hN5
      _ = B := rfl
  have h2neg : 84 * n * h ^ 3 < 10 * B := by
    have hn4 : 9 ^ 4 ≤ n ^ 4 := by gcongr
    have hn4h : n ^ 4 ≤ n ^ 4 * h := le_mul_of_one_le_right (by positivity) hh1
    have hbound : 84 < 10 * (n ^ 4 * h) := by norm_num at hn4; omega
    calc
      84 * n * h ^ 3 = (n * h ^ 3) * 84 := by ring
      _ < (n * h ^ 3) * (10 * (n ^ 4 * h)) := by gcongr
      _ = 10 * B := by dsimp [B]; ring
  have hSmax : -S < 81 * B := by
    dsimp [S]
    linarith [show 0 ≤ 21 * h by positivity, show 0 ≤ 28 * n ^ 2 * h ^ 5 by positivity,
      show 0 ≤ 4 * n ^ 3 * h ^ 7 by positivity, show 0 ≤ 56 * n ^ 4 * h ^ 2 by positivity]
  have hBmax : 81 * B ≤ n ^ 7 := by
    have hh4 : (9 * h ^ 2) ^ 2 ≤ n ^ 2 := by gcongr
    calc
      81 * B = n ^ 5 * (9 * h ^ 2) ^ 2 := by dsimp [B]; ring
      _ ≤ n ^ 5 * n ^ 2 := by gcongr
      _ = n ^ 7 := by ring
  have hsdiv : n ^ 7 + 1 ∣ S := by
    have hdiv := dvd_mul_of_dvd_right hd (h + 3 * n ^ 3)
    rw [quadratic_gap_remainder] at hdiv
    dsimp [S, B]
    exact (dvd_add_right (dvd_mul_right _ _)).mp hdiv
  have habs : |S| < n ^ 7 + 1 := by rw [abs_of_neg hSneg]; omega
  exact (ne_of_lt hSneg) (Int.eq_zero_of_abs_lt_dvd hsdiv habs)

theorem universal_quadratic_gap_nat (n m : ℕ) (hlt : m < n ^ 3)
    (hd : n ^ 7 + 1 ∣ m ^ 7 + 1) :
    n < 9 * (n ^ 3 - m) ^ 2 := by
  have hh : 0 < ((n : ℤ) ^ 3 - (m : ℤ)) :=
    sub_pos.mpr (by exact_mod_cast hlt)
  have hd' : (n : ℤ) ^ 7 + 1 ∣ (m : ℤ) ^ 7 + 1 := by exact_mod_cast hd
  have hm : (n : ℤ) ^ 3 - ((n : ℤ) ^ 3 - (m : ℤ)) = (m : ℤ) := by ring
  rw [← hm] at hd'
  have hb := universal_quadratic_gap (n : ℤ) ((n : ℤ) ^ 3 - (m : ℤ)) hh hd'
  have hcast : ((n ^ 3 - m : ℕ) : ℤ) = (n : ℤ) ^ 3 - (m : ℤ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow]
  rw [← hcast] at hb
  exact_mod_cast hb


end LM.OeisA066023

namespace LM.OeisA066023

theorem gap_remainder (n h : ℤ) :
    (-10 + n * h ^ 2 + 7 * n ^ 4 * h) * ((n ^ 3 - h) ^ 7 + 1) =
      (n ^ 7 + 1) *
        (7 * n ^ 18 * h - 48 * n ^ 15 * h ^ 2 - 10 * n ^ 14 +
          140 * n ^ 12 * h ^ 3 + 63 * n ^ 11 * h - 224 * n ^ 9 * h ^ 4 -
          162 * n ^ 8 * h ^ 2 + 10 * n ^ 7 + 210 * n ^ 6 * h ^ 5 +
          210 * n ^ 5 * h ^ 3 - 63 * n ^ 4 * h - 112 * n ^ 3 * h ^ 6 -
          126 * n ^ 2 * h ^ 4 + 162 * n * h ^ 2 + 28 * h ^ 7 - 10) +
      (-18 * h ^ 7 - 161 * n * h ^ 2 - n * h ^ 9 + 126 * n ^ 2 * h ^ 4 +
        42 * n ^ 3 * h ^ 6 + 70 * n ^ 4 * h - 210 * (n ^ 5 * h ^ 3)) := by
  ring

theorem universal_cube_gap (n h : ℤ) (hn : 0 < n) (hh : 0 < h)
    (hd : n ^ 7 + 1 ∣ (n ^ 3 - h) ^ 7 + 1) :
    n ^ 2 < 256 * h ^ 3 := by
  by_contra! hlarge
  have hn1 : 1 ≤ n := by omega
  have hh1 : 1 ≤ h := by omega
  have hhh : h ≤ h ^ 3 := by
    calc
      h = h * 1 := by ring
      _ ≤ h * h ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hh1) hh.le
      _ = h ^ 3 := by ring
  have h16 : 16 ≤ n := by
    by_contra! hsmall
    have h15 : n ≤ 15 := by omega
    have hn225 : n ^ 2 ≤ 15 ^ 2 := by gcongr
    have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh1
    norm_num at hn225
    omega
  have hh3 : h ^ 3 ≤ n ^ 2 := by omega
  have h6n4 : h ^ 6 ≤ n ^ 4 := by
    calc
      h ^ 6 = (h ^ 3) ^ 2 := by ring
      _ ≤ (n ^ 2) ^ 2 := by gcongr
      _ = n ^ 4 := by ring
  let B : ℤ := n ^ 5 * h ^ 3
  let S : ℤ := -18 * h ^ 7 - 161 * n * h ^ 2 - n * h ^ 9 +
    126 * n ^ 2 * h ^ 4 + 42 * n ^ 3 * h ^ 6 + 70 * n ^ 4 * h - 210 * B
  have hBp : 0 < B := by dsimp [B]; positivity
  have h1pos : 126 * n ^ 2 * h ^ 4 ≤ 63 * B := by
    have h2h : 2 * h ≤ n ^ 3 := calc
      2 * h ≤ n ^ 2 := by omega
      _ ≤ n ^ 3 := by
        rw [pow_succ n 2]
        exact le_mul_of_one_le_right (by positivity) hn1
    calc
      126 * n ^ 2 * h ^ 4 = (63 * n ^ 2 * h ^ 3) * (2 * h) := by ring
      _ ≤ (63 * n ^ 2 * h ^ 3) * n ^ 3 := by gcongr
      _ = 63 * B := by dsimp [B]; ring
  have h2pos : n ^ 3 * h ^ 6 ≤ B := by
    calc
      n ^ 3 * h ^ 6 = (n ^ 3 * h ^ 3) * h ^ 3 := by ring
      _ ≤ (n ^ 3 * h ^ 3) * n ^ 2 := by gcongr
      _ = B := by dsimp [B]; ring
  have h3pos : n ^ 4 * h ≤ B := by
    dsimp [B]
    have hn45 : n ^ 4 ≤ n ^ 5 := by
      rw [pow_succ n 4]
      exact le_mul_of_one_le_right (by positivity) hn1
    gcongr
  have hSneg : S < 0 := by
    dsimp [S]
    linarith [show 0 ≤ 18 * h ^ 7 by positivity,
      show 0 ≤ 161 * n * h ^ 2 by positivity,
      show 0 ≤ n * h ^ 9 by positivity]
  have h1neg : h ^ 7 ≤ B := by
    have h46 : h ^ 4 ≤ h ^ 6 := by
      rw [show 6 = 4 + 2 by norm_num, pow_add]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh1)
    have hn45 : n ^ 4 ≤ n ^ 5 := by
      rw [pow_succ n 4]
      exact le_mul_of_one_le_right (by positivity) hn1
    calc
      h ^ 7 = h ^ 3 * h ^ 4 := by ring
      _ ≤ h ^ 3 * n ^ 5 := by gcongr; exact h46.trans (h6n4.trans hn45)
      _ = B := by dsimp [B]; ring
  have h2neg : 161 * n * h ^ 2 ≤ B := by
    have hn4 : 161 ≤ n ^ 4 := by
      have hh16 : 16 ^ 4 ≤ n ^ 4 := by gcongr
      norm_num at hh16
      omega
    have hn4h : 161 ≤ n ^ 4 * h :=
      hn4.trans (le_mul_of_one_le_right (by positivity) hh1)
    calc
      161 * n * h ^ 2 = (n * h ^ 2) * 161 := by ring
      _ ≤ (n * h ^ 2) * (n ^ 4 * h) := by gcongr
      _ = B := by dsimp [B]; ring
  have h3neg : n * h ^ 9 ≤ B := by
    calc
      n * h ^ 9 = (n * h ^ 3) * h ^ 6 := by ring
      _ ≤ (n * h ^ 3) * n ^ 4 := by gcongr
      _ = B := by dsimp [B]; ring
  have hSmax : -S < 256 * B := by
    dsimp [S]
    linarith [show 0 ≤ 126 * n ^ 2 * h ^ 4 by positivity,
      show 0 ≤ 42 * n ^ 3 * h ^ 6 by positivity,
      show 0 ≤ 70 * n ^ 4 * h by positivity]
  have hBmax : 256 * B ≤ n ^ 7 := calc
    256 * B = n ^ 5 * (256 * h ^ 3) := by dsimp [B]; ring
    _ ≤ n ^ 5 * n ^ 2 := by gcongr
    _ = n ^ 7 := by ring
  have hsdiv : n ^ 7 + 1 ∣ S := by
    have hdiv := dvd_mul_of_dvd_right hd (-10 + n * h ^ 2 + 7 * n ^ 4 * h)
    rw [gap_remainder] at hdiv
    dsimp [S, B]
    exact (dvd_add_right (dvd_mul_right _ _)).mp hdiv
  have habs : |S| < n ^ 7 + 1 := by
    rw [abs_of_neg hSneg]
    omega
  exact (ne_of_lt hSneg) (Int.eq_zero_of_abs_lt_dvd hsdiv habs)

theorem universal_cube_gap_nat (n m : ℕ) (hn : 0 < n) (hlt : m < n ^ 3)
    (hd : n ^ 7 + 1 ∣ m ^ 7 + 1) :
    n ^ 2 < 256 * (n ^ 3 - m) ^ 3 := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hh : 0 < ((n : ℤ) ^ 3 - (m : ℤ)) :=
    sub_pos.mpr (by exact_mod_cast hlt)
  have hd' : (n : ℤ) ^ 7 + 1 ∣ (m : ℤ) ^ 7 + 1 := by exact_mod_cast hd
  have hm : (n : ℤ) ^ 3 - ((n : ℤ) ^ 3 - (m : ℤ)) = (m : ℤ) := by ring
  rw [← hm] at hd'
  have hb := universal_cube_gap (n : ℤ) ((n : ℤ) ^ 3 - (m : ℤ)) hn' hh hd'
  have hcast : ((n ^ 3 - m : ℕ) : ℤ) = (n : ℤ) ^ 3 - (m : ℤ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow]
  rw [← hcast] at hb
  exact_mod_cast hb


end LM.OeisA066023

namespace LittleMimir.A066023.CubeGCD

private def first {R : Type*} [CommRing R] (n h : R) : R :=
  -18 * h^7 - 161 * n * h^2 - n * h^9 + 126 * n^2 * h^4 +
    42 * n^3 * h^6 + 70 * n^4 * h - 210 * n^5 * h^3

private def second {R : Type*} [CommRing R] (n h : R) : R :=
  -1351 * h^2 + h^9 + 378 * n * h^4 + 30 * n^2 * h^6 +
    938 * n^3 * h - 1050 * n^4 * h^3 - 378 * n^6

private theorem dvd_remainders (n h : ℤ) (hd : n^7+1 ∣ (n^3-h)^7+1) :
    n^7+1 ∣ first n h ∧ n^7+1 ∣ h * second n h := by
  let N := n^7+1
  let R := -h^7 + 21*n*h^2 - 35*n^2*h^4 + 7*n^3*h^6 -
    7*n^4*h + 35*n^5*h^3 - 21*n^6*h^5
  have hR : N ∣ R := by
    have hEq : (n^3-h)^7+1 =
        N * (1-n^7+n^14+7*n^4*(1-n^7)*h+21*n*(n^7-1)*h^2-
          35*n^5*h^3+35*n^2*h^4)+R := by dsimp [N, R]; ring
    rw [hEq] at hd
    exact (dvd_add_right (dvd_mul_right N _)).mp hd
  constructor
  · have he : (-10+n*h^2+7*n^4*h)*R =
        N * (28*h^7-49*n*h^2+245*n^2*h^4-147*n^3*h^6)+first n h := by
      dsimp [N, R, first]; ring
    have hm := hR.mul_left (-10+n*h^2+7*n^4*h)
    rw [he] at hm
    exact (dvd_add_right (dvd_mul_right N _)).mp hm
  · have he : (-h^3+54*n^2-7*n^3*h^2-28*n^6*h)*R =
        N * (1351*h^3-399*n*h^5-49*n^2*h^7+196*n^3*h^2-
          980*n^4*h^4+588*n^5*h^6)+h*second n h := by
      dsimp [N, R, second]; ring
    have hm := hR.mul_left (-h^3+54*n^2-7*n^3*h^2-28*n^6*h)
    rw [he] at hm
    exact (dvd_add_right (dvd_mul_right N _)).mp hm

private def P (t : ℚ) : ℚ := t^3 + 30*t^2 - 1050*t - 378
private def Q (t : ℚ) : ℚ := -t^3 + 42*t^2 - 210*t

private theorem P_mono {a b : ℚ} (ha : 20 ≤ a) (hab : a ≤ b) : P a ≤ P b := by
  have hb : 20 ≤ b := ha.trans hab
  have ha2 : 400 ≤ a^2 := by nlinarith only [mul_nonneg (show 0 ≤ a-20 by linarith) (show 0 ≤ a+20 by linarith)]
  have hb2 : 400 ≤ b^2 := by nlinarith only [mul_nonneg (show 0 ≤ b-20 by linarith) (show 0 ≤ b+20 by linarith)]
  have hab2 : 400 ≤ a*b := by nlinarith only [ha, hb, mul_nonneg (show 0 ≤ a-20 by linarith) (show 0 ≤ b-20 by linarith)]
  have hfac : 0 ≤ b^2+a*b+a^2+30*(a+b)-1050 := by linarith only [ha2, hb2, hab2, ha, hb]
  have h := mul_nonneg (sub_nonneg.mpr hab) hfac
  unfold P
  nlinarith only [h]

private theorem Q_mono {a b : ℚ} (ha : 20 ≤ a) (hab : a ≤ b) (hb : b ≤ 21) : Q a ≤ Q b := by
  have ha' := hab.trans hb
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha2 : a^2 ≤ 441 := by
    have h := pow_le_pow_left₀ ha0 ha' 2
    norm_num at h
    exact h
  have hb2 : b^2 ≤ 441 := by
    have h := pow_le_pow_left₀ hb0 hb 2
    norm_num at h
    exact h
  have hab2 : a*b ≤ 441 := by nlinarith only [mul_le_mul ha' hb hb0 (show (0:ℚ) ≤ 21 by norm_num)]
  have hfac : 0 ≤ -(b^2+a*b+a^2)+42*(a+b)-210 := by linarith only [ha2, hb2, hab2, ha, hab]
  have h := mul_nonneg (sub_nonneg.mpr hab) hfac
  unfold Q
  nlinarith only [h]

private theorem no_zero_scaled {t r s z : ℚ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1/1000000) (hrst : r^3 = t*s)
    (hP : P t + (938*r*s^2+378*r^4*s-1351*r^2*s^4) = 0)
    (hQ : Q t + (70*r*s^2+126*r^4*s-18*r^7-161*r^2*s^4) = (1+s^7)*z) :
    4841 < z ∧ z < 4842 := by
  have hrr2 : r^2 ≤ 1 := by simpa using (pow_le_pow_left₀ hr hr1 2)
  have hrr4 : r^4 ≤ 1 := by simpa using (pow_le_pow_left₀ hr hr1 4)
  have hss2 := pow_le_pow_left₀ hs hs1 2
  have hss4 := pow_le_pow_left₀ hs hs1 4
  have heup : 938*r*s^2+378*r^4*s-1351*r^2*s^4 < 1/1000 := by
    have h1 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right hrr4 hs
    have h3 : 0 ≤ r^2*s^4 := by positivity
    norm_num at hss2 ⊢
    nlinarith only [h1, h2, h3, hss2, hs1]
  have helo : -(1/1000) < 938*r*s^2+378*r^4*s-1351*r^2*s^4 := by
    have h1 : 0 ≤ r*s^2 := by positivity
    have h2 : 0 ≤ r^4*s := by positivity
    have h3 := mul_le_mul_of_nonneg_right hrr2 (show 0 ≤ s^4 by positivity)
    norm_num at hss4 ⊢
    nlinarith only [h1, h2, h3, hss4]
  have htlo : 20 ≤ t := by
    by_contra! hlt
    have ht2 : t^2 ≤ 400 := by
      have h := pow_le_pow_left₀ ht hlt.le 2
      norm_num at h
      exact h
    have h := mul_nonpos_of_nonneg_of_nonpos ht (show t^2+30*t-1050 ≤ 0 by linarith only [ht2, hlt])
    unfold P at hP
    nlinarith only [hP, heup, h]
  have hthi : t ≤ 21 := by
    by_contra! hlt
    have hh := P_mono (a := 21) (by norm_num) hlt.le
    norm_num [P] at hh hP
    linarith only [hP, helo, hh]
  have hlo : 209587/10000 ≤ t := by
    by_contra! hlt
    have hh := P_mono htlo hlt.le
    norm_num [P] at hh hP
    linarith only [hP, heup, hh]
  have hhi : t ≤ 209589/10000 := by
    by_contra! hlt
    have hh := P_mono (a := 209589/10000) (by norm_num) hlt.le
    norm_num [P] at hh hP
    linarith only [hP, helo, hh]
  have hr7 : r^7 ≤ 441*s^2 := by
    have h1 := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ r^6 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hthi hs
    have h3 := pow_le_pow_left₀ (show 0 ≤ t*s by positivity) h2 2
    nlinarith only [h1, h3, congrArg (fun x : ℚ => x^2) hrst]
  have qlo := Q_mono (by norm_num : (20:ℚ) ≤ 209587/10000) hlo hthi
  have qhi := Q_mono htlo hhi (by norm_num : (209589/10000:ℚ) ≤ 21)
  norm_num [Q] at qlo qhi
  unfold Q at hQ
  have hlow : 48414/10 < (1+s^7)*z := by
    have h1 : 0 ≤ r*s^2 := by positivity
    have h2 : 0 ≤ r^4*s := by positivity
    have h3 := mul_le_mul_of_nonneg_right hrr2 (show 0 ≤ s^4 by positivity)
    norm_num at hss2 hss4
    nlinarith only [hQ, qlo, h1, h2, h3, hr7, hss2, hss4]
  have hhigh : (1+s^7)*z < 48415/10 := by
    have h1 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right hrr4 hs
    have h3 : 0 ≤ r^7 := by positivity
    have h4 : 0 ≤ r^2*s^4 := by positivity
    norm_num at hss2
    nlinarith only [hQ, qhi, h1, h2, h3, h4, hss2, hs1]
  constructor
  · by_contra! hlt
    have hsmall := pow_le_pow_left₀ hs hs1 7
    have hmul := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 1+s^7 by positivity)
    norm_num at hsmall
    nlinarith only [hlow, hsmall, hmul]
  · by_contra! hlt
    have hmul := mul_nonneg (show 0 ≤ s^7 by positivity) (show 0 ≤ z by linarith)
    nlinarith only [hhigh, hlt, hmul]

private theorem second_ne_zero {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 ≤ h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ first n h) : second n h ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := hd
  have hnq : (1000000:ℚ) ≤ n := by exact_mod_cast hn
  have hhq : (0:ℚ) ≤ h := by exact_mod_cast hh
  have hhnq : (h:ℚ) ≤ n := by exact_mod_cast hhn
  have hn0 : (0:ℚ) < n := by linarith
  have hnz := hn0.ne'
  have hqz : second (n:ℚ) (h:ℚ) = 0 := by
    unfold second at hz ⊢
    exact_mod_cast hz
  have hqk : first (n:ℚ) (h:ℚ) = ((n:ℚ)^7+1)*(k:ℚ) := by
    unfold first at hk ⊢
    exact_mod_cast hk
  let r : ℚ := h/n
  let s : ℚ := 1/n
  let t : ℚ := (h:ℚ)^3/(n:ℚ)^2
  have hr0 : 0 ≤ r := div_nonneg hhq hn0.le
  have hr1 : r ≤ 1 := (div_le_one hn0).mpr hhnq
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1/1000000 := by
    dsimp [s]
    exact one_div_le_one_div_of_le (by norm_num) hnq
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hrst : r^3 = t*s := by dsimp [r,s,t]; field_simp
  have hp : P t+(938*r*s^2+378*r^4*s-1351*r^2*s^4) = 0 := calc
    _ = second (n:ℚ) (h:ℚ)/(n:ℚ)^6 := by dsimp [P,t,r,s,second]; field_simp; ring
    _ = 0 := by rw [hqz, zero_div]
  have hq : Q t+(70*r*s^2+126*r^4*s-18*r^7-161*r^2*s^4) = (1+s^7)*(k:ℚ) := calc
    _ = first (n:ℚ) (h:ℚ)/(n:ℚ)^7 := by dsimp [Q,t,r,s,first]; field_simp; ring
    _ = _ := by rw [hqk]; dsimp [s]; field_simp
  obtain ⟨hlo,hhi⟩ := no_zero_scaled ht0 hr0 hr1 hs0 hs1 hrst hp hq
  have hl : 4841 < k := by exact_mod_cast hlo
  have hu : k < 4842 := by exact_mod_cast hhi
  omega

private theorem second_abs_le {n h : ℤ} (hn : 1 ≤ n) (hh : 0 ≤ h) (hhn : h ≤ n) :
    |second n h| ≤ 2779 * max (n^6) (h^9) := by
  let M := max (n^6) (h^9)
  have hn0 : 0 ≤ n := by omega
  have hn6 : n^6 ≤ M := le_max_left _ _
  have hh9 : h^9 ≤ M := le_max_right _ _
  have h2 : h^2 ≤ M := ((pow_le_pow_left₀ hh hhn 2).trans (pow_le_pow_right₀ hn (by decide))).trans hn6
  have h4 : n*h^4 ≤ M := by
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhn 4) hn0
    have h5 : n^5 ≤ n^6 := pow_le_pow_right₀ hn (by decide)
    exact (show n*h^4 ≤ n^6 by nlinarith only [hmul,h5]).trans hn6
  have h3 : n^3*h ≤ M := by
    have hmul := mul_le_mul_of_nonneg_left hhn (show 0 ≤ n^3 by positivity)
    have h4' : n^4 ≤ n^6 := pow_le_pow_right₀ hn (by decide)
    exact (show n^3*h ≤ n^6 by nlinarith only [hmul,h4']).trans hn6
  have h56 : n^2*h^6 ≤ M ∧ n^4*h^3 ≤ M := by
    by_cases hc : h^3 ≤ n^2
    · have hc2 := pow_le_pow_left₀ (show 0 ≤ h^3 by positivity) hc 2
      have hmul1 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg n)
      have hmul2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ n^4 by positivity)
      exact ⟨(show n^2*h^6 ≤ n^6 by nlinarith only [hmul1]).trans hn6,
        (show n^4*h^3 ≤ n^6 by nlinarith only [hmul2]).trans hn6⟩
    · have hc' := le_of_not_ge hc
      have hc2 := pow_le_pow_left₀ (sq_nonneg n) hc' 2
      have hmul1 := mul_le_mul_of_nonneg_right hc' (show 0 ≤ h^6 by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ h^3 by positivity)
      exact ⟨(show n^2*h^6 ≤ h^9 by nlinarith only [hmul1]).trans hh9,
        (show n^4*h^3 ≤ h^9 by nlinarith only [hmul2]).trans hh9⟩
  have b2 : 0 ≤ h^2 := by positivity
  have b9 : 0 ≤ h^9 := by positivity
  have b4 : 0 ≤ n*h^4 := by positivity
  have b6 : 0 ≤ n^2*h^6 := by positivity
  have b3 : 0 ≤ n^3*h := by positivity
  have b43 : 0 ≤ n^4*h^3 := by positivity
  have bn6 : 0 ≤ n^6 := by positivity
  change |second n h| ≤ 2779*M
  unfold second
  exact abs_le.mpr ⟨by nlinarith only [h2,h56.2,hn6,b9,b4,b6,b3],
    by nlinarith only [hh9,h4,h56.1,h3,b2,b43,bn6,hn6]⟩

private def phi {R : Type*} [CommRing R] (n : R) : R :=
  n^6-n^5+n^4-n^3+n^2-n+1

private theorem phi_odd (n : ℤ) : Odd (phi n) := by
  apply Int.not_even_iff_odd.mp
  intro hev
  have hz : ∀ x : ZMod 2, phi x ≠ 0 := by decide
  apply hz n
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi n) 2).mpr (even_iff_two_dvd.mp hev)
  simpa [phi] using h

private theorem second_even (n h : ℤ) : Even (second n h) := by
  apply even_iff_two_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hz : ∀ x y : ZMod 2, second x y = 0 := by decide
  simpa [second] using hz n h

private theorem dvd_gcd_times {N h v : ℤ} (hv : N ∣ h*v) : N ∣ ↑(Int.gcd N h)*v := by
  rw [Int.gcd_eq_gcd_ab]
  have he : (N*Int.gcdA N h+h*Int.gcdB N h)*v =
      N*(Int.gcdA N h*v)+(h*v)*Int.gcdB N h := by ring
  rw [he]
  exact dvd_add (dvd_mul_right N (Int.gcdA N h*v)) (hv.mul_right (Int.gcdB N h))

private theorem twice_dvd_gcd_second {n h : ℤ} (hN : 0 < n^7+1)
    (hd : n^7+1 ∣ (n^3-h)^7+1) (hT : n^7+1 ∣ h*second n h) :
    2*(n^7+1) ∣ ↑(Int.gcd (n^7+1) h)*second n h := by
  let N := n^7+1
  let d : ℤ := Int.gcd N h
  let m := n^3-h
  have hdpos : 0 < d := by
    have h := Int.gcd_pos_of_ne_zero_left h hN.ne'
    dsimp [d,N]
    exact_mod_cast h
  have hfc (x : ℤ) : x^7+1 = (x+1)*phi x := by unfold phi; ring
  have hhphi : N ∣ h*(phi n*phi m) := by
    have he : h*(phi n*phi m) = N*((n^2-n+1)*phi m)-(m^7+1)*phi n := by
      dsimp [N, m]
      rw [hfc n, hfc (n^3-h)]
      ring
    rw [he]
    exact dvd_sub (dvd_mul_right N _) (hd.mul_right (phi n))
  obtain ⟨q,hq⟩ : d ∣ N := Int.gcd_dvd_left _ _
  have hcancel {v : ℤ} (hvd : N ∣ d*v) : q ∣ v := by
    obtain ⟨k,hk⟩ := hvd
    refine ⟨k, mul_left_cancel₀ hdpos.ne' ?_⟩
    rw [hk, hq, mul_assoc]
  obtain ⟨c,hc⟩ := hcancel (dvd_gcd_times hhphi)
  have hqodd : Odd q := by
    have hab := (phi_odd n).mul (phi_odd m)
    rw [hc] at hab
    exact (Int.odd_mul.mp hab).1
  obtain ⟨k,hk⟩ := hcancel (dvd_gcd_times hT)
  have hke : Even k := by
    have h := second_even n h
    rw [hk] at h
    exact (Int.even_mul.mp h).resolve_left (Int.not_even_iff_odd.mpr hqodd)
  obtain ⟨j,hj⟩ := hke
  refine ⟨j,?_⟩
  change d*second n h = 2*N*j
  rw [hk,hj,hq]
  ring

private theorem gcd_second_size {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) :
    2*(n^7+1) ≤ ↑(Int.gcd (n^7+1) h) * |second n h| := by
  obtain ⟨hS,hT⟩ := dvd_remainders n h hd
  have hv := second_ne_zero hn hh.le hhn hS
  let N := n^7+1
  let d : ℤ := Int.gcd N h
  have hN0 : 0 < N := by dsimp [N]; positivity
  have hd0 : 0 ≤ d := by positivity
  have hdpos : 0 < d := by
    refine lt_of_le_of_ne hd0 ?_
    intro hz
    have hg : d ∣ N := Int.gcd_dvd_left _ _
    rw [← hz, zero_dvd_iff] at hg
    omega
  have hdiv : 2*N ∣ d*second n h := twice_dvd_gcd_second hN0 hd hT
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    intro hkz
    rw [hkz, mul_zero] at hk
    exact (mul_ne_zero hdpos.ne' hv) hk
  have habs := congrArg (fun a : ℤ => |a|) hk
  rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_pos (show 0 < 2*N by positivity)] at habs
  calc
    2*N ≤ (2*N)*|k| := le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
    _ = d*|second n h| := habs.symm

/-- Sign-sensitive bound before replacing individual monomials by their maximum. -/
theorem exact_gap_size {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) : 2*(n^7+1) ≤ ↑(Int.gcd (n^7+1) h) *
      max (h^9+30*n^2*h^6+378*n*h^4+938*n^3*h) (1050*n^4*h^3+378*n^6+1351*h^2) := by
  apply (gcd_second_size hn hh hhn hd).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply abs_le.mpr
  have hp : 0 ≤ h^9+30*n^2*h^6+378*n*h^4+938*n^3*h := by positivity
  have hm : 0 ≤ 1050*n^4*h^3+378*n^6+1351*h^2 := by positivity
  have hb1 := le_max_left (h^9+30*n^2*h^6+378*n*h^4+938*n^3*h)
    (1050*n^4*h^3+378*n^6+1351*h^2)
  have hb2 := le_max_right (h^9+30*n^2*h^6+378*n*h^4+938*n^3*h)
    (1050*n^4*h^3+378*n^6+1351*h^2)
  unfold second
  exact ⟨by nlinarith only [hp,hb2],by nlinarith only [hm,hb1]⟩

/-- A near-cube candidate must have a large gap or a large common divisor with the original modulus. -/
theorem gap_or_gcd_large {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) :
    2*(n^7+1) ≤ 2779 * ↑(Int.gcd (n^7+1) h) * max (n^6) (h^9) := by
  calc
    2*(n^7+1) ≤ ↑(Int.gcd (n^7+1) h) * |second n h| := gcd_second_size hn hh hhn hd
    _ ≤ ↑(Int.gcd (n^7+1) h) * (2779*max (n^6) (h^9)) :=
      mul_le_mul_of_nonneg_left (second_abs_le (by omega) hh.le hhn) (by positivity)
    _ = _ := by ring

/-- Below the common-divisor cutoff, only the ninth power can meet the size bound. -/
theorem ninth_power_gap {n h : ℤ} (hn : 1000000 ≤ n) (hh : 0 < h) (hhn : h ≤ n)
    (hd : n^7+1 ∣ (n^3-h)^7+1) (hg : 2779 * ↑(Int.gcd (n^7+1) h) < 2*n) :
    2*(n^7+1) ≤ 2779 * ↑(Int.gcd (n^7+1) h) * h^9 := by
  have hb := gap_or_gcd_large hn hh hhn hd
  have hmax : n^6 ≤ h^9 := by
    by_contra! hsmall
    rw [max_eq_left hsmall.le] at hb
    have hmul := mul_lt_mul_of_pos_right hg (show 0 < n^6 by positivity)
    nlinarith only [hb,hmul]
  rwa [max_eq_right hmax] at hb

/-- Direct formulation for a candidate below the cube. -/
theorem ninth_power_gap_of_candidate {n m : ℤ} (hn : 1000000 ≤ n) (hm : m < n^3)
    (hd : n^7+1 ∣ m^7+1) (hg : 2779 * ↑(Int.gcd (n^7+1) (n^3-m)) < 2*n) :
    2*(n^7+1) ≤ 2779 * ↑(Int.gcd (n^7+1) (n^3-m)) * (n^3-m)^9 := by
  let h := n^3-m
  have hh : 0 < h := sub_pos.mpr hm
  by_cases hhn : h ≤ n
  · have he : n^3-h = m := by dsimp [h]; ring
    exact ninth_power_gap hn hh hhn (he.symm ▸ hd) hg
  · have hnh : n < h := lt_of_not_ge hhn
    have hn7 : n^7 < h^7 := pow_lt_pow_left₀ hnh (by omega) (by decide)
    have hh9 : h^7 ≤ h^9 := pow_le_pow_right₀ (by omega) (by decide)
    have hN0 : 0 < n^7+1 := by positivity
    have hg0 : 0 < Int.gcd (n^7+1) h := Int.gcd_pos_of_ne_zero_left _ hN0.ne'
    have hg1 : (1:ℤ) ≤ (↑(Int.gcd (n^7+1) h) : ℤ) := by exact_mod_cast hg0
    change 2*(n^7+1) ≤ 2779*↑(Int.gcd (n^7+1) h)*h^9
    exact (show 2*(n^7+1) ≤ 2*h^9 by omega).trans
      (mul_le_mul_of_nonneg_right (by omega) (by positivity))


end LittleMimir.A066023.CubeGCD
namespace LittleMimir.A066023.CubeGCD

private theorem fifth_aux_bound {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (hh : 0 < h) (htenth : h^10 ≤ n^7) : 2000*h^4 ≤ n^3 := by
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (show 0 ≤ n^3 by positivity) (by decide : 5 ≠ 0)
  have hhh := pow_le_pow_left₀ (show 0 ≤ h^10 by positivity) htenth 2
  have ha : (2000:ℤ)^5 ≤ n := by norm_num; omega
  apply (not_lt_of_ge _ ) hpow
  calc
    (2000*h^4)^5 = 2000^5*(h^10)^2 := by ring
    _ ≤ 2000^5*(n^7)^2 := mul_le_mul_of_nonneg_left hhh (by positivity)
    _ ≤ n*(n^7)^2 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (n^3)^5 := by ring

private theorem seventh_aux_bound {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (hh : 0 < h) (htenth : h^10 ≤ n^7) : 50*h^7 ≤ n^5 := by
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (show 0 ≤ n^5 by positivity) (by decide : 10 ≠ 0)
  have hhh := pow_le_pow_left₀ (show 0 ≤ h^10 by positivity) htenth 7
  have ha : (50:ℤ)^10 ≤ n := by norm_num; omega
  apply (not_lt_of_ge _ ) hpow
  calc
    (50*h^7)^10 = 50^10*(h^10)^7 := by ring
    _ ≤ 50^10*(n^7)^7 := mul_le_mul_of_nonneg_left hhh (by positivity)
    _ ≤ n*(n^7)^7 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (n^5)^10 := by ring

private theorem linear_aux_bound {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (htenth : h^10 ≤ n^7) : 1000*h ≤ n := by
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (show 0 ≤ n by omega) (by decide : 10 ≠ 0)
  have hc := pow_le_pow_left₀ (show (0:ℤ) ≤ 10000000000 by norm_num)
    (show 10000000000 ≤ n by omega) 3
  have ha : (1000:ℤ)^10 ≤ n^3 := by norm_num at hc ⊢; exact hc
  apply (not_lt_of_ge _) hpow
  calc
    (1000*h)^10 = 1000^10*h^10 := by ring
    _ ≤ 1000^10*n^7 := mul_le_mul_of_nonneg_left htenth (by positivity)
    _ ≤ n^3*n^7 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = n^10 := by ring

/-- An effective constant at the universal near-cube exponent. -/
theorem effective_tenth_power_gap {n h : ℤ} (hn : 100000000000000000 ≤ n)
    (hh : 0 < h) (hd : n^7+1 ∣ (n^3-h)^7+1) : n^7 < h^10 := by
  by_contra! htenth
  have hn0 : 0 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hlin := linear_aux_bound hn htenth
  have hhn : h ≤ n := by omega
  have hfifth := fifth_aux_bound hn hh htenth
  have hseventh := seventh_aux_bound hn hh htenth
  have hG := exact_gap_size (by omega : 1000000 ≤ n) hh hhn hd
  let pos := h^9+30*n^2*h^6+378*n*h^4+938*n^3*h
  let neg := 1050*n^4*h^3+378*n^6+1351*h^2
  have hmax : 0 ≤ max pos neg := by
    have hpos : 0 ≤ pos := by dsimp [pos]; positivity
    exact le_trans hpos (le_max_left _ _)
  have hgcd : (↑(Int.gcd (n^7+1) h) : ℤ) ≤ h := by
    exact Int.le_of_dvd hh (Int.gcd_dvd_right _ _)
  have hbound : 2*(n^7+1) ≤ max pos neg*h := by
    exact hG.trans (by simpa only [mul_comm h] using
      (mul_le_mul_of_nonneg_right hgcd hmax))
  rw [max_mul_of_nonneg _ _ hh.le] at hbound
  have hposBound : pos*h < 2*(n^7+1) := by
    dsimp [pos]
    have h1 := mul_le_mul_of_nonneg_left hseventh (show 0 ≤ n^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hhn 5) hn0
    have h3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hhn 2) (pow_nonneg hn0 3)
    have h4 := pow_le_pow_right₀ hn1 (by decide : 5 ≤ 6)
    have h5 := mul_le_mul_of_nonneg_right (show (4000:ℤ) ≤ n by omega) (pow_nonneg hn0 6)
    nlinarith only [htenth,h1,h2,h3,h4,h5,pow_nonneg hn0 7]
  have hnegBound : neg*h < 2*(n^7+1) := by
    dsimp [neg]
    have h1 := mul_le_mul_of_nonneg_left hfifth (pow_nonneg hn0 4)
    have h2 := mul_le_mul_of_nonneg_left hlin (pow_nonneg hn0 6)
    have h3 := (pow_le_pow_left₀ hh.le hhn 3).trans
      (pow_le_pow_right₀ hn1 (by decide : 3 ≤ 6))
    have h4 := mul_le_mul_of_nonneg_right (show (4000:ℤ) ≤ n by omega) (pow_nonneg hn0 6)
    nlinarith only [h1,h2,h3,h4,pow_nonneg hn0 7]
  exact (not_lt_of_ge hbound) (max_lt hposBound hnegBound)

/-- Near-cube bounds against the actual original modulus. -/
theorem effective_tenth_power_gap_of_candidate {n m : ℤ}
    (hn : 100000000000000000 ≤ n) (hm : m < n^3)
    (hd : n^7+1 ∣ m^7+1) : n^7 < (n^3-m)^10 := by
  have he : n^3-(n^3-m) = m := by ring
  exact effective_tenth_power_gap hn (sub_pos.mpr hm) (he.symm ▸ hd)

end LittleMimir.A066023.CubeGCD

namespace A066023Adversarial

private def phi (n : ℤ) : ℤ := n^6 - n^5 + n^4 - n^3 + n^2 - n + 1

theorem cubic_deficit_shifted_divisor {n h : ℤ}
    (hdvd : n^7+1 ∣ (n^3-h)^7+1) : n+1 ∣ (h+1)^7-1 := by
  have hlinear : n+1 ∣ n^7+1 := ⟨phi n, by unfold phi; ring⟩
  have hmod : n^3-h ≡ -(h+1) [ZMOD n+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(n^2-n+1), by ring⟩
  have hzero : (n^3-h)^7+1 ≡ 0 [ZMOD n+1] :=
    Int.modEq_zero_iff_dvd.mpr (hlinear.trans hdvd)
  have hneg := Int.modEq_zero_iff_dvd.mp (((hmod.pow 7).add_right 1).symm.trans hzero)
  have hsign : (-(h+1))^7+1 = -((h+1)^7-1) := by ring
  rwa [hsign, dvd_neg] at hneg

end A066023Adversarial

namespace OMA.R_oeis_a066023_R5

open OMA.S_oeis_a066023
open LittleMimir.A066023.SquareGap
open LittleMimir.A066023.LowerEndpoint
open LittleMimir.A066023.CubeGCD

private lemma cube_mem {n : ℕ} (hn : 1 < n) :
    ∃ k : ℕ, 1 < k ∧ (n^3)^7+1 = k*(n^7+1) := by
  have h : 1 < n^7 := one_lt_pow₀ hn (by decide)
  refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0 < n^7)
                                 (by omega : 0 < n^7-1); omega, ?_⟩
  zify [show 1 ≤ n^7 by omega]
  ring

private lemma between {n m k : ℕ} (hk : 1 < k) (h : m^7+1 = k*(n^7+1)) : n < m := by
  by_contra! hm
  have h1 := Nat.pow_le_pow_left hm 7
  have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
  omega

private lemma cube_of_no_interior {n : ℕ} (hn : 1 < n)
    (h : ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) : a n = n^3 := by
  change sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3
  have hc := cube_mem hn
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) hc)
  refine le_csInf (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) ⟨n^3,hc⟩ ?_
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  have hl := between hk he
  by_contra! hu
  have hv : n^7+1 ∣ m^7+1 := ⟨k, by simpa [mul_comm] using he⟩
  exact h m hl hu hv



private structure Interval (n m : ℤ) : Prop where
  base : 2 ≤ n
  lower : n < m
  upper : m < n^3
  divides : n^7+1 ∣ m^7+1
  squareGap : n < 42*(m-n^2)^4
  squareContent : (Int.gcd (n^7+1) (m-n^2):ℤ) ∣ 2
  lowerGap : n^7+1 < 7*(Int.gcd (n^7+1) (m-n):ℤ)*m^6

/-- Below the square, the reduced unshifted denominator gives a finite set
of binomial equations at each fixed denominator. -/
def H1 : Prop :=
  ∀ (n m d a b q j : ℤ), Interval n m → m < n^2 →
    0 < d → 1 < a → 0 < b → IsCoprime a b → n = d*a → m = d*b →
    m^7+1 = (n^7+1)*q → q = 1+d^7*j → 0 < j → j < a^7 →
    b^7-j*n^7 = a^7+j → q*n^7 < m^7 → m^7 < (q+1)*n^7 → d*n < m →
    IsCoprime (a*b) j → (a ≤ 3*d^6 → ¬∃ s : ℕ, j = (s:ℤ)^7) → False

/-- Above the square, candidates must also stay away from the cube at the
tenth-power scale, with a stronger bound for small common divisors. -/
def H2 : Prop :=
  ∀ (n m : ℤ), Interval n m → n^2 < m →
    n < 9*(n^3-m)^2 → n^2 < 256*(n^3-m)^3 →
    n+1 ∣ (n^3-m+1)^7-1 →
    (100000000000000000 ≤ n → n^7 < (n^3-m)^10) →
    (1000000 ≤ n → 2779*(Int.gcd (n^7+1) (n^3-m):ℤ) < 2*n →
      2*(n^7+1) ≤ 2779*(Int.gcd (n^7+1) (n^3-m):ℤ)*(n^3-m)^9) →
    False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066023.main := by
  intro h1 h2 n hn
  apply cube_of_no_interior hn
  intro m hl hu hdiv
  have hnI : (2:ℤ)≤n := by exact_mod_cast hn
  have hlI : (n:ℤ) < m := by exact_mod_cast hl
  have huI : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast hu
  have hdI : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hdiv
  have hgap := candidate_fourth_power_gap hnI hdI
  have hchart : Interval (n:ℤ) (m:ℤ) :=
    ⟨hnI,hlI,huI,hdI,hgap,candidate_square_gcd_dvd_two hdI,gap_gcd_lower_bound hnI hlI hdI⟩
  by_cases hmSquare : (m:ℤ)<(n:ℤ)^2
  · let d := Nat.gcd n m
    let a := n/d
    let b := m/d
    have hd : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hda : d*a=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hdb : d*b=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
    have hcopI : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    have hdPos : (0:ℤ)<d := by exact_mod_cast hd
    have haPos : (0:ℤ)<a := by
      have : 0<a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hd
      exact_mod_cast this
    have hbPos : (0:ℤ)<b := by
      have : 0<b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hd
      exact_mod_cast this
    have hdaI : (n:ℤ)=d*a := by exact_mod_cast hda.symm
    have hdbI : (m:ℤ)=d*b := by exact_mod_cast hdb.symm
    obtain ⟨q,j,hq,hqj,hj,hja,hthue,hql,hqu,hdn⟩ :=
      below_square_chart hnI hlI hmSquare hdPos hdaI hdbI hdI
    have ha : (1:ℤ)<a := by
      by_contra! h
      have hbnd := pow_le_pow_left₀ haPos.le h 7
      norm_num at hbnd
      omega
    exact h1 n m d a b q j hchart hmSquare hdPos ha hbPos hcopI hdaI hdbI
      hq hqj hj hja hthue hql hqu hdn (reduced_index_coprime hcopI hthue)
      (fun hs => index_not_perfect_seventh hnI hdPos hdaI hbPos hs hj hja hthue)
  · have hmAbove : (n:ℤ)^2<(m:ℤ) := by
      by_contra! h
      have he := le_antisymm h (le_of_not_gt hmSquare)
      rw [he,sub_self] at hgap
      norm_num at hgap
      omega
    have he : (n:ℤ)^3-((n:ℤ)^3-m) = m := by ring
    have hCubeDiv : (n:ℤ)^7+1 ∣ ((n:ℤ)^3-((n:ℤ)^3-m))^7+1 := by rwa [he]
    have hDist : (0:ℤ) < (n:ℤ)^3-m := sub_pos.mpr huI
    exact h2 n m hchart hmAbove
      (LM.OeisA066023.universal_quadratic_gap _ _ hDist hCubeDiv)
      (LM.OeisA066023.universal_cube_gap _ _ (by omega) hDist hCubeDiv)
      (A066023Adversarial.cubic_deficit_shifted_divisor hCubeDiv)
      (fun hs => effective_tenth_power_gap_of_candidate hs huI hdI)
      (fun hs hg => ninth_power_gap_of_candidate hs huI hdI hg)

end OMA.R_oeis_a066023_R5
