import OMAReductions.R_oeis_a066023_R3

/-!
Normalize the two carries by their common divisor. The primitive case and
composite case require different estimates for the large root-class divisor.
The inverse-cube and zero-slope lemmas adapt Apache-2.0 upstream PR #173482.
-/
namespace OMA.R_oeis_a066023_R3_H2_R1

/-- Modulo the complementary divisor, the inverse cube of the reduced slope
recovers n, since n^7=-1 and A*n^2=-L. -/
theorem complementary_linear {n A L : ℤ}
    (h : A*n^2+L ∣ n^7+1) : A*n^2+L ∣ n*L^3-A^3 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*w,?_⟩
  linear_combination -A^3*hw

/-- The exceptional zero of the linear congruence yields m=A⁸−A and n=A³.
Reducing m's seventh power modulo A⁷+1 leaves 129. -/
theorem cube_slope_impossible {A m : ℕ} (hA : 2≤A)
    (heq : (m:ℤ)*((A:ℤ)^7+1) = (A:ℤ)^15-A)
    (hroot : (A^3)^7+1 ∣ m^7+1) : False := by
  have hm : (m:ℤ)=(A:ℤ)^8-A := by
    apply mul_right_cancel₀ (by positivity : (A:ℤ)^7+1 ≠ 0)
    linear_combination heq
  have hpart : (A:ℤ)^7+1 ∣ ((A:ℤ)^3)^7+1 := by
    refine ⟨(A:ℤ)^14-A^7+1,?_⟩
    ring
  have hr : ((A:ℤ)^3)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hroot
  have hbase : -(2*(A:ℤ)) ≡ (m:ℤ) [ZMOD ((A:ℤ)^7+1)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(A:ℤ),?_⟩
    linear_combination hm
  have htr : (-(2*(A:ℤ)))^7+1 ≡ (m:ℤ)^7+1 [ZMOD ((A:ℤ)^7+1)] :=
    (hbase.pow 7).add (Int.ModEq.refl _)
  have hv := Int.modEq_zero_iff_dvd.mp (htr.trans (Int.modEq_zero_iff_dvd.mpr (hpart.trans hr)))
  obtain ⟨t,ht⟩ := hv
  have h129 : (A:ℤ)^7+1 ∣ 129 := ⟨t+128,by linear_combination ht⟩
  have hb := Int.le_of_dvd (by decide : (0:ℤ)<129) h129
  have htwo : A=2 := by
    by_contra! h
    have h3 : (3:ℤ) ≤ A := by exact_mod_cast (show 3≤A by omega)
    have hpow := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) h3 7
    norm_num at hpow
    omega
  subst A
  norm_num at hm
  have hh : m=254 := by exact_mod_cast hm
  subst m
  norm_num at hroot

/-- The large-label projective chart cannot give the zero linear remainder
on any actual intermediate root. The rational coordinate m is supplied by
the exact identity m*(A*n²+L)=L*n⁵−A. -/
theorem primitive_height {n m A L : ℕ} (hn : 2≤n) (hA : 0<A)
    (hL : 0<L) (hprim : A.Coprime L) (hsmall : A<n)
    (hs : (A:ℤ)*n^2+L ∣ (n:ℤ)^7+1)
    (hm : (m:ℤ)*((A:ℤ)*n^2+L) = (L:ℤ)*n^5-A)
    (hr : n^7+1 ∣ m^7+1) : (n:ℤ)*A < (L:ℤ)^3 := by
  have hd := complementary_linear hs
  have hnz : (0:ℤ)<n := by positivity
  have hAz : (0:ℤ)<A := by positivity
  have hLz : (0:ℤ)<L := by positivity
  have hAn : (A:ℤ)<n := by exact_mod_cast hsmall
  let S := (A:ℤ)*n^2+L
  let W := (n:ℤ)*L^3-A^3
  have hSW : S ∣ W := hd
  have hS : 0<S := by dsimp [S]; positivity
  have hA3 : (A:ℤ)^3 < S := by
    have hn2 := pow_le_pow_left₀ hAz.le hAn.le 2
    dsimp [S]
    nlinarith only [mul_le_mul_of_nonneg_left hn2 hAz.le,hLz]
  have hW : 0≤W := by
    by_contra! hneg
    have := Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hSW)
    dsimp [W,S] at *
    nlinarith only [this,hA3,mul_nonneg hnz.le (pow_nonneg hLz.le 3)]
  have hWne : W≠0 := by
    intro hzero
    have he : (n:ℤ)*L^3=(A:ℤ)^3 := by dsimp [W] at hzero; omega
    have hen : n*L^3=A^3 := by exact_mod_cast he
    have hla : L ∣ A := (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
      (show L^3 ∣ A^3 from ⟨n,by rw [←hen,Nat.mul_comm]⟩)
    have hone : L=1 := Nat.eq_one_of_dvd_coprimes hprim hla dvd_rfl
    subst L
    simp only [one_pow,mul_one] at hen
    subst n
    have h2 : 2≤A := by
      by_contra! h
      interval_cases A
      norm_num at hn
    have hh : (m:ℤ)*((A:ℤ)^7+1) = (A:ℤ)^15-A := by
      push_cast at hm
      linear_combination hm
    exact cube_slope_impossible h2 hh hr
  have hle := Int.le_of_dvd (lt_of_le_of_ne hW (Ne.symm hWne)) hSW
  dsimp [S,W] at hle
  by_contra! h
  nlinarith only [hle,mul_le_mul_of_nonneg_left h hnz.le,
    pow_pos hAz 3,hLz]


private lemma cyclotomic_two (x : ℤ) : ¬ (2 : ℤ) ∣ x^6-x^5+x^4-x^3+x^2-x+1 := by
  intro h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h
  push_cast at z
  exact (show ∀ r : ZMod 2, r^6-r^5+r^4-r^3+r^2-r+1 ≠ 0 from by decide) x z

private lemma cyclotomic_three (x : ℤ) : ¬ (3 : ℤ) ∣ x^6-x^5+x^4-x^3+x^2-x+1 := by
  intro h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  push_cast at z
  exact (show ∀ r : ZMod 3, r^6-r^5+r^4-r^3+r^2-r+1 ≠ 0 from by decide) x z

private lemma cyclotomic_five (x : ℤ) : ¬ (5 : ℤ) ∣ x^6-x^5+x^4-x^3+x^2-x+1 := by
  intro h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 h
  push_cast at z
  exact (show ∀ r : ZMod 5, r^6-r^5+r^4-r^3+r^2-r+1 ≠ 0 from by decide) x z

private lemma common_carry_gap {n m u h : ℤ} (hh : 0 < h)
    (hu : u ∣ m^6-m^5+m^4-m^3+m^2-m+1)
    (hd : h ∣ u*(n^6-n^5+n^4-n^3+n^2-n+1)) : h = 1 ∨ 7 ≤ h := by
  have avoid {p : ℤ} (hp : Prime p)
      (hpm : ¬ p ∣ m^6-m^5+m^4-m^3+m^2-m+1)
      (hpn : ¬ p ∣ n^6-n^5+n^4-n^3+n^2-n+1) : ¬ p ∣ h := by
    intro hph
    rcases hp.dvd_mul.mp (hph.trans hd) with hpu | hpf
    · exact hpm (hpu.trans hu)
    · exact hpn hpf
  have h2 := avoid (p:=2) (by norm_num) (cyclotomic_two m) (cyclotomic_two n)
  have h3 := avoid (p:=3) (by norm_num) (cyclotomic_three m) (cyclotomic_three n)
  have h5 := avoid (p:=5) (by norm_num) (cyclotomic_five m) (cyclotomic_five n)
  by_cases hone : h = 1
  · exact Or.inl hone
  · right
    by_contra! hlt
    interval_cases h <;> first
      | exact hone rfl
      | exact h2 (by decide)
      | exact h3 (by decide)
      | exact h5 (by decide)

/-- The label-5 component consists precisely of the shifted gcd times q. -/
def H1 : Prop :=
  ∀ n m p e A L : ℕ, 1 < n → n < m → m < n^3 → p.Prime →
    let g := Nat.gcd (n+1) (m+1)
    let u := (n+1)/g
    let q := p^e
    let F := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
    (∀ r j : ℕ, r.Prime → (r:ℤ)^j ∣ F n → (r:ℤ)^j < 2*(n:ℤ)^4) →
    (q:ℤ) ∣ F n → u*n^3 < q → q^2 < u^3*n^7 →
    0 < L → L ≤ A → A.Coprime L → n*A < L^3 → A < n →
    let D := g*q
    let S := A*n^2+L
    D*S = n^7+1 → D*A+m = n^5 → D*L = n^2*m+1 →
    S ∣ A^7+L^7 → ¬ (n^7+1 ∣ m^7+1)

/-- A nonprimitive carry scales down to a direction with A < n/7. -/
def H2 : Prop :=
  ∀ n m p e h A L : ℕ, 1 < n → n < m → m < n^3 → p.Prime →
    let g := Nat.gcd (n+1) (m+1)
    let u := (n+1)/g
    let q := p^e
    let F := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
    (∀ r j : ℕ, r.Prime → (r:ℤ)^j ∣ F n → (r:ℤ)^j < 2*(n:ℤ)^4) →
    (q:ℤ) ∣ F n → u*n^3 < q → q^2 < u^3*n^7 →
    7 ≤ h → 0 < L → L ≤ A → A.Coprime L → n*A < L^3 → h*A < n →
    let D := g*q*h
    let S := A*n^2+L
    D*S = n^7+1 → D*A+m = n^5 → D*L = n^2*m+1 →
    S ∣ A^7+L^7 → ¬ (n^7+1 ∣ m^7+1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3.H2 := by
  intro hPrimitive hComposite
  unfold OMA.R_oeis_a066023_R3.H2
  intro F G n m p e hn hm htop hp u v q hCaps hF hbig hqsmall a ell hepos hela hqa hql _ hamax _ hDiv
  let g := Nat.gcd (n+1) (m+1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hnShift : (n:ℤ)+1 = (g:ℤ)*u := by
    change (n:ℤ)+1 = (g:ℤ)*(((n+1)/g : ℕ):ℤ)
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left (n+1) (m+1))).symm
  have hmShift : (m:ℤ)+1 = (g:ℤ)*v := by
    change (m:ℤ)+1 = (g:ℤ)*(((m+1)/g : ℕ):ℤ)
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (n+1) (m+1))).symm
  have hcopuv : IsCoprime u v :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg)
  have huF : u ∣ F m := by
    have hz : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hDiv
    obtain ⟨w,hw⟩ := hz
    apply hcopuv.dvd_of_dvd_mul_left
    refine ⟨F n*w,?_⟩
    apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by positivity)
    have hnm : ((n:ℤ)+1)*F n = (n:ℤ)^7+1 := by dsimp [F]; ring
    have hmm : ((m:ℤ)+1)*F m = (m:ℤ)^7+1 := by dsimp [F]; ring
    linear_combination hw - hnm*w + hmm*(-1) - hmShift*(F m) + hnShift*(F n*w)
  have hGn : ((n:ℤ)+1)*G n = (n:ℤ)^5+1 := by dsimp [G]; ring
  have hxa : (g:ℤ)*q*a + m = (n:ℤ)^5 := by
    linear_combination (g:ℤ)*hqa + hmShift - (G n)*hnShift + hGn
  have hyl : (g:ℤ)*q*ell = (n:ℤ)^2*m+1 := by
    linear_combination (g:ℤ)*hql - (n:ℤ)^2*hmShift + ((n:ℤ)-1)*hnShift
  have hnz : (0:ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have haN : a < (n:ℤ) := by
    by_contra! hbad
    have hpp := mul_le_mul_of_nonneg_left hbad (pow_nonneg (by exact_mod_cast hp.pos.le) e : 0 ≤ (p:ℤ)^e)
    have htmp := mul_lt_mul_of_pos_right hbig hnz
    change q * (n:ℤ) ≤ q*a at hpp
    nlinarith only [hpp,htmp,hamax]
  let aa := a.toNat
  let ll := ell.toNat
  have haa : (aa:ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hll : (ll:ℤ) = ell := Int.toNat_of_nonneg hepos.le
  have hllpos : 0 < ll := by exact_mod_cast (hll ▸ hepos)
  have hall : ll ≤ aa := by exact_mod_cast (hll ▸ haa ▸ hela)
  let h := Nat.gcd aa ll
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hllpos
  let A := aa/h
  let L := ll/h
  have hA : h*A = aa := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hL : h*L = ll := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hLp : 0 < L := Nat.div_pos (Nat.le_of_dvd hllpos (Nat.gcd_dvd_right ..)) hh
  have hLA : L ≤ A := Nat.div_le_div_right hall
  have hAp : 0 < A := hLp.trans_le hLA
  have hcopAL : A.Coprime L := Nat.coprime_div_gcd_div_gcd hh
  have hAZ : (h:ℤ)*A = a := by
    rw [← haa]
    exact_mod_cast hA
  have hLZ : (h:ℤ)*L = ell := by
    rw [← hll]
    exact_mod_cast hL
  have hHa : h*A < n := by exact_mod_cast (hAZ ▸ haN)
  have hAn : A < n := by exact (Nat.le_of_dvd (Nat.mul_pos hh hAp) (show A ∣ h*A from dvd_mul_left ..)).trans_lt hHa
  let Q := p^e
  let D := g*Q*h
  have hQ : (Q:ℤ)=q := by simp [Q,q]
  have hDX : (D:ℤ)*A+m = (n:ℤ)^5 := by
    dsimp [D]
    rw [hQ,mul_assoc,hAZ]
    exact hxa
  have hDY : (D:ℤ)*L = (n:ℤ)^2*m+1 := by
    dsimp [D]
    rw [hQ,mul_assoc,hLZ]
    exact hyl
  let S := A*n^2+L
  have hNS : (D:ℤ)*S = (n:ℤ)^7+1 := by
    change (D:ℤ)*↑(A*n^2+L) = _
    push_cast
    linear_combination (n:ℤ)^2*hDX + hDY
  have hcoord : (m:ℤ)*((A:ℤ)*n^2+L) = (L:ℤ)*(n:ℤ)^5-A := by
    linear_combination (L:ℤ)*hDX - (A:ℤ)*hDY
  have hSZ : (A:ℤ)*n^2+L ∣ (n:ℤ)^7+1 := by
    refine ⟨D,?_⟩
    change (D:ℤ)*↑(A*n^2+L) = _ at hNS
    push_cast at hNS
    linear_combination -hNS
  have hheight := primitive_height hn hAp hLp hcopAL hAn hSZ hcoord hDiv
  have hSP : S ∣ A^7+L^7 := by
    have hpoly := (show Odd 7 by decide).add_dvd_pow_add_pow ((A:ℤ)*(n:ℤ)^2) (L:ℤ)
    obtain ⟨z,hz⟩ := hpoly
    obtain ⟨t,htt⟩ := hSZ
    have hv' : ((A:ℤ)*(n:ℤ)^2+L) ∣ (A:ℤ)^7+(L:ℤ)^7 := by
      refine ⟨z-(A:ℤ)^7*((n:ℤ)^7-1)*t,?_⟩
      linear_combination hz-(A:ℤ)^7*((n:ℤ)^7-1)*htt
    exact_mod_cast hv'
  have hhD : (h:ℤ) ∣ u * F n := by
    refine ⟨q*((A:ℤ)*n^2+L),?_⟩
    have hFG : F n = (n:ℤ)^2*G n-((n:ℤ)-1) := by dsimp [F,G]; ring
    linear_combination -(n:ℤ)^2*hqa - hql - q*(n:ℤ)^2*hAZ - q*hLZ + u*hFG
  have hhGap : (h:ℤ) = 1 ∨ 7 ≤ (h:ℤ) := common_carry_gap (by positivity) huF hhD
  have hQN : u * (n:ℤ)^3 < (Q:ℤ) := hQ.symm ▸ hbig
  have hQSq : (Q:ℤ)^2 < u^3*(n:ℤ)^7 := hQ.symm ▸ hqsmall
  have hDS_N : D*S=n^7+1 := by exact_mod_cast hNS
  have hDA_N : D*A+m=n^5 := by exact_mod_cast hDX
  have hDL_N : D*L=n^2*m+1 := by exact_mod_cast hDY
  have hHt_N : n*A<L^3 := by exact_mod_cast hheight
  have hQB : (n+1)/g*n^3<Q := by
    change (((n+1)/g:ℕ):ℤ)*(n:ℤ)^3 < (Q:ℤ) at hQN
    exact_mod_cast hQN
  have hQS : Q^2<((n+1)/g)^3*n^7 := by
    change (Q:ℤ)^2 < (((n+1)/g:ℕ):ℤ)^3*(n:ℤ)^7 at hQSq
    exact_mod_cast hQSq
  have hQF : (Q:ℤ) ∣ F n := hQ.symm ▸ hF
  rcases hhGap with hone | hge
  · have heq : h = 1 := by exact_mod_cast hone
    have hDeq : D = g*Q := by simp [D,heq]
    have hNZ : g*Q*S=n^7+1 := hDeq ▸ hDS_N
    have hAZ' : g*Q*A+m=n^5 := hDeq ▸ hDA_N
    have hLZ' : g*Q*L=n^2*m+1 := hDeq ▸ hDL_N
    exact hPrimitive n m p e A L hn hm htop hp hCaps hQF hQB hQS hLp hLA hcopAL
      hHt_N hAn hNZ hAZ' hLZ' hSP hDiv
  · have hGN : 7 ≤ h := by exact_mod_cast hge
    exact hComposite n m p e h A L hn hm htop hp hCaps hQF hQB hQS hGN hLp hLA hcopAL
      hHt_N hHa hDS_N hDA_N hDL_N hSP hDiv

end OMA.R_oeis_a066023_R3_H2_R1
