import OMAReductions.R_oeis_a066023_R3_H2_R1
import Mathlib

namespace A066023.SmallFirstCarry

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def quartic (n : ℤ) : ℤ := n^4-n^3+n^2-n+1

private def Q (A L : ℤ) : ℤ := A^2-A*L+L^2

private theorem cubic_carry {n A L D : ℤ} (hL : 0 < L) (hLA : L < A)
    (hAn : A < n) (hheight : n*A < L^3) (hbase : n^7+1=D*(A*n^2+L)) :
    ∃ c : ℤ, 0 < c ∧ c*(A*n^2+L)=n*L^3-A^3 ∧ c*n<A^2 := by
  have hA : 0 < A := by omega
  have hn : 0 < n := by omega
  let c := n*(L^2-L*A*n^2+A^2*n^4)-A^3*D
  have hcubic : c*(A*n^2+L)=n*L^3-A^3 := by
    dsimp only [c]
    linear_combination A^3*hbase
  have hS : 0<A*n^2+L := by positivity
  have hAn2 := pow_lt_pow_left₀ hAn hA.le (by decide : 2 ≠ 0)
  have hA3 := mul_lt_mul_of_pos_left hAn2 hA
  have hnL3 := mul_lt_mul_of_pos_left hheight hn
  have hc : 0 < c := by
    by_contra! h
    have hprod := mul_nonpos_of_nonpos_of_nonneg h hS.le
    nlinarith only [hprod,hcubic,hA3,hnL3]
  have hcL := mul_pos hc hL
  have hA3pos := pow_pos hA 3
  have hNprod : (c*n)*A*n < L^3*n := by
    nlinarith only [hcubic,hcL,hA3pos]
  have hNcancel := lt_of_mul_lt_mul_right hNprod hn.le
  have hL3 := pow_lt_pow_left₀ hLA hL.le (by decide : 3 ≠ 0)
  have hAprod : (c*n)*A < A^2*A := by nlinarith only [hNcancel,hL3]
  exact ⟨c,hc,hcubic,lt_of_mul_lt_mul_right hAprod hA.le⟩

private theorem saturated_shift {n A L D m g u v : ℤ} (hg : 0 < g) (hu : 0 < u)
    (huv : IsCoprime u v) (hprim : IsCoprime A L)
    (hN : n+1=g*u) (hM : m+1=g*v)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1)
    (hbase : n^7+1=D*(A*n^2+L)) :
    ∃ T : ℤ, A*n^2+L=u*T ∧ T ∣ cyclo n := by
  let X := u*quartic n-v
  let Y := v*n^2-u*(n-1)
  have hAX : A*D=g*X := by
    dsimp only [X,quartic]
    linear_combination hleft-hM+(n^4-n^3+n^2-n+1)*hN
  have hLY : L*D=g*Y := by
    dsimp only [Y]
    linear_combination hright+n^2*hM-(n-1)*hN
  obtain ⟨x,y,hxy⟩ := hprim
  let E := x*X+y*Y
  have hDE : D=g*E := by
    dsimp only [E]
    linear_combination x*hAX+y*hLY-D*hxy
  have hAE : A*E=X := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination hAX-A*hDE
  have hux : IsCoprime u X := by
    obtain ⟨a,b,hab⟩ := huv
    refine ⟨a+b*quartic n,-b,?_⟩
    dsimp only [X]
    linear_combination hab
  have huE : IsCoprime u E := hux.of_isCoprime_of_dvd_right ⟨A,by
    rw [←hAE,mul_comm]⟩
  have hF : (n+1)*cyclo n=n^7+1 := by unfold cyclo; ring
  have hES : E*(A*n^2+L)=u*cyclo n := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination -hF-hbase-(A*n^2+L)*hDE+(cyclo n)*hN
  obtain ⟨T,hT⟩ := huE.dvd_of_dvd_mul_left (show u∣E*(A*n^2+L) from ⟨cyclo n,hES⟩)
  refine ⟨T,hT,E,?_⟩
  apply mul_left_cancel₀ hu.ne'
  linear_combination -hES+E*hT

private theorem sum_identity {n A L c : ℤ}
    (hcubic : c*(A*n^2+L)=n*L^3-A^3) :
    (A+L)*(Q A L+c)=(n+1)*(L^3-c*A*(n-1)) := by
  unfold Q
  linear_combination hcubic

private theorem seventh_factor_divides {n A L c g u T : ℤ} (hu : 0 < u)
    (hN : n+1=g*u) (hS : A*n^2+L=u*T) (hT : T ∣ cyclo n)
    (hcubic : c*(A*n^2+L)=n*L^3-A^3) :
    g ∣ 7*(Q A L+c) := by
  let B := T-A*g*(n-1)
  have hB : A+L=u*B := by
    dsimp only [B]
    linear_combination hS-A*(n-1)*hN
  have hProd := sum_identity hcubic
  have hBQ : B*(Q A L+c)=g*(L^3-c*A*(n-1)) := by
    apply mul_left_cancel₀ hu.ne'
    linear_combination hProd-(Q A L+c)*hB+(L^3-c*A*(n-1))*hN
  obtain ⟨C,hC⟩ := hT
  let G := n^5-2*n^4+3*n^3-4*n^2+5*n-6
  have hTail : cyclo n-7=(n+1)*G := by unfold cyclo G; ring
  have hBC : B*C-7=g*(u*G-A*(n-1)*C) := by
    dsimp only [B]
    linear_combination hTail-hC+G*hN
  refine ⟨C*(L^3-c*A*(n-1))-(u*G-A*(n-1)*C)*(Q A L+c),?_⟩
  linear_combination C*hBQ-(Q A L+c)*hBC

/-- The common shifted factor divides seven times the quadratic carry
remainder, with the seven removed in the unramified case. -/
theorem shifted_cofactor {n A L D m c g u v : ℤ} (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hprim : IsCoprime A L) (hg : 0 < g) (hu : 0 < u) (huv : IsCoprime u v)
    (hN : n+1=g*u) (hM : m+1=g*v) (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1)
    (hbase : n^7+1=D*(A*n^2+L)) (hc : 0 < c) (hcubic : c*(A*n^2+L)=n*L^3-A^3) :
    let s := A^2-A*L+L^2-c*n
    0 < s ∧ g ∣ 7*s ∧ g ≤ 7*s ∧ (IsCoprime g 7 → g ∣ s ∧ g ≤ s) := by
  have hA : 0 < A := by omega
  have hn : 0 < n := by omega
  have hcL := mul_pos hc hL
  have hA3pos := pow_pos hA 3
  have hNprod : (c*n)*A*n < L^3*n := by
    nlinarith only [hcubic,hcL,hA3pos]
  have hNcancel := lt_of_mul_lt_mul_right hNprod hn.le
  have hProd := mul_pos (show 0<A-L by omega) (show 0<A^2+L^2 by positivity)
  have hLow : A*(c*n) < A*(Q A L) := by
    unfold Q
    nlinarith only [hProd,hNcancel]
  have hpos : 0<Q A L-c*n := sub_pos.mpr (lt_of_mul_lt_mul_left hLow hA.le)
  obtain ⟨T,hS,hT⟩ := saturated_shift hg hu huv hprim hN hM hleft hright hbase
  obtain ⟨a,ha⟩ := seventh_factor_divides hu hN hS hT hcubic
  have hdvd : g ∣ 7*(Q A L-c*n) := ⟨a-7*c*u,by linear_combination ha-7*c*hN⟩
  have h7 : 0 < 7*(Q A L-c*n) := by omega
  have hLe := Int.le_of_dvd h7 hdvd
  change 0 < Q A L-c*n ∧ g∣7*(Q A L-c*n) ∧
    g≤7*(Q A L-c*n) ∧ (IsCoprime g 7 → g∣Q A L-c*n ∧ g≤Q A L-c*n)
  refine ⟨hpos,hdvd,hLe,?_⟩
  intro hcop
  have hd := hcop.dvd_of_dvd_mul_left hdvd
  exact ⟨hd,Int.le_of_dvd hpos hd⟩

/-- Near the square-root end of the first-carry range, the common shifted
factor is forced to divide a strictly positive small linear remainder. -/
theorem shifted_near_square {n A L D m g u v : ℤ} (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hheight : n*A < L^3) (hprim : IsCoprime A L)
    (hg : 0 < g) (hu : 0 < u) (huv : IsCoprime u v) (hN : n+1=g*u) (hM : m+1=g*v)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1)
    (hbase : n^7+1=D*(A*n^2+L)) (hrange : A^2 ≤ 2*n) :
    let s := A^2-A*L+L^2-n
    0 < s ∧ s ≤ A^2-n-1 ∧ g ∣ 7*s ∧ g ≤ 7*(A^2-n-1) ∧
      (IsCoprime g 7 → g ∣ s ∧ g ≤ A^2-n-1) := by
  obtain ⟨c,hc,hcubic,hcn⟩ := cubic_carry hL hLA hAn hheight hbase
  have hcOne : c=1 := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right (show 2≤c by omega) (show 0≤n by omega)
    linarith only [hp,hcn,hrange]
  subst c
  obtain ⟨hpos,hdvd,hLe,hCoprime⟩ :=
    shifted_cofactor hL hLA hAn hprim hg hu huv hN hM hleft hright hbase hc hcubic
  simp only [one_mul] at hpos hdvd hLe hCoprime
  have hI := mul_le_mul (show 1≤L by omega) (show 1≤A-L by omega)
    (show 0≤(1:ℤ) by decide) hL.le
  have hbound : A^2-A*L+L^2-n≤A^2-n-1 := by nlinarith only [hI]
  refine ⟨hpos,hbound,hdvd,by omega,?_⟩
  intro hcop
  obtain ⟨hd,hg⟩ := hCoprime hcop
  exact ⟨hd,hg.trans hbound⟩

/-- Integral shifted candidates must have a first carry separated from
the square root of the base, including the possible factor seven. -/
theorem integral_height {n A L D m v : ℤ} (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hheight : n*A < L^3) (hprim : IsCoprime A L) (hM : m+1=(n+1)*v)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hbase : n^7+1=D*(A*n^2+L)) :
    8*(n+1) ≤ 7*A^2 ∧ (IsCoprime (n+1) 7 → 2*n < A^2) := by
  have hn : 0<n+1 := by omega
  by_cases hrange : A^2 ≤ 2*n
  · have h := shifted_near_square hL hLA hAn hheight hprim hn
      (show (0:ℤ)<1 by decide) (show IsCoprime (1:ℤ) v by exact isCoprime_one_left)
      (show n+1=(n+1)*1 by ring) hM hleft hright hbase hrange
    obtain ⟨_,_,_,hg,hcop⟩ := h
    exact ⟨by omega,fun h7 => by have h' := (hcop h7).2; omega⟩
  · have hnonneg : 2 ≤ n := by omega
    exact ⟨by omega,fun _ => by omega⟩

theorem nat_integral_height {n A L D m : ℕ} (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hheight : n*A < L^3) (hprim : A.Coprime L) (hM : n+1∣m+1)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hbase : n^7+1=D*(A*n^2+L)) :
    8*(n+1) ≤ 7*A^2 ∧ ((n+1).Coprime 7 → 2*n < A^2) := by
  obtain ⟨v,hv⟩ := hM
  have h := integral_height (n := (n:ℤ)) (D := (D:ℤ)) (m := (m:ℤ))
    (by exact_mod_cast hL) (by exact_mod_cast hLA)
    (by exact_mod_cast hAn) (by exact_mod_cast hheight) hprim.isCoprime
    (v := (v:ℤ)) (by exact_mod_cast hv) (by exact_mod_cast hleft)
    (by exact_mod_cast hright) (by exact_mod_cast hbase)
  refine ⟨by exact_mod_cast h.1,?_⟩
  intro hcop
  have hcopZ := hcop.isCoprime
  push_cast at hcopZ
  exact_mod_cast h.2 hcopZ

/-- The cube of the first carry measures exactly the part of the base
that must divide the cubic cofactor. -/
theorem cofactor_content {n A L D c : ℤ} (hbase : n^7+1=D*(A*n^2+L))
    (hcubic : c*(A*n^2+L)=n*L^3-A^3) :
    Int.gcd n c=Int.gcd n (A^3) := by
  let G : ℤ := Int.gcd n (A^3)
  let H : ℤ := Int.gcd n c
  have hGn : G∣n := Int.gcd_dvd_left _ _
  have hGA : G∣A^3 := Int.gcd_dvd_right _ _
  have hHn : H∣n := Int.gcd_dvd_left _ _
  have hHc : H∣c := Int.gcd_dvd_right _ _
  have hCoprime : IsCoprime n (A*n^2+L) := ⟨-n^6,D,by linear_combination -hbase⟩
  have hGC : IsCoprime G (A*n^2+L) := hCoprime.of_isCoprime_of_dvd_left hGn
  have hGD : G ∣ c*(A*n^2+L) := by
    obtain ⟨a,ha⟩ := hGn
    obtain ⟨b,hb⟩ := hGA
    exact ⟨a*L^3-b,by linear_combination hcubic+L^3*ha-hb⟩
  have hGc := hGC.dvd_of_dvd_mul_right hGD
  have hHA : H ∣ A^3 := by
    obtain ⟨a,ha⟩ := hHn
    obtain ⟨b,hb⟩ := hHc
    exact ⟨a*L^3-b*(A*n^2+L),by linear_combination hcubic+L^3*ha-(A*n^2+L)*hb⟩
  exact Nat.dvd_antisymm (Int.dvd_gcd hHn hHA) (Int.dvd_gcd hGn hGc)

/-- Large common content between the base and the cube of the first carry
excludes the primitive chart independently of the shifted denominator. -/
theorem first_carry_content_bound {n A L D : ℤ}
    (hL : 0 < L) (hLA : L < A) (hAn : A < n) (hheight : n*A<L^3)
    (hbase : n^7+1=D*(A*n^2+L)) :
    n*(Int.gcd n (A^3) : ℤ) < A^2 ∧ ¬ n∣A^3 := by
  obtain ⟨c,hc,hcubic,hcn⟩ := cubic_carry hL hLA hAn hheight hbase
  have hn : 0 < n := by omega
  have hA : 0 < A := by omega
  let G : ℤ := Int.gcd n (A^3)
  have hGc : G∣c := by
    dsimp only [G]
    rw [← cofactor_content hbase hcubic]
    exact Int.gcd_dvd_right _ _
  have hGle := Int.le_of_dvd hc hGc
  have hbound : n*G<A^2 := by
    have hp := mul_le_mul_of_nonneg_left hGle hn.le
    nlinarith only [hp,hcn]
  refine ⟨hbound,?_⟩
  intro h
  have hEq : G=n := Int.gcd_eq_left hn.le h
  rw [hEq] at hbound
  have hA2 := pow_lt_pow_left₀ hAn hA.le (by decide : 2 ≠ 0)
  nlinarith only [hbound,hA2]

theorem shift_sum_non_coprime {n A L D : ℤ}
    (hL : 0 < L) (hLA : L < A) (hAn : A < n) (hheight : n*A<L^3)
    (hbase : n^7+1=D*(A*n^2+L)) (hrange : A^2≤2*n) :
    ¬ IsCoprime (n+1) (A+L) := by
  intro hcop
  obtain ⟨c,hc,hcubic,hcn⟩ := cubic_carry hL hLA hAn hheight hbase
  have hcOne : c=1 := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right (show 2≤c by omega) (show 0≤n by omega)
    linarith only [hp,hcn,hrange]
  subst c
  have hQ : n+1 ∣ Q A L+1 :=
    hcop.dvd_of_dvd_mul_left ⟨L^3-1*A*(n-1),sum_identity hcubic⟩
  obtain ⟨a,ha⟩ := hQ
  have hdvd : n+1 ∣ Q A L-n := ⟨a-1,by linear_combination ha⟩
  have hA : 0 < A := by omega
  have hProd := mul_pos (show 0<A-L by omega) (show 0<A^2+L^2 by positivity)
  have hLow : A*n < A*(Q A L) := by
    unfold Q
    nlinarith only [hProd,hheight]
  have hpos := sub_pos.mpr (lt_of_mul_lt_mul_left hLow hA.le)
  have hLe := Int.le_of_dvd hpos hdvd
  have hI := mul_pos hL (show 0<A-L by omega)
  unfold Q at hLe
  nlinarith only [hLe,hI,hrange]

theorem nat_shift_prime_excluded {n A L D : ℕ}
    (hL : 0 < L) (hLA : L < A) (hAn : A < n) (hheight : n*A<L^3)
    (hbase : n^7+1=D*(A*n^2+L)) (hrange : A^2≤2*n) :
    ¬ (n+1).Prime := by
  intro hp
  have hA4 : 4 ≤ A := by
    by_contra! h
    have hA2 : 2 ≤ A := by omega
    interval_cases A <;> interval_cases L <;> norm_num at * <;> omega
  have hN2 : 2*A≤n := by
    have h := Nat.mul_le_mul_right A hA4
    nlinarith only [h,hrange]
  have hnd : ¬ (n+1)∣(A+L) := by
    intro hd
    have h := Nat.le_of_dvd (show 0<A+L by omega) hd
    omega
  have hcop := (hp.coprime_iff_not_dvd.mpr hnd).isCoprime
  push_cast at hcop
  exact shift_sum_non_coprime (D := (D:ℤ)) (n := (n:ℤ)) (A := (A:ℤ)) (L := (L:ℤ))
    (by exact_mod_cast hL) (by exact_mod_cast hLA) (by exact_mod_cast hAn)
    (by exact_mod_cast hheight) (by exact_mod_cast hbase) (by exact_mod_cast hrange) hcop

/-- Natural-number chart entry, with the shifted gcd computed from the two roots. -/
theorem nat_shifted_cofactor {n A L D m : ℕ}
    (hL : 0 < L) (hLA : L < A) (hAn : A < n) (hheight : n*A<L^3)
    (hprim : A.Coprime L) (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1)
    (hbase : n^7+1=D*(A*n^2+L)) :
    let g := Nat.gcd (n+1) (m+1)
    ∃ c : ℤ, 0 < c ∧ c*((A:ℤ)*(n:ℤ)^2+L)=(n:ℤ)*(L:ℤ)^3-(A:ℤ)^3 ∧ c*n<(A:ℤ)^2 ∧
      Int.gcd n c=n.gcd (A^3) ∧
      let s := (A:ℤ)^2-A*L+(L:ℤ)^2-c*n
      0 < s ∧ (g:ℤ) ∣ 7*s ∧ (g:ℤ) ≤ 7*s ∧
        (g.Coprime 7 → (g:ℤ) ∣ s ∧ (g:ℤ) ≤ s) := by
  let g := Nat.gcd (n+1) (m+1)
  let u := (n+1)/g
  let v := (m+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hN : n+1=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (n+1) (m+1))).symm
  have hM : m+1=g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (n+1) (m+1))).symm
  have hu : 0<u := by
    by_contra! hbad
    have hz : u=0 := Nat.eq_zero_of_le_zero hbad
    simp [hz] at hN
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hLZ : 0<(L:ℤ) := by exact_mod_cast hL
  have hLAZ : (L:ℤ)<A := by exact_mod_cast hLA
  have hAnZ : (A:ℤ)<n := by exact_mod_cast hAn
  have hheightZ : (n:ℤ)*A<(L:ℤ)^3 := by exact_mod_cast hheight
  have hbaseZ : (n:ℤ)^7+1=(D:ℤ)*((A:ℤ)*(n:ℤ)^2+L) := by exact_mod_cast hbase
  obtain ⟨c,hc,hcubic,hcn⟩ := cubic_carry hLZ hLAZ hAnZ hheightZ hbaseZ
  have hcont := cofactor_content hbaseZ hcubic
  rw [←Int.natCast_pow,Int.gcd_natCast_natCast] at hcont
  obtain ⟨hs,hd,hLe,hCoprime⟩ := shifted_cofactor
    (g := (g:ℤ)) (u := (u:ℤ)) (v := (v:ℤ)) (m := (m:ℤ))
    hLZ hLAZ hAnZ hprim.isCoprime (by exact_mod_cast hg) (by exact_mod_cast hu) huv.isCoprime
    (by exact_mod_cast hN) (by exact_mod_cast hM) (by exact_mod_cast hleft) (by exact_mod_cast hright)
    hbaseZ hc hcubic
  refine ⟨c,hc,hcubic,hcn,hcont,hs,hd,hLe,?_⟩
  exact fun hcop => hCoprime hcop.isCoprime

end A066023.SmallFirstCarry

namespace OMA.R_oeis_a066023_R3_H2_R1_H2_R1

private def shiftG (n m : ℕ) : ℕ := Nat.gcd (n+1) (m+1)

private def shiftU (n m : ℕ) : ℕ := (n+1)/shiftG n m

private def cyclo (x : ℤ) : ℤ := x^6-x^5+x^4-x^3+x^2-x+1

private def divisor (n m p e h : ℕ) : ℕ := shiftG n m*p^e*h

private def complement (n A L : ℕ) : ℕ := A*n^2+L

private structure Chart (n m p e h A L : ℕ) : Prop where
  base : 1 < n
  interiorLower : n < m
  interiorUpper : m < n^3
  prime : p.Prime
  caps : ∀ r j : ℕ, r.Prime → (r:ℤ)^j ∣ cyclo n → (r:ℤ)^j < 2*(n:ℤ)^4
  labelDivides : ((p:ℤ)^e) ∣ cyclo n
  labelLower : shiftU n m*n^3 < p^e
  labelUpper : (p^e)^2 < (shiftU n m)^3*n^7
  contentLower : 7 ≤ h
  secondPositive : 0 < L
  order : L < A
  primitive : A.Coprime L
  height : n*A < L^3
  scaledHeight : h*A < n
  factors : divisor n m p e h*complement n A L = n^7+1
  leftCarry : divisor n m p e h*A+m = n^5
  rightCarry : divisor n m p e h*L = n^2*m+1
  homogeneous : complement n A L ∣ A^7+L^7
  original : n^7+1 ∣ m^7+1

private def remainder (n A L : ℕ) (c : ℤ) : ℤ := (A:ℤ)^2-A*L+(L:ℤ)^2-c*n

private structure Cofactor (n m A L : ℕ) (c : ℤ) : Prop where
  positive : 0 < c
  cubic : c*((A:ℤ)*(n:ℤ)^2+L)=(n:ℤ)*(L:ℤ)^3-(A:ℤ)^3
  height : c*n<(A:ℤ)^2
  content : Int.gcd n c=n.gcd (A^3)
  contentBound : n*n.gcd (A^3)<A^2
  contentExclusion : ¬ n∣A^3
  remainderPositive : 0 < remainder n A L c
  shiftedDivisibility : (shiftG n m:ℤ) ∣ 7*remainder n A L c
  shiftedBound : (shiftG n m:ℤ) ≤ 7*remainder n A L c
  unramified : (shiftG n m).Coprime 7 →
    (shiftG n m:ℤ) ∣ remainder n A L c ∧ (shiftG n m:ℤ) ≤ remainder n A L c

/-- The range below half the first-carry square retains the exact cofactor,
its common content with the base, and the shifted remainder. -/
def H1 : Prop :=
  ∀ (n m p e h A L : ℕ) (c : ℤ), Chart n m p e h A L → Cofactor n m A L c →
    2*n<A^2 → False

/-- An integral shifted root above half the first-carry square has cofactor
one and requires the ramified factor seven. -/
def H2 : Prop :=
  ∀ (n m p e h A L : ℕ), Chart n m p e h A L → Cofactor n m A L 1 →
    A^2≤2*n → shiftU n m=1 → 7∣n+1 → 8*(n+1)≤7*A^2 → False

/-- The fractional shifted range above half the first-carry square has
cofactor one and a composite shifted base. -/
def H3 : Prop :=
  ∀ (n m p e h A L : ℕ), Chart n m p e h A L → Cofactor n m A L 1 →
    A^2≤2*n → 1<shiftU n m → ¬ (n+1).Prime → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R3_H2_R1.H2 := by
  intro lower integral fractional
  unfold OMA.R_oeis_a066023_R3_H2_R1.H2
  intro n m p e h A L hn hm ht hp
  dsimp only
  intro hCaps hF hbig hqsmall hh hL hLA hprim hheight hSmall hBase hLeft hRight hHom hOriginal
  have hLt : L<A := by
    by_contra! hbad
    have heq : L=A := by omega
    have hA1 : A=1 := by simpa [heq,Nat.coprime_iff_gcd_eq_one] using hprim
    simp [heq,hA1] at hheight
    omega
  have hAn : A<n := by
    have ha := Nat.mul_le_mul_right A (show 1≤h by omega)
    omega
  have hChart : Chart n m p e h A L :=
    ⟨hn,hm,ht,hp,hCaps,by simpa only [Int.natCast_pow,cyclo] using hF,hbig,hqsmall,hh,hL,hLt,hprim,
      hheight,hSmall,hBase,hLeft,hRight,hHom,hOriginal⟩
  let D := divisor n m p e h
  have hbase : n^7+1=D*(A*n^2+L) := hBase.symm
  have hleft : A*D+m=n^5 := by
    rw [mul_comm A D]
    exact hLeft
  have hright : L*D=m*n^2+1 := by
    rw [mul_comm L D,mul_comm m (n^2)]
    exact hRight
  obtain ⟨c,hc,hcubic,hcn,hcont,hs,hdiv,hBound,hUn⟩ :=
    A066023.SmallFirstCarry.nat_shifted_cofactor hL hLt hAn hheight hprim hleft hright hbase
  have hC := A066023.SmallFirstCarry.first_carry_content_bound
    (n := (n:ℤ)) (A := (A:ℤ)) (L := (L:ℤ)) (D := (D:ℤ))
    (by exact_mod_cast hL) (by exact_mod_cast hLt) (by exact_mod_cast hAn)
    (by exact_mod_cast hheight) (by exact_mod_cast hbase)
  rw [←Int.natCast_pow,Int.gcd_natCast_natCast] at hC
  have hCofactor : Cofactor n m A L c :=
    ⟨hc,hcubic,hcn,hcont,by exact_mod_cast hC.1,by exact_mod_cast hC.2,hs,hdiv,hBound,hUn⟩
  by_cases hNear : A^2≤2*n
  · have hcOne : c=1 := by
      by_contra! hbad
      have hp := mul_le_mul_of_nonneg_right (show 2≤c by omega) (show 0≤(n:ℤ) by positivity)
      have hNearZ : (A:ℤ)^2≤2*(n:ℤ) := by exact_mod_cast hNear
      linarith only [hcn,hp,hNearZ]
    subst c
    have hgU : shiftG n m*shiftU n m=n+1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left (n+1) (m+1))
    by_cases hu : shiftU n m=1
    · have hg : n+1=shiftG n m := by simpa only [hu,mul_one] using hgU.symm
      have hshift : n+1∣m+1 := hg ▸ Nat.gcd_dvd_right (n+1) (m+1)
      have ⟨hbound,hno⟩ :=
        A066023.SmallFirstCarry.nat_integral_height hL hLt hAn hheight hprim hshift hleft hright hbase
      have hseven : 7∣n+1 := by
        by_contra! hnd
        have hp : (7:ℕ).Prime := by decide
        have hcop := (hp.coprime_iff_not_dvd.mpr hnd).symm
        exact (not_lt_of_ge hNear) (hno hcop)
      exact integral n m p e h A L hChart hCofactor hNear hu hseven hbound
    · have huLarge : 1<shiftU n m := by
        by_contra! hsmall
        have h0 : shiftU n m=0 := by omega
        simp [h0] at hgU
      have hPrime := A066023.SmallFirstCarry.nat_shift_prime_excluded
        hL hLt hAn hheight hbase hNear
      exact fractional n m p e h A L hChart hCofactor hNear huLarge hPrime
  · exact lower n m p e h A L c hChart hCofactor (lt_of_not_ge hNear)

end OMA.R_oeis_a066023_R3_H2_R1_H2_R1
