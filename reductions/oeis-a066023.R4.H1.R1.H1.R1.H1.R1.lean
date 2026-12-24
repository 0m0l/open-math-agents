import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1
import Mathlib

namespace A066023.IntegralCenterGap

private def coeffA (d t H : ℤ) : ℤ := H+2*t*d-t^2

private def coeffB (d t H : ℤ) : ℤ := -d*(2*t*d^2+2*(H-t^2)*d+t*(t^2-H))

private def coeffC (d t H : ℤ) : ℤ := H*(d^4-t*d^3+t^2*d^2-H*t^2)

private def squareDiscriminant (d t H : ℤ) : ℤ :=
  4*d^6-8*t*d^5+8*t^2*d^4-4*t*(t^2+H)*d^3
    +(t^2+3*H)*(t^2-H)*d^2+8*t*H^2*d-4*H^2*(t^2-H)

private def center (d t H : ℤ) : ℤ := 2*d^3-2*t*d^2+t^2*d-t*H

private theorem carry_quadratic {n a d t B H : ℤ}
    (hB : n*B=a^2-a*d+d^2-H)
    (hH : n*H=d*(2*a-d)-(a-d)*t) (hrem : B=d^2-a*t) :
    coeffA d t H*B^2+coeffB d t H*B+coeffC d t H=0 := by
  have h1 : n*H*t=(2*d-t)*(d^2-B)-t*d*(d-t) := by
    linear_combination t*hH+(2*d-t)*hrem
  have h2 : n*B*t^2=(d^2-B)^2-t*d*(d^2-B)+t^2*d^2-H*t^2 := by
    linear_combination t^2*hB+(a*t+d^2-B-t*d)*hrem
  unfold coeffA coeffB coeffC
  linear_combination t*B*h1-H*h2

private theorem discriminant_identity (d t H : ℤ) :
    (coeffB d t H)^2-4*coeffA d t H*coeffC d t H=t^2*squareDiscriminant d t H := by
  unfold coeffA coeffB coeffC squareDiscriminant
  ring

private theorem square_of_quadratic {d t H B : ℤ} (ht : t≠0)
    (hquad : coeffA d t H*B^2+coeffB d t H*B+coeffC d t H=0) :
    ∃ z : ℤ, z^2=squareDiscriminant d t H := by
  have hsq : (2*coeffA d t H*B+coeffB d t H)^2=t^2*squareDiscriminant d t H := by
    linear_combination 4*coeffA d t H*hquad+discriminant_identity d t H
  obtain ⟨z,hz⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp
    (show t^2 ∣ (2*coeffA d t H*B+coeffB d t H)^2 from ⟨_, hsq⟩)
  refine ⟨z,mul_left_cancel₀ (pow_ne_zero 2 ht) ?_⟩
  calc
    _ = (t*z)^2 := by ring
    _ = _ := by rwa [←hz]

/-- Any integral root of the remainder equations gives the reduced square. -/
private theorem square_of_remainders {n a d t B H : ℤ} (ht : t≠0)
    (hB : n*B=a^2-a*d+d^2-H)
    (hH : n*H=d*(2*a-d)-(a-d)*t) (hrem : B=d^2-a*t) :
    ∃ z : ℤ, z^2=squareDiscriminant d t H :=
  square_of_quadratic ht (carry_quadratic hB hH hrem)

private theorem center_identity (d t H : ℤ) :
    (center d t H)^2-squareDiscriminant d t H=
      H*((2*t^2+3*H)*d^2-2*t*(t^2+4*H)*d+H*(5*t^2-4*H)) := by
  unfold center squareDiscriminant
  ring

/-- Above the finite gap prefix, the exact square condition forces the
weighted carries to exceed four times the primitive gap. -/
private theorem weighted_gap_of_square {d t H z : ℤ}
    (hd : 33≤d) (ht : 1≤t) (hH : 1≤H) (hz : z^2=squareDiscriminant d t H) :
    4*d<H*(2*t^2+3*H) := by
  by_contra! hcap
  have hd0 : 0<d := by omega
  have ht0 : 0<t := by omega
  have hH0 : 0<H := by omega
  have hHt : 2*t^2≤H*(2*t^2+3*H) := by
    nlinarith only [mul_nonneg (show 0≤H-1 by omega) (show 0≤2*t^2 by positivity),
      sq_nonneg H]
  have ht4 : 4*t≤d := by
    by_cases hsmall : t≤7
    · omega
    · have h8 : 0≤t-8 := by omega
      have hh := mul_nonneg h8 (show 0≤t by omega)
      nlinarith only [hcap,hHt,hh]
  have hHH : 3*H^2≤H*(2*t^2+3*H) := by
    nlinarith only [show 0≤H*t^2 by positivity]
  have hH4 : 4*H≤d := by
    by_cases hsmall : H≤5
    · omega
    · have hh := mul_nonneg (show 0≤3*H-16 by omega) (show 0≤H by omega)
      nlinarith only [hcap,hHH,hh]
  let P := center d t H
  let R := 4*d-H*(2*t^2+3*H)
  have hR : 0≤R := sub_nonneg.mpr hcap
  have htdH : 0≤t*d-H := by
    have h1 : d≤t*d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hd0.le
    exact sub_nonneg.mpr ((show H≤d by omega).trans h1)
  have hP : 1≤P := by
    have hh := mul_le_mul_of_nonneg_right ht4 (sq_nonneg d)
    have hp := mul_nonneg ht0.le htdH
    have hd3 : 1≤d^3 := by
      exact one_le_pow₀ (by omega)
    unfold P center
    nlinarith only [hh,hp,hd3]
  have hlow : 0<P^2-z^2 := by
    have h1 := mul_le_mul_of_nonneg_right ht4 (show 0≤(t^2+4*H)*d by positivity)
    have h2 := pow_le_pow_left₀ (show 0≤4*H by positivity) hH4 2
    have h3 := mul_le_mul_of_nonneg_right hH (sq_nonneg d)
    have hq : 0<(2*t^2+3*H)*d^2-2*t*(t^2+4*H)*d+H*(5*t^2-4*H) := by
      nlinarith only [h1,h2,h3,pow_pos hd0 2,show 0≤t^2*d^2 by positivity,
        show 0≤t^2*H by positivity]
    change 0<center d t H ^ 2 - z^2
    rw [hz,center_identity]
    positivity
  have hhighId : z^2-(P-1)^2 =
      d*(d-t)*R+5*t*H^2*(d-t)+2*t*(t*d-H)+4*H^3-1 := by
    rw [hz]
    dsimp [P,R,center,squareDiscriminant]
    ring
  have hhigh : (P-1)^2<z^2 := by
    have htd0 : 0≤d-t := by omega
    have hpow : 1≤H^3 := one_le_pow₀ hH
    have hp1 := mul_nonneg (mul_nonneg hd0.le htd0) hR
    have hp2 : 0≤5*t*H^2*(d-t) := by positivity
    have hp3 := mul_nonneg (show 0≤2*t by positivity) htdH
    linarith only [hhighId,hp1,hp2,hp3,hpow]
  have hsmall : |z|<P := by
    by_contra! hbad
    have h := pow_le_pow_left₀ (show 0≤P by omega) hbad 2
    rw [sq_abs] at h
    nlinarith only [hlow,h]
  have hlarge : P-1 < |z| := by
    by_contra! hbad
    have h := pow_le_pow_left₀ (abs_nonneg z) hbad 2
    rw [sq_abs] at h
    nlinarith only [hhigh,h]
  omega

/-- The same separation reduces the fifth-power height constant to 10/3. -/
private theorem weighted_gap_and_height {n a d t B H : ℤ}
    (hn : 0<n) (hd : 33≤d) (ht : 1≤t) (hH : 1≤H) (hB0 : 0<B) (had : d<a)
    (hB : n*B=a^2-a*d+d^2-H)
    (hEq : n*H=d*(2*a-d)-(a-d)*t) (hRem : B=d^2-a*t) :
    4*d<H*(2*t^2+3*H) ∧ 3*n^2<10*d^5 := by
  obtain ⟨z,hz⟩ := square_of_remainders (show t≠0 by omega) hB hEq hRem
  have hsep := weighted_gap_of_square hd ht hH hz
  refine ⟨hsep,?_⟩
  have ht0 : 0<t := by omega
  have hH0 : 0<H := by omega
  have hd0 : 0<d := by omega
  have hmass : n*(t*H)<2*d^3 := by
    have h1 : a*t<d^2 := by linarith only [hB0,hRem]
    have h2 := mul_lt_mul_of_pos_left h1 (show 0<2*d by positivity)
    have h3 := congrArg (fun q : ℤ => t*q) hEq
    have h4 := mul_pos (show 0<a-d by omega) (pow_pos ht0 2)
    nlinarith only [h2,h3,h4,show 0≤d^2*t by positivity]
  have hratio : 3*(H*(2*t^2+3*H))≤10*(t*H)^2 := by
    by_cases htt : t=1
    · rw [htt] at hsep ⊢
      have h7 : 7≤H := by
        by_contra! hbad
        have hh := pow_le_pow_left₀ hH0.le (show H≤6 by omega) 2
        nlinarith only [hh,hsep,hd,show H≤6 by omega]
      nlinarith only [mul_nonneg hH0.le (show 0≤H-6 by omega)]
    · by_cases hOne : H=1
      · rw [hOne] at hsep ⊢
        have h2 : 2≤t := by omega
        have hh := pow_le_pow_left₀ (show (0:ℤ)≤2 by decide) h2 2
        nlinarith only [hh]
      · have h2 : 2≤t := by omega
        have hH2 : 2≤H := by omega
        have h1 := mul_nonneg (sq_nonneg t) (mul_nonneg hH0.le (sub_nonneg.mpr hH2))
        have htSq := pow_le_pow_left₀ (show (0:ℤ)≤2 by decide) h2 2
        have h2' := mul_nonneg (sq_nonneg H) (show 0≤t^2-4 by linarith only [htSq])
        nlinarith only [h1,h2']
  have hstep : 12*d<10*(t*H)^2 := by linarith only [hsep,hratio]
  have hsq := pow_lt_pow_left₀ hmass (show 0≤n*(t*H) by positivity) (by decide : 2≠0)
  have hbig := mul_lt_mul_of_pos_left hstep (pow_pos hn 2)
  apply lt_of_mul_lt_mul_right (a := d) _ hd0.le
  nlinarith only [hsq,hbig]

/-- The second height and the shifted base norm are both units modulo the
primitive first carry gap. The second phase also determines a square unit. -/
private theorem primitive_second_height {n a d t B H : ℤ} (hcop : IsCoprime d a)
    (hB : n*B=a^2-a*d+d^2-H) (hH : n*H=d*(2*a-d)-(a-d)*t)
    (hrem : B=d^2-a*t) :
    IsCoprime d H ∧ IsCoprime d (n^2+1) ∧
      d∣a^2-(n^2+1)*H ∧ d∣a^2*(H-t^2)-H^2 := by
  let w := (1-n)*d-a
  let z := 2*a-d+t
  have hc : H=a^2+a*n*t+d*w := by
    dsimp [w]
    linear_combination hB-n*hrem
  have he : n*H+a*t=d*z := by
    dsimp [z]
    linear_combination hH
  have hm : a^2=(n^2+1)*H+d*(-(n*z+w)) := by
    linear_combination -hc-n*he
  have hcopProduct : IsCoprime d ((n^2+1)*H) := by
    have hs : IsCoprime d (a^2) := hcop.pow_right
    rw [hm, mul_comm d] at hs
    exact hs.of_add_mul_right_right
  refine ⟨hcopProduct.of_mul_right_right, hcopProduct.of_mul_right_left,
    ⟨-(n*z+w), by linear_combination hm⟩, ?_⟩
  refine ⟨-w*H-a*t*z, ?_⟩
  linear_combination -H*hc-a*t*he

/-- The second remainder and second height form a primitive pair. -/
private theorem primitive_pair {n a d t B H : ℤ} (hcop : IsCoprime a d)
    (hB : n*B=a^2-a*d+d^2-H) (hEq : n*H=d*(2*a-d)-(a-d)*t)
    (hRem : B=d^2-a*t) :
    IsCoprime B H ∧ IsCoprime B (a*n+(a-d)) ∧
      a^3=(a*n+(a-d))*H+(a-d)*(n-1)*B := by
  have hCube : a^3=(a*n+(a-d))*H+(a-d)*(n-1)*B := by
    linear_combination -a*hEq+(a-d)*hRem-(a-d)*hB
  have hBA : IsCoprime B a := by
    rw [show B=d^2+(-t)*a by linarith only [hRem]]
    exact ((hcop.pow_right (n := 2)).add_mul_right_right (-t)).symm
  have hC := hBA.pow_right (n := 3)
  rw [hCube] at hC
  have hP := hC.of_add_mul_right_right
  exact ⟨hP.of_mul_right_right,hP.of_mul_right_left,hCube⟩

/-- The first gap has the same common divisors with the base and the new carry. -/
private theorem gap_gcd_eq {n a d t H : ℤ} (ha : IsCoprime d a) (hH : IsCoprime d H)
    (hEq : n*H=d*(2*a-d)-(a-d)*t) : d.gcd n=d.gcd t := by
  have hsum : d ∣ n*H+a*t := ⟨2*a-d+t, by linear_combination hEq⟩
  have hcancel {q : ℤ} (hq : q∣d) : q∣n ↔ q∣t := by
    have hs := hq.trans hsum
    constructor
    · intro hn
      apply (ha.of_isCoprime_of_dvd_left hq).dvd_of_dvd_mul_left
      simpa only [add_sub_cancel_left] using dvd_sub hs (hn.mul_right H)
    · intro ht
      apply (hH.of_isCoprime_of_dvd_left hq).dvd_of_dvd_mul_right
      simpa only [add_sub_cancel_right] using dvd_sub hs (ht.mul_left a)
  apply dvd_antisymm
  · apply Int.dvd_gcd (Int.gcd_dvd_left d n)
    exact (hcancel (Int.gcd_dvd_left d n)).mp (Int.gcd_dvd_right d n)
  · apply Int.dvd_gcd (Int.gcd_dvd_left d t)
    exact (hcancel (Int.gcd_dvd_left d t)).mpr (Int.gcd_dvd_right d t)

private theorem integral_coordinates {n a b c k : ℤ} (hn : 0<n) (hb : 0<b)
    (hba : b<a) (han : a<n)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hheight : n*a<b^3)
    (hk : k*(a*n^2+b)+a=b*n^5) (hint : n+1∣k+1) :
    ∃ B H : ℤ, 0<c ∧ 0<B ∧ B<a ∧ a∣B-b^2 ∧
      n*B=a^2-a*b+b^2-H ∧ H=B-c := by
  have ha : 0<a := hb.trans hba
  have hS : 0<a*n^2+b := by positivity
  have hc0 : 0<c := by
    apply (mul_pos_iff_of_pos_right hS).mp
    have h1 := mul_lt_mul_of_pos_left hheight hn
    have h2 := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ han ha.le (by decide : 2≠0)) ha
    nlinarith only [hc,h1,h2]
  have hca : c<a := by
    apply lt_of_mul_lt_mul_right (a := a*n^2+b) _ hS.le
    have h1 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hba hb.le (by decide : 3≠0)) hn
    have h2 := mul_lt_mul_of_pos_left han (show 0<a^2*n by positivity)
    nlinarith only [hc,h1,h2,mul_pos ha hb,pow_pos ha 3]
  have hkc : a^2*k=a*b*n^3-b^2*n+c := by
    apply mul_right_cancel₀ hS.ne'
    linear_combination a^2*hk-hc
  obtain ⟨q,hq⟩ := hint
  let B := a^2*q-a*b*(n^2-n+1)+b^2
  have hr : (n+1)*B=a^2-a*b+b^2+c := by
    dsimp [B]
    linear_combination hkc-a^2*hq
  have Cpos : 0<a^2-a*b+b^2 := by
    nlinarith only [mul_pos ha (sub_pos.mpr hba),sq_nonneg b]
  have hB : 0<B := by
    apply pos_of_mul_pos_right (a := n+1) _ (by omega)
    linarith only [hr,Cpos,hc0]
  have hBa : B<a := by
    apply lt_of_mul_lt_mul_left (a := n+1) _ (by omega)
    have h1 := mul_lt_mul_of_pos_left han ha
    nlinarith only [hr,h1,hca,mul_pos hb (sub_pos.mpr hba)]
  have hmod : a∣B-b^2 := ⟨a*q-b*(n^2-n+1),by dsimp [B]; ring⟩
  refine ⟨B,B-c,hc0,hB,hBa,hmod,?_,rfl⟩
  linear_combination hr
private theorem scaled_reduced_height {n a b c B H t u : ℤ} (hn : 0<n) (ha : 0<a)
    (hc : c*(a*n^2+b)=n*b^3-a^3)
    (hB : n*B=u*(a^2-a*b+b^2)-H) (hH : H=B-u*c)
    (hrem : B=u*(a-b)^2-a*t) : n*H=u*(a-b)*(a+b)-b*t := by
  have hk : u*n*(a-b)^2=u*a*b+u*c+a*t*(n+1) := by
    linear_combination hB-hH-(n+1)*hrem
  have hcub : u*(n^2*c+n*b*(a-2*b)+(a-b)*(a+b))-b*t*(n+1)=0 := by
    have h : a*(u*(n^2*c+n*b*(a-2*b)+(a-b)*(a+b))-b*t*(n+1))=0 := by
      linear_combination u*hc+b*hk
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  have h : (n+1)*(u*(a-b)*(a+b)-b*t-n*H)=0 := by
    linear_combination hcub-n*hB-n^2*hH
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by omega))).symm

/-- The original cubic carry becomes a linear identity in the second height. -/
private theorem reduced_height {n a b c B H t : ℤ} (hn : 0<n) (ha : 0<a)
    (hc : c*(a*n^2+b)=n*b^3-a^3)
    (hB : n*B=a^2-a*b+b^2-H) (hH : H=B-c)
    (hrem : B=(a-b)^2-a*t) : n*H=(a-b)*(a+b)-b*t := by
  simpa only [one_mul] using scaled_reduced_height (u := 1) hn ha hc
    (by simpa only [one_mul] using hB) (by simpa only [one_mul] using hH)
    (by simpa only [one_mul] using hrem)
private theorem cubic_from_factor {n a b : ℤ} (hfactor : a*n^2+b ∣ n^7+1) :
    ∃ c : ℤ, c*(a*n^2+b)=n*b^3-a^3 := by
  obtain ⟨D,hD⟩ := hfactor
  refine ⟨n*(b^2-b*(a*n^2)+(a*n^2)^2)-a^3*D,?_⟩
  linear_combination a^3*hD

/-- Recover the full primitive chart without selecting a discriminant root. -/
private theorem strengthen_chart {n a b k : ℤ}
    (hn : 0<n) (hb : 0<b) (hba : b<a) (han : a<n)
    (hdlarge : 33≤a-b) (hdsmall : a≤(a-b)^2) (hab : IsCoprime a b)
    (hfactor : a*n^2+b ∣ n^7+1) (hheight : n*a<b^3)
    (hk : k*(a*n^2+b)+a=b*n^5) (hint : n+1∣k+1) :
    let d := a-b
    3*n^2<10*d^5 ∧ ∃ t B H : ℤ, 0<t ∧ t<d ∧ 0<H ∧ H<B ∧ B<a ∧ H<2*d ∧
      B=d^2-a*t ∧ n*B=a^2-a*d+d^2-H ∧ n*H=d*(2*a-d)-(a-d)*t ∧
      IsCoprime d H ∧ IsCoprime d (n^2+1) ∧ IsCoprime B H ∧
      d.gcd n=d.gcd t ∧ 4*d<H*(2*t^2+3*H) := by
  let d := a-b
  have hd : 0<d := by dsimp [d]; omega
  have hda : d<a := by dsimp [d]; omega
  have ha : 0<a := hb.trans hba
  obtain ⟨c,hc⟩ := cubic_from_factor hfactor
  obtain ⟨B,H,hc0,hBpos,hBa,hmod,hB,hH⟩ := integral_coordinates hn hb hba han hc hheight hk hint
  have htdvd : a∣d^2-B := by
    have hv : a∣d^2-b^2 := ⟨a-2*b, by dsimp [d]; ring⟩
    simpa only [sub_add_sub_cancel] using dvd_add hv (dvd_sub_comm.mp hmod)
  obtain ⟨t,htEq⟩ := htdvd
  have hrem : B=d^2-a*t := by linarith only [htEq]
  have ht : 0<t := by
    apply pos_of_mul_pos_right (a := a) _ ha.le
    change a≤d^2 at hdsmall
    linarith only [hrem,hdsmall,hBa]
  have htd : t<d := by
    by_contra! hbad
    nlinarith only [hrem,hBpos,mul_le_mul_of_nonneg_left hbad ha.le,
      mul_lt_mul_of_pos_right hda hd]
  have hnH := reduced_height hn ha hc hB hH hrem
  change n*H=d*(a+b)-b*t at hnH
  have hHpos : 0<H := by
    apply pos_of_mul_pos_right (a := n) _ hn.le
    nlinarith only [hnH,mul_lt_mul_of_pos_left htd hb,mul_pos hd ha]
  have hHd : H<2*d := by
    apply lt_of_mul_lt_mul_left (a := n) _ hn.le
    nlinarith only [hnH,mul_pos hb ht,mul_lt_mul_of_pos_left han hd,
      mul_lt_mul_of_pos_left (hba.trans han) hd]
  have hB' : n*B=a^2-a*d+d^2-H := by
    dsimp [d]
    linear_combination hB
  have hH' : n*H=d*(2*a-d)-(a-d)*t := by
    dsimp [d] at hnH ⊢
    linear_combination hnH
  have hcop : IsCoprime a d := by
    obtain ⟨x,y,hxy⟩ := hab
    exact ⟨x+y,-y,by dsimp [d]; linear_combination hxy⟩
  obtain ⟨hweight,hbound⟩ :=
    weighted_gap_and_height hn hdlarge (by omega) (by omega) hBpos hda hB' hH' hrem
  obtain ⟨hgH,hgN,_,_⟩ := primitive_second_height hcop.symm hB' hH' hrem
  exact ⟨hbound,t,B,H,ht,htd,hHpos,by omega,hBa,hHd,hrem,hB',hH',hgH,hgN,
    (primitive_pair hcop hB' hH' hrem).1,gap_gcd_eq hcop.symm hgH hH',hweight⟩

end A066023.IntegralCenterGap

namespace OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H1_R1

/-- Small integral carry gaps for the discriminant check. -/
def H1 : Prop :=
  ∀ n A L D k : ℕ, 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1∣k+1 → n+1∣D →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    L+3≤A → A≤(A-L)^2 → n^2<16*(A-L)^5 → A≤L+32 → ¬(n^7+1∣k^7+1)

/-- The remaining gaps retain a primitive second pair and a sharper height bound. -/
def H2 : Prop :=
  ∀ n A L D k : ℕ, 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1∣k+1 → n+1∣D →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    L+3≤A → A≤(A-L)^2 → n^2<16*(A-L)^5 → L+33≤A → 3*n^2<10*(A-L)^5 →
    (let a := (A:ℤ)
     let d := a-L
     ∃ t B H : ℤ, 0<t ∧ t<d ∧ 0<H ∧ H<B ∧ B<a ∧ H<2*d ∧
       B=d^2-a*t ∧ (n:ℤ)*B=a^2-a*d+d^2-H ∧ (n:ℤ)*H=d*(2*a-d)-(a-d)*t ∧
       IsCoprime d H ∧ IsCoprime d ((n:ℤ)^2+1) ∧ IsCoprime B H ∧
       d.gcd (n:ℤ)=d.gcd t ∧ 4*d<H*(2*t^2+3*H)) →
    ¬(n^7+1∣k^7+1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H1_R1_H1_R1.H1 := by
  intro small large n A L D k hn hL hGap hC hAn hSquare hHeight hCoupled hInt hDivD
    hProduct hPow hD2 hAD hLD hnk hk3 hGapThree hSmall hBound
  by_cases h : A≤L+32
  · exact small n A L D k hn hL hGap hC hAn hSquare hHeight hCoupled hInt hDivD
      hProduct hPow hD2 hAD hLD hnk hk3 hGapThree hSmall hBound h
  · have hnZ : 0<(n:ℤ) := by omega
    have hLZ : 0<(L:ℤ) := by omega
    have hLAZ : (L:ℤ)<A := by omega
    have hAnZ : (A:ℤ)<n := by omega
    have hgapZ : 33≤(A:ℤ)-L := by omega
    have hCastGap : ((A-L:ℕ):ℤ)=(A:ℤ)-L := Nat.cast_sub (by omega)
    have hSmallZ : (A:ℤ)≤((A:ℤ)-L)^2 := by
      rw [←hCastGap]
      exact_mod_cast hSmall
    have hHeightZ : (n:ℤ)*A<(L:ℤ)^3 := by exact_mod_cast hHeight
    have hIntZ : (n:ℤ)+1∣(k:ℤ)+1 := by exact_mod_cast hInt
    have hBase : (n:ℤ)^7+1=(D:ℤ)*((A:ℤ)*(n:ℤ)^2+L) := by exact_mod_cast hProduct
    have hFactor : (A:ℤ)*(n:ℤ)^2+L∣(n:ℤ)^7+1 := ⟨D, by simpa only [mul_comm] using hBase⟩
    have hADZ : (A:ℤ)*D+k=(n:ℤ)^5 := by exact_mod_cast hAD
    have hLDZ : (L:ℤ)*D=(k:ℤ)*(n:ℤ)^2+1 := by exact_mod_cast hLD
    have hMoment : (k:ℤ)*((A:ℤ)*(n:ℤ)^2+L)+A=(L:ℤ)*(n:ℤ)^5 := by
      linear_combination (L:ℤ)*hADZ - (A:ℤ)*hLDZ
    obtain ⟨hBoundZ,hCoord⟩ := A066023.IntegralCenterGap.strengthen_chart
      hnZ hLZ hLAZ hAnZ hgapZ hSmallZ hC.isCoprime hFactor hHeightZ hMoment hIntZ
    have hBoundNew : 3*n^2<10*(A-L)^5 := by
      rw [←hCastGap] at hBoundZ
      exact_mod_cast hBoundZ
    exact large n A L D k hn hL hGap hC hAn hSquare hHeight hCoupled hInt hDivD
      hProduct hPow hD2 hAD hLD hnk hk3 hGapThree hSmall hBound (by omega) hBoundNew hCoord

end OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H1_R1
