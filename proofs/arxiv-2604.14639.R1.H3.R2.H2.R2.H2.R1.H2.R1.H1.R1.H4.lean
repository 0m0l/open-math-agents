import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H2.R1.H1.R1.H4

This proves the two nonquartic even exponents through six in the registered weighted window. The square is not new (Schubr, edition 6, DOI 10.5281/zenodo.25035721). The sixth-power proof uses the actual finite numerator and denominator, six exact discrete Taylor identities and original binomial-digit tests. The score is due to Byun and Poznanović, arXiv:2604.14639. This leaf is not the unrestricted conjecture.
-/
-- Credit: @damred
namespace GlasbyPasemanSextic
section
section
namespace Spacing
noncomputable def center6_0 (b:ℝ):ℝ:=(5/2:ℝ)
theorem sixthCenterMatch0 (b t:ℝ) (B:0≤b) (T:t=2*b/(1+b)):
  (10+(-5)*t)/(2*(2-t)^1)=center6_0 b:=by
  have P:0<1+b:=by linarith
  have D:2-t=2/(1+b):=by rw [T];field_simp [P.ne'] <;> ring
  rw [D,T];unfold center6_0;field_simp [P.ne'] <;> ring
noncomputable def center6_1 (b:ℝ):ℝ:=5*(7*b^2+82*b+7)/(144*(1+b))
theorem sixthCenterMatch1 (b t:ℝ) (B:0≤b) (T:t=2*b/(1+b)):
  (70+305*t+(-340)*t^2+85*t^3)/(72*(2-t)^2)=center6_1 b:=by
  have P:0<1+b:=by linarith
  have D:2-t=2/(1+b):=by rw [T];field_simp [P.ne'] <;> ring
  rw [D,T];unfold center6_1;field_simp [P.ne'] <;> ring
noncomputable def center6_2 (b:ℝ):ℝ:=5*(7*b^4+77*b^3+320*b^2+77*b+7)/(864*(1+b)^2)
theorem sixthCenterMatch2 (b t:ℝ) (B:0≤b) (T:t=2*b/(1+b)):
  (280+840*t+820*t^2+(-2455)*t^3+1350*t^4+(-225)*t^5)/(864*(2-t)^3)=center6_2 b:=by
  have P:0<1+b:=by linarith
  have D:2-t=2/(1+b):=by rw [T];field_simp [P.ne'] <;> ring
  rw [D,T];unfold center6_2;field_simp [P.ne'] <;> ring
noncomputable def center6_3 (b:ℝ):ℝ:=(-(1141*b^6-322*b^5-23877*b^4-62364*b^3-23877*b^2-322*b+1141))/(82944*(1+b)^3)
theorem sixthCenterMatch3 (b t:ℝ) (B:0≤b) (T:t=2*b/(1+b)):
  ((-2282)+8309*t+(-1008)*t^2+(-3064)*t^3+(-4148)*t^4+5806*t^5+(-2192)*t^6+274*t^7)/(10368*(2-t)^4)=center6_3 b:=by
  have P:0<1+b:=by linarith
  have D:2-t=2/(1+b):=by rw [T];field_simp [P.ne'] <;> ring
  rw [D,T];unfold center6_3;field_simp [P.ne'] <;> ring
noncomputable section
theorem bounded_center6_1 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |center6_1 b|≤(61/250:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  unfold center6_1
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2]
theorem bounded_center6_2 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |center6_2 b|≤(41/1000:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  have p3:0≤b^3:=pow_nonneg L _
  have u3:b^3≤(1/30000:ℝ)^3:=pow_le_pow_left₀ L H _
  have p4:0≤b^4:=pow_nonneg L _
  have u4:b^4≤(1/30000:ℝ)^4:=pow_le_pow_left₀ L H _
  unfold center6_2
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4]
theorem bounded_center6_3 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |center6_3 b|≤(7/500:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  have p3:0≤b^3:=pow_nonneg L _
  have u3:b^3≤(1/30000:ℝ)^3:=pow_le_pow_left₀ L H _
  have p4:0≤b^4:=pow_nonneg L _
  have u4:b^4≤(1/30000:ℝ)^4:=pow_le_pow_left₀ L H _
  have p5:0≤b^5:=pow_nonneg L _
  have u5:b^5≤(1/30000:ℝ)^5:=pow_le_pow_left₀ L H _
  have p6:0≤b^6:=pow_nonneg L _
  have u6:b^6≤(1/30000:ℝ)^6:=pow_le_pow_left₀ L H _
  unfold center6_3
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4,p5,u5,p6,u6]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4,p5,u5,p6,u6]
def v1 (b:ℝ):ℝ:=(-35*b^2+115*b-35)/(72*b+72)
theorem bounded_v1 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |v1 b|≤(487/1000:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  unfold v1
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2]
def v2 (b:ℝ):ℝ:=(-70*b^4+455*b^3-225*b^2+455*b-70)/(864*(b+1)^2)
theorem bounded_v2 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |v2 b|≤(41/500:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  have p3:0≤b^3:=pow_nonneg L _
  have u3:b^3≤(1/30000:ℝ)^3:=pow_le_pow_left₀ L H _
  have p4:0≤b^4:=pow_nonneg L _
  have u4:b^4≤(1/30000:ℝ)^4:=pow_le_pow_left₀ L H _
  unfold v2
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4]
def v3 (b:ℝ):ℝ:=(3423*b^6+37009*b^5-25081*b^4-3245742*b^3-25081*b^2+37009*b+3423)/(124416*(b+1)^3)
theorem bounded_v3 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |v3 b|≤(7/250:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  have p3:0≤b^3:=pow_nonneg L _
  have u3:b^3≤(1/30000:ℝ)^3:=pow_le_pow_left₀ L H _
  have p4:0≤b^4:=pow_nonneg L _
  have u4:b^4≤(1/30000:ℝ)^4:=pow_le_pow_left₀ L H _
  have p5:0≤b^5:=pow_nonneg L _
  have u5:b^5≤(1/30000:ℝ)^5:=pow_le_pow_left₀ L H _
  have p6:0≤b^6:=pow_nonneg L _
  have u6:b^6≤(1/30000:ℝ)^6:=pow_le_pow_left₀ L H _
  unfold v3
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4,p5,u5,p6,u6]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4,p5,u5,p6,u6]
def e0 (b:ℝ):ℝ:=(80-35*b)/(6)
theorem bounded_e0 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |e0 b|≤14:=by
  unfold e0
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H]
def e1 (b:ℝ):ℝ:=(-35*b^3+315*b^2-365*b+200)/(36)
theorem bounded_e1 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |e1 b|≤(57/10:ℝ):=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  have p3:0≤b^3:=pow_nonneg L _
  have u3:b^3≤(1/30000:ℝ)^3:=pow_le_pow_left₀ L H _
  unfold e1
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3]
def e2 (b:ℝ):ℝ:=(3423*b^5+43659*b^4-64351*b^3-3227912*b^2-31731*b+9086)/(10368*b+10368)
theorem bounded_e2 (b:ℝ) (L:0≤b) (H:b≤1/30000) : |e2 b|≤1:=by
  have p2:0≤b^2:=pow_nonneg L _
  have u2:b^2≤(1/30000:ℝ)^2:=pow_le_pow_left₀ L H _
  have p3:0≤b^3:=pow_nonneg L _
  have u3:b^3≤(1/30000:ℝ)^3:=pow_le_pow_left₀ L H _
  have p4:0≤b^4:=pow_nonneg L _
  have u4:b^4≤(1/30000:ℝ)^4:=pow_le_pow_left₀ L H _
  have p5:0≤b^5:=pow_nonneg L _
  have u5:b^5≤(1/30000:ℝ)^5:=pow_le_pow_left₀ L H _
  unfold e2
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4,p5,u5]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [L,H,p2,u2,p3,u3,p4,u4,p5,u5]
theorem trueOffsetCoefficients (a b:ℝ) (ha:0<a) (ab:a*b=1):
  v1 b= -2*center6_1 b+(7/6)*(5/2)^2/(a+1) ∧
  v2 b= -2*center6_2 b+(7/6)*(2*(5/2)*center6_1 b)/(a+1)-(91/108)*(5/2)^3/(a+1)^2 ∧
  v3 b= -2*center6_3 b+(7/6)*(2*(5/2)*center6_2 b+(center6_1 b)^2)/(a+1)-
    (91/108)*(3*(5/2)^2*center6_1 b)/(a+1)^2 ∧
  12*(a+1)^2/a*v1 b+(35*a-80)/6=b*e0 b ∧
  12*(a+1)^2/a*v2 b-(5*(a+1)/a+2*(a+1))*v1 b=e1 b ∧
  12*(a+1)^2/a*v3 b-(5*(a+1)/a+2*(a+1))*v2 b+(a+1)^2/a*(v1 b)^2=(7553/10368)*a+e2 b := by
  have E:b=a⁻¹ := by apply mul_left_cancel₀ ha.ne'; simpa [ha.ne'] using ab
  subst b
  simp only [v1,v2,v3,e0,e1,e2,center6_1,center6_2,center6_3]
  have h : (0:ℝ)<1+a⁻¹ := by positivity
  have h' : (0:ℝ)<a⁻¹+1 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp [ha.ne',h.ne',h'.ne',show a+1≠0 by linarith] <;> ring
def off6 (a m r:ℤ):ℤ:=12*(a*m-(2*a+1)*r)-7*(a+1)
def quot6 (m r:ℤ):ℤ:=12*(m-2*r)-7
theorem offsetExactRow6 (a m r:ℤ) :
    a*quot6 m r=12*(r+1)+off6 a m r-5 := by unfold quot6 off6;ring
end
end Spacing
end
section
namespace Spacing
/-- The nonzero even offset cuts the large-h window to 0.261(a+1). -/
theorem coarseScale6 (a h z v V:ℝ) (A:11≤a) (H:0<h) (hz:h*z=1)
    (Q:v=(a+1)*V) (gap:v≤ -2) (Vlower:-(52/100)*z-36/a^6≤V):
    h<(261/1000)*(a+1):=by
  have ap:0<a:=by linarith
  have A0:0≤a+1:=by linarith
  have A5:(11:ℝ)^5≤a^5:=pow_le_pow_left₀ (by norm_num) A 5
  have inv:36*(a+1)/a^6≤1/1000:=by
    apply (div_le_iff₀ (pow_pos ap _)).mpr
    have X:=mul_le_mul_of_nonneg_right A5 ap.le
    norm_num at X
    nlinarith only [X,A]
  have F:=mul_le_mul_of_nonneg_left Vlower A0
  have J:(1999/1000)≤(52/100)*(a+1)*z:=by
    rw [←Q] at F
    have id:(a+1)*(-(52/100)*z-36/a^6)=(-(52/100)*(a+1)*z)-36*(a+1)/a^6:=by ring
    rw [id] at F;linarith
  have T:=mul_le_mul_of_nonneg_right J H.le
  have id:(52/100)*(a+1)*z*h=(52/100)*(a+1):=by linear_combination ((52/100)*(a+1))*hz
  rw [id] at T;linarith
theorem evenNegative6 (a m r:ℤ) (A:Odd a) (H:off6 a m r<0):off6 a m r≤ -2:=by
  obtain ⟨j,J⟩:=A
  have E:off6 a m r=2*(6*(a*m-(2*a+1)*r)-7*(j+1)):=by unfold off6;rw [J];ring
  omega
end Spacing
end
section
namespace GPBinomialFixedRoot
noncomputable def rootP6D3 (x:ℝ):ℝ := (1/1:ℝ)*x^0+(-1/6:ℝ)*x^1+(7/72:ℝ)*x^2+(-91/1296:ℝ)*x^3
theorem rootP6D3Sign (x:ℝ) (X:0≤x) (small:x<1) : 0 ≤ rootP6D3 x ∧ (1+x)*(rootP6D3 x)^6 ≤ 1 := by
  let t:=x/(1-x);let d:=1+t
  have t0:0≤t:=div_nonneg X (by linarith)
  have dp:0<d:=by dsimp only [d];linarith
  have conv:x=t/d:=by
    apply (eq_div_iff dp.ne').mpr;dsimp [d,t];field_simp [show 1-x≠0 by linarith] <;> ring
  let b:ℝ:=(1/1:ℝ)*t^0*d^3+(-1/6:ℝ)*t^1*d^2+(7/72:ℝ)*t^2*d^1+(-91/1296:ℝ)*t^3*d^0
  have e:rootP6D3 (t/d)*d^3=b:=by
    unfold rootP6D3;dsimp only [b];field_simp [dp.ne'] <;> ring
  have bpos:0≤b:=by dsimp only [b,d];ring_nf;positivity
  have es:(1+t/d)*(rootP6D3 (t/d))^6*d^19=(d+t)*b^6 := by
    rw [←e];field_simp [dp.ne'] <;> ring
  rw [conv];constructor
  · apply nonneg_of_mul_nonneg_left _ (pow_pos dp 3);simpa only [e] using bpos
  · apply (le_of_mul_le_mul_right _ (pow_pos dp 19))
    rw [es,one_mul];apply sub_nonneg.mp;dsimp only [b,d];ring_nf;positivity
noncomputable def rootP6D4 (x:ℝ):ℝ := (1/1:ℝ)*x^0+(-1/6:ℝ)*x^1+(7/72:ℝ)*x^2+(-91/1296:ℝ)*x^3+(1729/31104:ℝ)*x^4
theorem rootP6D4Sign (x:ℝ) (X:0≤x) (small:x<1) : 0 ≤ rootP6D4 x ∧ 1 ≤ (1+x)*(rootP6D4 x)^6 := by
  let t:=x/(1-x);let d:=1+t
  have t0:0≤t:=div_nonneg X (by linarith)
  have dp:0<d:=by dsimp only [d];linarith
  have conv:x=t/d:=by
    apply (eq_div_iff dp.ne').mpr;dsimp [d,t];field_simp [show 1-x≠0 by linarith] <;> ring
  let b:ℝ:=(1/1:ℝ)*t^0*d^4+(-1/6:ℝ)*t^1*d^3+(7/72:ℝ)*t^2*d^2+(-91/1296:ℝ)*t^3*d^1+(1729/31104:ℝ)*t^4*d^0
  have e:rootP6D4 (t/d)*d^4=b:=by
    unfold rootP6D4;dsimp only [b];field_simp [dp.ne'] <;> ring
  have bpos:0≤b:=by dsimp only [b,d];ring_nf;positivity
  have es:(1+t/d)*(rootP6D4 (t/d))^6*d^25=(d+t)*b^6 := by
    rw [←e];field_simp [dp.ne'] <;> ring
  rw [conv];constructor
  · apply nonneg_of_mul_nonneg_left _ (pow_pos dp 4);simpa only [e] using bpos
  · apply (le_of_mul_le_mul_right _ (pow_pos dp 25))
    rw [es,one_mul];apply sub_nonneg.mp;dsimp only [b,d];ring_nf;positivity
theorem slope6 (y d:ℝ) (Y:97/100≤y) (D:0 ≤ d) :
    13*d ≤ 3*((y+d)^6-y^6) := by
  obtain ⟨u,U,E⟩ : ∃u:ℝ,0≤u ∧ y=97/100+u:=⟨y-97/100,by linarith,by ring⟩
  subst y;apply sub_nonneg.mp;ring_nf;positivity
theorem actualSixthBracket (a n x y:ℝ) (A:0<a) (N:0<n) (X:0≤x) (small:x<1)
    (Y:97/100≤y)
    (L:y^6≤1/(1+x)) (R:n*(1/(1+x)-y^6)≤13/a^6) :
    n*(rootP6D3 x-y)≤3/a^6 ∧ y≤rootP6D4 x := by
  have pos:0<1+x:=by linarith
  obtain ⟨_,D3⟩:=rootP6D3Sign x X small
  obtain ⟨U0,D4⟩:=rootP6D4Sign x X small
  have lo:(rootP6D3 x)^6 ≤ 1/(1+x) := (le_div_iff₀ pos).mpr (by nlinarith only [D3])
  have hi:1/(1+x) ≤ (rootP6D4 x)^6 := (div_le_iff₀ pos).mpr (by nlinarith only [D4])
  constructor
  · by_cases s: y ≤ rootP6D3 x
    · have C:=slope6 y (rootP6D3 x-y) Y (sub_nonneg.mpr s)
      rw [show y+(rootP6D3 x-y)=rootP6D3 x by ring] at C
      have V:=mul_le_mul_of_nonneg_left C N.le
      have W:=mul_le_mul_of_nonneg_left lo N.le
      simp only [div_eq_mul_inv] at V W R ⊢
      nlinarith only [V,W,R]
    · have M:=mul_nonpos_of_nonneg_of_nonpos N.le (sub_nonpos.mpr (le_of_not_ge s))
      exact M.trans (by positivity)
  · by_contra! b
    have V:=pow_lt_pow_left₀ b U0 (by decide : (6:ℕ)≠0)
    linarith only [V,L,hi]
theorem trueSexticRootOffset (a n H y V:ℝ) (A:0<a) (N:0<n) (H0:0≤H) (Hn:H<n)
    (Y:97/100≤y) (L:y^6≤1/(1+H/n)) (R:n*(1/(1+H/n)-y^6)≤13/a^6)
    (E:V=5-12*n*(1-y)) :
    |V-(5-2*H+(7/6)*H^2/n-(91/108)*H^3/n^2)| ≤ H^4/n^3+36/a^6 := by
  obtain ⟨L0,H0'⟩:=actualSixthBracket a n (H/n) y A N (div_nonneg H0 N.le)
    ((div_lt_one N).mpr Hn) Y L R
  let B:=5-2*H+(7/6)*H^2/n-(91/108)*H^3/n^2
  have L3: 5-12*n*(1-rootP6D3 (H/n))=B := by
    dsimp only [B,rootP6D3];field_simp [N.ne'] <;> ring
  have L4: 5-12*n*(1-rootP6D4 (H/n))=B+(1729/2592)*H^4/n^3 := by
    dsimp only [B,rootP6D4];field_simp [N.ne'] <;> ring
  have U:=mul_le_mul_of_nonneg_left H0' N.le
  change |V-B|≤_
  rw [abs_le]
  have h4:0≤H^4/n^3:=by positivity
  have e0:0≤36/a^6:=by positivity
  simp only [div_eq_mul_inv] at L0 U L3 L4 E h4 e0 ⊢
  constructor <;> nlinarith only [L0,U,L3,L4,E,h4,e0]
end GPBinomialFixedRoot
end
section
namespace Spacing
/-- Absolute-error combinators for the first three moments of this exact finite binomial row. -/
theorem sum6 (x y X Y:ℝ) (L:|x|≤X) (R:|y|≤Y): |x+y|≤X+Y:=
  (abs_add_le _ _).trans (add_le_add L R)
theorem prod6 (x y X Y:ℝ) (L:|x|≤X) (R:|y|≤Y): |x*y|≤X*Y:=by
  rw [abs_mul];exact mul_le_mul L R (abs_nonneg _) ((abs_nonneg _).trans L)
theorem scale6 (x c X:ℝ) (C:0≤c) (L:|x|≤X): |c*x|≤c*X:=by
  rw [abs_mul,abs_of_nonneg C];exact mul_le_mul_of_nonneg_left L C
theorem peel6 (e c z U V T:ℝ) (k:ℕ) (Z:0≤z) (E:|e|≤U*z^(k+1))
    (C:|c|≤V) (B:U*z+V≤T) : |e+c*z^k|≤T*z^k:=by
  have P:=prod6 c (z^k) V (z^k) C (by rw [abs_of_nonneg (pow_nonneg Z _)])
  have W:=sum6 e (c*z^k) _ _ E P
  have Q:=mul_le_mul_of_nonneg_right B (pow_nonneg Z k)
  rw [pow_succ] at W;nlinarith only [W,Q]
theorem trueHighMoments6 (b z H:ℝ) (B:0≤b) (M:b≤1/30000) (Z:0≤z) (U:z≤1/391) (hp:0≤H)
    (E:|H-(5/2+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b)|≤(71/1000)*z^4):
    H≤2501/1000 ∧
    |H^2-((5/2)^2+2*(5/2)*center6_1 b*z+(2*(5/2)*center6_2 b+(center6_1 b)^2)*z^2)|≤(1/10)*z^3 ∧
    |H^3-((5/2)^3+3*(5/2)^2*center6_1 b*z)|≤(5/4)*z^2 := by
  let c1:=center6_1 b;let c2:=center6_2 b;let c3:=center6_3 b
  let s:=H-5/2
  let e2:=s-c1*z
  let e3:=e2-c2*z^2
  let e4:=e3-c3*z^3
  have C1:|c1|≤244/1000:=by dsimp only [c1];linarith only [bounded_center6_1 b B M]
  have C2:=bounded_center6_2 b B M
  have C3:|c3|≤14/1000:=by dsimp only [c3];linarith only [bounded_center6_3 b B M]
  have P4:|e4|≤(71/1000)*z^4:=by
    convert E using 2 <;> dsimp only [e4,e3,e2,s,c1,c2,c3] <;> ring
  have P3:|e3|≤(15/1000)*z^3:=by
    have X:=peel6 e4 c3 z (71/1000) (14/1000) (15/1000) 3 Z P4 C3 (by linarith)
    simpa only [e4,sub_add_cancel] using X
  have P2:|e2|≤(42/1000)*z^2:=by
    have X:=peel6 e3 c2 z (15/1000) (41/1000) (42/1000) 2 Z P3 C2 (by linarith)
    simpa only [e3,sub_add_cancel] using X
  have P1:|s|≤(245/1000)*z:=by
    have X:=peel6 e2 c1 z (42/1000) (244/1000) (245/1000) 1 Z (by simpa using P2) C1 (by linarith)
    simpa only [pow_one,e2,sub_add_cancel] using X
  have HH:H≤2501/1000:=by
    have X:=le_abs_self s;dsimp only [s] at X;linarith
  refine ⟨HH,?_,?_⟩
  · have S1:|c1*z|≤(244/1000)*z:=prod6 c1 z _ _ C1 (by rw [abs_of_nonneg Z])
    have S2:=sum6 s (c1*z) _ _ P1 S1
    have F:=prod6 e2 (s+c1*z) _ _ P2 S2
    have D:=scale6 e3 5 _ (by norm_num) P3
    have Q:=sum6 (5*e3) (e2*(s+c1*z)) _ _ D F
    have ident:H^2-((5/2)^2+2*(5/2)*center6_1 b*z+(2*(5/2)*center6_2 b+(center6_1 b)^2)*z^2)=
      5*e3+e2*(s+c1*z):=by dsimp only [e3,e2,s,c1,c2];ring
    rw [ident];nlinarith only [Q,pow_nonneg Z 3]
  · have F0:=prod6 s s _ _ P1 P1
    have G:|H+5|≤7501/1000:=by rw [abs_of_nonneg (by linarith)];linarith
    have F:=prod6 (s*s) (H+5) _ _ F0 G
    have D:=scale6 e2 (75/4) _ (by norm_num) P2
    have T:=sum6 ((75/4)*e2) ((s*s)*(H+5)) _ _ D F
    have ident:H^3-((5/2)^3+3*(5/2)^2*center6_1 b*z)=(75/4)*e2+(s*s)*(H+5):=by
      dsimp only [e2,s,c1];ring
    rw [ident];nlinarith only [T,sq_nonneg z]
end Spacing
end
section
namespace Spacing
/-- The nonnegative numerator error is needed only for the lower side. This matters when
the scaled width tends to zero on a fixed integer weight. -/
theorem oneSidedRoot6 (a n H y V:ℝ) (A:0<a) (N:0<n) (HP:0≤H) (HN:H<n)
    (Y:97/100≤y) (RN:y^6≤1/(1+H/n)) (ern:n*(1/(1+H/n)-y^6)≤13/a^6)
    (ev:V=5-12*n*(1-y)) :
    V-(5-2*H+(7/6)*H^2/n-(91/108)*H^3/n^2)≤H^4/n^3 := by
  obtain ⟨_,U⟩:=GPBinomialFixedRoot.actualSixthBracket a n (H/n) y A N (div_nonneg HP N.le)
    ((div_lt_one N).mpr HN) Y RN ern
  have E:5-12*n*(1-GPBinomialFixedRoot.rootP6D4 (H/n))=
    5-2*H+(7/6)*H^2/n-(91/108)*H^3/n^2+(1729/2592)*H^4/n^3:=by
    unfold GPBinomialFixedRoot.rootP6D4;field_simp [N.ne'] <;> ring
  have mono:=mul_le_mul_of_nonneg_left (sub_le_sub_left U 1) (show 0≤12*n by positivity)
  have V0:V≤5-12*n*(1-GPBinomialFixedRoot.rootP6D4 (H/n)):=by
    rw [ev];exact sub_le_sub_left mono 5
  rw [E] at V0
  have hp:0≤H^4/n^3:=by positivity
  have scaled:(1729/2592:ℝ)*(H^4/n^3)≤H^4/n^3:=mul_le_of_le_one_left hp (by norm_num)
  rw [show (1729/2592:ℝ)*H^4/n^3=(1729/2592)*(H^4/n^3) by ring] at V0
  linarith only [V0,scaled]
theorem coarseCoefficients6 (b:ℝ) (L:0≤b) (M:b≤1/11):
    0≤center6_1 b ∧ center6_1 b≤47/100 ∧ -(487/1000)≤v1 b ∧ v1 b≤ -(3/10):=by
  have D:0<1+b:=by linarith
  have U:b^2≤(1/11:ℝ)^2:=pow_le_pow_left₀ L M _
  have P:=sq_nonneg b
  have U':b^2≤b/11:=by nlinarith only [mul_le_mul_of_nonneg_right M L]
  unfold center6_1 v1
  refine ⟨by positivity,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr;nlinarith only [L,M,U,P,U']
  · apply (le_div_iff₀ (by positivity)).mpr;nlinarith only [L,M,U,P,U']
  · apply (div_le_iff₀ (by positivity)).mpr;nlinarith only [L,M,U,P,U']
theorem coarseMeanMoments6 (b z H:ℝ) (B:0≤b) (M:b≤1/11) (Z:0≤z) (U:z≤1/391)
    (E:|H-(5/2+z*center6_1 b)|≤6*z^2) (HP:0≤H):
    H≤2502/1000 ∧ |H^2-(5/2)^2|≤(244/100)*z:=by
  obtain ⟨C0,C,_,_⟩:=coarseCoefficients6 b B M
  have Cabs:|center6_1 b|≤47/100:=by rwa [abs_of_nonneg C0]
  have C':=prod6 z (center6_1 b) z (47/100) (by rw [abs_of_nonneg Z]) Cabs
  have S:=sum6 (H-(5/2+z*center6_1 b)) (z*center6_1 b) _ _ E C'
  rw [show H-(5/2+z*center6_1 b)+z*center6_1 b=H-5/2 by ring] at S
  have U2:=mul_le_mul_of_nonneg_right U Z
  have S':|H-5/2|≤(486/1000)*z:=by nlinarith only [S,U2,Z]
  have HH:H≤2502/1000:=by linarith only [le_abs_self (H-5/2),S',U]
  have W:|H+5/2|≤5002/1000:=by rw [abs_of_nonneg (by linarith)];linarith
  have B2:=prod6 (H-5/2) (H+5/2) _ _ S' W
  rw [show (H-5/2)*(H+5/2)=H^2-(5/2)^2 by ring] at B2
  exact ⟨HH,by nlinarith only [B2,Z]⟩
end Spacing
end
section
namespace Spacing
/-- An actual coarse finite mean suffices for the one-sided offset, uniformly in arbitrarily high rows. -/
theorem signedCoarseOffset6 (a b n z H y V:ℝ) (A:11≤a) (B:0≤b) (M:b≤1/11)
    (ab:a*b=1) (N:100≤n) (nz:n*z=a+1) (Z:0<z) (U:z≤1/391) (hp:0≤H)
    (E:|H-(5/2+z*center6_1 b)|≤6*z^2)
    (Y:97/100≤y) (RN:y^6≤1/(1+H/n)) (ern:n*(1/(1+H/n)-y^6)≤13/a^6)
    (ev:V=5-12*n*(1-y)):
    V<0 ∧ -(52/100)*z-36/a^6≤V:=by
  let d:=1/(a+1)
  have ap:0<a:=by linarith
  have np:0<n:=by linarith
  have pp:0<a+1:=by linarith
  have dp:0≤d:=by dsimp only [d];positivity
  have dc:d≤1/12:=by dsimp only [d];apply one_div_le_one_div_of_le (by norm_num);linarith
  obtain ⟨_,_,vl,vu⟩:=coarseCoefficients6 b B M
  obtain ⟨HH,H2⟩:=coarseMeanMoments6 b z H B M Z.le U E hp
  have H3:H^3≤16:=(pow_le_pow_left₀ hp HH 3).trans (by norm_num)
  have H4:H^4≤40:=(pow_le_pow_left₀ hp HH 4).trans (by norm_num)
  have hn:H<n:=by linarith
  have rt:=GPBinomialFixedRoot.trueSexticRootOffset a n H y V ap np hp hn Y RN ern ev
  have ru:=oneSidedRoot6 a n H y V ap np hp hn Y RN ern ev
  have den:1/n=d*z:=by dsimp only [d];field_simp [np.ne',pp.ne'];nlinarith only [nz]
  let pref:=5-2*H+(7/6)*H^2/n-(91/108)*H^3/n^2
  let e:=H-(5/2+z*center6_1 b)
  let f:=(7/6)*d*z*(H^2-(5/2)^2)
  let g:=(91/108)*d^2*z^2*H^3
  have CO:pref-v1 b*z= -(2*e)+f-g:=by
    obtain ⟨J,_,_,_,_,_⟩:=trueOffsetCoefficients a b ap ab
    have i2:(7/6)*H^2/n=(7/6)*H^2*d*z:=by
      calc
        _ = ((7/6)*H^2)*(1/n) := by ring
        _ = _ := by rw [den];ring
    have i3:(91/108)*H^3/n^2=(91/108)*H^3*(d*z)^2:=by rw [←den];ring
    dsimp only [pref,e,f,g];rw [J,i2,i3];dsimp only [d];ring
  have eL:|2*e|≤2*(6*z^2):=scale6 e 2 _ (by norm_num) E
  have fL:|f|≤(7/6)*d*z*((244/100)*z):=scale6 (H^2-(5/2)^2) _ _ (by positivity) H2
  have absH:|H^3|≤16:=by rwa [abs_of_nonneg (pow_nonneg hp _)]
  have gL:|g|≤(91/108)*d^2*z^2*16:=scale6 (H^3) _ _ (by positivity) absH
  have t1:=abs_add_le (-(2*e)) f;rw [abs_neg] at t1
  have t2:=abs_add_le (-(2*e)+f) (-g);rw [←sub_eq_add_neg,abs_neg] at t2
  have D1:=mul_le_mul_of_nonneg_right dc (sq_nonneg z)
  have D2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp dc 2) (sq_nonneg z)
  have PC:|pref-v1 b*z|≤(1235/100)*z^2:=by rw [CO];nlinarith only [eL,fL,gL,t1,t2,D1,D2,sq_nonneg z]
  have C:H^4/n^3=H^4*(d*z)^3:=by rw [←den];ring
  have d3: d^3*z≤(1/12:ℝ)^3*(1/391):=mul_le_mul (pow_le_pow_left₀ dp dc 3) U Z.le (by norm_num)
  have T:=mul_le_mul_of_nonneg_right d3 (sq_nonneg z)
  have TC:H^4/n^3≤(1/1000)*z^2:=by rw [C];nlinarith only [T,mul_le_mul_of_nonneg_right H4 (pow_nonneg (mul_nonneg dp Z.le) 3),sq_nonneg z]
  change |V-pref|≤_ at rt;change V-pref≤_ at ru
  obtain ⟨P0,P1⟩:=abs_le.mp PC
  obtain ⟨R0,_⟩:=abs_le.mp rt
  have A1:=mul_le_mul_of_nonneg_right vu Z.le
  have A2:=mul_le_mul_of_nonneg_right vl Z.le
  have ZZ:=mul_le_mul_of_nonneg_right U Z.le
  constructor <;> nlinarith only [P0,P1,ru,R0,TC,A1,A2,ZZ,Z]
end Spacing
end
section
noncomputable section
namespace GPCubicExact
def ratio (m a i : ℝ) := i/(a*(m+1-i))
theorem ratio_nonneg (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
    (hi : 0 ≤ i) (hi' : i ≤ R) : 0 ≤ ratio m a i ∧ ratio m a i ≤ ratio m a R := by
  have P : 0 < m+1-R := by linarith
  have Q : 0 < m+1-i := by linarith
  unfold ratio
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ R/(a*(m+1-i)) := div_le_div_of_nonneg_right hi' (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hR.le (by positivity) (by gcongr <;> linarith)

theorem ratio_diff (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
    (hi : 0 ≤ i) (hi' : i+1 ≤ R) :
    0 ≤ ratio m a (i+1)-ratio m a i ∧
        ratio m a (i+1)-ratio m a i ≤ (2/R)*ratio m a R := by
  let U := m+1-R
  have u0 : 0 < U := by dsimp [U];linarith
  have h1 : U ≤ m+1-i := by dsimp [U];linarith
  have h2 : U ≤ m-i := by dsimp [U];linarith
  have q1 : 0 < m+1-i := by linarith
  have q2 : 0 < m-i := by linarith
  have eq : ratio m a (i+1)-ratio m a i = (m+1)/(a*(m-i)*(m+1-i)) := by
    unfold ratio
    rw [show m+1-(i+1)=m-i by ring]
    field_simp;ring
  have mx : m+1 ≤ 2*U := by dsimp [U];linarith
  have d0 : 0 < a*U*U := by positivity
  have dk : a*U*U ≤ a*(m-i)*(m+1-i) := by gcongr
  rw [eq]
  have mp : 0 < m+1 := by linarith
  refine ⟨div_nonneg mp.le (mul_pos (mul_pos ha q2) q1).le,?_⟩
  calc
    _ ≤ (2*U)/(a*(m-i)*(m+1-i)) := div_le_div_of_nonneg_right mx (by positivity)
    _ ≤ (2*U)/(a*U*U) := div_le_div_of_nonneg_left (by positivity) d0 dk
    _ = _ := by unfold ratio;change _ = (2/R)*(R/(a*U));field_simp <;> ring

end GPCubicExact

end
end
section
noncomputable section
namespace GPAllRows
structure RowCoords where
  a : ℝ
  m : ℝ
  r : ℝ
namespace RowCoords
def A (w:RowCoords):ℝ:=w.a+1
def n (w:RowCoords):ℝ:=w.r+1
def U (w:RowCoords):ℝ:=w.m+1-w.r
def u (w:RowCoords):ℝ:=w.a*w.m-(2*w.a+1)*w.r
def c (w:RowCoords):ℝ:=1-w.u/w.A
def t (w:RowCoords):ℝ:=w.a*(w.m-w.r)/w.n
def kap (w:RowCoords):ℝ:=w.a*w.U/w.r
theorem identities (w:RowCoords) (az:0<w.a) (rz:0<w.r) (mr:w.r<w.m) (right:w.r≤w.U) :
    0<w.A ∧ 0<w.n ∧ 0<w.kap ∧ 0≤w.t/w.kap ∧ w.t/w.kap≤1 ∧
    1≤w.n*(1-w.t/w.kap) ∧ w.n*(1-w.t/w.kap)≤2 ∧
    w.t/w.A=1-w.c/w.n ∧ 1/w.kap=GPCubicExact.ratio w.m w.a w.r := by
  have ap:0<w.A:=by dsimp [A];linarith
  have np:0<w.n:=by dsimp [n];linarith
  have up:0<w.U:=rz.trans_le right
  have kp:0<w.kap:=by dsimp only [kap];positivity
  have tp:0<w.t:=by dsimp only [t];exact div_pos (mul_pos az (sub_pos.mpr mr)) np
  have key:w.n*(1-w.t/w.kap)=1+w.r/w.U := by
    dsimp [n,t,kap,U] at *
    field_simp [az.ne',rz.ne',up.ne',np.ne'] <;> ring
  have E:1≤w.n*(1-w.t/w.kap):=by rw [key];linarith only [div_nonneg rz.le up.le]
  have F:w.n*(1-w.t/w.kap)≤2:=by rw [key];linarith only [(div_le_one up).mpr right]
  have q:w.t/w.kap≤1:=by
    have nonneg:0≤w.n*(1-w.t/w.kap):=by linarith only [E]
    linarith only [nonneg_of_mul_nonneg_right nonneg np]
  refine ⟨ap,np,kp,(div_pos tp kp).le,q,E,F,?_,?_⟩
  · dsimp [t,n,c,u,A] at *;field_simp [ap.ne',np.ne'] <;> ring
  · change 1/(w.a*w.U/w.r)=w.r/(w.a*w.U);rw [one_div_div]
theorem rangeC (w:RowCoords) (az:0<w.a) (lower:-w.a-2≤w.u) (upper:w.u<w.A) :
    0≤w.c ∧ w.c≤3 := by
  have Apos:0<w.A:=by dsimp [A];linarith
  have W:w.u/w.A<1:=(div_lt_one Apos).mpr upper
  have S:(-2:ℝ)≤w.u/w.A:=(le_div_iff₀ Apos).mpr (by dsimp [A];linarith only [lower,az])
  dsimp only [c];constructor <;> linarith only [W,S]
end RowCoords
end GPAllRows
end
end
section
open Finset
noncomputable section
open GPCubicExact
namespace GPAllRows
variable (l : ℕ)
def term (m a i : ℕ) : ℕ := (m.choose i * a^i)^l
def num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term l m a i
def rev (m a r : ℕ) : ℝ := (num l m a r:ℝ)/(term l m a r:ℝ)
theorem term_pos (m a i : ℕ) (ha : 0 < a) (hi : i ≤ m) : 0 < term l m a i := by
  unfold term
  exact pow_pos (mul_pos (Nat.choose_pos hi) (pow_pos ha _)) _
theorem num_pos (m a i : ℕ) : 0 < num l m a i := by
  have H := single_le_sum (f:=term l m a) (fun u _ => Nat.zero_le _) (by simp : 0∈range (i+1))
  have J : term l m a 0=1 := by simp [term]
  unfold num;omega
theorem num_step (m a i : ℕ) : num l m a (i+1)=num l m a i+term l m a (i+1) := by
  unfold num;rw [sum_range_succ]
theorem term_step (m a i : ℕ) : (i+1)^l * term l m a (i+1) = (a*(m-i))^l * term l m a i := by
  have H : (i+1)*(m.choose (i+1)*a^(i+1))=(a*(m-i))*(m.choose i*a^i) := by
    calc _ = (m.choose (i+1)*(i+1))*(a^i*a) := by rw [pow_succ];ring
         _ = _ := by rw [Nat.choose_succ_right_eq];ring
  calc _ = ((i+1)*(m.choose (i+1)*a^(i+1)))^l := by simp only [term,mul_pow]
       _ = _ := by rw [H];simp only [term,mul_pow]
theorem reverse_step (m a i : ℕ) (ha : 0 < a) (hi : i < m) :
    rev l m a (i+1) = 1+(ratio m a (i+1))^l * rev l m a i := by
  have p := term_pos l m a i ha (by omega)
  have p' := term_pos l m a (i+1) ha (by omega)
  have q : 0 < (term l m a i:ℝ) := by exact_mod_cast p
  have q' : 0 < (term l m a (i+1):ℝ) := by exact_mod_cast p'
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have d : 0 < (m:ℝ)-(i:ℝ) := by
    have H : (i:ℝ) < m := by exact_mod_cast hi
    linarith
  have V := congrArg (fun z : ℕ => (z:ℝ)) (term_step l m a i)
  push_cast [Nat.cast_sub (by omega : i ≤ m)] at V
  simp only [rev,num_step,Nat.cast_add]
  unfold ratio
  rw [show (m:ℝ)+1-((i:ℝ)+1)=(m:ℝ)-i by ring]
  rw [div_pow]
  field_simp [q.ne',q'.ne',A.ne',d.ne',pow_ne_zero l (mul_ne_zero A.ne' d.ne')]
  nlinarith only [congrArg (fun z : ℝ => z*(num l m a i:ℝ)) V]
theorem rev_zero (m a : ℕ) : rev l m a 0 = 1 := by simp [rev,num,term]
end GPAllRows

end
end
section
namespace GPAllRows
theorem numerator_ratio_id (l m a r : ℕ) (ha : 0 < a) (hrm : r < m) :
    let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
    (num l m a (r+1):ℝ)/(((a:ℝ)+1)^l*(num l m a r:ℝ)) =
      1/((a:ℝ)+1)^l+(t0/((a:ℝ)+1))^l/(rev l m a r) := by
  let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
  have dp : 0 < (term l m a r:ℝ) := by exact_mod_cast term_pos l m a r ha (by omega)
  have np : 0 < (num l m a r:ℝ) := by exact_mod_cast num_pos l m a r
  have ap : 0 < (a:ℝ)+1 := by positivity
  have rp : 0 < (r:ℝ)+1 := by positivity
  have h1 := congrArg (fun z : ℕ => (z:ℝ)) (term_step l m a r)
  push_cast [Nat.cast_sub (by omega : r ≤ m)] at h1
  have hT : (term l m a (r+1):ℝ)=t0^l*(term l m a r:ℝ) := by
    dsimp [t0]
    rw [div_pow]
    field_simp [pow_ne_zero l rp.ne']
    linear_combination h1
  rw [num_step,Nat.cast_add,hT]
  unfold rev
  change _ = 1/((a:ℝ)+1)^l+(t0/((a:ℝ)+1))^l/((num l m a r:ℝ)/(term l m a r:ℝ))
  have scalar (A U V t : ℝ) (A0 : 0 < A) (U0 : 0 < U) (V0 : 0 < V) :
      (U+t^l*V)/(A^l*U)=1/A^l+(t/A)^l/(U/V) := by
    rw [div_pow]
    field_simp [A0.ne',U0.ne',V0.ne',pow_ne_zero l A0.ne'] <;> ring
  exact scalar _ _ _ t0 ap np dp

theorem wrong_side (l:ℕ) (lp:0<l) (A T RN t0 kap S : ℝ) (ha : 0 < A) (ts : 1 ≤ T) (ss : 1 ≤ S)
    (tSide : A ≤ t0) (kSide : A < kap) (revLo : 0 ≤ 1/S-(1-(1/kap)^l))
    (mul1 : RN*T=1) (id : RN=1/A^l+(t0/A)^l/S) : False := by
  have a0 : 0<A := by linarith
  have k0 : 0<kap := by linarith
  have s0 : 0<S := by linarith
  have t1 : 1 ≤ t0/A := (one_le_div a0).mpr tSide
  have ww : 1 ≤ (t0/A)^l := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) t1 l
  have ks : (1/kap)^l < 1/A^l := by
    rw [div_pow,one_pow]
    exact one_div_lt_one_div_of_lt (pow_pos a0 l) (pow_lt_pow_left₀ kSide a0.le lp.ne')
  have ws := div_le_div_of_nonneg_right ww s0.le
  have rn : 1 < RN := by linarith
  have H := mul_le_mul_of_nonneg_left ts (by linarith : 0≤RN)
  linarith
theorem bernoulliTwo (p : ℕ) (d : ℝ) (D : 0 ≤ d) (D1 : d ≤ 1) :
    0 ≤ (1-d)^p-(1-(p:ℝ)*d) ∧
     (1-d)^p-(1-(p:ℝ)*d) ≤ (p:ℝ)*((p:ℝ)-1)/2*d^2 := by
  induction p with
  | zero => norm_num
  | succ k ih =>
    let e := (1-d)^k-(1-(k:ℝ)*d)
    have e0 : 0 ≤ e := ih.1
    have e1 : e ≤ (k:ℝ)*((k:ℝ)-1)/2*d^2 := ih.2
    have d0 : 0 ≤ 1-d := sub_nonneg.mpr D1
    have d1 : 1-d ≤ 1 := by linarith
    have L := mul_nonneg d0 e0
    have U := mul_le_mul_of_nonneg_right d1 e0
    have Q : 0 ≤ (k:ℝ)*d^2 := by positivity
    have E : (1-d)^(k+1)-(1-((k+1:ℕ):ℝ)*d)=(1-d)*e+(k:ℝ)*d^2 := by
      dsimp [e];push_cast;rw [pow_succ];ring
    rw [E];push_cast
    constructor <;> nlinarith only [L,U,e1,Q]
theorem splitNumerator (p:ℕ) (A kap t S RN:ℝ) (A0:0<A) (K:0<kap)
    (id:RN=1/A^p+(t/A)^p/S) :
    RN=(t/A)^p+(1-(t/kap)^p)/A^p+
      (t/A)^p*(1/S-(1-(1/kap)^p)) := by
  rw [id];simp only [div_pow,one_pow]
  field_simp [pow_ne_zero _ A0.ne',pow_ne_zero _ K.ne'] <;> ring
end GPAllRows
end
section
namespace GPCubicExact
-- Finite stable recurrence for a varying ratio, requiring no infinite sums or calculus.
theorem ratio_enclosure (K : ℕ) (u S : ℕ → ℝ) (Y δ E : ℝ)
    (hy : Y < 1) (dy : 0 ≤ δ) (E0 : 0 ≤ E)
    (H0 : u 0=0) (S0 : S 0=1)
    (hu : ∀ i ≤ K, 0 ≤ u i ∧ u i ≤ Y)
    (diff : ∀ i < K, 0 ≤ u (i+1)-u i ∧ u (i+1)-u i ≤ δ)
    (rec : ∀ i < K, S (i+1)=1+u (i+1)*S i)
    (stable : Y*(δ/(1-Y)^2+E) ≤ E) :
    1 ≤ S K ∧ 0 ≤ 1/(1-u K)-S K ∧ 1/(1-u K)-S K ≤ E := by
  have H (i : ℕ) (hi : i ≤ K) : 1 ≤ S i ∧ 0 ≤ 1/(1-u i)-S i ∧ 1/(1-u i)-S i ≤ E := by
    induction i with
    | zero => simp [H0,S0,E0]
    | succ i ih =>
      have hi' : i < K := by omega
      obtain ⟨ss,lo,up⟩ := ih (by omega)
      obtain ⟨v0,vY⟩ := hu (i+1) hi
      obtain ⟨w0,wY⟩ := hu i (by omega)
      obtain ⟨dd,dm⟩ := diff i hi'
      have HP : 0 < 1-u (i+1) := by linarith
      have HQ : 0 < 1-u i := by linarith
      have R : 1/(1-u (i+1))-1/(1-u i) =
          (u (i+1)-u i)/((1-u (i+1))*(1-u i)) := by field_simp;ring
      have R0 : 0 ≤ 1/(1-u (i+1))-1/(1-u i) := by rw [R]; positivity
      have R1 : 1/(1-u (i+1))-1/(1-u i) ≤ δ/(1-Y)^2 := by
        rw [R]
        refine (div_le_div_of_nonneg_right dm (mul_nonneg HP.le HQ.le)).trans ?_
        apply div_le_div_of_nonneg_left dy (sq_pos_of_pos (by linarith))
        simpa [pow_two] using (mul_le_mul (by linarith : 1-Y≤1-u (i+1)) (by linarith : 1-Y≤1-u i) (by linarith : 0≤1-Y) HP.le)
      have I : 1/(1-u (i+1))-S (i+1) =
          u (i+1)*((1/(1-u (i+1))-1/(1-u i))+(1/(1-u i)-S i)) := by
        rw [rec i hi'];field_simp;ring
      refine ⟨?_,?_,?_⟩
      · rw [rec i hi'];linarith [mul_nonneg v0 (show 0 ≤ S i by linarith)]
      · rw [I];exact mul_nonneg v0 (add_nonneg R0 lo)
      · rw [I]
        exact (mul_le_mul vY (add_le_add R1 up) (add_nonneg R0 lo) ((hu 0 (Nat.zero_le _)).1.trans (hu 0 (Nat.zero_le _)).2)).trans stable
  exact H K le_rfl
end GPCubicExact
end
section
namespace GPAllRows
theorem absPowerVariation (d x Q:ℝ) (D0:0≤d) (X:d≤x) (Y:x≤Q) (k:ℕ) :
    x^(k+1)-d^(k+1)≤((k:ℝ)+1)*Q^k*(x-d) := by
  have X0:=D0.trans X
  have Q0:=X0.trans Y
  induction k with
  | zero => simp
  | succ k ih =>
    have D:=pow_le_pow_left₀ D0 (X.trans Y) (k+1)
    have W:=pow_le_pow_left₀ D0 X (k+1)
    have V : x*(x^(k+1)-d^(k+1))≤Q*(((k:ℝ)+1)*Q^k*(x-d)) :=
      mul_le_mul Y ih (sub_nonneg.mpr W) Q0
    have H:=mul_le_mul_of_nonneg_right D (sub_nonneg.mpr X)
    calc _ = x*(x^(k+1)-d^(k+1))+d^(k+1)*(x-d) := by rw [pow_succ x (k+1),pow_succ d (k+1)];ring
         _ ≤ _ := (add_le_add V H).trans_eq (by push_cast;rw [pow_succ Q];ring)
theorem truePowerDiff (m a R i:ℝ) (k:ℕ) (A:0<a) (P:0<R) (U:R ≤ m+1-R) (I:0 ≤ i) (E:i+1≤R) :
    0≤(GPCubicExact.ratio m a (i+1))^(k+1)-(GPCubicExact.ratio m a i)^(k+1) ∧
    (GPCubicExact.ratio m a (i+1))^(k+1)-(GPCubicExact.ratio m a i)^(k+1)≤
      (2*((k:ℝ)+1)/R)*(GPCubicExact.ratio m a R)^(k+1) := by
  let v:=GPCubicExact.ratio m a (i+1)
  let d:=GPCubicExact.ratio m a i
  let q:=GPCubicExact.ratio m a R
  change 0≤v^(k+1)-d^(k+1) ∧ v^(k+1)-d^(k+1)≤_ * q^(k+1)
  obtain ⟨d0,dq⟩:=GPCubicExact.ratio_nonneg m a R i A P U I (by linarith)
  obtain ⟨v0,vq⟩:=GPCubicExact.ratio_nonneg m a R (i+1) A P U (by linarith) E
  obtain ⟨l,u⟩:=GPCubicExact.ratio_diff m a R i A P U I E
  have dv:d≤v:=sub_nonneg.mp l
  have q0:0≤q:=d0.trans dq
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ d0 dv _),?_⟩
  have B:=absPowerVariation d v q d0 dv vq k
  calc _ ≤ ((k:ℝ)+1)*q^k*(v-d) := B
       _ ≤ ((k:ℝ)+1)*q^k*((2/R)*q) := mul_le_mul_of_nonneg_left u (by positivity)
       _ = _ := by rw [pow_succ];ring
end GPAllRows
end
section
open GPCubicExact
namespace GPAllRows
theorem powerEnclosure (k m a r : ℕ) (ha : 0 < a) (hr : 0 < r) (hrm : r ≤ m)
    (hU : (r:ℝ) ≤ (m:ℝ)+1-r) (hY : (ratio m a r)^(k+1) < 1) :
    let Y:ℝ := (ratio m a r)^(k+1)
    let E:ℝ := Y*((2*((k:ℝ)+1))/(r:ℝ)*Y)/(1-Y)^3
    1 ≤ rev (k+1) m a r ∧ 0 ≤ 1/(rev (k+1) m a r)-(1-Y) ∧ 1/(rev (k+1) m a r)-(1-Y) ≤ E := by
  let R : ℝ := r
  let Y : ℝ := (ratio m a R)^(k+1)
  let δ : ℝ := (2*((k:ℝ)+1))/R*Y
  let E : ℝ := Y*δ/(1-Y)^3
  let u := fun j : ℕ => (ratio m a j)^(k+1)
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have RP : 0<R := by dsimp [R];exact_mod_cast hr
  have Y0 : 0 ≤ Y := by
    have H := (ratio_nonneg m a R R A RP hU RP.le le_rfl).1
    dsimp [Y];positivity
  have Y1 : Y < 1 := hY
  have P : 0 < 1-Y := by linarith
  have d0 : 0 ≤ δ := by dsimp [δ];positivity
  have e0 : 0 ≤ E := by dsimp [E];positivity
  have stable : Y*(δ/(1-Y)^2+E) ≤ E := by dsimp [E];field_simp <;> ring_nf <;> exact le_rfl
  obtain ⟨S,hL,hH⟩ := ratio_enclosure r u (rev (k+1) m a) Y δ E Y1 d0 e0
      (by simp [u,ratio]) (rev_zero (k+1) m a) (by
        intro j hj
        have K : (j:ℝ) ≤ R := by dsimp [R];exact_mod_cast hj
        have H := ratio_nonneg m a R j A RP hU (by positivity) K
        exact ⟨pow_nonneg H.1 _,pow_le_pow_left₀ H.1 H.2 (k+1)⟩) (by
        intro j hj
        have K : (j:ℝ)+1 ≤ R := by dsimp [R];exact_mod_cast (show j+1≤r by omega)
        simpa [u,Y,δ] using truePowerDiff m a R j k A RP hU (by positivity) K) (by
        intro j hj;simpa [u] using reverse_step (k+1) m a j ha (by omega)) stable
  change 1 ≤ rev (k+1) m a r ∧ 0 ≤ 1/rev (k+1) m a r-(1-Y) ∧ 1/rev (k+1) m a r-(1-Y) ≤ E
  change 0 ≤ 1/(1-Y)-rev (k+1) m a r at hL
  change 1/(1-Y)-rev (k+1) m a r ≤ E at hH
  let S0 := rev (k+1) m a r
  have sp : 0 < S0 := by dsimp [S0];linarith
  have eq : 1/S0-(1-Y) = (1/(1-Y)-S0)*(1-Y)/S0 := by field_simp <;> ring
  refine ⟨S,?_,?_⟩
  · change 0 ≤ 1/S0-(1-Y);rw [eq];positivity
  · change 1/S0-(1-Y) ≤ E
    rw [eq]
    apply (div_le_iff₀ sp).mpr
    calc
      _ ≤ E*(1-Y) := mul_le_mul_of_nonneg_right hH P.le
      _ ≤ E*S0 := by apply mul_le_mul_of_nonneg_left _ e0;dsimp [S0];linarith
end GPAllRows
end
section
noncomputable section
namespace GPAllRows
def trueRN (p m a r:ℕ):ℝ:=(num p m a (r+1):ℝ)/(((a:ℝ)+1)^p*(num p m a r:ℝ))
end GPAllRows
end
end
section
namespace GPAllRows
/-- Uniform error for the genuine finite reversed prefix of a sixth-power binomial row. -/
theorem sexticReverseBudget (r n a Y:ℝ) (A:3≤a) (rp:0<r) (np:0≤n) (N:n≤2*r)
    (yl:0≤Y) (yu:Y≤1/a^6) :
    n*(Y*(12/r*Y)/(1-Y)^3)≤192/a^12 := by
  have ap:0<a:=by linarith
  have a6:(3:ℝ)^6≤a^6:=pow_le_pow_left₀ (by norm_num) A 6
  have ys:Y≤1/2:=yu.trans ((div_le_div_iff₀ (pow_pos ap _) (by norm_num : (0:ℝ)<2)).mpr (by norm_num at a6;linarith))
  have g : (1/2:ℝ)^3≤(1-Y)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have d:0<(1-Y)^3:=pow_pos (by linarith) _
  have ng:n/r≤2:=(div_le_iff₀ rp).mpr N
  have inv:1/(1-Y)^3≤8:=by apply (div_le_iff₀ d).mpr;nlinarith only [g]
  have z:Y^2≤1/(a^6)^2:=by simpa only [div_pow,one_pow] using pow_le_pow_left₀ yl yu 2
  have q:12*Y^2≤12*(1/(a^6)^2):=mul_le_mul_of_nonneg_left z (by norm_num)
  have w: (n/r)*(12*Y^2)≤2*(12*(1/(a^6)^2)):=mul_le_mul ng q (by positivity) (by norm_num)
  rw [show n*(Y*(12/r*Y)/(1-Y)^3)=(n/r)*(12*Y^2)*(1/(1-Y)^3) by ring]
  apply (mul_le_mul w inv (by positivity) (by positivity)).trans
  apply le_of_eq;field_simp [ap.ne'] <;> ring
theorem sexticNumeratorBudget (a:ℝ) (A:3≤a) :
    12/(a+1)^6+192/a^12≤13/a^6 := by
  have ap:0<a:=by linarith
  have g:=pow_le_pow_left₀ ap.le (show a≤a+1 by linarith) 6
  have U:12/(a+1)^6≤12/a^6:=div_le_div_of_nonneg_left (by norm_num) (pow_pos ap _) g
  have K:(3:ℝ)^6≤a^6:=pow_le_pow_left₀ (by norm_num) A 6
  have V:192/a^12≤1/a^6 := by
    rw [show a^12=a^6*a^6 by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H:192≤a^6:=by norm_num at K;linarith
    nlinarith only [mul_le_mul_of_nonneg_right H (pow_pos ap 6).le]
  calc
    _ ≤ 12/a^6+1/a^6 := add_le_add U V
    _ = _ := by ring
end GPAllRows
end
section
namespace GPAllRows
theorem sexticExactReverseSplit (a kap t n S RN:ℝ) (A:3≤a) (k0:0<kap)
    (N:0<n) (q0:0≤t/kap) (q1:t/kap≤1) (qgap:n*(1-t/kap)≤2)
    (z0:0≤t/(a+1)) (z1:t/(a+1)≤1) (id:RN=1/(a+1)^6+(t/(a+1))^6/S)
    (e0:0≤1/S-(1-(1/kap)^6))
    (er:n*(1/S-(1-(1/kap)^6))≤192/a^12) :
    0≤RN-(t/(a+1))^6 ∧ n*(RN-(t/(a+1))^6)≤13/a^6 := by
  let z:=t/(a+1)
  let q:=t/kap
  let j:=1/S-(1-(1/kap)^6)
  have ap:0<a+1:=by linarith
  have split:=splitNumerator 6 (a+1) kap t S RN ap k0 id
  change RN=z^6+(1-q^6)/(a+1)^6+z^6*j at split
  have qp:q^6≤1:=by simpa using pow_le_pow_left₀ q0 q1 6
  have zp:z^6≤1:=by simpa using pow_le_pow_left₀ z0 z1 6
  have lo:0≤1-q^6:=sub_nonneg.mpr qp
  have V:=bernoulliTwo 6 (1-q) (sub_nonneg.mpr q1) (by linarith only [q0] : 1-q≤1)
  rw [show 1-(1-q)=q by ring] at V
  have q6:n*(1-q^6)≤12:=by
    have X:=mul_le_mul_of_nonneg_left (show 1-q^6≤6*(1-q) by norm_num at V;linarith only [V.1]) N.le
    change n*(1-q)≤2 at qgap
    nlinarith only [X,qgap]
  have F:=div_le_div_of_nonneg_right q6 (pow_pos ap 6).le
  have D:0≤j:=e0
  have W:z^6*j≤j:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right zp D
  have W':=mul_le_mul_of_nonneg_left W N.le
  have s:n*(RN-z^6)=n*(1-q^6)/(a+1)^6+n*(z^6*j):=by rw [split];ring
  refine ⟨?_,?_⟩
  · rw [split];have X:=div_nonneg lo (pow_pos ap 6).le
    have Y:=mul_nonneg (pow_nonneg z0 6) D
    linarith only [X,Y]
  · change n*(RN-z^6)≤_;rw [s];apply le_trans _ (sexticNumeratorBudget a A)
    change n*j≤192/a^12 at er
    linarith only [F,W',er]
end GPAllRows
end
section
open Finset
namespace GPWeightedCutoff
def denom(n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
def cut(n A p k:ℕ):ℕ:=∑ j ∈ range k,(n.choose j)^p*A^j
theorem trunc(n a p k:ℕ)(K:k≤n+1):denom n a p ≡ cut n (a^p) p k [MOD (a^p)^k]:=by
  let A:=a^p
  have E:denom n a p=cut n A p (n+1):=by
    unfold denom cut;apply sum_congr rfl;intro i hi
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm i p]
  rw [E]
  have F:n+1=k+(n+1-k):=by omega
  unfold cut
  nth_rw 1 [F]
  rw [sum_range_add]
  have Z:A^k∣∑ j ∈ range (n+1-k),n.choose (k+j)^p*A^(k+j):=by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (pow_dvd_pow A (by omega)) _
  have M:(∑j ∈range (n+1-k),n.choose (k+j)^p*A^(k+j))≡0 [MOD A^k]:=Nat.modEq_zero_iff_dvd.mpr Z
  simpa only [add_zero] using M.add_left (∑j ∈range k,n.choose j^p*A^j)
theorem firstDigit (r s a p:ℕ)(R:1≤r)(T:r ≤ s)(A:0<a)
    (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]):a^p∣s^p-r^p:=by
  let B:=a^p
  have M:denom r a p≡denom s a p [MOD B^2]:=by
    apply H.of_dvd
    dsimp [B];rw [pow_mul];exact pow_dvd_pow _ (by omega)
  have V:cut r B p 2≡cut s B p 2 [MOD B^2]:=(trunc r a p 2 (by omega)).symm.trans (M.trans (trunc s a p 2 (by omega)))
  have expand(n:ℕ):cut n B p 2=1+n^p*B:=by simp [cut,sum_range_succ]
  rw [expand,expand] at V
  have I:=Nat.ModEq.add_left_cancel' 1 V
  rw [pow_two] at I
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left T _)).mp (Nat.ModEq.mul_right_cancel' (pow_pos A p).ne' I)
theorem secondDigit(r s a p:ℕ)(R:2≤r)(T:r ≤ s)(A:0<a)
    (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]):
    r^p+(a^p)*(r.choose 2)^p≡s^p+(a^p)*(s.choose 2)^p [MOD (a^p)^2]:=by
  let B:=a^p
  have M:denom r a p≡denom s a p [MOD B^3]:=by
    apply H.of_dvd;dsimp [B];rw [pow_mul];exact pow_dvd_pow _ (by omega)
  have V:cut r B p 3≡cut s B p 3 [MOD B^3]:=(trunc r a p 3 (by omega)).symm.trans (M.trans (trunc s a p 3 (by omega)))
  have expand(n:ℕ):cut n B p 3=1+B*(n^p+B*(n.choose 2)^p):=by simp [cut,sum_range_succ];ring
  rw [expand,expand] at V
  have I:=Nat.ModEq.add_left_cancel' 1 V
  rw [show B^3=B*B^2 by ring] at I
  exact Nat.ModEq.mul_left_cancel' (pow_pos A p).ne' I
end GPWeightedCutoff
namespace GPWeightedCutoff
end GPWeightedCutoff
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
open Finset
namespace GPAllPower
theorem convexPair (p : ℕ) (x y a : ℝ) (X:0≤x) (Y:0≤y) (A0:0≤a) :
    (1+a)*(x+a*y)^p ≤ (1+a)^p*(x^p+a*y^p) := by
  let A:=1+a
  have Apos : 0<A := by dsimp [A];linarith
  have unit : 1/A+a/A=1 := by rw [←add_div];exact div_self Apos.ne'
  have H := (convexOn_pow (𝕜:=ℝ) p).2 X Y
    (show 0≤1/A by positivity) (div_nonneg A0 Apos.le) unit
  simp only [smul_eq_mul] at H
  have S : 1/A*x+(a/A)*y=(x+a*y)/A := by ring
  have Z : 1/A*x^p+(a/A)*y^p=(x^p+a*y^p)/A := by ring
  rw [S,Z,div_pow] at H
  change A*(x+a*y)^p≤A^p*(x^p+a*y^p)
  have := (div_le_div_iff₀ (pow_pos Apos p) Apos).mp H
  linarith only [this]
theorem rowContract (p n a : ℕ) (P : 0<p) :
    (GPWeightedCutoff.denom (n+1) a p:ℝ) ≤ ((a:ℝ)+1)^p*(GPWeightedCutoff.denom n a p:ℝ) := by
  let v (k j : ℕ) : ℝ := ((k.choose j*a^j:ℕ):ℝ)
  let D (k : ℕ) : ℝ := ∑j∈range (k+1), (v k j)^p
  let A := 1+(a:ℝ)
  have Az : 0<A := by dsimp [A];positivity
  have VA (k j : ℕ) : 0≤v k j := by dsimp [v];positivity
  have VZ (k:ℕ) : v k 0=1 := by simp [v]
  have VT : v n (n+1)=0 := by simp [v,Nat.choose_eq_zero_of_lt]
  have step (j:ℕ) : v (n+1) (j+1)=v n (j+1)+(a:ℝ)*v n j := by
    simp only [v,Nat.choose_succ_succ,pow_succ,Nat.cast_mul,Nat.cast_add]
    ring
  have a_nonneg : 0 ≤ (a:ℝ) := Nat.cast_nonneg a
  have base : A≤A^p := by
    obtain ⟨k,E⟩:=Nat.exists_eq_succ_of_ne_zero P.ne'
    rw [E,pow_succ];nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1≤A by dsimp [A];linarith only [a_nonneg]) : 1≤A^k) Az.le]
  have sumtail : (∑j∈range (n+1), (v n (j+1))^p)+1=D n := by
    calc _ = ∑j∈range (n+2), (v n j)^p := by
           conv_rhs => rw [sum_range_succ']
           simp only [VZ,one_pow]
         _ = _ := by rw [sum_range_succ,VT,zero_pow P.ne',add_zero]
  have bounds : (∑j∈range (n+1), A*(v (n+1) (j+1))^p) ≤
      ∑j∈range (n+1), A^p*((v n (j+1))^p+(a:ℝ)*(v n j)^p) := by
    apply sum_le_sum;intro j hj
    rw [step];exact convexPair p _ _ _ (VA _ _) (VA _ _) (Nat.cast_nonneg a)
  rw [←mul_sum,←mul_sum,sum_add_distrib,←mul_sum] at bounds
  have D1 : D (n+1)=(∑j∈range (n+1), (v (n+1) (j+1))^p)+1 := by
    dsimp [D];rw [sum_range_succ'];simp [VZ]
  have win : A*D (n+1) ≤ A*(A^p*D n) := by
    rw [D1]
    change A*_ ≤ A^p*(_+(a:ℝ)*D n) at bounds
    rw [←sumtail] at bounds ⊢
    dsimp [A] at bounds base ⊢
    nlinarith only [bounds,base]
  have trueD (k:ℕ):D k=(GPWeightedCutoff.denom k a p:ℝ) := by simp [D,v,GPWeightedCutoff.denom]
  simpa only [trueD,A,add_comm (1:ℝ)] using le_of_mul_le_mul_left win Az
end GPAllPower
end
section
namespace GPWeightedCutoff
theorem valTimes (q p:ℕ) [Fact q.Prime](Q:3≤q)(P:0<p):q*padicValNat q p≤p:=by
  let v:=padicValNat q p
  have B:q^v≤p:=Nat.le_of_dvd P pow_padicValNat_dvd
  by_cases Z:v=0
  · change q*v≤p;rw [Z];simp
  · have aux (n:ℕ):q*(n+1)≤q^(n+1):=by
      induction n with
      | zero=>simp
      | succ n ih=>
        have N:1≤q^(n+1):=Nat.one_le_pow _ _ (by omega)
        rw [show n+1+1=(n+1)+1 by omega,pow_succ]
        nlinarith only [ih,N,Nat.mul_le_mul_right q (show 1≤n+1 by omega),Nat.mul_le_mul_left (q^(n+1)) (show 2≤q by omega)]
    have V:v=v-1+1:=by omega
    change q*v≤p
    exact (by simpa only [←V] using aux (v-1) : q*v≤q^v).trans B
theorem ferDiff(q x y:ℕ)[Fact q.Prime](Y:y≤x)(X:¬q∣x)(H:¬q∣y):q∣x^(q-1)-y^(q-1):=by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.pow_le_pow_left Y _),Nat.cast_pow,Nat.cast_pow,
    ZMod.pow_card_sub_one_eq_one (show (x:ZMod q)≠0 from fun h=>X ((ZMod.natCast_eq_zero_iff x q).mp h)),
    ZMod.pow_card_sub_one_eq_one (show (y:ZMod q)≠0 from fun h=>H ((ZMod.natCast_eq_zero_iff y q).mp h)),sub_self]
theorem valLift(q x y p:ℕ)[Fact q.Prime](Q:3≤q)(O:Odd q)(X:y<x)(P:0<p)
    (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p):
    p≤padicValNat q (x^(q-1)-y^(q-1))+padicValNat q p:=by
  have Pr:q.Prime:=Fact.out
  have D:q∣x^p-y^p:=(dvd_pow_self q P.ne').trans Z
  have one:¬q∣q-1:=Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have LP:=padicValNat.pow_sub_pow O (Nat.pow_lt_pow_left X P.ne') D (fun h=>qx (Pr.dvd_of_dvd_pow h)) (show q-1≠0 by omega)
  have LQ:=padicValNat.pow_sub_pow O (Nat.pow_lt_pow_left X (show q-1≠0 by omega)) (ferDiff q x y X.le qx qy)
    (fun h=>qx (Pr.dvd_of_dvd_pow h)) P.ne'
  rw [←pow_mul,←pow_mul,mul_comm p (q-1)] at LP
  rw [←pow_mul,←pow_mul] at LQ
  rw [padicValNat.eq_zero_of_not_dvd one,add_zero] at LP
  rw [←LQ,LP]
  exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left X P.ne'))).mp Z
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
theorem halfFactor(q x y k:ℕ)[Fact q.Prime](Q:3≤q)(K:0<k)(H:q-1=k*2)
   (Y:0<y)(X:y<x)(qy:¬q∣y):q^(padicValNat q (x^(q-1)-y^(q-1)))<2*x^k:=by
  let a:=x^k;let b:=y^k
  have B:0<b:=pow_pos Y _
  have lt:b<a:=Nat.pow_lt_pow_left X K.ne'
  have ea:x^(q-1)-y^(q-1)=(a+b)*(a-b):=by
    rw [H,pow_mul,pow_mul,Nat.pow_two_sub_pow_two]
  have none:¬(q∣a+b ∧ q∣a-b):=by
    rintro ⟨u,v⟩
    have D:q∣(a+b)-(a-b):=Nat.dvd_sub u v
    rw [show (a+b)-(a-b)=2*b by omega] at D
    rcases (show q.Prime from Fact.out).dvd_mul.mp D with T|T
    · exact Nat.not_dvd_of_pos_of_lt (by decide) Q T
    · exact qy ((show q.Prime from Fact.out).dvd_of_dvd_pow T)
  rw [ea,padicValNat.mul (by omega) (by omega)]
  by_cases za:q∣a+b
  · have zb:¬q∣a-b:=fun c=>none ⟨za,c⟩
    rw [padicValNat.eq_zero_of_not_dvd zb,add_zero]
    have V:q^(padicValNat q (a+b))≤a+b:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    change q^(padicValNat q (a+b))<2*a;omega
  · rw [padicValNat.eq_zero_of_not_dvd za,zero_add]
    have V:q^(padicValNat q (a-b))≤a-b:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    change q^(padicValNat q (a-b))<2*a;omega
theorem size(q x y p:ℕ)[Fact q.Prime](Q:3≤q)(O:Odd q)(Y:0<y)(X:y<x)(P:0<p)
    (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p):
    q^(p*(q-1))<2^q*x^(q*((q-1)/2)):=by
  have E:q-1=(q-1)/2*2:=by obtain ⟨v,V⟩:=O;omega
  have H:=halfFactor q x y ((q-1)/2) Q (by omega) E Y X qy
  have C:=valLift q x y p Q O X P qx qy Z
  have V:=valTimes q p Q P
  have L:p*(q-1)≤padicValNat q (x^(q-1)-y^(q-1))*q:=by
    have cmp:=Nat.mul_le_mul_right q C
    nlinarith only [cmp,V,Nat.sub_add_cancel (show 1≤q by omega)]
  calc q^(p*(q-1))≤q^(padicValNat q (x^(q-1)-y^(q-1))*q):=Nat.pow_le_pow_right (by omega) L
       _<(2*x^((q-1)/2))^q:=by rw [pow_mul];exact Nat.pow_lt_pow_left H (by omega)
       _=2^q*x^(q*((q-1)/2)):=by rw [mul_pow,←pow_mul,Nat.mul_comm ((q-1)/2) q]
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
theorem growth(q x:ℕ)(Q:3≤q)(H:q≤x):(x+1)^q<3*x^q:=by
  have P:(0:ℝ)<x:=by exact_mod_cast (show 0<x by omega)
  have Z:((1:ℝ)/(x:ℝ)+1)^q ≤ Real.exp (1/(x:ℝ))^q:=
    pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have B:((q:ℝ)*(1/(x:ℝ)))≤1:=by rw [mul_one_div];exact (div_le_one P).mpr (by exact_mod_cast H)
  rw [←Real.exp_nat_mul] at Z
  have M:=Z.trans_lt ((Real.exp_le_exp.mpr B).trans_lt Real.exp_one_lt_three)
  have T:=mul_lt_mul_of_pos_right M (pow_pos P q)
  rw [←mul_pow,add_mul,one_mul,div_mul_cancel₀ _ P.ne'] at T
  have T':((x:ℝ)+1)^q<3*(x:ℝ)^q:=by simpa only [add_comm (1:ℝ) (x:ℝ)] using T
  exact_mod_cast T'
def above(q x:ℕ):Prop:=4^q*x^(q*(q-1))<q^(x*(q-1))
instance(q x:ℕ):Decidable (above q x):=by unfold above;infer_instance
theorem step(q x:ℕ)(Q:3≤q)(H:q≤x)(T:above q x):above q (x+1):=by
  have G:=growth q x Q H
  have P:0<q-1:=by omega
  have C:((x+1)^q)^(q-1)<(q*x^q)^(q-1):=by apply Nat.pow_lt_pow_left _ P.ne';nlinarith only [G,Nat.mul_le_mul_right (x^q) Q]
  unfold above at T ⊢
  rw [add_mul,one_mul,pow_add,pow_mul (x+1)]
  calc 4^q * ((x+1)^q)^(q-1) < 4^q*(q*x^q)^(q-1):=Nat.mul_lt_mul_of_pos_left C (by positivity)
       _=q^(q-1)*(4^q*x^(q*(q-1))):=by rw [mul_pow,pow_mul x];ring
       _≤q^(x*(q-1))*q^(q-1):=by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ T.le
theorem mono(q a x:ℕ)(Q:3≤q)(A:q≤a)(L:a≤x)(T:above q a):above q x:=by
  induction x,L using Nat.le_induction with
  | base=>exact T
  | succ x h ih=>exact step q x Q (A.trans h) ih
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
theorem fee(n:ℕ)(N:4≤n):4*(12:ℕ)^n < 17^n:=by
  induction n,N using Nat.le_induction with
  | base=>decide
  | succ n h ih=>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (12^n),Nat.zero_le (17^n)]
theorem bigSeed(q:ℕ)(Q:17≤q):above q (q+1):=by
  have P:0<q-1:=by omega
  have H:=growth q q (by omega) le_rfl
  have A:4^q*3^(q-1)<q^(q-1):=by
    calc 4^q*3^(q-1) =4*12^(q-1):=by
           nth_rw 1 [show q=q-1+1 by omega];rw [pow_succ,show (12:ℕ)=4*3 by decide,mul_pow];ring
         _<17^(q-1):=fee _ (by omega)
         _≤q^(q-1):=Nat.pow_le_pow_left Q _
  unfold above
  calc 4^q*(q+1)^(q*(q-1)) <4^q*(3*q^q)^(q-1):=by rw [pow_mul];exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left H P.ne') (by positivity)
       _= (4^q*3^(q-1))*(q^q)^(q-1):=by rw [mul_pow];ring
       _< q^(q-1)*(q^q)^(q-1):=Nat.mul_lt_mul_of_pos_right A (by positivity)
       _=q^((q+1)*(q-1)):=by rw [←pow_mul,←pow_add];congr 1;ring
theorem smallSeeds:above 3 15 ∧ above 5 15 ∧ above 7 15 ∧ above 11 15 ∧ above 13 15:=by decide
theorem large(q x:ℕ)(Q:q.Prime)(O:3≤q)(X:15≤x)(T:q<x):above q x:=by
  by_cases B:17≤q
  · exact mono q (q+1) x O (by omega) (by omega) (bigSeed q B)
  · apply mono q 15 x O (by interval_cases q <;> first | decide | contradiction) X
    obtain ⟨a,b,c,d,e⟩:=smallSeeds
    interval_cases q <;> first | assumption | norm_num at Q
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
def finiteOdd(q x y p:ℕ):Bool:=decide (x<15 → 0<y → y<x → q<x → x≤2*p → x%q≠0 → y%q≠0 → ¬q^p∣x^p-y^p)
def finiteOddQ(q:ℕ):Bool:=(List.range 15).all fun x=>(List.range x).all fun y=>(List.range 32).all fun p=>finiteOdd q x y p
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem finiteOddPrimes:finiteOddQ 3=true ∧ finiteOddQ 5=true ∧ finiteOddQ 7=true ∧ finiteOddQ 11=true ∧ finiteOddQ 13=true:=by decide
set_option maxHeartbeats 1000000 in
theorem small(q x y p:ℕ)(Q:q=3∨q=5∨q=7∨q=11∨q=13)(X:x<15)(Y:0<y)(T:y<x)(A:q<x)
    (F:x≤2*p)(PP:p<32)(qx:¬q∣x)(qy:¬q∣y):¬q^p∣x^p-y^p:=by
  obtain ⟨v3,v5,v7,v11,v13⟩:=finiteOddPrimes
  have G:finiteOddQ q=true:=by
    rcases Q with h|h|h|h|h
    · exact h.symm ▸ v3
    · exact h.symm ▸ v5
    · exact h.symm ▸ v7
    · exact h.symm ▸ v11
    · exact h.symm ▸ v13
  have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp G x (List.mem_range.mpr X)) y (List.mem_range.mpr T)) p (List.mem_range.mpr PP)
  exact of_decide_eq_true z X Y T A F (fun h=>qx (Nat.dvd_of_mod_eq_zero h)) (fun h=>qy (Nat.dvd_of_mod_eq_zero h))
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
def survivor(s r a p:ℕ):Prop:=s=3 ∧ r=1 ∧ a=2 ∧ (p=2 ∨ p=4)
instance(s r a p:ℕ):Decidable (survivor s r a p):=by unfold survivor;infer_instance
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
open Finset OMA.S_arxiv_2604_14639
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
namespace GPWeightedCutoff
end GPWeightedCutoff
end
section
open OMA.S_arxiv_2604_14639
namespace GPWeightedCutoff
def middle(a m:ℕ):ℕ:=(a*m+a+2)/(2*a+1)
def LowPair (p a m r:ℕ):Prop :=
  0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
   2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
   (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
   ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
end GPWeightedCutoff
end
section
namespace GPAllRows
open GPWeightedCutoff
theorem denomPositive (l n a : ℕ) : 0<denom n a l := num_pos l n a n
theorem exactRow (l m a r:ℕ) :
    OMA.S_arxiv_2604_14639.x m l (a:ℝ) r=(num l m a r:ℝ)/(denom r a l:ℝ) := by
  unfold OMA.S_arxiv_2604_14639.x num term denom;push_cast;rfl
theorem actualTieGeneral (l m a r : ℕ) (H : OMA.S_arxiv_2604_14639.x m l (a:ℝ) r=OMA.S_arxiv_2604_14639.x m l (a:ℝ) (r+1)) :
    ((num l m a (r+1):ℝ)/(((a:ℝ)+1)^l*(num l m a r:ℝ)))*
      ((((a:ℝ)+1)^l*(denom r a l:ℝ))/(denom (r+1) a l:ℝ))=1 := by
  have d0:(denom r a l:ℝ)≠0:=by exact_mod_cast (denomPositive l r a).ne'
  have d1:(denom (r+1) a l:ℝ)≠0:=by exact_mod_cast (denomPositive l (r+1) a).ne'
  have n0:(num l m a r:ℝ)≠0:=by exact_mod_cast (num_pos l m a r).ne'
  have a0:((a:ℝ)+1)^l≠0:=by positivity
  rw [exactRow,exactRow] at H
  have V:=(div_eq_div_iff d0 d1).mp H
  field_simp [a0,n0,d1]
  nlinarith only [V]
theorem trueTgeOne (l r a : ℕ) (L:0<l) :
    1 ≤ ((a:ℝ)+1)^l*(denom r a l:ℝ)/(denom (r+1) a l:ℝ) := by
  have d0:0<(denom (r+1) a l:ℝ):=by exact_mod_cast denomPositive l (r+1) a
  exact (one_le_div d0).mpr (GPAllPower.rowContract l r a L)
end GPAllRows
end
section
namespace GPAllRows
open GPWeightedCutoff
/-- The actual two sixth-power ratios, including the near-unit y required
by the inverse sixth-root bracket. No fitted or asymptotic numerator. -/
theorem sexticExactNumerator (m a r:ℕ) (A:3≤a) (rp:1≤r) (mr:r < m)
    (tie:OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1)) :
    let w:RowCoords:=⟨a,m,r⟩
    let T:=((a:ℝ)+1)^6*(denom r a 6:ℝ)/(denom (r+1) a 6:ℝ)
    let H:=w.n*(T-1)
    let y:=1-w.c/w.n
    w.r≤w.U → -w.a-2≤w.u → 100≤w.n →
    0≤H ∧ 97/100≤y ∧ y^6≤1/(1+H/w.n) ∧ w.n*(1/(1+H/w.n)-y^6)≤13/(a:ℝ)^6 := by
  intro w T H y right lower n100
  let RN:=trueRN 6 m a r
  let S:=rev 6 m a r
  let Y:ℝ:=(1/w.kap)^6
  have az:0<w.a:=by dsimp only [w];exact_mod_cast (show 0<a by omega)
  have a11:(3:ℝ)≤w.a:=by dsimp only [w];exact_mod_cast A
  have rz:0<w.r:=by dsimp only [w];exact_mod_cast (show 0<r by omega)
  have rz1:1≤w.r:=by dsimp only [w];exact_mod_cast rp
  have mz:w.r<w.m:=by dsimp only [w];exact_mod_cast mr
  obtain ⟨AA,nn,kk,q0,q1,_,qgap,zed,rat⟩:=w.identities az rz mz right
  have ak:w.a≤w.kap := by change w.a≤w.a*w.U/w.r;apply (le_div_iff₀ rz).mpr;exact mul_le_mul_of_nonneg_left right az.le
  have inv:1/w.kap≤1/w.a:=one_div_le_one_div_of_le az ak
  have yl:0≤Y:=by dsimp only [Y];positivity
  have yu:Y≤1/w.a^6:=by simpa only [Y,div_pow,one_pow] using pow_le_pow_left₀ (one_div_pos.mpr kk).le inv 6
  have tiny:Y<1:=yu.trans_lt ((div_lt_one (pow_pos az 6)).mpr (one_lt_pow₀ (by linarith : 1<w.a) (by decide)))
  have rat':Y=(GPCubicExact.ratio m a r)^6:=congrArg (fun z:ℝ=>z^6) rat
  have tail:=powerEnclosure 5 m a r (by omega) (by omega) mr.le right (by rwa [←rat'])
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, show 2*((5:ℝ)+1)=12 by norm_num] at tail
  change 1≤S ∧ 0≤1/S-(1-(GPCubicExact.ratio m a r)^6) ∧
    1/S-(1-(GPCubicExact.ratio m a r)^6)≤(GPCubicExact.ratio m a r)^6*(12/w.r*(GPCubicExact.ratio m a r)^6)/(1-(GPCubicExact.ratio m a r)^6)^3 at tail
  rw [←rat'] at tail
  have id:RN=1/w.A^6+(w.t/w.A)^6/S:=numerator_ratio_id 6 m a r (by omega) mr
  have t1:1≤T:=trueTgeOne 6 r a (by decide)
  have tr:RN*T=1:=actualTieGeneral 6 m a r tie
  have upper:w.u<w.A:=by
    by_contra! h
    have ts:w.A≤w.t:=by
      have c0:w.c≤0:=by change 1-w.u/w.A≤0;linarith only [(one_le_div AA).mpr h]
      have one:1≤w.t/w.A:=by rw [zed];linarith only [div_nonpos_of_nonpos_of_nonneg c0 nn.le]
      exact (one_le_div AA).mp one
    have kS:w.kap=w.A+(w.a+w.u)/w.r:=by dsimp [RowCoords.kap,RowCoords.A,RowCoords.u,RowCoords.U];field_simp [rz.ne'] <;> ring
    have kk':w.A<w.kap:=by rw [kS];linarith only [div_pos (by linarith only [h,AA,az] : 0<w.a+w.u) rz]
    exact wrong_side 6 (by decide) w.A T RN w.t w.kap S AA t1 tail.1 ts kk' tail.2.1 tr id
  obtain ⟨cl,cu⟩:=w.rangeC az lower upper
  have ny:97/100≤y:=by
    change 97/100≤1-w.c/w.n
    have L:w.c/w.n≤3/100:=(div_le_iff₀ nn).mpr (by linarith only [cu,n100]);linarith
  have z0:0≤w.t/w.A:=by rw [zed];change 0≤y;linarith
  have z1:w.t/w.A≤1:=by rw [zed];linarith only [div_nonneg cl nn.le]
  have nr:w.n≤2*w.r:=by change w.r+1≤2*w.r;linarith
  have nTail:=sexticReverseBudget w.r w.n w.a Y a11 rz nn.le nr yl yu
  have rc:= (mul_le_mul_of_nonneg_left tail.2.2 nn.le).trans nTail
  obtain ⟨LL,RR⟩:=sexticExactReverseSplit w.a w.kap w.t w.n S RN a11 kk nn q0 q1 qgap z0 z1 id tail.2.1 rc
  have eq:RN=1/(1+H/w.n):=by
    have q:1+H/w.n=T:=by dsimp only [H];field_simp [nn.ne'] <;> ring
    rw [q];exact (eq_div_iff (by linarith only [t1] : T≠0)).mpr tr
  change 0≤RN-(w.t/w.A)^6 at LL
  change w.n*(RN-(w.t/w.A)^6)≤13/w.a^6 at RR
  rw [zed,eq] at LL RR
  exact ⟨mul_nonneg nn.le (sub_nonneg.mpr t1),ny,by linarith only [LL],RR⟩
end GPAllRows
end
section
open Finset
noncomputable section
namespace GPCubicExact
def term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
def num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
def rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
theorem term_pos (m a i : ℕ) (ha : 0 < a) (hi : i ≤ m) : 0 < term m a i := by
  unfold term
  exact pow_pos (mul_pos (Nat.choose_pos hi) (pow_pos ha _)) _
theorem num_pos (m a i : ℕ) : 0 < num m a i := by
  have H := single_le_sum (f:=term m a) (fun u _ => Nat.zero_le _) (by simp : 0∈range (i+1))
  have J : term m a 0=1 := by simp [term]
  unfold num;omega
theorem num_step (m a i : ℕ) : num m a (i+1)=num m a i+term m a (i+1) := by
  unfold num;rw [sum_range_succ]
theorem term_step (m a i : ℕ) : (i+1)^3 * term m a (i+1) = (a*(m-i))^3 * term m a i := by
  have H : (i+1)*(m.choose (i+1)*a^(i+1))=(a*(m-i))*(m.choose i*a^i) := by
    calc _ = (m.choose (i+1)*(i+1))*(a^i*a) := by rw [pow_succ];ring
         _ = _ := by rw [Nat.choose_succ_right_eq];ring
  calc _ = ((i+1)*(m.choose (i+1)*a^(i+1)))^3 := by simp only [term,mul_pow]
       _ = _ := by rw [H];simp only [term,mul_pow]
theorem reverse_step (m a i : ℕ) (ha : 0 < a) (hi : i < m) :
    rev m a (i+1) = 1+(ratio m a (i+1))^3 * rev m a i := by
  have p := term_pos m a i ha (by omega)
  have p' := term_pos m a (i+1) ha (by omega)
  have q : 0 < (term m a i:ℝ) := by exact_mod_cast p
  have q' : 0 < (term m a (i+1):ℝ) := by exact_mod_cast p'
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have d : 0 < (m:ℝ)-(i:ℝ) := by
    have H : (i:ℝ) < m := by exact_mod_cast hi
    linarith
  have V := congrArg (fun z : ℕ => (z:ℝ)) (term_step m a i)
  push_cast [Nat.cast_sub (by omega : i ≤ m)] at V
  simp only [rev,num_step,Nat.cast_add]
  unfold ratio
  rw [show (m:ℝ)+1-((i:ℝ)+1)=(m:ℝ)-i by ring]
  field_simp [q.ne',q'.ne',A.ne',d.ne']
  nlinarith only [congrArg (fun z : ℝ => z*(num m a i:ℝ)) V]
theorem rev_zero (m a : ℕ) : rev m a 0 = 1 := by simp [rev,num,term]
end GPCubicExact

end
end
section
namespace GPCubicExact
open GPWeightedCutoff
theorem windowGeometry (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m)
    (hr : r ≤ middle a m) :
    (2*r ≤ m+1) ∧ (-(a:ℤ)-2 ≤ (a:ℤ)*m-(2*a+1)*r) := by
  have P : 0 < 2*a+1 := by omega
  have R := (Nat.le_div_iff_mul_le P).mp hr
  have R' : (r:ℤ)*(2*a+1) ≤ (a:ℤ)*m+a+2 := by exact_mod_cast R
  constructor
  · by_contra! h
    have H := Nat.mul_le_mul_right (2*a+1) h
    nlinarith
  · linarith
theorem peak_eq_nat (m a r : ℕ) :
    OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=(num m a r:ℝ)/(denom r a 3:ℝ) := by
  unfold OMA.S_arxiv_2604_14639.x num term denom
  push_cast
  rfl
theorem actualTie (m a r : ℕ) (ha : 0 < a)
    (H : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)) :
    ((num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)))*
      ((((a:ℝ)+1)^3*(denom r a 3:ℝ))/(denom (r+1) a 3:ℝ))=1 := by
  have D (k : ℕ) : 0 < denom k a 3 := by
    unfold denom
    have HH := Finset.single_le_sum (f:=fun i => (k.choose i*a^i)^3) (fun i _ => Nat.zero_le _)
       (by simp : 0∈Finset.range (k+1))
    simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow] at HH
    omega
  have d0 : (denom r a 3:ℝ) ≠ 0 := by exact_mod_cast (D r).ne'
  have d1 : (denom (r+1) a 3:ℝ) ≠ 0 := by exact_mod_cast (D (r+1)).ne'
  have n0 : (num m a r:ℝ) ≠ 0 := by exact_mod_cast (num_pos m a r).ne'
  have a0 : (a:ℝ)+1 ≠ 0 := by positivity
  rw [peak_eq_nat,peak_eq_nat] at H
  have V := (div_eq_div_iff d0 d1).mp H
  field_simp [a0,n0,d1]
  nlinarith only [V]

theorem centerAlgebra (m a R u : ℝ) (ha : 0<a) (hr : 0<R) (hu : u=a*m-(2*a+1)*R) :
    a*(m-R)/(R+1)/(a+1)=1-(1-u/(a+1))/(R+1) ∧
    a*(m+1-R)/R=(a+1)+(a+u)/R := by
  rw [hu]
  constructor <;> field_simp <;> ring
end GPCubicExact
end
section
namespace GPCubicExact
open GPWeightedCutoff
/-- The window midpoint forces the descending half-row starting already at weight three. -/
theorem windowGeometryAll3 (m a r:ℕ) (A:3≤a) (R:r ≤ middle a m):
    2*r ≤ m+1 ∧ -(a:ℤ)-2≤(a:ℤ)*m-(2*a+1)*r:=by
  have P:0<2*a+1:=by omega
  have J:r*(2*a+1)≤a*m+a+2:=(Nat.le_div_iff_mul_le P).mp R
  have K:(r:ℤ)*(2*a+1)≤(a:ℤ)*m+a+2:=by exact_mod_cast J
  constructor
  · by_contra! h
    have H:m+2≤2*r:=by omega
    have T:=Nat.mul_le_mul_left a H
    nlinarith only [J,T,A]
  · linarith
end GPCubicExact
end
section
namespace FluxPoly
/-- Coefficients need not have decidable extensional equality. These are only
operations on explicit data; the evaluation hypotheses below supply semantics. -/
structure Ops (α:Type) where
  z:α
  nat:ℕ→α
  add:α→α→α
  mul:α→α→α
structure Good {α:Type} (O:Ops α) (ev:α→ℝ) : Prop where
  zero:ev O.z=0
  ofNat:∀ n,ev (O.nat n)=(n:ℝ)
  add:∀ a b,ev (O.add a b)=ev a+ev b
  mul:∀ a b,ev (O.mul a b)=ev a*ev b
noncomputable def hv {α:Type} (ev:α→ℝ) : List α → ℝ → ℝ
  | [],_=>0
  | a::v,x=>ev a+x*hv ev v x
def plus {α:Type} (O:Ops α) : List α→List α→List α
  | [],w=>w
  | a::v,[]=>a::v
  | a::v,b::w=>(O.add a b)::plus O v w
def times {α:Type} (O:Ops α) : List α → List α → List α
  | [],_=>[]
  | a::v,w=>plus O (w.map (O.mul a)) (O.z::times O v w)
theorem hv_plus {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e) (v w:List α) (x:ℝ):
    hv e (plus O v w) x=hv e v x+hv e w x:=by
  induction v generalizing w with
  | nil=>simp [plus,hv]
  | cons a v ih=>cases w with
    | nil=>simp [plus,hv]
    | cons b w=>simp only [plus,hv,ih,G.add];ring
theorem hv_scale {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e)
    (a:α) (w:List α) (x:ℝ):hv e (w.map (O.mul a)) x=e a*hv e w x:=by
  induction w with
  | nil=>simp [hv]
  | cons b w ih=>simp only [List.map_cons,hv,G.mul,ih];ring
theorem hv_times {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e) (v w:List α) (x:ℝ):
    hv e (times O v w) x=hv e v x*hv e w x:=by
  induction v with
  | nil=>simp [times,hv]
  | cons a v ih=>simp only [times,hv_plus O e G,hv_scale O e G,hv,G.zero,ih];ring
def liftOps {α:Type} (O:Ops α):Ops (List α):=
  ⟨[],fun n=>[O.nat n],plus O,times O⟩
theorem liftGood {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e) (t:ℝ):
    Good (liftOps O) (fun v=>hv e v t):=by
  constructor
  · rfl
  · intro n;simp [liftOps,hv,G.ofNat]
  · intro v w;exact hv_plus O e G v w t
  · intro v w;exact hv_times O e G v w t
def intOps : Ops ℤ:=⟨0,fun n=>(n:ℤ),(·+·),(·*·)⟩
theorem intGood : Good intOps (fun z:ℤ=>(z:ℝ)):=by
  constructor <;> simp [intOps]
def auxDiff {α:Type} (O:Ops α) : ℕ→List α→List α
  | _,[]=>[]
  | n,a::v=>O.mul (O.nat n) a::auxDiff O (n+1) v
def diff {α:Type} (O:Ops α) (v:List α):List α:=auxDiff O 1 v.tail
theorem hv_aux_succ {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e)
    (n:ℕ) (v:List α) (x:ℝ):
    hv e (auxDiff O (n+1) v) x=hv e v x+hv e (auxDiff O n v) x:=by
  induction v generalizing n with
  | nil=>simp [hv,auxDiff]
  | cons a v ih=>simp only [auxDiff,hv,G.mul,G.ofNat,ih (n+1),Nat.cast_add_one];ring
theorem hv_aux_zero {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e) (v:List α) (x:ℝ):
    hv e (auxDiff O 0 v) x=x*hv e (diff O v) x:=by
  cases v <;> simp [auxDiff,hv,diff,G.mul,G.ofNat]
theorem hv_derivative {α:Type} (O:Ops α) (e:α→ℝ) (G:Good O e) (v:List α) (x:ℝ):
    HasDerivAt (hv e v) (hv e (diff O v) x) x:=by
  induction v with
  | nil=>simpa [hv,diff,auxDiff] using hasDerivAt_const x (0:ℝ)
  | cons a v ih=>
    have F:=((hasDerivAt_id x).mul ih).const_add (e a)
    have D:=hv_aux_succ O e G 0 v x
    rw [hv_aux_zero O e G] at D
    change HasDerivAt (fun y=>e a+y*hv e v y) (hv e (auxDiff O 1 v) x) x
    rw [D]
    simpa [id_eq] using F
end FluxPoly
end
section
namespace FluxPoly
/-- Compare two coefficient lists modulo any number of zero high coefficients.
The order of the stored data is low to high. -/
def same {α:Type} (z:α→Bool) (eq:α→α→Bool) : List α→List α→Bool
  | [],w=>w.all z
  | a::v,[]=>z a && v.all z
  | a::v,b::w=>eq a b && same z eq v w
theorem hv_all_zero {α:Type} (e:α→ℝ) (z:α→Bool)
    (Z:∀ a,z a=true→e a=0) (v:List α) (H:v.all z=true) (x:ℝ):
    hv e v x=0:=by
  induction v with
  | nil=>rfl
  | cons a v ih=>
    rw [List.all_cons,Bool.and_eq_true] at H
    simp [hv,Z a H.1,ih H.2]
theorem same_hv {α:Type} (e:α→ℝ) (z:α→Bool) (eq:α→α→Bool)
    (Z:∀ a,z a=true→e a=0) (E:∀ a b,eq a b=true→e a=e b)
    (v w:List α) (H:same z eq v w=true) (x:ℝ):hv e v x=hv e w x:=by
  induction v generalizing w with
  | nil=>exact (hv_all_zero e z Z w H x).symm
  | cons a v ih=>
    cases w with
    | nil=>
      change (z a && v.all z)=true at H
      rw [Bool.and_eq_true] at H
      simp [hv,Z a H.1,hv_all_zero e z Z v H.2 x]
    | cons b w=>
      change (eq a b && same z eq v w)=true at H
      rw [Bool.and_eq_true] at H
      simp only [hv,E a b H.1,ih w H.2]
abbrev Mat:=List (List ℤ)
def rowSame : List ℤ→List ℤ→Bool:=same (·==0) (·==·)
def matSame : Mat→Mat→Bool:=same (fun v=>rowSame v []) rowSame
noncomputable def evalMat (v:Mat) (u t:ℝ):ℝ:=hv (fun row=>hv (fun z:ℤ=>(z:ℝ)) row t) v u
theorem rowSame_e (v w:List ℤ) (H:rowSame v w=true) (t:ℝ):
    hv (fun z:ℤ=>(z:ℝ)) v t=hv (fun z:ℤ=>(z:ℝ)) w t:=by
  apply same_hv _ _ _ _ _ _ _ H t
  · intro z K;have V:z=0:=beq_iff_eq.mp K;simp [V]
  · intro a b K;have V:a=b:=beq_iff_eq.mp K;simp [V]
theorem matSame_e (v w:Mat) (H:matSame v w=true) (u t:ℝ):
    evalMat v u t=evalMat w u t:=by
  unfold evalMat
  apply same_hv _ _ _ _ _ _ _ H u
  · intro v K;exact rowSame_e v [] K t
  · intro v w K;exact rowSame_e v w K t
end FluxPoly
end
section
noncomputable section
namespace FiniteFlux
def chart (b x:ℝ):ℝ:=(1+b)*x/(2+(1-b)*x)
def flow (w u q:ℝ):ℝ:=(u+q*(1-w*u))/(1+w*q*(1-w*u))
theorem chartRange (b x:ℝ) (b0:0≤b) (b1:b≤1) (lo:-1≤x) (hi:b*x≤1) :
    0<2+(1-b)*x ∧ -1≤chart b x ∧ chart b x≤1 := by
  have K:=mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr b1)
  have dp:0<2+(1-b)*x:=by nlinarith only [K,b0]
  refine ⟨dp,(le_div_iff₀ dp).mpr ?_,(div_le_iff₀ dp).mpr ?_⟩ <;> nlinarith only [lo,hi]
theorem chartAverages (b x w u:ℝ) (B:0≤b) (B':b≤1) (X:-1≤x) (K:b*x≤1)
    (W:w=(1-b)/(1+b)) (U:u=chart b x) :
    0<1-w*u ∧ (1+u)/(1-w*u)=1+x ∧ (1-u)/(1-w*u)=1-b*x ∧
    x=(1+w)*u/(1-w*u) := by
  obtain ⟨dp,_,_⟩:=chartRange b x B B' X K
  have bp:0<1+b:=by linarith
  have D:1-w*u=2/(2+(1-b)*x):=by rw [W,U,chart];field_simp [bp.ne',dp.ne'] <;> ring
  have Dp:0<1-w*u:=by rw [D];positivity
  have E:u*(2+(1-b)*x)=(1+b)*x:=by rw [U,chart,div_mul_cancel₀ _ dp.ne']
  have Z:(1-w*u)*(2+(1-b)*x)=2:=(eq_div_iff dp.ne').mp D
  have P:w*(1+b)=1-b:=(eq_div_iff bp.ne').mp W
  refine ⟨Dp,(div_eq_iff Dp.ne').mpr ?_,(div_eq_iff Dp.ne').mpr ?_,(eq_div_iff Dp.ne').mpr ?_⟩ <;>
    apply mul_right_cancel₀ dp.ne'
  · linear_combination E - (1+x)*Z
  · linear_combination -E - (1-b*x)*Z
  · linear_combination x*Z - (1+w)*E - x*P
theorem flowExact (b x w u q:ℝ) (B:0≤b) (B':b≤1) (X:-1≤x) (K:b*x≤1)
    (W:w=(1-b)/(1+b)) (U:u=chart b x) (Q:0≤q) :
    chart b (x+(1+w)*q)=flow w u q ∧
    flow w u q-u=q*(1-w*u)^2/(1+w*q*(1-w*u)) := by
  have dp:0<2+(1-b)*x:=(chartRange b x B B' X K).1
  have ds:0<1-w*u:=(chartAverages b x w u B B' X K W U).1
  have bp:0<1+b:=by linarith
  have w0:0≤w:=by rw [W];exact div_nonneg (sub_nonneg.mpr B') bp.le
  have right:0≤(1-b)*((1+w)*q):=mul_nonneg (sub_nonneg.mpr B') (by positivity)
  have ep:0<2+(1-b)*(x+(1+w)*q):=by nlinarith only [dp,right]
  have sp:0<1+w*q*(1-w*u):=by positivity
  constructor
  · unfold chart flow
    apply (div_eq_div_iff ep.ne' sp.ne').mpr
    let e:=2+(1-b)*x
    let d:=1-w*u
    have V:u*e=(1+b)*x:=by change u*(2+(1-b)*x)=_;rw [U,chart,div_mul_cancel₀ _ dp.ne']
    have K0:w*(1+b)=1-b:=(eq_div_iff bp.ne').mp W
    have M:(1+w)*(1+b)=2:=by linear_combination K0
    have Z:d*e=2:=by dsimp only [d,e] at *;linear_combination -w*V-x*K0
    have J:(1-b)*(1+w)=2*w:=by linear_combination w*M - (1+w)*K0
    change (1+b)*(x+(1+w)*q)*(1+w*q*d)=(u+q*d)*(2+(1-b)*(x+(1+w)*q))
    calc
      _ = (u*e+2*q)*(1+w*q*d) := by congr 1;linear_combination -V+q*M
      _ = (u+q*d)*(e+2*w*q) := by linear_combination q*(w*u-1)*Z
      _ = _ := by congr 1;dsimp only [e];linear_combination -q*J
  · unfold flow;apply (eq_div_iff sp.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ sp.ne'];ring
end FiniteFlux
end
end
section
noncomputable section
namespace FiniteFlux
theorem flow_deriv (w u q:ℝ) (nz:1+w*q*(1-w*u)≠0) :
    HasDerivAt (flow w u) ((1-w*flow w u q)^2) q := by
  let d:=1-w*u
  have P:HasDerivAt (fun s:ℝ=>u+s*d) d q:=by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id q).mul_const d).const_add u)
  have Q:HasDerivAt (fun s:ℝ=>1+w*s*d) (w*d) q:=by
    simpa only [id_eq,mul_one] using ((((hasDerivAt_id q).const_mul w).mul_const d).const_add 1)
  have E:=P.div Q nz
  convert E using 1 <;> first | rfl | (dsimp [flow,d];field_simp [nz] <;> ring)
theorem fluxJet (f fp:ℝ→ℝ) (w u q:ℝ) (nz:1+w*q*(1-w*u)≠0)
    (F:HasDerivAt f (fp (flow w u q)) (flow w u q)) :
    HasDerivAt (fun s=>f (flow w u s))
      ((1-w*flow w u q)^2*fp (flow w u q)) q := by
  simpa only [Function.comp_def,mul_comm] using F.comp q (flow_deriv w u q nz)
end FiniteFlux
end
end
section
namespace FluxPoly
def addM := plus (liftOps intOps)
def mulM := times (liftOps intOps)
def scaleRows6 (c:ℤ) (P:Mat):Mat := P.map (fun r=>r.map (c*·))
def sc := scaleRows6
def dM:=diff (liftOps intOps)
def flowDen : Mat := [[1],[-1,1]]
/-- Fifth/sixth coefficient calculations use the same physical quartic denominator.
Its five nonzero derivative convolutions can be applied as shifts instead of a dense product. -/
def sexticDen6 : Mat := [[6],[],[20],[],[6]]
def tauRows6 (P:Mat):Mat := P.map (fun r=>plus intOps (0::r) (r.map ((-1:ℤ)*·)))
def flowMul6 (P:Mat):Mat := addM P ([]::tauRows6 P)
def evenThree6 (P Q R:Mat):Mat := addM P ([]::[]::addM Q ([]::[]::R))
def jetCore6 (P:Mat) (k:ℕ):Mat :=
  let v:=dM P
  addM (evenThree6 (scaleRows6 6 v) (scaleRows6 20 v) (scaleRows6 6 v))
    ([]::addM (scaleRows6 ((-40:ℤ)*k) P) ([]::[]::scaleRows6 ((-24:ℤ)*k) P))
def jetStencil6 (P:Mat) (k:ℕ):Mat := flowMul6 (flowMul6 (jetCore6 P k))
def ordinaryNext6 (P D:Mat) (k:ℕ) : Mat :=
  mulM (mulM flowDen flowDen)
    (addM (mulM (dM P) D) (sc (-(k:ℤ)) (mulM P (dM D))))
def nextM (P D:Mat) (k:ℕ):Mat := if D=sexticDen6 then jetStencil6 P k else ordinaryNext6 P D k
theorem addM_eval (P Q:Mat) (u t:ℝ):
    evalMat (addM P Q) u t=evalMat P u t+evalMat Q u t:=
  hv_plus _ _ (liftGood intOps _ intGood t) _ _ _
theorem mulM_eval (P Q:Mat) (u t:ℝ):
    evalMat (mulM P Q) u t=evalMat P u t*evalMat Q u t:=
  hv_times _ _ (liftGood intOps _ intGood t) _ _ _
theorem shiftRows6_e (P:Mat) (u t:ℝ) : evalMat ([]::P) u t=u*evalMat P u t:=by
  simp [evalMat,hv]
theorem scaleRows6_e (c:ℤ) (P:Mat) (u t:ℝ) : evalMat (scaleRows6 c P) u t=(c:ℝ)*evalMat P u t:=by
  induction P with
  | nil=>simp [scaleRows6,evalMat,hv]
  | cons r P ih=>
    have h:=hv_scale intOps _ intGood c r t
    change hv (fun z:ℤ=>(z:ℝ)) (r.map (c*·)) t+u*evalMat (scaleRows6 c P) u t =
      (c:ℝ)*(hv (fun z:ℤ=>(z:ℝ)) r t+u*evalMat P u t)
    rw [show hv (fun z:ℤ=>(z:ℝ)) (r.map (c*·)) t=(c:ℝ)*hv (fun z:ℤ=>(z:ℝ)) r t from h,ih]
    ring
theorem tauRows6_e (P:Mat) (u t:ℝ) : evalMat (tauRows6 P) u t=(t-1)*evalMat P u t:=by
  induction P with
  | nil=>simp [tauRows6,evalMat,hv]
  | cons r P ih=>
    have h:=hv_plus intOps _ intGood (0::r) (r.map ((-1:ℤ)*·)) t
    have d:=hv_scale intOps _ intGood (-1) r t
    change hv (fun z:ℤ=>(z:ℝ)) (plus intOps (0::r) (r.map ((-1:ℤ)*·))) t+u*evalMat (tauRows6 P) u t =
      (t-1)*(hv (fun z:ℤ=>(z:ℝ)) r t+u*evalMat P u t)
    rw [h,show hv (fun z:ℤ=>(z:ℝ)) (r.map ((-1:ℤ)*·)) t=((-1:ℤ):ℝ)*hv (fun z:ℤ=>(z:ℝ)) r t from d,ih]
    simp only [hv,Int.cast_zero,Int.cast_neg,Int.cast_one,zero_add];ring
theorem flowMul6_e (P:Mat) (u t:ℝ) : evalMat (flowMul6 P) u t=(1-(1-t)*u)*evalMat P u t:=by
  rw [flowMul6,addM_eval,shiftRows6_e,tauRows6_e];ring
theorem jetStencil6_e (P:Mat) (k:ℕ) (u t:ℝ) :
    evalMat (jetStencil6 P k) u t=(1-(1-t)*u)^2*
     (evalMat (dM P) u t*evalMat sexticDen6 u t-(k:ℝ)*evalMat P u t*evalMat (dM sexticDen6) u t):=by
  have E:evalMat sexticDen6 u t=6+20*u^2+6*u^4:=by norm_num [sexticDen6,evalMat,hv];ring
  have V:=matSame_e (dM sexticDen6) [[],[40],[],[24]] (by decide) u t
  have J:evalMat (dM sexticDen6) u t=40*u+24*u^3:=by rw [V];norm_num [evalMat,hv];ring
  simp only [jetStencil6,flowMul6_e,jetCore6,evenThree6,addM_eval,shiftRows6_e,scaleRows6_e,E,J,
    Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
  ring
theorem sc_eval (k:ℤ) (P:Mat) (u t:ℝ):
    evalMat (sc k P) u t=(k:ℝ)*evalMat P u t:=by
  exact scaleRows6_e k P u t
theorem dM_der (P:Mat) (u t:ℝ):
    HasDerivAt (fun v=>evalMat P v t) (evalMat (dM P) u t) u:=
  hv_derivative _ _ (liftGood intOps _ intGood t) _ _
theorem flowDen_eval (u t:ℝ):evalMat flowDen u t=1-(1-t)*u:=by
  simp [evalMat,flowDen,hv];ring
theorem nextM_eval (P D:Mat) (k:ℕ) (u t:ℝ):
    evalMat (nextM P D k) u t=
      (1-(1-t)*u)^2*(evalMat (dM P) u t*evalMat D u t-
        (k:ℝ)*evalMat P u t*evalMat (dM D) u t):=by
  by_cases h : D=sexticDen6
  · subst D;simpa only [nextM,if_true] using jetStencil6_e P k u t
  · simp only [nextM,if_neg h,ordinaryNext6,mulM_eval,addM_eval,sc_eval,flowDen_eval,Int.cast_neg,Int.cast_natCast]
    ring
theorem ratioMatDer (P D:Mat) (k:ℕ) (u t:ℝ) (nz:evalMat D u t≠0):
    HasDerivAt (fun v=>evalMat P v t/(evalMat D v t)^k)
      ((evalMat (dM P) u t*evalMat D u t-(k:ℝ)*evalMat P u t*evalMat (dM D) u t)/(evalMat D u t)^(k+1)) u:=by
  cases k with
  | zero=>simpa [nz] using dM_der P u t
  | succ k=>
    have H:=(dM_der P u t).div ((dM_der D u t).pow (k+1)) (pow_ne_zero _ nz)
    convert H using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.mul_apply];push_cast;field_simp [nz,pow_ne_zero k nz] <;> simp only [pow_succ,Pi.pow_apply,Pi.mul_apply] <;> ring)
theorem jetMat (P D:Mat) (k:ℕ) (u q t:ℝ)
    (nz:1+(1-t)*q*(1-(1-t)*u)≠0) (hn:evalMat D (FiniteFlux.flow (1-t) u q) t≠0):
    let v:=FiniteFlux.flow (1-t) u q
    HasDerivAt (fun s=>evalMat P (FiniteFlux.flow (1-t) u s) t/(evalMat D (FiniteFlux.flow (1-t) u s) t)^k)
      (evalMat (nextM P D k) v t/(evalMat D v t)^(k+1)) q:=by
  dsimp only
  have K:=FiniteFlux.fluxJet (fun v=>evalMat P v t/(evalMat D v t)^k)
    (fun v=>(evalMat (dM P) v t*evalMat D v t-(k:ℝ)*evalMat P v t*evalMat (dM D) v t)/(evalMat D v t)^(k+1)) (1-t) u q nz (ratioMatDer P D k _ t hn)
  convert K using 1 <;> first | rfl | (rw [nextM_eval];ring)
end FluxPoly
end
section
namespace FluxPoly
/-- Finite integer polynomial coefficient row. The original matrix identities check these coefficients,
not the packing: each coefficient is a signed digit times a positive common row divisor. -/
def jd6 (bits common : ℕ) : ℕ → ℕ → List ℤ
 | 0, _ => []
 | n+1, val =>
   let z := val % (2^bits)
   let a : ℤ := if z%2=0 then Int.ofNat (z/2) else Int.negSucc (z/2)
   ((common:ℤ)*a) :: jd6 bits common n (val / (2^bits))
/-- Fixed normal form for the coefficient rows of the sixth-power binomial jets. -/
def normalize6 (m:Mat):Mat :=
  ((m.map fun r => (r.reverse.dropWhile (fun x=>x==0)).reverse).reverse.dropWhile List.isEmpty).reverse
/-- Evaluate a signed bivariate coefficient table by Horner, with row stride w. -/
def jetAt6 (b:ℤ) (w:ℕ) (Q:Mat):ℤ :=
 let c:=b^w
 Q.foldr (fun r z=>r.foldr (fun x v=>x+b*v) 0+c*z) 0
/-- Coefficients of the actual factored derivative (t-2)(1+(t-1)u)^e Q.
The fixed-width digits are offset by half the radix; every reconstructed
derivative is checked against its original polynomial identity below. -/
def boxedJet6 (bits w n e : ℕ) (Q:Mat):Mat :=
 let b:ℕ:=1 <<< bits
 let half:ℕ:=1 <<< (bits-1)
 let y:ℤ:=((b:ℤ)-2)*(1+((b:ℤ)-1)*(b:ℤ)^w)^e*jetAt6 (b:ℤ) w Q
 let v:ℕ:=(y+(half*(((1 <<< (bits*n*w))-1)/(b-1)):ℕ)).toNat
 (List.range n).map fun i=>
   let row:=(v >>> (bits*w*i)) % (1 <<< (bits*w))
   (((List.range w).map fun j=>(((row >>> (bits*j)) % b:ℕ):ℤ)-(half:ℤ)).reverse.dropWhile (fun x=>x==0)).reverse
/-- The actual next derivative along the registered flow, using the specified exact integer scales;
the downstream integer comparison still checks the original cleared identity. -/
def recoveredJet6 (L R:ℕ) (p d:Mat) (k:ℕ):Mat :=
  normalize6 ((nextM p d k).map fun row=>row.map fun x=>(R:ℤ)*x/(L:ℤ))
end FluxPoly
end
section
namespace FluxPoly
def prev0_1:Mat:=[
  [],
 [30,(-15)],
 [(-40),60,(-20)],
 [60,(-90),60,(-15)],
 [(-24),60,(-60),30,(-6)],
 [6,(-15),20,(-15),6,(-1)]]
def den0_1:Mat:=[[6],[],[20],[],[6]]
def jet0_1:Mat:=recoveredJet6 1 1 prev0_1 den0_1 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_1: matSame (sc 1 jet0_1) (sc 1 (nextM prev0_1 den0_1 1))=true:=by decide
def prev0_2:Mat:=jet0_1
def den0_2:Mat:=[[6],[],[20],[],[6]]
def jet0_2:Mat:=recoveredJet6 2 1 prev0_2 den0_2 2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_2: matSame (sc 2 jet0_2) (sc 1 (nextM prev0_2 den0_2 2))=true:=by decide
def prev0_3:Mat:=jet0_2
def den0_3:Mat:=[[6],[],[20],[],[6]]
def jet0_3:Mat:=boxedJet6 29 12 21 4 [
 jd6 4 7560 3 0x381,
 jd6 5 16128 4 0x2c867,
 jd6 4 60480 5 0x18372,
 jd6 7 3840 6 0x8dae244a28,
 jd6 11 840 7 0x443620fae153c70037,
 jd6 7 23040 6 0x5bcb278208,
 jd6 11 1344 7 0xecb43c3b6150d740b9,
 jd6 10 7680 6 0xf5368052e02c17,
 jd6 13 280 7 0x9d5d89effcc80f9c7de0fc,
 jd6 11 1280 6 0x5bb98c32fb81d877,
 jd6 13 320 7 0x7856995c15dc27119ae336,
 jd6 8 5376 6 0x1a81e29d0c18,
 jd6 13 120 7 0x364a38eefcd86bbe040407,
 [],
 jd6 6 2880 7 0x131fc2b605,
 [],
 jd6 6 216 7 0x131fc2b605]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_3: matSame (sc 3 jet0_3) (sc 1 (nextM prev0_3 den0_3 3))=true:=by decide
def prev0_4:Mat:=jet0_3
def den0_4:Mat:=[[6],[],[20],[],[6]]
def jet0_4:Mat:=boxedJet6 36 14 26 5 [
 jd6 9 3024 4 0x35d116a21,
 jd6 7 60480 5 0x11908e3a0,
 jd6 14 1440 6 0xf2d2fc30ee73b67b8a5a,
 jd6 12 5040 7 0xa13cc47f74f630c6057f,
 jd6 17 240 8 0x179852b0b48ef4b0b609c5b70ed321fb2,
 jd6 16 672 7 0x162584e4f09b4c80325864b02cbf,
 jd6 15 2880 8 0x3462df1088b28280b74bb157982e3,
 jd6 15 5040 7 0x1cf55ba5a8f91201d3c74f8680,
 jd6 14 5040 8 0xbc549eceaf430411c50810cc2bb,
 jd6 16 2880 7 0xd7950dcad759ac8177b2ef714e0,
 jd6 18 672 8 0x8c74f5d28fb9da0544b102577f458901f03,
 jd6 16 240 7 0xf2a5afbbe2099ef105020a00e7f,
 jd6 16 1680 8 0x9c1444ea6db97401348746738640233,
 jd6 16 1440 7 0x122a6cfbe9dcd0df1fc83f901c3f,
 jd6 14 6720 8 0x1b430230c5ee6bb0e8c4494c30c,
 jd6 10 3024 7 0x4d753efe408f47c80,
 jd6 7 150480 8 0x2395d0b710e86,
 [],
 jd6 7 21600 8 0x2395d0b710e86,
 [],
 jd6 7 1296 8 0x2395d0b710e86]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_4: matSame (sc 4 jet0_4) (sc 1 (nextM prev0_4 den0_4 4))=true:=by decide
def prev0_5:Mat:=jet0_4
def den0_5:Mat:=[[6],[],[20],[],[6]]
def jet0_5:Mat:=boxedJet6 42 16 31 6 [
 jd6 10 18144 5 0xb3b428922ca2,
 jd6 12 41472 6 0x10d54643786f88000f,
 jd6 15 18144 7 0xca497e0f77815f24610e81bd7,
 jd6 18 4608 8 0x1d8433ae0e3cce8074314218a089afc097f,
 jd6 16 12096 9 0xa105101259273c67a3f780d0bd1ae32a66,
 jd6 15 32256 8 0xa8a93aa921aa3032a0ca81d1f893f,
 jd6 20 2688 9 0x16250b130219e32eab84ad6bc2f10ae26d234032a336,
 jd6 14 290304 8 0x754cda856e648283d41f470037f,
 jd6 21 864 9 0x1171145c486486a796438812c31e3c020ceb4f500652e96,
 jd6 11 4354560 8 0x62579cbc4c27e9fd2005f,
 jd6 22 1728 9 0x13f5f27ec01b720d63c95118438c84c3e19d381c0dbc0c8b7,
 jd6 14 96768 8 0x935022aeaf9084f3e79f930047f,
 jd6 22 2688 9 0xfd9b1fb3815ef9b52a5a0cdaeca4e83dcac5e11536c18c65,
 jd6 19 10752 8 0xc094a88175fb6768df36e20db881781f8b640,
 jd6 19 13440 9 0x1c831c840b6be6540e4285f470e04a2ec651c043d3,
 jd6 22 1536 8 0x90358fc5d9a22472cf3072ae441572204a06fc44580,
 jd6 19 18144 9 0x41b041c02e32d4444514fbbac20ed2548fe6019c1,
 jd6 16 13824 8 0x801380e902da05a26974d2f42c00f2f,
 jd6 18 6048 9 0x8bf11800f92d80c52ae679a9c1785723ac01967,
 [],
 jd6 8 1342656 9 0x110397caba0612405,
 [],
 jd6 8 155520 9 0x110397caba0612405,
 [],
 jd6 8 7776 9 0x110397caba0612405]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_5: matSame (sc 5 jet0_5) (sc 1 (nextM prev0_5 den0_5 5))=true:=by decide
def prev0_6:Mat:=jet0_5
def den0_6:Mat:=[[6],[],[20],[],[6]]
def jet0_6:Mat:=recoveredJet6 6 1 prev0_6 den0_6 6
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_6: matSame (sc 6 jet0_6) (sc 1 (nextM prev0_6 den0_6 6))=true:=by decide
def prev0_7:Mat:=jet0_6
def den0_7:Mat:=[[6],[],[20],[],[6]]
def jet0_7:Mat:=boxedJet6 59 20 41 8 [
 jd6 15 155520 7 0x1bd54e243e50daf2e40d07853d,
 jd6 18 331776 8 0x2e6451361d00ce8078de407cdf382fc3c80,
 jd6 22 82944 9 0x3ea507d4c0256a335831dcd8d4296042e415f3d0f8033ae4,
 jd6 21 552960 10 0xb62033420182689aab490a6890a68b65679159813e38029f7f,
 jd6 26 34560 11 0x14e100343500177e301f52fc09070736a77c194146716ee27e23d1c02dc26fc26f1c7,
 jd6 22 258048 10 0xe3cc200941dd824eda262a278d513c7b3184109fdf222afc2d680,
 jd6 25 64512 11 0x1a1a40828480e704108cf58069efcd74a0b15468fb24cf17f2c408129833e23eeeb,
 jd6 29 12288 10 0x2b4b120c2d1da17de1d49ab6dc58af6d2c6af6d2c7c1edb481fa1bb7cc36d57e1d93f80,
 jd6 30 1920 11 0x4f5ef90c66d710b86d6db4736b200056e7279b72cf3f2a534182019be7db404c3f3c85590012aed47,
 jd6 27 73728 10 0x4b473854b0282667aa28e753f8b53019ad4c067b9bd0a0995ad7c63e4df84c8e80,
 jd6 29 18432 11 0x78ca0425bf2284385e492b9cc381249d8cb0f90c17e3f1f7a37be10bb41e3bbce477be004618dd,
 jd6 22 1548288 10 0x134542b5c62652450798e2453cd229e78cff410ec5f0616fc12380,
 jd6 28 96768 11 0xd369508421dc1d5902b24954c021c195c9fbf0e7bb05ddc3949c0f344009f2519ba004a3373,
 jd6 23 1548288 10 0xb1760c7a4b55c5e50d26f4ec9fa3b27e8ccdc9f02fd808591f812380,
 jd6 30 18432 11 0x611b4b0f2c43e0e31034159fa0b4040790398f587a0ed826a9e23149a1d42e7f4f36e3014025576e9,
 jd6 29 73728 10 0xa4c1742e566894f942b93e48b034d98ca68d98ca68bb95fe7bbd331808023c7e04c8e80,
 jd6 36 384 11 0xe3a28ad08e4596cc274c6baa364fafb200a9c79f213ca7eab938b824c07738566cdfb048725231f17db5142003354d603,
 jd6 32 12288 10 0x1d8b610109e668f390e450a592c68c526c1e0644d83c0c8854f590f558cd9e017788d3f01d93f80,
 jd6 33 9216 11 0xf7bd3c04d6b2400ff4814d22c9d7b82e6ce3d6e5d6bec112c0065835583b4580b7cecc7c01738b400166792c,
 jd6 24 258048 10 0x2ed661a58955a782a8d7e353d9ee47b3dc8d4358f87d0e024dd3f02d680,
 jd6 31 16128 11 0x55a3c406b0cba058b4aa3308fe48103d664df502e988691e449777b3b1403fe286fc01996e0007e1548,
 jd6 24 552960 10 0x27a53164cf44c891177785e33bc33677867b18d5072815f200640029f7f,
 jd6 27 27648 11 0x3327243ff0f2219e0319a3a861ae50bef37d4c456884839805d60d94fc7cb435d003c7793,
 jd6 21 331776 10 0x7354206f937a9d2b741496a0896a0881487a9a7805ce7e03c80,
 jd6 28 10368 11 0x89b59056118418d90fb45ae380834ced7adc3450a395b976c13ba02fdbbbf0ccc9c001919b7,
 [],
 jd6 10 632862720 11 0x10505b401dd9d24d620af0c005,
 [],
 jd6 10 89330688 11 0x10505b401dd9d24d620af0c005,
 [],
 jd6 10 7464960 11 0x10505b401dd9d24d620af0c005,
 [],
 jd6 10 279936 11 0x10505b401dd9d24d620af0c005]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step0_7: matSame (sc 7 jet0_7) (sc 1 (nextM prev0_7 den0_7 7))=true:=by decide
/-- Checked adjacent matrices certify the derivative of the originally scaled
rational source. At step j the factorial-normalized jet has a factor j. -/
theorem linkedJet (P Q D:Mat) (k j b c:ℕ) (u q t:ℝ)
    (B:0<b) (C:0<c)
    (check:matSame (sc ((b*j:ℕ):ℤ) Q) (sc (c:ℤ) (nextM P D k))=true)
    (nz:1+(1-t)*q*(1-(1-t)*u)≠0) (hn:evalMat D (FiniteFlux.flow (1-t) u q) t≠0):
    let v:=FiniteFlux.flow (1-t) u q
    HasDerivAt (fun s=> (evalMat P (FiniteFlux.flow (1-t) u s) t/(evalMat D (FiniteFlux.flow (1-t) u s) t)^k)/(b:ℝ))
      ((j:ℝ)*(evalMat Q v t/(evalMat D v t)^(k+1)/(c:ℝ))) q:=by
  dsimp only
  let v:=FiniteFlux.flow (1-t) u q
  have E:=matSame_e _ _ check v t
  rw [sc_eval,sc_eval] at E
  push_cast at E
  have bb:(b:ℝ)≠0:=by exact_mod_cast B.ne'
  have cc:(c:ℝ)≠0:=by exact_mod_cast C.ne'
  have Z:((j:ℝ)*evalMat Q v t)/(c:ℝ)=evalMat (nextM P D k) v t/(b:ℝ):=by
    apply (div_eq_div_iff cc bb).mpr;linear_combination E
  have F:=(jetMat P D k u q t nz hn).div_const (b:ℝ)
  convert F using 1 <;> first | rfl |
    (change (j:ℝ)*(evalMat Q v t/(evalMat D v t)^(k+1)/(c:ℝ))=
        evalMat (nextM P D k) v t/(evalMat D v t)^(k+1)/(b:ℝ)
     calc
       _=((j:ℝ)*evalMat Q v t/(c:ℝ))/(evalMat D v t)^(k+1):=by ring
       _=(evalMat (nextM P D k) v t/(b:ℝ))/(evalMat D v t)^(k+1):=by rw [Z]
       _=_:=by ring)
end FluxPoly
end
section
open Set Finset
noncomputable section
namespace FiniteFlux
/-- A finite forward Taylor remainder, with no power-series truncation,
in the exactly normalized form used by the discrete flux certificate. -/
theorem oneFluxTaylor (f:ℝ→ℝ) (q:ℝ) (Q:0<q) (k:ℕ)
    (smooth:∀j:ℕ,∀s∈Icc 0 q, ContDiffAt ℝ j f s) :
    ∃s∈Icc 0 q, f q = (∑j∈range (k+1),q^j*(iteratedDeriv j f 0/(j.factorial:ℝ)))+
      q^(k+1)*(iteratedDeriv (k+1) f s/((k+1).factorial:ℝ)) := by
  have zeroM:(0:ℝ)∈Icc 0 q:=⟨le_rfl,Q.le⟩
  have c:ContDiffOn ℝ (k+1) f (uIcc 0 q):=by
    rw [uIcc_of_le Q.le];intro t ht
    simpa only [Nat.cast_add,Nat.cast_one] using (smooth (k+1) t ht).contDiffWithinAt
  obtain ⟨s,hs,E⟩:=taylor_mean_remainder_lagrange_iteratedDeriv Q.ne c
  rw [uIoo_of_lt Q] at hs
  rw [uIcc_of_le Q.le,taylor_within_apply,sub_zero] at E
  have V (j:ℕ):iteratedDerivWithin j f (Icc 0 q) 0=iteratedDeriv j f 0:=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc Q) (smooth j 0 zeroM) zeroM
  simp only [V,smul_eq_mul] at E
  have W:(∑ j∈range (k+1),((j.factorial:ℝ)⁻¹*q^j)*iteratedDeriv j f 0)=
    ∑j∈range (k+1),q^j*(iteratedDeriv j f 0/(j.factorial:ℝ)) := by
    apply sum_congr rfl;intro j _;ring
  refine ⟨s,⟨hs.1.le,hs.2.le⟩,?_⟩
  rw [W] at E
  linear_combination E
end FiniteFlux
end
end
section
open Set Finset Filter
open scoped Topology
namespace FiniteFlux
/-- A finite collection of verified derivative links is enough, even if a
rational chart has a pole somewhere outside this open neighborhood. -/
theorem linked_iterate (g:ℕ→ℝ→ℝ) (N:ℕ) (S:Set ℝ) (op:IsOpen S)
    (link:∀j<N,∀x∈S,HasDerivAt (g j) (((j+1:ℕ):ℝ)*g (j+1) x) x)
    (i:ℕ) (I:i≤N) (x:ℝ) (X:x∈S):
    iteratedDeriv i (g 0) x=(i.factorial:ℝ)*g i x:=by
  induction i generalizing x with
  | zero=>simp
  | succ i ih=>
    have lim:i<N:=by omega
    have e:iteratedDeriv i (g 0) =ᶠ[𝓝 x] fun y=>(i.factorial:ℝ)*g i y:=
      by filter_upwards [op.mem_nhds X] with y hy;exact ih (Nat.le_of_lt lim) y hy
    rw [iteratedDeriv_succ,e.deriv_eq,((link i lim x X).const_mul (i.factorial:ℝ)).deriv,Nat.factorial_succ]
    push_cast;ring
theorem linked_taylor (g:ℕ→ℝ→ℝ) (k:ℕ) (q:ℝ) (Q:0<q) (S:Set ℝ)
    (op:IsOpen S) (segment:Icc 0 q⊆S)
    (smooth:∀j:ℕ,∀s∈Icc 0 q,ContDiffAt ℝ j (g 0) s)
    (link:∀j<k+1,∀s∈S,HasDerivAt (g j) (((j+1:ℕ):ℝ)*g (j+1) s) s):
    ∃s∈Icc 0 q, g 0 q=(∑j∈range (k+1),q^j*g j 0)+q^(k+1)*g (k+1) s:=by
  obtain ⟨s,hs,E⟩:=oneFluxTaylor (g 0) q Q k smooth
  have K (j:ℕ) (J:j≤k+1) (x:ℝ) (X:x∈S):
      iteratedDeriv j (g 0) x/(j.factorial:ℝ)=g j x:=by
    rw [linked_iterate g (k+1) S op link j J x X]
    field_simp
  have zeroS:0∈S:=segment ⟨le_rfl,Q.le⟩
  have sumE:(∑j∈range (k+1),q^j*(iteratedDeriv j (g 0) 0/(j.factorial:ℝ)))=
      ∑j∈range (k+1),q^j*g j 0:=by
    apply sum_congr rfl;intro j J;rw [K j (Nat.le_of_lt (mem_range.mp J)) 0 zeroS]
  exact ⟨s,hs,by rw [sumE,K _ le_rfl s (segment hs)] at E;exact E⟩
end FiniteFlux
end
section
namespace FluxPoly
theorem smoothHorner {α:Type} (f:α→ℝ) (v:List α) (j:ℕ):
    ContDiff ℝ j (hv f v):=by
  induction v with
  | nil=>exact contDiff_const
  | cons a v ih=>exact contDiff_const.add (contDiff_id.mul ih)
theorem smoothFlowRatio (P D:Mat) (k j:ℕ) (u q t b:ℝ)
    (nz:1+(1-t)*q*(1-(1-t)*u)≠0) (hn:evalMat D (FiniteFlux.flow (1-t) u q) t≠0):
    ContDiffAt ℝ j (fun s=>evalMat P (FiniteFlux.flow (1-t) u s) t/(evalMat D (FiniteFlux.flow (1-t) u s) t)^k/b) q:=by
  have f:ContDiffAt ℝ j (FiniteFlux.flow (1-t) u) q:=by
    unfold FiniteFlux.flow;fun_prop (disch := assumption)
  have p:ContDiff ℝ j (fun s=>evalMat P s t):=smoothHorner _ _ _
  have d:ContDiff ℝ j (fun s=>evalMat D s t):=smoothHorner _ _ _
  exact ((p.contDiffAt.comp q f).div ((d.contDiffAt.comp q f).pow k) (pow_ne_zero _ hn)).div_const b
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I0 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev0_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_1 (FiniteFlux.flow (1-t) u s) t)^1 / (1:ℝ)
  | 1 => fun s => evalMat jet0_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_1 (FiniteFlux.flow (1-t) u s) t)^2 / (1:ℝ)
  | 2 => fun s => evalMat jet0_2 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_2 (FiniteFlux.flow (1-t) u s) t)^3 / (1:ℝ)
  | 3 => fun s => evalMat jet0_3 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_3 (FiniteFlux.flow (1-t) u s) t)^4 / (1:ℝ)
  | 4 => fun s => evalMat jet0_4 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_4 (FiniteFlux.flow (1-t) u s) t)^5 / (1:ℝ)
  | 5 => fun s => evalMat jet0_5 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_5 (FiniteFlux.flow (1-t) u s) t)^6 / (1:ℝ)
  | 6 => fun s => evalMat jet0_6 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_6 (FiniteFlux.flow (1-t) u s) t)^7 / (1:ℝ)
  | 7 => fun s => evalMat jet0_7 (FiniteFlux.flow (1-t) u s) t / (evalMat den0_7 (FiniteFlux.flow (1-t) u s) t)^8 / (1:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I0 (v t:ℝ) : evalMat den0_1 v t ≠ 0 := by
  have E:evalMat den0_1 v t=6+20*v^2+6*v^4:=by simp [den0_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I0 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 7):
    HasDerivAt (jetsP6I0 u t j) (((j+1:ℕ):ℝ)*jetsP6I0 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev0_1 jet0_1 den0_1 1 1 1 1 u s t (by decide) (by decide) step0_1 nz (denNZP6I0 _ _)
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
  · have H:=linkedJet prev0_2 jet0_2 den0_2 2 2 1 1 u s t (by decide) (by decide) step0_2 nz (denNZP6I0 _ _)
    have EP:prev0_2=jet0_1:=rfl
    have ED:den0_2=den0_1:=rfl
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev0_3 jet0_3 den0_3 3 3 1 1 u s t (by decide) (by decide) step0_3 nz (denNZP6I0 _ _)
    have EP:prev0_3=jet0_2:=rfl
    have ED:den0_3=den0_2:=rfl
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev0_4 jet0_4 den0_4 4 4 1 1 u s t (by decide) (by decide) step0_4 nz (denNZP6I0 _ _)
    have EP:prev0_4=jet0_3:=rfl
    have ED:den0_4=den0_3:=rfl
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev0_5 jet0_5 den0_5 5 5 1 1 u s t (by decide) (by decide) step0_5 nz (denNZP6I0 _ _)
    have EP:prev0_5=jet0_4:=rfl
    have ED:den0_5=den0_4:=rfl
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev0_6 jet0_6 den0_6 6 6 1 1 u s t (by decide) (by decide) step0_6 nz (denNZP6I0 _ _)
    have EP:prev0_6=jet0_5:=rfl
    have ED:den0_6=den0_5:=rfl
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev0_7 jet0_7 den0_7 7 7 1 1 u s t (by decide) (by decide) step0_7 nz (denNZP6I0 _ _)
    have EP:prev0_7=jet0_6:=rfl
    have ED:den0_7=den0_6:=rfl
    norm_num only [jetsP6I0,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
theorem actualTaylorP6I0 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 7):
    ∃s∈Icc 0 q, jetsP6I0 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I0 u t j 0)+q^(k+1)*jetsP6I0 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I0 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev0_1 den0_1 1 j u s t 1 (ne_of_gt (seg hs)) (denNZP6I0 _ _)
  · intro j J s hs; exact actualChainP6I0 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
def opPlus:=plus (liftOps intOps)
def opTimes:=times (liftOps intOps)
def constM (k:ℤ):Mat:=[[k]]
def coeffScale := scaleRows6
def powerM (P:Mat):ℕ→Mat
  | 0=>constM 1
  | k+1=>opTimes (powerM P k) P
theorem opPlus_e (P Q:Mat) (u t:ℝ):
    evalMat (opPlus P Q) u t=evalMat P u t+evalMat Q u t:=
  hv_plus _ _ (liftGood intOps _ intGood t) _ _ _
theorem opTimes_e (P Q:Mat) (u t:ℝ):
    evalMat (opTimes P Q) u t=evalMat P u t*evalMat Q u t:=
  hv_times _ _ (liftGood intOps _ intGood t) _ _ _
theorem constM_e (k:ℤ) (u t:ℝ):evalMat (constM k) u t=(k:ℝ):=by simp [evalMat,constM,hv]
theorem coeffScale_e (k:ℤ) (P:Mat) (u t:ℝ):evalMat (coeffScale k P) u t=(k:ℝ)*evalMat P u t:=by
  exact scaleRows6_e k P u t
theorem powerM_e (P:Mat) (k:ℕ) (u t:ℝ):evalMat (powerM P k) u t=(evalMat P u t)^k:=by
  induction k with
  | zero=>simp [powerM,constM_e]
  | succ k ih=>rw [powerM,opTimes_e,ih,pow_succ]
/-- Multiply by a power of the actual sixth-power quartic without forming a dense matrix product. -/
def mulDenStep6 (P:Mat):Mat :=
  evenThree6 (scaleRows6 6 P) (scaleRows6 20 P) (scaleRows6 6 P)
def mulDenPow6 (P:Mat):ℕ→Mat
 | 0=>P
 | k+1=>mulDenStep6 (mulDenPow6 P k)
def powRight6 (P D:Mat) (k:ℕ):Mat :=
 if D=sexticDen6 then mulDenPow6 P k else opTimes P (powerM D k)
theorem mulDenStep6_e (P:Mat) (u t:ℝ):
 evalMat (mulDenStep6 P) u t=evalMat P u t*evalMat sexticDen6 u t:=by
  simp only [mulDenStep6,evenThree6,addM_eval,shiftRows6_e,scaleRows6_e]
  norm_num [sexticDen6,evalMat,hv] <;> ring
theorem mulDenPow6_e (P:Mat) (k:ℕ) (u t:ℝ):
 evalMat (mulDenPow6 P k) u t=evalMat P u t*(evalMat sexticDen6 u t)^k:=by
  induction k with
  | zero=>simp [mulDenPow6]
  | succ k ih=>rw [mulDenPow6,mulDenStep6_e,ih,pow_succ];ring
theorem powRight6_e (P D:Mat) (k:ℕ) (u t:ℝ):
 evalMat (powRight6 P D k) u t=evalMat P u t*(evalMat D u t)^k:=by
  by_cases h:D=sexticDen6
  · subst D;simpa only [powRight6,if_true] using mulDenPow6_e P k u t
  · simp only [powRight6,if_neg h,opTimes_e,powerM_e]
def U0:Mat:=[[],[1]]
def T0:Mat:=[[0,1]]
def pU:Mat:=[[1],[1]]
def mU:Mat:=[[1],[-1]]
def mT:Mat:=[[2,-1]]
def deltaM:Mat:=[[1],[-1,1]]
def firstTest (p s:ℕ) (P:Mat):Bool:=
  matSame (opTimes (coeffScale 2 (opTimes U0 T0)) P)
    (coeffScale (s:ℤ) (opPlus (powRight6 T0 pU p)
      (opPlus (powRight6 mT mU p) (coeffScale (-2) (powerM deltaM p)))))
theorem first_honest (p s:ℕ) (P:Mat) (test:firstTest p s P=true) (u t:ℝ):
    2*u*t*evalMat P u t=(s:ℝ)*(t*(1+u)^p+(2-t)*(1-u)^p-2*(1-(1-t)*u)^p):=by
  have E:=matSame_e _ _ test u t
  simp only [opTimes_e,powRight6_e,opPlus_e,powerM_e,coeffScale_e,Int.cast_natCast,Int.cast_ofNat,Int.cast_neg] at E
  have hU:evalMat U0 u t=u:=by simp [U0,evalMat,hv]
  have hT:evalMat T0 u t=t:=by simp [T0,evalMat,hv]
  have hP:evalMat pU u t=1+u:=by simp [pU,evalMat,hv]
  have hM:evalMat mU u t=1-u:=by simp [mU,evalMat,hv,sub_eq_add_neg]
  have h2:evalMat mT u t=2-t:=by simp [mT,evalMat,hv,sub_eq_add_neg]
  have hD:evalMat deltaM u t=1-(1-t)*u:=by simp [deltaM,evalMat,hv];ring
  rw [hU,hT,hP,hM,h2,hD] at E
  linear_combination E
/-- Fixed actual sixth-power scalar recurrence, solved for the next registered source by exact coefficient division. The separately certified original identity restores the removed u factor. -/
def sourceSeed6 (k s b h:ℕ) (Q L D:Mat):Mat:=
  let T:=opPlus (coeffScale ((s*h:ℕ):ℤ) (opTimes (powerM mU 6) Q))
    (coeffScale (-((s*b:ℕ):ℤ)) (opTimes L (powRight6 (powerM deltaM 6) D k)))
  normalize6 (T.tail.map fun row=>row.map fun x=>x/((2*b*h:ℕ):ℤ))
end FluxPoly
end
section
namespace FluxPoly
def prev1_1:Mat:=boxedJet6 19 8 16 2 [
 jd6 4 30 2 0x4e,
 jd6 6 45 3 0x6529,
 jd6 10 6 4 0x90a2a3ed8,
 jd6 13 2 5 0x1e09c1786568db9,
 jd6 11 10 5 0x1208ed3b39b7a,
 jd6 9 45 5 0x22c4f798e5,
 jd6 11 20 5 0x301e6d3a3fa20,
 jd6 13 4 5 0x2b31c4b168d8805,
 jd6 12 6 5 0xec48f914803272,
 jd6 9 15 5 0x1b686868841,
 jd6 7 30 5 0x107749788,
 jd6 4 30 5 0x18dc5,
 jd6 4 18 5 0x27eb6,
 jd6 4 3 5 0x18dc5]
def den1_1:Mat:=[[6],[],[20],[],[6]]
def jet1_1:Mat:=recoveredJet6 1 1 prev1_1 den1_1 3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step1_1: matSame (sc 1 jet1_1) (sc 1 (nextM prev1_1 den1_1 3))=true:=by decide
def prev1_2:Mat:=jet1_1
def den1_2:Mat:=[[6],[],[20],[],[6]]
def jet1_2:Mat:=recoveredJet6 2 1 prev1_2 den1_2 4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step1_2: matSame (sc 2 jet1_2) (sc 1 (nextM prev1_2 den1_2 4))=true:=by decide
def prev1_3:Mat:=jet1_2
def den1_3:Mat:=[[6],[],[20],[],[6]]
def jet1_3:Mat:=boxedJet6 42 14 31 5 [
 jd6 12 3024 5 0xd81b0f23f30081,
 jd6 14 6480 6 0x4202b892af3e43c89879,
 jd6 18 2160 7 0x2be037b0c8876a7406b70893fc4648,
 jd6 22 240 8 0x1d8806bca1671ed295e81fc37e385ef533fe084428,
 jd6 22 288 8 0x7620166f1283e31960af109e021b06c1332c14bc29,
 jd6 21 672 8 0x86873c0978e4760e601e8bd9b15eea353ac5206,
 jd6 20 2240 8 0x25f81662b5c8c8ae6478a7b07125ba1e503515d,
 jd6 21 2240 8 0x7cd892eb19a21f90e7895969ab6ef181062228ca,
 jd6 23 720 8 0x4137047ac15e79626284cfb25c011154ed0d5080317c2,
 jd6 26 144 8 0x1474645ce1766f6842f6427e0b936fccfd608c03f3c98408aed,
 jd6 25 288 8 0x654f01a7b0c686ad19b2c087790d6804422bc7dd2fe2ac038,
 jd6 23 1440 8 0x2b00a3ac089b3ea5d786086e317e20243cda7140ab147,
 jd6 22 2240 8 0x933011a38bbe0623180d7081642194bc5f873c536ce,
 jd6 21 2240 8 0x9219a000f23d53e993e89129a74786dc408419299,
 jd6 22 1344 8 0xb5181224619bbab185bb757e23e27db8288d7c1ccb3,
 jd6 24 192 8 0x763e11dc81603d14ca032f7f4e3085d73c73d8a732af4a4,
 jd6 24 240 8 0x54fb018418b239e881ee577495c509323d37faaf0269a39,
 jd6 22 720 8 0xfb2c036d4055ffcf4b98ad6d4f662fc7fe3446edea,
 jd6 20 2160 8 0x26c01473150a8cb15c7e4850ab3cf438000a2d7,
 jd6 19 1008 8 0x581a4fd69fc2df12a8f5e3f4c141073386108,
 jd6 9 671328 8 0x40e5795fd04ed201d,
 jd6 7 1118880 8 0x2395d0b710e86,
 jd6 9 77760 8 0x40e5795fd04ed201d,
 jd6 7 129600 8 0x2395d0b710e86,
 jd6 9 3888 8 0x40e5795fd04ed201d,
 jd6 7 6480 8 0x2395d0b710e86]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step1_3: matSame (sc 3 jet1_3) (sc 1 (nextM prev1_3 den1_3 5))=true:=by decide
def prev1_4:Mat:=jet1_3
def den1_4:Mat:=[[6],[],[20],[],[6]]
def jet1_4:Mat:=recoveredJet6 4 1 prev1_4 den1_4 6
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step1_4: matSame (sc 4 jet1_4) (sc 1 (nextM prev1_4 den1_4 6))=true:=by decide
def prev1_5:Mat:=jet1_4
def den1_5:Mat:=[[6],[],[20],[],[6]]
def jet1_5:Mat:=recoveredJet6 5 1 prev1_5 den1_5 7
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step1_5: matSame (sc 5 jet1_5) (sc 1 (nextM prev1_5 den1_5 7))=true:=by decide
def prev1_6:Mat:=jet1_5
def den1_6:Mat:=[[6],[],[20],[],[6]]
def jet1_6:Mat:=boxedJet6 66 20 46 8 [
 jd6 22 36288 8 0x144d803a0235a83e7bb685e96c5d9db96799581044d,
 jd6 22 435456 9 0x12900094805a58d4b315033d3dd144deea8d01c06c089c35,
 jd6 25 217728 10 0x445800c1a40a815893fb9a82b9261db99f7da4cc35af097b4b18a222ee7a,
 jd6 26 725760 11 0x32a000edf0053ed305f14800ea3843f44d5cf94e247fed442d40e5f0961980652834,
 jd6 30 108864 11 0x8b38002ea30c04ed4640032c5f4470027914fb374177c95b8b1a8f1d42e2b8f2557b44884a01189,
 jd6 30 145152 11 0x7511004b3ed00685e9b007c590008afd26340c01726743fa939bf5e6250d6df06627a5bc0e6652e,
 jd6 34 16128 11 0x2e7f34008adad1408e190760450b2d9c3e4d549840d9a1afd68b893202de20ad627ccbddc73a95d5be027afaca8,
 jd6 32 96768 11 0x57869009ca044044e84eb0e24f0a0230f4aaf46a14260246d4eaf82c431bfa50189801196d07f11e450ef,
 jd6 37 4032 11 0x13c4d1b0075a7f8ba1081f42fe1458df553952f70f960f6a07a47e38f217adfc19bf828c443295941c59ce0d08e2d4b18ce8,
 jd6 39 1792 11 0x21ae6a9404f969f3e041d09f8c31bd4f0a84067ce5dd91c70706b9382dd95dfdb8aa14bfc23e7079126700a701cfba007594492e7,
 jd6 40 896 11 0x63df93ec049af21381148b50b6322ae206600722bf33b95828f5c66e409eb158cf5fa89a383af811be98bea735208207e70c828fb908,
 jd6 35 48384 11 0x5f10a640a020e52066b1f90b20cf075404b5d249bc6125648fc51a02b908da47917e130d4ae009f3bfac0039ef31af,
 jd6 37 12096 11 0x5925bf701efd1e05a3fe19262e369de372b802dce712265d08ae81ef84a241f7fd2dcd541528de6320c6a91adee0ad678b58,
 jd6 32 580608 11 0x5dd47703adf6300ca5599f0cf9eee01b2e269666a1678387c40c863dfccea71f1c1f8f20210b1004255d61,
 jd6 33 290304 11 0x77830502578577a43e6460e2bed942d93e2a530f14c32a41ce2e2c8f3df973ca26eb13b90d4e796760df2506c,
 jd6 32 580608 11 0xacf20104f3d834065fa1bb2505b15f946f0a88d5f2fdef613bb44861c9b7209399edbf40a768c0082fc017,
 jd6 38 12096 11 0x3a9df7e407c10ed2e4597ef53da0fd9c46c0cb74b36edb62c4c0a9806f1f464ef7073d791ce372e39cbc3e2c90b08c224808674,
 jd6 37 48384 11 0x22f621b404f2f209806f20ccac1ff19f90fa4b2d3fc70d8323edce6c6a64b438b7852b3837711c127c981d91d4008b9545d3,
 jd6 43 896 11 0xa0bc30090080a66764e81dcadd3d4e0181a53ec461473d62ab90f8428daf8fc47f35f9d909aa8b7d2ea6bc3e8487d706f9c9124c1816b49acb54,
 jd6 42 1792 11 0x7d27346d000d25fd6b0105c52161c0def6eafa7c0eb39933f83f7046fd3c25c09a10dc7a3a53016b8171a75c163f1896cbbcd000821904367,
 jd6 41 4032 11 0x128c14b10035bc5114205bc0c78a20e821516a59d7c1933032289623f3bf791d90413096c61fb0ada1153d9f4d0332f46f0d600ba29275c,
 jd6 38 32256 11 0x20ace4f000aec5680056dd900f0e8f63fa80e6cc5d2357689663912303c818255f2380e0a0847ea456f03885057c001dd92142,
 jd6 38 16128 11 0xa8e4a540218c6efd4390e979a639fca4325e40c2bb088df0be3b8ff52efdf9e07528a7265c75f6fa7880098c3ef2004a592e67,
 jd6 36 32256 11 0x3c55a4d02f367e6c13bc85ba34ce7d60e0b21b7a66ff7ce1e760c7c44cd6f4d9f50940007f7158009df59a7f01f56fa50,
 jd6 37 12096 11 0x2bc214301402f7d9a3cfa369ee620849dabda4a7fb722fc0076b7ecb6ee49e006ce364ab8966ebfcdc1b01a72100079df4a7,
 jd6 34 16128 11 0x8221b0915c22f9917a6780dbd235d2783c378a3276675710c0c44cb9582da0db27c6427b33f214233900227ab5c7,
 jd6 31 217728 11 0x1029df012bd3cc8977418a2e512e2ea73259a1f62331fccf120e089dca9ae9ff8e9206802b3b81bfe8d8,
 jd6 32 48384 11 0xa8bbf50676e7fc1dc282d355195460a700566fe8c5c860e61c7b6f9cc8fd404551567f11af258001f489af,
 jd6 32 36288 11 0x5a797c03ba699d120abe1e34a3af67668ba4988bb3433f8749de205c49a9a72a85a5380bf24807018cdfa8,
 jd6 10 72078418944 11 0x10505b401dd9d24d620af0c005,
 jd6 11 9850014720 11 0x10148ca4931cb07de882279844812,
 jd6 10 13133352960 11 0x10505b401dd9d24d620af0c005,
 jd6 11 1202185152 11 0x10148ca4931cb07de882279844812,
 jd6 10 1602913536 11 0x10505b401dd9d24d620af0c005,
 jd6 11 88179840 11 0x10148ca4931cb07de882279844812,
 jd6 10 117573120 11 0x10505b401dd9d24d620af0c005,
 jd6 11 2939328 11 0x10148ca4931cb07de882279844812,
 jd6 10 3919104 11 0x10505b401dd9d24d620af0c005]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step1_6: matSame (sc 6 jet1_6) (sc 1 (nextM prev1_6 den1_6 8))=true:=by decide
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I1 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev1_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_1 (FiniteFlux.flow (1-t) u s) t)^3 / (1:ℝ)
  | 1 => fun s => evalMat jet1_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_1 (FiniteFlux.flow (1-t) u s) t)^4 / (1:ℝ)
  | 2 => fun s => evalMat jet1_2 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_2 (FiniteFlux.flow (1-t) u s) t)^5 / (1:ℝ)
  | 3 => fun s => evalMat jet1_3 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_3 (FiniteFlux.flow (1-t) u s) t)^6 / (1:ℝ)
  | 4 => fun s => evalMat jet1_4 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_4 (FiniteFlux.flow (1-t) u s) t)^7 / (1:ℝ)
  | 5 => fun s => evalMat jet1_5 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_5 (FiniteFlux.flow (1-t) u s) t)^8 / (1:ℝ)
  | 6 => fun s => evalMat jet1_6 (FiniteFlux.flow (1-t) u s) t / (evalMat den1_6 (FiniteFlux.flow (1-t) u s) t)^9 / (1:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I1 (v t:ℝ) : evalMat den1_1 v t ≠ 0 := by
  have E:evalMat den1_1 v t=6+20*v^2+6*v^4:=by simp [den1_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I1 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 6):
    HasDerivAt (jetsP6I1 u t j) (((j+1:ℕ):ℝ)*jetsP6I1 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev1_1 jet1_1 den1_1 3 1 1 1 u s t (by decide) (by decide) step1_1 nz (denNZP6I1 _ _)
    norm_num only [jetsP6I1,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
  · have H:=linkedJet prev1_2 jet1_2 den1_2 4 2 1 1 u s t (by decide) (by decide) step1_2 nz (denNZP6I1 _ _)
    have EP:prev1_2=jet1_1:=rfl
    have ED:den1_2=den1_1:=rfl
    norm_num only [jetsP6I1,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev1_3 jet1_3 den1_3 5 3 1 1 u s t (by decide) (by decide) step1_3 nz (denNZP6I1 _ _)
    have EP:prev1_3=jet1_2:=rfl
    have ED:den1_3=den1_2:=rfl
    norm_num only [jetsP6I1,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev1_4 jet1_4 den1_4 6 4 1 1 u s t (by decide) (by decide) step1_4 nz (denNZP6I1 _ _)
    have EP:prev1_4=jet1_3:=rfl
    have ED:den1_4=den1_3:=rfl
    norm_num only [jetsP6I1,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev1_5 jet1_5 den1_5 7 5 1 1 u s t (by decide) (by decide) step1_5 nz (denNZP6I1 _ _)
    have EP:prev1_5=jet1_4:=rfl
    have ED:den1_5=den1_4:=rfl
    norm_num only [jetsP6I1,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev1_6 jet1_6 den1_6 8 6 1 1 u s t (by decide) (by decide) step1_6 nz (denNZP6I1 _ _)
    have EP:prev1_6=jet1_5:=rfl
    have ED:den1_6=den1_5:=rfl
    norm_num only [jetsP6I1,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
theorem actualTaylorP6I1 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 6):
    ∃s∈Icc 0 q, jetsP6I1 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I1 u t j 0)+q^(k+1)*jetsP6I1 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I1 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev1_1 den1_1 3 j u s t 1 (ne_of_gt (seg hs)) (denNZP6I1 _ _)
  · intro j J s hs; exact actualChainP6I1 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
/-- Polynomial identity connecting an actual old jet sum Q to the next rational
source P. s,b,h are their exact scalar denominators, D the common spatial one. -/
def recTest (p k s b h:ℕ) (P Q L D:Mat) : Bool:=
  matSame (coeffScale ((2*b*h:ℕ):ℤ) (opTimes U0 P))
    (opPlus (coeffScale ((s*h:ℕ):ℤ) (opTimes (powerM mU p) Q))
      (coeffScale (-((s*b:ℕ):ℤ)) (opTimes L (powRight6 (powerM deltaM p) D k))))
theorem rec_polynomial (p k s b h:ℕ) (P Q L D:Mat) (test:recTest p k s b h P Q L D=true) (u t:ℝ):
    2*(b:ℝ)*h*u*evalMat P u t =
      (s:ℝ)*h*(1-u)^p*evalMat Q u t-
      (s:ℝ)*b*evalMat L u t*(1-(1-t)*u)^p*(evalMat D u t)^k:=by
  have E:=matSame_e _ _ test u t
  simp only [opTimes_e,powRight6_e,opPlus_e,powerM_e,coeffScale_e] at E
  have U:evalMat U0 u t=u:=by simp [U0,evalMat,hv]
  have M:evalMat mU u t=1-u:=by simp [mU,evalMat,hv,sub_eq_add_neg]
  have F:evalMat deltaM u t=1-(1-t)*u:=by simp [deltaM,evalMat,hv];ring
  rw [U,M,F] at E
  push_cast at E
  linear_combination E
theorem rec_scalar (p k:ℕ) (u d D P Q L s b h:ℝ)
    (dn:d≠0) (Dn:D≠0) (sn:s≠0) (bn:b≠0) (hn:h≠0)
    (E:2*b*h*u*P=s*h*(1-u)^p*Q-s*b*L*d^p*D^k):
    (2*u*D/d^p)*(P/(s*D^(k+1)))=
      ((1-u)^p/d^p)*(Q/(b*D^k))-L/h:=by
  have ds: d^p≠0:=pow_ne_zero _ dn
  have DD: D^k≠0:=pow_ne_zero _ Dn
  rw [pow_succ]
  field_simp [ds,DD,Dn,sn,bn,hn]
  first | linear_combination E | linear_combination D*E | linear_combination -E | linear_combination -D*E
end FluxPoly
end
section
namespace FluxPoly
def combinedP6Round0A:Mat:=(coeffScale 1 (powRight6 jet0_1 den0_1 0))
def lambdaP6Round0A:Mat:=[[10,(-5)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem checkedP6Round0A:recTest 6 2 1 1 2 prev1_1 combinedP6Round0A lambdaP6Round0A den0_1=true:=by decide
open FiniteFlux
theorem trueP6Round0A (u t:ℝ) (nz:1-(1-t)*u≠0):
    let d:=1-(1-t)*u; let D:=evalMat den0_1 u t
    (2*u*D/d^6)*jetsP6I1 u t 0 0=
      ((1-u)^6/d^6)*(jetsP6I0 u t 1 0)-evalMat lambdaP6Round0A u t/2:=by
  intro d D
  have E:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
  have Dnz:D≠0:=by change evalMat den0_1 u t≠0;rw [E];positivity
  have f0:flow (1-t) u 0=u:=by simp [flow]
  have dd0:evalMat den0_1 u t=D:=rfl
  have dd1:evalMat den1_1 u t=D:=rfl
  have sums: evalMat combinedP6Round0A u t/((1:ℝ)*D^2)=jetsP6I0 u t 1 0:=by
    simp only [combinedP6Round0A,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,jetsP6I0,f0]
    simp only [dd0,dd1,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  have src:jetsP6I1 u t 0 0=evalMat prev1_1 u t/((1:ℝ)*D^3):=by
    simp only [jetsP6I1,f0]
    simp only [dd0,dd1,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  rw [src,←sums]
  exact rec_scalar 6 2 u d D (evalMat prev1_1 u t) (evalMat combinedP6Round0A u t)
    (evalMat lambdaP6Round0A u t) 1 1 2 nz Dnz (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat,d,D] using rec_polynomial 6 2 1 1 2 prev1_1 combinedP6Round0A lambdaP6Round0A den0_1 checkedP6Round0A u t)
end FluxPoly
end
section
namespace FluxPoly
def prev2_1:Mat:=boxedJet6 34 10 26 3 [
 jd6 11 162 4 0x5e5b40e452,
 jd6 14 81 5 0xa11cacb3ee8c2eb3,
 jd6 18 27 6 0x344145d0c2290cc2cf4cd24a0,
 jd6 17 135 6 0x2ce02160f603fad760e818ad,
 jd6 18 135 6 0x5d4018d2a5c6f84aaf7746d51,
 jd6 24 3 6 0x12da30bbee965766cf6f24da9ad102d639a,
 jd6 24 9 6 0x139fd0aa1663f4ed98cb0564cc7a511dbcd,
 jd6 25 4 6 0x946353ed98a7758739e815d79de81a43ee,
 jd6 22 60 6 0x356f46f326674af6921b054162400f0f,
 jd6 23 30 6 0x7f6812777d8f24998d19d586db002709f,
 jd6 27 2 6 0x1bb0f29a08f2e9545b9378917b9623b678200914,
 jd6 24 18 6 0x45b402ad5817f0f6092653d3b5864012ff2,
 jd6 25 6 6 0x2a91028914ee9c7dfecb90a78b68a7212e6ad,
 jd6 19 270 6 0x25961eca9858d8da49433e008686,
 jd6 18 270 6 0x10665453a853d5288a0ee084c7d,
 jd6 17 108 6 0x81991bcdd27835cc414c601dd,
 jd6 17 54 6 0x83b70ebcdebde6e4a3e2e8e82,
 jd6 18 27 6 0xb100d3ad77532657d786c0bed3,
 jd6 14 135 6 0x11055c2c2d7aa2a52ce58,
 jd6 13 135 6 0x2d07298004cd5ae849d,
 jd6 12 81 6 0xa935e77d8f6641222,
 jd6 9 81 6 0x48b5ca786a071,
 jd6 5 243 6 0x2aaea26]
def den2_1:Mat:=[[6],[],[20],[],[6]]
def jet2_1:Mat:=recoveredJet6 9 3 prev2_1 den2_1 5
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step2_1: matSame (sc 9 jet2_1) (sc 3 (nextM prev2_1 den2_1 5))=true:=by decide
def prev2_2:Mat:=jet2_1
def den2_2:Mat:=[[6],[],[20],[],[6]]
def jet2_2:Mat:=boxedJet6 49 14 36 5 [
 jd6 18 972 6 0x14342d99205d96516c87ecc030,
 jd6 19 4860 7 0x73c0d1f874c230a517858536761b9e2,
 jd6 22 1620 8 0x9d40517d06cd008aeecd50bf700a3aa00151c017f,
 jd6 24 1260 8 0x25f700b9d609a53c579c23ab3de03aace4f876b72ac956,
 jd6 28 252 8 0x8beb00de954105e3bd478aa4e35fe5fd8930dad7abf9021a648ba,
 jd6 29 168 8 0x1a1a781f035a49a98fd8c3bf81f001e81bdafe2b085f87fee9e6cfc1,
 jd6 26 1260 8 0x100ea43928fe51253be8c36c40c2e9be26288f8c93f9655d506,
 jd6 30 120 8 0x7d00104a64c9b71f384a3788d97558e661604cc17eff2570081e78df95,
 jd6 36 4 8 0x1f8e12f316dca22a461f11e675ae3b043c681a48a7a57b3eec6aaac73d7f9731658d964,
 jd6 37 4 8 0xfbf23a4089940c14d523ea37314b3fd5cd193f6fddfc371611d78563da2c9b8153ba8f65,
 jd6 33 84 8 0x2b993d88e1ab62f9ac606f977191b5d0a297c704b3f4b4fb8b956f2fe0e97aba3,
 jd6 33 140 8 0x1b476700a5f1df4554ded05932ba8d0780e7023819c85c32c0229ae501bdf7232,
 jd6 33 140 8 0x3c479c7917480da1d5dc9fa361658eea72ebee2e85dcba1888409858c2a1f1969,
 jd6 32 336 8 0x30ef77e1ccad5af5fde10788914cff34328c53c200ae95a330aebad13248c14,
 jd6 38 4 8 0x5f2ac0184be01af0be85b4bcee8e553c644c8124dee1e8d826cd19c34fd488234853210adb9,
 jd6 35 16 8 0x9c93a4b8903d158fecb3f3ec046cfbde89627669befd73b416e21b7f6be78aba51b02,
 jd6 33 60 8 0xab4248ba2568d7e22e8c3d3268cdfb32a04ab56d64bb2d6950f0f6ca807b28b98,
 jd6 28 1260 8 0x9fec7034c85c7460d0d0391740ec56c02778affda1c5efa423dd009,
 jd6 31 84 8 0xd211c127b052b39188acbb954c33f343674b5cffcb995b75f728dac7c7f28,
 jd6 30 252 8 0x3a6c1a0322cdc50ae7a1906cce3c381731b039db44c3b23069e0c7973dd,
 jd6 30 252 8 0x1fcf42c2d925642a65e785e05ac22d8174ce7859a4967b036484691a996,
 jd6 28 1080 8 0x13b9780a25b5d296e5246132fc787201486df7dc92fa74e008278ed,
 jd6 27 540 8 0x3c665a3ba23699dc533e398584e5ea36f418a0a0fe9df8858ef42,
 jd6 27 216 8 0x48cf48423564da9dcfc61eeac5e2196b14f89f7d2d356007daa6d,
 jd6 24 756 8 0x47eb3207ba4690a81c44d42e7b3c9afdfc6501f5f10b3b4,
 jd6 19 11340 8 0x39f03472d53b44f701bb9f11cd25035606bed,
 jd6 18 11340 8 0x2a044b3e3c58dbfc8833a58bae2cb1c24e4,
 jd6 16 11340 8 0x2d0145541c47adf90f06de331f80a61,
 jd6 17 972 8 0x4eb91701bb5b9786ecd4d87d93c8a203a,
 jd6 10 19440 8 0x48816930fe72bb4f841,
 jd6 7 43740 8 0x2395d0b710e86]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step2_2: matSame (sc 6 jet2_2) (sc 3 (nextM prev2_2 den2_2 6))=true:=by decide
def prev2_3:Mat:=jet2_2
def den2_3:Mat:=[[6],[],[20],[],[6]]
def jet2_3:Mat:=recoveredJet6 9 9 prev2_3 den2_3 7
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step2_3: matSame (sc 9 jet2_3) (sc 9 (nextM prev2_3 den2_3 7))=true:=by decide
def prev2_4:Mat:=jet2_3
def den2_4:Mat:=[[6],[],[20],[],[6]]
def jet2_4:Mat:=recoveredJet6 36 3 prev2_4 den2_4 8
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step2_4: matSame (sc 36 jet2_4) (sc 3 (nextM prev2_4 den2_4 8))=true:=by decide
def prev2_5:Mat:=jet2_4
def den2_5:Mat:=[[6],[],[20],[],[6]]
def jet2_5:Mat:=boxedJet6 75 20 51 8 [
 jd6 27 54432 9 0x98b700d4bae0caf6b01f5b04324e0ab9afaeb0008ca11787a578b0d03a,
 jd6 30 108864 10 0x238ac00aa9f30180d3b00e9ab7c2dca217d3e918d82dbc4f829992c1f38aebc983dda1ea,
 jd6 35 18144 11 0x63aac00237653802b5fabc01c8b9d002d263bb5cbb0284481c042d916d8c2cafeea7cd744a17dba3da011dbd6ed7,
 jd6 34 181440 11 0x2ab6f0006917d0019d84ac0577fce8c3a6013dc18e773909fa405ce13e25e7c9a35bf96f6669567cd40345159d,
 jd6 37 90720 11 0x6122c002d1449001972b36b033ffd578027f0dab08b1b782d5643769b49667112a88440b544474c0e1041110251513f88,
 jd6 41 12096 11 0x28b66c0006aefb74601c15e9804003d0fe5c386d281d7e1c4ffe1c4eec80f12ce42291317209178fe2dc04720f943c24f8c25bca73a25,
 jd6 42 6048 11 0x123fb19b004dc5957e004bcead625022609ddcbc2a88e4fbd82ac5fed9042dd9ae174398494fc3442202af151b308b024ddbe3c3a1c357bd4,
 jd6 42 12096 11 0xceeef30004244b49b4054f75019e0280914f4942f07abbf9a42291db761dd79cf6a4c40d2503ef58ab9ac51c765588522dbfa8102a313fba,
 jd6 43 10080 11 0x137056364022453561e014c80b369b06c8fe3adf02dec29e46951c1374d9ea211a927c64565e93aec1ff6d67161fd40afdcf8a5b387f09c13155,
 jd6 43 13440 11 0x16572960002de0a0302822493cc6760f5ad954c5a58e67c949e92f22dc795f84409c19a5bc4914dde845554dc763e9415389f9b348c2cec858d6,
 jd6 47 1344 11 0x324984fc44055e5d0bb1a039bfce2f443159a0293cc00532d0693bb748070f11a53a24ca9754f446b6531ea8960eb6148a7ae0808e58137a6b80a33f7ab86f5,
 jd6 47 1792 11 0x3a7eae94d0068d49db28f848d5066bc701ab306fbf0ee55b9ddfbe4202331f65915cb86492b19b6db1f41de8592c617fda562f24c68081d78568846b1439f3a,
 jd6 48 896 11 0x4c84dac47303cc237ad8c812aad9ffa79f2cfd61ec42f02cf85b5381252ff0c02d5e3bce15801f6846d03969ed5b170bb803d1705c443e83783dc80f03e5f7c32f,
 jd6 44 26880 11 0x3ab17ba6402cf198de7b0cfde424e0c1b66ae121b70e419dcc7c83e499bfd43297117de2ee973b847a9d480b0cb21e21028eeffd8659067166e6e6a,
 jd6 47 4480 11 0xae0265337c0f58076fd60080b049bb7c11bfc68b1226003734dee154174a74237fbfcfb0d12f147a5b3fdcfea78e2e6fe09da7fc89686a44b18022d93f5d873,
 jd6 48 1792 11 0x8a211213440592a4ee948d1404b8d84bce1571b42f567530b90e881235b7560b1c765ce5a5c462870f581d396350363c22fa8ab8ee33b4d86c6839065bef3a05c6,
 jd6 49 1344 11 0x472aa1e20ec1559aa84e61022d0a45c21870d23a0ad50d41b8a5a709ebc279e0fbfdc41f3ff3686a939818efec43722ba421d86a7398cb4969f2afa000c01f484d6ad,
 jd6 50 896 11 0x1c97680a6b803b73f8cace4c220ddd8c67d40985331c0d7d134d67e823cdb8b9ca8a1c7821691fc2ec5e9f281dc6dd36a5d761187ad08682e25faf8aa4e4198d9ad86cfa,
 jd6 48 2240 11 0xdfac5b567306a5ebb5aaa80cb0db45f1db175f8e0265ff7f07adb6d000afaaaf8ed27f14fd1207a44ac93eca01a638e148212bfee75de8cae806c00c990204794f,
 jd6 46 13440 11 0x1fccd2822802e157e5580c0036ce5ad3b2213fac749116391ad3923b3bbd6bc8ab89a29e806996ef1e47bdeecc7178555557fe47d7b1aab4b423e3139b32a,
 jd6 52 448 11 0x38b8746e1430126ed2e0d93800524c120d4f40b5d2c55f142f10c55b447da561ceb8f4ad9d9c7769b24b1265da0a972b0cb8d86b2f2d2ba0a9b21fa8f2d59a1803b480be10957,
 jd6 51 896 11 0x48c4059bca00172edf07a818127a5a93befb081b4a794807012cef47c8e8e1541319f3a604d8967f7b34222ba00924424dfed1a9238a398e0719e2be5e5e8813c9dc24e7d2,
 jd6 51 1344 11 0x2388c6b3e2c00ff41fff36c002c98745c9a9055538df9d660426d648933d1d6d62227bbac8449c97dd1f9757727e8d00927072da0fa9afb3c3393860b8528005ae5574c773,
 jd6 47 13440 11 0x2380309320015bc0c98608135f9cc2a7212c93859325295a54af5d45a8ad35917067e77467246c149a1b95cfd7927b57d07872f826fc97cc1a0801ac47c3fb1,
 jd6 46 20160 11 0x52f39b62500f4d34239902063d8f19fb28e2a96e4361da0321f9791cceaaf82ea7359193283c91819111a67dc0970bf8e8d67013c719a082004a69c2f2fa,
 jd6 44 48384 11 0x2a06d3e84025ebbf0d0d10e6bdc8aae43caefc65a5a1adb7dfcc2eba16bcccebce88db5eff061f6a7656310eacec890660576a3772dc01ac708f617,
 jd6 45 24192 11 0x17088ba03409e2c09cf181ed669cd567358bf837480376003487e8629437e61f18c5baaba0abf1f09e552b08021c735a0e60148c867139e0187894283e,
 jd6 42 48384 11 0x29356af34086658d285cba26ce46288ac22e0ecffbd65760540ec584de8835c79462f6060206d05df544ecf075e9503e7c74a2f80394aaab36,
 jd6 40 120960 11 0xd56d151b092fd3fcf829c8a1cd8764d8127ad08afa5d3b216e482ea36c36a01a3c0d2284828778226b0e8b8b142de044d80461386f7f,
 jd6 38 241920 11 0x36ed01ec081ad0bfec8372800ec4e00915ade09aa462c8b35b3100f74e61a8446c0f0d9b19dd5558aa6028808c5fc4176318aa2,
 jd6 41 24192 11 0x425c5fa5c1478d943602fa84d00054608ca1a8848157a85c7f5939de6bc1c8319d2931a7f8c12554282c4a8617c58ada1fca00548d3261b,
 jd6 38 145152 11 0x171a12ec03d13f16f44a8c6999e37162e5a15b32cbdaba95c47e37ae4613522f86296146584b260abd160c2cac9284061bae97e,
 jd6 40 18144 11 0x654491470415b509f0135f7193c7377df8e8986a797aa7138f85b1b8e88a4116873b5e4ad620482b9a411b530c4fb8c9d0019a644739,
 jd6 34 544320 11 0x1639cb003a40f3ac45f3360c32abc034d89302e3c85ed8783e096faa4859c2626bca75044d00bddef044062fb182,
 jd6 32 816480 11 0x742cbb04a5e4f815e252533e4f7d80770720679ff8f5f099cc875168b0baa8304257370d8d674001bffc47,
 jd6 29 1632960 11 0x4b0f001894eb63b03d3c5579339d2e1d4338729d9bb76fd8e97401dca33b9d584ff1bea0535362,
 jd6 29 816480 11 0x44092c15a3b1032a301b47ab9f844111af6d7cd8a95bedcc975be7041af94b4c3c3381003dbf17,
 jd6 25 4898880 11 0x2b0800e16a621d07430f673af77c62052642fb925a5692879429a202dbd8202faa2,
 jd6 24 2449440 11 0x917b05bfb81abf3d4b47108e2be7bcf310b3a0e178db283704cf0f3db001f05b,
 jd6 21 4898880 11 0x2d000ebaa23586332b6b1994a1c46f06c845a6aa950e082fc1a031c2,
 jd6 21 1469664 11 0x3b8412b582b45b3c8bc38d93658f891bfed5ef3015777c2f37002fa5,
 jd6 15 5878656 11 0x1201788e2251d33d3b5fbe904908286984c4813e,
 jd6 10 79361856 11 0x10505b401dd9d24d620af0c005]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step2_5: matSame (sc 15 jet2_5) (sc 3 (nextM prev2_5 den2_5 9))=true:=by decide
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I2 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev2_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den2_1 (FiniteFlux.flow (1-t) u s) t)^5 / (9:ℝ)
  | 1 => fun s => evalMat jet2_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den2_1 (FiniteFlux.flow (1-t) u s) t)^6 / (3:ℝ)
  | 2 => fun s => evalMat jet2_2 (FiniteFlux.flow (1-t) u s) t / (evalMat den2_2 (FiniteFlux.flow (1-t) u s) t)^7 / (3:ℝ)
  | 3 => fun s => evalMat jet2_3 (FiniteFlux.flow (1-t) u s) t / (evalMat den2_3 (FiniteFlux.flow (1-t) u s) t)^8 / (9:ℝ)
  | 4 => fun s => evalMat jet2_4 (FiniteFlux.flow (1-t) u s) t / (evalMat den2_4 (FiniteFlux.flow (1-t) u s) t)^9 / (3:ℝ)
  | 5 => fun s => evalMat jet2_5 (FiniteFlux.flow (1-t) u s) t / (evalMat den2_5 (FiniteFlux.flow (1-t) u s) t)^10 / (3:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I2 (v t:ℝ) : evalMat den2_1 v t ≠ 0 := by
  have E:evalMat den2_1 v t=6+20*v^2+6*v^4:=by simp [den2_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I2 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 5):
    HasDerivAt (jetsP6I2 u t j) (((j+1:ℕ):ℝ)*jetsP6I2 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev2_1 jet2_1 den2_1 5 1 9 3 u s t (by decide) (by decide) step2_1 nz (denNZP6I2 _ _)
    norm_num only [jetsP6I2,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
  · have H:=linkedJet prev2_2 jet2_2 den2_2 6 2 3 3 u s t (by decide) (by decide) step2_2 nz (denNZP6I2 _ _)
    have EP:prev2_2=jet2_1:=rfl
    have ED:den2_2=den2_1:=rfl
    norm_num only [jetsP6I2,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev2_3 jet2_3 den2_3 7 3 3 9 u s t (by decide) (by decide) step2_3 nz (denNZP6I2 _ _)
    have EP:prev2_3=jet2_2:=rfl
    have ED:den2_3=den2_2:=rfl
    norm_num only [jetsP6I2,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev2_4 jet2_4 den2_4 8 4 9 3 u s t (by decide) (by decide) step2_4 nz (denNZP6I2 _ _)
    have EP:prev2_4=jet2_3:=rfl
    have ED:den2_4=den2_3:=rfl
    norm_num only [jetsP6I2,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev2_5 jet2_5 den2_5 9 5 3 3 u s t (by decide) (by decide) step2_5 nz (denNZP6I2 _ _)
    have EP:prev2_5=jet2_4:=rfl
    have ED:den2_5=den2_4:=rfl
    norm_num only [jetsP6I2,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
theorem actualTaylorP6I2 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 5):
    ∃s∈Icc 0 q, jetsP6I2 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I2 u t j 0)+q^(k+1)*jetsP6I2 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I2 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev2_1 den2_1 5 j u s t 9 (ne_of_gt (seg hs)) (denNZP6I2 _ _)
  · intro j J s hs; exact actualChainP6I2 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
def combinedP6Round1A:Mat:=(opPlus (coeffScale 1 (powRight6 jet0_2 den0_2 1)) (coeffScale 1 (powRight6 jet1_1 den0_2 0)))
def lambdaP6Round1A:Mat:=[[70,305,(-340),85]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem checkedP6Round1A:recTest 6 4 9 1 72 prev2_1 combinedP6Round1A lambdaP6Round1A den0_2=true:=by decide
open FiniteFlux
theorem trueP6Round1A (u t:ℝ) (nz:1-(1-t)*u≠0):
    let d:=1-(1-t)*u; let D:=evalMat den0_2 u t
    (2*u*D/d^6)*jetsP6I2 u t 0 0=
      ((1-u)^6/d^6)*(jetsP6I0 u t 2 0+jetsP6I1 u t 1 0)-evalMat lambdaP6Round1A u t/72:=by
  intro d D
  have E:evalMat den0_2 u t=6+20*u^2+6*u^4:=by simp [den0_2,evalMat,hv];ring
  have Dnz:D≠0:=by change evalMat den0_2 u t≠0;rw [E];positivity
  have f0:flow (1-t) u 0=u:=by simp [flow]
  have dd0:evalMat den0_2 u t=D:=rfl
  have dd1:evalMat den1_1 u t=D:=rfl
  have dd2:evalMat den2_1 u t=D:=rfl
  have sums: evalMat combinedP6Round1A u t/((1:ℝ)*D^4)=jetsP6I0 u t 2 0+jetsP6I1 u t 1 0:=by
    simp only [combinedP6Round1A,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,jetsP6I0,jetsP6I1,f0]
    simp only [dd0,dd1,dd2,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  have src:jetsP6I2 u t 0 0=evalMat prev2_1 u t/((9:ℝ)*D^5):=by
    simp only [jetsP6I2,f0]
    simp only [dd0,dd1,dd2,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  rw [src,←sums]
  exact rec_scalar 6 4 u d D (evalMat prev2_1 u t) (evalMat combinedP6Round1A u t)
    (evalMat lambdaP6Round1A u t) 9 1 72 nz Dnz (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat,d,D] using rec_polynomial 6 4 9 1 72 prev2_1 combinedP6Round1A lambdaP6Round1A den0_2 checkedP6Round1A u t)
end FluxPoly
end
section
namespace FluxPoly
def prev3_1:Mat:=boxedJet6 47 12 36 4 [
 jd6 14 1458 6 0xe042e0c434bd02cfc48,
 jd6 19 729 7 0x1900810008d442a4e5a06374383aa55,
 jd6 22 810 7 0x762005c702b3311542c1390e09952e427974,
 jd6 26 135 7 0x75fc01f8fbc2617a41cbb762bf29e57960750eff69e,
 jd6 26 378 7 0x1e9501e3ff00844c24b074be89016a00040b156fc6f,
 jd6 29 63 7 0x3dc8f00332a5e3f7747da177e9056fbe265f73f646f8bbdee,
 jd6 29 126 7 0xe75880f9a7025f04e3a9c18f78adcede8a6f3b80c92154f3,
 jd6 31 45 7 0x6f31c82328fd227a6ff4fbce9c200754207fe6cf5497901251d2,
 jd6 33 18 7 0x85971f042f52c2ebc1eecf6ba12c0839d64f9c496f68c13813999c18,
 jd6 35 9 7 0x12e4540c3de288d82a02671c7971e023507b2fe272c4ba54c1b8bc3738bd,
 jd6 34 18 7 0xa97f0ca2055789de20ec86b6e2a0accadf422cccc15a7498449377a3d4,
 jd6 36 7 7 0x2393b64f1ef34bd6881b8a6f7bd2aaf09287f1be603924a6c100c1843d9839,
 jd6 33 70 7 0x1f953588a02a61b71b937376d4a7ba3bc1add0a1887522e361821ebc0,
 jd6 37 7 7 0x17fd951ec7a9ec8f00d2abc5469964760a3829ee38a7742f5508ce800b157466,
 jd6 35 18 7 0xdee9a9f8ed54e004d8877b906df2317842cbeb74288259cc82d068ef3d7b,
 jd6 36 9 7 0x723f33513996805cca00c22e5fb31ff1b5032af1ebb32706295f714bd32af2,
 jd6 34 18 7 0x3d37aae86ae85c75ff8d358eadf68459fc16ccf9896d73eaf90a1c63787,
 jd6 32 45 7 0x13866f337a87c700fc52da3b9a1d13886ae7e7b09c3c911f282b1926,
 jd6 30 126 7 0x544b072719b182eeaa37be2a50a81e6c98b07791f31582c5d6cb,
 jd6 30 63 7 0x60780736df2b4022acf4b31207585de7a8e360ac63dccbd544d5,
 jd6 27 378 7 0x21135190b7885ac78de644680feee33d3acbde7dae3df50,
 jd6 31 27 7 0xcfc21ac79df68825f6e2c99270a28198f35776a7037fa1db0b99d,
 jd6 26 810 7 0x104b821949fa53766fa8f78e2689a91a6a20b6478a6ac,
 jd6 28 81 7 0x5fe5592794f2c75ab12fc375be0c1b52776f35e801cba901,
 jd6 26 162 7 0x17ea7c261201da9f102a61d91e729ce657d78ac5bba68,
 jd6 23 567 7 0xb298c8b968302f1f9589511aa80d3f98c0a8935,
 jd6 15 51030 7 0xba890fb1d69a0722114688ab4,
 jd6 16 8505 7 0x5a722f85fab932889f94d4c1421,
 jd6 18 486 7 0x1aee297cdc4d2adade89d25abcc5e20,
 jd6 15 729 7 0x116cd504819dba19835c4a0e81,
 jd6 9 7290 7 0x48db2ae2e99d23c,
 jd6 6 10935 7 0x131fc2b605]
def den3_1:Mat:=[[6],[],[20],[],[6]]
def jet3_1:Mat:=boxedJet6 54 14 41 5 [
 jd6 20 1458 7 0x22402fd00001b3d397308688d05058c95,
 jd6 24 810 8 0x38400ab240009fb2098d332a780a26348f805bd035396,
 jd6 27 810 8 0xb130003e7f01812538841bb43b515b17f02474cbe1de20c6d22,
 jd6 30 270 8 0xbea7004cacdb061517106507f84aad1cac6750d2468fac2bc9a7c0c3d,
 jd6 34 54 8 0x91cf7c0388b8a003505b240e9990a7984ba30e608dd86edacf69789ecb2f04198,
 jd6 37 18 8 0x1947b400009cc228030acdb65a77620eace31d69c8b4bf50448ac6221a267581982952b8,
 jd6 35 90 8 0xdbbb200545fd0146e880efa284c67727003d214b19d8efddf94c043cd1a4056abf7,
 jd6 37 30 8 0x7d7e6082bffa3c58b4dc3f9c6c3e831a781e0dfe0315b9b2d2d14bd65d8d16ec2a3d4a8,
 jd6 40 6 8 0x8f8ed11009f616f68b37794ba888633cf81ffd0635d6ad073722e68c6a9572ca14046dd3e8dc2f,
 jd6 39 18 8 0x95b4b1461905b653f110bd93190bed14137fa3b4eab00927a47fccf3afa9708e45a8376e27b0,
 jd6 43 2 8 0x12a61eb9001f3d76d48c5198f5705f6400b976a06368b2b69f8b0df9c9bb0c462c2b66a8de11aaedc4d6f,
 jd6 39 30 8 0x1ea4319ba3619d1fb69ecc5fbf87f5d86a350cdea1fc410b77277450ca3d1900af1869271b770,
 jd6 44 2 8 0x20320a814016e1f628d475c053984680a5cc32478ad987647e71a8634779a66c92958561ec5c0984ac31a08,
 jd6 44 2 8 0x2d5c0879271fc46efa9b87cb055b95ddda66a0640aeb60a5485f614953e28a076042c7dd68dc192f1e71c07,
 jd6 44 2 8 0x4a7f0825f02d8dfd69ded9fef3a30e04f99d585b0ffa6b5d4362580c77b9bc2a139f7aed022324c6d1776e8,
 jd6 44 2 8 0x59e810933d33fe79263caaaccbfcd6d3ef4d965e4e06c04d2406294787ad0b3616893977b85c28a43368127,
 jd6 40 30 8 0x77eb5c0303de45bfb8bb2d9475d58ca3d2e902d0f482807689d83b18efa85e872d21b254b9ac82c,
 jd6 44 2 8 0x6e273127b333bce691d6c833fc25c0996b38003b72249178760f5eb7c5cbf97597034a1887e815079837563,
 jd6 41 18 8 0x5c66355c8132655650e53f602c07783684234a036d6b28fcebc8b3eb059e8ef2b6bf5f605433344f4,
 jd6 42 6 8 0x681523e934939e1f67fa383c8fc267c744cbb3563951ac6a0719e3d33879d1099eaaa3a004649d200d4,
 jd6 41 6 8 0x8d6725910151f59956bca9e5b643a088e0edb8328674bfb5fb80c40c903f9c7652282d8745430e9b7,
 jd6 37 90 8 0x529fc3778a3c1249c03e23d226210c2e1d4d37b552bd2dd4ef96d8ae429743167b555b848,
 jd6 40 18 8 0x1adeee1b0071b3b1b09102108552c2f8304d82773ff18ff289d33accadd6a317227641bae6fadc7,
 jd6 38 54 8 0x13c1d03f420bce17ea2234c5392d8436d2578a7ce102dc6a0552ae765911da654c4b0f842d8,
 jd6 37 54 8 0x1f9175b80863bc12cd120e489f13dcf6a8f9da962e13458a8dfaac5369148c581b7467c1f,
 jd6 32 810 8 0x30a306b18d3ec74590ac18db0f3ccd6d25413d5971789d23d55f2230af38880,
 jd6 31 810 8 0x3508f0031d7003547b49aa4c20bb6baf64eb5101488434e3eea2205e9787f,
 jd6 32 162 8 0x3b8ba751b4835a259074edfa79a1f4cc74d7c5d98d512ba46c337630f1973a0,
 jd6 31 162 8 0x32556002e21a61d2e118f0475ffbe9aa3f5b71050d5d34f08ea9a065abe67,
 jd6 27 810 8 0x3e6c0e38e266172b7a8d739122cf42bbb3ca6129229b0d87a4048,
 jd6 24 2430 8 0x3897019bfd553cb749d83efbae4388e8d49414a8c0db2b7,
 jd6 22 2430 8 0x47b9481642687acf0c310e5fdc6b97f64f52cc42078,
 jd6 21 1458 8 0x3b580d6abd5b61144cc9bfbf048c4d5091881b9ad,
 jd6 17 7290 8 0x2ff8ab011112fc329336b7408c6b2145e,
 jd6 12 21870 8 0x48205684c1fe40ac34e0101,
 jd6 7 153090 8 0x2395d0b710e86]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step3_1: matSame (sc 27 jet3_1) (sc 9 (nextM prev3_1 den3_1 7))=true:=by decide
def prev3_2:Mat:=jet3_1
def den3_2:Mat:=[[6],[],[20],[],[6]]
def jet3_2:Mat:=recoveredJet6 18 9 prev3_2 den3_2 8
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step3_2: matSame (sc 18 jet3_2) (sc 9 (nextM prev3_2 den3_2 8))=true:=by decide
def prev3_3:Mat:=jet3_2
def den3_3:Mat:=[[6],[],[20],[],[6]]
def jet3_3:Mat:=recoveredJet6 27 27 prev3_3 den3_3 9
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step3_3: matSame (sc 27 jet3_3) (sc 27 (nextM prev3_3 den3_3 9))=true:=by decide
def prev3_4:Mat:=jet3_3
def den3_4:Mat:=[[6],[],[20],[],[6]]
def jet3_4:Mat:=boxedJet6 82 20 56 8 [
 jd6 27 816480 10 0x597001658a006711a11b56a4804cf01090e18e068e636ab21c8e02d4118fe603,
 jd6 32 408240 11 0x15180005d720000b1c47028892cf0b109858156d3d109cdeafa1974af5c88d807726b7b0a8231131a0ac,
 jd6 36 272160 11 0x4ac04000096e64005de97ef01f39029c06d68018c39d235bd34615764d273d2d1da0d6db313571cc5b8498213a27674,
 jd6 37 680400 11 0x1a9760002c73a7e009c1cb180211652e80aaf0255e48be0b31489eadb80d8d6988c92b96a86a6779cd42ae3d84326fea7b,
 jd6 42 90720 11 0x19d93db00062b9e528015a08dd0a04cbd58ad4c2eb60adc461d5381dd6f1ee5806fb5d3198294805254bdd03c6c66d879b13a404d09f8ecb,
 jd6 44 45360 11 0x99aea38000ce28e2b0013c0c28135050b7119e600a1e33ba96e502c5ca0d4b40f77f1430cb3b641e6710f58c912e647144d0288750219647bfb44,
 jd6 43 272160 11 0x1506fae00071a9ac67806e3231cca004e69fb9b82353062311c77fda991c421dfb068044bb7981fe3ee8be638396611122652e600db7810c3eb,
 jd6 46 45360 11 0x73436c51002b730b51b002a7d5910cf02eb2c4d0f1c3a06482082e18db0ff80612a5411cf5d03adf79bb191412fd98785d848cf37a2805dc615ee1cd834,
 jd6 45 151200 11 0x1cd390da800e7398b576019055f9f7c00c92df4a4001cc41c8fe511372da31ec748a075384b829dfc9a54e2e04b00647aa61649018d834098b6f63c53,
 jd6 51 5040 11 0x6f6584a7ac00dd21ca2034007efda74fa6902b6bfe9941e021d808faef26512e5be5d8c3a29c6ed732f261465b0cc439ecf6c6095308e9b904e7ae6bc6c985486eeb4a13b,
 jd6 50 10080 11 0x28961e7afc009551c1d319c0cd23d3216620c0ab3470b0acb1e98303544462a0f8b85186c6e9a3f681dc2dd278bf602963f08543005c1f1c2523586b6207670ff6d2a64,
 jd6 54 1680 11 0x1fc1b65e3b1007988549b05300b99f74f1040b0aef2dc6494be074d98e42ccd6324f12fa36919a08c334e608d9108f2c018623779d86523dabc1616102ff12638077047a7a2f4b6503,
 jd6 52 10080 11 0xd3159e32fa00bf9d83d776f045c1ad458b500e361c19dbdb11b722407fcc440dc401770b2e743303e212d9d982b8fab58587033ab8bf23f9bf200ceb3ca1c0d0ecdd49fbb29c,
 jd6 53 5600 11 0xb7237f792ec05084199b3e800df6e5e93e9f51437ccf43b5ac0e5868aae7348428f650a66fde6dcdc071ae8eb88c91dedee68138b98a5712c8b38b8a5f94516ff81b01e68b3af11,
 jd6 53 6720 11 0x133b2a5f83c807e03be058b9614098f20acc3818a902dc65aaf8ae6bff24a8898a84b5c38de73918d8a0af2a8b97fee9501ccbc0013c2810b8c3e0bcbc8b966872e136dd9cc9a8b6,
 jd6 56 1120 11 0x2fee5a09eef1024e8fc32db6240ab6a9eca2077315e5a99264f5b005d09aaab1f15544aafa157e544b9137b89eef98c664f2ae0bb2a8a71091a983d2be9726cd942827b3c005e00cadda3271,
 jd6 55 2240 11 0x9e808e716a700e168f9ae67f28754dc6d3c9b5e17842c23a56f221c5ca9b23450b5db0be7fe387545dbcf4065140576330ff06b5645c43650d006713c8a8b2eb00243da829f2e73257fac,
 jd6 56 1120 11 0x6f6370e1211f048c82f5f25950107bba12d673cb106cfb69911070322a5ad3585c24b20c02c0ce5a87db74dbd2cf74ce50b65d3f338e573be0ea8f8180b9321d3a1105109c0645a7207b16a3,
 jd6 53 11200 11 0x3ca42536bd3012071d0eca1f61b8218651ca9403316a782a2e5a53f92e81502eee195f473f58a9639788dfebe29169a119bbc2882a9e3abebd20a0d31f4d0a543ae0e6359431c41c,
 jd6 56 1120 11 0xb13fae9178d305cc8880e100880d037b38ae379f1304470512c85f8b40d7ed6687befe8b8e21ab7a8ba7ea0a155b361849fbbeb20407b8b0ce4c6246a63d58ec340deae7d40cae0b2244b3b3,
 jd6 56 2240 11 0x616c892a363002c6d2de29c61903c7682e280cd613dac94c061a60514f37dfe0338d6e3b5e8e0981f413613f92f3a8157277a36cc6ab03854a56573ecde4393fab52af6c0107fdff1c37e2a4,
 jd6 57 1120 11 0x2df07e97309dc08490d9fb885600153a8cfc0251e1d19f7021f22dfa6473e1dd6fff68dd9e8b71700e46a9f9b210fe7e3bd20e0acc27914858dbf21c67ddabd0aaceeeed6e18011589efce5724b,
 jd6 55 6720 11 0x67f58579b48003790274a9f77811ecfcc7511d9121b09ad37146838e09abe1c26bc62e5274d5486bc5ba375316d5c4c749eaf56acb0f14ba3a1578d620b7176d5713cef82a7d6dedbf764,
 jd6 56 5600 11 0x169b67b4a9bd00357e99acc35401c5472d187d7006a381d70fa31703d622e6c8732d39a0d7404d101c815ec6f48ff7138ef9ebe4e39b1054bc67d1cdcc031866c873a8cdb8025a19200cc66b,
 jd6 54 20160 11 0x409bb2db45a0012716ef8e21c037ed2b114c970256bc2e7cd70c8628743c32f386c0284a1ff878ebc7bc02fa4db8a0cc11f8d4bcc5476e916146dc213ce0519b9b3a4055919590acb4,
 jd6 57 3360 11 0x3dad785efeec0071875102d8500204251d13f5b109e072a0d3c768156389e639d19c58800b6488b3549054e51f9c86d5d66ae17cc620f64162b6b4bf772e742105931da8ca68003e52f60ecd13,
 jd6 54 20160 11 0x2663b1406fc0067e37e25497c0f1980a18af8e156a4881f43a2d10dadc1601d64801b4c4b7e07ae461860c092d426133a03192f45c85e71007261f0034e0c93aa8b5c025dfedf869db,
 jd6 54 10080 11 0x59f4e46d3a9015a873899c6f02bffc9b22a2db3187b68ea89de207d66c2dd9cc7ce7df63947c04319a968475d25f6b2122718098205f2a0e9fad0e502c90f3dd049ec062a6a58cf9b4,
 jd6 49 302400 11 0xfa2110dd08076a44fe0876194af1ba20b42f5620d08374b47c59b78f0c235b7e797399ee00b42c45e5a2bdb3744f6bb80566155694a014574d2c78fc021b5fb5cdbb,
 jd6 50 60480 11 0x14471da3ecb045770e33368066f8010ff97b539108991206281a1d40a151bb78a477b33b41cd3d3f6decf318d43e16cb4202e4b99649d0e06a4cea7d4b8c02538c10f1c2,
 jd6 46 362880 11 0x2dd78c51ea08e67567b74cba86bf2db0a83d95cd64c6f61fff465cbecc6e544b2d2d83b77352d3a09cfd63d24dc10047d1cb6f041b4b53cc5c0948d6e9f42,
 jd6 46 181440 11 0x41893680f30b2364df0900c904856e03379d948344ae2b7de34410af9c27dc51cae1ae11f32b011554022b60ae112d2892497321be66cf0ba01ab5f55f8c1,
 jd6 47 90720 11 0x11cf1d8f86015669a301e08b188a49621a363f3227ea9abb2ef3cb1c9a0c731560da7cd36d17a8bd88b89f9e48eb2a8f04b08b168750ce94386282238028c90c,
 jd6 44 680400 11 0x493077c0702d5a2f5f000d4087dafaf2762cef7a9052d0bd386af7ec010dc0a08b71ffa87756a3fcce7758349506acabd0f039457fb401da714113b,
 jd6 44 272160 11 0x6543653d4043cd0c923b151af9870a83ffc1a79af381eaf87653cb7b299f2543b6a1c398c1a7dda8811dbf397c85d24680fba22f23c701f6a0899c4,
 jd6 44 136080 11 0x6f68bf9af049ea6d46301679a55299741d89a913f080bc86b6661b017ec14a34ab81efd620776007f61568370a9a0c1810fb60226d2c02138d3c15b,
 jd6 40 816480 11 0x8c34c0ec05cc1f9b151c1984574a52219b7d9ba0aeea9bb6dccc1b5563d8d848481a96ce850a0b47197f484c14735634e102b5469924,
 jd6 40 408240 11 0x83972e8705620859f019deb3a3a54b1985bba0921e08dc01c7da5780d4c371e21c938757060c503f82977ab7122cb718700264d5738b,
 jd6 36 4082400 11 0x53c9ad80373dd2ef10aff1ba630a94f45b5f03933788250bec277fb71b94c5895d09c7299e55be80beade87f0191da65c,
 jd6 34 3674160 11 0x273e111065f13eb0799d91cf57ae20fe2a6295f71e6894701380bb3c739a5ea9c4120168f7b147c6f4200ab9b57b,
 jd6 33 2449440 11 0x4c42a881910a1a63c67019457d4364bd58471b73a7dedfa7c96602189e3301faa50dbc518549c00ca058d6b2c,
 jd6 33 1224720 11 0x39c9f0c129bc3f02c0e10bd3f0edd083c8a42eb68e2bd8393c00590d6c1567b4190a866f43891bce803ac7f03,
 jd6 28 7348320 11 0x98eec06444b71e20ce25766f9ba9cb594e7b7c6be1f4eea9be94a748d668014ba29702b6134,
 jd6 25 18370800 11 0x537b41aa3683e867358c224548948f8a68d1b2806f93744421e16744bdba804e12b,
 jd6 23 22044960 11 0xbcb80f6e389409835906acfa99235903c4c94a5eb4fe5844403218080d104,
 jd6 21 22044960 11 0x3a0c125802aa553bf943898c6595791da2f6004415d6343058803125,
 jd6 13 396809280 11 0x48176384513ce9b5679ee8e7a1204ae04e,
 jd6 10 992023200 11 0x10505b401dd9d24d620af0c005]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step3_4: matSame (sc 108 jet3_4) (sc 9 (nextM prev3_4 den3_4 10))=true:=by decide
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I3 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev3_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den3_1 (FiniteFlux.flow (1-t) u s) t)^7 / (27:ℝ)
  | 1 => fun s => evalMat jet3_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den3_1 (FiniteFlux.flow (1-t) u s) t)^8 / (9:ℝ)
  | 2 => fun s => evalMat jet3_2 (FiniteFlux.flow (1-t) u s) t / (evalMat den3_2 (FiniteFlux.flow (1-t) u s) t)^9 / (9:ℝ)
  | 3 => fun s => evalMat jet3_3 (FiniteFlux.flow (1-t) u s) t / (evalMat den3_3 (FiniteFlux.flow (1-t) u s) t)^10 / (27:ℝ)
  | 4 => fun s => evalMat jet3_4 (FiniteFlux.flow (1-t) u s) t / (evalMat den3_4 (FiniteFlux.flow (1-t) u s) t)^11 / (9:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I3 (v t:ℝ) : evalMat den3_1 v t ≠ 0 := by
  have E:evalMat den3_1 v t=6+20*v^2+6*v^4:=by simp [den3_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I3 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 4):
    HasDerivAt (jetsP6I3 u t j) (((j+1:ℕ):ℝ)*jetsP6I3 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev3_1 jet3_1 den3_1 7 1 27 9 u s t (by decide) (by decide) step3_1 nz (denNZP6I3 _ _)
    norm_num only [jetsP6I3,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
  · have H:=linkedJet prev3_2 jet3_2 den3_2 8 2 9 9 u s t (by decide) (by decide) step3_2 nz (denNZP6I3 _ _)
    have EP:prev3_2=jet3_1:=rfl
    have ED:den3_2=den3_1:=rfl
    norm_num only [jetsP6I3,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev3_3 jet3_3 den3_3 9 3 9 27 u s t (by decide) (by decide) step3_3 nz (denNZP6I3 _ _)
    have EP:prev3_3=jet3_2:=rfl
    have ED:den3_3=den3_2:=rfl
    norm_num only [jetsP6I3,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev3_4 jet3_4 den3_4 10 4 27 9 u s t (by decide) (by decide) step3_4 nz (denNZP6I3 _ _)
    have EP:prev3_4=jet3_3:=rfl
    have ED:den3_4=den3_3:=rfl
    norm_num only [jetsP6I3,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
theorem actualTaylorP6I3 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 4):
    ∃s∈Icc 0 q, jetsP6I3 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I3 u t j 0)+q^(k+1)*jetsP6I3 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I3 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev3_1 den3_1 7 j u s t 27 (ne_of_gt (seg hs)) (denNZP6I3 _ _)
  · intro j J s hs; exact actualChainP6I3 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
def combinedP6Round2A:Mat:=(opPlus (opPlus (coeffScale 3 (powRight6 jet0_3 den0_3 2)) (coeffScale 3 (powRight6 jet1_2 den0_3 1))) (coeffScale 1 (powRight6 jet2_1 den0_3 0)))
def lambdaP6Round2A:Mat:=[[280,840,820,(-2455),1350,(-225)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem checkedP6Round2A:recTest 6 6 27 3 864 prev3_1 combinedP6Round2A lambdaP6Round2A den0_3=true:=by decide
open FiniteFlux
theorem trueP6Round2A (u t:ℝ) (nz:1-(1-t)*u≠0):
    let d:=1-(1-t)*u; let D:=evalMat den0_3 u t
    (2*u*D/d^6)*jetsP6I3 u t 0 0=
      ((1-u)^6/d^6)*(jetsP6I0 u t 3 0+jetsP6I1 u t 2 0+jetsP6I2 u t 1 0)-evalMat lambdaP6Round2A u t/864:=by
  intro d D
  have E:evalMat den0_3 u t=6+20*u^2+6*u^4:=by simp [den0_3,evalMat,hv];ring
  have Dnz:D≠0:=by change evalMat den0_3 u t≠0;rw [E];positivity
  have f0:flow (1-t) u 0=u:=by simp [flow]
  have dd0:evalMat den0_3 u t=D:=rfl
  have dd1:evalMat den1_2 u t=D:=rfl
  have dd2:evalMat den2_1 u t=D:=rfl
  have dd3:evalMat den3_1 u t=D:=rfl
  have sums: evalMat combinedP6Round2A u t/((3:ℝ)*D^6)=jetsP6I0 u t 3 0+jetsP6I1 u t 2 0+jetsP6I2 u t 1 0:=by
    simp only [combinedP6Round2A,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,jetsP6I0,jetsP6I1,jetsP6I2,f0]
    simp only [dd0,dd1,dd2,dd3,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  have src:jetsP6I3 u t 0 0=evalMat prev3_1 u t/((27:ℝ)*D^7):=by
    simp only [jetsP6I3,f0]
    simp only [dd0,dd1,dd2,dd3,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  rw [src,←sums]
  exact rec_scalar 6 6 u d D (evalMat prev3_1 u t) (evalMat combinedP6Round2A u t)
    (evalMat lambdaP6Round2A u t) 27 3 864 nz Dnz (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat,d,D] using rec_polynomial 6 6 27 3 864 prev3_1 combinedP6Round2A lambdaP6Round2A den0_3 checkedP6Round2A u t)
end FluxPoly
end
section
open Finset
namespace GPBinomialPower
def W(p n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^p
theorem weightStep(p n a k:ℕ)(K:k<n):
  a^p*(k+1)^p*W p n a (k+1)=(n-k)^p*W p n a k:=by
  have E:n-(k+1)+1=n-k:=by omega
  have J:(a*(k+1))*(n.choose (k+1)*a^(n-(k+1)))=(n-k)*(n.choose k*a^(n-k)):=by
    calc (a*(k+1))*(n.choose (k+1)*a^(n-(k+1)))=(n.choose (k+1)*(k+1))*(a^(n-(k+1))*a):=by ring
         _=(n-k)*(n.choose k*a^(n-k)):=by rw [Nat.choose_succ_right_eq,←pow_succ,E];ring
  calc a^p*(k+1)^p*W p n a (k+1)=((a*(k+1))*(n.choose (k+1)*a^(n-(k+1))))^p:=by simp only [W,mul_pow]
       _=((n-k)*(n.choose k*a^(n-k)))^p:=by rw [J]
       _=(n-k)^p*W p n a k:=by simp only [W,mul_pow]
theorem weightBalance(p n a:ℕ)(hp:0<p)(g:ℕ→ℝ):
  (∑k∈range (n+1),((a^p*k^p*W p n a k:ℕ):ℝ)*g k)=
  ∑k∈range (n+1),(((n-k)^p*W p n a k:ℕ):ℝ)*g (k+1):=by
  calc (∑k∈range (n+1),((a^p*k^p*W p n a k:ℕ):ℝ)*g k)=
        ∑k∈range n,((a^p*(k+1)^p*W p n a (k+1):ℕ):ℝ)*g (k+1):=by rw [sum_range_succ'];simp [zero_pow hp.ne']
       _=∑k∈range n,(((n-k)^p*W p n a k:ℕ):ℝ)*g (k+1):=by
         apply sum_congr rfl;intro k hk;rw [weightStep p n a k (mem_range.mp hk)]
       _=∑k∈range (n+1),(((n-k)^p*W p n a k:ℕ):ℝ)*g (k+1):=by rw [sum_range_succ];simp [zero_pow hp.ne']
theorem massPos(p n a:ℕ)(A:0<a):0<(∑k∈range (n+1),W p n a k):=by
  have B:W p n a 0≤∑k∈range (n+1),W p n a k:=single_le_sum (f:=W p n a) (fun i _=>Nat.zero_le _) (by simp)
  have V:0<W p n a 0:=by simp [W];positivity
  omega
def mass (p n a : ℕ) := ∑ k ∈ range (n+1), W p n a k
theorem massDenom (p n a : ℕ) : mass p n a = GPWeightedCutoff.denom n a p := by
  let f := fun j => (n.choose j * a^j)^p
  calc
    mass p n a = ∑ k ∈ range (n+1), f (n+1-1-k) := by
      unfold mass
      apply sum_congr rfl
      intro k hk
      have h : k ≤ n := by have := mem_range.mp hk; omega
      simp only [f,Nat.add_sub_cancel]
      rw [Nat.choose_symm h]
      rfl
    _ = _ := sum_range_reflect f (n+1)

theorem momentStep (p n a k : ℕ) : (k+1)^p*W p (n+1) a (k+1) = (n+1)^p*W p n a k := by
  have E : (n+1)-(k+1) = n-k := by omega
  have V : (k+1)*((n+1).choose (k+1)*a^((n+1)-(k+1))) =
      (n+1)*(n.choose k*a^(n-k)) := by
    rw [E]
    calc
      _ = ((n+1).choose (k+1)*(k+1))*a^(n-k) := by ring
      _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
  calc
    (k+1)^p*W p (n+1) a (k+1) = ((k+1)*((n+1).choose (k+1)*a^((n+1)-(k+1))))^p := by simp only [W,mul_pow]
    _ = _ := by rw [V]; simp only [W,mul_pow]

theorem powerMoment (p n a : ℕ) (hp : 0 < p) :
    (∑ k ∈ range (n+2), k^p*W p (n+1) a k) = (n+1)^p * GPWeightedCutoff.denom n a p := by
  rw [← massDenom]
  unfold mass
  calc
    _ = ∑ k ∈ range (n+1), (k+1)^p*W p (n+1) a (k+1) := by
      have T := Finset.sum_range_succ' (fun k => k^p*W p (n+1) a k) (n+1)
      change (∑ k ∈ range (n+1+1), k^p*W p (n+1) a k) =
        (∑ k ∈ range (n+1), (k+1)^p*W p (n+1) a (k+1)) + (0:ℕ)^p*W p (n+1) a 0 at T
      rw [show (0:ℕ)^p=0 from zero_pow hp.ne', Nat.zero_mul, Nat.add_zero] at T
      exact T
    _ = ∑ k ∈ range (n+1), (n+1)^p*W p n a k := by
      apply sum_congr rfl
      intro k hk
      exact momentStep p n a k
    _ = _ := by rw [mul_sum]
end GPBinomialPower
end
section
open Finset
noncomputable section
namespace GPBinomialPower
def M (p n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W p n a k : ℕ) : ℝ)
def ex (p n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W p n a k : ℝ)*f k)/M p n a
def center (h : ℝ) (k : ℕ) : ℝ := k/h-1
theorem M_pos (p n a : ℕ) (ha : 0 < a) : 0 < M p n a := by
  unfold M
  exact_mod_cast massPos p n a ha
theorem ex_congr (p n a : ℕ) (f g : ℕ → ℝ) (E : ∀ k ≤ n, f k=g k) : ex p n a f=ex p n a g := by
  unfold ex
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [E k (by have := mem_range.mp hk;omega)]
theorem ex_const (p n a : ℕ) (ha : 0 < a) (c : ℝ) : ex p n a (fun _ => c)=c := by
  have H := M_pos p n a ha
  unfold ex
  rw [← sum_mul]
  have E : (∑ k ∈ range (n+1), (W p n a k : ℝ))=M p n a := by simp [M]
  rw [E]; field_simp
theorem ex_add (p n a : ℕ) (f g : ℕ → ℝ) :
    ex p n a (fun k => f k+g k)=ex p n a f+ex p n a g := by simp [ex,mul_add,sum_add_distrib,add_div]
theorem ex_sub (p n a : ℕ) (f g : ℕ → ℝ) :
    ex p n a (fun k => f k-g k)=ex p n a f-ex p n a g := by simp [ex,mul_sub,sum_sub_distrib,sub_div]
theorem ex_scale (p n a : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ex p n a (fun k => c*f k)=c*ex p n a f := by
  unfold ex
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk;ring
end GPBinomialPower

end
end
section
open Finset
namespace GPBinomialPower
theorem exBalance (p n a : ℕ) (hp : 0 < p) (g : ℕ → ℝ) :
    ex p n a (fun k => (a:ℝ)^p*(k:ℝ)^p*g k) =
    ex p n a (fun k => ((n-k:ℕ):ℝ)^p*g (k+1)) := by
  have H := weightBalance p n a hp g
  push_cast at H
  unfold ex
  congr 1
  calc
    _ = ∑ k ∈ range (n+1), (a:ℝ)^p*(k:ℝ)^p*(W p n a k:ℝ)*g k := by
      apply sum_congr rfl;intro k hk;ring
    _ = _ := H
    _ = _ := by apply sum_congr rfl;intro k hk;ring

theorem center_succ (h : ℝ) (k : ℕ) : center h (k+1)=center h k+1/h := by
  simp only [center,Nat.cast_add,Nat.cast_one,add_div];ring

theorem shiftBalance (p n a : ℕ) (hp : 0 < p) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
    (N : (n:ℝ)=((a:ℝ)+1)*h) (g : ℝ → ℝ) :
    ex p n a (fun k => (1+center h k)^p*g (center h k)) =
    ex p n a (fun k => (1-(1/(a:ℝ))*center h k)^p*g (center h k+1/h)) := by
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have Z : ((a:ℝ)*h)^p ≠ 0 := by positivity
  apply mul_left_cancel₀ Z
  rw [← ex_scale, ← ex_scale]
  let F : ℕ → ℝ := fun k => g (center h k)
  calc
    _ = ex p n a (fun k => (a:ℝ)^p*(k:ℝ)^p*F k) := by
      apply ex_congr
      intro k hk
      have E : (a:ℝ)*h*(1+center h k)=(a:ℝ)*k := by unfold center;field_simp <;> ring
      calc _ = ((a:ℝ)*h*(1+center h k))^p*F k := by dsimp [F];simp only [mul_pow];ring
           _ = _ := by rw [E,mul_pow]
    _ = _ := exBalance p n a hp F
    _ = _ := by
      apply ex_congr
      intro k hk
      have E : (a:ℝ)*h*(1-(1/(a:ℝ))*center h k)=((n-k:ℕ):ℝ) := by
        rw [Nat.cast_sub hk,N]
        unfold center;field_simp <;> ring
      dsimp [F];rw [center_succ,← E];simp only [mul_pow];ring


theorem powerStein (p n a : ℕ) (hp : 0 < p) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
    (N : (n:ℝ)=((a:ℝ)+1)*h) (g : ℝ→ℝ) :
    ex p n a (fun k => ((1+center h k)^p-(1-(1/(a:ℝ))*center h k)^p)*g (center h k)) =
    ex p n a (fun k => (1-(1/(a:ℝ))*center h k)^p*(g (center h k+1/h)-g (center h k))) := by
  let x := center h
  let B := fun z : ℝ => (1-(1/(a:ℝ))*z)^p
  calc
    _ = ex p n a (fun k => (1+x k)^p*g (x k)-B (x k)*g (x k)) := by
      apply ex_congr;intro k hk;dsimp [x,B];ring
    _ = _ := ex_sub p n a _ _
    _ = ex p n a (fun k => B (x k)*g (x k+1/h))-ex p n a (fun k => B (x k)*g (x k)) := by
      rw [shiftBalance p n a hp ha h hh N g]
    _ = _ := by rw [← ex_sub];apply ex_congr;intro k hk;dsimp [x,B];ring
end GPBinomialPower
end
section
open Finset
namespace GPBinomialPower
theorem M_denom (p n a : ℕ) : M p n a=(GPWeightedCutoff.denom n a p:ℝ) := by
  unfold M
  exact_mod_cast massDenom p n a
theorem trueRatio (p r a : ℕ) (hp : 0 < p) (h : ℝ) (hh : 0 < h)
    (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h) :
    ex p (r+1) a (fun k => (1+center h k)^p) =
       ((a:ℝ)+1)^p*(GPWeightedCutoff.denom r a p:ℝ)/(GPWeightedCutoff.denom (r+1) a p:ℝ) := by
  have E := powerMoment p r a hp
  have M0 : (∑ k ∈ range (r+2), (k:ℝ)^p*(W p (r+1) a k:ℝ)) =
      ((r+1:ℕ):ℝ)^p*(GPWeightedCutoff.denom r a p:ℝ) := by exact_mod_cast E
  have Q : ∑ k ∈ range (r+2), (W p (r+1) a k:ℝ)*(1+center h k)^p =
      (1/h^p)*(∑ k ∈ range (r+2), (k:ℝ)^p*(W p (r+1) a k:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have I : 1+center h k=(k:ℝ)/h := by unfold center;ring
    rw [I,div_pow];ring
  unfold ex
  rw [M_denom,Q,M0,N,mul_pow]
  field_simp [pow_ne_zero _ hh.ne'] <;> ring
end GPBinomialPower
end
section
namespace GPBinomialPower
end GPBinomialPower
end
section
open Finset
noncomputable section
namespace GPBinomialPower
theorem ex_mono_support (p n a:ℕ) (f g:ℕ→ℝ) (A:0<a) (H:∀j≤n,f j≤g j) :
    ex p n a f≤ex p n a g := by
  apply div_le_div_of_nonneg_right _ (M_pos p n a A).le
  apply sum_le_sum;intro j hj
  exact mul_le_mul_of_nonneg_left (H j (by have :=mem_range.mp hj;omega)) (Nat.cast_nonneg _)
end GPBinomialPower
end
end
section
noncomputable section
namespace GPBinomialPower
def binB (p a:ℕ) (x:ℝ):ℝ := (1-(1/(a:ℝ))*x)^p
def binC (p a:ℕ) (x:ℝ):ℝ := (1+x)^p-binB p a x
theorem trueSupport (n a k:ℕ) (h:ℝ) (H:0<h) (N:(n:ℝ)=((a:ℝ)+1)*h) (K:k≤n) :
    -1≤center h k ∧ center h k≤(a:ℝ) := by
  have B:(k:ℝ)≤n:=by exact_mod_cast K
  unfold center
  constructor
  · linarith only [div_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) H.le]
  · have C:(k:ℝ)/h≤(a:ℝ)+1:=(div_le_iff₀ H).mpr (by linarith only [B,N])
    linarith
end GPBinomialPower
end
end
section
namespace GPBinomialPower
noncomputable def chartT (a:ℕ):ℝ:=2/((a:ℝ)+1)
noncomputable def chartU (a:ℕ) (x:ℝ):ℝ:=FiniteFlux.chart (1/(a:ℝ)) x
theorem registeredChart (p r a k:ℕ) (A:1≤a) (k0:k≤r+1) (h:ℝ) (H:0<h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let x:=center h k;let t:=chartT a;let u:=chartU a x
    let d:=1-(1-t)*u; let q:=(1/h)/(2-t)
    0<t ∧ t≤1 ∧ -1≤u ∧ u≤1 ∧ 0<d ∧ 0<q ∧
    1+x=(1+u)/d ∧ binB p a x=((1-u)/d)^p ∧
    chartU a (x+1/h)=FiniteFlux.flow (1-t) u q ∧ (2-t)/t=(a:ℝ):=by
  dsimp only
  let x:=center h k;let b:ℝ:=1/(a:ℝ);let t:=chartT a;let u:=chartU a x
  have ap':(1:ℝ)≤a:=by exact_mod_cast A
  have ap:(0:ℝ)<a:=by linarith only [ap']
  have bap:(0:ℝ)<(a:ℝ)+1:=by linarith
  have B:0≤b:=by dsimp only [b];positivity
  have E:b≤1:=by dsimp only [b];exact (div_le_iff₀ ap).mpr (by linarith)
  have sup:=trueSupport (r+1) a k h H N k0
  have lo:-1≤x:=sup.1
  have hi:b*x≤1:=by
    have z:=mul_le_mul_of_nonneg_left sup.2 B
    change 1/(a:ℝ)*x≤1;change 1/(a:ℝ)*x≤1/(a:ℝ)*(a:ℝ) at z
    simpa [ap.ne'] using z
  have T:0<t:=by dsimp only [t,chartT];positivity
  have T':t≤1:=by dsimp only [t,chartT];apply (div_le_iff₀ bap).mpr;linarith
  have Q:0<2-t:=by linarith
  have V:1-t=(1-b)/(1+b):=by
    dsimp only [t,chartT,b];field_simp [ap.ne',bap.ne',show 1+(a:ℝ)≠0 by linarith] <;> ring
  obtain ⟨_,UL,UU⟩:=FiniteFlux.chartRange b x B E lo hi
  obtain ⟨dp,P,M,_⟩:=FiniteFlux.chartAverages b x (1-t) u B E lo hi V rfl
  let q:ℝ:=(1/h)/(2-t)
  have qp:0<q:=div_pos (one_div_pos.mpr H) Q
  have F:=(FiniteFlux.flowExact b x (1-t) u q B E lo hi V rfl qp.le).1
  have Z:(1+(1-t))*q=1/h:=by dsimp only [q];rw [show 1+(1-t)=2-t by ring,mul_div_cancel₀ _ Q.ne']
  change 0<t ∧ t≤1 ∧ -1≤u ∧ u≤1 ∧ _ 
  refine ⟨T,T',UL,UU,dp,qp,P.symm,?_,?_,?_⟩
  · change (1-b*x)^p=_;rw [M]
  · change FiniteFlux.chart b (x+1/h)=_;rwa [Z] at F
  · change (2-t)/t=(a:ℝ);apply (div_eq_iff T.ne').mpr
    dsimp only [t,chartT];field_simp [bap.ne'] <;> ring
end GPBinomialPower
end
section
open Finset Set
namespace FluxPoly
open FiniteFlux
noncomputable def seriesP6D3A (u t q s:ℝ):ℝ:=jetsP6I0 u t 0 s+q*jetsP6I1 u t 0 s+q^2*jetsP6I2 u t 0 s+q^3*jetsP6I3 u t 0 s
noncomputable def centerP6D3A (t q:ℝ):ℝ:=q*(evalMat lambdaP6Round0A 0 t/2)+q^2*(evalMat lambdaP6Round1A 0 t/72)+q^3*(evalMat lambdaP6Round2A 0 t/864)
theorem jointTaylorP6D3A (u t q:ℝ) (Q:0<q) (W:0≤(1-t)*(1-(1-t)*u)) (dn:1-(1-t)*u≠0):
    ∃s0∈Icc 0 q,∃s1∈Icc 0 q,∃s2∈Icc 0 q,∃s3∈Icc 0 q,
      let delta:=1-(1-t)*u; let C:=2*u*(6+20*u^2+6*u^4)/delta^6; let B:=(1-u)^6/delta^6
      C*jetsP6I0 u t 0 0-(C*seriesP6D3A u t q 0-B*(seriesP6D3A u t q q-seriesP6D3A u t q 0))=
       centerP6D3A t q+q^4*B*(jetsP6I0 u t 4 s0+jetsP6I1 u t 3 s1+jetsP6I2 u t 2 s2+jetsP6I3 u t 1 s3):=by
  obtain ⟨s0,S0,T0⟩:=actualTaylorP6I0 u t q Q W 3 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T0
  obtain ⟨s1,S1,T1⟩:=actualTaylorP6I1 u t q Q W 2 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T1
  obtain ⟨s2,S2,T2⟩:=actualTaylorP6I2 u t q Q W 1 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T2
  obtain ⟨s3,S3,T3⟩:=actualTaylorP6I3 u t q Q W 0 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T3
  refine ⟨s0,S0,s1,S1,s2,S2,s3,S3,?_⟩
  intro delta C B
  have h0:=trueP6Round0A u t dn
  have e0:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
  have c0:evalMat lambdaP6Round0A u t=evalMat lambdaP6Round0A 0 t:=by simp [lambdaP6Round0A,evalMat,hv]
  dsimp only at h0;rw [e0,c0] at h0
  change C*jetsP6I1 u t 0 0=B*(jetsP6I0 u t 1 0)-evalMat lambdaP6Round0A 0 t/2 at h0
  have h1:=trueP6Round1A u t dn
  have e1:evalMat den0_2 u t=6+20*u^2+6*u^4:=by simp [den0_2,evalMat,hv];ring
  have c1:evalMat lambdaP6Round1A u t=evalMat lambdaP6Round1A 0 t:=by simp [lambdaP6Round1A,evalMat,hv]
  dsimp only at h1;rw [e1,c1] at h1
  change C*jetsP6I2 u t 0 0=B*(jetsP6I0 u t 2 0+jetsP6I1 u t 1 0)-evalMat lambdaP6Round1A 0 t/72 at h1
  have h2:=trueP6Round2A u t dn
  have e2:evalMat den0_3 u t=6+20*u^2+6*u^4:=by simp [den0_3,evalMat,hv];ring
  have c2:evalMat lambdaP6Round2A u t=evalMat lambdaP6Round2A 0 t:=by simp [lambdaP6Round2A,evalMat,hv]
  dsimp only at h2;rw [e2,c2] at h2
  change C*jetsP6I3 u t 0 0=B*(jetsP6I0 u t 3 0+jetsP6I1 u t 2 0+jetsP6I2 u t 1 0)-evalMat lambdaP6Round2A 0 t/864 at h2
  unfold seriesP6D3A centerP6D3A
  linear_combination -q*h0 - q^2*h1 - q^3*h2 + B*T0 + B*q*T1 + B*q^2*T2 + B*q^3*T3
end FluxPoly
end
section
namespace FluxPoly
theorem initialScalar (A B d t u g D s:ℝ) (nz:d≠0) (ts:t≠0) (ds:D≠0) (ss:s≠0)
    (odd:A-B=2*u*D) (first:2*u*t*g=s*(t*A+(2-t)*B-2*d)):
    A/d-1+((2-t)/t)*(B/d-1)=((A-B)/d)*(g/(s*D)):=by
  calc
    _=(t*A+(2-t)*B-2*d)/(t*d):=by field_simp [nz,ts] <;> ring
    _=((2*u*t*g)/s)/(t*d):=by rw [first];field_simp [ss]
    _=_:=by rw [odd];field_simp [nz,ts,ds,ss] <;> ring
theorem initialValue (p s:ℕ) (P:Mat) (u t D:ℝ) (chk:firstTest p s P=true)
    (T:t≠0) (dn:1-(1-t)*u≠0) (DD:D≠0) (ss:0<s)
    (odd:(1+u)^p-(1-u)^p=2*u*D):
    ((1+u)/(1-(1-t)*u))^p-1+((2-t)/t)*(((1-u)/(1-(1-t)*u))^p-1)=
      (((1+u)/(1-(1-t)*u))^p-((1-u)/(1-(1-t)*u))^p)*(evalMat P u t/((s:ℝ)*D)):=by
  simp only [div_pow]
  simpa only [sub_div] using initialScalar _ _ _ _ _ _ _ _ (pow_ne_zero _ dn) T DD (by exact_mod_cast ss.ne') odd (first_honest p s P chk u t)
theorem odd6 (u:ℝ):(1+u)^6-(1-u)^6=2*u*(6+20*u^2+6*u^4):=by ring
theorem den6pos (u:ℝ):0<6+20*u^2+6*u^4:=by positivity
def firstP6A:Mat:=[
  [],
 [30,(-15)],
 [(-40),60,(-20)],
 [60,(-90),60,(-15)],
 [(-24),60,(-60),30,(-6)],
 [6,(-15),20,(-15),6,(-1)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem firstCheckP6A:firstTest 6 1 firstP6A=true:=by decide
end FluxPoly
end
section
namespace GPBinomialPower
open FluxPoly
theorem trueSexticFluxStart (r a k:ℕ) (A:1≤a) (k0:k≤r+1) (h:ℝ) (H:0<h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let x:=center h k;let t:=chartT a;let u:=chartU a x
    (1+x)^6-1+(a:ℝ)*(binB 6 a x-1)=binC 6 a x*(evalMat firstP6A u t/(6+20*u^2+6*u^4)):=by
  intro x t u
  obtain ⟨tp,_,_,_,dp,_,Y,B,_,W⟩:=registeredChart 6 r a k A k0 h H N
  let D:ℝ:=6+20*u^2+6*u^4
  have E:=initialValue 6 1 firstP6A u t D firstCheckP6A tp.ne' dp.ne' (den6pos u).ne' (by decide) (odd6 u)
  change 1+x=(1+u)/(1-(1-t)*u) at Y
  change binB 6 a x=((1-u)/(1-(1-t)*u))^6 at B
  change (2-t)/t=(a:ℝ) at W
  rw [←Y,←B,W] at E
  simpa only [binC,Nat.cast_one,one_mul,D] using E
end GPBinomialPower
end
section
namespace FluxDense
/-- Variable-length coefficient list in homogeneous order, lowest first. -/
noncomputable def heval : List ℤ → ℝ → ℝ → ℝ
 | [],_,_ => 0
 | a::v,x,y => (a:ℝ)*y^v.length+x*heval v x y
def smulH (c:ℤ) (v:List ℤ):List ℤ:=v.map (c*·)
def plusH (v w:List ℤ):List ℤ:=List.zipWith (·+·) v w
def timesLin (a b:ℤ) (v:List ℤ):List ℤ:=
 plusH (smulH a v++[0]) (0::smulH b v)
theorem heval_plus (v w:List ℤ) (L:v.length=w.length) (x y:ℝ) :
    heval (plusH v w) x y=heval v x y+heval w x y:=by
  induction v generalizing w with
  | nil=>cases w <;> simp_all [heval,plusH]
  | cons a v ih=>
    cases w with
    | nil=>simp at L
    | cons b w=>
      have l:v.length=w.length:=by simpa using L
      simp only [plusH,List.zipWith_cons_cons,heval,Int.cast_add,List.length_zipWith,l,min_self]
      rw [show heval (List.zipWith (·+·) v w) x y=heval v x y+heval w x y from ih w l]
      ring
theorem heval_smul (v:List ℤ) (c:ℤ) (x y:ℝ):
    heval (smulH c v) x y=(c:ℝ)*heval v x y:=by
  induction v with
  | nil=>simp [smulH,heval]
  | cons a v ih=>
    simp only [smulH,List.map_cons,heval,List.length_map,Int.cast_mul]
    change _+x*heval (smulH c v) x y=_
    rw [ih];ring
theorem heval_shift (v:List ℤ) (x y:ℝ):
    heval (v++[0]) x y=y*heval v x y:=by
  induction v with
  | nil=>simp [heval]
  | cons a v ih=>simp only [List.cons_append,heval,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,pow_succ,ih];ring
theorem len_timesLin (a b:ℤ) (v:List ℤ) :
    (timesLin a b v).length=v.length+1:=by simp [timesLin,plusH,smulH]
theorem heval_timesLin (a b:ℤ) (v:List ℤ) (x y:ℝ) :
    heval (timesLin a b v) x y=((a:ℝ)*y+(b:ℝ)*x)*heval v x y:=by
  unfold timesLin
  rw [heval_plus _ _ (by simp [smulH]),heval_shift,heval_smul]
  simp only [heval,Int.cast_zero,zero_mul,zero_add,heval_smul]
  ring
end FluxDense
end
section
namespace FluxDense
/-- Each new Horner coefficient involves only a linear multiply and a scalar add.
The denominator vector is carried forward, not re-expanded by choose. -/
def project (A B C D:ℤ) : List ℤ → List ℤ × List ℤ
 | []=>([],[])
 | [v]=>([v],[1])
 | v::w::ws=>
   let p:=project A B C D (w::ws)
   let den:=timesLin C D p.2
   (plusH (smulH v den) (timesLin A B p.1),den)
noncomputable def value : List ℤ → ℝ → ℝ
 | [],_=>0
 | v::ws,x=>(v:ℝ)+x*value ws x
theorem projectLens (A B C D:ℤ) (v:List ℤ) :
    (project A B C D v).1.length=v.length ∧ (project A B C D v).2.length=v.length:=by
  induction v with
  | nil=>simp [project]
  | cons a t ih=>
    cases t with
    | nil=>simp [project]
    | cons b s=>
      change (plusH (smulH a (timesLin C D (project A B C D (b::s)).2)) (timesLin A B (project A B C D (b::s)).1)).length=_ ∧ _
      change _ ∧ (timesLin C D (project A B C D (b::s)).2).length=_
      simp only [plusH,List.length_zipWith,smulH,List.length_map,len_timesLin,ih.1,ih.2,min_self,List.length_cons]
      simp
theorem projectValue (A B C D:ℤ) (v:List ℤ) (x y:ℝ)
    (den:(C:ℝ)*y+(D:ℝ)*x≠0) (non:v≠[]) :
    let M:=project A B C D v
    heval M.2 x y=((C:ℝ)*y+(D:ℝ)*x)^(v.length-1) ∧
    heval M.1 x y=heval M.2 x y*value v (((A:ℝ)*y+(B:ℝ)*x)/((C:ℝ)*y+(D:ℝ)*x)):=by
  induction v with
  | nil=>contradiction
  | cons a t ih=>
    cases t with
    | nil=>simp [project,heval,value]
    | cons b s=>
      have hs:=ih (by simp)
      have L:=projectLens A B C D (b::s)
      dsimp only [project] at *
      change heval (timesLin C D (project A B C D (b::s)).2) x y=_ ∧
        heval (plusH (smulH a (timesLin C D (project A B C D (b::s)).2)) (timesLin A B (project A B C D (b::s)).1)) x y=_
      rw [heval_plus _ _ (by simp [smulH,len_timesLin,L.1,L.2]),heval_timesLin,heval_smul,heval_timesLin,heval_timesLin]
      constructor
      · rw [hs.1];simp only [List.length_cons,Nat.add_sub_cancel,pow_succ];ring
      · rw [hs.2];change _=(_ * _)*((a:ℝ)+ _*_)
        field_simp [den] <;> ring
end FluxDense
end
section
open Finset
noncomputable section
namespace FiniteFlux
/- Homogeneous interval weights, also valid at either closed endpoint. -/
/- Integer coefficient bounds give a uniform bound on the quotient of the
two real polynomials on one entire rectangle, even on its boundary. -/
end FiniteFlux
end
end
section
open Finset
namespace FiniteFlux
/-- Fixed data for a polynomial jet of one of the powered binomial laws.
Numerator coefficients are integers over one common positive denominator. -/
structure FluxSheet where
  nu:ℕ
  nt:ℕ
  order:ℕ
  tnum:ℕ
  tden:ℕ
  scale:ℕ
  lo:ℤ
  hi:ℤ
  num:List (ℕ×ℕ×ℤ)
  denPoly:Array ℤ
deriving Inhabited
end FiniteFlux
end
section
namespace FiniteFlux
/- Order-three correction, first quintic residual jet. All b∈[0,1/11] and the entire
forward support in u share one coefficient sheet. -/
end FiniteFlux
end
section
namespace FluxDense
open FiniteFlux
def powLin (a b:ℤ):ℕ→List ℤ
 | 0=>[1]
 | n+1=>timesLin a b (powLin a b n)
def repLin (a b:ℤ):ℕ→List ℤ→List ℤ
 | 0,v=>v
 | n+1,v=>timesLin a b (repLin a b n v)
def rawUDen (C:FluxSheet):List ℤ:=
 (project (-1000) 1001 1000 1000 ((List.range (C.nu+1)).map fun i=>C.denPoly[i]?.getD 0)).1
def rawTDen (C:FluxSheet):List ℤ:=
 repLin C.tden C.tden (C.nt-(C.order+1)) (powLin (2*C.tden:ℤ) (2*C.tden-C.tnum:ℤ) (C.order+1))
/- First full 273-coefficient, whole-rectangle quintic jet on the factored path.
No native evaluation, supplied numeral oracle, or unchecked axiom. -/
end FluxDense
end
section
namespace FluxDense
open FiniteFlux
/-- Each row contains literal coefficients of one power of u, increasing in t.
A cheap dimensional check prevents any zip from discarding a coefficient. -/
def fromRows (C:FluxSheet) (R:List (List ℤ)):List (List ℤ):=
 let cols:=(R.map fun v=>(project 0 (C.tnum:ℤ) (C.tden:ℤ) (C.tden:ℤ) v).1.toArray)
 (List.range (C.nt+1)).map fun j=>
   (project (-1000) 1001 1000 1000 (cols.map (fun v=>v[j]!))).1
def checkRows (C:FluxSheet) (R:List (List ℤ)):Bool:=
 let N:=fromRows C R
 let U:=rawUDen C
 let T:=rawTDen C
 (R.length==C.nu+1) && R.all (fun r=>r.length==C.nt+1) &&
 (N.length==C.nt+1) && N.all (fun c=>c.length==C.nu+1) &&
 (T.length==C.nt+1) && (U.length==C.nu+1) &&
 (N.zip T).all fun jt=>
   (jt.1.zip U).all fun x=>
      let v:ℤ:=C.scale*x.2*jt.2
      decide (0<v ∧ C.lo*v ≤ 1000*x.1 ∧ 1000*x.1 ≤ C.hi*v)
theorem checkRows_dim (C:FluxSheet) (R:List (List ℤ)) (K:checkRows C R=true):
    R.length=C.nu+1 ∧ (fromRows C R).length=C.nt+1 ∧ (rawTDen C).length=C.nt+1 ∧ (rawUDen C).length=C.nu+1:=by
  simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at K
  tauto
end FluxDense
end
section
namespace FluxDense
/-- Evaluate arbitrary coefficient data with the nonnegative homogeneous
monomials. Both layers of a rectangular binomial jet use the very same rule. -/
noncomputable def hsum {α:Type} (f:α→ℝ) : List α → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | a::v,x,y=> f a*y^v.length+x*hsum f v x y
theorem hsum_mono {α β:Type} (f:α→ℝ) (g:β→ℝ) (v:List α) (w:List β)
    (L:v.length=w.length) (H:∀z∈v.zip w,f z.1 ≤ g z.2)
    (x y:ℝ) (X:0≤x) (Y:0≤y):hsum f v x y ≤ hsum g w x y:=by
  induction v generalizing w with
  | nil=>cases w <;> simp_all [hsum]
  | cons a v ih=>
    cases w with
    | nil=>simp at L
    | cons b w=>
      have t:v.length=w.length:=by simpa using L
      have u:f a≤g b:=H (a,b) (by simp)
      have V:=ih w t (by intro z hz;exact H z (by simp [hz]))
      simp only [hsum,t]
      exact add_le_add (mul_le_mul_of_nonneg_right u (pow_nonneg Y _))
        (mul_le_mul_of_nonneg_left V X)
theorem hsum_smul {α:Type} (c:ℝ) (f:α→ℝ) (v:List α) (x y:ℝ):
    hsum (fun a=>c*f a) v x y=c*hsum f v x y:=by
  induction v with
  | nil=>simp [hsum]
  | cons a v ih=>simp only [hsum,ih];ring
theorem hsum_int (v:List ℤ) (x y:ℝ):
    hsum (fun a:ℤ=>(a:ℝ)) v x y=heval v x y:=by
  induction v with
  | nil=>rfl
  | cons a v ih=>simp [hsum,heval,ih]
/- A direct order theorem for two arbitrary, same-shaped integral matrices.
No polynomial manipulation or evaluation at sample points is assumed. -/
end FluxDense
end
section
namespace FluxDense
theorem hsum_map {α β:Type} (f:β→ℝ) (g:α→β) (v:List α) (x y:ℝ):
    hsum f (v.map g) x y=hsum (fun a=>f (g a)) v x y:=by
  induction v with
  | nil=>rfl
  | cons a v ih=>simp only [List.map_cons,hsum,List.length_map,ih]
theorem hsum_plus {α:Type} (f g:α→ℝ) (v:List α) (x y:ℝ):
    hsum (fun a=>f a+g a) v x y=hsum f v x y+hsum g v x y:=by
  induction v with
  | nil=>simp [hsum]
  | cons a v ih=>simp only [hsum,ih];ring
theorem hsum_zero {α:Type} (v:List α) (x y:ℝ):
    hsum (fun _=>0) v x y=0:=by
  induction v with
  | nil=>rfl
  | cons a v ih=>simp [hsum,ih]
theorem gather_row (v:List ℤ):((List.range v.length).map (fun i=>v[i]!))=v:=by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [getElem!_pos,hj]
theorem hsum_gather (v:List ℤ) (x y:ℝ):
    hsum (fun i:ℕ=>((v[i]!:ℤ):ℝ)) (List.range v.length) x y=heval v x y:=by
  calc
    _ = hsum (fun a:ℤ=>(a:ℝ)) ((List.range v.length).map (fun i=>v[i]!)) x y := (hsum_map _ _ _ _ _).symm
    _ = _ := by rw [gather_row,hsum_int]
/-- Homogeneous evaluation commutes with transposing an arbitrary rectangular
matrix. Handles closed endpoints, zero entries and empty matrices. -/
theorem hsum_transpose (R:List (List ℤ)) (n:ℕ) (H:∀v∈R,v.length=n) (x y s t:ℝ):
    hsum (fun j:ℕ=>heval (R.map (fun v:List ℤ=>v[j]!)) x y) (List.range n) s t=
      hsum (fun v=>heval v s t) R x y:=by
  induction R with
  | nil=>simpa [heval,hsum] using hsum_zero (List.range n) s t
  | cons r R ih=>
    have len:r.length=n:=H r (by simp)
    have hR:∀v∈R,v.length=n:=by intro v hv;exact H v (by simp [hv])
    have e:(fun j:ℕ=>heval ((r::R).map (fun v:List ℤ=>v[j]!)) x y)=
        (fun j:ℕ=>y^R.length*((r[j]!:ℤ):ℝ)+x*heval (R.map (fun v:List ℤ=>v[j]!)) x y):=by
      funext j;simp [heval,mul_comm]
    rw [e,hsum_plus,hsum_smul,hsum_smul,ih hR,←len,hsum_gather]
    simp only [hsum];ring
end FluxDense
end
section
namespace FluxDense
theorem rectangle_coords (u t d n:ℝ) (U:-1≤u) (U':u≤1001/1000) (T:0≤t)
    (D:0<d) (N:0<n) (top:d*t≤n):
    let x:=1000*(1+u);let y:=1001-1000*u;let v:=d*t;let w:=n-d*t
    0≤x ∧ 0≤y ∧ 0≤v ∧ 0≤w ∧
      0<1000*y+1000*x ∧ 0<d*w+d*v ∧
      ((-1000)*y+1001*x)/(1000*y+1000*x)=u ∧ n*v/(d*w+d*v)=t:=by
  dsimp only
  have P:1000*(1001-1000*u)+1000*(1000*(1+u))=(2001000:ℝ):=by ring
  have Q:d*(n-d*t)+d*(d*t)=d*n:=by ring
  have pos:0<d*n:=mul_pos D N
  refine ⟨by linarith,by linarith,mul_nonneg D.le T,sub_nonneg.mpr top,by linarith,by linarith,?_,?_⟩
  · rw [P];apply (div_eq_iff (by norm_num : (2001000:ℝ)≠0)).mpr;ring
  · rw [Q];apply (div_eq_iff pos.ne').mpr;ring
theorem projectNumer (A B C D:ℤ) (r:List ℤ) (n:ℕ) (len:r.length=n+1) (x y:ℝ)
    (den:(C:ℝ)*y+(D:ℝ)*x≠0):
    heval (project A B C D r).1 x y=
    ((C:ℝ)*y+(D:ℝ)*x)^n*value r (((A:ℝ)*y+(B:ℝ)*x)/((C:ℝ)*y+(D:ℝ)*x)):=by
  have non:r≠[]:=by intro h;rw [h] at len;simp at len
  obtain ⟨de,nu⟩:=projectValue A B C D r x y den non
  rw [nu,de,len,Nat.add_sub_cancel]
theorem hsum_one {α:Type} (f:α→ℝ) (v:List α) (x:ℝ):
    hsum f v x 1=FluxPoly.hv f v x:=by
  induction v with
  | nil=>rfl
  | cons a r ih=>simp [hsum,FluxPoly.hv,ih]
theorem heval_one (v:List ℤ) (u:ℝ):heval v u 1=value v u:=by
  induction v with
  | nil=>rfl
  | cons a r ih=>simp [heval,value,ih]
theorem column_to_row (n:ℕ) (P:List (List ℤ)) (H:∀r∈P,r.length=n) (u v w:ℝ):
    hsum (fun j=>value (P.map (fun r=>r[j]!)) u) (List.range n) v w=
      FluxPoly.hv (fun r=>heval r v w) P u:=by
  simp_rw [←heval_one]
  rw [hsum_transpose _ _ H,hsum_one]
open FiniteFlux
theorem hsum_on {α:Type} (v:List α) (f g:α→ℝ) (H:∀i∈v,f i=g i) (x y:ℝ):
    hsum f v x y=hsum g v x y:=by
  induction v with
  | nil=>rfl
  | cons a r ih=>
    rw [hsum,hsum,H a (by simp),ih (by intro i h;exact H i (by simp [h]))]
theorem value_hv (r:List ℤ) (x:ℝ):value r x=FluxPoly.hv (fun j:ℤ=>(j:ℝ)) r x:=by
  induction r with
  | nil=>rfl
  | cons a r ih=>simp only [value,FluxPoly.hv,ih]
/-- Exact tensor-projective pullback on both polynomial axes. The dimensions
prevent truncating a coefficient, even if an endpoint homogeneous weight is zero. -/
theorem fromRows_eval (C:FluxSheet) (R:List (List ℤ)) (N:R.length=C.nu+1) (M:∀r∈R,r.length=C.nt+1)
    (x y v w:ℝ) (U:(1000:ℝ)*y+1000*x≠0) (T:(C.tden:ℝ)*w+(C.tden:ℝ)*v≠0):
    let u:=((-1000:ℝ)*y+1001*x)/(1000*y+1000*x)
    let t:=(C.tnum:ℝ)*v/((C.tden:ℝ)*w+(C.tden:ℝ)*v)
    hsum (fun col=>heval col x y) (fromRows C R) v w=
      ((1000:ℝ)*y+1000*x)^C.nu*((C.tden:ℝ)*w+(C.tden:ℝ)*v)^C.nt*FluxPoly.evalMat R u t:=by
  intro u t
  let du:ℝ:=1000*y+1000*x
  let dt:ℝ:=(C.tden:ℝ)*w+(C.tden:ℝ)*v
  let row:List ℤ→List ℤ:=fun r=>(project 0 (C.tnum:ℤ) (C.tden:ℤ) (C.tden:ℤ) r).1
  let P:=R.map row
  have pn:P.length=C.nu+1:=by simpa [P] using N
  have pd:∀r∈P,r.length=C.nt+1:=by
    intro r h
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h
    exact (projectLens _ _ _ _ z).1.trans (M z hz)
  have arr (j:ℕ) (J:j<C.nt+1):
      P.map (fun r=>r.toArray[j]!)=P.map (fun r=>r[j]!) := by
    apply List.map_congr_left
    intro r hr
    have L:j<r.length:=by rwa [pd r hr]
    have A:j<r.toArray.size:=by simpa
    simp [getElem!_pos,L,A]
  have en (j:ℕ) (J:j<C.nt+1):
    heval (project (-1000) 1001 1000 1000 (P.map (fun r=>r.toArray[j]!))).1 x y=
      du^C.nu*value (P.map (fun r=>r[j]!)) u:=by
    rw [arr j J]
    have E:=projectNumer (-1000) 1001 1000 1000 (P.map (fun r=>r[j]!)) C.nu (by simpa using pn) x y (by simpa using U)
    simpa only [Int.cast_ofNat,Int.cast_neg] using E
  have passes (r:List ℤ) (H:r∈R):heval (row r) v w=dt^C.nt*value r t:=by
    have E:=projectNumer 0 (C.tnum:ℤ) (C.tden:ℤ) (C.tden:ℤ) r C.nt (M r H) v w (by simpa using T)
    simpa only [Int.cast_zero,Int.cast_natCast,zero_mul,zero_add] using E
  change hsum (fun col=>heval col x y)
      ((List.range (C.nt+1)).map (fun j=>(project (-1000) 1001 1000 1000
        ((R.map (fun r=>(row r).toArray)).map (fun z=>z[j]!))).1)) v w=_
  rw [hsum_map]
  simp only [List.map_map,Function.comp_def]
  have gr (j:ℕ):R.map (fun r=>(row r).toArray[j]!)=P.map (fun r=>r.toArray[j]!):=by simp [P,List.map_map,Function.comp_def]
  simp_rw [gr]
  rw [hsum_on _ _ _ (by intro j hj; exact en j (List.mem_range.mp hj)),hsum_smul,column_to_row _ _ pd]
  rw [←hsum_one,show P=R.map row by rfl,hsum_map]
  rw [hsum_on _ _ _ passes,hsum_smul,hsum_one]
  simp_rw [value_hv]
  change du^C.nu*(dt^C.nt*FluxPoly.evalMat R u t)=du^C.nu*dt^C.nt*FluxPoly.evalMat R u t
  ring
end FluxDense
end
section
namespace FluxDense
theorem zipFlip {α β:Type} (v:List α) (w:List β) (z:β×α)
    (H:z∈w.zip v):z.swap∈v.zip w:=by
  induction v generalizing w with
  | nil=>simp at H
  | cons a v ih=>
    cases w with
    | nil=>simp at H
    | cons b w=>
      simp only [List.zip_cons_cons,List.mem_cons] at H ⊢
      rcases H with E|M
      · subst z;exact Or.inl rfl
      · exact Or.inr (ih w M)
theorem checkRows_extract (C:FiniteFlux.FluxSheet) (R:List (List ℤ)) (K:checkRows C R=true):
    (fromRows C R).length=(rawTDen C).length ∧
    (∀j∈(fromRows C R).zip (rawTDen C), j.1.length=(rawUDen C).length ∧
      ∀x∈j.1.zip (rawUDen C),
        0<(C.scale:ℤ)*x.2*j.2 ∧ C.lo*((C.scale:ℤ)*x.2*j.2)≤1000*x.1 ∧
          1000*x.1≤C.hi*((C.scale:ℤ)*x.2*j.2)):=by
  have K':=K
  simp only [checkRows,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at K'
  obtain ⟨_,N,T,U⟩:=checkRows_dim C R K
  constructor
  · exact N.trans T.symm
  · intro j J
    have JM:j.1∈fromRows C R:=List.of_mem_zip J |>.1
    have q:∀ col∈fromRows C R,col.length=C.nu+1:=by tauto
    constructor
    · exact (q _ JM).trans U.symm
    · intro x X
      have all:∀j∈(fromRows C R).zip (rawTDen C),∀x∈j.1.zip (rawUDen C),
        0<(C.scale:ℤ)*x.2*j.2 ∧ C.lo*((C.scale:ℤ)*x.2*j.2)≤1000*x.1 ∧
        1000*x.1≤C.hi*((C.scale:ℤ)*x.2*j.2):=K'.2
      exact all j J x X
theorem col_order (v w:List ℤ) (A B C:ℤ) (L:v.length=w.length)
    (H:∀z∈v.zip w,A*z.2≤B*z.1 ∧ B*z.1≤C*z.2) (x y:ℝ) (X:0≤x) (Y:0≤y):
    (A:ℝ)*heval w x y≤(B:ℝ)*heval v x y ∧
      (B:ℝ)*heval v x y≤(C:ℝ)*heval w x y:=by
  rw [←hsum_int,←hsum_int,←hsum_smul,←hsum_smul,←hsum_smul]
  constructor
  · apply hsum_mono _ _ _ _ L.symm _ _ _ X Y
    intro z Z
    have K:=(H z.swap (zipFlip v w z Z)).1
    exact_mod_cast K
  · apply hsum_mono _ _ _ _ L _ _ _ X Y
    intro z Z;exact_mod_cast (H z Z).2
/-- Each row test bounds the exact rectangular Bernstein form on both closed
simplices, not merely at rational parameters or a common Taylor witness. -/
theorem signedRectangle (C:FiniteFlux.FluxSheet) (R:List (List ℤ))
    (ok:checkRows C R=true) (x y v w:ℝ) (X:0≤x) (Y:0≤y) (V:0≤v) (W:0≤w):
    (C.lo:ℝ)*C.scale*heval (rawUDen C) x y*heval (rawTDen C) v w ≤
      1000*hsum (fun col=>heval col x y) (fromRows C R) v w ∧
    1000*hsum (fun col=>heval col x y) (fromRows C R) v w ≤
      (C.hi:ℝ)*C.scale*heval (rawUDen C) x y*heval (rawTDen C) v w:=by
  obtain ⟨len,co⟩:=checkRows_extract C R ok
  have K (z:List ℤ×ℤ) (Z:z∈(fromRows C R).zip (rawTDen C)):
      (C.lo:ℝ)*C.scale*heval (rawUDen C) x y*(z.2:ℝ)≤1000*heval z.1 x y ∧
      1000*heval z.1 x y≤(C.hi:ℝ)*C.scale*heval (rawUDen C) x y*(z.2:ℝ):=by
    obtain ⟨l,H⟩:=co z Z
    let a:ℤ:=C.lo*C.scale*z.2
    let b:ℤ:=C.hi*C.scale*z.2
    have H':∀u∈z.1.zip (rawUDen C),a*u.2≤1000*u.1 ∧ 1000*u.1≤b*u.2:=by
      intro u h;obtain ⟨_,L,U⟩:=H u h;dsimp only [a,b]
      constructor <;> first | linear_combination L | linear_combination U
    obtain ⟨low,high⟩:=col_order _ _ a 1000 b l H' x y X Y
    dsimp [a,b] at low high;push_cast at low high
    constructor <;> first | linear_combination low | linear_combination high
  let vL:=(C.lo:ℝ)*C.scale*heval (rawUDen C) x y
  let vH:=(C.hi:ℝ)*C.scale*heval (rawUDen C) x y
  have E (c:ℝ):c*heval (rawTDen C) v w=
      hsum (fun j:ℤ=>c*(j:ℝ)) (rawTDen C) v w:=by
    rw [hsum_smul,hsum_int]
  have F:1000*hsum (fun col=>heval col x y) (fromRows C R) v w=
      hsum (fun col=>1000*heval col x y) (fromRows C R) v w:=(hsum_smul _ _ _ _ _).symm
  change vL*heval (rawTDen C) v w≤_ ∧ _≤vH*heval (rawTDen C) v w
  rw [E vL,E vH,F]
  constructor
  · apply hsum_mono _ _ _ _ len.symm _ _ _ V W
    intro z Z;exact (K z.swap (zipFlip _ _ z Z)).1
  · apply hsum_mono _ _ _ _ len _ _ _ V W
    intro z Z;exact (K z Z).2
end FluxDense
end
section
namespace FluxDense
/-- Removing the two common positive Bernstein multipliers is valid for
signed lower bounds as well as positive upper ones. -/
theorem remove_projective_factors (l h s U D A B V:ℝ)
    (ps:0<s) (pu:0<U) (pd:0<D) (pa:0<A) (pb:0<B)
    (L:l*s*(A*U)*(B*D)≤1000*(A*B*V)) (H:1000*(A*B*V)≤h*s*(A*U)*(B*D)):
    l/1000≤V/(s*U*D) ∧ V/(s*U*D)≤h/1000:=by
  have P:0<s*U*D:=mul_pos (mul_pos ps pu) pd
  have M:0<A*B:=mul_pos pa pb
  constructor
  · apply (div_le_div_iff₀ (by norm_num) P).mpr
    apply (mul_le_mul_iff_right₀ M).mp
    linear_combination L
  · apply (div_le_div_iff₀ P (by norm_num)).mpr
    apply (mul_le_mul_iff_right₀ M).mp
    linear_combination H
end FluxDense
end
section
namespace FluxDense
open FiniteFlux
def paddedDen (C:FluxSheet):List ℤ:=(List.range (C.nu+1)).map fun i=>C.denPoly[i]?.getD 0
theorem heval_powLin (a b:ℤ) (n:ℕ) (x y:ℝ):
    heval (powLin a b n) x y=((a:ℝ)*y+(b:ℝ)*x)^n:=by
  induction n with
  | zero=>simp [powLin,heval]
  | succ n ih=>rw [powLin,heval_timesLin,ih,pow_succ];ring
theorem heval_repLin (a b:ℤ) (n:ℕ) (r:List ℤ) (x y:ℝ):
    heval (repLin a b n r) x y=((a:ℝ)*y+(b:ℝ)*x)^n*heval r x y:=by
  induction n with
  | zero=>simp [repLin]
  | succ n ih=>rw [repLin,heval_timesLin,ih,pow_succ];ring
theorem rawU_value (C:FluxSheet) (x y:ℝ) (nz:(1000:ℝ)*y+1000*x≠0):
    heval (rawUDen C) x y=((1000:ℝ)*y+1000*x)^C.nu *
      value (paddedDen C) (((-1000:ℝ)*y+1001*x)/(1000*y+1000*x)):=by
  have E:=projectNumer (-1000) 1001 1000 1000 (paddedDen C) C.nu (by simp [paddedDen]) x y (by simpa using nz)
  simpa only [rawUDen,paddedDen,Int.cast_neg,Int.cast_ofNat] using E
theorem rawT_value (C:FluxSheet) (v w:ℝ) (O:C.order+1≤C.nt)
    (nz:(C.tden:ℝ)*w+(C.tden:ℝ)*v≠0):
    let dt:=(C.tden:ℝ)*w+(C.tden:ℝ)*v
    let t:=(C.tnum:ℝ)*v/dt
    heval (rawTDen C) v w=dt^C.nt*(2-t)^(C.order+1):=by
  intro dt t
  have E:2*(C.tden:ℝ)*w+(2*(C.tden:ℝ)-(C.tnum:ℝ))*v=dt*(2-t):=by
    dsimp only [t];field_simp [show dt≠0 from nz];dsimp only [dt];ring
  rw [rawTDen,heval_repLin,heval_powLin]
  push_cast
  change dt^(C.nt-(C.order+1))*(2*(C.tden:ℝ)*w+(2*(C.tden:ℝ)-(C.tnum:ℝ))*v)^(C.order+1)=_
  rw [E,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel O]
/-- The authentic full rectangular test bounds the rational value itself,
including signed lower estimates and every boundary coordinate. -/
theorem signedJetValue (C:FluxSheet) (R:List (List ℤ)) (ok:checkRows C R=true)
    (O:C.order+1≤C.nt) (ps:0<C.scale) (pd:0<C.tden) (pn:0<C.tnum)
    (u t:ℝ) (U:-1≤u) (U':u≤1001/1000) (T:0≤t) (top:(C.tden:ℝ)*t≤C.tnum)
    (pu:0<value (paddedDen C) u) (pt:t<2):
    let val:=FluxPoly.evalMat R u t/((C.scale:ℝ)*value (paddedDen C) u*(2-t)^(C.order+1))
    (C.lo:ℝ)/1000≤val ∧ val≤(C.hi:ℝ)/1000:=by
  let x:ℝ:=1000*(1+u);let y:ℝ:=1001-1000*u
  let v:ℝ:=(C.tden:ℝ)*t;let w:ℝ:=(C.tnum:ℝ)-(C.tden:ℝ)*t
  obtain ⟨X,Y,V,W,DU,DT,EU,ET⟩:=rectangle_coords u t C.tden C.tnum U U' T
    (by exact_mod_cast pd) (by exact_mod_cast pn) top
  have RN:=signedRectangle C R ok x y v w X Y V W
  have dim:=checkRows_dim C R ok
  have good:∀r∈R,r.length=C.nt+1:=by
    have H:=ok;simp only [checkRows,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at H;tauto
  have num:=fromRows_eval C R dim.1 good x y v w DU.ne' DT.ne'
  dsimp only at num
  change ((-1000:ℝ)*y+1001*x)/(1000*y+1000*x)=u at EU
  change (C.tnum:ℝ)*v/((C.tden:ℝ)*w+(C.tden:ℝ)*v)=t at ET
  have ud:=rawU_value C x y DU.ne'
  have td:=rawT_value C v w O DT.ne'
  dsimp only at td
  rw [EU,ET] at num
  rw [EU] at ud
  rw [ET] at td
  rw [ud,td,num] at RN
  exact remove_projective_factors _ _ _ _ _ _ _ _ (by exact_mod_cast ps) pu
    (pow_pos (sub_pos.mpr pt) _) (pow_pos DU _) (pow_pos DT _) RN.1 RN.2
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
theorem value_const_rows (v:List ℤ) (u t:ℝ):
    value v u=evalMat (v.map (fun x=>[x])) u t:=by
  induction v with
  | nil=>rfl
  | cons a r ih=>
    change (a:ℝ)+u*value r u=((a:ℝ)+t*0)+u*evalMat (r.map (fun x=>[x])) u t
    rw [ih,mul_zero,add_zero]
/-- A signed rectangle applies to the actual normalized rational derivative,
not only the padded certificate matrix. The equality tests permit trailing zeros. -/
theorem actualSheet (C:FluxSheet) (R J E:Mat) (e:ℕ)
    (ok:checkRows C R=true) (row:matSame R J=true)
    (pad:rowSame (paddedDen C) C.denPoly.toList=true)
    (den:matSame (C.denPoly.toList.map (fun x=>[x])) (powerM E e)=true)
    (O:C.order+1≤C.nt) (ps:0<C.scale) (pd:0<C.tden) (pn:0<C.tnum)
    (u t:ℝ) (U:-1≤u) (U':u≤1001/1000) (T:0≤t) (top:(C.tden:ℝ)*t≤C.tnum)
    (ep:0<evalMat E u t) (T':t<2):
    let r:=evalMat J u t/(evalMat E u t)^e/(C.scale:ℝ)/(2-t)^(C.order+1)
    (C.lo:ℝ)/1000≤r ∧ r≤(C.hi:ℝ)/1000:=by
  intro r
  have E1:value (paddedDen C) u=value C.denPoly.toList u:=by
    simp only [value_hv]
    exact rowSame_e _ _ pad u
  have E2:value (paddedDen C) u=(evalMat E u t)^e:=by
    rw [E1,value_const_rows _ u t,matSame_e _ _ den,powerM_e]
  have E3:evalMat R u t=evalMat J u t:=matSame_e _ _ row u t
  have B:=signedJetValue C R ok O ps pd pn u t U U' T top (by rw [E2];positivity) T'
  dsimp only at B
  rw [E2,E3] at B
  have eq:evalMat J u t/((C.scale:ℝ)*(evalMat E u t)^e*(2-t)^(C.order+1))=r:=by
    dsimp only [r];rw [div_div,div_div];ring
  rwa [eq] at B
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row3_0 : List (List ℤ) := jet0_4.map fun row=>row++List.replicate (14-row.length) (0:ℤ)
def box3_0 : FluxSheet := {
  nu:=25, nt:=13, order:=3, tnum:=1, tden:=6, scale:=1,
  lo:=(-6872), hi:=12012, num:=[], denPoly:=#[7776,0,129600,0,902880,0,3398400,0,7469760,0,9737600,0,7469760,0,3398400,0,902880,0,129600,0,7776] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux
/-- Proof-level splitting only: exact same lists and predicates as checkRows,
without any new numerical assumptions or altered whole-rectangle bounds. -/
def shapeR (C:FluxSheet)(R:List (List ℤ)):Bool:=
 (R.length==C.nu+1) && R.all (fun r=>r.length==C.nt+1) &&
 ((fromRows C R).length==C.nt+1)
def shapeD (C:FluxSheet):Bool:=
 ((rawTDen C).length==C.nt+1) && ((rawUDen C).length==C.nu+1)
def pairsR (C:FluxSheet)(R:List (List ℤ)):= (fromRows C R).zip (rawTDen C)
def colOK (C:FluxSheet)(jt:List ℤ × ℤ):Bool:=
 (jt.1.zip (rawUDen C)).all fun x=>
  let v:ℤ:=C.scale*x.2*jt.2
  decide (0<v ∧ C.lo*v ≤ 1000*x.1 ∧ 1000*x.1 ≤ C.hi*v)

theorem countOfShape {C:FluxSheet}{R:List (List ℤ)}(h:shapeR C R=true):R.length=C.nu+1:=by
 simp only [shapeR,Bool.and_eq_true,beq_iff_eq] at h;exact h.1.1
theorem pairs14 (p:ℕ→Bool) (h0:(p 0 && p 1)=true) (h2:(p 2 && p 3)=true) (h4:(p 4 && p 5)=true) (h6:(p 6 && p 7)=true) (h8:(p 8 && p 9)=true) (h10:(p 10 && p 11)=true) (h12:(p 12 && p 13)=true) : (List.range 14).all p=true:=by
 change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13]:List ℕ).all p=true
 simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
 simp only [Bool.and_eq_true] at h0 h2 h4 h6 h8 h10 h12
 tauto
theorem pairs20 (p:ℕ→Bool) (h0:(p 0 && p 1)=true) (h2:(p 2 && p 3)=true) (h4:(p 4 && p 5)=true) (h6:(p 6 && p 7)=true) (h8:(p 8 && p 9)=true) (h10:(p 10 && p 11)=true) (h12:(p 12 && p 13)=true) (h14:(p 14 && p 15)=true) (h16:(p 16 && p 17)=true) (h18:(p 18 && p 19)=true) : (List.range 20).all p=true:=by
 change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]:List ℕ).all p=true
 simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
 simp only [Bool.and_eq_true] at h0 h2 h4 h6 h8 h10 h12 h14 h16 h18
 tauto
theorem allTransformedDims (C:FluxSheet)(R:List (List ℤ))(len:R.length=C.nu+1):
    (fromRows C R).all (fun c=>c.length==C.nu+1)=true:=by
  rw [List.all_eq_true]
  intro v hv
  simp only [fromRows,List.mem_map] at hv
  obtain ⟨j,_,rfl⟩:=hv
  apply beq_iff_eq.mpr
  rw [(projectLens _ _ _ _ _).1]
  simp [len]

theorem checkRowsAssembled (C:FluxSheet)(R:List (List ℤ))
    (hR:shapeR C R=true)(hD:shapeD C=true)
    (hN:(fromRows C R).all (fun c=>c.length==C.nu+1)=true)
    (hP:(pairsR C R).all (colOK C)=true):checkRows C R=true:=by
  simp only [shapeR,Bool.and_eq_true] at hR
  simp only [shapeD,Bool.and_eq_true] at hD
  change ((R.length==C.nu+1) && R.all (fun r=>r.length==C.nt+1) &&
    ((fromRows C R).length==C.nt+1) && (fromRows C R).all (fun c=>c.length==C.nu+1) &&
    ((rawTDen C).length==C.nt+1) && ((rawUDen C).length==C.nu+1) &&
    (pairsR C R).all (colOK C))=true
  simp only [Bool.and_eq_true]
  tauto

theorem joinBoolHalves {α:Type} (l:List α)(P:α→Bool)(k:ℕ)
    (A:(l.take k).all P=true)(B:(l.drop k).all P=true):l.all P=true:=by
  calc l.all P=(l.take k++l.drop k).all P:=
         congrArg (fun v:List α=>v.all P) (List.take_append_drop k l).symm
       _=true:=by simp only [List.all_append,A,B,Bool.and_self]

theorem joinAt6 {α:Type} (l:List α)(P:α→Bool)(i k:ℕ)
    (A:((l.drop i).take k).all P=true)(B:(l.drop (i+k)).all P=true):
    (l.drop i).all P=true:=by
  apply joinBoolHalves _ _ k A
  simpa only [List.drop_drop,Nat.add_comm] using B

end FluxDense
namespace FluxDense
/-- Evaluate a raw coefficient sequence at one positive integer radix. -/
def farVal (b:ℤ) : List ℤ → ℤ
 | []=>0 | a::v=>a+b*farVal b v
def absBudget : List ℤ → ℤ
 | []=>0 | a::v=>|a|+absBudget v
theorem absBudget_nonneg (v:List ℤ) : 0≤absBudget v:=by
 induction v with
 | nil=>simp [absBudget]
 | cons a v ih=>simp only [absBudget];positivity
theorem absBudget_mem (v:List ℤ)(x:ℤ)(hx:x∈v): |x|≤absBudget v:=by
 induction v with
 | nil=>simp at hx
 | cons a l ih=>
   rcases List.mem_cons.mp hx with h|h
   · subst x;simp [absBudget,absBudget_nonneg]
   · exact (ih h).trans (by simp [absBudget])
theorem farVal_plus (b:ℤ)(v w:List ℤ)(L:v.length=w.length):
 farVal b (plusH v w)=farVal b v+farVal b w:=by
 induction v generalizing w with
 | nil=>cases w <;> simp_all [farVal,plusH]
 | cons a v ih=>
   cases w with
   | nil=>simp at L
   | cons c w=>
     have K:v.length=w.length:=by simpa using L
     simp only [plusH,List.zipWith_cons_cons,farVal]
     rw [show farVal b (List.zipWith (·+·) v w)=_ from ih w K];ring
theorem farVal_smul (b a:ℤ)(v:List ℤ):
 farVal b (smulH a v)=a*farVal b v:=by
 induction v with
 | nil=>simp [farVal,smulH]
 | cons x v ih=>simp only [smulH,List.map_cons,farVal] at *;rw [ih];ring
theorem farVal_right0 (b:ℤ)(v:List ℤ):
 farVal b (v++[0])=farVal b v:=by
 induction v with
 | nil=>simp [farVal]
 | cons x v ih=>simp [farVal,ih]
theorem farVal_lin (b a c:ℤ)(v:List ℤ):
 farVal b (timesLin a c v)=(a+b*c)*farVal b v:=by
 unfold timesLin
 rw [farVal_plus _ _ _ (by simp [smulH]),farVal_right0,farVal_smul]
 simp only [farVal,zero_add,farVal_smul];ring
theorem absBudget_plus (v w:List ℤ):
 absBudget (plusH v w)≤absBudget v+absBudget w:=by
 induction v generalizing w with
 | nil=>simp [plusH,absBudget,absBudget_nonneg]
 | cons a v ih=>
   cases w with
   | nil=>simp [plusH,absBudget];exact add_nonneg (abs_nonneg _) (absBudget_nonneg _)
   | cons c w=>
     change |a+c|+absBudget (plusH v w)≤(|a|+absBudget v)+(|c|+absBudget w)
     linarith [abs_add_le a c,ih w]
theorem absBudget_smul (a:ℤ)(v:List ℤ):
 absBudget (smulH a v)=|a| * absBudget v:=by
 induction v with
 | nil=>simp [absBudget,smulH]
 | cons x v ih=>simp only [absBudget,smulH,List.map_cons,abs_mul] at *;rw [ih];ring
theorem absBudget_right0 (v:List ℤ):
 absBudget (v++[0])=absBudget v:=by
 induction v with
 | nil=>simp [absBudget]
 | cons x v ih=>simp [absBudget,ih]
theorem absBudget_lin (a c:ℤ)(v:List ℤ):
 absBudget (timesLin a c v)≤(|a|+|c|)*absBudget v:=by
 have H:=absBudget_plus (smulH a v++[0]) (0::smulH c v)
 rw [absBudget_right0,absBudget_smul] at H
 simp only [absBudget,abs_zero,zero_add,absBudget_smul] at H
 unfold timesLin;rw [add_mul];exact H
/-- Two scalar Horner folds, with no projected coefficient list in either computation. -/
def farProject (a c:ℤ):List ℤ→ℤ×ℤ
 | []=>(0,0) | [x]=>(x,1)
 | x::y::w=>
   let p:=farProject a c (y::w);let d:=c*p.2
   (x*d+a*p.1,d)
def farBudget (a c:ℤ):List ℤ→ℤ×ℤ
 | []=>(0,0) | [x]=>(|x|,1)
 | x::y::w=>
   let p:=farBudget a c (y::w);let d:=c*p.2
   (|x| * d+a*p.1,d)
theorem farProject_exact (A B C D b:ℤ)(v:List ℤ):
 let p:=project A B C D v
 let f:=farProject (A+b*B) (C+b*D) v
 farVal b p.1=f.1 ∧ farVal b p.2=f.2:=by
 induction v with
 | nil=>simp [project,farVal,farProject]
 | cons x v ih=>
   cases v with
   | nil=>simp [project,farVal,farProject]
   | cons y w=>
     dsimp only at ih ⊢
     simp only [project,farProject]
     rw [farVal_plus _ _ _ (by simp [smulH,len_timesLin,(projectLens A B C D (y::w)).1,(projectLens A B C D (y::w)).2]),farVal_smul,farVal_lin,farVal_lin,ih.1,ih.2]
     exact ⟨rfl,rfl⟩
theorem farBudget_bound (A B C D:ℤ)(v:List ℤ):
 let p:=project A B C D v
 let f:=farBudget (|A|+|B|) (|C|+|D|) v
 absBudget p.1≤f.1 ∧ absBudget p.2≤f.2:=by
 induction v with
 | nil=>simp [project,absBudget,farBudget]
 | cons x v ih=>
   cases v with
   | nil=>simp [project,absBudget,farBudget]
   | cons y w=>
     dsimp only at ih ⊢
     let p:=project A B C D (y::w)
     let f:=farBudget (|A|+|B|) (|C|+|D|) (y::w)
     have h1:absBudget p.1≤f.1:=ih.1
     have h2:absBudget p.2≤f.2:=ih.2
     have d:absBudget (timesLin C D p.2)≤(|C|+|D|)*f.2:=
       (absBudget_lin _ _ _).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
     have n:absBudget (timesLin A B p.1)≤(|A|+|B|)*f.1:=
       (absBudget_lin _ _ _).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
     constructor
     · change absBudget (plusH (smulH x (timesLin C D p.2)) (timesLin A B p.1))≤_
       apply (absBudget_plus _ _).trans
       rw [absBudget_smul]
       exact add_le_add (mul_le_mul_of_nonneg_left d (abs_nonneg x)) n
     · exact d
/-- Genuine nonnegative digits of a signed bounded coefficient list, not signs of a
single sample of a polynomial. The magnitude obligation rules out every carry. -/
def farDigits (b:ℤ)(strict:Bool):ℕ→ℤ→Bool
 | 0,z=>z==0
 | k+1,z=>decide (2*(z%b)<b ∧ (strict=true → 0<z%b)) && farDigits b strict k (z/b)
theorem farDigits_sound (b:ℤ)(pos:0<b)(strict:Bool)(v:List ℤ)
 (small:2*absBudget v<b)(ok:farDigits b strict v.length (farVal b v)=true):
 ∀x∈v, 0≤x ∧ (strict=true → 0<x):=by
 induction v with
 | nil=>simp
 | cons a v ih=>
   have sz:2*|a|<b:=by
     simp only [absBudget] at small;linarith [absBudget_nonneg v]
   have sv:2*absBudget v<b:=by
     simp only [absBudget] at small;linarith [abs_nonneg a]
   have aL:-b<a ∧ a<b:=by
     have lo:=neg_abs_le a;have hi:=le_abs_self a;omega
   simp only [List.length_cons,farVal,farDigits,Bool.and_eq_true,decide_eq_true_eq,
     Int.add_mul_emod_self_left] at ok
   have non:0≤a:=by
     by_contra! na
     have bp:0≤a+b:=by omega
     have up:a+b<b:=by omega
     have E:a%b=a+b:=by
       calc a%b=(a+b)%b:=by simp
            _=a+b:=Int.emod_eq_of_lt bp up
     rw [E] at ok
     rw [abs_of_neg na] at sz
     omega
   have md:=Int.emod_eq_of_lt non aL.2
   have dv:a/b=0:=Int.ediv_eq_zero_of_lt non aL.2
   have tt:(a+b*farVal b v)/b=farVal b v:=by
     rw [Int.add_mul_ediv_left _ _ (ne_of_gt pos),dv,zero_add]
   have rest:farDigits b strict v.length (farVal b v)=true:=by
     rw [←tt];exact ok.2
   intro x hx;rcases List.mem_cons.mp hx with h|h
   · subst x;exact ⟨non,by simpa only [md] using ok.1.2⟩
   · exact ih sv rest x h
end FluxDense
namespace FluxDense
def farComb (g h:ℤ)(v w:List ℤ) : List ℤ:=plusH (smulH g v) (smulH h w)
theorem farComb_eq (g h:ℤ)(v w:List ℤ):
 farComb g h v w=(v.zip w).map (fun z=>g*z.1+h*z.2):=by
 induction v generalizing w with
 | nil=>simp [farComb,plusH,smulH]
 | cons x v ih=>cases w with
   | nil=>simp [farComb,plusH,smulH]
   | cons y w=>
     change (g*x+h*y)::farComb g h v w=(g*x+h*y)::_
     rw [ih];rfl
def farOne (b:ℤ)(strict:Bool)(n:ℕ)(g h F G U V:ℤ) : Bool:=
 decide (2*(|g| * U+|h| * V)<b) && farDigits b strict n (g*F+h*G)
theorem farOne_sound (b:ℤ)(pos:0<b)(strict:Bool)(g h:ℤ)(v w:List ℤ)
 (len:v.length=w.length)(U V:ℤ)(u:absBudget v≤U)(ww:absBudget w≤V)
 (H:farOne b strict v.length g h (farVal b v) (farVal b w) U V=true):
 ∀z∈v.zip w, 0≤g*z.1+h*z.2 ∧ (strict=true→0<g*z.1+h*z.2):=by
 simp only [farOne,Bool.and_eq_true,decide_eq_true_eq] at H
 have B:=absBudget_plus (smulH g v) (smulH h w)
 rw [absBudget_smul,absBudget_smul] at B
 have c:absBudget (farComb g h v w)≤|g| * U+|h| * V:=
   B.trans (add_le_add (mul_le_mul_of_nonneg_left u (abs_nonneg g))
                       (mul_le_mul_of_nonneg_left ww (abs_nonneg h)))
 have len':(farComb g h v w).length=v.length:=by simp [farComb_eq,List.length_zip,len]
 have ev:farVal b (farComb g h v w)=g*farVal b v+h*farVal b w:=by
   unfold farComb;rw [farVal_plus _ _ _ (by simpa [smulH] using len),farVal_smul,farVal_smul]
 have H2:=farDigits_sound b pos strict (farComb g h v w) (by linarith [H.1]) (by simpa only [len',ev] using H.2)
 intro z hz
 apply H2;rw [farComb_eq];exact List.mem_map.mpr ⟨z,hz,rfl⟩
/-- Each packed check tests every single true U-direction Bernstein coefficient.
The packed integer comes straight from homogeneous Horner evaluations. -/
def farColTest (b lo hi S:ℤ)(v w:List ℤ):Bool:=
 let A:ℤ:= -1000+b*1001;let C:ℤ:=1000+b*1000
 let f:=farProject A C v; let q:=farProject A C w
 let u:=farBudget 2001 2000 v;let d:=farBudget 2001 2000 w
 farOne b true v.length 0 S f.1 q.1 u.1 d.1 &&
 farOne b false v.length 1000 (-(lo*S)) f.1 q.1 u.1 d.1 &&
 farOne b false v.length (-1000) (hi*S) f.1 q.1 u.1 d.1
theorem farColTest_sound (b lo hi S:ℤ)(v w:List ℤ)(len:v.length=w.length)(pos:0<b)
 (H:farColTest b lo hi S v w=true):
 ∀z∈((project (-1000) 1001 1000 1000 v).1.zip (project (-1000) 1001 1000 1000 w).1),
  0<S*z.2 ∧ lo*(S*z.2)≤1000*z.1 ∧ 1000*z.1≤hi*(S*z.2):=by
 let n:=(project (-1000) 1001 1000 1000 v).1
 let d:=(project (-1000) 1001 1000 1000 w).1
 have ln:n.length=v.length:=(projectLens _ _ _ _ v).1
 have ld:d.length=w.length:=(projectLens _ _ _ _ w).1
 have eqn:= (farProject_exact (-1000) 1001 1000 1000 b v).1
 have eqd:= (farProject_exact (-1000) 1001 1000 1000 b w).1
 have bn:absBudget n≤(farBudget 2001 2000 v).1:=by
   exact (farBudget_bound (-1000) 1001 1000 1000 v).1
 have bd:absBudget d≤(farBudget 2001 2000 w).1:=by
   exact (farBudget_bound (-1000) 1001 1000 1000 w).1
 have L:n.length=d.length:=by rw [ln,ld,len]
 simp only [farColTest,Bool.and_eq_true] at H
 rw [←eqn,←eqd] at H
 have pos0:=farOne_sound b pos true 0 S n d L _ _ bn bd (by simpa only [ln] using H.1.1)
 have plo:=farOne_sound b pos false 1000 (-(lo*S)) n d L _ _ bn bd (by simpa only [ln] using H.1.2)
 have phi:=farOne_sound b pos false (-1000) (hi*S) n d L _ _ bn bd (by simpa only [ln] using H.2)
 intro z hz
 have A:0<0*z.1+S*z.2:=(pos0 z hz).2 rfl
 refine ⟨by simpa using A,?_,?_⟩
 · linarith only [(plo z hz).1,show lo*(S*z.2)=(lo*S)*z.2 by ring]
 · linarith only [(phi z hz).1,show hi*(S*z.2)=(hi*S)*z.2 by ring]
end FluxDense


namespace FluxDense
def halfDigit (b z:ℤ):ℤ:=let r:=z%b;if 2*r<b then r else r-b
theorem halfDigit_val (b x y:ℤ)(pos:0<b)(small:2*|x|<b):
 halfDigit b (x+b*y)=x:=by
 have lo:=neg_abs_le x;have hi:=le_abs_self x
 unfold halfDigit;rw [Int.add_mul_emod_self_left]
 by_cases hx:0≤x
 · rw [Int.emod_eq_of_lt hx (by omega),if_pos (by omega)]
 · have md:x%b=x+b:=by
     calc x%b=(x+b)%b:=by simp
          _=x+b:=Int.emod_eq_of_lt (by omega) (by omega)
   rw [md,if_neg (by omega)];ring
def uncoil (b:ℤ):ℕ→ℤ→List ℤ
 | 0,_=>[]
 | k+1,z=>let d:=halfDigit b z;d::uncoil b k ((z-d)/b)
theorem uncoil_val (b:ℤ)(pos:0<b)(v:List ℤ)(small:2*absBudget v<b):
 uncoil b v.length (farVal b v)=v:=by
 induction v with
 | nil=>rfl
 | cons a v ih=>
   simp only [absBudget] at small
   have h:2*|a|<b:=by linarith [absBudget_nonneg v]
   have hh:2*absBudget v<b:=by linarith [abs_nonneg a]
   simp only [List.length_cons,farVal,uncoil,halfDigit_val b a _ pos h]
   rw [show (a+b*farVal b v-a)/b=farVal b v from by
     rw [show a+b*farVal b v-a=b*farVal b v by ring]
     exact Int.mul_ediv_cancel_left _ (ne_of_gt pos)]
   rw [ih hh]
def quickProj (A B C D b:ℤ)(v:List ℤ):List ℤ:=
 if 0<b ∧ 2*(farBudget (|A|+|B|) (|C|+|D|) v).1<b then
  uncoil b v.length (farProject (A+b*B) (C+b*D) v).1
 else (project A B C D v).1
theorem quickProj_eq (A B C D b:ℤ)(v:List ℤ):
 quickProj A B C D b v=(project A B C D v).1:=by
 unfold quickProj;split
 · rename_i h
   rw [←(farProject_exact A B C D b v).1,←(projectLens A B C D v).1]
   exact uncoil_val b h.1 _ (by have q:=(farBudget_bound A B C D v).1;linarith [h.2])
 · rfl
end FluxDense

namespace FluxDense
open FiniteFlux
def farTData (C:FluxSheet)(R:List (List ℤ))(j:ℕ):List ℤ:=
 (R.map fun v=>(quickProj 0 C.tnum C.tden C.tden (Int.ofNat (1 <<< 416)) v).toArray).map (fun v=>v[j]!)
def farPage (C:FluxSheet)(R:List (List ℤ))(bits j:ℕ):Bool:=
 farColTest (2^(bits:ℕ)) C.lo C.hi (C.scale*((rawTDen C)[j]?.getD 0)) (farTData C R j) (paddedDen C)
theorem farPage_col (C:FluxSheet)(R:List (List ℤ))(bits j:ℕ)
 (len:R.length=C.nu+1) (H:farPage C R bits j=true):
 colOK C ((project (-1000) 1001 1000 1000 (farTData C R j)).1,((rawTDen C)[j]?.getD 0))=true:=by
 have L:(farTData C R j).length=(paddedDen C).length:=by simp [farTData,paddedDen,len]
 have B:=farColTest_sound (2^(bits:ℕ)) C.lo C.hi
   (C.scale*((rawTDen C)[j]?.getD 0)) (farTData C R j) (paddedDen C) L (by positivity) H
 unfold colOK
 rw [List.all_eq_true]
 intro z hz
 have K:=B z hz
 simp only [decide_eq_true_eq]
 convert K using 1 <;> ring_nf
theorem farAll (C:FluxSheet)(R:List (List ℤ))(bits:ℕ)
 (len:R.length=C.nu+1)(ok:(List.range (C.nt+1)).all (farPage C R bits)=true):
 (pairsR C R).all (colOK C)=true:=by
 rw [List.all_eq_true] at ok ⊢
 intro z hz
 obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hz
 have hN:j<(fromRows C R).length:=by
   change j<((fromRows C R).zip (rawTDen C)).length at hj
   rw [List.length_zip] at hj;omega
 have hD:j<(rawTDen C).length:=by
   change j<((fromRows C R).zip (rawTDen C)).length at hj
   rw [List.length_zip] at hj;omega
 have J:j<C.nt+1:=by simpa [fromRows] using hN
 have P:=farPage_col C R bits j len (ok j (List.mem_range.mpr J))
 have e:((rawTDen C)[j]?.getD 0)=(rawTDen C)[j]:=by simp [hD]
 rw [e] at P
 simpa only [pairsR,List.getElem_zip,fromRows,List.getElem_map,List.getElem_range,farTData,quickProj_eq] using P
end FluxDense


namespace FluxDense
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_0R : shapeR box3_0 row3_0=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_0D : shapeD box3_0=true:=by decide
theorem dim3_0C : (fromRows box3_0 row3_0).all (fun c=>c.length==box3_0.nu+1)=true:=allTransformedDims _ _ (countOfShape dim3_0R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg3_0:ℕ→Bool:=farPage box3_0 row3_0 384
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_0 : (pg3_0 0 && pg3_0 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_2 : (pg3_0 2 && pg3_0 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_4 : (pg3_0 4 && pg3_0 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_6 : (pg3_0 6 && pg3_0 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_8 : (pg3_0 8 && pg3_0 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_10 : (pg3_0 10 && pg3_0 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_0_12 : (pg3_0 12 && pg3_0 13)=true:=by decide
theorem bound3_0 : checkRows box3_0 row3_0=true:=by
  apply checkRowsAssembled box3_0 row3_0 dim3_0R dim3_0D dim3_0C
  apply farAll box3_0 row3_0 384 (countOfShape dim3_0R)
  exact pairs14 pg3_0 c3_0_0 c3_0_2 c3_0_4 c3_0_6 c3_0_8 c3_0_10 c3_0_12
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D3I0A :
    matSame (row3_0) (jet0_4)=true ∧ box3_0.scale=1 ∧
    matSame (box3_0.denPoly.toList.map (fun v=>[v])) (powerM den0_4 5)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D3I0 (u t s:ℝ) (T:0≤t) (T':6*t≤1)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -6872/1000≤jetsP6I0 u t 4 s/(2-t)^4 ∧
      jetsP6I0 u t 4 s/(2-t)^4≤12012/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D3I0A
  have concreteDen : den0_4=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den0_4 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box3_0.tden=6 := rfl
  have topNum : box3_0.tnum=1 := rfl
  have ord0 : box3_0.order=3 := rfl
  have sc0 : box3_0.scale=1 := rfl
  have lo0 : box3_0.lo=(-6872:ℤ) := rfl
  have hi0 : box3_0.hi=(12012:ℤ) := rfl
  have B:=actualSheet box3_0 _ _ _ 5 bound3_0 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-6872:ℝ)/1000≤evalMat jet0_4 v t/(evalMat den0_4 v t)^5/1/(2-t)^4 ∧
    evalMat jet0_4 v t/(evalMat den0_4 v t)^5/1/(2-t)^4≤12012/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row3_1 : List (List ℤ) := jet1_3.map fun row=>row++List.replicate (14-row.length) (0:ℤ)
def box3_1 : FluxSheet := {
  nu:=30, nt:=13, order:=3, tnum:=1, tden:=6, scale:=1,
  lo:=(-40844), hi:=22349, num:=[], denPoly:=#[46656,0,933120,0,8055936,0,39225600,0,118203840,0,228211200,0,284389120,0,228211200,0,118203840,0,39225600,0,8055936,0,933120,0,46656] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_1R : shapeR box3_1 row3_1=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_1D : shapeD box3_1=true:=by decide
theorem dim3_1C : (fromRows box3_1 row3_1).all (fun c=>c.length==box3_1.nu+1)=true:=allTransformedDims _ _ (countOfShape dim3_1R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg3_1:ℕ→Bool:=farPage box3_1 row3_1 448
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_0 : (pg3_1 0 && pg3_1 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_2 : (pg3_1 2 && pg3_1 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_4 : (pg3_1 4 && pg3_1 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_6 : (pg3_1 6 && pg3_1 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_8 : (pg3_1 8 && pg3_1 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_10 : (pg3_1 10 && pg3_1 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_1_12 : (pg3_1 12 && pg3_1 13)=true:=by decide
theorem bound3_1 : checkRows box3_1 row3_1=true:=by
  apply checkRowsAssembled box3_1 row3_1 dim3_1R dim3_1D dim3_1C
  apply farAll box3_1 row3_1 448 (countOfShape dim3_1R)
  exact pairs14 pg3_1 c3_1_0 c3_1_2 c3_1_4 c3_1_6 c3_1_8 c3_1_10 c3_1_12
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D3I1A :
    matSame (row3_1) (jet1_3)=true ∧ box3_1.scale=1 ∧
    matSame (box3_1.denPoly.toList.map (fun v=>[v])) (powerM den1_3 6)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D3I1 (u t s:ℝ) (T:0≤t) (T':6*t≤1)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -40844/1000≤jetsP6I1 u t 3 s/(2-t)^4 ∧
      jetsP6I1 u t 3 s/(2-t)^4≤22349/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D3I1A
  have concreteDen : den1_3=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den1_3 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box3_1.tden=6 := rfl
  have topNum : box3_1.tnum=1 := rfl
  have ord0 : box3_1.order=3 := rfl
  have sc0 : box3_1.scale=1 := rfl
  have lo0 : box3_1.lo=(-40844:ℤ) := rfl
  have hi0 : box3_1.hi=(22349:ℤ) := rfl
  have B:=actualSheet box3_1 _ _ _ 6 bound3_1 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-40844:ℝ)/1000≤evalMat jet1_3 v t/(evalMat den1_3 v t)^6/1/(2-t)^4 ∧
    evalMat jet1_3 v t/(evalMat den1_3 v t)^6/1/(2-t)^4≤22349/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row3_2 : List (List ℤ) := jet2_2.map fun row=>row++List.replicate (14-row.length) (0:ℤ)
def box3_2 : FluxSheet := {
  nu:=35, nt:=13, order:=3, tnum:=1, tden:=6, scale:=3,
  lo:=(-27546), hi:=53410, num:=[], denPoly:=#[279936,0,6531840,0,67277952,0,402071040,0,1542070656,0,3968697600,0,6979781760,0,8426316800,0,6979781760,0,3968697600,0,1542070656,0,402071040,0,67277952,0,6531840,0,279936] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_2R : shapeR box3_2 row3_2=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_2D : shapeD box3_2=true:=by decide
theorem dim3_2C : (fromRows box3_2 row3_2).all (fun c=>c.length==box3_2.nu+1)=true:=allTransformedDims _ _ (countOfShape dim3_2R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg3_2:ℕ→Bool:=farPage box3_2 row3_2 512
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_0 : (pg3_2 0 && pg3_2 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_2 : (pg3_2 2 && pg3_2 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_4 : (pg3_2 4 && pg3_2 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_6 : (pg3_2 6 && pg3_2 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_8 : (pg3_2 8 && pg3_2 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_10 : (pg3_2 10 && pg3_2 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_2_12 : (pg3_2 12 && pg3_2 13)=true:=by decide
theorem bound3_2 : checkRows box3_2 row3_2=true:=by
  apply checkRowsAssembled box3_2 row3_2 dim3_2R dim3_2D dim3_2C
  apply farAll box3_2 row3_2 512 (countOfShape dim3_2R)
  exact pairs14 pg3_2 c3_2_0 c3_2_2 c3_2_4 c3_2_6 c3_2_8 c3_2_10 c3_2_12
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D3I2A :
    matSame (row3_2) (jet2_2)=true ∧ box3_2.scale=3 ∧
    matSame (box3_2.denPoly.toList.map (fun v=>[v])) (powerM den2_2 7)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D3I2 (u t s:ℝ) (T:0≤t) (T':6*t≤1)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -27546/1000≤jetsP6I2 u t 2 s/(2-t)^4 ∧
      jetsP6I2 u t 2 s/(2-t)^4≤53410/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D3I2A
  have concreteDen : den2_2=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den2_2 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box3_2.tden=6 := rfl
  have topNum : box3_2.tnum=1 := rfl
  have ord0 : box3_2.order=3 := rfl
  have sc0 : box3_2.scale=3 := rfl
  have lo0 : box3_2.lo=(-27546:ℤ) := rfl
  have hi0 : box3_2.hi=(53410:ℤ) := rfl
  have B:=actualSheet box3_2 _ _ _ 7 bound3_2 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-27546:ℝ)/1000≤evalMat jet2_2 v t/(evalMat den2_2 v t)^7/3/(2-t)^4 ∧
    evalMat jet2_2 v t/(evalMat den2_2 v t)^7/3/(2-t)^4≤53410/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row3_3 : List (List ℤ) := jet3_1.map fun row=>row++List.replicate (14-row.length) (0:ℤ)
def box3_3 : FluxSheet := {
  nu:=40, nt:=13, order:=3, tnum:=1, tden:=6, scale:=9,
  lo:=(-32622), hi:=16422, num:=[], denPoly:=#[1679616,0,44789760,0,535984128,0,3797176320,0,17697512448,0,57066024960,0,130505066496,0,213965721600,0,252283717120,0,213965721600,0,130505066496,0,57066024960,0,17697512448,0,3797176320,0,535984128,0,44789760,0,1679616] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_3R : shapeR box3_3 row3_3=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim3_3D : shapeD box3_3=true:=by decide
theorem dim3_3C : (fromRows box3_3 row3_3).all (fun c=>c.length==box3_3.nu+1)=true:=allTransformedDims _ _ (countOfShape dim3_3R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg3_3:ℕ→Bool:=farPage box3_3 row3_3 576
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_0 : (pg3_3 0 && pg3_3 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_2 : (pg3_3 2 && pg3_3 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_4 : (pg3_3 4 && pg3_3 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_6 : (pg3_3 6 && pg3_3 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_8 : (pg3_3 8 && pg3_3 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_10 : (pg3_3 10 && pg3_3 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c3_3_12 : (pg3_3 12 && pg3_3 13)=true:=by decide
theorem bound3_3 : checkRows box3_3 row3_3=true:=by
  apply checkRowsAssembled box3_3 row3_3 dim3_3R dim3_3D dim3_3C
  apply farAll box3_3 row3_3 576 (countOfShape dim3_3R)
  exact pairs14 pg3_3 c3_3_0 c3_3_2 c3_3_4 c3_3_6 c3_3_8 c3_3_10 c3_3_12
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D3I3A :
    matSame (row3_3) (jet3_1)=true ∧ box3_3.scale=9 ∧
    matSame (box3_3.denPoly.toList.map (fun v=>[v])) (powerM den3_1 8)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D3I3 (u t s:ℝ) (T:0≤t) (T':6*t≤1)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -32622/1000≤jetsP6I3 u t 1 s/(2-t)^4 ∧
      jetsP6I3 u t 1 s/(2-t)^4≤16422/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D3I3A
  have concreteDen : den3_1=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den3_1 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box3_3.tden=6 := rfl
  have topNum : box3_3.tnum=1 := rfl
  have ord0 : box3_3.order=3 := rfl
  have sc0 : box3_3.scale=9 := rfl
  have lo0 : box3_3.lo=(-32622:ℤ) := rfl
  have hi0 : box3_3.hi=(16422:ℤ) := rfl
  have B:=actualSheet box3_3 _ _ _ 8 bound3_3 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-32622:ℝ)/1000≤evalMat jet3_1 v t/(evalMat den3_1 v t)^8/9/(2-t)^4 ∧
    evalMat jet3_1 v t/(evalMat den3_1 v t)^8/9/(2-t)^4≤16422/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section

end
section
namespace GPFluxBudgets
theorem residualP6D3 (z b r0 r1 r2 r3:ℝ)
    (Z:0≤z) (B:z≤1+b) (bmax:b≤1/11)
    (H0:(-6872:ℝ)/1000≤r0 ∧ r0≤(12012:ℝ)/1000)
    (H1:(-40844:ℝ)/1000≤r1 ∧ r1≤(22349:ℝ)/1000)
    (H2:(-27546:ℝ)/1000≤r2 ∧ r2≤(53410:ℝ)/1000)
    (H3:(-32622:ℝ)/1000≤r3 ∧ r3≤(16422:ℝ)/1000)
    : |z^6*(r0 + r1 + r2 + r3)| ≤ (1818396:ℝ)/10000:=by
  have E:|r0 + r1 + r2 + r3|≤(107884:ℝ)/1000:=abs_le.mpr ⟨by linarith only [H0.1, H1.1, H2.1, H3.1],by linarith only [H0.2, H1.2, H2.2, H3.2]⟩
  have F:z^6≤(1+(1:ℝ)/11)^6:=pow_le_pow_left₀ Z (by linarith only [B,bmax]) 6
  rw [abs_mul,abs_of_nonneg (pow_nonneg Z _)]
  exact (mul_le_mul F E (abs_nonneg _) (by positivity)).trans (by norm_num)
theorem residualP6D6 (z b r0 r1 r2 r3 r4 r5 r6:ℝ)
    (Z:0≤z) (B:z≤1+b) (bmax:b≤1/30000)
    (H0:(-26524:ℝ)/1000≤r0 ∧ r0≤(28194:ℝ)/1000)
    (H1:(-244859:ℝ)/1000≤r1 ∧ r1≤(211760:ℝ)/1000)
    (H2:(-734133:ℝ)/1000≤r2 ∧ r2≤(906974:ℝ)/1000)
    (H3:(-1927129:ℝ)/1000≤r3 ∧ r3≤(1399835:ℝ)/1000)
    (H4:(-1621004:ℝ)/1000≤r4 ∧ r4≤(2498958:ℝ)/1000)
    (H5:(-1924049:ℝ)/1000≤r5 ∧ r5≤(1506887:ℝ)/1000)
    (H6:(-770365:ℝ)/1000≤r6 ∧ r6≤(814526:ℝ)/1000)
    : |z^6*(r0 + r1 + r2 + r3 + r4 + r5 + r6)| ≤ (73686076:ℝ)/10000:=by
  have E:|r0 + r1 + r2 + r3 + r4 + r5 + r6|≤(7367134:ℝ)/1000:=abs_le.mpr ⟨by linarith only [H0.1, H1.1, H2.1, H3.1, H4.1, H5.1, H6.1],by linarith only [H0.2, H1.2, H2.2, H3.2, H4.2, H5.2, H6.2]⟩
  have F:z^6≤(1+(1:ℝ)/30000)^6:=pow_le_pow_left₀ Z (by linarith only [B,bmax]) 6
  rw [abs_mul,abs_of_nonneg (pow_nonneg Z _)]
  exact (mul_le_mul F E (abs_nonneg _) (by positivity)).trans (by norm_num)
end GPFluxBudgets
end
section
noncomputable section
namespace GPBinomialPower
def genuineF (p a:ℕ) (x:ℝ):ℝ:=(1+x)^p-1+(a:ℝ)*(binB p a x-1)
def registeredH (p r a:ℕ):ℝ:=((r+1:ℕ):ℝ)*
  (((a:ℝ)+1)^p*(GPWeightedCutoff.denom r a p:ℝ)/(GPWeightedCutoff.denom (r+1) a p:ℝ)-1)
theorem genuineF_mean (p r a:ℕ) (P:0<p) (A:0<a) (h:ℝ) (H:0<h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    registeredH p r a=h*ex p (r+1) a (fun k=>genuineF p a (center h k)):=by
  let T:=((a:ℝ)+1)^p*(GPWeightedCutoff.denom r a p:ℝ)/(GPWeightedCutoff.denom (r+1) a p:ℝ)
  have M:=trueRatio p r a P h H N
  change ex p (r+1) a (fun k=>(1+center h k)^p)=T at M
  have B:ex p (r+1) a (fun k=>binB p a (center h k))=T:=by
    have V:=shiftBalance p (r+1) a P A h H N (fun _=>1)
    simp only [mul_one] at V
    exact V.symm.trans M
  change ((r+1:ℕ):ℝ)*(T-1)=h*ex p (r+1) a (fun k=>
    ((1+center h k)^p-1)+(a:ℝ)*(binB p a (center h k)-1))
  rw [ex_add,ex_sub,ex_scale,ex_sub,ex_const _ _ _ A,M,B,N];ring
/-- One compact flux identity on each of the actual finite support points yields
the desired expansion of the registered denominator, not of a surrogate law. -/
theorem genuineFluxTransfer (p r a d:ℕ) (P:0<p) (A:0<a) (h:ℝ) (H:0<h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h) (g:ℝ→ℝ) (main:ℝ) (err:ℕ→ℝ)
    (point:∀k≤r+1, let x:=center h k
      genuineF p a x=(binC p a x*g x-binB p a x*(g (x+1/h)-g x))+(1/h)*main+(1/h)^(d+1)*err k):
    registeredH p r a=main+(1/h)^d * ex p (r+1) a err:=by
  have S:=powerStein p (r+1) a P A h H N g
  change ex p (r+1) a (fun k=>binC p a (center h k)*g (center h k))=
    ex p (r+1) a (fun k=>binB p a (center h k)*(g (center h k+1/h)-g (center h k))) at S
  have L:=ex_congr p (r+1) a _ _ point
  rw [ex_add,ex_add,ex_sub,S,sub_self,zero_add,ex_const _ _ _ A,ex_scale] at L
  rw [genuineF_mean p r a P A h H N,L,pow_succ]
  have C:h*(1/h)=1:=by field_simp [H.ne']
  linear_combination (main+(1/h)^d*ex p (r+1) a err)*C
theorem genuineErrBound (p r a:ℕ) (A:0<a) (err:ℕ→ℝ) (M:ℝ) (bound:∀k≤r+1,|err k|≤M):
    |ex p (r+1) a err|≤M:=by
  have lo:=ex_mono_support p (r+1) a (fun _=> -M) err A (fun k K=>(abs_le.mp (bound k K)).1)
  have hi:=ex_mono_support p (r+1) a err (fun _=> M) A (fun k K=>(abs_le.mp (bound k K)).2)
  rw [ex_const _ _ _ A] at lo hi
  exact abs_le.mpr ⟨lo,hi⟩
end GPBinomialPower
end
end
section
namespace FiniteFlux
theorem flow_order (w q u v:ℝ) (W:0≤w) (W1:w≤1) (Q:0≤q) (UV:u≤v) (V:v≤1) :
    flow w u q≤flow w v q := by
  have K (s:ℝ) (H:s≤1) : 0<1+w*q*(1-w*s):=by
    have WS:w*s≤1:=by nlinarith only [mul_le_mul_of_nonneg_left H W,W1]
    have d:0≤1-w*s:=sub_nonneg.mpr WS
    positivity
  unfold flow;apply (div_le_div_iff₀ (K u (UV.trans V)) (K v V)).mpr
  nlinarith only [UV]
theorem flow_support (w q u:ℝ) (W:0≤w) (W1:w≤1) (Q:0≤q) (U:-1≤u) (U1:u≤1) :
    -1≤flow w u q ∧ flow w u q ≤ 1+q*(1-w)^2 := by
  have S:w*u≤1:=by nlinarith only [mul_le_mul_of_nonneg_left U1 W,W1]
  have d:0≤1-w*u:=sub_nonneg.mpr S
  have sp:0<1+w*q*(1-w*u):=by positivity
  have E:flow w u q-u=q*(1-w*u)^2/(1+w*q*(1-w*u)):=by
    unfold flow;apply (eq_div_iff sp.ne').mpr;rw [sub_mul,div_mul_cancel₀ _ sp.ne'];ring
  have E1:0<1+w*q*(1-w):=by have :=sub_nonneg.mpr W1;positivity
  have D:flow w 1 q-1=q*(1-w)^2/(1+w*q*(1-w)):=by
    unfold flow;rw [mul_one];apply (eq_div_iff E1.ne').mpr;rw [sub_mul,div_mul_cancel₀ _ E1.ne'];ring
  have V:q*(1-w)^2/(1+w*q*(1-w))≤q*(1-w)^2:=div_le_self (by positivity)
    (by nlinarith only [mul_nonneg (mul_nonneg W Q) (sub_nonneg.mpr W1)])
  refine ⟨?_,?_⟩
  · have X:0≤q*(1-w*u)^2/(1+w*q*(1-w*u)):=by positivity
    linarith only [X,U,E]
  · linarith only [flow_order w q u 1 W W1 Q U1 le_rfl,D,V]
end FiniteFlux
end
section
open Set Finset
namespace GPBinomialPower
open FiniteFlux FluxPoly
theorem registeredResidualP6D3A (r a k:ℕ) (A:11≤a) (k0:k≤r+1) (h:ℝ) (H:32≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let x:=center h k;let t:=chartT a;let z:=1/h;let q:=z/(2-t)
    let g:ℝ→ℝ:=fun x=>seriesP6D3A (chartU a x) t q 0
    |genuineF 6 a x-(binC 6 a x*g x-binB 6 a x*(g (x+z)-g x))-centerP6D3A t q|
      ≤z^4*(1818396/10000):=by
  intro x t z q g
  let u:=chartU a x
  let del:=1-(1-t)*u
  have hp:0<h:=by linarith
  have ap:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have amin:(11:ℝ)≤a:=by exact_mod_cast A
  obtain ⟨tp,tc,ul,uu,dp,qp,Y,B,F,_⟩:=registeredChart 6 r a k (by omega) k0 h hp N
  change 0<del at dp
  change chartU a (x+z)=flow (1-t) u q at F
  have Bc:binB 6 a x=(1-u)^6/del^6:=by simpa only [div_pow] using B
  have Cc:binC 6 a x=2*u*(6+20*u^2+6*u^4)/del^6:=by
    unfold binC;rw [Y,Bc,div_pow];change (1+u)^6/del^6-(1-u)^6/del^6=_;rw [←sub_div];congr 1;ring
  have wu:0≤(1-t)*(1-(1-t)*u):=mul_nonneg (sub_nonneg.mpr tc) dp.le
  obtain ⟨s0,S0,s1,S1,s2,S2,s3,S3,J⟩:=jointTaylorP6D3A u t q qp wu dp.ne'
  dsimp only at J
  rw [←Cc,←Bc] at J
  have f0 (v:ℝ):flow (1-t) v 0=v:=by simp [flow]
  have next:g (x+z)=seriesP6D3A u t q q:=by
    dsimp only [g];rw [F]
    simp only [seriesP6D3A,jetsP6I0,jetsP6I1,jetsP6I2,jetsP6I3,f0]
  have init:genuineF 6 a x=binC 6 a x*jetsP6I0 u t 0 0:=by
    have I:=trueSexticFluxStart r a k (by omega) k0 h hp N
    have de:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
    change genuineF 6 a x=binC 6 a x*(evalMat firstP6A u t/(6+20*u^2+6*u^4)) at I
    simpa only [jetsP6I0,f0,de,pow_one,div_one,show prev0_1=firstP6A by rfl] using I
  have tupper:(6:ℝ)*t≤1:=by
    change 6*(2/((a:ℝ)+1))≤1
    rw [←mul_div_assoc];apply (div_le_iff₀ (by linarith : 0<(a:ℝ)+1)).mpr;linarith
  have t6:t≤1/6:=by linarith only [tupper]
  have dd:0<2-t:=by linarith only [tc]
  have z32:z≤1/32:=one_div_le_one_div_of_le (by norm_num) (by linarith)
  have q32:q≤1/32:=(div_le_self (one_div_pos.mpr hp).le (by linarith only [tc] : 1≤2-t)).trans z32
  have loc (v:ℝ) (sv:v∈Icc 0 q): (-1:ℝ)≤flow (1-t) u v ∧ flow (1-t) u v≤1001/1000:=by
    obtain ⟨l,hv⟩:=flow_support (1-t) v u (by linarith only [tc]) (by linarith only [tp]) sv.1 ul uu
    have D:v*(1-(1-t))^2≤1/32*(1/6:ℝ)^2:=by
      rw [show 1-(1-t)=t by ring]
      exact mul_le_mul (sv.2.trans q32) (pow_le_pow_left₀ tp.le t6 _) (sq_nonneg _) (by norm_num)
    exact ⟨l,by linarith only [D,hv]⟩
  have b0:=trueColdP6D3I0 u t s0 tp.le tupper (loc _ S0).1 (loc _ S0).2
  have b1:=trueColdP6D3I1 u t s1 tp.le tupper (loc _ S1).1 (loc _ S1).2
  have b2:=trueColdP6D3I2 u t s2 tp.le tupper (loc _ S2).1 (loc _ S2).2
  have b3:=trueColdP6D3I3 u t s3 tp.le tupper (loc _ S3).1 (loc _ S3).2
  let b:=1/(a:ℝ)
  have bp:0<b:=one_div_pos.mpr ap
  have ab:b*(a:ℝ)=1:=by dsimp only [b];field_simp [ap.ne']
  have bl:b≤1/11:=one_div_le_one_div_of_le (by norm_num) amin
  have XR:=trueSupport (r+1) a k h hp N k0
  change -1≤x ∧ x≤(a:ℝ) at XR
  have M0:0≤1-b*x:=by nlinarith only [mul_le_mul_of_nonneg_left XR.2 bp.le,ab]
  have M1:1-b*x≤1+b:=by nlinarith only [mul_le_mul_of_nonneg_left XR.1 bp.le]
  have signed:=GPFluxBudgets.residualP6D3 (1-b*x) b (jetsP6I0 u t 4 s0/(2-t)^4) (jetsP6I1 u t 3 s1/(2-t)^4) (jetsP6I2 u t 2 s2/(2-t)^4) (jetsP6I3 u t 1 s3/(2-t)^4) M0 M1 bl b0 b1 b2 b3
  have eq:genuineF 6 a x-(binC 6 a x*g x-binB 6 a x*(g (x+z)-g x))-centerP6D3A t q=
      z^4*((1-b*x)^6*((jetsP6I0 u t 4 s0+jetsP6I1 u t 3 s1+jetsP6I2 u t 2 s2+jetsP6I3 u t 1 s3)/(2-t)^4)):=by
    rw [init,next]
    change binC 6 a x*jetsP6I0 u t 0 0-(binC 6 a x*seriesP6D3A u t q 0-binB 6 a x*(seriesP6D3A u t q q-seriesP6D3A u t q 0))-centerP6D3A t q=_
    rw [J];dsimp only [q,binB,b];rw [div_pow];ring
  rw [eq,abs_mul,abs_of_nonneg (pow_nonneg (one_div_pos.mpr hp).le 4)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (one_div_pos.mpr hp).le 4)
  simpa only [add_div] using signed
end GPBinomialPower
end
section
namespace GPBinomialPower
/-- Pointwise certificates can have different signed witnesses at every index.
The division below defines the actual defect, with no choice of a witness. -/
theorem registeredDefectEnvelope (p r a d:ℕ) (P:0<p) (A:0<a) (h:ℝ) (H:0<h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h) (g:ℝ→ℝ) (main K:ℝ)
    (point:∀k≤r+1, let x:=center h k
      |genuineF p a x-(binC p a x*g x-binB p a x*(g (x+1/h)-g x))-(1/h)*main|
       ≤(1/h)^(d+1)*K) :
    |registeredH p r a-main|≤(1/h)^d*K:=by
  let z:=1/h
  let defect:ℕ→ℝ:=fun k=>let x:=center h k
    genuineF p a x-(binC p a x*g x-binB p a x*(g (x+z)-g x))-z*main
  let err:ℕ→ℝ:=fun k=>defect k/z^(d+1)
  have Z:0<z:=one_div_pos.mpr H
  have powz:0<z^(d+1):=pow_pos Z _
  have ep:∀k≤r+1,let x:=center h k
      genuineF p a x=(binC p a x*g x-binB p a x*(g (x+1/h)-g x))+(1/h)*main+(1/h)^(d+1)*err k:=by
    intro k K0
    dsimp only
    have e:z^(d+1)*err k=defect k:=by dsimp only [err];field_simp [powz.ne']
    change genuineF p a (center h k)=_+z*main+z^(d+1)*err k
    rw [e];dsimp only [defect,z];ring
  have final:=genuineFluxTransfer p r a d P A h H N g main err ep
  have bound:∀k≤r+1,|err k|≤K:=by
    intro k hk
    have J:|defect k|≤z^(d+1)*K:=point k hk
    dsimp only [err];rw [abs_div,abs_of_pos powz]
    apply (div_le_iff₀ powz).mpr
    simpa only [mul_comm] using J
  have EB:=genuineErrBound p r a A err K bound
  rw [final,add_sub_cancel_left,abs_mul,abs_of_nonneg (pow_nonneg Z.le d)]
  exact mul_le_mul_of_nonneg_left EB (pow_nonneg Z.le _)
end GPBinomialPower
end
section
namespace GPBinomialPower
open FluxPoly
noncomputable def registeredMainP6D3A (t z:ℝ):ℝ:=(evalMat lambdaP6Round0A 0 t/((2:ℝ)*(2-t)^1)) + z*(evalMat lambdaP6Round1A 0 t/((72:ℝ)*(2-t)^2)) + z^2*(evalMat lambdaP6Round2A 0 t/((864:ℝ)*(2-t)^3))
theorem registeredSexticMeanP6D3A (r a:ℕ) (A:11≤a) (h:ℝ) (H:32≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let z:=1/h;let t:=chartT a
    |registeredH 6 r a-registeredMainP6D3A t z|≤z^3*(1818396/10000):=by
  intro z t
  let q:=z/(2-t)
  let g:ℝ→ℝ:=fun x=>seriesP6D3A (chartU a x) t q 0
  have hp:0<h:=by linarith
  have tc:t≤1:=by
    change 2/((a:ℝ)+1)≤1
    have a1:(1:ℝ)≤a:=by exact_mod_cast (show 1≤a by omega)
    exact (div_le_one (by linarith)).mpr (by linarith)
  have dn:2-t≠0:=by linarith
  have E:centerP6D3A t q=z*registeredMainP6D3A t z:=by
    dsimp only [q,centerP6D3A,registeredMainP6D3A]
    field_simp [dn] <;> ring
  apply registeredDefectEnvelope 6 r a 3 (by decide) (by omega) h hp N g
  intro k hk
  have R:=registeredResidualP6D3A r a k A hk h H N
  change |genuineF 6 a (center h k)-(binC 6 a (center h k)*g (center h k)-
    binB 6 a (center h k)*(g (center h k+z)-g (center h k)))-centerP6D3A t q|≤z^4*(1818396/10000) at R
  rw [E] at R
  exact R
end GPBinomialPower
end
section
namespace FluxPoly
theorem absolute_horner (v:List ℤ) (x X:ℝ) (lo:0≤x) (hi:x≤X):
    |hv (fun z:ℤ=>(z:ℝ)) v x| ≤ hv (fun z:ℤ=>|(z:ℝ)|) v X:=by
  induction v with
  | nil=>simp [hv]
  | cons a v ih=>
    change |(a:ℝ)+x*hv (fun z:ℤ=>(z:ℝ)) v x| ≤ |(a:ℝ)|+X*hv (fun z:ℤ=>|(z:ℝ)|) v X
    have step : |x*hv (fun z:ℤ=>(z:ℝ)) v x| ≤ X*hv (fun z:ℤ=>|(z:ℝ)|) v X:=by
      rw [abs_mul,abs_of_nonneg lo]
      exact mul_le_mul hi ih (abs_nonneg _) (lo.trans hi)
    exact (abs_add_le (a:ℝ) (x*hv (fun z:ℤ=>(z:ℝ)) v x)).trans (add_le_add (le_refl |(a:ℝ)|) step)
theorem normalized_center (v:List ℤ) (σ k:ℕ) (x X c:ℝ) (lo:0≤x) (hi:x≤X)
    (X2:X<2) (S:0<σ) (C:0≤c)
    (num:hv (fun z:ℤ=>|(z:ℝ)|) v X≤c*((σ:ℝ)*(2-X)^k)):
    |hv (fun z:ℤ=>(z:ℝ)) v x / ((σ:ℝ)*(2-x)^k)| ≤ c:=by
  have sp:0<(σ:ℝ):=by exact_mod_cast S
  have x2:0<2-x:=by linarith
  have d:0<(σ:ℝ)*(2-x)^k:=by positivity
  rw [abs_div,abs_of_pos d]
  apply (div_le_iff₀ d).mpr
  refine (absolute_horner v x X lo hi).trans (num.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0≤2-X) (by linarith) k) sp.le) C
def lambda6_2: List ℤ := [280,840,820,(-2455),1350,(-225)]
theorem lambda6_2_b11 (t:ℝ) (L:0≤t) (U:t≤1/6):
    |hv (fun z:ℤ=>(z:ℝ)) lambda6_2 t / (864*(2-t)^3)| ≤ 85503/1000000:=by
  apply normalized_center lambda6_2 864 3 t (1/6) (85503/1000000) L U (by norm_num) (by decide) (by norm_num)
  norm_num [lambda6_2,hv]
def lambda6_4: List ℤ := [(-264544),694652,(-637420),253155,(-44760),(-19420),28800,(-14400),3600,(-360)]
theorem lambda6_4_b30000 (t:ℝ) (L:0≤t) (U:t≤2/30001):
    |hv (fun z:ℤ=>(z:ℝ)) lambda6_4 t / (373248*(2-t)^5)| ≤ 22157/1000000:=by
  apply normalized_center lambda6_4 373248 5 t (2/30001) (22157/1000000) L U (by norm_num) (by decide) (by norm_num)
  norm_num [lambda6_4,hv]
def lambda6_5: List ℤ := [(-12283070),54434715,(-102944020),108060755,(-67196130),23312155,(-2469600),(-1392300),567000,(-56700)]
theorem lambda6_5_b30000 (t:ℝ) (L:0≤t) (U:t≤2/30001):
    |hv (fun z:ℤ=>(z:ℝ)) lambda6_5 t / (20155392*(2-t)^6)| ≤ 9527/1000000:=by
  apply normalized_center lambda6_5 20155392 6 t (2/30001) (9527/1000000) L U (by norm_num) (by decide) (by norm_num)
  norm_num [lambda6_5,hv]
end FluxPoly
end
section
namespace GPBinomialPower
open FluxPoly Spacing
theorem actualSexticArithmeticBudget3 (r a:ℕ) (A:11≤a) (h:ℝ) (H:32≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let z:=1/h;let b:=1/(a:ℝ)
    |registeredH 6 r a-(center6_0 b+z*center6_1 b)|≤6*z^2:=by
  intro z b
  let t:=chartT a
  have ap:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have bp:0<b:=one_div_pos.mpr ap
  have hp:0<h:=by linarith
  have Z:0≤z:=(one_div_pos.mpr hp).le
  have zm:z≤1/32:=one_div_le_one_div_of_le (by norm_num) H
  have T:t=2*b/(1+b):=by dsimp only [t,chartT,b];field_simp [ap.ne',show (a:ℝ)+1≠0 by linarith] <;> ring
  have amin:(11:ℝ)≤a:=by exact_mod_cast A
  have tp:0≤t:=by dsimp only [t,chartT];positivity
  have tu:t≤1/6:=by
    dsimp only [t,chartT]
    apply (div_le_iff₀ (by linarith)).mpr;linarith
  have p0:evalMat lambdaP6Round0A 0 t=10+(-5)*t:=by simp [lambdaP6Round0A,evalMat,hv];ring
  have E0:=sixthCenterMatch0 b t bp.le T
  have p1:evalMat lambdaP6Round1A 0 t=70+305*t+(-340)*t^2+85*t^3:=by simp [lambdaP6Round1A,evalMat,hv];ring
  have E1:=sixthCenterMatch1 b t bp.le T
  let c2:=evalMat lambdaP6Round2A 0 t/((864:ℝ)*(2-t)^3)
  have B2:|c2|≤85503/1000000:=by
    simpa only [c2,lambdaP6Round2A,lambda6_2,evalMat,hv,zero_mul,add_zero] using lambda6_2_b11 t tp tu
  let start:=center6_0 b+z*center6_1 b
  have G:registeredMainP6D3A t z=start+z^2*c2:=by
    dsimp only [registeredMainP6D3A,start,c2]
    rw [p0,p1]
    simp only [E0,E1]
  have R:=registeredSexticMeanP6D3A r a A h (by linarith) N
  change |registeredH 6 r a-registeredMainP6D3A t z|≤z^3*(1818396/10000) at R
  rw [G] at R
  have b2:|z^2*c2|≤z^2*(85503/1000000):=by
    rw [abs_mul,abs_of_nonneg (pow_nonneg Z _)];exact mul_le_mul_of_nonneg_left B2 (pow_nonneg Z _)
  let err:=registeredH 6 r a-(start+z^2*c2)
  have E:registeredH 6 r a-(center6_0 b+z*center6_1 b)=err+z^2*c2:=by dsimp only [err,start];ring
  rw [E]
  have A2:=abs_add_le err (z^2*c2)
  change |err|≤z^3*(1818396/10000) at R
  have u1:z^1≤(1/32:ℝ)^1:=pow_le_pow_left₀ Z zm 1
  nlinarith only [R,A2,b2,mul_le_mul_of_nonneg_left u1 (pow_nonneg Z 2),pow_nonneg Z 2]
end GPBinomialPower
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower GPAllRows
/-- Genuine binomial tie forces the linear-in-weight scale at moderate and high odd weights. -/
theorem actualCoarseRegistered6 (a m r:ℕ) (lp:LowPair 6 a m r) (large:11≤a)
    (tie:OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1)):
    let n:ℝ:=(r:ℝ)+1;let h:ℝ:=n/((a:ℝ)+1)
    391≤h → h<(261/1000)*((a:ℝ)+1):=by
  intro n h hh
  let z:=1/h;let b:=1/(a:ℝ)
  obtain ⟨_,A3,oddA,m5,rp,ar,_,win,_,_,_,_⟩:=lp
  have Al:(11:ℝ)≤a:=by exact_mod_cast large
  have ap:0<(a:ℝ):=by linarith
  have pp:0<(a:ℝ)+1:=by linarith
  have np:0<n:=by dsimp only [n];positivity
  have hp:0<h:=div_pos np pp
  have zp:0<z:=one_div_pos.mpr hp
  have bp:0<b:=one_div_pos.mpr ap
  have bU:b≤1/11:=one_div_le_one_div_of_le (by norm_num) Al
  have N:n=((a:ℝ)+1)*h:=by dsimp only [h];field_simp [pp.ne']
  have hz:h*z=1:=by dsimp only [z];field_simp [hp.ne']
  have nz:n*z=(a:ℝ)+1:=by rw [N,mul_assoc,hz,mul_one]
  have ab:(a:ℝ)*b=1:=by dsimp only [b];field_simp [ap.ne']
  let w:RowCoords:=⟨a,m,r⟩
  let y:=1-w.c/n
  let v:=off6 a m r
  let V:=((v:ℤ):ℝ)/((a:ℝ)+1)
  have vv:((v:ℤ):ℝ)=((a:ℝ)+1)*V:=by dsimp only [V];field_simp [pp.ne']
  have ev:V=5-12*n*(1-y):=by
    dsimp only [V,v,y,RowCoords.c,RowCoords.A,RowCoords.u,w,off6];push_cast
    field_simp [np.ne',pp.ne'] <;> ring
  obtain ⟨rm,ul⟩:=GPCubicExact.windowGeometryAll3 m a r A3 win
  have right:w.r≤w.U:=by
    have H:(2:ℝ)*r≤(m:ℝ)+1:=by exact_mod_cast rm
    dsimp only [w,RowCoords.U];linarith only [H]
  have lower:-w.a-2≤w.u:=by dsimp only [w,RowCoords.u];exact_mod_cast ul
  have mr:r < m:=by omega
  have zu:z≤1/391:=one_div_le_one_div_of_le (by norm_num) hh
  have big:100≤n:=by
    have G:=mul_le_mul (show (12:ℝ)≤(a:ℝ)+1 by linarith) hh (by norm_num : (0:ℝ)≤391) pp.le
    nlinarith only [G,N]
  have trueRN:0≤registeredH 6 r a ∧ 97/100≤y ∧ y^6≤1/(1+registeredH 6 r a/n) ∧
       n*(1/(1+registeredH 6 r a/n)-y^6)≤13/(a:ℝ)^6:=by
    have HId:registeredH 6 r a=n*(((a:ℝ)+1)^6*(denom r a 6:ℝ)/(denom (r+1) a 6:ℝ)-1):=by simp [registeredH,n]
    rw [HId]
    exact sexticExactNumerator m a r A3 (by omega) mr tie right lower big
  obtain ⟨HP,Y,L,E⟩:=trueRN
  have eqN:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h:=by push_cast;exact N
  have mean:|registeredH 6 r a-(5/2+z*center6_1 b)|≤6*z^2:=
    actualSexticArithmeticBudget3 r a large h (by linarith) eqN
  obtain ⟨neg,bl⟩:=signedCoarseOffset6 a b n z (registeredH 6 r a) y V Al bp.le bU ab big nz zp zu HP mean Y L E ev
  have vi':(v:ℝ)<0:=by rw [vv];exact mul_neg_of_pos_of_neg pp neg
  have vi:v<0:=by exact_mod_cast vi'
  have io:Odd (a:ℤ):=by obtain ⟨j,J⟩:=oddA;exact ⟨j,by exact_mod_cast J⟩
  have gap:v≤ -2:=evenNegative6 a m r io vi
  exact coarseScale6 a h z v V Al hp hz vv (by exact_mod_cast gap) bl
end Spacing
end
end
section
namespace Spacing
/-- The measured sextic denominator and the genuine, independently bounded numerator at a tie. -/
theorem sexticHighMeanToOffset (a b n z H y V:ℝ) (A:30000≤a) (B:0≤b) (M:b≤1/30000)
    (ab:a*b=1) (N:100≤n) (nz:n*z=a+1) (Z:0≤z) (U:z≤1/391) (hp:0≤H)
    (E:|H-(5/2+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b)|≤(71/1000)*z^4)
    (Y:97/100≤y) (RN:y^6≤1/(1+H/n)) (ern:n*(1/(1+H/n)-y^6)≤13/a^6)
    (EV:V=5-12*n*(1-y)) :
    |V-(v1 b*z+v2 b*z^2+v3 b*z^3)|≤(143/1000)*z^4+40*(1/(a+1))^3*z^3+36/a^6 := by
  let d:=1/(a+1)
  have ap:0<a:=by linarith
  have np:0<n:=by linarith
  have pp:0<a+1:=by linarith
  have dp:0≤d:=by dsimp only [d];positivity
  have dc:d≤1/30000:=by dsimp only [d];apply one_div_le_one_div_of_le (by norm_num);linarith
  obtain ⟨hu,H2,H3⟩:=trueHighMoments6 b z H B M Z U hp E
  have root:=GPBinomialFixedRoot.trueSexticRootOffset a n H y V ap np hp (by linarith) Y RN ern EV
  have den:1/n=d*z:=by dsimp only [d];field_simp [np.ne',pp.ne'];nlinarith only [nz]
  let e0:=V-(5-2*H+(7/6)*H^2/n-(91/108)*H^3/n^2)
  let e1:=H-(5/2+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b)
  let e2:=H^2-((5/2)^2+2*(5/2)*center6_1 b*z+(2*(5/2)*center6_2 b+(center6_1 b)^2)*z^2)
  let e3:=H^3-((5/2)^3+3*(5/2)^2*center6_1 b*z)
  let g:=(7/6)*d*z
  let j:=(91/108)*d^2*z^2
  have R:|e0|≤40*d^3*z^3+36/a^6:=by
    apply root.trans
    have H4:H^4≤40:=(pow_le_pow_left₀ hp hu 4).trans (by norm_num)
    have C:H^4/n^3=H^4*(d*z)^3:=by rw [←den];ring
    rw [C];nlinarith only [mul_le_mul_of_nonneg_right H4 (pow_nonneg (mul_nonneg dp Z) 3)]
  have F1:=scale6 e1 2 _ (by norm_num) E
  have F2:=scale6 e2 g _ (by dsimp [g];positivity) H2
  have F3:=scale6 e3 j _ (by dsimp [j];positivity) H3
  have A1:=abs_add_le e0 (-(2*e1));rw [←sub_eq_add_neg,abs_neg] at A1
  have A2:=abs_add_le (e0-2*e1) (g*e2)
  have A3:=abs_add_le (e0-2*e1+g*e2) (-(j*e3));rw [←sub_eq_add_neg,abs_neg] at A3
  obtain ⟨vone,vtwo,vthree,_,_,_⟩:=trueOffsetCoefficients a b ap ab
  have C:V-(v1 b*z+v2 b*z^2+v3 b*z^3)=e0-2*e1+g*e2-j*e3:=by
    dsimp only [e0,e1,e2,e3,g,j]
    rw [vone,vtwo,vthree]
    have i2:(7/6)*H^2/n=(7/6)*H^2*(d*z):=by rw [←den];ring
    have i3:(91/108)*H^3/n^2=(91/108)*H^3*(d*z)^2:=by rw [←den];ring
    rw [i2,i3];dsimp only [d];field_simp [pp.ne'] <;> ring
  have D4:=mul_le_mul_of_nonneg_right dc (pow_nonneg Z 4)
  have D24:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp dc 2) (pow_nonneg Z 4)
  rw [C]
  change _ ≤ (143/1000)*z^4+40*d^3*z^3+36/a^6
  dsimp only [g,j] at F2 F3
  nlinarith only [A1,A2,A3,R,F1,F2,F3,D4,D24,pow_nonneg Z 4]
end Spacing
end
section
namespace Spacing
/-- Nested estimates on the actual sixth-root offset used in the exact squared term. -/
theorem signedLowerMoments6 (a b d z V:ℝ) (Z:0≤z) (U:z≤1/391)
    (B:0≤b) (M:b≤1/30000) (low:b≤2*z) (D:0≤d) (cap:d≤1/30000)
    (A:a=1/b) (bp:0<b)
    (E:|V-(v1 b*z+v2 b*z^2+v3 b*z^3)|≤(143/1000)*z^4+40*d^3*z^3+36/a^6):
    |V-v1 b*z-v2 b*z^2|≤(29/1000)*z^3 ∧ |V-v1 b*z|≤(83/1000)*z^2 ∧
    |V+v1 b*z|≤(975/1000)*z := by
  have b3:=pow_le_pow_left₀ B M 3
  have z3:=pow_le_pow_left₀ B low 3
  have b6:=mul_le_mul b3 z3 (pow_nonneg B 3) (by norm_num)
  have tail:36/a^6=36*b^6:=by rw [A];field_simp [bp.ne'] <;> ring
  rw [tail] at E
  have d3:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D cap 3) (pow_nonneg Z 3)
  have z4:=mul_le_mul_of_nonneg_right U (pow_nonneg Z 3)
  let e:=V-(v1 b*z+v2 b*z^2+v3 b*z^3)
  have C3:=prod6 (v3 b) (z^3) (28/1000) (z^3) (by linarith only [bounded_v3 b B M]) (by rw [abs_of_nonneg (pow_nonneg Z _)])
  have X3:=sum6 e (v3 b*z^3) _ _ E C3
  have S3:e+v3 b*z^3=V-v1 b*z-v2 b*z^2:=by dsimp only [e];ring
  rw [S3] at X3
  have T3:|V-v1 b*z-v2 b*z^2|≤(29/1000)*z^3:=by nlinarith only [X3,b6,d3,z4,pow_nonneg Z 3]
  have C2:=prod6 (v2 b) (z^2) (82/1000) (z^2) (by linarith only [bounded_v2 b B M]) (by rw [abs_of_nonneg (sq_nonneg z)])
  have X2:=sum6 (V-v1 b*z-v2 b*z^2) (v2 b*z^2) _ _ T3 C2
  rw [sub_add_cancel] at X2
  have U3:=mul_le_mul_of_nonneg_right U (sq_nonneg z)
  have T2:|V-v1 b*z|≤(83/1000)*z^2:=by nlinarith only [X2,U3,sq_nonneg z]
  have C1:=prod6 (v1 b) z (487/1000) z (bounded_v1 b B M) (by rw [abs_of_nonneg Z])
  have C1':=scale6 (v1 b*z) 2 _ (by norm_num) C1
  have X1:=sum6 (V-v1 b*z) (2*(v1 b*z)) _ _ T2 C1'
  rw [show V-v1 b*z+2*(v1 b*z)=V+v1 b*z by ring] at X1
  have U2:=mul_le_mul_of_nonneg_right U Z
  exact ⟨T3,T2,by nlinarith only [X1,U2,Z]⟩
end Spacing
end
section
namespace Spacing
/-- Fixed rank scaling in the sixth-power cancellation; no limit as h varies. -/
theorem signedScaleConstants6 (a b h d z:ℝ) (A:30000≤a) (B:0≤b) (M:b≤1/30000)
    (ab:a*b=1) (H:0≤h) (cap:h≤a+1) (hz:h*z=1) (Z:0≤z) (D:d=1/(a+1)):
    let k:=12*(a+1)^2/a
    let s:=(a+1)^2/a
    let g:=5*(a+1)/a+2*(a+1)
    b≤2*z ∧ 0≤k ∧ k≤(12001/1000)*a ∧ 0 ≤ s ∧ s≤(1001/1000)*a ∧
    0≤g ∧ g≤(2001/1000)*a ∧ 40*k*d^3≤1/1000 ∧ 36*k*h/a^6≤433*b^4 := by
  intro k s g
  have ap:0<a:=by linarith
  have pp:0<a+1:=by linarith
  have bp:b=1/a:=(eq_div_iff ap.ne').mpr (by linarith only [ab,mul_comm a b])
  have ka:k=12*a*(1+b)^2:=by dsimp only [k];rw [bp];field_simp [ap.ne'] <;> ring
  have sa:s=a*(1+b)^2:=by dsimp only [s];rw [bp];field_simp [ap.ne'] <;> ring
  have ga:g=a*(2+7*b+5*b^2):=by dsimp only [g];rw [bp];field_simp [ap.ne'] <;> ring
  have d0:0≤d:=by rw [D];positivity
  have db:d≤b:=by rw [D,bp];apply one_div_le_one_div_of_le ap;linarith
  have b2:=pow_le_pow_left₀ B M 2
  have t2:(1+b)^2≤(1+1/30000:ℝ)^2:=pow_le_pow_left₀ (by linarith) (by linarith) _
  have t3:(1+b)^3≤(1+1/30000:ℝ)^3:=pow_le_pow_left₀ (by linarith) (by linarith) _
  have bh:=mul_le_mul_of_nonneg_right cap (mul_nonneg B Z)
  have bz:=mul_le_mul_of_nonneg_right M Z
  have BB:b≤2*z:=by
    rw [show h*(b*z)=b*(h*z) by ring,hz,mul_one] at bh
    have r:(a+1)*(b*z)=(1+b)*z:=by linear_combination z*ab
    rw [r] at bh;linarith
  have K:=mul_le_mul_of_nonneg_left t2 ap.le
  have gcap:2+7*b+5*b^2≤2001/1000:=by nlinarith only [M,b2]
  have F:=mul_le_mul_of_nonneg_left gcap ap.le
  have KD:k*d^3=12*b*d:=by dsimp only [k];rw [D,bp];field_simp [ap.ne',pp.ne'] <;> ring
  have BD:=mul_le_mul_of_nonneg_left db B
  have Kh:0≤36*k/a^6:=by rw [ka];positivity
  have hc:=mul_le_mul_of_nonneg_left cap Kh
  have identity:36*k/a^6*(a+1)=432*(1+b)^3*b^4:=by rw [ka,bp];field_simp [ap.ne'] <;> ring
  have HC:36*k*h/a^6≤432*(1+b)^3*b^4:=by
    rw [←identity,show 36*k*h/a^6 = (36*k/a^6)*h by ring];exact hc
  have K3:=mul_le_mul_of_nonneg_right t3 (pow_nonneg B 4)
  refine ⟨BB,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ka];positivity
  · rw [ka];nlinarith only [K,ap.le]
  · rw [sa];positivity
  · rw [sa];nlinarith only [K,ap.le]
  · rw [ga];positivity
  · rw [ga];linarith only [F]
  · rw [show 40*k*d^3=40*(k*d^3) by ring,KD];nlinarith only [BD,b2]
  · nlinarith only [HC,K3,pow_nonneg B 4]
end Spacing
end
section
namespace Spacing
/-- Fixed three-way cancellation for the sixth-power registered gap, retaining the square term. -/
theorem signedRowIdentity6 (a b h z v t w V:ℝ) (A:0<a) (ab:a*b=1) (hz:h*z=1)
    (Q:a*t=12*(a+1)*h+v-5) (O:v=(a+1)*V) (W:w=6*(t-2)*v+35*a-80) :
    w/6-(7553/10368)*a*z^2=
      b*e0 b+e1 b*z+e2 b*z^2+
      (12*(a+1)^2/a)*h*(V-(v1 b*z+v2 b*z^2+v3 b*z^3))+
      ((a+1)^2/a)*(V-v1 b*z)*(V+v1 b*z)-
      (5*(a+1)/a+2*(a+1))*(V-v1 b*z-v2 b*z^2) := by
  obtain ⟨_,_,_,K0,K1,K2⟩:=trueOffsetCoefficients a b A ab
  let k:=12*(a+1)^2/a
  let c:=(a+1)^2/a
  let d:=5*(a+1)/a+2*(a+1)
  have tv:(t-2)*v=k*h*V+c*V^2-d*V:=by
    have T:t=(12*(a+1)*h+(a+1)*V-5)/a:=by
      apply (eq_div_iff A.ne').mpr
      rw [mul_comm, Q,O]
    rw [T,O];dsimp only [k,c,d];field_simp [A.ne'] <;> ring
  rw [W,show 6*(t-2)*v=6*((t-2)*v) by ring]
  rw [tv]
  change (6*(k*h*V+c*V^2-d*V)+35*a-80)/6-(7553/10368)*a*z^2=
    b*e0 b+e1 b*z+e2 b*z^2+k*h*(V-(v1 b*z+v2 b*z^2+v3 b*z^3))+
    c*(V-v1 b*z)*(V+v1 b*z)-d*(V-v1 b*z-v2 b*z^2)
  change k*v1 b+(35*a-80)/6=b*e0 b at K0
  change k*v2 b-d*v1 b=e1 b at K1
  change k*v3 b-d*v2 b+c*(v1 b)^2=(7553/10368)*a+e2 b at K2
  have Kz:k*h*(v1 b*z+v2 b*z^2+v3 b*z^3)=k*(v1 b+v2 b*z+v3 b*z^2):=by
    linear_combination k*(v1 b+v2 b*z+v3 b*z^2)*hz
  linear_combination Kz+K0+z*K1+z^2*K2
end Spacing
end
section
namespace Spacing
/-- The measured sixth-power numerator/mean errors suffice for the genuine odd integer gap. -/
theorem signedOffsetBudget6 (a b h z v t w V:ℝ) (A:30000≤a) (B:0<b) (M:b≤1/30000)
    (ab:a*b=1) (H:0≤h) (cap:h≤a+1) (hz:h*z=1) (Z:0≤z) (U:z≤1/391)
    (Q:a*t=12*(a+1)*h+v-5) (O:v=(a+1)*V) (W:w=6*(t-2)*v+35*a-80)
    (E:|V-(v1 b*z+v2 b*z^2+v3 b*z^3)|≤
      (143/1000)*z^4+40*(1/(a+1))^3*z^3+36/a^6):
    |w-6*(7553/10368)*a*z^2|≤6*(14/a+(57/10)*z+(37/10)*z^2+
       (151/10)*(a*z^2)*z+440/a^4) := by
  let d:=1/(a+1);let k:=12*(a+1)^2/a;let s:=(a+1)^2/a;let g:=5*(a+1)/a+2*(a+1)
  have ap:0<a:=by linarith
  have P:0<a+1:=by linarith
  have A':a=1/b:=(eq_div_iff B.ne').mpr ab
  have b':b=1/a:=(eq_div_iff ap.ne').mpr (by simpa only [mul_comm] using ab)
  have D:0≤d:=by dsimp only [d];positivity
  have M':d≤1/30000:=by dsimp only [d];apply one_div_le_one_div_of_le (by norm_num);linarith
  obtain ⟨bz,kp,ku,sp,su,gp,gu,kd,kt⟩:=signedScaleConstants6 a b h d z A B.le M ab H cap hz Z rfl
  change k≤_ at ku;change s≤_ at su;change g≤_ at gu
  change 0≤k at kp;change 0 ≤ s at sp;change 0≤g at gp
  change 40*k*d^3≤_ at kd;change 36*k*h/a^6≤_ at kt
  obtain ⟨X3,X2,X1⟩:=signedLowerMoments6 a b d z V Z U B.le M bz D M' A' B E
  let R:=V-(v1 b*z+v2 b*z^2+v3 b*z^3)
  let A0:=b*e0 b;let A1:=e1 b*z;let A2:=e2 b*z^2
  let A3:=k*h*R;let A4:=s*((V-v1 b*z)*(V+v1 b*z))
  let A5:=g*(V-v1 b*z-v2 b*z^2)
  have C0:=scale6 (e0 b) b 14 B.le (bounded_e0 b B.le M)
  have C1:=prod6 (e1 b) z (57/10) z (bounded_e1 b B.le M) (by rw [abs_of_nonneg Z])
  have C2:=prod6 (e2 b) (z^2) 1 (z^2) (bounded_e2 b B.le M) (by rw [abs_of_nonneg (sq_nonneg z)])
  have T:=scale6 R (k*h) _ (mul_nonneg kp H) E
  have U1:k*h*((143/1000)*z^4+40*d^3*z^3+36/a^6)=(143/1000)*k*z^3+(40*k*d^3)*z^2+36*k*h/a^6:=by
    linear_combination (norm:=ring_nf) ((143/1000)*k*z^3+40*k*d^3*z^2)*hz
  change |A3|≤k*h*((143/1000)*z^4+40*d^3*z^3+36/a^6) at T;rw [U1] at T
  have K3:=mul_le_mul_of_nonneg_right ku (pow_nonneg Z 3)
  have D2:=mul_le_mul_of_nonneg_right kd (sq_nonneg z)
  have C3:|A3|≤(1717/1000)*a*z^3+(1/1000)*z^2+433*b^4:=by
    nlinarith only [T,K3,D2,kt,mul_nonneg ap.le (pow_nonneg Z 3)]
  have C4:=scale6 ((V-v1 b*z)*(V+v1 b*z)) s _ sp
    (prod6 (V-v1 b*z) (V+v1 b*z) _ _ X2 X1)
  have C5:=scale6 (V-v1 b*z-v2 b*z^2) g _ gp X3
  have S3:=mul_le_mul_of_nonneg_right su (pow_nonneg Z 3)
  have G3:=mul_le_mul_of_nonneg_right gu (pow_nonneg Z 3)
  have L0:=abs_add_le A0 A1
  have L1:=abs_add_le (A0+A1) A2
  have L2:=abs_add_le (A0+A1+A2) A3
  have L3:=abs_add_le (A0+A1+A2+A3) A4
  have L4:=abs_add_le (A0+A1+A2+A3+A4) (-A5);rw [←sub_eq_add_neg,abs_neg] at L4
  have eq:=signedRowIdentity6 a b h z v t w V ap ab hz Q O W
  have E':w/6-(7553/10368)*a*z^2=A0+A1+A2+A3+A4-A5:=by
    rw [eq];dsimp only [A0,A1,A2,A3,A4,A5,k,s,g,R];ring
  have FY:|w/6-(7553/10368)*a*z^2|≤14*b+(57/10)*z+(37/10)*z^2+
       (151/10)*(a*z^2)*z+440*b^4:=by
    rw [E'];change |A0|≤_ at C0;change |A1|≤_ at C1;change |A2|≤_ at C2
    change |A4|≤_ at C4;change |A5|≤_ at C5
    nlinarith only [C0,C1,C2,C3,C4,C5,S3,G3,L0,L1,L2,L3,L4,sq_nonneg z,
      mul_nonneg ap.le (pow_nonneg Z 3),pow_nonneg B.le 4]
  have F:=scale6 (w/6-(7553/10368)*a*z^2) 6 _ (by norm_num) FY
  rw [b'] at F
  convert F using 1 <;> first | congr 1 <;> ring | ring
end Spacing
end
section
namespace Spacing
/-- Fixed second-digit identity for the consecutive sixth-power denominators. -/
theorem nextDigit (r : ℤ) :
    18432*r^6*((r+1)^6-(r-1)^6)=64*((576*r^6-1440*r^5+3600*r^4-5640*r^3+
      5700*r^2-3106*r-495)*((r+1)^6-r^6)+14285*r^4+27930*r^3+20361*r^2+6076*r+495) := by ring
theorem nonzeroSpacing (a t v : ℤ) (A : Odd a) : 6*t*v+35*a-80-12*v ≠ 0 := by
  obtain ⟨j,J⟩:=A
  have E : 6*t*v+35*a-80-12*v=2*(3*t*v+35*j-6*v-23)+1 := by rw [J]; ring
  omega
end Spacing
end
section
namespace Spacing
/-- The measured O(z³) signed-offset budget gives the full sixth-power upper
row window. No square-root rounding or asymptotic replacement is used. -/
theorem signedCutCore6 (a z:ℝ) (w:ℤ) (A:30000 ≤ a) (Z:0 < z)
    (Q:a*z^2 ≤ 10000/51076) (U:z≤1/391) (W:w≠0)
    (E:|(w:ℝ)-6*(7553/10368)*a*z^2|≤
      6*(14/a+(57/10)*z+(37/10)*z^2+(151/10)*(a*z^2)*z+440/a^4)) : False := by
  have ap:0<a:=by linarith
  have a4:30000^4 ≤ a^4:=by gcongr
  have Z2:z^2≤(1/391:ℝ)^2:=by gcongr
  have S:a*z^2*z ≤ (10000/51076:ℝ)*(1/391):=mul_le_mul Q U Z.le (by norm_num)
  have Aq:14/a≤14/30000:=by gcongr
  have A4:440/a^4≤440/30000^4:=by gcongr
  have L:(1:ℝ)≤|(w:ℝ)|:=by
    rcases lt_or_gt_of_ne W with h|h
    · have h':(w:ℝ) ≤ -1:=by exact_mod_cast (show w≤ -1 by omega)
      rw [abs_of_nonpos (by linarith)];linarith
    · have h':(1:ℝ) ≤ w:=by exact_mod_cast (show 1≤w by omega)
      rw [abs_of_nonneg (by linarith)];linarith
  let c:ℝ:=6*(7553/10368)*a*z^2
  have C:0≤c:=by dsimp [c];positivity
  have ca:|(w:ℝ)|≤|(w:ℝ)-c|+c:=by simpa only [sub_add_cancel,abs_of_nonneg C] using abs_add_le ((w:ℝ)-c) c
  dsimp only [c] at ca
  norm_num at Z2 S Aq A4 Q U ⊢
  nlinarith only [L,ca,E,Z2,S,Aq,A4,Q,U]
/-- The desired integral window follows from the same signed bound only where
it is needed, far above the unsigned locality threshold. -/
theorem signedCutWindow6 (a n h z:ℝ) (w:ℤ) (A:30000 ≤ a) (H:0<h)
    (Z:0 < z) (I:h*z=1) (N:n=(a+1)*h) (W:w≠0)
    (err:51076*a ≤ 10000*h^2 →
      |(w:ℝ)-6*(7553/10368)*a*z^2|≤
      6*(14/a+(57/10)*z+(37/10)*z^2+(151/10)*(a*z^2)*z+440/a^4)) :
    1000000*n^2≤5112121*a^3 := by
  have ZI:h^2*z^2=1:=by rw [←mul_pow,I];norm_num
  have h2:10000*h^2<51076*a:=by
    by_contra! h'
    have h391:391≤h:=by
      by_contra! L
      have S:h^2≤(391:ℝ)^2:=by gcongr
      nlinarith only [S,h',A]
    have Q:=mul_le_mul_of_nonneg_right h' (sq_nonneg z)
    have U:=mul_le_mul_of_nonneg_right h391 Z.le
    apply signedCutCore6 a z w A Z (by nlinarith only [Q,ZI]) (by nlinarith only [I,U]) W (err h')
  have ap:0<a:=by linarith
  have ratio:(a+1) ≤ (2261/2260)*a:=by linarith
  have sq:(a+1)^2 ≤ ((2261/2260)*a)^2:=by gcongr
  have M:=mul_le_mul_of_nonneg_right sq (sq_nonneg h)
  have V:=mul_le_mul_of_nonneg_right h2.le (sq_nonneg a)
  rw [N]
  nlinarith only [M,V]
end Spacing
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower GPAllRows
/-- The measured sextic denominator and the registered score tie imply the exact finite high-weight window. -/
theorem highWindowFromRegisteredTie6 (a m r:ℕ) (lp:LowPair 6 a m r) (large:30000≤a)
    (tie:OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1)):
    let n:ℝ:=(r:ℝ)+1;let h:ℝ:=n/((a:ℝ)+1);let z:=1/h;let b:=1/(a:ℝ)
    (391≤h → h≤(a:ℝ)+1) →
    (391≤h → |registeredH 6 r a-(5/2+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b)|≤(71/1000)*z^4) →
    1000000*n^2≤5112121*(a:ℝ)^3:=by
  intro n h z b coarse fine
  obtain ⟨_,A3,oddA,m5,rp,ar,_,win,_,_,_,_⟩:=lp
  have Al:(30000:ℝ)≤a:=by exact_mod_cast large
  have ap:0<(a:ℝ):=by linarith
  have pp:0<(a:ℝ)+1:=by linarith
  have np:0<n:=by dsimp only [n];positivity
  have hp:0<h:=div_pos np pp
  have zp:0<z:=one_div_pos.mpr hp
  have bp:0<b:=one_div_pos.mpr ap
  have bU:b≤1/30000:=one_div_le_one_div_of_le (by norm_num) Al
  have N:n=((a:ℝ)+1)*h:=by dsimp only [h];field_simp [pp.ne']
  have hz:h*z=1:=by dsimp only [z];field_simp [hp.ne']
  have nz:n*z=(a:ℝ)+1:=by rw [N,mul_assoc,hz,mul_one]
  have ab:(a:ℝ)*b=1:=by dsimp only [b];field_simp [ap.ne']
  let w:RowCoords:=⟨a,m,r⟩
  let y:=1-w.c/n
  let v:=off6 a m r
  let t:=quot6 m r
  let V:=((v:ℤ):ℝ)/((a:ℝ)+1)
  let W:ℤ:=6*(t-2)*v+35*a-80
  have vv:((v:ℤ):ℝ)=((a:ℝ)+1)*V:=by dsimp only [V];field_simp [pp.ne']
  have ev:V=5-12*n*(1-y):=by
    dsimp only [V,v,y,RowCoords.c,RowCoords.A,RowCoords.u,w,off6];push_cast
    field_simp [np.ne',pp.ne'] <;> ring
  obtain ⟨rm,ul⟩:=GPCubicExact.windowGeometry m a r (by omega) m5 win
  have right:w.r≤w.U:=by
    have H:(2:ℝ)*r≤(m:ℝ)+1:=by exact_mod_cast rm
    dsimp only [w,RowCoords.U];linarith only [H]
  have lower:-w.a-2≤w.u:=by dsimp only [w,RowCoords.u];exact_mod_cast ul
  have mr:r < m:=by omega
  have Q:(a:ℝ)*(t:ℝ)=12*((a:ℝ)+1)*h+(v:ℝ)-5:=by
    have J:(a:ℝ)*(t:ℝ)=12*n+(v:ℝ)-5:=by
      have jZ : (a:ℤ)*t=12*((r:ℤ)+1)+v-5 := offsetExactRow6 a m r
      have jR := congrArg (fun x:ℤ => (x:ℝ)) jZ
      push_cast at jR
      simpa only [n] using jR
    rw [J,N];ring
  have io:Odd (a:ℤ):=by obtain ⟨j,J⟩:=oddA;exact ⟨j,by exact_mod_cast J⟩
  have Wn:W≠0:=by
    have E:=nonzeroSpacing (a:ℤ) t v io
    dsimp only [W];convert E using 1 <;> ring
  apply signedCutWindow6 a n h z W Al hp zp hz N Wn
  intro region
  have hh:391≤h:=by
    by_contra! L
    have S:h^2≤(391:ℝ)^2:=pow_le_pow_left₀ hp.le L.le _
    nlinarith only [S,region,Al]
  have zu:z≤1/391:=one_div_le_one_div_of_le (by norm_num) hh
  have big:100≤n:=by
    have G:=mul_le_mul (show (30001:ℝ)≤(a:ℝ)+1 by linarith) hh (by norm_num : (0:ℝ)≤391) pp.le
    nlinarith only [G,N]
  have trueRN:0≤registeredH 6 r a ∧ 97/100≤y ∧ y^6≤1/(1+registeredH 6 r a/n) ∧
       n*(1/(1+registeredH 6 r a/n)-y^6)≤13/(a:ℝ)^6:=by
    have HId:registeredH 6 r a=n*(((a:ℝ)+1)^6*(denom r a 6:ℝ)/(denom (r+1) a 6:ℝ)-1):=by simp [registeredH,n]
    rw [HId]
    exact sexticExactNumerator m a r A3 (by omega) mr tie right lower big
  obtain ⟨HP,Y,L,E⟩:=trueRN
  have G:=sexticHighMeanToOffset a b n z (registeredH 6 r a) y V Al bp.le bU ab big nz zp.le zu HP (fine hh) Y L E ev
  have WC:(W:ℝ)=6*((t:ℝ)-2)*(v:ℝ)+35*(a:ℝ)-80:=by simp [W] <;> push_cast <;> ring
  exact signedOffsetBudget6 a b h z v t W V Al bp bU ab hp.le (coarse hh) hz zp.le zu Q vv WC G
end Spacing
end
end
section
namespace FluxPoly
def prev4_1:Mat:=boxedJet6 60 14 46 5 [
 jd6 23 1458 8 0x1ae00cf8c072bf88f3340e1cc108ddfcac0881f34a2,
 jd6 25 3645 8 0xa8b8034f1c18e9100a6b606dc04fabec7aac10080b7f0a3,
 jd6 30 1215 8 0x70a3c021877800afd8e0686c75f2d1b3039756f9029981a16c03a1b7b,
 jd6 32 1215 8 0x63828001b912006a8bbf7175f19662c034634bd22f59f3c015e0443f188d0,
 jd6 37 81 8 0x1a328b80ae1808fc28b3c49441a91a9812af900e205e06b59620253757ee1904bd2330f,
 jd6 39 81 8 0x10e63e0e02321927e8004923f8f9409534dbd6d5dbec8581c07ebe40ad2f524eb39a298fc754,
 jd6 39 135 8 0x15c5739c00e2fed8742858239e8a1453c2166478be3b52b3d91ac6db76930e821201a37694c3,
 jd6 40 135 8 0x15a0e81b00b4521009106e35f2bc3a02ad1fcf01473d92f7c42d606a847773b0952b30e36ace35,
 jd6 41 81 8 0x5a994108199b4c03f877f5c979d686583af0403adf76373277e52769d6c583d758ae4e1fe5ac046,
 jd6 42 36 8 0x2dd284ab02369aa893b3ed9b600191aaee5d16ab72cf675c35fdcc14e2aaabc82b1372437678569cab,
 jd6 42 108 8 0x530c819fc1bb3f557442620e7afe7cec6d27e26c15442e1c09834b9f5a98da2510fe8e8d7ff171095c,
 jd6 42 180 8 0x6d165a6101fe6832ec328ae608e0711692fa1c99216a45fcad10750c9bf7799b2d60e270e828c8e84b,
 jd6 44 36 8 0x152aa12c3f13887fe3d145a8390b103da59da7d503693b8402c5dbc026ef369b8e38bc8ce0cf343f949598c,
 jd6 46 12 8 0x1d500024650645d53e9abd7034f7098e53563c044556dd55b6b64c2f32f144c255599941f288f7e029317f6b3ab,
 jd6 47 12 8 0x1ba7ab138b229b7c70464995a906408570cffb21db051a99513223c84ad4b7dfb7a5e8acc844af70186a8521d7e8b,
 jd6 49 4 8 0x208b7af970c0b6dd9b25b365674f6c6451b13aed95175c238403b77d34f01a96f2d03a06c2013c438c9e62f25a7c4efaa,
 jd6 49 4 8 0x311172145c88f9fe2a0e85d9c28f8f8e354764a208c4ac987548a42812fd801cef01e7f70d86ed431d3cc434e2334ab8f,
 jd6 48 6 8 0x553105687203204ece7fc8fa58978540fd0e5ecfeaf63f75c49ce40ed305d82cbe609ba7d9cfd3f139f31f26bf761cc,
 jd6 48 6 8 0x66d06e19cff36c66dfea0d0a198e696bc77b56ec73612e803e80042d29ab2c36af4c9f9989a7789fd1c2ca5777b5b43,
 jd6 47 18 8 0x483b4d1ff4045829b411bdd64c7ae82f5822af490ff871421810b297b72e23244cc5417e755495a5d89f3c9af3468,
 jd6 47 18 8 0x44705be094e3a5e63d03460f63c2602fd087ff270a777668cee92964191bae4c9763bd048e9e962060323f3ef57a7,
 jd6 45 54 8 0x4acf3385880dcba44e2054ac398028dd037fa0c52bc28a50a00af79bf9ea47ebd687291a96da4e126d4d88ccb,
 jd6 46 18 8 0x5045d88bb84628de85c8da1602d1800bc4f8194d525418327051da9e8e0e94ddb32d2a016dd0e0ac7f4b8fc4bac,
 jd6 42 162 8 0x56754b76f055cba9831106c1d4da010e5f44aef5822bedb15f1dcc1524e22ba7e300e93d106ce5d34cd,
 jd6 44 54 8 0x234f8727990806f94acde085557d549b15813e18b485f123f7aaabacf87c6e1848b0f2406a8d298ccd51cae,
 jd6 43 108 8 0x13334f32380bf5106836c54151babea22923581e5b9343aee719160d4113ec65b57ebc15680d719cdc303,
 jd6 41 324 8 0x11b8ea997845878aca909c033554bed6bc6b659cafdbc2e282d3dfe95577956763009962331c28db4,
 jd6 40 324 8 0x1df1d152c10c080d4eb4569df03d4a022e43a41d985737844ae270125e74bb915775c0d7f1a5ea3,
 jd6 38 972 8 0x1da7da97c3e3931524389f51af85c560c80b2872dfe388d85c96981827efc216dc1d2c5cddc,
 jd6 36 972 8 0x4377750c20771cafd6c591fb7ccb1010b1deab775dfcac54f26114cac332f8101e906ab,
 jd6 31 14580 8 0x448d27a3faf30e9a2bc912e2fedaf6ec6dd5036d17a2b9567a8bd89510cac,
 jd6 33 2916 8 0x266dde008e999a24ebe7cfa0e154cbbb87d5579834afe66ecc4ee12f8152847c5,
 jd6 32 1458 8 0x40957fb1dd8aa0062717067bb63d47ce0f45337ad9989785099eb8311336436,
 jd6 32 729 8 0x31994b816cf78774aedd7f88e19168fa9ffa30082be6fbd3c77aa800cd7f3f3,
 jd6 28 3645 8 0x37c70f197f83853544579d48af0bb5b4558f7ca66420af730df242c,
 jd6 25 10935 8 0x2e26c0a8363d120b3101e5e999312a3a802fcd6b58816937f,
 jd6 25 2187 8 0x423238ef58c1833fd36a18f6d5d2e1d12f08127f9961edda0,
 jd6 22 6561 8 0x28aa0497653b61c1bbcfd82e9b18d34d2d3060259eb,
 jd6 17 32805 8 0x3aa8d1594eab3562b4c0c3e58f4661914,
 jd6 10 688905 8 0x3055451ff961c333029,
 jd6 7 688905 8 0x2395d0b710e86]
def den4_1:Mat:=[[6],[],[20],[],[6]]
def jet4_1:Mat:=recoveredJet6 81 27 prev4_1 den4_1 9
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step4_1: matSame (sc 81 jet4_1) (sc 27 (nextM prev4_1 den4_1 9))=true:=by decide
def prev4_2:Mat:=jet4_1
def den4_2:Mat:=[[6],[],[20],[],[6]]
def jet4_2:Mat:=recoveredJet6 54 27 prev4_2 den4_2 10
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step4_2: matSame (sc 54 jet4_2) (sc 27 (nextM prev4_2 den4_2 10))=true:=by decide
def prev4_3:Mat:=jet4_2
def den4_3:Mat:=[[6],[],[20],[],[6]]
def jet4_3:Mat:=boxedJet6 90 20 61 8 [
 jd6 32 1837080 11 0x50f0001e5ff000964af00ecdea000dd90871311b18f304ed4aa1a662ef88619cfe736ab7a80105c8c7c,
 jd6 38 489888 11 0x76a6f000195ca7c00b04a9b000193be51c1e40b0d97179b44826867d792fe291fcd3607d4a7c47b1c4645c60b9089e415ef3,
 jd6 41 489888 11 0x1334f3c001405c8000007bf8bbc0238bec90f8463d26d0d0414f513cf0df5edf7311564a499b1c4191bce01aa0644a99f260773f3ebd6,
 jd6 43 816480 11 0x56fcac00005338074002bda4cff701d04129fb40ae94fdd8b8bde8dcc14499de3800dfe6dd9d4d730967d73fafc9c35d04cb7f20f50e51ad44,
 jd6 47 204120 11 0x2c239e600027c1849378028050c27ea01836fe64420235b6f42a6347189bb7a8ba23f42e489d14bc2300d97ebe4b50883011b19d63c4dcca40f2b03f814a9,
 jd6 49 163296 11 0x4598d5ffc00225874d3880087cf68fd60048887b86f0e85ae9c2d694d876d158d2f5b500931992d4e93c51c665f2664a51d616ae4a1c4dfab40bb0203c7a8650472,
 jd6 53 27216 11 0x32f9405688001b206f615580184e7bc0ac3703407f0e2a05003792c687b8188e6c03bce723d67368a2df5c49c71c6199b453505d880464b59c448120091ff75c82cb2298363b96,
 jd6 55 18144 11 0x5e58948bb0003fa278cab928045ab67f9467600516d9f40ef081bd1cb39f7ab0c74cc1ac447d3713327939910d5a956c2b64dc8c4aa634ff48730c18a3ef14344b3e10bfe559d3d7245,
 jd6 55 22680 11 0x22f6a526b24006dc0f3d65c2002f04af4e5bbd031c58d2b29c5e20da2c04a6976018e0597047608431e06aca7edb1b7d1193dceaa5022c9c73738fbf1d95245649eb038e7727457b0484,
 jd6 57 6048 11 0x138dc0097e8000a43c99d5081e0064a7573b43f004672a8a0f062502e296cdca6e75533f7bc2629985be107089970f8ce854755aa5bcbfdec94f604559ecff3bdc55e3d86da42af2820eae6ca1,
 jd6 60 3024 11 0x16c2eddd0ad70013f3792913f70002e1325ee343f90013942397331ef07b1a0b22343ec92f99b5eb7a35f7c4bd217de142599b182a05a522c4d7f8379a5371d5141e4103bfcde5f1a7b02d958d75269bf9,
 jd6 58 18144 11 0x84a9748a5a0001db26489b4764024c749f9fa26a02da8c1c9fd22ac44f70b7f6519b032a22be79475f1486074bddc4247e5a5f1d9fca35f4a2565091f0c0ee920ffa87d28fc5e830255564f70c32,
 jd6 62 1512 11 0xf208326a88b1003a5d8a7b8f5cd005e591e94e30f2906f11533bbbb264063f1ec3117751eb2b550becfcb5cda038c1e6b09d4d946889af74dd36dfd5de3e8890f7453efc0019a610e8d5f81c488d8b5bfa63d9f,
 jd6 60 6048 11 0x8bcd535d23f0008ab5e0e679a730396e79c1659ae00e99d3c4bdb205d2577b8bfb768f8e225ce50af662edd4d9d86103b40c41cafe866956552cc6e7f8ab5c1764c725104beec1e842919ee2bcb7a3b1fa,
 jd6 61 3024 11 0x9d8ab71edbc3404b4c244244f7980eb55c98d5cb833197db72ceed782017a016ffca8894641464b7b91b827f9413ac6228872cfcfc58265bb00b3ffa3ca47d26ceceec93258e97abe9c9383b40d4e5d600cf5,
 jd6 62 2016 11 0x76907ef7e31ac01af89623c36fe8426fb75bea24d8a21cb56b80aedd83ec917a727c501eba4247af9943dd29c8afcdcaa27ce6e799d21d996f6bbf211838760355810efa5502035eee03f094455048ebbc4ec556,
 jd6 66 168 11 0xa76ba4f6942a910237e2659e6ab4ed02e7fc3e40ae109951ca0a3e322cf93cc04f4c853736673c7f496545b0bebde267f293fa508c1f33f54a5ee464c6ec25b03c4773ac11dab7da7b451f391b440713ae034fcce8df93190a7,
 jd6 65 672 11 0x11b23ca7fc83c8006f767c03d509bae10744b2ff42fbc201070c2eaf739983c803cf2777edf856051627f4ff3ea5e3910c60932beefeedfb556d1fab1a8132a60a77ba3a06899c8b090f653f0aa05735a0a5e471a379e7f4e,
 jd6 67 112 11 0xa6dad0bc40339ac0f24511ef426441c07eaa539a68fb8c8d1749611a5a9f597603c9f6cc03f8f804faa47314e260c947a9fe19fc07a6c0211c07cda28324b754481e663ce92a5e3246b34e64070612b9462ce03794fde115c0b07d,
 jd6 67 224 11 0x76f9b5d9bf73ea009d6d8d1413cb3528468ed06224f0889606dd2582f25dd87924baa9838f6b0de0a5e5b1315fb7246bd248e9afd56337cda0733054318ac3ade8c4535f159b2402a20088747437c89d33d5a821ecfb3e64f420d2,
 jd6 67 168 11 0xcfbe500471282b40f7b9233d218cc6605a1cb28f8bcb0e270327519524783d73eb074ec1ee8421e52b3ada4bd93f2f831de28e829e42ae298e618829b820d174588ebdef2c5bc6ddde21ced13a400357da000042385d4d450f4435,
 jd6 66 448 11 0x171ce3a8e84d8200304da8e3f781e86c1861c1dcfbd733e0100dc4205e0ffa7a97a854973e49a1b81aaec6040f39557649cbdc71a146ab8b012e32f163dd014af0dd5425ce00db180a83c4b705fba9bb7164237ebab5d7e0374a,
 jd6 67 224 11 0xc5c97204d9b13e40adade00add0a522010d8b9005e4a421f1e5d8dde6b2c7bfbeded86d2f9d4cdecba5e445676a6e8e3f991118c9f0051e7e7491c6dc2a5e2d9864161dc78bf15d921ab53900b1810ca2528e05acd9a6423513ed5,
 jd6 65 1344 11 0x1f56570b3d1869005507380fde5fd32038e3fc4e86e87d51b24a7defb1a8e362352cd83a929cd06ce4e6c3882ce591c47f9cb8db39310936b40e83b9ac337584cf8732cac06e128a8f79934cd2a2c87a210dba39baf5064b6,
 jd6 68 336 11 0x1a19ea93c5e7bad00585a2247446baac0230ef02fca2283160db7270903f7f550f1701a66269e9c842809433c57b3247e47056463e8ff1de5913d838fb16ff5fc4cc985f11f0e19efff84ab20bd5aa8ceabc1268040371a4a9225a803,
 jd6 64 4032 11 0x1882cd7f58f74000129a25bd7c1bff036a0f131a72c86f0c49f8b41acb4de600d569141a32f2294b2be27c667e6799b9308604d25168ead6f3de2d31d0d0a38503a41cf541e530284c3bc417245881043705234acb4dd2,
 jd6 64 6048 11 0x9f34214415ddf0012b64dcce210bf01798630de80c476008fd2ef6121dc6f17de48fb83de72c159b9308d08c7724c9bffb6fba7c7748b9700803a5ed3190051112e8d87d02ff9150cb243b0312f3401aac318f1cd7211,
 jd6 63 12096 11 0xb3a08d2434d40001753d19c574d5002701f739d544e608eb9faee975ce965d4fd4e8d54338e1d1409dd666ae928d2399a1965cc4b2a886b35f89fd322427d983219c8058e2834414017187a2d4803cf68ee914985e,
 jd6 65 3024 11 0x27ffaf5373cb2400d11f086e73c348052e675e6c2ba2e911625e92d588ddc81e47f721eddbe4b0de4d3a90ff81b70f123b2f0e4c1d3a03167f06c4f60cd7be413bc373224a561a0c156fef775521b07000c9d307c6c400c8,
 jd6 61 36288 11 0x4ef9373a0d0c00294bde37ef41560bcb5a916a9eca01d1d2616a9080fca9294cef1e82486a30bbaca0dff6a9322491081352700a56a7b7fb8dd00cd8c0e793379f8cb20006a970bde91664020b71cc1717c01,
 jd6 63 6048 11 0x2a61248cd97c14058ee329e5d167e0544cd60ecde2ecb2b3b4b91c3cca600d028f63cbf1c1ba660cb17507b97a2e426d59c71e83d9f33d5776e83979f5800e43dedc028d58b41339bc840f7729180ab5415b858092a,
 jd6 61 12096 11 0x19d6bc322f6cd00c34bd1ca3f920a27800dd9f3d00a6454f61f1c0d3bd1c7b910c361c23432c928f45e81e0912facd111bf20e2c22435bb89e5c8cae847150a68e6d5f0420c2e5f7ef3ad7402813abebf3684d,
 jd6 61 4536 11 0x43025960242f6c1bfc624b71690f04ef4131208aa9d378b1e9773261e206c14db9003643a9f88d9ab706633ce0f4150d9446efb350c03112de258d3c094a6f0c4845f4401807e1f7efe6c5e008a717393fc3c3,
 jd6 58 18144 11 0x34f4ea60e45b009e56764a746d3cc5d038019c4ad084f9a0656ff134f3d4a888642f1ecba7607ba2c636c564a25771a1520e1718771c2422f5c3f3c90935e977c0e6d7aa7b5e5d1c111e6a495bf3d8,
 jd6 55 54432 11 0x2f1c9532bb3ac3ea892245e0cc22aa5f86caded5a6c75074153061e7a0d93c3b7a47ced2d33c7f93e69bd6f08e75451bfd9c62cfc221120dbdb4aa6bb7d018e13f88f24005efed9d75d763,
 jd6 54 163296 11 0x224ba0c360a0052de55c14690c5734922cf8794371082173c0dc590b88f8980c12940699ae494726cba942d5bb206a180e6308bdd1d82813f1e4ab5c21146ae596cb5c1330d7cd97618,
 jd6 56 40824 11 0x444a1672255b02ac569a5c1e180cb15c91d6415d268e27c794b190531e761602de498239f4da7d6f5c920d21b0574a9770fb38d51bb8f0389e2d6e0197d3105b1e9c3318e8020b6a008f7dd5,
 jd6 53 163296 11 0x26e53fed5d000d3c13e7d109621ae1678d7ae03455366b8015ab674fffaa7423a75bcf59d33b7b3eb62b3e1142e6f48413e4e0a199a407798e4820386a35bbe62120388779fbfb3a,
 jd6 53 81648 11 0x2c96bbf2d3840f272e5f101a825b425b6ce237385688048b9f037f70988400d466bb242e0b1f19302c74232eadb69314d06c92f018a67d11b24f7438ab4b78c23f803c8f29f50cc5,
 jd6 51 163296 11 0xb4c77c98d700f276530a4f6894a987f6113e36e2b100a0356d8c37e5ea073258e21ef6f604ca69e0c851072688661f3fc71a63bb580a99bb83a33d0a2e08280fad3940c792,
 jd6 52 40824 11 0x5689500ab89039a014e55504119545937697d33cc5bf23e7d066314b1a122678da746e275f908c5bf9328a12162801becb55e82edfd28288f030d9d91171337801d26b91e9bdb,
 jd6 47 489888 11 0xcb05d67d8010e7fe160578a5126c22cb03cc39785a51aef977c5c3aca9782c71c9aad21089c2ca5672f9d3b4e1d66d3163cdb2803f46703e0b2810e32458956,
 jd6 44 1224720 11 0x8b5f3136705c173034101be7cd94c2951af3afa790a030a634309dcc45f43efcd980a99759b97bf535168047c5cbf13e114b6c9cfe8402c0e1dfb39,
 jd6 43 1469664 11 0xaf49acf000e84f0302088d1036e6d233ae6333316cadaf2ca6022f50dacff6c4e11e0e926601457a304a5ad2feb5d38345e0e584e80de684ddfa,
 jd6 42 1102248 11 0x165084ee903a791f659046524279713316324eb418e01b8d3ab883e7fa8da215933e72115c7cf1b1a20addae532d30c758acff600693da7cef,
 jd6 38 4408992 11 0x1bf12ff0049b333a8c5916cc66040fca3ae55fbf372366ae53603dd6ac1797f9676c3c9780cdf810e6d810070e5ac4087643e42,
 jd6 35 11022480 11 0xf250e7413a7ea360bb771723438961b81050a50e66c5927bfe56371d22376b00bf006eb5e32b43ef6c32e0107ac2d5,
 jd6 30 66134880 11 0x27a86c068201447d51a125b0704eec489544f22c1237b272b96a39da02532811aa15de6e840b7b4c6,
 jd6 33 3306744 11 0x3b51e34130b0d982cf42449402a47c83d6fe16be962074813f045cd76cd3acf01924a08cc38a1599003aa86af,
 jd6 27 39680928 11 0xda70011d8cb8ab21c03de6fe2eff5c9a8d8bc5cf7ffd06d7d806661779039fad680f226e,
 jd6 22 297606960 11 0x1e9b04da605a93d3fe8c1e41c1a145b266de767b340bd5f50d27b006b75,
 jd6 14 8928208800 11 0x1803e44aa35c59f68cde2245da4ade0c44066,
 jd6 10 24552574200 11 0x10505b401dd9d24d620af0c005]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step4_3: matSame (sc 81 jet4_3) (sc 81 (nextM prev4_3 den4_3 11))=true:=by decide
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I4 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev4_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den4_1 (FiniteFlux.flow (1-t) u s) t)^9 / (81:ℝ)
  | 1 => fun s => evalMat jet4_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den4_1 (FiniteFlux.flow (1-t) u s) t)^10 / (27:ℝ)
  | 2 => fun s => evalMat jet4_2 (FiniteFlux.flow (1-t) u s) t / (evalMat den4_2 (FiniteFlux.flow (1-t) u s) t)^11 / (27:ℝ)
  | 3 => fun s => evalMat jet4_3 (FiniteFlux.flow (1-t) u s) t / (evalMat den4_3 (FiniteFlux.flow (1-t) u s) t)^12 / (81:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I4 (v t:ℝ) : evalMat den4_1 v t ≠ 0 := by
  have E:evalMat den4_1 v t=6+20*v^2+6*v^4:=by simp [den4_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I4 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 3):
    HasDerivAt (jetsP6I4 u t j) (((j+1:ℕ):ℝ)*jetsP6I4 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev4_1 jet4_1 den4_1 9 1 81 27 u s t (by decide) (by decide) step4_1 nz (denNZP6I4 _ _)
    norm_num only [jetsP6I4,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
  · have H:=linkedJet prev4_2 jet4_2 den4_2 10 2 27 27 u s t (by decide) (by decide) step4_2 nz (denNZP6I4 _ _)
    have EP:prev4_2=jet4_1:=rfl
    have ED:den4_2=den4_1:=rfl
    norm_num only [jetsP6I4,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
  · have H:=linkedJet prev4_3 jet4_3 den4_3 11 3 27 81 u s t (by decide) (by decide) step4_3 nz (denNZP6I4 _ _)
    have EP:prev4_3=jet4_2:=rfl
    have ED:den4_3=den4_2:=rfl
    norm_num only [jetsP6I4,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
theorem actualTaylorP6I4 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 3):
    ∃s∈Icc 0 q, jetsP6I4 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I4 u t j 0)+q^(k+1)*jetsP6I4 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I4 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev4_1 den4_1 9 j u s t 81 (ne_of_gt (seg hs)) (denNZP6I4 _ _)
  · intro j J s hs; exact actualChainP6I4 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
def combinedP6Round3A:Mat:=(opPlus (opPlus (opPlus (coeffScale 9 (powRight6 jet0_4 den0_4 3)) (coeffScale 9 (powRight6 jet1_3 den0_4 2))) (coeffScale 3 (powRight6 jet2_2 den0_4 1))) (coeffScale 1 (powRight6 jet3_1 den0_4 0)))
def lambdaP6Round3A:Mat:=[[(-2282),8309,(-1008),(-3064),(-4148),5806,(-2192),274]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem checkedP6Round3A:recTest 6 8 81 9 10368 prev4_1 combinedP6Round3A lambdaP6Round3A den0_4=true:=by decide
open FiniteFlux
theorem trueP6Round3A (u t:ℝ) (nz:1-(1-t)*u≠0):
    let d:=1-(1-t)*u; let D:=evalMat den0_4 u t
    (2*u*D/d^6)*jetsP6I4 u t 0 0=
      ((1-u)^6/d^6)*(jetsP6I0 u t 4 0+jetsP6I1 u t 3 0+jetsP6I2 u t 2 0+jetsP6I3 u t 1 0)-evalMat lambdaP6Round3A u t/10368:=by
  intro d D
  have E:evalMat den0_4 u t=6+20*u^2+6*u^4:=by simp [den0_4,evalMat,hv];ring
  have Dnz:D≠0:=by change evalMat den0_4 u t≠0;rw [E];positivity
  have f0:flow (1-t) u 0=u:=by simp [flow]
  have dd0:evalMat den0_4 u t=D:=rfl
  have dd1:evalMat den1_3 u t=D:=rfl
  have dd2:evalMat den2_2 u t=D:=rfl
  have dd3:evalMat den3_1 u t=D:=rfl
  have dd4:evalMat den4_1 u t=D:=rfl
  have sums: evalMat combinedP6Round3A u t/((9:ℝ)*D^8)=jetsP6I0 u t 4 0+jetsP6I1 u t 3 0+jetsP6I2 u t 2 0+jetsP6I3 u t 1 0:=by
    simp only [combinedP6Round3A,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,jetsP6I0,jetsP6I1,jetsP6I2,jetsP6I3,f0]
    simp only [dd0,dd1,dd2,dd3,dd4,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  have src:jetsP6I4 u t 0 0=evalMat prev4_1 u t/((81:ℝ)*D^9):=by
    simp only [jetsP6I4,f0]
    simp only [dd0,dd1,dd2,dd3,dd4,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  rw [src,←sums]
  exact rec_scalar 6 8 u d D (evalMat prev4_1 u t) (evalMat combinedP6Round3A u t)
    (evalMat lambdaP6Round3A u t) 81 9 10368 nz Dnz (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat,d,D] using rec_polynomial 6 8 81 9 10368 prev4_1 combinedP6Round3A lambdaP6Round3A den0_4 checkedP6Round3A u t)
end FluxPoly
end
section
namespace FluxPoly
def prev5_1:Mat:=boxedJet6 76 16 56 6 [
 jd6 29 13122 9 0x4bf0002b81800be3d3c1f62f5e6d7cef803f0d047b43ab663e5dae86ac6c40,
 jd6 33 13122 9 0x6df380032ebef80ed4e59c4d3618a002f0ad59bd4e4aa3e321f949a6cfa63c8d3683411,
 jd6 38 4374 9 0x6869ff003373fdfc0cc80481000d2ab788d1b291a72f7f75c18fa202ffd09faf010ba022c2ac08c65c,
 jd6 41 4374 9 0x40b3c9b0043c2102000110493eb43d2fd6c3665b956c58603269731558691e759b4fcdd8c14a6a073330dc340,
 jd6 44 1458 9 0x5ca4bc180006c93152f04b4a4169a317c4f04a0c417d78f5ab70e7cb4967837a9595cf0fd6b938e1492bc6a5478cda93,
 jd6 47 729 9 0x141693f500731b7bbe9e084df9d312e80954623c11229984a85efaf86c4c0900d60e04c6c38d653a4d784616d390120de5edde,
 jd6 48 1458 9 0x3ea4e9ff5005995f60e0c0048a4373f7d0f3ed1a6579b33428d114a240d03a8e53220ab0a870c148163d86d5ab14016c08e2b4596,
 jd6 51 486 9 0x23ed16f4e6001c4a14aa64e0410d4c49423c3cc0ba97465806b665347114b4e5255e8aefbf0762c2149e598028767555ba194bcd053b6c63,
 jd6 51 486 9 0x2ec69cb5b1004584b6935360c6bf627bc9c85183ba999e01902f987d6ade3bfb11bcd06f80fe714837a116e231e8a3b67adac71a846fd0a6,
 jd6 53 243 9 0x17ee47c6520091f256e10b802cdb427592c1419b1510b27888741d4943a8e1887362a8e518d78d5efcb2bf1916fbbe1f223f6587cf66a6e8a595,
 jd6 54 162 9 0x15d9f44113400fd75f86b441c18650b0d8e05402b4f4735d8f3127f77f2f3dbe749c1435565a062c3aa17cbf1c42f80b8a2a8f5f8c9fb1414771250,
 jd6 55 162 9 0x49ac69b94e700f06f85489560089ecb5c57c8a40f3632ca67e7d91b806db8733c81a146eceac20a1921b4b1c4b44fe72cfa2f5fc2a8002636bc50859f,
 jd6 56 162 9 0xb84e839e13c00e2416d6c25d703d90b03a4f16801f537d37ec6e300900ac5beeb7845450ea5ff1c379a937565dd71ee45bf48932ec19b128bcf4ceba9cf,
 jd6 59 27 9 0x9a7fd0f3ee55014e904fb8745e00c8094df9ef095431174b3e4390420f718d83de2bacf6821e20bcc86861143ba4583e3b79c5c40f2d2b102d80fcf6ec3f9e2d16,
 jd6 58 54 9 0xab365bdf0d4e02a731de466fc6c36295d99a9e41622a17fef9577aad326df2d03a488c967d8038ca499bdf46e04340920b61da9521b4f8f7a0c85d91984a97c5,
 jd6 58 54 9 0x161ca92831e990523588f0bb96e069ea946b8ef83b45d8a6e46126ea205e9438b652c5bac0a81eede132011a987ea9e7d9855e9c57c8b1c986cff6aba51a15c54,
 jd6 58 54 9 0x2b04b8a1b89ae094b0d3da08b82cb89403a020b8fa730b9154282f22eba7fa3d5e7cfe496a0643148058dc6a728b36767725a530591b538346121d57603d6f001,
 jd6 62 3 9 0x55c0bd70911eb91131fb5d6f90bd41412520d59f435d1b60dd14a9aa8103368c278e167174d354ccfc0f0af5e502b65d4ca97e12dbefdb50095bd1f876d463a7c3c7afac9a,
 jd6 58 108 9 0x3deb6c725f6880b782f657b7813cc5ce67af9047f862c7329c12266cd513b4166c15be01ce830b996aaca259ff6e55b1ff5d88723d305d6b1d0868f90faf2ff0b,
 jd6 63 4 9 0x9a624b3e1874eb0d26b9c1621138c06710d9c0e7bf86655bd41ebff1697e21228d3ac45db726f63a6b2927201f3df716051c83c52a641ea105c219eb19178b4946e6feaf7760,
 jd6 59 108 9 0x7b098a2fca8b009949ba4281933e42e54f6937fb7b0b00956a9e0c9b1864e4115f87b6df6b934086ffa16310d38f15adb8dff514e18e854cd5d204613d68cd836b3,
 jd6 63 6 9 0xa8bab1be9482590be59430120fdca047aacae181b66ea475c1b79687e2e3e1ea2c8999b3be470a672de76d96d8e5f3ce4780da54cbe90f3f9251540010838133d07760509e02,
 jd6 59 108 9 0xa50c48fe56cae0a5cb38dccb097632a44a0934276580533320859cba1ae6327b9f33e3f3a62b23f2eec1400f4cc06931b2e2b475ed28052b7f98028703ebb081962,
 jd6 59 108 9 0xa24c46f65eac908d6b21b19dd8b01e74350326f0f5c5daddb399a5a3fb8ef9c9bf9a0fb4974bed357e4f13e9b1242eeee3d8f80d66caea8ece76063c9da2cc62453,
 jd6 58 108 9 0x8d75186bd7b1e0cbdf449b0abcec23cf7f051347924f6a0caa5aa30336033eabc4dc423cc73180253365007650f607a22fbb48e81f63a1008ec8fc79de95a0ee6,
 jd6 59 54 9 0xd6392f2560a85074436d6938d3600e3d9f68b69718949f66dc6123c55c9836c05a2a91c83a6204d3e95665ecd234a994062c95f63cb5f4cbb49614adda8a28ea64d,
 jd6 57 324 9 0x172c0817037fc01f8930a1ccdab8430902a81d130c9138ecf6ce2898368c52af3a3e973db74c60437f23c3ce7952408f3098f59748af944663472037dd99638,
 jd6 57 324 9 0xcfec54064d5f008b2fb11be248027c917ae67e8381567a2cf07bad657d710dfa2f167879916086ece0852c465fd479f6bd7da5fd213850e02a3773ffdcbb7f,
 jd6 57 324 9 0x70e96eec8f84008d9e9051e853814fed047944540659ade99c8cac6ba247931f19008a4a0a2d2b97a0bcda4dd9b856d0d92afe132e173bb61c1395dae86c88,
 jd6 56 486 9 0x3985fdc6c83501e5972e1f77700d761c2c7dd1153b18aa27aec6048f696f45dd1e0fc64a4987ae7e309bf9318be63dbf3fd1e94c66eaa00a06135d87a259,
 jd6 55 972 9 0x201fe8cef3f602fcc3f4fd105624954db06bf778f8b8b225dcec5bd0ecc5498ad1c8dd6fff246131ebe2545d397cf1883190d8d76043820aee0865f762,
 jd6 54 972 9 0x2328ce9cac510685297c2d7660897881bdb7eb3625262adeafa6290f033361a18ba36bc202bfa70174e452e83a5e51a80c54b061d9009ceb11f9b20b,
 jd6 52 1458 9 0x157fbcfb8fd40e7b139216db7421a5f334c99ca2cd2dad82077eb00b3d4f1f30ca8970b570b4764389a5c8bd621942ce120b59b02770727dbba4,
 jd6 51 1458 9 0xfa64948353512a271cd0a72094f6bca4d61f68862765d699a69914d45996a5ab61c2dae4c70b0d8dd4afc51c74f75fd5a73002ad67af34823,
 jd6 50 1458 9 0x8f3aafeb8b01347e7275697d1cfad0c93060956c940ae8c6f2082965fc810b750a1cb47e9dd7d12a45e4a631d08b39b484c28ff7958e0d4,
 jd6 48 4374 9 0x17ccb5ebdfb0c7ea631d1002eeda50722f568880ac9b49c99c8a880b67f9ba2acf114f06a9d7f139f9f2cc30191fbd0089b0504157f,
 jd6 47 4374 9 0xbe7ae402b80ccaa397b9de638ac627e451cab78d60e31d5ff19247430ad5188a0558ee692e1944528b8b1f11764d84367db29664,
 jd6 45 6561 9 0x3ec6adaffd10f5ef629f82105e71717365cbdcfa82a9bf5de42006fdd45a74a8784823d085fdace33809b8db014815750159,
 jd6 43 13122 9 0xe78a473520f8aadc2906782eeb6eeaa2220eb3d95e44bd88cff4c547718473f00320602318c935da870f84884c363ee,
 jd6 42 13122 9 0x633bfb1b50d3f1328da0cbddcae51f734d1d13ec2a30db37d53a56ba03f981ac3e6105c529e40ae18101e11daaa9b,
 jd6 41 13122 9 0x2776d81220a7d3380a1941972d76f96a70f4d4f708584a1e0481217e5e9fa9a5532127081de00c2860b9a1141aa,
 jd6 39 19683 9 0x9c5d7ca50a5470d8604ec6f44875617e48aaa402e14d3277ce6a80a20a0770bd6b47c87d6bfe02c45e58ed,
 jd6 36 39366 9 0x1a54a03c0ddeb765734ba25edc75f4f2c4baad9a8348a5c9d34576a2fb597e291086afb074536b60,
 jd6 32 196830 9 0x1ab96070df9ae5034ca52cd7568ccaca924a947a34c5470680c731f2801c43007098e9f,
 jd6 31 118098 9 0xc283bc0cb2c5ae5fcc5061a97c999cc801e789377ecaebb92dc588fe93e58327a6e0,
 jd6 30 59049 9 0x672bf90d54fa40c755a396dbe0372728422f95dc11417a5d92723fbe3c01901b25,
 jd6 22 2480058 9 0x7eea106f4cf61c287a78f071a4b9823dd48d22c909c1ef4e,
 jd6 17 12400290 9 0x57516442914ecaf1f843ee804a5e4df381313,
 jd6 11 111602610 9 0x1212689a59eaccaefe8bf842,
 jd6 8 167403915 9 0x110397caba0612405]
def den5_1:Mat:=[[6],[],[20],[],[6]]
def jet5_1:Mat:=recoveredJet6 729 243 prev5_1 den5_1 11
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step5_1: matSame (sc 729 jet5_1) (sc 243 (nextM prev5_1 den5_1 11))=true:=by decide
def prev5_2:Mat:=jet5_1
def den5_2:Mat:=[[6],[],[20],[],[6]]
def jet5_2:Mat:=boxedJet6 96 20 66 8 [
 jd6 35 1102248 11 0x38f40000ab41400121a8f700b988f8e13b86a60028b82bf2abe21c683af277352c47e8a231a9ade41768e50b4b3e,
 jd6 38 3306744 11 0x929a00002f3aefc007e79e3b02096c3a0008abbbd1d2521f09acd7b207222c2e3eac7003b250a96934f91edb5608c28ac7b4,
 jd6 45 367416 11 0x9346f7c000b1904bd6007833d65fc00392d6057284ab696658547ade03c8d583327bbba3d4a571794230babd80c97ea41543453f6a304b10cf19547,
 jd6 45 1837080 11 0x18d0e74c001ec5d6ed000060a0599b031679afc6b86acea6f44c045104d171f121fc6ffb3f373e7fe1a12054d81d08dc029cedffaf95e07975a861fe,
 jd6 51 183708 11 0x86df2a2400002099b8c2700329270ba429025ba4b9a637c0933221b9b4c8cd3f327e58b19eb15c07dc34c71f4550ba39698f67a370694cc520e9987b9b9105c6fd36f3ca,
 jd6 54 122472 11 0x2eba0333e000768f80a42ec010f6cd9c3dfc00c7ce89e72da03069cce9bd82b15fa8f80f816a0b7c92165f4f3487c990155829fc9c17ade702c6444e504a0ee00c05cdbbaa185907,
 jd6 56 40824 11 0xce0cd24953000f3853b95532004564657a185206766f93da9d1f128e2f5486b3f82691a4ce2fb22cc6f01282c39d63804ac147600b36c8db522e706e32bb66582b0d50bb0bce922efd8790,
 jd6 56 122472 11 0x9b8749dbb4000481784b9a7000d73b95e6c3630429bf6e4a691806b7dea52fab58493298b53455ff5fde1098ea623e6fdd77a7fb9170fa22edd83816374767426cda1c0817752a062e9db0,
 jd6 62 6804 11 0x3085e27f984000ba854e818c1f401d771d65c7df6e001a0bda61ed6fc832c439f42f717412171b1267be940e0477680ffda4125888b0c584ee16be55a690070c1b64db2152701b659b7d1285d846fdc9107649,
 jd6 61 13608 11 0x65a6b2f6bfa400618b97eea32c800a863d337aa41b03dd569407cec6f8b9462e2eb564db82d1de13f886df071518f81345a5737fb061c63bdad12015d698eaac92de4df7aa4f2a1d9a9ee54c4c3d15dd309a,
 jd6 61 27216 11 0x7d1dde5484800041b18577e74ee0039eecb0c901f70414a4f1e86b54f04ef792ab1bb3d448d89c26ce81f6e7396fb545266b9be85d78da0a95d00fb03a3b796957c47e2f584069868b1e02f59250eafaa0ef,
 jd6 64 4536 11 0x159aa3c59115f000e65ea7af1cfe0005062c80f6c51c0031b8b6345b1958f06126c99f6925e4752fa640151d036a0aa980823df33a9a10f1a72fcded9fb98e864bbeedd22c6b499d7db64f06097d7064cb48b097948bc,
 jd6 65 4536 11 0x9b1cc02a75a2000302e23093994ea0001fdd9f5162e8500ea95a86451cab289439fa644db346592850bcaac7c82d769a4168520fdbe1385f5f549d3089b68868998687070e0f09d346dcdc69126bb2c16529cb65f00e3d6,
 jd6 66 4536 11 0x51bff4cdde5fb001236fb7bd2c53e001edb5f4bd15e45f03bc6663d94c683c05206e839aff5dd4f2f7ca004afbb0c2001eaf446e0f2ea69d7931b117fd2f20c5e297bd5472cbd40941396288d791a53f9c405212f6ec541937,
 jd6 65 9072 11 0x19c7d9ed839d9000dc4941b40bd44a0367fcc868761f920982893b755eed09909512e3ccc7385d0b431cc4a272b965666f55fe6c1daef45c83e617ea1cc1eb947986febec0dbc38447f3ca307a0e11f63622ea1ed5b77cf8,
 jd6 70 504 11 0x11bf2a4cfe9073f004d7603b8735ef240091c15938884fec1f0a20b5d744efe8b2c0635e01df36894d3f70d486b908ae8a88e412be59c0151ed3fe529496e9497c256f9e1cfa20ea06db93858642541a72e4fea8ea3604efeb3a02eac4c3a7,
 jd6 70 504 11 0x2824cf80f22da9c00a730a5590f489ab411ca7ceca70f277061027adcc40fb8072b46eee8de40f5d203160b09839f227bc6cae9fdf4779e95b50fdd7a96b407b9fc89d6d9076eefd669f7746e433e2293cf00e512bb8c54128e9e04e760cac,
 jd6 72 168 11 0xf5a0d4588d7013300ed84119fdad860c805a96bda861bcd4ebb1104cd6b047b35792012bc1c7ca153695859244360ed694e1083eb898f5546d4dc51615a850aba38eac1d47a87059b59444e2c33ce973b5619f6aa9db280d00e5b780d92fb4fd927,
 jd6 70 504 11 0x9789eb94daa13c0021ce04288a25f942c2e1d2c17b9f50835c1c6b075dbcb61ba5a433dc179c0af3cff4665d574f25a10300c93d2301bfba0004371fb4223d913ff57f78e099823de258b4eb540555d8989857029599c3c5bdd87fc9973718,
 jd6 72 168 11 0x301336899286f74b0275a199d3fc38dcb80be587636e5b4d3c6316f5b5ad4267d5ca880a160f0ce854d7b6288319ec3eb324ca3e17ea39e1e937c0823f9a888dd4926d92ef3cc72e4a366dc08d98617b406e63545d2f7c7538089828b892aaadaa61,
 jd6 75 28 11 0x6fa1f18d9a367e6800a6e7e2c08853988aa8581958442f8f0e23320e972ff55f4a69c730a423be60748c8742f7a65c317a7043f9d35f7a6c1e9e45af476c0f7a36505590333c224b13085f87723d440c84a6b30c5c04887a956b78bb482d2fb03a90b204350e,
 jd6 74 56 11 0x13d374dd8df692549035a92f2e4fd09761502fab9353806d7d96cb05dd0b79ab5cf0be0211c29d0b7d6927150ecd3d028bd7789598201fe4c24cceec5fcff2da5424c377d87fb46499d22b1484e3f7b72c38739bb77acab0655ce5e01cd0bf8a3921cbd1ef,
 jd6 71 504 11 0xb71cf407e55ab9900dc5ea87bd0c4d54084bdee545a2a531f2e0910f5ab6716d288f0d1ff81b8daadd003ffb6c265095d5d6bd32710e6a5dcca8ed8d171e0cd364e4d07630e4d4a75124c3dcfcfe590cdfd1e59115237e184c96f154bb5cdbc60,
 jd6 74 112 11 0xf30477f08f5993f101f99275a536fab42000d6cbba9cbeb85f2651030213f1d4c00751cd4a01ff4c24884d24e0943ab320dc342cd3c9d9b98fd25b47c198a5c229dc24b55ab80f7db189c66d36a35dcc8da5340502f5fdaf8ee6a001fbe69581473cc361b,
 jd6 76 28 11 0x40a39016f7ee906f401b63b3c9296ccb4e7d0016996e537c9a4899e1c3b5d84338af0af7b26205838963932537ea187e902456d02a171b3027a402358c67f6820ff746266791292db0ac85959a33ffe666d8c35824453666fd56a8e85a1d0a4cf19dd08cfb86a0e,
 jd6 74 168 11 0xa1e71def8b582bc500c36f9eb4dbfd978f00a11cc4b83a1ef3a2c18cac41d6efef4d82fcff4ff75fe45775777e38f598c851429ba0b4caf5ff56d2a6c9ce27d93d77d19e8c302c1e2222958b1621073ccbd7372929c629e63c1d7001f75ba94861f5c4fc1,
 jd6 71 2016 11 0x2bd7479cc1b7ea0000bdd63cd456aba37818c6879baf515fa5f112942ec7c948762cc3d3c59e5ea34ecf324079f999612c0aacf9accc23822f9ec864ba936f5bc79d5c6ca7fede6e0459bb6c5dcbc09f996a07ba3dd992f829474da35700f4ce0,
 jd6 74 336 11 0x2bf286316dc35c8f00165e6b0807cce65fc0ae956d407143cbff009c9ccd5192278ed03c162c0e4a49a9f4f44828ac13fcbcdb8399201c8326f0efe9926489d8bde46b956bc5af66a169732c655505a5dd531cb41410885cf235f600ce704b4123065d893,
 jd6 72 1008 11 0x76260750374f62800467cfd51aef73e4e02d00218e0c2e7619104077ab5714b71937e1760e7dec1c12198d26b6dddfe2ed55d3673c860cd1eeaa7463fb0cb948a764aa1d29cd77285f4a918925cc5401f918dbb2f20180bed02d0c4fdbcaec306a2,
 jd6 72 1008 11 0x2c4c80b383939830036cc2ea4f16b5bf700ae66aa9e1c828af007dea13c7519d56d1035e6da2a1fd4beb99f93543c41eae73cade0dce764b1fc5a6824f5c0f467149c0b6720485e24132394356ad80b157625c6a9290c8bf80126159e84eeb33bd7,
 jd6 68 18144 11 0x1ce298a6b6c5cc000b8ad4b031ced1901f32611c62faaa3e11577b0984fb98f3343aa31b7f10e71124913016061982c3423b8e55643ce816ab1a8b9e087831d815a79394d674aa0e1ff0da0963c5d3448b8abe3003a41a3d58fc6a47,
 jd6 69 9072 11 0x253d328856c583c018db635be764862008cd78da2279f650f186bae3a55b8ef1c8253a0b5c5eb14883de1acbb456af9fc87a127fca6f3c4631448d5f0915e84038f446c0f2128dd3f1f32432c06a616ce04b4723b001d58fc3e8335f658,
 jd6 69 4536 11 0x9478e21221881e00593b4c8768af50f6178ed21e981deb07c34656003a015015c5c38518fcab54b495134bcf1d2fd9b236dbb8d3dfc6ce41743c44670243c2f89aa035689891f82e02541acc814b401a08c6a4b2ec040625845fd122d75,
 jd6 69 4536 11 0xd1b12805300609c06dd1b2db7e4a4920184fb62dad54898632e2815b2904df78203370bdd61b111a0766293de9fbf96c40888d759197025ea33d4726d78eb6504742b880199f549cb85cfe2f01af66f9c3999f450e02aa2e19d4e783cf4,
 jd6 66 13608 11 0x138205f0a14b9600477ebe0389b8c4ac6d68846e0de2263c5a10e825020ba3876b5fce9a1f0af57f2c4915559db244370dd679b84d317f715c103c8ab226a4cc9dc529b8c8ac6f83f8f0a3c2f66467e9d860041f4be328ad5a87,
 jd6 65 13608 11 0x464edcec9d6c08c1c5673fad83c0b904bfde4be9b8ac44b6d60a0503eadaf545b03408c25edc817eaf3c7cab12fc143097235aa497c0673703b59cc38fcddd67869da6219c4914e200007c47a3257e6be03444c9d146b3771,
 jd6 65 6804 11 0x6845e856c15c1c0257e15f30349eb12596227a4a57d797e7220340009e780ecd45442aabe38d422a484bb3a4b5fa1ea69b84a13773b85cac2b478876aa82d75593fd6008279698a306411873fe462a96a0bed6988e0ed72e2,
 jd6 62 40824 11 0x2bfb5e2123cf19071d6aa5b2f353d07ae91f4d574d523492c591f7bb23121ba0a6339c439b2b7d659cfee9a723a2117771d8ed4354f824e4d7e5a8644c17860435efc546a32734b479a83588001b4516387037437,
 jd6 62 40824 11 0x17e494f126a2b4039b13f5880867c43d995d7c3ae9c8e288e40d695c0b3bd3bfb71e6205bdb87c6d9b570357fd2e6b190ab8d0dd0ac8b467902de4723154777dc1a3e360be1b720e5537a26a0c0f9cce9e9c87050,
 jd6 60 122472 11 0x41d0ee00185e3029e3661d8fd8700cc1fc68ec2c2eb2804e3469b88a2858ded90cd3b91a78e2877c78f45720a133c49fb2a73517d2a65588c044803eaf617071db3ff121109f12c3b18802413b93e521d5f,
 jd6 58 183708 11 0x19e3ecc037b74047ef3610ca14d45dc030d6c765c64a97aba5d9eaa1679d4e394b5d136e8a26e2ea96dc5fb795b7d96a3cc8a70fdd1b0849eb534ae2ff60dbc3a1540d621423a0f40aaf3e7d4fca9e,
 jd6 56 367416 11 0x7c37f5060d21056540a52397141b66c5a241ca2b53496e242bdbe0a796b5b3ab4d71e9eb7351a1c65ce6bdb6eacc837ba00c47bf6db8f04b4297ebd545eb15c4ad375c2e5802f10db8a8ed9d,
 jd6 54 734832 11 0x2121ef29fc2005a2b3cdc367dc6fe685529cd68536e1615238f16983caad77746ae7c5ab141b6def9d04b42dcf1b2a3cb71a789337d3bfd4689609c0175ef23b610a3c0ccc2158bd810,
 jd6 54 367416 11 0x20c551774f3f0587db71c92c806d5637f462d5f517313262c67c289db1ff7e3f67e3a627e30ec1839043d30269ea9a1e91fbd37b1e1380a272e169bb16f67a84f163200c771ddb3d3c3,
 jd6 52 1102248 11 0x51c1bcd9ab803714e45b4b8110fccc17678ee328b87e20ac5164a789a127c628cbed40246eb38c9eb87efe5f8637cc8284975f2fbd0bbac02780dfd31993e61d01e3c83ff8d42,
 jd6 52 367416 11 0x6daf9105dbb0497f3e756478168f2f782477f42d5e60d001f0849215f60ee6fb8b2141bcc9c0b7e478034079581aa51e0f2c083e02cdbdf37bb121c1f071927802702439e3117,
 jd6 47 6613488 11 0xa12bad8b900d7abbc13fa8842d29e95e230dc921d8546c179030163921a0923b7bd5c2d38ce7cc425e099d66e61a59bb62c2b0f83445b4f7f2d80e0866ddcd8,
 jd6 48 1102248 11 0x6085ce0cdf0401f8db9df01387646c023f3970678daa9071292b79ca479ca534a4a8709b00944c3da16c9f5364a988339e056666630ef928471a68020061536897,
 jd6 43 9920232 11 0xf57ee935014657bf8ac8c6c51e4de2490c6fb3d731f9ed96188b1b87363016e24887f7c20898ee1ca60e8283cd46d804b9090667b81426dcff90,
 jd6 40 29760696 11 0x7401c75b04c5da33d817103310cb434e1f5be0839f6c38c9b4edd78d54b1d1fc84917bc4b1bd883a669edfbf10d0912600023ad78b4f,
 jd6 38 29760696 11 0x22d1930005bfdae48c6f65cde145169b11f167d965ff0adb42a5748f5e3f8be389608eeafdd1b1178d60145ba1bedc0ac8bbe08,
 jd6 36 49601160 11 0x68639d304407ca48145b14b3b3ae2b08987234068f79bbdc841897e276c2d68e503cb83117f13fb0e034475801d756cd5,
 jd6 34 44641044 11 0x1bb1a80048bb617457933dea3fa652f35efcaf49ea9994016e97700f9c72d0202ecd75a0bec0f637618408181516,
 jd6 33 29760696 11 0x2d4f1d40e9886582290e4c3317d0efc2f859c1ee01957f50f81f170554e00a1c13aa769fc2c6e1af002e2bf3f,
 jd6 28 89282088 11 0xa547406be699204d7765d682b7b4ef9f0f64850bef961b0a4f0dc54ce2a0e15d4db302d9840,
 jd6 19 13392313200 11 0x109415180c54145ba90899ec27c5453d71fd8684943a1400edb,
 jd6 14 36828861300 11 0x2405d46f65016696d0ff2908a7500a1214096,
 jd6 10 132583900680 11 0x10505b401dd9d24d620af0c005]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step5_2: matSame (sc 486 jet5_2) (sc 243 (nextM prev5_2 den5_2 12))=true:=by decide
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I5 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev5_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den5_1 (FiniteFlux.flow (1-t) u s) t)^11 / (729:ℝ)
  | 1 => fun s => evalMat jet5_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den5_1 (FiniteFlux.flow (1-t) u s) t)^12 / (243:ℝ)
  | 2 => fun s => evalMat jet5_2 (FiniteFlux.flow (1-t) u s) t / (evalMat den5_2 (FiniteFlux.flow (1-t) u s) t)^13 / (243:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I5 (v t:ℝ) : evalMat den5_1 v t ≠ 0 := by
  have E:evalMat den5_1 v t=6+20*v^2+6*v^4:=by simp [den5_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I5 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 2):
    HasDerivAt (jetsP6I5 u t j) (((j+1:ℕ):ℝ)*jetsP6I5 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev5_1 jet5_1 den5_1 11 1 729 243 u s t (by decide) (by decide) step5_1 nz (denNZP6I5 _ _)
    norm_num only [jetsP6I5,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
  · have H:=linkedJet prev5_2 jet5_2 den5_2 12 2 243 243 u s t (by decide) (by decide) step5_2 nz (denNZP6I5 _ _)
    have EP:prev5_2=jet5_1:=rfl
    have ED:den5_2=den5_1:=rfl
    norm_num only [jetsP6I5,Nat.cast_ofNat,Nat.reduceAdd,EP,ED] at H ⊢
    exact H
theorem actualTaylorP6I5 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 2):
    ∃s∈Icc 0 q, jetsP6I5 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I5 u t j 0)+q^(k+1)*jetsP6I5 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I5 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev5_1 den5_1 11 j u s t 729 (ne_of_gt (seg hs)) (denNZP6I5 _ _)
  · intro j J s hs; exact actualChainP6I5 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
def combinedP6Round4A:Mat:=(opPlus (opPlus (opPlus (opPlus (coeffScale 27 (powRight6 jet0_5 den0_5 4)) (coeffScale 27 (powRight6 jet1_4 den0_5 3))) (coeffScale 3 (powRight6 jet2_3 den0_5 2))) (coeffScale 3 (powRight6 jet3_2 den0_5 1))) (coeffScale 1 (powRight6 jet4_1 den0_5 0)))
def lambdaP6Round4A:Mat:=[[(-264544),694652,(-637420),253155,(-44760),(-19420),28800,(-14400),3600,(-360)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem checkedP6Round4A:recTest 6 10 729 27 373248 prev5_1 combinedP6Round4A lambdaP6Round4A den0_5=true:=by decide
open FiniteFlux
theorem trueP6Round4A (u t:ℝ) (nz:1-(1-t)*u≠0):
    let d:=1-(1-t)*u; let D:=evalMat den0_5 u t
    (2*u*D/d^6)*jetsP6I5 u t 0 0=
      ((1-u)^6/d^6)*(jetsP6I0 u t 5 0+jetsP6I1 u t 4 0+jetsP6I2 u t 3 0+jetsP6I3 u t 2 0+jetsP6I4 u t 1 0)-evalMat lambdaP6Round4A u t/373248:=by
  intro d D
  have E:evalMat den0_5 u t=6+20*u^2+6*u^4:=by simp [den0_5,evalMat,hv];ring
  have Dnz:D≠0:=by change evalMat den0_5 u t≠0;rw [E];positivity
  have f0:flow (1-t) u 0=u:=by simp [flow]
  have dd0:evalMat den0_5 u t=D:=rfl
  have dd1:evalMat den1_4 u t=D:=rfl
  have dd2:evalMat den2_3 u t=D:=rfl
  have dd3:evalMat den3_2 u t=D:=rfl
  have dd4:evalMat den4_1 u t=D:=rfl
  have dd5:evalMat den5_1 u t=D:=rfl
  have sums: evalMat combinedP6Round4A u t/((27:ℝ)*D^10)=jetsP6I0 u t 5 0+jetsP6I1 u t 4 0+jetsP6I2 u t 3 0+jetsP6I3 u t 2 0+jetsP6I4 u t 1 0:=by
    simp only [combinedP6Round4A,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,jetsP6I0,jetsP6I1,jetsP6I2,jetsP6I3,jetsP6I4,f0]
    simp only [dd0,dd1,dd2,dd3,dd4,dd5,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  have src:jetsP6I5 u t 0 0=evalMat prev5_1 u t/((729:ℝ)*D^11):=by
    simp only [jetsP6I5,f0]
    simp only [dd0,dd1,dd2,dd3,dd4,dd5,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  rw [src,←sums]
  exact rec_scalar 6 10 u d D (evalMat prev5_1 u t) (evalMat combinedP6Round4A u t)
    (evalMat lambdaP6Round4A u t) 729 27 373248 nz Dnz (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat,d,D] using rec_polynomial 6 10 729 27 373248 prev5_1 combinedP6Round4A lambdaP6Round4A den0_5 checkedP6Round4A u t)
end FluxPoly
end
section
namespace FluxPoly
def lambdaP6Round5A:Mat:=[[(-12283070),54434715,(-102944020),108060755,(-67196130),23312155,(-2469600),(-1392300),567000,(-56700)]]
private def sumSixthRound5Row0 : List ℤ := [(-322356889080),1428584660460,(-2701662860880),2835946454220,(-1763495235720),611804195820,(-64812182400),(-36539521200),14880348000,(-1488034800)]
private def sumSixthRound5Row1 : List ℤ := [(-58951812694320),(-408582804231000),774958616467560,(-162888804073800),(-255979247093640),112849621741080,5295215925720,(-7127686692000),290001448800,150589121760,(-13689920160)]
private def sumSixthRound5Row2 : List ℤ := [4428967280057856,(-5945265844121952),(-14893017837924960),21957625264301640,(-4133229598401552),(-4603215236440392),1892744045730720,(-8163097128900),(-71376829791120),4754446443432,649973600640,(-54164466720)]
private def sumSixthRound5Row3 : List ℤ := [(-21095551290263184),185576053634071128,(-150568730779093704),(-197618578787861280),251458910448863040,(-46915411050267984),(-33092654175047376),12855700074470400,(-299618584644960),(-324814988515248),23245557180048,1570769534880,(-120828425760)]
private def sumSixthRound5Row4 : List ℤ := [(-230889394438226820),(-579583108739483262),2799947533486099104,(-1766331853711500672),(-1352288385072469944),1592347551868698372,(-300303451787944752),(-132437825753289966),50100550251903900,(-1769169064582710),(-859612308166080),61523658559440,2333238566400,(-166659897600)]
private def sumSixthRound5Row5 : List ℤ := [1921610841283187208,(-5402735790578329644),(-6135981933157582716),22166790511932013752,(-12041047687561608744),(-5435812989213853176),6359952306304499112,(-1223327887501533660),(-328854034648314252),126326646524129436,(-5571938690412948),(-1451534886979632),101448611039664,2187411156000,(-145827410400)]
private def sumSixthRound5Row6 : List ℤ := [(-3544175382624181008),36577265525158231368,(-54176192678707660800),(-33861266332555336560),107456349884099173200,(-53209323913396197528),(-13331590587459516960),17133842728491817860,(-3381209900114528160),(-522213766494610176),217524757166372880,(-11029997339626860),(-1620051792488640),109384909068960,1266615221760,(-79163451360)]
private def sumSixthRound5Row7 : List ℤ := [(-10035819851454126216),(-58474210424187445956),299051578885526131932,(-313889231653662078900),(-106886898195676524252),345084893731507100256,(-161625391426310967360),(-18626341234186846260),32224992422580023940,(-6561400453071020568),(-508073574581770248),261529968326976180,(-14511287488630500),(-1194734113508880),77436332355312,414864102240,(-24403770720)]
private def sumSixthRound5Row8 : List ℤ := [62938894727261953296,(-136539616840779283344),(-410258117280689215704),1406923040100619134990,(-1181620800134370868968),(-185265342533717069508),765630344620800787968,(-348348347069159207736),(-7591339908909683640),42858145096772249916,(-9080293162526140464),(-229191862827809700),219631888255210200,(-12876151726719540),(-561299530272768),34747305632928,58926178080,(-3273676560)]
private def sumSixthRound5Row9 : List ℤ := [(-144505742696223019992),789465109986863734644,(-829093132710845043372),(-1649901901539879444276),4279791847486938647868,(-3059624983365861186348),(-96872998177689669036),1196547131371653802836,(-540624869318743348284),23540892998704852716,40042832011279963884,(-8972667786374016660),90059123400371820,126164142341779500,(-7598079012705300),(-152411964390000),8965409670000]
private def sumSixthRound5Row10 : List ℤ := [167183582139337667760,(-1719128266562852513496),4393238163192905698944,(-2934488025645551717472),(-4328560156648985579520),8939863261037529488736,(-5604572311954121642976),301784110068594059676,1319870498626871733024,(-605166028580465060688),54154158984841140288,25453603158317814816,(-6248928763832119344),209057899812182568,47128471224500736,(-2842292037484368),(-18218367184752),1012131510264]
private def sumSixthRound5Row11 : List ℤ := [20153175928503510168,2067051506922422980668,(-9190854745181674655796),14427757130390155989000,(-6623160521375692705752),(-8053401697236052268040),13295450394635088641400,(-7343066035668268040760),804433838363413103880,1012777000253552143368,(-483321120167849333400),58889302063079791680,10111848048747300960,(-2973170912585524560),143425910656216944,10272278159278380,(-604251656428140)]
private def sumSixthRound5Row12 : List ℤ := [(-556461671913803942460),(-476439758167630525866),11487700288098925886088,(-29568646491099831765810),31463306889150950295696,(-9810149780959300163016),(-11384548625062046648592),14476176024446676376242,(-6880074027985295298000),961134764596540009560,523727011730495048112,(-268469041924424731572),38786743531011414960,1868381264164416120,(-909912387178809504),51288211132619454,984937599892260,(-54718755549570)]
private def sumSixthRound5Row13 : List ℤ := [1445280040500038223984,(-4222303980268294953000),(-5562904046262549701832),38385580403007618411744,(-64607049408863023252704),48875664992220956928096,(-9517061933208645646464),(-12868073409953629677996),11908578974146155266796,(-4585702046491485052848),655593588834656473872,176096489672729605824,(-99144946026752730624),15800959246613415840,(-206164969661542752),(-158856058771128432),9344474045360496]
private def sumSixthRound5Row14 : List ℤ := [(-2472482401494537858912),11942949356988675585840,(-13070024007464655816192),(-25782053482701395668512),86671916450007409989792,(-102337924510464735371472),57043563517288784196576,(-6072227289424589205564),(-11706161828462644059936),7704415583767733996736,(-2184593970838327429680),243578531437059630708,42299542856611177200,(-22744129514008250952),3732063951766147200,(-166853132182375128),(-11717799671119248),650988870617736]
private def sumSixthRound5Row15 : List ℤ := [3260419206561860051088,(-20915498186700216667128),43652199155663609358984,(-18312421780819010293416),(-70802965402604168342904),141003978723493696795680,(-122181865395178860236160),52226754516847173345300,(-3092335362284314277484),(-8125899021314880172092),4029401743569441067284,(-783662039768030356440),31709896957586086488,12906721105780929840,(-3121845698799123408),424012054702574016,(-24941885570739648)]
private def sumSixthRound5Row16 : List ℤ := [(-3425791658770007722248),28286049118828234099620,(-79760306718906164407680),91840501653585656853528,2081178195696287581752,(-133031444400529850688468),173324178829843430287968,(-113208736661576456628852),38640970523090262427560,(-2269737185871459945852),(-3876614760250860151752),1637366983247831139414,(-238082544749064229200),(-6758723251688002920),4972897768295786112,(-379547956536382872),12130914003158160,(-673939666842120)]
private def sumSixthRound5Row17 : List ℤ := [2765355360923367823008,(-31296748715144251113456),111455476315760430483408,(-181248501802175020583040),118451515915204466346720,60096923186469431362032,(-185227671537986544141168),168641503330369848745284,(-84555511528437334896660),23665993905816895646376,(-2081822860092777648984),(-1048238697301831682712),442925779772805058728,(-60543309841494774840),(-1660678479581398200),1068168587940196848,(-62833446349423344)]
private def sumSixthRound5Row18 : List ℤ := [(-1370135777542821802592),28674749727433774591120,(-129668009934308019414944),265205259930434682754488,(-271152911896937930253360),82154807920220158139464,134222445818866470952128,(-201152941983995256734424),135826942103605600092288,(-53908528120766811282528),12621478108728336654816,(-1451648787393331765944),(-52331274273915132048),52595045624839572216,(-8470329070344607872),122804809978161528,71751310044419376,(-3986183891356632)]
private def sumSixthRound5Row19 : List ℤ := [(-422338910735341698656),(-21214901093123204009712),130982179002622256944848,(-326556684139802099289952),425960475686081639857056,(-271845528910326642778112),(-13518933680152365624928),185248284627248989854156,(-176538478935972156999348),93031852044746507905980,(-30699126614103639211764),6280179771574562815728,(-765071851024597880592),62999995630224628080,(-5058491154588699408),160967146107573288,(-9468655653386664)]
private def sumSixthRound5Row20 : List ℤ := [2196480363161003474492,11155627303768038201330,(-118189522329928251070064),360196428102516904701236,(-563940632513806731074696),484817391296817503466908,(-162005537976146063734352),(-118652379048753138667850),191799238914149522979948,(-128877890852527773187398),54266498883802420327368,(-15301083942757276154118),2834090378584218800928,(-329799740387009266224),27133554867703913664,(-2214788491309008132),91577878601914152,(-5087659922328564)]
private def sumSixthRound5Row21 : List ℤ := [(-3656433153141261440936),(-926123049073711262372),97683756023560892769964,(-371273608413413915412040),679853434218122740540952,(-709812215271011999643192),389173323989333718469704,(-2931430961351687877360),(-178969760492599326304600),159188264945913642726012,(-79676416306848618299316),26705335641508342965744,(-6273865163994910153200),1013208687923839604640,(-103882862584780407648),6812928135598331376,(-400760478564607728)]
private def sumSixthRound5Row22 : List ℤ := [4764292211530791483344,(-8268094625457026462376),(-74893929889999835154688),369470392581263069027312,(-779718768642324165531088),943690715884949252689400,(-666198611230543267646464),192266770356000955327136,118721576768172632447840,(-174603076113012392231696),106898605734821139098208,(-41229864739089355025400),10879234943051144685456,(-2026158122004132088440),262647742779230062464,(-20426034055574199528),707744140918644816,(-39319118939924712)]
private def sumSixthRound5Row23 : List ℤ := [(-5736733646916088040408),17188898541934452817236,49459988872918200304372,(-356783990561557200879116),867973273989454407852316,(-1191608222779942206380928),998242356067868586566016,(-457074048580623035461032),3088807308134167028656,158422992143283270134996,(-126267618954080230310188),57210283346322945996300,(-17172221803297131371196),3498623409271495078080,(-487204308233104834368),47618015177813467968,(-2801059716341968704)]
private def sumSixthRound5Row24 : List ℤ := [6909485640694183768608,(-28125050276104902185992),(-14237239073267756911592),318851368361939779855442,(-924355559372877496373928),1436663421095513003302780,(-1384723605056270080229088),813334809303896590567596,(-204818744800613739906304),(-98400078935056558435992),129634173869576712254328,(-69843058161829653701474),23871065580262641935208,(-5535417882665641341228),845827570560856818816,(-77788978348462660440),4398486209719254576,(-244360344984403032)]
private def sumSixthRound5Row25 : List ℤ := [(-8536267918254351134440),43594703974025866615788,(-41616460902234662094772),(-227485723239844459575612),898653068802039776945300,(-1616220774684439103162052),1776174495779309080968156,(-1247548693335103117562160),503804632218822308935992,(-26986140586899911605804),(-106818740794806524071532),76129374638965697254660,(-29450241017081997579964),7466152217669699583780,(-1301165510237658562716),150641630448689735712,(-8861272379334690336)]
private def sumSixthRound5Row26 : List ℤ := [10599161296443864592528,(-64598091137987018286984),126626480386016525234368,51089671672882953618672,(-721377409267862991049184),1628641426246348674519248,(-2068605804856590915504640),1687093627427029758405872,(-874059356674423698356624),226424921581967145173288,41462513355298817847680,(-68539511337406464561280),33168383887955792154784,(-9437492820938850416048),1687393427920653285504,(-191002376518512331752),15095344812965559072,(-838630267386975504)]
private def sumSixthRound5Row27 : List ℤ := [(-12734691502048110792280),89221042270149424147492,(-239392682107392964937772),225884336395175560763240,329480758602554108762152,(-1351108597952879980707544),2114667079434665705706376,(-2013611636092332649520676),1247735520007283956945180,(-472189899167744089562516),63169347160458005016316,40332200977499803092240,(-29875688063545996160592),10394308891374650239680,(-2245351337601518628864),291074514658101614916,(-17122030274005977348)]
private def sumSixthRound5Row28 : List ℤ := [14325574420025687544676,(-112570980245791070595210),364548245956609930965848,(-583022596322752035533974),286369345252024358532512,697946519600874730103232,(-1751873443218292495919984),2056423786357124612141566,(-1517222934859410309316128),723881113608943168349832,(-195179573123278229260088),2382773751121867266538,21464524570327551146000,(-9344096062998328650136),2163786806584699328160,(-323237818935114703614),33176672386512528636,(-1843148465917362702)]
private def sumSixthRound5Row29 : List ℤ := [(-14729230542405968313952),128106373437707808606096,(-474942051364409946027312),960310304043901165126656,(-1054152578316688263014016),305291455996910208901760,910980745509436981994176,(-1665501767102147170651416),1525185517194127139176664,(-886436848698459283800256),328617464138625259358784,(-62692246395677288820352),(-5688408848246336165120),7639349711099578522560,(-2304962074424009107008),336688517565756976032,(-19805206915632763296)]
private def sumSixthRound5Row30 : List ℤ := [13576667963612992505792,(-130172997659119305414368),539534771095251708684288,(-1268662882857934214041536),1823546990857045460040384,(-1509060061502105953053664),337659356865594828999104,815838603291941195366600,(-1192033432152143640401344),871256201681137905539520,(-398293686798344052547040),112455808998462487981448,(-14755488992351619813280),(-2056457887841642248528),1484221330052906851584,(-362181662063881983216),47544322753336818528,(-2641351264074267696)]
private def sumSixthRound5Row31 : List ℤ := [(-10982044068691643329440),116774361414766349586864,(-536830774612253354317392),1421053765793873942677200,(-2397253742121290957296272),2638294750658191646697792,(-1763805129605925857286144),401584446754113996568872,501893853609997340091240,(-644948509875918201890904),387894474758866705436232,(-139869636131462135884752),28063245620411820200784,(-1291965577543347530400),(-719216829058988057760),151002725167852104960,(-8882513245167770880)]
private def sumSixthRound5Row32 : List ℤ := [7540923232736785470840,(-90777205762647222130764),465226307700700923198576,(-1372838883530435347278132),2618895162073950801215784,(-3391019730794675062082460),2992344870132410015049792,(-1689384936993701274197112),425024840909627406425904,190070364896991658037016,(-252713478827375545655760),131208965406953965819932,(-39821696944412292467040),6418962233501854645968,17393047442192399616,(-229932099597133188144),40384417787999322912,(-2243578765999962384)]
private def sumSixthRound5Row33 : List ℤ := [(-4117330099851509612592),59149237749285253230504,(-345004538946543411456024),1140267524002089884522712,(-2435070802931239299275304),3576699622370698118136792,(-3708801317577106834184232),2703205724655042096407208,(-1315055098934780794704072),344126199736616302664208,27757382960621450993040,(-66143480574396921345936),29289252371135270592240,(-7405274907118965128400),1233446225208236620848,(-138705230887557302304),8159131228679841312]
private def sumSixthRound5Row34 : List ℤ := [1479148372739411692992,(-30179839664132245321344),211757533952877754471008,(-800805188790307159905096),1922310057192740773344144,(-3168248413960731689351352),3730808645283330530417952,(-3187878373327280729619060),1962301372650417566220912,(-833787894530503343958552),211945369576994115046848,(-10520125628714889648624),(-13234419956832155341344),4569071931110407822704,(-484792685955225808128),(-44687506511047260240),13233008714690977632,(-735167150816165424)]
private def sumSixthRound5Row35 : List ℤ := [5688401356771484400,9860762628250302494232,(-100077441113317873028616),459652784953210633312992,(-1270241088547033837296576),2360797450843787081926128,(-3118892666559911463796560),3013604136932525329454136,(-2153782330618303703852712),1133482106519006529547944,(-427419105000005403358200),106248450651908899711104,(-12165363606129335025984),(-1985710635225146518560),1079456101495401770208,(-177576636090073500432),10445684475886676496]
private def sumSixthRound5Row36 : List ℤ := [(-441292111396001044524),57153294203749007670,29746945448761241494656,(-199587047913710672180040),675569411529478111959480,(-1456322740726984310642436),2182192968947895457436592,(-2370290832601829615163186),1904142231566297233321140,(-1138810251452376917942946),505474005394466972682768,(-164721966190684186858092),38707010728789867611840,(-6340645310486375181600),648088678228345746048,(-19542077469471686328),(-3699434985847045200),205524165880391400]
private def sumSixthRound5Row37 : List ℤ := [260045234953907785272,(-1910109343086862345908),(-1255151915406901597284),56217841284088848704040,(-269702165066750405374968),710030261446889831011224,(-1238444945574853737290184),1536693873498593510294916,(-1401318064174286052333180),950824347647902741445652,(-479009146256363089303164),176388325711719104428848,(-46066594173944527939248),8165797066281476832480,(-945014438877647003424),75117743961040352736,(-4418690821237667808)]
private def sumSixthRound5Row38 : List ℤ := [65048884438197696912,69330058616931138936,(-541044006589367078400),(-10780611149296550944656),80684320173388333482672,(-269346447409911619663656),556265172295154635381728,(-792556264178106055556220),819854772428683330485408,(-631583610734170260936288),365794300276097178976848,(-158624159643452651532156),50492119192265662065504,(-11311010925614095752144),1649445711461142877440,(-137015205341090728752),5986737948488699808,(-332596552693816656)]
private def sumSixthRound5Row39 : List ℤ := [(-255119284514727097272),1891708329840060450852,(-6224660378718778746108),14388848413640664199668,(-36230708228555548484964),98277264542434257656928,(-215164311521014683676224),342441845266132806437052,(-395524444616587889224668),336807958858382077987536,(-214091580404896913194272),102175035969355538742540,(-36543541917957659476380),9660273282621851191920,(-1815257615443828199568),219607386862944647520,(-12918081580173214560)]
private def sumSixthRound5Row40 : List ℤ := [260970792667210759824,(-2461845156336259089984),10414743436309566315096,(-26514362891604087124686),47531463250340463397128,(-70678131676838185822380),101459765258811883077696,(-140951419632293570741088),168493153283058346321608,(-158205506756285289514932),112116893981614804355904,(-58930437755815920368712),22672573167174673782312,(-6294314657138164256844),1245007514731068456192,(-174699996449330912976),17097710607995141376,(-949872811555285632)]
private def sumSixthRound5Row41 : List ℤ := [(-171437546976272977320),1858004167935003927372,(-9208431098925652169748),27630127674510786098388,(-56218282358459969461788),83009853619788597382476,(-94641286657477293156852),90158007782077071669684,(-78249855699613836905868),63853500306925337738004,(-46272153744569680238700),27280262220909748753716,(-12203437919248406393676),3917164383318746517300,(-845083166902666000524),109488539002765543632,(-6440502294280326096)]
private def sumSixthRound5Row42 : List ℤ := [86815027882473606864,(-1012207910603144122728),5515420869625112729856,(-18566684574701799124800),43050189828718706728896,(-72674394753287315223360),92265740465235982834464,(-90087118142657070045924),69114522223738931408640,(-42947577081436359115008),22645257943017858517440,(-10652861075442967288512),4516023276316938596112,(-1630067363123832369720),456136772952407010048,(-89332897859756581536),10733708744158437072,(-596317152453246504)]
private def sumSixthRound5Row43 : List ℤ := [(-40892129993978033688),480247589973647311236,(-2682155793653472702348),9439213916022418421208,(-23362248951001709831304),42966811817072056505160,(-60512489044294372035192),66328912184305404127104,(-57011490707962576016448),38475345556510752266784,(-20314184483417668391520),8325484844952751238880,(-2616602420994347157696),618984738601291744560,(-106438144737364160400),12219842905739633268,(-718814288572919604)]
private def sumSixthRound5Row44 : List ℤ := [20276706909714174252,(-234838355306105552526),1295148409427406961080,(-4523830227981461953854),11212956741200053016592,(-20913619147285414512168),30335807427833931473808,(-34857351613635755839074),32016013622548308701136,(-23561934053669222049864),13855917739105540221120,(-6465276532743458858496),2367772688832046258896,(-670644431734662299448),143970915205578031776,(-22644230008104146142),2408126083721562204,(-133784782428975678)]
private def sumSixthRound5Row45 : List ℤ := [(-10058988291728275728),116927204444507880216,(-645097397195438095752),2246992609481890548768,(-5540450343738772807584),10267876205220620637216,(-14806988432288720776512),16954509289834429259652,(-15578177092348027167108),11521144866219871204080,(-6833268942400511480016),3215012731255984561344,(-1176028575491245639680),323267571981715416480,(-62969892802959744864),7766010250783509456,(-456824132399029968)]
private def sumSixthRound5Row46 : List ℤ := [4689910443609171360,(-55102116250397658960),307073516490647410176,(-1079416231702838261280),2683035056529134912160,(-5006966670580261957200),7264745709491723916384,(-8369092003086119394252),7747615268156667757536,(-5795953856320446521856),3505679580802810469904,(-1707397486455008195964),663569350660948520880,(-202587364122268100328),47297792055540046464,(-8037324935779281336),896684635113181488,(-49815813061843416)]
private def sumSixthRound5Row47 : List ℤ := [(-2053189059231602160),24361349969643037128,(-137087904905133818040),486502453459886438232,(-1220407072508619269496),2296930373021011031712,(-3357180193198136999040),3887933292981950006916,(-3605513090691568714812),2686028685070661849556,(-1601959639819745975580),756792989576135472168,(-277634671098238252584),76468988096191758960,(-14914750542317572752),1840653375482147904,(-108273727969538112)]
private def sumSixthRound5Row48 : List ℤ := [848144996648313480,(-10159270448693510340),57709322035910367840,(-206748488204502808176),523732689660327551784,(-996154337339921490300),1473511271928680585952,(-1731369601887239296548),1635859305821916990792,(-1250105614194284558316),773190809904643030296,(-385483609648603616274),153484100803993241520,(-48004427477154635496),11461618485173312640,(-1983027093207083064),223531047861838416,(-12418391547879912)]
private def sumSixthRound5Row49 : List ℤ := [(-329930304451246656),3989886570123605280,(-22873170147865227936),82654242332699787120,(-211015825011337787568),403983741899879918496,(-600300302097754088640),706394657615862916980,(-665195629191940187460),502801471494338720616,(-303938862071871646872),145334219863717438632,(-53872461894579983640),14960931206569144200,(-2934879159738523896),363278202368858928,(-21369306021697584)]
private def sumSixthRound5Row50 : List ℤ := [120418056752964768,(-1470980852203231152),8519205913097118624,(-31111873907011176888),80335924275287654064,(-155782020123682907976),235026548289264541824,(-281855176459487387568),272063544257947815072,(-212652039238228829232),134698487588061661152,(-68854763715691049208),28126177482462511536,(-9020214111230511336),2202972263352008064,(-387914509137517992),44158013413767792,(-2453222967431544)]
private def sumSixthRound5Row51 : List ℤ := [(-41055038875867392),506313651115346688,(-2958231788426021760),10887300723256850592,(-28288066014475391520),55075619664407543904,(-83164553512933719168),99367536507227980092,(-94928601239825439492),72721674986349274380,(-44500136815150637796),21509717595000955632,(-8046207824610717072),2250544701296476080,(-443674011700247760),55057068427590504,(-3238651083975912)]
private def sumSixthRound5Row52 : List ℤ := [13029883480979316,(-162536926549372074),961065610992695376,(-3582983406577580460),9445281319558884744,(-18703198136896501788),28827861888691292112,(-35344197639841009878),34909057651902025284,(-27946806202653546978),18147129368160612456,(-9514854942646181310),3985901927020756512,(-1309113297699690672),326412440114556096,(-58379288968070532),6702090257807784,(-372338347655988)]
private def sumSixthRound5Row53 : List ℤ := [(-3808835108837784),47942730932391684,(-285659456574403404),1071145005283641960,(-2832815218581539064),5608240168452680088,(-8602410248839171368),10430345743103923848,(-10101000573569253600),7835183350508944980,(-4848552859483215036),2366594169020424720,(-892499408666306064),251211488079926880,(-49737902135039136),6185713049320752,(-363865473489456)]
private def sumSixthRound5Row54 : List ℤ := [1026718755089328,(-13109966562646296),79340583742301952,(-302743546828483824),816927567585747408,(-1656304300984189752),2615032313828956224,(-3285972435679389288),3328374223621849248,(-2734101360274184208),1822258971880490304,(-980468150841613728),421052255048504016,(-141451819141056984),35945469402111360,(-6518509896656520),753867892769040,(-41881549598280)]
private def sumSixthRound5Row55 : List ℤ := [(-247647819925224),3185270157096396,(-19370886280300116),74043110354809932,(-199356344988501852),401285688764190912,(-625048126075535616),768637238593836384,(-754019135346402072),591717081409147188,(-369950049283902444),182176597752047028,(-69204203690552388),19587793791944160,(-3892930427628576),485077032781056,(-28533943104768)]
private def sumSixthRound5Row56 : List ℤ := [54649923193152,(-717547612002984),4465216269522792,(-17519499848256210),48612904315629192,(-101361253418803980),164600234945836704,(-212761782072978516),221694569352693360,(-187307206428356784),128328133324124664,(-70894492363738386),31197850158237336,(-10708283449804500),2769005152996992,(-508385333538936),59174560848816,(-3287475602712)]
private def sumSixthRound5Row57 : List ℤ := [(-10054026168984),132346335924180,(-822374371219212),3206490018018588,(-8791707603067956),17992491264693540,(-28449762236022204),35463769929142632,(-35216195192983728),27936975503869740,(-17632510548386580),8752815779922396,(-3346733339746020),951980753945340,(-189832314562884),23693799556224,(-1393752915072)]
private def sumSixthRound5Row58 : List ℤ := [1706180701680,(-23255751871800),150190328433600,(-611301064222800),1758630357096480,(-3799151943456240),6386865590750400,(-8538584000020200),9191640064748400,(-8011754504895960),5652563272352640,(-3208271478400800),1446191261424000,(-506604423729600),133116021924480,(-24711942727080),2892739651200,(-160707758400)]
private def sumSixthRound5Row59 : List ℤ := [(-191510078760),2585386063260,(-16437948426900),65432610243000,(-182764451829960),380275179724440,(-610214947622280),770668475276700,(-774179493387300),620396900143020,(-394989537442500),197510727894480,(-75965664574800),21704475592800,(-4340895118560),542611889820,(-31918346460)]
private def sumSixthRound5Row60 : List ℤ := [22097316780,(-320411093310),2195000133480,(-9446602923450),28638122546880,(-64966111333200),114287322386160,(-159332702642190),178251688692000,(-160912660791960),117159973567560,(-68365415231190),31554968361840,(-11269631557800),3005235082080,(-563481577890),66291950340,(-3682886130)]
def exactSixthR5Sum : Mat := [sumSixthRound5Row0,sumSixthRound5Row1,sumSixthRound5Row2,sumSixthRound5Row3,sumSixthRound5Row4,sumSixthRound5Row5,sumSixthRound5Row6,sumSixthRound5Row7,sumSixthRound5Row8,sumSixthRound5Row9,sumSixthRound5Row10,sumSixthRound5Row11,sumSixthRound5Row12,sumSixthRound5Row13,sumSixthRound5Row14,sumSixthRound5Row15,sumSixthRound5Row16,sumSixthRound5Row17,sumSixthRound5Row18,sumSixthRound5Row19,sumSixthRound5Row20,sumSixthRound5Row21,sumSixthRound5Row22,sumSixthRound5Row23,sumSixthRound5Row24,sumSixthRound5Row25,sumSixthRound5Row26,sumSixthRound5Row27,sumSixthRound5Row28,sumSixthRound5Row29,sumSixthRound5Row30,sumSixthRound5Row31,sumSixthRound5Row32,sumSixthRound5Row33,sumSixthRound5Row34,sumSixthRound5Row35,sumSixthRound5Row36,sumSixthRound5Row37,sumSixthRound5Row38,sumSixthRound5Row39,sumSixthRound5Row40,sumSixthRound5Row41,sumSixthRound5Row42,sumSixthRound5Row43,sumSixthRound5Row44,sumSixthRound5Row45,sumSixthRound5Row46,sumSixthRound5Row47,sumSixthRound5Row48,sumSixthRound5Row49,sumSixthRound5Row50,sumSixthRound5Row51,sumSixthRound5Row52,sumSixthRound5Row53,sumSixthRound5Row54,sumSixthRound5Row55,sumSixthRound5Row56,sumSixthRound5Row57,sumSixthRound5Row58,sumSixthRound5Row59,sumSixthRound5Row60]
end FluxPoly
end
section
namespace FluxPoly
def prev6_1:Mat:=boxedJet6 94 18 66 6 [
 jd6 31 10628820 10 0x46df80060588008e84e00a04639c222a6e5af8665d239e84dbff222d447186945a0d6393ae,
 jd6 38 3188646 11 0x144d700005f0dc00038b0014009b74c37c073f03693183c2f03a05c112a07178c596b1de9958608ae288635e250d22be870f,
 jd6 43 708588 11 0x890b200008f125140011572e3cb00b7029aa661780ff7ba403e84429a4db71608fd297ea9fef5460082bffa7aff3de280faa9f918bb7242b6,
 jd6 49 177147 11 0x68fc4c600005b9c3c85e001dbd45f0d5013543df67480118165bbcfb4550648e9199683b5d789f780108d7f76c3884efa9d8748e0cf7b221c90c102ff597730476,
 jd6 47 2480058 11 0x2ec7399c000a7f389f780252a7c3a0600b457d002ee148866729ee4b2bd668d7a20372a7734a80d002e6ea025f452083a250715f415a52f581c8a523e7889,
 jd6 52 413343 11 0x1ce6028b50005af6b0a15c00131741c707d01dcd34f9256f0b4b8c0eb496c001cd6c42c38760472f69bd94b8270515149c50452c8d4f6af2289d97de56718313b968556d998,
 jd6 57 39366 11 0x24e6479fd880006815214f0a600aa7b9bc1a7f702e8ab26841d8c006ca373d323834b4addc2b2c6ac6c628eae76857b4256c44be3109ac6bca9fcf6a13c257e1b6a1378806824ae753276f9d6,
 jd6 58 59049 11 0x31618fc9cd0007fac08296ecc01bdd57c2a8e1e005f7b1297012bc33730e1c375e972cdb6cd0184f2c007a8a4d615c9dca9d18b91251593e92acb1eccad4f8148ac1e11207640996ad01ed5867f,
 jd6 61 13122 11 0x3f464ab10aac003b7438c39ada00044659a6bc037903a4e0dc10077878a696d719520c9e830675c764aaf0f6f7ea4d1f5bed72feb21427a5cf3014118490c6972fa046335b13732c5ec76630878764da5e16,
 jd6 63 6561 11 0x1737bcf91c0a800169c2749c27818040950d5b7087350539e10a83a108601263f9910719638cb0cc0a556d5ec23d3284cc0b74d9bba6ff6f53fa579e10f3a5ff363bf7268a6e0dd6088aa2d4420e553abbabcba9f7,
 jd6 63 13122 11 0xc2338885a4440020636e31196a18061bae7bb2b231c03305c79addfa88e0ea3052f7eb13a5512b1980dc417432374274e6a92f225d3a77066749b6c57ffb48e9160a4a1c02303468d7a843abb80dcfba02eb2e345,
 jd6 64 15309 11 0x151a1ebd33e1000c74ed1b0ec3d4007f72e24d695a67001e60cc95df6ba00dcf28cc5b1b89762f5e5dc17ea5c7c30fa3b66e71cd9a3a8f39cc7125aef768c5e94926854ae8673077734759fc19e014689a0ddaf648c6,
 jd6 64 26244 11 0x5e02538df220000d384839e0048f003ed3ba790b13aa01cd1ba2595c04c80f07e8efbf424d5d1781d40abe0d96ac34d122cdc1134dc4b702b8ed0c1890578bff80d42bc180e80f81d0748d32c9981ef3de1778c6b2ad,
 jd6 67 4374 11 0x13902f4ba9eac4003206ad591cb95a000066bcf3577da16030603710185d879e1804cd79c87202dd020be274b182974443b8961102e31567a7cc0036b4da0a1be208be9d92f3fc987ee534927934f742a8d593d73c325382da5b8,
 jd6 68 2916 11 0xb4779cd485f220009d8f23901c2f6300207fdd81fe09c1f025251b511110f0080131cd801a71c73052e385500669993f339e1a60d71bae1a834a40184c46d07467af1db1686fb81ed59857ca414a568c6de8fc2746faa5c2f106c01,
 jd6 71 486 11 0x1a1171cac722a94002f6a1fdda28947e000d05661e8c84a19100a1a6cd28f481f7201c34cea39df524963d3455715b7f4b670a04f0ed873d3d5f339df520bb10b9793a053e0f4fbf11f74b2961e023fa3355198cf31f6f8f738c80dcf8b701e0,
 jd6 70 972 11 0x6b0cf8a816ae4c00210f2540699b02bc042ee984e21f1f68607206e009ef96edebc9d6911f6d4038fb427adcb20472d9b5911e904b63387f3a547ee1117194b9924d406c3d440d723565ed257fb48c0dfa931ad2b78063f0ad362fa4fb39b,
 jd6 75 54 11 0x4c24a2d27666467400d38b2f831d5556a600f195eee451c1277e90acb1c95359b1f00520524307cb72b9f4b5bfd65e7d307664f360fd8222db187d1f5098966f5c994fc31c7f3ce219f9913571a4475f74d2a1b0a2b18940ebb46b978373947e0682d5e4028,
 jd6 73 324 11 0x1faf1870a848e3e80154f1ce61db0f2a8605c16f467cc12b09200e0a3d046cb415751594ca1ca6f858e1435b9020d0c4020942763be1158d0144a235bc9c6815354e9a936d1f9ac5663fa87123274199bd0d3d41a87e8778500002dca4273552ae77cc,
 jd6 77 27 11 0x351239a50c5b3bd2c0211051891ff5082d7008289b82b51c7f4ad891139e500e6d01e030d814750bad4e4f1f50f814a75df15e9b5f9c4a60849c9e0ec523a1f0d4dc976fe22ddacd6b3a01fc9d3a1bcc651915f0c90a55703871724011d1ce0b448873409f121db79,
 jd6 75 162 11 0x119daed58d0ef55600282b0b23b290516c7823eecc6fc7392ef72a108225a71679c1e394e3e58eb58a09e93c1768381ac79fa94bd2bec1a02337b8433991e31678a5fbfaf81013d38b00d302d95fd52692e48cc503a350d38f214c0f00318dcd050ace96e5ea,
 jd6 79 9 11 0x23606b4394945cc1f4049bb9b92296268de9603ba384ac419f3a954e517bd32016937b2b194a0433746b9a87e0e6ef68c350386a6a3dc83d3253c00ae4faa9b947a95c6cc4645d6c6462ba20d0def17da71bdeb04104756834417e85708121d039984913960c9d287983167,
 jd6 75 162 11 0x32d2c61d6a33c3748060da8069c024a01298467c482c4ae046ca3817cc1dcf6fc822f658e28e497ede254890bbc8cd95d0c7be92f1f68e55dde8c465757cdef1bcf4f308029e6cfcb3d0cf822f55ea85c7291c4099100738b1156f35204dbf4b0656922742f6,
 jd6 83 1 11 0x2f53ab3c549d70f69a4052357ea2addb80415b20352ab61e48dc7195b4350e67f89d4dc3ad5ef2fe000b01391067986aba4add061fa22e20ecdc529be7c90100705ea36772e29ac903cff9816edeaebb825e70c7e862b19bfba6ec6601a312851585e46c66c8803b882181a59246d58a9f,
 jd6 76 162 11 0x190abebf0501b884c013b474b058ddc4110f05870b2d7c6e60715820846b775ab58cef50cf0ee518706535be578d150fb11d3a32e4d5ee5c8b48ddf760be9cb36af70d077ddf73436066c81d28d8610a639a082050e0665099649f9eb333073b020f32442744bba,
 jd6 80 9 11 0x2252af3b95036851d101822fee837fe0d4df140592c0700c7e1162dea102adbeff5638d0dc7f90258fffd08f762ccd26e4783805b4c57141239f77a6acd14f94b8b192429e68489cadb318d53f60370299a8743436cf40aeba1d812742f30858fae11c0a209d373e0638daf0c7,
 jd6 76 162 11 0x218b49018d6cccb3a014892d3470b854626b036ee07db5d3a9e02d4057eaf99d19d1c6939832ea2008929713699817873b576ea28e85a25c84b0fad5109856d03d9319c147c01dafddfd50234444ba153faa3aab82868ec6bf767ebb20d70ac96562c74d4d45396,
 jd6 78 27 11 0xc55fc26518b4e1cf901903e3fdec3b87a7710073d44144839fa173231422ca32ca9a45eda2fd71d19ec1f67a0ac4162a99275c0001adb15ca2e0badb1e91ddd6f16a5a17344629fc03396660a1deb91354d4dcbd6a45f519a98811afb63923f4048e9004c11322bd5b35,
 jd6 73 648 11 0x1c3ef56d54db2a9c00544f91b2ea4535d5e04ae07fc8ac6d4162125b49482683d85b8dc3c1f229b3a8b59f37a6811e1787f4888254483b3ac3edf1674aa98bb964c700f45375ee2bfa3e4389380e8381b4203563f1b0adad1490e31e7922d3829debbe6,
 jd6 76 108 11 0x1ea68f335a1419d8500592229424d1c4897c0466efc86932a5889521d129b227ddab4c1bef417f3dc78b12d311c9c250c1bf1914018759676c1044efcd9d60d940ff8e7e3f6f874ab573b0e4e073696dc4f53edfd6552b1bab5ab6d7265c1143d12d9eded4c8db7,
 jd6 73 1944 11 0x3e4ac09f6816f6c80044e7000a0b534fb8048d0a7880f7b5152f0959a0ce872e1ff01404e355c28bad995b6946e650691df8d5344e6cb9c715b144a0587849076d1343bc158f34fb61583527f6bf0dcc48a608ec562fe3fb90260c67228ba5ee0fca3e,
 jd6 74 972 11 0xc2ac9d829bfb9a10028748292e0b5bfeac06614393a61a3541ea02a260955f6a024433c346956e88a66d5005f438c62d3dc8397855822755219106b19ecb679aeb1704cea4eb17e418d5651b500aa27490f214457761da4d08c100110ba1aa4e1903eaff,
 jd6 72 2916 11 0xe2980cb5edaef8002078886b3d2597e0002c61c2f540a4494b0704a8e645764bd22f2c22c50c240a93ef9c7ba874c9bcb7a1901bc492cd8f19782d7f5ebb667afe960894791f6868ebc07dab9f7c9e1e16683548978c062b03199a6e19d4e68d56,
 jd6 71 4374 11 0x3b10e103cd2cdac0094e019f0ac823fc0164aee7d3b1569a7714f217a3979b85d0009e7a6d132a81c4be0eb6297bd22f32fc1f4748c6bd55059e10e19c09e59122aa52bee10b935517df6fdaa6a6457d59d6d1cd1f645200be531899a9c9cc9f,
 jd6 68 26244 11 0x79e934e5814fb400aaf5dbf3397eb7f06c9a866aeda9528c23a5369c5d687ac336bc494129f078ca84c7e2b48b1806f5083e88aa11490e3a39fca622b06f1e08bcd0f42af79e41dfbc98340b7653c846b24ba5f0001f2fe7dc26ccfd,
 jd6 71 2187 11 0x285aad697267313c05fb28f258c0f5cb006025f6ccb3fe837893402d2bb45f1c19fe10c3d917d3bb200ada75f32b2f3a605dc1ee6cdcec3afc645e1437839fa36dd3473d1da051c56fa12568563eec0c0c45ae0a52891dc00714317b11f5f91d2,
 jd6 68 13122 11 0x21ad94c672a52e802234211122220a4f0e9b776048a6d362236890fdfdf2f8d5677aa74f5cd7d3d1d42ac4173cadfd82c093957578379d800d4304a009e5052a81d96f0f864fe37dab625c4013fdc148635a4a3000b237067d4e4152d,
 jd6 68 6561 11 0x40db5a4860c5785039adde0f9ddda57c15953aefceae7fb8d46f6465a5673f94108cc7adb13523edb33ad8f30cefd82621388275b4c71302ca79b36e9fba7680e9c3d00a63ba7c217c40aad00c7857bfcb157d9c0059561b4ad239967,
 jd6 66 13122 11 0x1942373217f2eaa04ff4ea26fd4ecd8c6a8558b89b7517884e326a4058a0ae31e2df28557c5c4551a9da1d6d0fd62062cdd1063745898b5a643d171f2de5b98929c71ec7617206a3c5e0c1146ecf1bdee76c0aed6cdb53d0b08e,
 jd6 64 19683 11 0xaebabcb6ac40e507c3ba64cd036b3c258784260cebcae9664381971e653990b1d53f304aa3a017d910eacb5a8b2f30ce4a020a3da2dba3a3c8b3c99f8378f0662713233357ea07290f7b16ab12ee100773e302c690efbf,
 jd6 63 39366 11 0xbf9909a0430b900fe248429428fb78954f417c9401a4e34d60ed27b1bb51ed03bcf59871b394a6bdbf87676c2c35d912b3355e6c1330987bbbcaf872332eb2f08f4b29c19bd87da39af9580f7c582729d1b9092b96e,
 jd6 64 19683 11 0x312a004cc61bbd02156c1d4ef5318c0a8b0c5761df32fd214aed209368427048f189b2ccbe857373103854b37e1f1882be87e6178629cd685abb9bd35a20d83761dac0b8139871117d742511403454027aa5ce5f06d9d7,
 jd6 59 354294 11 0x61645a1e2db9808bec0829f882985d4285e857dd8c25cde6fd3aca90ea4418cb7c4a51c9f1df9651c5aaf5c2964d97b36c6ca636ebba20d23abe634e050d4da37403bf27b712bda7b8109b644dcf1352,
 jd6 59 177147 11 0x6f37bee5152840a0a17b749b3aa069d5213b36d44f29ce1bd4ee6f8c0af844cc3572c8c601360becc67e564284ead1a86663561370dbf9c509506049b2c03a3f4dc3a73addcd8d400010783a0f8c0d91,
 jd6 56 708588 11 0x3a6d521b6f800297d17af4062f0d69ed8252834e29a62dfca603a75637128ce018967cf215e7d656db812fd5d9a07b7c5ea48ffbad6be72f29cad5b595a80e6b4e4324d917020ae57ebf9fa6,
 jd6 54 1062882 11 0x12f0a3d31c1503544ee24e9870445bffef83e3d34c5b7af082a41b3746613ff9e39d787c12dd60628a9468fdb532777051bb77ce8c0ecbd9508e1f6d1206dce36473f00a287e7c89e17,
 jd6 52 2125764 11 0x45c258b63c2030c0a6ef1fe30f8ef65ceb9c02fd0ec33973b762342bb42ae3a8d71303b85ab391744c1609c1469f2f58edbd0f346b723ec13aa0fe0c1a92eb2302393b5046dfe,
 jd6 53 354294 11 0x2d9d735eae940fd4e020b33f8282bf2fe6a5f13d61ccecc89c83eb354fb7168beceddb201d08016fdd44f8d668f8557bb15af23820d38200d31f7c4f2315db210c00582da45c825f,
 jd6 48 6377292 11 0x424b41270c02dc305ba1af0e704d964b062be767a014cf5943d05068e27f5722b9e34f81be30f71f1a5da2284b1c2f2de23aa800640dc1c9de41c701e7d817ae18,
 jd6 46 7440174 11 0x15f9e4e60503c386c95f704b7d65352e9390846f0fc41cd31080fea7a39ac51c1d029764dc06f237717e4126400e83ebe7513b11506ab105e00989e057c97,
 jd6 46 2125764 11 0x1b6d11e99a04ad5294bacc5d67e7d4a98464483de1e8e35d2b7020fec7e28fe91f9f272119c9e269046a56fbf1d18111e91aa814c65469c57c0b61d885f20,
 jd6 43 4782969 11 0x108fa91bcc1662b3e4a40ddb7b3cb0152c8fd6f2e14b128115497a1d6de02a274a4fba766ba5d814ad240a006338e4ac5e615ac43c019b03f2429,
 jd6 41 9565938 11 0x281fda9200d877b90de21699de51631c1edc0cbb197872121a2b4c34f07715ad836e786255ad26cf979f9df6a903778a49bfe03c12b40f6,
 jd6 40 4782969 11 0x5e7d239103eef8777413382ef56938b067213070021f7ffb9b82a8d5689a595928db6c83b27ff033c00f7ce90f12a9f6d4020630a617,
 jd6 35 28697814 11 0xf7391e8149c10d18c9750af84a3e0054f2512c22eb2c8f04b9e49e07d148d24ceaae863ac4cd84de861b5814d4de0e,
 jd6 31 100442349 11 0x11b2ef41730b160df29b0151174fa13c09c51f61fef286a0ee56b93307be08a7a145c4f7d2b801503d1f,
 jd6 28 200884698 11 0x662c4043682f14609a63b7852f7437d8a9f8a4cb9c80b906ca9647331bb6e0ea765b01eedde,
 jd6 21 4519905705 11 0x3c74136982dd2d416783e9e8ea2cf14516d6ee1c199ce439ac803bb7,
 jd6 13 99437925510 11 0x48176384513ce9b5679ee8e7a1204ae04e,
 jd6 10 149156888265 11 0x10505b401dd9d24d620af0c005]
def den6_1:Mat:=[[6],[],[20],[],[6]]
def jet6_1:Mat:=boxedJet6 104 20 71 7 [
 jd6 38 6377292 11 0xc57d700026d1440008a3c234017a114efc097445863286bd72500bbaa59e5996a403217fb0d3b5c260dc1375070e2e8610a7,
 jd6 43 4960116 12 0x16d72e00003d379a00015097b1200224f11ca300cc35a6d061cfd8a3c37055c8b1308cb188bf39f85dc125068eac311dc86695ae65c58795190336c37ca8,
 jd6 48 2480058 12 0x9c9f0000005eb09fd80006a2c0d52f00257844043d02f7c1be12d0056486c7dd15253fb3332cdb6f2ff88eb988101db3f20270d8da2580850b55b85c3cef581aa72930834e,
 jd6 51 2480058 12 0x451aed10000110e7caf5c001937f3ff54804b74c5cf6da014ae2b2ad8e21bc0bb6990784d84e4bbb75660496af50c9958cfadc30a841671dc82ff29a4b136b83c524a1115c901314e319,
 jd6 55 826686 12 0x596e0b3be00017dffd94234005cffba9945a001e2837580fb90456157160d20e2b82bb56d0f2a0111e4794300a04c77226cd0306fa48179ad0658c0e44581d8b30a3a7c748ab6fd4618737c671ad3b24,
 jd6 60 118098 12 0x9c74c3725d00020b93bbd2dd200062e71777649d00eae4f9ee3ac5d05f6780fceeec700184aa3738f0f184b713040c59842f77cafe0dbe0ca505bbca928083ff9ef9a89ef74fdd5c1427abc40381d2681a7f82ba06542dc,
 jd6 62 118098 12 0x140b5861324000011a5944f1cbd002050270670cb4c046cce4f41c0c6000687ac234867bc067354715675eba53acd1c4984aedf10b29fadd1f7ee99ce16c43de12683d3df3ea07422aa77304029b28d4c72f0c08c66ec8a1cba901,
 jd6 67 13122 12 0x19e771fc71200053217fe1ff2bc4008886658b86323e00095ea542bf72ea00623910bbe6109c42282c05d6dd75575383391005a792f25944150d6f9fa1c499f382dc7e11966ed80407543da35b2beee88199ee42a7a5321eda887c134e3223dd7b6,
 jd6 65 91854 12 0x2af74e1a284f8002371235a36cc90000c65c552a94890039f27623cbc1a9b08cccf78e1a03d68016e5ec2a0f17444173a79a5b421c817f3cf41db66ef9ffd22217b46d41069f6874a23084568696cedc8a90614a2b3e7900851cc4d03f8c4d0,
 jd6 66 91854 12 0x351701fcf4cf0000005db1e7170c300453f9cd66b8816c087bfc3ec224ed5400da10bd4874195fc8d89faa86d26b60f6662f9842e18329f85bdcc697d88408ade940fe4cd61b717cff5bcbc20b7fa0a1c1dada31a828e8fa1c731f0bcf1faa862f,
 jd6 69 30618 12 0x5b64237c82ef8001fb28059e5e554c00ed929011ad21bd000f31671bd4767d6105fa6955b2705d6a78f90fee244828bea0879690eb42160b04d6ba9272829bea34319d7877f37902158fbc322c5162c63e4ce4ccc3985db13d4a5ed8e393639f9877e12c12,
 jd6 73 4374 12 0x1875e964d51de180020dd515b8e52d1300064eeaf9996365f620136ef2ef841623c5506ded8a00a36c41fad07cc52d9e50b1504d5452a252b73a721eec4af4e4ffeda71ea586fa8588ec57d7e0f50bfd8634722bf8ca44c6dcd2dc7111be57fb67ac428d3495bbcffa28a29,
 jd6 73 4374 12 0x41ab56e5a4e1200002ae7571a47067084001eaa7f28f9546966040ec8510b0aa86baa099fceda7e1edfa30b8013b2ed65875c109bd7b752c9570f8dbe861a3528cbd7dbad74085596bde4900147eefd04e77cef47572f9d907a438fd0f84ac89382c62a84094ea727ecfbac,
 jd6 76 1458 12 0x2726cff86f2dbb900014a3d7320b6af2f6001bf2e052b845aca46013357ee84b2c1c5d1901e419705cf4d487888108f6f49dcfd2d5af4048ac59cedf1ee2ba67d56be5e669483888934e25e44eb1fbbe1bb2da68cb262a9277e934cb1948cf7209f40af45f3d00299473e3b06d84ac1b,
 jd6 76 1458 12 0x2a0b1f336e3b8300000920f2ba3ac7da16002e44e5cb7250dcc3b00c8d0a436280a312dc04e171bbff5f63669502a85bc8205389be87fd650b77e14145942722429bc83fab1994a3c761a67b73e63b6233af287dff44f7a18b02226e10434337152eca0fd1fdf09e68dbd2712e54931d,
 jd6 76 3402 12 0x13238c1c0e7a715000021a7ffda3299c4d0004eea5ec828a8c008009756f7e754218861c077d1460dc3576997011e74f5eda277ea74c8e2abed8d5f54e9654c091d827cf74fb043346598bde682a411a57fd2a8743465087ec7700025f0b50903420453e7a58e0c0a5ae545571b99a82,
 jd6 78 756 12 0x35e3bbc998eb59800011a926b699afec59b0043dba2ad30d2e85d200bbdabfb004fb6bb57f10efad42f3a64838bec0b236962eb8cc1af8af3195e3c2603b43c227d81c700a6c66eefec75dd0e3fcb1e107ae9f4e05bde4832712f374e6bfee21723bb75f2971c619a505b8b8949ddcb35272d7,
 jd6 81 108 12 0xa2d45308d1e3ddad80086f478abb2a8966b900343f7d1c190bd853b0e0bc41c3159ccfc4f1d80175f094873ae661e47319441e15db4b5bfec247b04b65ffd2e94c1b06d0416939b4d88f171ae198cfec301bf862dc5d8accf920eb387d10e73581845f4ec24be9c92aca400375634905a487520086beb98,
 jd6 83 54 12 0xf10834241b1e9ff80002e6f877b1969cab27fc03c3850c2a577d7f83c002a513abec3645db79cd10fc59ca68f1c727f0ec601f98966d4ec8338a897449b723f1ef8e4f14c8579c099cd46a9de2b0f09dd4785e4145d337cec5358be04940f51912a1caeac130bd1f2fdabcf02f9a55e407297badd06144b1ed92d,
 jd6 83 54 12 0x24b63e7c7916db907e0065ac4bd5e355a2624000720001cc95be410061a8422e2fa23d0c7c68d85612dee0cb840f5e76a650a0a3027ceeeb4299a005a92dd93180b9197d8d9b7c5197e7874afeb2efb94bb6dda6d65c921dcf17a5083c6977096fc65e94f8250ec374669b70a8417015086adf3cc9fe3ee6b4d4ba,
 jd6 85 18 12 0x3a0c944a10569f545000242652c14b7c4dada24408eb400fff6a4fe901198117bdd7ced556ee996e650ecd9ab5cabe48fb0fb640518af63b785b2644c8421670ed33539407743e8e3f2413f4ba0fb7a3a17308447e172e3e5afdf260b38f94bb970020602e4fd4c2d4bc2cd43a7699fd3def3e8102e11eda3b76908fd9e3,
 jd6 85 18 12 0x6cc7e0adceee67e576803d4f06b46a6deb240e080d71739facb89dc2b99da164843daff2310ab90e120c4d7bf1f3086572a6c3f90287515dc9eec32e3165e0ae6693c72d6db3bba8b957a42d3763634c1c4e29b407f0efaf868bb2c6ce7b1a552da72169c3ab1baa58b61d805f97f9d4087e9ce0beb4b5ab0763f625ba7c,
 jd6 86 14 12 0x769f1ebecf93f6a27c001e678c32251b863c653102f703854e0cef6d3b0bd0206eebdeae7a0b3daec3702dc2c0e3dd788799e7840a8eefb054586ab5f4f2ae754698eafd8a403522264e08c9569e778f4b94de7c82757c53d49fa2d8a9b437c98a2cc744f95f7f655fef1be499f73d32b5b00f0dc00be67a3137aece604af0d,
 jd6 89 2 12 0xa0f5c919a987858feac804af4f96bb39f78e3e44f80cdb2cf17cf6270c78d9b60d6755f4cf3da02ae847d8066ab3094259a9948eba131fa63cfada2ee98462365a623e268011e4d569be82a99054421aea26f8e031f2ab71d661c5b6c37dbfa010748142d2148eec54a861ca07806795300154a7b6c46a418a05a79b6fc55956ebe5daa6,
 jd6 89 2 12 0xe446590081ec5dfd27000600dda6ec1fa46ead176c0e17436fc8f50b2380339008a3a603d2acd06580d52b14cf5ca76d6a0f8679a797b020e615e8da4e1ee0c3182adc84486ec3c3ec037bfff13f77545412315caf64c520bd1307b3a2d082dd2f4179c6f716fccc88d7dace544c80a2c8d994b2328210d8b0084604fad4c3168fe9ac0f,
 jd6 89 2 12 0x1283a014e19cdb7b0aa1806ef854f4a855a55f7e4f00d05c3ba3778bbec3d8c96014a52c5fb4f61bc4bfffb2847c0a500ffff3a35c55841753f8432ff7e06a14277f095dc368a18fcf4065c07cf140b7303238d74376ef2d1ef3b1f7d3355ca3283a6dac8396ab41a7f3c753b74d0b121e6642102e3f9aef92e0cc4c81ab90c3c47a4f8f0,
 jd6 89 2 12 0x15ccb73c9bd6e95fb9300070e012e3c66d047f11fac08cfebc034b44bfdcacc30103191ea510c8316493cb63dcb12a244947660c3c607ce9f1626f9857b4c47417caf3c581ccccbafa9ed9ec967d1f32d5eaf45bee5c9d8a6b08af77b0b63bc6b84cd444b24a0560a369f2fac8e8cf27602cf46e5a7852a3af011e5f308f8462c09f267f5,
 jd6 89 2 12 0x1704d2de4c5ba1b315d18060f19b02c402007334fb0018022bfee90abc6471f8a21a8a369f724f1c6503d414f8697e126a94bb63c5d9350eb42a4013383d975807a6292e1de5e6b2f003f5a9445df92a1f0637716454785ad8be918bc6b3bff680a021e2995f24b127d15e481341137acaf92cf2e127f29d4921641342cb53738e9cd9b52,
 jd6 87 18 12 0x97eb84a823fc9098600006f38c124023422e76f94036fc03b20f8b8c7a796d857398ea671691792e963e26225360264672ddb7190e7505520709648569bbcb003a1d766fbc57816ff70c7ad7841ffb1c2d6b2e7d63599e7ed116ae47be9910440e39226b048724fbcb41df4a1d1717b0128504e9c1d202b0996d0310cad0f3ffbb,
 jd6 87 18 12 0x7669d83361ebee74bf2001c3905b73eb67def07d80740df567fbfad8b17fe3063d1949ba32cf4119fd59209c803e98eecd41a9d9703571b2a0fbf9ae74c5ec3cd92d960af19620690a2bcd653a187befd7160eafa2ad0f54b047edc142487eb83096a1268224b8a2003aff8a9b1db1b176088022358f828b84a5ac9ae5849074a4,
 jd6 86 54 12 0x2f238a934ad672dfc400045d13c6537663e47852018e56e0d8061f199aac4c1d64f7ff73ee358c8eb8c0baafaf4f496866608903c3761fce374010561a1f81594a7c95707d8e9ff418f2980fc24d5d5da8f53f4d9a4dd9b51148326451653616fe5033262ef8c91d754f1a29dbe518226ba1c91f000acfce20fc47305baf4e9,
 jd6 86 54 12 0xeb3875873de61e3ca400897afc1b6e6bb860bb1016c3a7eecdf330f9d0c00104e91d1d40a51201d5a303b6d0fa2fed839499a094c91b4f128149d5f1d0dca8a005d43d5dbaa9c63c9c72205ba3739a9fecbced16ab7da624f41cfb43bbb7dd518c3b94a3ca3998a636014d80b95d7396b3c34afb406babd31a3e0e7ebb113e,
 jd6 85 108 12 0x79e4be82711cc101f8010b94c1c3e2daccc544002f40f7f0b7eac089443e0212e035ce53daa04247b152eca769d43b848a0dd029636561950432e575186ea6b3a4c44abb365559701a14081ac64a2425273f119c31cc1f59de40a7c0ea021798ea239a8008dd8a0743621f684329ca447f00e8012fb322740b19f01dd77,
 jd6 85 108 12 0xb3015649e128d26380006742fff043991ef0c3c016676dbaa96416bcf2c60d6ad3e313c2eeb5a1a7424327ebb668b51ef85931b36ac856a8fe72507e7472c029934f63b438167aedb7888edc0b9033d1c0e06e7aeb8016234fad8953f1896135135e07fbac3169eb818802e762b18ea45e7166008e478b906474991f3f7,
 jd6 83 486 12 0x3d188c11201d46b0000251fd2fd9ac0ecd27dc0571e37317067f6fb738050fc9f2ddce47db1a3f527dde821a537422c74e20bbe59ee87445f3201e5f62cc94f6bdb518f1ceeca40e6b72b3bbd90a950a2f47f717eaef9c99400dd2026ead8948cdd2e74ac3ec01667af0a4efbe18c5fc005508c4577a2272d2ee6,
 jd6 81 1458 12 0x26ac090d3563871bb8021cb10f51e1413c5aa00ba294e7951b1ccb14ca20b614fbb8db5e1b0ad6358dc77c6b8062c11926b685ff89670ede4516a8a33d60bbc57320e0e51c6e1579b3b2a1a239eed203174a11d1fbc280f7765832f7635c1338fe5bccd00c72cdc1c97192887b5c01deae63488291281935,
 jd6 80 1458 12 0x925c2ddfafd999c2000c3c98106c3e5fa88b506bcdfa10ca8913822a41fea5962c0032510e2715a956f0869ee4d5ab418a14a621ad336a483cd57b418440b18f7a0e1ac0075bf6f02c99d1ff979b720e5b004364c48225b60075231cbbfa37774ac0607379450feeed356795301449a619a896ec69054,
 jd6 78 4374 12 0xfad5c90905b9f24b40471fe831f7f22c270208694368f275c9cd4fb48b030b8e2dda7592dd256846cd7b70682db13be17b71d361759608fc787d4d3b991db11e625c5cefd19877ed5872ecd78007cb8a86c0334a6e80438a8ee47634b9bc816105c78928ce2b0746fe20025812f564e0bcf4d03,
 jd6 77 4374 12 0x1fee0803d33a9760800fd6d7ab35510017334349f7deaf81e0a37c985fb0ca0d6d5b41b90af6847e89c3682fd04d38452a578a832433bc8a95a018ea3d189d3ddea083adc4b25490d43be8cb0e208e18067add43737860a67d694aeba3888c0059cdd9f43676a3fb1e0118d9f8203e34c39b1,
 jd6 75 4374 12 0x6ad1d5dd8103206d20bbab644e5a438180b88a3983c2133d3efdb9b7abff283977de9dfd0d5af88dc39bb3fead23ed66e93d7ede3586b7a858a43cc4cc75f4b279a75dbd62bfa0f7454414a8c1c6d51f2d461fe3cd17e013b8b9faae8056fab5151fc2a8dbea829aba51c107be16996,
 jd6 73 13122 12 0x637df1cbeb30c1b0027449f648679a763ec6845c56cc39e3dce10988e13ae95689f8b9b8856d3ab988d118d28505fa567efc5579ee3e4b8850d1807d4a998114b24b7fcd849e11dd86259cb70ed9b56e283005bae51738657f9ac9c8cf7a880e4965dd00d47a7689e22a2c1ef,
 jd6 70 91854 12 0x44bb0d653a95ecec0c6d7d128b55043c40f6cc8188ca745e60cb16cd8246698c460c571c1ef8233261fa7e2115e6a0d0c2ab9f0bbe69c1ab46e2a7c776c235e70628597acebe2daf9384f4f5fc6db31bd96b6c1a264d423aaaa6e056be29c5c14042da9846545070,
 jd6 73 13122 12 0x207ef869243cb93000b5a1360f1f53b7a6c1d19d42631a4d6a7f02fa33c2d07c291765d39ffdb4def673c0f283765427c96bd38e5b468ba697296c705729995f9a0812b8fe36c49d83e350512526c5c1b4201dad18b96da9bfc2c484090bcb84db9341004684ad5c068f2fab1,
 jd6 71 39366 12 0x17517a16c3f7357602318725f39ae6e4d0198da28a2cbe928da8bf127a5f123c0c43e3ea667ca668f481c82ec46b38e9969f40eba8061d5c8899e12b44ccf065182645486a06660c0940c16ae63b26589cc65c1947f35d902d4f478053bfc049c80a5e8a6edd29f47a2,
 jd6 70 39366 12 0x1cd2ed3c7a37ad0005dd9277fc42a270508f31abe2a2e502890855e116f52b024561534744c7da399c86e245af1bd44c94b832fb4c318f14ce7c0d94280d220dc2d5507fb963ac0ee2b64b2b5980a70a0de3f40663df50ab42182b269f568d00522fa760a639c93b,
 jd6 69 39366 12 0x2427fe17d80db4c80e970d64026254e582b0dbdc5811f9e8324c5dccbf43adc39065a700be3664844d4bcb4ea2b9467c38ee82d416e5ddb164c152b3c8335d5865af262663751dd77565828c4958ade284c379b6ed82e723216eae5cb11e02f1461c921bf0ca4,
 jd6 65 354294 12 0x23be5b712468d800e0355bef23612e4282fc1236482d0c845a93cfb2365d373515e283bef0e20684392182452a7e1ff68f1fa1c115abd2c923511933341ce3c95d878a06a9ef7b2c14aa2db39213251bc2d1d2863d8063ec002dce43917b120cd,
 jd6 61 2480058 12 0x29b711ac711208102d2e65b502a582e1b124fdfc95ae4fccabd59d813445d6969ac0acf22acde88e2a2f403d6af6d2458d83e656b526587887fca88a6c978f1cf41f61397e19f71ca9fcf8033b0c81bd7342aa033e3a4b82cc946,
 jd6 59 4960116 12 0x28ce834060ac003f0eebefc91dac2cce05f606aa941356b54b98b3d275a4e768588110612c47d968aaa8caed823171e98f0b050c3a8d11a7130b670dfb6b2d12ea05a112283b5aada43069e77ef824ae00c128053afc687,
 jd6 59 2125764 12 0x2c8721d61e0c6044654449b49d7030541d8fbc09b794c016627395e186068f17b7fbfd673f03676090259f301e996dd4532d9d501b31cddd65646bfb161bb76b7ba5df3cbbfb93d5483246f02c32d88580c7b0977124398,
 jd6 59 1062882 12 0x27411596e768003c034ce5ae323c2a3625a5ab5550120b18b592707f15378a99b14cb461130c634d796ab86951de922c1a7f648b3e46ad8c8cb35bfa7c9e5aefb804fb19b1eaea1acc2a757a70a7fa8400a7dadfb44c1ad,
 jd6 58 1062882 12 0x2104d11b539bc0643c85e42759008c1c9da2cac1d47717c6f33471b64481224f39eb8d5c140926d2b18ba865bbc5e6ea26fdd6b6a1a3e1493c4a1caa4b8a4d16c7fda0690a1c594087998d7983db84042af7fd47943a,
 jd6 56 1062882 12 0x33a001b617600270c556550ac50d98d8422f38442e0f714d48a361699642a3207c18ac77b027b2f987cd8d9cf0166560b35b3438ac3b1b7083c35d28762030530df7a2a8810cc1a5e7c3431c018f98206cdc4b,
 jd6 52 7440174 12 0x2c5ec509c75021446b1f37ba0b7ee14a818f526ad13721278a581ca449a60df8f1bd5c95c868a9a9bbbea2e5b934ba4544c95c5bf2061f28551274aff00946ce0a51b7604cb6701418a5505d8c,
 jd6 50 7440174 12 0x3c6895fa3400b4ec5b40fb50f9958226ba70d16d3329757776f57a6b678c302983bcb2905e3b141d284393141e5920600f7a8efe4b37100d0b1e72e824f0da4c668e2840069c91b21d49,
 jd6 46 66961566 12 0x23d20ef54406a0ef139e6090dcd12546c787db6a266843e78989e685b4bdd1f510e8033183da1edb8fd1e318804429ddbb813c735f2d39fe0077f213f1734039c3c770ee,
 jd6 47 9565938 12 0x24135902400357f682670c248e4be6ffc0f32d5da7d1344758382c960dbd61b1de4fe03482d83640374456f90a814429087d57603980ae5d12ec1dc7eca1c4400723f9b372f,
 jd6 43 28697814 12 0x385cba76605246a3c730377582149d96c7facb9946582c5ffcdf42ce445e502ede287cc2ccfc13a623aa6190561023651a644b1ad029f2b89b0b809fa2b3bf0,
 jd6 41 28697814 12 0x34181f7001321a7c26c33d09b66f055673b10d95f547cb9384bdf83163b6c14c3272e92bfaf075cd5ba9d417c413261142a0c2742f639f00253cd1005,
 jd6 36 200884698 12 0x3c7d82b02b72f5840e6cb44b92eba0bca266af43335a120830dab8c3d7e299b388966e5db87fbdb26b1402fc09cca7bb50125ec96e,
 jd6 31 1004423490 12 0x40dd0005e6a3843f5b50619e063d57286f95169712d7f40a918857c053e96a418bc057e64fe42c907f600a70e13,
 jd6 22 99437925510 12 0x48a40ccc610afa4d467672b29ec3ed0c79f8693cd261ea049ed3e09ddfc04884,
 jd6 16 894941329590 12 0x3002290b84254b51d07ff592147a0549281def078000dd,
 jd6 11 3878079094890 12 0x20583795c5bb14a60bd646e3801a806]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem step6_1: matSame (sc 19683 jet6_1) (sc 6561 (nextM prev6_1 den6_1 13))=true:=by decide
end FluxPoly
end
section
open Set Finset
namespace FluxPoly
noncomputable def jetsP6I6 (u t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => evalMat prev6_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den6_1 (FiniteFlux.flow (1-t) u s) t)^13 / (19683:ℝ)
  | 1 => fun s => evalMat jet6_1 (FiniteFlux.flow (1-t) u s) t / (evalMat den6_1 (FiniteFlux.flow (1-t) u s) t)^14 / (6561:ℝ)
  | _ => fun _ => 0
private theorem denNZP6I6 (v t:ℝ) : evalMat den6_1 v t ≠ 0 := by
  have E:evalMat den6_1 v t=6+20*v^2+6*v^4:=by simp [den6_1,evalMat,hv];ring
  rw [E];positivity
theorem actualChainP6I6 (u t s : ℝ) (nz:1+(1-t)*s*(1-(1-t)*u) ≠ 0) (j:ℕ) (J:j < 1):
    HasDerivAt (jetsP6I6 u t j) (((j+1:ℕ):ℝ)*jetsP6I6 u t (j+1) s) s:=by
  interval_cases j
  · have H:=linkedJet prev6_1 jet6_1 den6_1 13 1 19683 6561 u s t (by decide) (by decide) step6_1 nz (denNZP6I6 _ _)
    norm_num only [jetsP6I6,Nat.cast_ofNat,Nat.reduceAdd] at H ⊢
    exact H
theorem actualTaylorP6I6 (u t q : ℝ) (Q:0 < q) (H:0 ≤ (1-t)*(1-(1-t)*u)) (k:ℕ) (K:k < 1):
    ∃s∈Icc 0 q, jetsP6I6 u t 0 q=(∑j∈range (k+1),q^j*jetsP6I6 u t j 0)+q^(k+1)*jetsP6I6 u t (k+1) s:=by
  let S:Set ℝ:= {s | 0 < 1+(1-t)*s*(1-(1-t)*u)}
  have op:IsOpen S:=isOpen_lt continuous_const (by fun_prop)
  have seg:Icc 0 q ⊆ S:=by
    intro s hs;change 0 < 1+(1-t)*s*(1-(1-t)*u); nlinarith only [mul_nonneg hs.1 H]
  apply FiniteFlux.linked_taylor (jetsP6I6 u t) k q Q S op seg
  · intro j s hs
    exact smoothFlowRatio prev6_1 den6_1 13 j u s t 19683 (ne_of_gt (seg hs)) (denNZP6I6 _ _)
  · intro j J s hs; exact actualChainP6I6 u t s (ne_of_gt hs) j (by omega)
end FluxPoly
end
section
namespace FluxPoly
/-- Scale every coefficient directly; the matrix stores the two variables in Horner order. -/
def scalarSheet (c:ℤ) (P:Mat):Mat:=P.map (fun v=>v.map (fun b=>c*b))
theorem scalarSheetRow (c:ℤ) (v:List ℤ) (t:ℝ):
    hv (fun z:ℤ=>(z:ℝ)) (v.map (fun b=>c*b)) t=(c:ℝ)*hv (fun z:ℤ=>(z:ℝ)) v t:=by
  induction v with
  | nil=>simp [hv]
  | cons a v ih=>simp only [List.map_cons,hv,Int.cast_mul,ih];ring
theorem scalarSheet_e (c:ℤ) (P:Mat) (u t:ℝ):
    evalMat (scalarSheet c P) u t=(c:ℝ)*evalMat P u t:=by
  induction P with
  | nil=>simp [scalarSheet,evalMat,hv]
  | cons a P ih=>
    change hv (fun z:ℤ=>(z:ℝ)) (a.map (fun b=>c*b)) t+u*evalMat (scalarSheet c P) u t=
      (c:ℝ)*(hv (fun z:ℤ=>(z:ℝ)) a t+u*evalMat P u t)
    rw [scalarSheetRow,ih];ring
def monomialSheet (n:ℕ) (c:ℤ) (P:Mat):Mat:=List.replicate n []++scalarSheet c P
theorem monomialSheet_e (n:ℕ) (c:ℤ) (P:Mat) (u t:ℝ):
    evalMat (monomialSheet n c P) u t=u^n*(c:ℝ)*evalMat P u t:=by
  induction n with
  | zero=>simp [monomialSheet,scalarSheet_e]
  | succ n ih=>
    have F:monomialSheet (n+1) c P=[]::monomialSheet n c P:=by
      simp only [monomialSheet,List.replicate_succ,List.cons_append]
    rw [F]
    change 0+u*evalMat (monomialSheet n c P) u t=_
    rw [ih,pow_succ];ring
theorem evalTakeDrop (n:ℕ) (P:Mat) (u t:ℝ):
    evalMat P u t=evalMat (P.take n) u t+u^n*evalMat (P.drop n) u t:=by
  induction n generalizing P with
  | zero=>simp [evalMat,hv]
  | succ n ih=>
    cases P with
    | nil=>simp [evalMat,hv]
    | cons a P=>
      simp only [List.take_succ_cons,List.drop_succ_cons,pow_succ]
      change hv (fun z:ℤ=>(z:ℝ)) a t+u*evalMat P u t=
        (hv (fun z:ℤ=>(z:ℝ)) a t+u*evalMat (P.take n) u t)+u^n*u*evalMat (P.drop n) u t
      linear_combination u*ih P
theorem eqFromHeadTail (n i:ℕ) (P Q:Mat) (u t:ℝ)
    (H:evalMat ((P.drop i).take n) u t=evalMat ((Q.drop i).take n) u t)
    (T:evalMat (P.drop (i+n)) u t=evalMat (Q.drop (i+n)) u t):
    evalMat (P.drop i) u t=evalMat (Q.drop i) u t:=by
  have K:=evalTakeDrop n (P.drop i) u t
  have J:=evalTakeDrop n (Q.drop i) u t
  simp only [List.drop_drop] at K J
  rw [H,T] at K;linarith
end FluxPoly
end
section
namespace FluxPoly
def combinedP6Round5A:Mat:=(opPlus (opPlus (opPlus (opPlus (opPlus (coeffScale 243 (powRight6 jet0_6 den0_6 5)) (coeffScale 243 (powRight6 jet1_5 den0_6 4))) (coeffScale 81 (powRight6 jet2_4 den0_6 3))) (coeffScale 9 (powRight6 jet3_3 den0_6 2))) (coeffScale 9 (powRight6 jet4_2 den0_6 1))) (coeffScale 1 (powRight6 jet5_1 den0_6 0)))
def partialSixP6I5 : Mat := (monomialSheet 0 1 jet5_1)
def partialSixP6I4 : Mat := (opPlus (monomialSheet 0 54 jet4_2) (opPlus (monomialSheet 2 180 jet4_2) (monomialSheet 4 54 jet4_2)))
def partialSixP6I3 : Mat := (opPlus (opPlus (monomialSheet 0 324 jet3_3) (monomialSheet 2 2160 jet3_3)) (opPlus (monomialSheet 4 4248 jet3_3) (opPlus (monomialSheet 6 2160 jet3_3) (monomialSheet 8 324 jet3_3))))
def partialSixP6I2 : Mat := (opPlus (opPlus (monomialSheet 0 17496 jet2_4) (opPlus (monomialSheet 2 174960 jet2_4) (monomialSheet 4 635688 jet2_4))) (opPlus (opPlus (monomialSheet 6 997920 jet2_4) (monomialSheet 8 635688 jet2_4)) (opPlus (monomialSheet 10 174960 jet2_4) (monomialSheet 12 17496 jet2_4))))
def partialSixP6I1 : Mat := (opPlus (opPlus (opPlus (monomialSheet 0 314928 jet1_5) (monomialSheet 2 4199040 jet1_5)) (opPlus (monomialSheet 4 22254912 jet1_5) (monomialSheet 6 59253120 jet1_5))) (opPlus (opPlus (monomialSheet 8 82759968 jet1_5) (monomialSheet 10 59253120 jet1_5)) (opPlus (monomialSheet 12 22254912 jet1_5) (opPlus (monomialSheet 14 4199040 jet1_5) (monomialSheet 16 314928 jet1_5)))))
def partialSixP6I0 : Mat := (opPlus (opPlus (opPlus (monomialSheet 0 1889568 jet0_6) (monomialSheet 2 31492800 jet0_6)) (opPlus (monomialSheet 4 219399840 jet0_6) (opPlus (monomialSheet 6 825811200 jet0_6) (monomialSheet 8 1815151680 jet0_6)))) (opPlus (opPlus (monomialSheet 10 2366236800 jet0_6) (opPlus (monomialSheet 12 1815151680 jet0_6) (monomialSheet 14 825811200 jet0_6))) (opPlus (monomialSheet 16 219399840 jet0_6) (opPlus (monomialSheet 18 31492800 jet0_6) (monomialSheet 20 1889568 jet0_6)))))
def fastCombinedSixA : Mat := (opPlus (opPlus partialSixP6I0 (opPlus partialSixP6I1 partialSixP6I2)) (opPlus partialSixP6I3 (opPlus partialSixP6I4 partialSixP6I5)))
theorem fastCombinedSix_e (u t:ℝ):evalMat fastCombinedSixA u t=evalMat combinedP6Round5A u t:=by
  have D:evalMat den0_6 u t=6+20*u^2+6*u^4:=by simp [den0_6,evalMat,hv];ring
  simp only [fastCombinedSixA,partialSixP6I0,partialSixP6I1,partialSixP6I2,partialSixP6I3,partialSixP6I4,partialSixP6I5,combinedP6Round5A,monomialSheet_e,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,D,Int.cast_ofNat,Int.cast_one]
  ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x0:matSame ((fastCombinedSixA.drop 0).take 8) ((exactSixthR5Sum.drop 0).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x8:matSame ((fastCombinedSixA.drop 8).take 8) ((exactSixthR5Sum.drop 8).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x16:matSame ((fastCombinedSixA.drop 16).take 8) ((exactSixthR5Sum.drop 16).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x24:matSame ((fastCombinedSixA.drop 24).take 8) ((exactSixthR5Sum.drop 24).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x32:matSame ((fastCombinedSixA.drop 32).take 8) ((exactSixthR5Sum.drop 32).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x40:matSame ((fastCombinedSixA.drop 40).take 8) ((exactSixthR5Sum.drop 40).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x48:matSame ((fastCombinedSixA.drop 48).take 8) ((exactSixthR5Sum.drop 48).take 8)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sparseRows6x56:matSame (fastCombinedSixA.drop 56) (exactSixthR5Sum.drop 56)=true:=by decide
theorem actualSum5Eval (u t:ℝ):evalMat combinedP6Round5A u t=evalMat exactSixthR5Sum u t:=by
  rw [←fastCombinedSix_e]
  have E56:=matSame_e _ _ sparseRows6x56 u t
  have E48:=eqFromHeadTail 8 48 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x48 u t) E56
  have E40:=eqFromHeadTail 8 40 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x40 u t) E48
  have E32:=eqFromHeadTail 8 32 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x32 u t) E40
  have E24:=eqFromHeadTail 8 24 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x24 u t) E32
  have E16:=eqFromHeadTail 8 16 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x16 u t) E24
  have E8:=eqFromHeadTail 8 8 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x8 u t) E16
  have E0:=eqFromHeadTail 8 0 fastCombinedSixA exactSixthR5Sum u t (matSame_e _ _ sparseRows6x0 u t) E8
  simpa only [List.drop_zero] using E0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem actualRec5Check : recTest 6 12 19683 243 20155392 prev6_1 exactSixthR5Sum lambdaP6Round5A den0_6=true:=by decide
open FiniteFlux
theorem trueP6Round5A (u t:ℝ) (nz:1-(1-t)*u≠0):
    let d:=1-(1-t)*u; let D:=evalMat den0_6 u t
    (2*u*D/d^6)*jetsP6I6 u t 0 0=
      ((1-u)^6/d^6)*(jetsP6I0 u t 6 0+jetsP6I1 u t 5 0+jetsP6I2 u t 4 0+jetsP6I3 u t 3 0+jetsP6I4 u t 2 0+jetsP6I5 u t 1 0)-evalMat lambdaP6Round5A u t/20155392:=by
  intro d D
  have E:evalMat den0_6 u t=6+20*u^2+6*u^4:=by simp [den0_6,evalMat,hv];ring
  have Dnz:D≠0:=by change evalMat den0_6 u t≠0;rw [E];positivity
  have f0:flow (1-t) u 0=u:=by simp [flow]
  have dd0:evalMat den0_6 u t=D:=rfl
  have dd1:evalMat den1_5 u t=D:=rfl
  have dd2:evalMat den2_4 u t=D:=rfl
  have dd3:evalMat den3_3 u t=D:=rfl
  have dd4:evalMat den4_2 u t=D:=rfl
  have dd5:evalMat den5_1 u t=D:=rfl
  have dd6:evalMat den6_1 u t=D:=rfl
  have sums: evalMat combinedP6Round5A u t/((243:ℝ)*D^12)=jetsP6I0 u t 6 0+jetsP6I1 u t 5 0+jetsP6I2 u t 4 0+jetsP6I3 u t 3 0+jetsP6I4 u t 2 0+jetsP6I5 u t 1 0:=by
    simp only [combinedP6Round5A,opPlus_e,coeffScale_e,opTimes_e,powRight6_e,powerM_e,jetsP6I0,jetsP6I1,jetsP6I2,jetsP6I3,jetsP6I4,jetsP6I5,f0]
    simp only [dd0,dd1,dd2,dd3,dd4,dd5,dd6,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  have src:jetsP6I6 u t 0 0=evalMat prev6_1 u t/((19683:ℝ)*D^13):=by
    simp only [jetsP6I6,f0]
    simp only [dd0,dd1,dd2,dd3,dd4,dd5,dd6,Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_neg,Int.cast_natCast]
    field_simp [Dnz] <;> ring
  rw [src,←sums]
  exact rec_scalar 6 12 u d D (evalMat prev6_1 u t) (evalMat combinedP6Round5A u t)
    (evalMat lambdaP6Round5A u t) 19683 243 20155392 nz Dnz (by norm_num) (by norm_num) (by norm_num)
    (by
      have j:=rec_polynomial 6 12 19683 243 20155392 prev6_1 exactSixthR5Sum lambdaP6Round5A den0_6 actualRec5Check u t
      have eq:=actualSum5Eval u t
      rw [←eq] at j
      simpa only [Nat.cast_one,Nat.cast_ofNat,d,D] using j)
end FluxPoly
end
section
open Finset Set
namespace FluxPoly
open FiniteFlux
noncomputable def seriesP6D6A (u t q s:ℝ):ℝ:=jetsP6I0 u t 0 s+q*jetsP6I1 u t 0 s+q^2*jetsP6I2 u t 0 s+q^3*jetsP6I3 u t 0 s+q^4*jetsP6I4 u t 0 s+q^5*jetsP6I5 u t 0 s+q^6*jetsP6I6 u t 0 s
noncomputable def centerP6D6A (t q:ℝ):ℝ:=q*(evalMat lambdaP6Round0A 0 t/2)+q^2*(evalMat lambdaP6Round1A 0 t/72)+q^3*(evalMat lambdaP6Round2A 0 t/864)+q^4*(evalMat lambdaP6Round3A 0 t/10368)+q^5*(evalMat lambdaP6Round4A 0 t/373248)+q^6*(evalMat lambdaP6Round5A 0 t/20155392)
theorem jointTaylorP6D6A (u t q:ℝ) (Q:0<q) (W:0≤(1-t)*(1-(1-t)*u)) (dn:1-(1-t)*u≠0):
    ∃s0∈Icc 0 q,∃s1∈Icc 0 q,∃s2∈Icc 0 q,∃s3∈Icc 0 q,∃s4∈Icc 0 q,∃s5∈Icc 0 q,∃s6∈Icc 0 q,
      let delta:=1-(1-t)*u; let C:=2*u*(6+20*u^2+6*u^4)/delta^6; let B:=(1-u)^6/delta^6
      C*jetsP6I0 u t 0 0-(C*seriesP6D6A u t q 0-B*(seriesP6D6A u t q q-seriesP6D6A u t q 0))=
       centerP6D6A t q+q^7*B*(jetsP6I0 u t 7 s0+jetsP6I1 u t 6 s1+jetsP6I2 u t 5 s2+jetsP6I3 u t 4 s3+jetsP6I4 u t 3 s4+jetsP6I5 u t 2 s5+jetsP6I6 u t 1 s6):=by
  obtain ⟨s0,S0,T0⟩:=actualTaylorP6I0 u t q Q W 6 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T0
  obtain ⟨s1,S1,T1⟩:=actualTaylorP6I1 u t q Q W 5 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T1
  obtain ⟨s2,S2,T2⟩:=actualTaylorP6I2 u t q Q W 4 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T2
  obtain ⟨s3,S3,T3⟩:=actualTaylorP6I3 u t q Q W 3 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T3
  obtain ⟨s4,S4,T4⟩:=actualTaylorP6I4 u t q Q W 2 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T4
  obtain ⟨s5,S5,T5⟩:=actualTaylorP6I5 u t q Q W 1 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T5
  obtain ⟨s6,S6,T6⟩:=actualTaylorP6I6 u t q Q W 0 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T6
  refine ⟨s0,S0,s1,S1,s2,S2,s3,S3,s4,S4,s5,S5,s6,S6,?_⟩
  intro delta C B
  have h0:=trueP6Round0A u t dn
  have e0:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
  have c0:evalMat lambdaP6Round0A u t=evalMat lambdaP6Round0A 0 t:=by simp [lambdaP6Round0A,evalMat,hv]
  dsimp only at h0;rw [e0,c0] at h0
  change C*jetsP6I1 u t 0 0=B*(jetsP6I0 u t 1 0)-evalMat lambdaP6Round0A 0 t/2 at h0
  have h1:=trueP6Round1A u t dn
  have e1:evalMat den0_2 u t=6+20*u^2+6*u^4:=by simp [den0_2,evalMat,hv];ring
  have c1:evalMat lambdaP6Round1A u t=evalMat lambdaP6Round1A 0 t:=by simp [lambdaP6Round1A,evalMat,hv]
  dsimp only at h1;rw [e1,c1] at h1
  change C*jetsP6I2 u t 0 0=B*(jetsP6I0 u t 2 0+jetsP6I1 u t 1 0)-evalMat lambdaP6Round1A 0 t/72 at h1
  have h2:=trueP6Round2A u t dn
  have e2:evalMat den0_3 u t=6+20*u^2+6*u^4:=by simp [den0_3,evalMat,hv];ring
  have c2:evalMat lambdaP6Round2A u t=evalMat lambdaP6Round2A 0 t:=by simp [lambdaP6Round2A,evalMat,hv]
  dsimp only at h2;rw [e2,c2] at h2
  change C*jetsP6I3 u t 0 0=B*(jetsP6I0 u t 3 0+jetsP6I1 u t 2 0+jetsP6I2 u t 1 0)-evalMat lambdaP6Round2A 0 t/864 at h2
  have h3:=trueP6Round3A u t dn
  have e3:evalMat den0_4 u t=6+20*u^2+6*u^4:=by simp [den0_4,evalMat,hv];ring
  have c3:evalMat lambdaP6Round3A u t=evalMat lambdaP6Round3A 0 t:=by simp [lambdaP6Round3A,evalMat,hv]
  dsimp only at h3;rw [e3,c3] at h3
  change C*jetsP6I4 u t 0 0=B*(jetsP6I0 u t 4 0+jetsP6I1 u t 3 0+jetsP6I2 u t 2 0+jetsP6I3 u t 1 0)-evalMat lambdaP6Round3A 0 t/10368 at h3
  have h4:=trueP6Round4A u t dn
  have e4:evalMat den0_5 u t=6+20*u^2+6*u^4:=by simp [den0_5,evalMat,hv];ring
  have c4:evalMat lambdaP6Round4A u t=evalMat lambdaP6Round4A 0 t:=by simp [lambdaP6Round4A,evalMat,hv]
  dsimp only at h4;rw [e4,c4] at h4
  change C*jetsP6I5 u t 0 0=B*(jetsP6I0 u t 5 0+jetsP6I1 u t 4 0+jetsP6I2 u t 3 0+jetsP6I3 u t 2 0+jetsP6I4 u t 1 0)-evalMat lambdaP6Round4A 0 t/373248 at h4
  have h5:=trueP6Round5A u t dn
  have e5:evalMat den0_6 u t=6+20*u^2+6*u^4:=by simp [den0_6,evalMat,hv];ring
  have c5:evalMat lambdaP6Round5A u t=evalMat lambdaP6Round5A 0 t:=by simp [lambdaP6Round5A,evalMat,hv]
  dsimp only at h5;rw [e5,c5] at h5
  change C*jetsP6I6 u t 0 0=B*(jetsP6I0 u t 6 0+jetsP6I1 u t 5 0+jetsP6I2 u t 4 0+jetsP6I3 u t 3 0+jetsP6I4 u t 2 0+jetsP6I5 u t 1 0)-evalMat lambdaP6Round5A 0 t/20155392 at h5
  unfold seriesP6D6A centerP6D6A
  linear_combination -q*h0 - q^2*h1 - q^3*h2 - q^4*h3 - q^5*h4 - q^6*h5 + B*T0 + B*q*T1 + B*q^2*T2 + B*q^3*T3 + B*q^4*T4 + B*q^5*T5 + B*q^6*T6
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_0 : List (List ℤ) := jet0_7.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_0 : FluxSheet := {
  nu:=40, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=1,
  lo:=(-26524), hi:=28194, num:=[], denPoly:=#[1679616,0,44789760,0,535984128,0,3797176320,0,17697512448,0,57066024960,0,130505066496,0,213965721600,0,252283717120,0,213965721600,0,130505066496,0,57066024960,0,17697512448,0,3797176320,0,535984128,0,44789760,0,1679616] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_0R : shapeR box6_0 row6_0=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_0D : shapeD box6_0=true:=by decide
theorem dim6_0C : (fromRows box6_0 row6_0).all (fun c=>c.length==box6_0.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_0R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_0:ℕ→Bool:=farPage box6_0 row6_0 832
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_0 : (pg6_0 0 && pg6_0 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_2 : (pg6_0 2 && pg6_0 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_4 : (pg6_0 4 && pg6_0 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_6 : (pg6_0 6 && pg6_0 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_8 : (pg6_0 8 && pg6_0 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_10 : (pg6_0 10 && pg6_0 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_12 : (pg6_0 12 && pg6_0 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_14 : (pg6_0 14 && pg6_0 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_16 : (pg6_0 16 && pg6_0 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_0_18 : (pg6_0 18 && pg6_0 19)=true:=by decide
theorem bound6_0 : checkRows box6_0 row6_0=true:=by
  apply checkRowsAssembled box6_0 row6_0 dim6_0R dim6_0D dim6_0C
  apply farAll box6_0 row6_0 832 (countOfShape dim6_0R)
  exact pairs20 pg6_0 c6_0_0 c6_0_2 c6_0_4 c6_0_6 c6_0_8 c6_0_10 c6_0_12 c6_0_14 c6_0_16 c6_0_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I0A :
    matSame (row6_0) (jet0_7)=true ∧ box6_0.scale=1 ∧
    matSame (box6_0.denPoly.toList.map (fun v=>[v])) (powerM den0_7 8)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I0 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -26524/1000≤jetsP6I0 u t 7 s/(2-t)^7 ∧
      jetsP6I0 u t 7 s/(2-t)^7≤28194/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I0A
  have concreteDen : den0_7=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den0_7 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_0.tden=30001 := rfl
  have topNum : box6_0.tnum=2 := rfl
  have ord0 : box6_0.order=6 := rfl
  have sc0 : box6_0.scale=1 := rfl
  have lo0 : box6_0.lo=(-26524:ℤ) := rfl
  have hi0 : box6_0.hi=(28194:ℤ) := rfl
  have B:=actualSheet box6_0 _ _ _ 8 bound6_0 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-26524:ℝ)/1000≤evalMat jet0_7 v t/(evalMat den0_7 v t)^8/1/(2-t)^7 ∧
    evalMat jet0_7 v t/(evalMat den0_7 v t)^8/1/(2-t)^7≤28194/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_1 : List (List ℤ) := jet1_6.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_1 : FluxSheet := {
  nu:=45, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=1,
  lo:=(-244859), hi:=211760, num:=[], denPoly:=#[10077696,0,302330880,0,4121777664,0,33771479040,0,185344505856,0,719129456640,0,2030535972864,0,4236291809280,0,6576047133696,0,7613263001600,0,6576047133696,0,4236291809280,0,2030535972864,0,719129456640,0,185344505856,0,33771479040,0,4121777664,0,302330880,0,10077696] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_1R : shapeR box6_1 row6_1=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_1D : shapeD box6_1=true:=by decide
theorem dim6_1C : (fromRows box6_1 row6_1).all (fun c=>c.length==box6_1.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_1R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_1:ℕ→Bool:=farPage box6_1 row6_1 864
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_0 : (pg6_1 0 && pg6_1 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_2 : (pg6_1 2 && pg6_1 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_4 : (pg6_1 4 && pg6_1 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_6 : (pg6_1 6 && pg6_1 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_8 : (pg6_1 8 && pg6_1 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_10 : (pg6_1 10 && pg6_1 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_12 : (pg6_1 12 && pg6_1 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_14 : (pg6_1 14 && pg6_1 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_16 : (pg6_1 16 && pg6_1 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_1_18 : (pg6_1 18 && pg6_1 19)=true:=by decide
theorem bound6_1 : checkRows box6_1 row6_1=true:=by
  apply checkRowsAssembled box6_1 row6_1 dim6_1R dim6_1D dim6_1C
  apply farAll box6_1 row6_1 864 (countOfShape dim6_1R)
  exact pairs20 pg6_1 c6_1_0 c6_1_2 c6_1_4 c6_1_6 c6_1_8 c6_1_10 c6_1_12 c6_1_14 c6_1_16 c6_1_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I1A :
    matSame (row6_1) (jet1_6)=true ∧ box6_1.scale=1 ∧
    matSame (box6_1.denPoly.toList.map (fun v=>[v])) (powerM den1_6 9)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I1 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -244859/1000≤jetsP6I1 u t 6 s/(2-t)^7 ∧
      jetsP6I1 u t 6 s/(2-t)^7≤211760/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I1A
  have concreteDen : den1_6=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den1_6 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_1.tden=30001 := rfl
  have topNum : box6_1.tnum=2 := rfl
  have ord0 : box6_1.order=6 := rfl
  have sc0 : box6_1.scale=1 := rfl
  have lo0 : box6_1.lo=(-244859:ℤ) := rfl
  have hi0 : box6_1.hi=(211760:ℤ) := rfl
  have B:=actualSheet box6_1 _ _ _ 9 bound6_1 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-244859:ℝ)/1000≤evalMat jet1_6 v t/(evalMat den1_6 v t)^9/1/(2-t)^7 ∧
    evalMat jet1_6 v t/(evalMat den1_6 v t)^9/1/(2-t)^7≤211760/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_2 : List (List ℤ) := jet2_5.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_2 : FluxSheet := {
  nu:=50, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=3,
  lo:=(-734133), hi:=906974, num:=[], denPoly:=#[60466176,0,2015539200,0,30837749760,0,286878412800,0,1812227281920,0,8224295731200,0,27677872005120,0,70343247052800,0,136365334824960,0,202618271539200,0,231177825636352,0,202618271539200,0,136365334824960,0,70343247052800,0,27677872005120,0,8224295731200,0,1812227281920,0,286878412800,0,30837749760,0,2015539200,0,60466176] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_2R : shapeR box6_2 row6_2=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_2D : shapeD box6_2=true:=by decide
theorem dim6_2C : (fromRows box6_2 row6_2).all (fun c=>c.length==box6_2.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_2R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_2:ℕ→Bool:=farPage box6_2 row6_2 928
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_0 : (pg6_2 0 && pg6_2 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_2 : (pg6_2 2 && pg6_2 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_4 : (pg6_2 4 && pg6_2 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_6 : (pg6_2 6 && pg6_2 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_8 : (pg6_2 8 && pg6_2 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_10 : (pg6_2 10 && pg6_2 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_12 : (pg6_2 12 && pg6_2 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_14 : (pg6_2 14 && pg6_2 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_16 : (pg6_2 16 && pg6_2 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_2_18 : (pg6_2 18 && pg6_2 19)=true:=by decide
theorem bound6_2 : checkRows box6_2 row6_2=true:=by
  apply checkRowsAssembled box6_2 row6_2 dim6_2R dim6_2D dim6_2C
  apply farAll box6_2 row6_2 928 (countOfShape dim6_2R)
  exact pairs20 pg6_2 c6_2_0 c6_2_2 c6_2_4 c6_2_6 c6_2_8 c6_2_10 c6_2_12 c6_2_14 c6_2_16 c6_2_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I2A :
    matSame (row6_2) (jet2_5)=true ∧ box6_2.scale=3 ∧
    matSame (box6_2.denPoly.toList.map (fun v=>[v])) (powerM den2_5 10)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I2 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -734133/1000≤jetsP6I2 u t 5 s/(2-t)^7 ∧
      jetsP6I2 u t 5 s/(2-t)^7≤906974/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I2A
  have concreteDen : den2_5=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den2_5 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_2.tden=30001 := rfl
  have topNum : box6_2.tnum=2 := rfl
  have ord0 : box6_2.order=6 := rfl
  have sc0 : box6_2.scale=3 := rfl
  have lo0 : box6_2.lo=(-734133:ℤ) := rfl
  have hi0 : box6_2.hi=(906974:ℤ) := rfl
  have B:=actualSheet box6_2 _ _ _ 10 bound6_2 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-734133:ℝ)/1000≤evalMat jet2_5 v t/(evalMat den2_5 v t)^10/3/(2-t)^7 ∧
    evalMat jet2_5 v t/(evalMat den2_5 v t)^10/3/(2-t)^7≤906974/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_3 : List (List ℤ) := jet3_4.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_3 : FluxSheet := {
  nu:=55, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=9,
  lo:=(-1927129), hi:=1399835, num:=[], denPoly:=#[362797056,0,13302558720,0,225700079616,0,2350118707200,0,16795958446080,0,87311590502400,0,341426510346240,0,1024962696806400,0,2391124182036480,0,4365075808051200,0,6257624393551872,0,7054975771197440,0,6257624393551872,0,4365075808051200,0,2391124182036480,0,1024962696806400,0,341426510346240,0,87311590502400,0,16795958446080,0,2350118707200,0,225700079616,0,13302558720,0,362797056] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_3R : shapeR box6_3 row6_3=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_3D : shapeD box6_3=true:=by decide
theorem dim6_3C : (fromRows box6_3 row6_3).all (fun c=>c.length==box6_3.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_3R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_3:ℕ→Bool:=farPage box6_3 row6_3 992
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_0 : (pg6_3 0 && pg6_3 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_2 : (pg6_3 2 && pg6_3 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_4 : (pg6_3 4 && pg6_3 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_6 : (pg6_3 6 && pg6_3 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_8 : (pg6_3 8 && pg6_3 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_10 : (pg6_3 10 && pg6_3 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_12 : (pg6_3 12 && pg6_3 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_14 : (pg6_3 14 && pg6_3 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_16 : (pg6_3 16 && pg6_3 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_3_18 : (pg6_3 18 && pg6_3 19)=true:=by decide
theorem bound6_3 : checkRows box6_3 row6_3=true:=by
  apply checkRowsAssembled box6_3 row6_3 dim6_3R dim6_3D dim6_3C
  apply farAll box6_3 row6_3 992 (countOfShape dim6_3R)
  exact pairs20 pg6_3 c6_3_0 c6_3_2 c6_3_4 c6_3_6 c6_3_8 c6_3_10 c6_3_12 c6_3_14 c6_3_16 c6_3_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I3A :
    matSame (row6_3) (jet3_4)=true ∧ box6_3.scale=9 ∧
    matSame (box6_3.denPoly.toList.map (fun v=>[v])) (powerM den3_4 11)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I3 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -1927129/1000≤jetsP6I3 u t 4 s/(2-t)^7 ∧
      jetsP6I3 u t 4 s/(2-t)^7≤1399835/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I3A
  have concreteDen : den3_4=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den3_4 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_3.tden=30001 := rfl
  have topNum : box6_3.tnum=2 := rfl
  have ord0 : box6_3.order=6 := rfl
  have sc0 : box6_3.scale=9 := rfl
  have lo0 : box6_3.lo=(-1927129:ℤ) := rfl
  have hi0 : box6_3.hi=(1399835:ℤ) := rfl
  have B:=actualSheet box6_3 _ _ _ 11 bound6_3 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-1927129:ℝ)/1000≤evalMat jet3_4 v t/(evalMat den3_4 v t)^11/9/(2-t)^7 ∧
    evalMat jet3_4 v t/(evalMat den3_4 v t)^11/9/(2-t)^7≤1399835/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_4 : List (List ℤ) := jet4_3.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_4 : FluxSheet := {
  nu:=60, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=81,
  lo:=(-1621004), hi:=2498958, num:=[], denPoly:=#[2176782336,0,87071293440,0,1622428434432,0,18694529187840,0,149132325298176,0,873889424179200,0,3895566622801920,0,13502175930777600,0,36894558090424320,0,80162714669875200,0,139194007614554112,0,193672797346529280,0,216191008146571264,0,193672797346529280,0,139194007614554112,0,80162714669875200,0,36894558090424320,0,13502175930777600,0,3895566622801920,0,873889424179200,0,149132325298176,0,18694529187840,0,1622428434432,0,87071293440,0,2176782336] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_4R : shapeR box6_4 row6_4=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_4D : shapeD box6_4=true:=by decide
theorem dim6_4C : (fromRows box6_4 row6_4).all (fun c=>c.length==box6_4.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_4R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_4:ℕ→Bool:=farPage box6_4 row6_4 1056
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_0 : (pg6_4 0 && pg6_4 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_2 : (pg6_4 2 && pg6_4 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_4 : (pg6_4 4 && pg6_4 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_6 : (pg6_4 6 && pg6_4 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_8 : (pg6_4 8 && pg6_4 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_10 : (pg6_4 10 && pg6_4 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_12 : (pg6_4 12 && pg6_4 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_14 : (pg6_4 14 && pg6_4 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_16 : (pg6_4 16 && pg6_4 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_4_18 : (pg6_4 18 && pg6_4 19)=true:=by decide
theorem bound6_4 : checkRows box6_4 row6_4=true:=by
  apply checkRowsAssembled box6_4 row6_4 dim6_4R dim6_4D dim6_4C
  apply farAll box6_4 row6_4 1056 (countOfShape dim6_4R)
  exact pairs20 pg6_4 c6_4_0 c6_4_2 c6_4_4 c6_4_6 c6_4_8 c6_4_10 c6_4_12 c6_4_14 c6_4_16 c6_4_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I4A :
    matSame (row6_4) (jet4_3)=true ∧ box6_4.scale=81 ∧
    matSame (box6_4.denPoly.toList.map (fun v=>[v])) (powerM den4_3 12)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I4 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -1621004/1000≤jetsP6I4 u t 3 s/(2-t)^7 ∧
      jetsP6I4 u t 3 s/(2-t)^7≤2498958/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I4A
  have concreteDen : den4_3=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den4_3 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_4.tden=30001 := rfl
  have topNum : box6_4.tnum=2 := rfl
  have ord0 : box6_4.order=6 := rfl
  have sc0 : box6_4.scale=81 := rfl
  have lo0 : box6_4.lo=(-1621004:ℤ) := rfl
  have hi0 : box6_4.hi=(2498958:ℤ) := rfl
  have B:=actualSheet box6_4 _ _ _ 12 bound6_4 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-1621004:ℝ)/1000≤evalMat jet4_3 v t/(evalMat den4_3 v t)^12/81/(2-t)^7 ∧
    evalMat jet4_3 v t/(evalMat den4_3 v t)^12/81/(2-t)^7≤2498958/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_5 : List (List ℤ) := jet5_2.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_5 : FluxSheet := {
  nu:=65, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=243,
  lo:=(-1924049), hi:=1506887, num:=[], denPoly:=#[13060694016,0,565963407360,0,11489057169408,0,145138171576320,0,1278419106152448,0,8338150226165760,0,41745982172184576,0,164167724585779200,0,514784266894909440,0,1299880505412403200,0,2659785687627374592,0,4426893224389509120,0,6005766041497337856,0,6647893731089776640,0,6005766041497337856,0,4426893224389509120,0,2659785687627374592,0,1299880505412403200,0,514784266894909440,0,164167724585779200,0,41745982172184576,0,8338150226165760,0,1278419106152448,0,145138171576320,0,11489057169408,0,565963407360,0,13060694016] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_5R : shapeR box6_5 row6_5=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_5D : shapeD box6_5=true:=by decide
theorem dim6_5C : (fromRows box6_5 row6_5).all (fun c=>c.length==box6_5.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_5R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_5:ℕ→Bool:=farPage box6_5 row6_5 1120
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_0 : (pg6_5 0 && pg6_5 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_2 : (pg6_5 2 && pg6_5 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_4 : (pg6_5 4 && pg6_5 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_6 : (pg6_5 6 && pg6_5 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_8 : (pg6_5 8 && pg6_5 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_10 : (pg6_5 10 && pg6_5 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_12 : (pg6_5 12 && pg6_5 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_14 : (pg6_5 14 && pg6_5 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_16 : (pg6_5 16 && pg6_5 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_5_18 : (pg6_5 18 && pg6_5 19)=true:=by decide
theorem bound6_5 : checkRows box6_5 row6_5=true:=by
  apply checkRowsAssembled box6_5 row6_5 dim6_5R dim6_5D dim6_5C
  apply farAll box6_5 row6_5 1120 (countOfShape dim6_5R)
  exact pairs20 pg6_5 c6_5_0 c6_5_2 c6_5_4 c6_5_6 c6_5_8 c6_5_10 c6_5_12 c6_5_14 c6_5_16 c6_5_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I5A :
    matSame (row6_5) (jet5_2)=true ∧ box6_5.scale=243 ∧
    matSame (box6_5.denPoly.toList.map (fun v=>[v])) (powerM den5_2 13)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I5 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -1924049/1000≤jetsP6I5 u t 2 s/(2-t)^7 ∧
      jetsP6I5 u t 2 s/(2-t)^7≤1506887/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I5A
  have concreteDen : den5_2=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den5_2 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_5.tden=30001 := rfl
  have topNum : box6_5.tnum=2 := rfl
  have ord0 : box6_5.order=6 := rfl
  have sc0 : box6_5.scale=243 := rfl
  have lo0 : box6_5.lo=(-1924049:ℤ) := rfl
  have hi0 : box6_5.hi=(1506887:ℤ) := rfl
  have B:=actualSheet box6_5 _ _ _ 13 bound6_5 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-1924049:ℝ)/1000≤evalMat jet5_2 v t/(evalMat den5_2 v t)^13/243/(2-t)^7 ∧
    evalMat jet5_2 v t/(evalMat den5_2 v t)^13/243/(2-t)^7≤1506887/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row6_6 : List (List ℤ) := jet6_1.map fun row=>row++List.replicate (20-row.length) (0:ℤ)
def box6_6 : FluxSheet := {
  nu:=70, nt:=19, order:=6, tnum:=2, tden:=30001, scale:=6561,
  lo:=(-770365), hi:=814526, num:=[], denPoly:=#[78364164096,0,3656994324480,0,80331975327744,0,1104005953290240,0,10642212411457536,0,76468112509501440,0,424909412193337344,0,1869954892315361280,0,6622535986118148096,0,19079974717887283200,0,45045029835381768192,0,87556356131358965760,0,140531174862538457088,0,186564042562822471680,0,205027067119763587072,0,186564042562822471680,0,140531174862538457088,0,87556356131358965760,0,45045029835381768192,0,19079974717887283200,0,6622535986118148096,0,1869954892315361280,0,424909412193337344,0,76468112509501440,0,10642212411457536,0,1104005953290240,0,80331975327744,0,3656994324480,0,78364164096] }
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_6R : shapeR box6_6 row6_6=true:=by
  simp only [shapeR,fromRows,List.length_map,List.length_range,beq_self_eq_true,Bool.and_true]
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem dim6_6D : shapeD box6_6=true:=by decide
theorem dim6_6C : (fromRows box6_6 row6_6).all (fun c=>c.length==box6_6.nu+1)=true:=allTransformedDims _ _ (countOfShape dim6_6R)
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
end FluxDense
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def pg6_6:ℕ→Bool:=farPage box6_6 row6_6 1184
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_0 : (pg6_6 0 && pg6_6 1)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_2 : (pg6_6 2 && pg6_6 3)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_4 : (pg6_6 4 && pg6_6 5)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_6 : (pg6_6 6 && pg6_6 7)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_8 : (pg6_6 8 && pg6_6 9)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_10 : (pg6_6 10 && pg6_6 11)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_12 : (pg6_6 12 && pg6_6 13)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_14 : (pg6_6 14 && pg6_6 15)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_16 : (pg6_6 16 && pg6_6 17)=true:=by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem c6_6_18 : (pg6_6 18 && pg6_6 19)=true:=by decide
theorem bound6_6 : checkRows box6_6 row6_6=true:=by
  apply checkRowsAssembled box6_6 row6_6 dim6_6R dim6_6D dim6_6C
  apply farAll box6_6 row6_6 1184 (countOfShape dim6_6R)
  exact pairs20 pg6_6 c6_6_0 c6_6_2 c6_6_4 c6_6_6 c6_6_8 c6_6_10 c6_6_12 c6_6_14 c6_6_16 c6_6_18
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D6I6A :
    matSame (row6_6) (jet6_1)=true ∧ box6_6.scale=6561 ∧
    matSame (box6_6.denPoly.toList.map (fun v=>[v])) (powerM den6_1 14)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D6I6 (u t s:ℝ) (T:0≤t) (T':30001*t≤2)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -770365/1000≤jetsP6I6 u t 1 s/(2-t)^7 ∧
      jetsP6I6 u t 1 s/(2-t)^7≤814526/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D6I6A
  have concreteDen : den6_1=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den6_1 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box6_6.tden=30001 := rfl
  have topNum : box6_6.tnum=2 := rfl
  have ord0 : box6_6.order=6 := rfl
  have sc0 : box6_6.scale=6561 := rfl
  have lo0 : box6_6.lo=(-770365:ℤ) := rfl
  have hi0 : box6_6.hi=(814526:ℤ) := rfl
  have B:=actualSheet box6_6 _ _ _ 14 bound6_6 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  rw [←neg_div] at B
  change (-770365:ℝ)/1000≤evalMat jet6_1 v t/(evalMat den6_1 v t)^14/6561/(2-t)^7 ∧
    evalMat jet6_1 v t/(evalMat den6_1 v t)^14/6561/(2-t)^7≤814526/1000
  norm_num only [div_one] at B ⊢
  exact B
end FluxPoly
end
section

end
section
open Set Finset
namespace GPBinomialPower
open FiniteFlux FluxPoly
theorem registeredResidualP6D6A (r a k:ℕ) (A:30000≤a) (k0:k≤r+1) (h:ℝ) (H:32≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let x:=center h k;let t:=chartT a;let z:=1/h;let q:=z/(2-t)
    let g:ℝ→ℝ:=fun x=>seriesP6D6A (chartU a x) t q 0
    |genuineF 6 a x-(binC 6 a x*g x-binB 6 a x*(g (x+z)-g x))-centerP6D6A t q|
      ≤z^7*(73686076/10000):=by
  intro x t z q g
  let u:=chartU a x
  let del:=1-(1-t)*u
  have hp:0<h:=by linarith
  have ap:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have amin:(30000:ℝ)≤a:=by exact_mod_cast A
  obtain ⟨tp,tc,ul,uu,dp,qp,Y,B,F,_⟩:=registeredChart 6 r a k (by omega) k0 h hp N
  change 0<del at dp
  change chartU a (x+z)=flow (1-t) u q at F
  have Bc:binB 6 a x=(1-u)^6/del^6:=by simpa only [div_pow] using B
  have Cc:binC 6 a x=2*u*(6+20*u^2+6*u^4)/del^6:=by
    unfold binC;rw [Y,Bc,div_pow];change (1+u)^6/del^6-(1-u)^6/del^6=_;rw [←sub_div];congr 1;ring
  have wu:0≤(1-t)*(1-(1-t)*u):=mul_nonneg (sub_nonneg.mpr tc) dp.le
  obtain ⟨s0,S0,s1,S1,s2,S2,s3,S3,s4,S4,s5,S5,s6,S6,J⟩:=jointTaylorP6D6A u t q qp wu dp.ne'
  dsimp only at J
  rw [←Cc,←Bc] at J
  have f0 (v:ℝ):flow (1-t) v 0=v:=by simp [flow]
  have next:g (x+z)=seriesP6D6A u t q q:=by
    dsimp only [g];rw [F]
    simp only [seriesP6D6A,jetsP6I0,jetsP6I1,jetsP6I2,jetsP6I3,jetsP6I4,jetsP6I5,jetsP6I6,f0]
  have init:genuineF 6 a x=binC 6 a x*jetsP6I0 u t 0 0:=by
    have I:=trueSexticFluxStart r a k (by omega) k0 h hp N
    have de:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
    change genuineF 6 a x=binC 6 a x*(evalMat firstP6A u t/(6+20*u^2+6*u^4)) at I
    simpa only [jetsP6I0,f0,de,pow_one,div_one,show prev0_1=firstP6A by rfl] using I
  have tupper:(30001:ℝ)*t≤2:=by
    change 30001*(2/((a:ℝ)+1))≤2
    rw [←mul_div_assoc];apply (div_le_iff₀ (by linarith : 0<(a:ℝ)+1)).mpr;linarith
  have t6:t≤1/6:=by linarith only [tupper]
  have dd:0<2-t:=by linarith only [tc]
  have z32:z≤1/32:=one_div_le_one_div_of_le (by norm_num) (by linarith)
  have q32:q≤1/32:=(div_le_self (one_div_pos.mpr hp).le (by linarith only [tc] : 1≤2-t)).trans z32
  have loc (v:ℝ) (sv:v∈Icc 0 q): (-1:ℝ)≤flow (1-t) u v ∧ flow (1-t) u v≤1001/1000:=by
    obtain ⟨l,hv⟩:=flow_support (1-t) v u (by linarith only [tc]) (by linarith only [tp]) sv.1 ul uu
    have D:v*(1-(1-t))^2≤1/32*(1/6:ℝ)^2:=by
      rw [show 1-(1-t)=t by ring]
      exact mul_le_mul (sv.2.trans q32) (pow_le_pow_left₀ tp.le t6 _) (sq_nonneg _) (by norm_num)
    exact ⟨l,by linarith only [D,hv]⟩
  have b0:=trueColdP6D6I0 u t s0 tp.le tupper (loc _ S0).1 (loc _ S0).2
  have b1:=trueColdP6D6I1 u t s1 tp.le tupper (loc _ S1).1 (loc _ S1).2
  have b2:=trueColdP6D6I2 u t s2 tp.le tupper (loc _ S2).1 (loc _ S2).2
  have b3:=trueColdP6D6I3 u t s3 tp.le tupper (loc _ S3).1 (loc _ S3).2
  have b4:=trueColdP6D6I4 u t s4 tp.le tupper (loc _ S4).1 (loc _ S4).2
  have b5:=trueColdP6D6I5 u t s5 tp.le tupper (loc _ S5).1 (loc _ S5).2
  have b6:=trueColdP6D6I6 u t s6 tp.le tupper (loc _ S6).1 (loc _ S6).2
  let b:=1/(a:ℝ)
  have bp:0<b:=one_div_pos.mpr ap
  have ab:b*(a:ℝ)=1:=by dsimp only [b];field_simp [ap.ne']
  have bl:b≤1/30000:=one_div_le_one_div_of_le (by norm_num) amin
  have XR:=trueSupport (r+1) a k h hp N k0
  change -1≤x ∧ x≤(a:ℝ) at XR
  have M0:0≤1-b*x:=by nlinarith only [mul_le_mul_of_nonneg_left XR.2 bp.le,ab]
  have M1:1-b*x≤1+b:=by nlinarith only [mul_le_mul_of_nonneg_left XR.1 bp.le]
  have signed:=GPFluxBudgets.residualP6D6 (1-b*x) b (jetsP6I0 u t 7 s0/(2-t)^7) (jetsP6I1 u t 6 s1/(2-t)^7) (jetsP6I2 u t 5 s2/(2-t)^7) (jetsP6I3 u t 4 s3/(2-t)^7) (jetsP6I4 u t 3 s4/(2-t)^7) (jetsP6I5 u t 2 s5/(2-t)^7) (jetsP6I6 u t 1 s6/(2-t)^7) M0 M1 bl b0 b1 b2 b3 b4 b5 b6
  have eq:genuineF 6 a x-(binC 6 a x*g x-binB 6 a x*(g (x+z)-g x))-centerP6D6A t q=
      z^7*((1-b*x)^6*((jetsP6I0 u t 7 s0+jetsP6I1 u t 6 s1+jetsP6I2 u t 5 s2+jetsP6I3 u t 4 s3+jetsP6I4 u t 3 s4+jetsP6I5 u t 2 s5+jetsP6I6 u t 1 s6)/(2-t)^7)):=by
    rw [init,next]
    change binC 6 a x*jetsP6I0 u t 0 0-(binC 6 a x*seriesP6D6A u t q 0-binB 6 a x*(seriesP6D6A u t q q-seriesP6D6A u t q 0))-centerP6D6A t q=_
    rw [J];dsimp only [q,binB,b];rw [div_pow];ring
  rw [eq,abs_mul,abs_of_nonneg (pow_nonneg (one_div_pos.mpr hp).le 7)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (one_div_pos.mpr hp).le 7)
  simpa only [add_div] using signed
end GPBinomialPower
end
section
namespace GPBinomialPower
open FluxPoly
noncomputable def registeredMainP6D6A (t z:ℝ):ℝ:=(evalMat lambdaP6Round0A 0 t/((2:ℝ)*(2-t)^1)) + z*(evalMat lambdaP6Round1A 0 t/((72:ℝ)*(2-t)^2)) + z^2*(evalMat lambdaP6Round2A 0 t/((864:ℝ)*(2-t)^3)) + z^3*(evalMat lambdaP6Round3A 0 t/((10368:ℝ)*(2-t)^4)) + z^4*(evalMat lambdaP6Round4A 0 t/((373248:ℝ)*(2-t)^5)) + z^5*(evalMat lambdaP6Round5A 0 t/((20155392:ℝ)*(2-t)^6))
theorem registeredSexticMeanP6D6A (r a:ℕ) (A:30000≤a) (h:ℝ) (H:32≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let z:=1/h;let t:=chartT a
    |registeredH 6 r a-registeredMainP6D6A t z|≤z^6*(73686076/10000):=by
  intro z t
  let q:=z/(2-t)
  let g:ℝ→ℝ:=fun x=>seriesP6D6A (chartU a x) t q 0
  have hp:0<h:=by linarith
  have tc:t≤1:=by
    change 2/((a:ℝ)+1)≤1
    have a1:(1:ℝ)≤a:=by exact_mod_cast (show 1≤a by omega)
    exact (div_le_one (by linarith)).mpr (by linarith)
  have dn:2-t≠0:=by linarith
  have E:centerP6D6A t q=z*registeredMainP6D6A t z:=by
    dsimp only [q,centerP6D6A,registeredMainP6D6A]
    field_simp [dn] <;> ring
  apply registeredDefectEnvelope 6 r a 6 (by decide) (by omega) h hp N g
  intro k hk
  have R:=registeredResidualP6D6A r a k A hk h H N
  change |genuineF 6 a (center h k)-(binC 6 a (center h k)*g (center h k)-
    binB 6 a (center h k)*(g (center h k+z)-g (center h k)))-centerP6D6A t q|≤z^7*(73686076/10000) at R
  rw [E] at R
  exact R
end GPBinomialPower
end
section
namespace GPBinomialPower
open FluxPoly Spacing
theorem actualSexticArithmeticBudget6 (r a:ℕ) (A:30000≤a) (h:ℝ) (H:391≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let z:=1/h;let b:=1/(a:ℝ)
    |registeredH 6 r a-(center6_0 b+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b)|≤(71/1000)*z^4:=by
  intro z b
  let t:=chartT a
  have ap:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have bp:0<b:=one_div_pos.mpr ap
  have hp:0<h:=by linarith
  have Z:0≤z:=(one_div_pos.mpr hp).le
  have zm:z≤1/391:=one_div_le_one_div_of_le (by norm_num) H
  have T:t=2*b/(1+b):=by dsimp only [t,chartT,b];field_simp [ap.ne',show (a:ℝ)+1≠0 by linarith] <;> ring
  have amin:(30000:ℝ)≤a:=by exact_mod_cast A
  have tp:0≤t:=by dsimp only [t,chartT];positivity
  have tu:t≤2/30001:=by
    dsimp only [t,chartT]
    apply (div_le_iff₀ (by linarith)).mpr;linarith
  have p0:evalMat lambdaP6Round0A 0 t=10+(-5)*t:=by simp [lambdaP6Round0A,evalMat,hv];ring
  have E0:=sixthCenterMatch0 b t bp.le T
  have p1:evalMat lambdaP6Round1A 0 t=70+305*t+(-340)*t^2+85*t^3:=by simp [lambdaP6Round1A,evalMat,hv];ring
  have E1:=sixthCenterMatch1 b t bp.le T
  have p2:evalMat lambdaP6Round2A 0 t=280+840*t+820*t^2+(-2455)*t^3+1350*t^4+(-225)*t^5:=by simp [lambdaP6Round2A,evalMat,hv];ring
  have E2:=sixthCenterMatch2 b t bp.le T
  have p3:evalMat lambdaP6Round3A 0 t=(-2282)+8309*t+(-1008)*t^2+(-3064)*t^3+(-4148)*t^4+5806*t^5+(-2192)*t^6+274*t^7:=by simp [lambdaP6Round3A,evalMat,hv];ring
  have E3:=sixthCenterMatch3 b t bp.le T
  let c4:=evalMat lambdaP6Round4A 0 t/((373248:ℝ)*(2-t)^5)
  have B4:|c4|≤22157/1000000:=by
    simpa only [c4,lambdaP6Round4A,lambda6_4,evalMat,hv,zero_mul,add_zero] using lambda6_4_b30000 t tp tu
  let c5:=evalMat lambdaP6Round5A 0 t/((20155392:ℝ)*(2-t)^6)
  have B5:|c5|≤9527/1000000:=by
    simpa only [c5,lambdaP6Round5A,lambda6_5,evalMat,hv,zero_mul,add_zero] using lambda6_5_b30000 t tp tu
  let start:=center6_0 b+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b
  have G:registeredMainP6D6A t z=start+z^4*c4+z^5*c5:=by
    dsimp only [registeredMainP6D6A,start,c4,c5]
    rw [p0,p1,p2,p3]
    simp only [E0,E1,E2,E3]
  have R:=registeredSexticMeanP6D6A r a A h (by linarith) N
  change |registeredH 6 r a-registeredMainP6D6A t z|≤z^6*(73686076/10000) at R
  rw [G] at R
  have b4:|z^4*c4|≤z^4*(22157/1000000):=by
    rw [abs_mul,abs_of_nonneg (pow_nonneg Z _)];exact mul_le_mul_of_nonneg_left B4 (pow_nonneg Z _)
  have b5:|z^5*c5|≤z^5*(9527/1000000):=by
    rw [abs_mul,abs_of_nonneg (pow_nonneg Z _)];exact mul_le_mul_of_nonneg_left B5 (pow_nonneg Z _)
  let err:=registeredH 6 r a-(start+z^4*c4+z^5*c5)
  have E:registeredH 6 r a-(center6_0 b+z*center6_1 b+z^2*center6_2 b+z^3*center6_3 b)=err+z^4*c4+z^5*c5:=by dsimp only [err,start];ring
  rw [E]
  have A4:=abs_add_le err (z^4*c4)
  have A5:=abs_add_le (err+z^4*c4) (z^5*c5)
  change |err|≤z^6*(73686076/10000) at R
  have u1:z^1≤(1/391:ℝ)^1:=pow_le_pow_left₀ Z zm 1
  have u2:z^2≤(1/391:ℝ)^2:=pow_le_pow_left₀ Z zm 2
  nlinarith only [R,A4,A5,b4,b5,mul_le_mul_of_nonneg_left u1 (pow_nonneg Z 4),mul_le_mul_of_nonneg_left u2 (pow_nonneg Z 4),pow_nonneg Z 4]
end GPBinomialPower
end
section
namespace Spacing
def P6 (r:ℤ) := (r+1)^6-r^6
def R6 (r:ℤ) := 14285*r^4+27930*r^3+20361*r^2+6076*r+495
def S6 (r:ℤ) := 206378368*r^3+317877504*r^2+179644416*r+36189440
def L6 (r:ℤ) := 17142*r+9339
def corr (I j r:ℤ) := 40812245*j-I*L6 r
def quarticTest (I G r:ℤ) := 40812245*G*R6 r-40812245*I*S6 r+18432*(I*L6 r+G)^2
theorem divLiteral (r:ℤ) : 40812245*P6 r=L6 r*R6 r+S6 r := by
  unfold P6 L6 R6 S6;ring
theorem literalIntegrated (a r j I:ℤ) (P:P6 r=a^6*j) (M:R6 r+18432*j=I*a^6) :
    j*(R6 r+18432*j)=I*P6 r := by rw [M,P];ring
theorem correctionIdentity (r j I:ℤ) (E:j*(R6 r+18432*j)=I*P6 r) :
    corr I j r*R6 r=I*S6 r-40812245*18432*j^2 := by
  unfold corr
  linear_combination 40812245*E + I*(divLiteral r)
theorem quarticZero (r j I:ℤ) (E:j*(R6 r+18432*j)=I*P6 r) :
    quarticTest I (corr I j r) r=0 := by
  have C:=correctionIdentity r j I E
  unfold quarticTest
  have L:I*L6 r+corr I j r=40812245*j := by unfold corr;ring
  rw [L];linear_combination 40812245*C
theorem parameterRemainder (r j I:ℤ) : 2857 ∣ corr I j r+9339*I := by
  use 14285*j-6*I*r
  unfold corr L6;ring
open GPWeightedCutoff
def coeff6 (r:ℤ) := 576*r^6-1440*r^5+3600*r^4-5640*r^3+5700*r^2-3106*r-495
theorem chooseID6 (r : ℕ) (hr : 1≤r) :
    18432*((((r+1).choose 2:ℕ):ℤ)^6-((r.choose 2:ℕ):ℤ)^6)=coeff6 r*P6 r+R6 r := by
  have E := Nat.choose_succ_right_eq r 1
  simp only [Nat.choose_one_right] at E
  have H : ((r.choose 2:ℕ):ℤ)*2=(r:ℤ)*((r-1:ℕ):ℤ) := by exact_mod_cast E
  rw [Nat.cast_sub hr] at H
  have B : (r+1).choose 2=r.choose 2+r := by rw [Nat.choose_succ_succ];simp [Nat.add_comm]
  have C : (((r+1).choose 2:ℕ):ℤ)*2=(r:ℤ)*(r+1) := by rw [B];push_cast;linear_combination H
  have Z:=nextDigit (r:ℤ)
  unfold P6 R6 coeff6
  have Y : 64*((((r+1).choose 2:ℕ):ℤ)^6-((r.choose 2:ℕ):ℤ)^6)=(r:ℤ)^6*((r+1)^6-(r-1)^6) := by
    calc _ = ((((r+1).choose 2:ℕ):ℤ)*2)^6-(((r.choose 2:ℕ):ℤ)*2)^6 := by ring
         _ = _ := by rw [C,H];ring
  apply mul_left_cancel₀ (by decide : (64:ℤ) ≠ 0)
  linear_combination 18432*Y+Z
theorem digits6 (r a : ℕ) (ha : 0 < a) (hr : 2 ≤ r)
    (H : denom r a 6 ≡ denom (r+1) a 6 [MOD a^(6*(r+1))]) :
    ∃ j : ℕ, P6 r=(a:ℤ)^6*j ∧ (a:ℤ)^6 ∣ 18432*(j:ℤ)+R6 r := by
  have D := firstDigit r (r+1) a 6 (by omega) (by omega) ha H
  obtain ⟨j,hj⟩ := D
  have hpp : r^6 ≤ (r+1)^6 := Nat.pow_le_pow_left (by omega) _
  have Pj : P6 r=(a:ℤ)^6*j := by
    change ((r:ℤ)+1)^6-(r:ℤ)^6=(a:ℤ)^6*j
    have L : ((r:ℤ)+1)^6=(r:ℤ)^6+(a:ℤ)^6*j := by exact_mod_cast (show (r+1)^6=r^6+a^6*j by omega)
    linear_combination L
  refine ⟨j,Pj,?_⟩
  have D2 := secondDigit r (r+1) a 6 hr (by omega) ha H
  obtain ⟨k,hk⟩ := D2.dvd
  push_cast at hk
  have nz : (a:ℤ)^6 ≠ 0 := by positivity
  have J : (j:ℤ)+((((r+1).choose 2:ℕ):ℤ)^6-((r.choose 2:ℕ):ℤ)^6)=(a:ℤ)^6*k := by
    apply mul_left_cancel₀ nz
    unfold P6 at Pj
    linear_combination hk - Pj
  refine ⟨18432*k-coeff6 r*j,?_⟩
  have E := chooseID6 r (by omega)
  linear_combination 18432*J - E - coeff6 r*Pj
theorem statistic6 (r a:ℕ) (ha:0 < a) (hr:2 ≤ r)
    (H:denom r a 6 ≡ denom (r+1) a 6 [MOD a^(6*(r+1))]) :
    ∃ j:ℕ, ∃ I:ℤ, P6 r=(a:ℤ)^6*j ∧ R6 r+18432*(j:ℤ) = I*(a:ℤ)^6 ∧ quarticTest I (corr I j r) r = 0 := by
  obtain ⟨j,J,I,K⟩ := digits6 r a ha hr H
  have E:R6 r+18432*(j:ℤ)=I*(a:ℤ)^6 := by linear_combination K
  exact ⟨j,I,J,E,quarticZero r j I (literalIntegrated a r j I J E)⟩
end Spacing
end
section
namespace Spacing
/- Fixed rational predicted by the two integer statistics of the sixfold binomial score. -/
end Spacing
end
section
namespace Spacing
theorem oddStatistic (a i j r:ℤ) (A:Odd a) (K:18432*j+14285*r^4+27930*r^3+20361*r^2+6076*r+495=a^6*i) : Odd i := by
  obtain ⟨x,X⟩:=A
  rcases Int.even_or_odd r with Q|Q <;> obtain ⟨y,Y⟩:=Q
  all_goals
    by_contra C
    have E : Even i := by
      rcases Int.even_or_odd i with h|h
      · exact h
      · exact False.elim (C h)
    obtain ⟨z,Z⟩:=E
    rw [X,Y,Z] at K
    ring_nf at K
    omega
end Spacing
end
section
namespace FastCensus
def scale : ℕ:=100000000
def baseI (G:ℕ):ℕ:=(93*G+2857)%5714
def zH (I G x:ℤ):ℤ:=40812245*(14285*G*x^2-206378368*I*x)+18432*(17142*I)^2
def bracketGate (G T:ℕ):Bool:=decide (206378368*scale≤2*14285*G*T ∧
     zH scale G T≤0 ∧ 0<zH scale G ((T:ℤ)+1))
def digitGate (I G r:ℕ):Bool:=
  let w:=I*(17142*r+9339)+G
  if w%40812245=0 then decide (((r+1)^6-r^6)%(w/40812245)≠0) else true
theorem digitGate_sound (I G r j:ℕ) (J:I*(17142*r+9339)+G=40812245*j)
    (div:j∣(r+1)^6-r^6) (test:digitGate I G r=true):False:=by
  simp only [digitGate,J,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0<40812245),if_true] at test
  exact (of_decide_eq_true test) (Nat.mod_eq_zero_of_dvd div)
def rankGate6 (G T n:ℕ):Bool:=
  let I:=baseI G+5714*n
  if I≤400000 then
    let r:=I*T/scale
    digitGate I G r && digitGate I G (r+1)
  else true
def packedGate (G T:ℕ):Bool:=bracketGate G T && (List.range 71).all (rankGate6 G T)
theorem packedGate_sound (G T I r j:ℕ) (Ihi:I≤400000) (o:Odd I) (even:Even G)
    (period:2857∣(G:ℤ)+9339*(I:ℤ)) (C:packedGate G T=true)
    (cand:r=I*T/scale ∨ r=I*T/scale+1)
    (J:I*(17142*r+9339)+G=40812245*j) (div:j∣(r+1)^6-r^6):False:=by
  obtain ⟨k,K⟩:=o;obtain ⟨v,V⟩:=even;obtain ⟨w,W⟩:=period
  let z:ℤ:=(v:ℤ)+9339*(k:ℤ)+4669-1428*w
  have W':w=2*z+1:=by
    dsimp only [z];rw [V,K] at W;push_cast at W
    linear_combination -W
  have modI:I≡93*G+2857 [MOD 5714]:=Nat.modEq_iff_dvd.mpr (by
    refine ⟨-(152*(I:ℤ)-93*z-47),?_⟩
    push_cast
    linear_combination 93*W+265701*W')
  have B:I%5714=baseI G:=modI
  have id:baseI G+5714*(I/5714)=I:=by rw [←B];exact Nat.mod_add_div I 5714
  have lt:I/5714<71:=(Nat.div_lt_iff_lt_mul (by decide : 0<5714)).mpr (by omega)
  change (bracketGate G T && (List.range 71).all (rankGate6 G T))=true at C
  simp only [Bool.and_eq_true] at C
  have ok:(List.range 71).all (rankGate6 G T)=true:=C.2
  have X:rankGate6 G T (I/5714)=true:=List.all_eq_true.mp ok (I/5714) (List.mem_range.mpr lt)
  change (if baseI G+5714*(I/5714)≤400000 then
    digitGate (baseI G+5714*(I/5714)) G ((baseI G+5714*(I/5714))*T/scale) &&
      digitGate (baseI G+5714*(I/5714)) G ((baseI G+5714*(I/5714))*T/scale+1) else true)=true at X
  rw [id,if_pos Ihi] at X
  simp only [Bool.and_eq_true] at X
  obtain ⟨L,R⟩:=X
  rcases cand with h|h
  · rw [←h] at L;exact digitGate_sound I G r j J div L
  · rw [←h] at R;exact digitGate_sound I G r j J div R
def sheet0 : List (ℕ×ℕ) := [(2,722360341715),(4,361180138705),(6,240786737702),(8,180590037200),(10,144472016899),(12,120393336698),(14,103194279412),(16,90294986448),(18,80262203031),(20,72235976297),(22,65669063515),(24,60196636197),(26,55566120773),(28,51597107554),(30,48157296096),(32,45147461071),(34,42491724284),(36,40131069363),(38,38018904433),(40,36117955996),(42,34398050267),(44,32834499605),(46,31406909870),(48,30098285946),(50,28894351936)]
def sheet1 : List (ℕ×ℕ) := [(52,27783028234),(54,26754024807),(56,25798521624),(58,24908915213),(60,24078615896),(62,23301884276),(64,22573698383),(66,21889644968),(68,21245829990),(70,20638804438),(72,20065502529),(74,19523189912),(76,19009420064),(78,18521997388),(80,18058945845),(82,17618482183),(84,17198992981),(86,16799014905),(88,16417217650),(90,16052389162),(92,15703422782),(94,15369306036),(96,15049110820),(98,14741984797),(100,14447143815)]
def sheet2 : List (ℕ×ℕ) := [(102,14163865225),(104,13891481964),(106,13629377318),(108,13376980251),(110,13133761259),(112,12899228659),(114,12672925274),(116,12454425454),(118,12243332407),(120,12039275795),(122,11841909564),(124,11650909985),(126,11465973886),(128,11286817039),(130,11113172710),(132,10944790331),(134,10781434292),(136,10622882842),(138,10468927086),(140,10319370066),(142,10174025920),(144,10032719112),(146,9895283722),(148,9761562803),(150,9631407775)]
def sheet3 : List (ℕ×ℕ) := [(152,9504677879),(154,9381239669),(156,9260966541),(158,9143738302),(160,9029440770),(162,8917965399),(164,8809208939),(166,8703073117),(168,8599464338),(170,8498293412),(172,8399475299),(174,8302928867),(176,8208576672),(178,8116344751),(180,8026162428),(182,7937962134),(184,7851679238),(186,7767251888),(188,7684620865),(190,7603729442),(192,7524523257),(194,7446950190),(196,7370960246),(198,7296505452),(200,7223539755)]
def sheet4 : List (ℕ×ℕ) := [(202,7152018922),(204,7081900459),(206,7013143520),(208,6945708829),(210,6879558609),(212,6814656506),(214,6750967526),(216,6688457972),(218,6627095383),(220,6566848476),(222,6507687100),(224,6449582177),(226,6392505659),(228,6336430484),(230,6281330529),(232,6227180574),(234,6173956259),(236,6121634051),(238,6070191207),(240,6019605745),(242,5969856405),(244,5920922629),(246,5872784524),(248,5825422840),(250,5778818943)]
def sheet5 : List (ℕ×ℕ) := [(252,5732954790),(254,5687812907),(256,5643376366),(258,5599628764),(260,5556554202),(262,5514137267),(264,5472363013),(266,5431216943),(268,5390684993),(270,5350753517),(272,5311409268),(274,5272639388),(276,5234431390),(278,5196773148),(280,5159652880),(282,5123059141),(284,5086980807),(286,5051407065),(288,5016327403),(290,4981731598),(292,4947609708),(294,4913952062),(296,4880749248),(298,4847992110),(300,4815671734)]
def sheet6 : List (ℕ×ℕ) := [(302,4783779443),(304,4752306786),(306,4721245537),(308,4690587681),(310,4660325410),(312,4630451117),(314,4600957389),(316,4571836998),(318,4543082902),(320,4514688232),(322,4486646291),(324,4458950546),(326,4431594627),(328,4404572316),(330,4377877549),(332,4351504405),(334,4325447107),(336,4299700016),(338,4274257623),(340,4249114553),(342,4224265554),(344,4199705497),(346,4175429371),(348,4151432280),(350,4127709443)]
def sheet7 : List (ℕ×ℕ) := [(352,4104256183),(354,4081067931),(356,4058140222),(358,4035468689),(360,4013049061),(362,3990877164),(364,3968948914),(366,3947260317),(368,3925807466),(370,3904586537),(372,3883593791),(374,3862825566),(376,3842278279),(378,3821948424),(380,3801832568),(382,3781927349),(384,3762229475),(386,3742735725),(388,3723442942),(390,3704348033),(392,3685447970),(394,3666739785),(396,3648220573),(398,3629887483),(400,3611737724)]
def sheet8 : List (ℕ×ℕ) := [(402,3593768560),(404,3575977308),(406,3558361339),(408,3540918076),(410,3523644992),(412,3506539607),(414,3489599491),(416,3472822261),(418,3456205579),(420,3439747151),(422,3423444727),(424,3407296100),(426,3391299102),(428,3375451610),(430,3359751536),(432,3344196833),(434,3328785491),(436,3313515538),(438,3298385036),(440,3283392085),(442,3268534816),(444,3253811397),(446,3239220026),(448,3224758935),(450,3210426387)]
def sheet9 : List (ℕ×ℕ) := [(452,3196220676),(454,3182140126),(456,3168183089),(458,3154347947),(460,3140633111),(462,3127037019),(464,3113558134),(466,3100194947),(468,3086945976),(470,3073809762),(472,3060784872),(474,3047869896),(476,3035063450),(478,3022364171),(480,3009770719),(482,2997281777),(484,2984896049),(486,2972612262),(488,2960429161),(490,2948345514),(492,2936360108),(494,2924471750),(496,2912679266),(498,2900981501),(500,2889377318)]
def allSheets6 : List (ℕ×ℕ) := sheet0++sheet1++sheet2++sheet3++sheet4++sheet5++sheet6++sheet7++sheet8++sheet9
def namedGate (x:ℕ×ℕ):Bool:=packedGate x.1 x.2
private theorem rowKeys0 : sheet0.map Prod.fst=(List.range 25).map (fun i=>2*(0+i)+2):=by decide
private theorem rowKeys1 : sheet1.map Prod.fst=(List.range 25).map (fun i=>2*(25+i)+2):=by decide
private theorem rowKeys2 : sheet2.map Prod.fst=(List.range 25).map (fun i=>2*(50+i)+2):=by decide
private theorem rowKeys3 : sheet3.map Prod.fst=(List.range 25).map (fun i=>2*(75+i)+2):=by decide
private theorem rowKeys4 : sheet4.map Prod.fst=(List.range 25).map (fun i=>2*(100+i)+2):=by decide
private theorem rowKeys5 : sheet5.map Prod.fst=(List.range 25).map (fun i=>2*(125+i)+2):=by decide
private theorem rowKeys6 : sheet6.map Prod.fst=(List.range 25).map (fun i=>2*(150+i)+2):=by decide
private theorem rowKeys7 : sheet7.map Prod.fst=(List.range 25).map (fun i=>2*(175+i)+2):=by decide
private theorem rowKeys8 : sheet8.map Prod.fst=(List.range 25).map (fun i=>2*(200+i)+2):=by decide
private theorem rowKeys9 : sheet9.map Prod.fst=(List.range 25).map (fun i=>2*(225+i)+2):=by decide
theorem memberSix (G:ℕ) (h:Even G) (L:0<G) (U:G≤500):∃ T:ℕ,(G,T)∈allSheets6:=by
  obtain ⟨k,K⟩:=h
  let i:=k-1
  have B:i < 250:=by dsimp [i];omega
  have E:2*i+2=G:=by dsimp [i];omega
  have bridge (s:List (ℕ×ℕ)) (b:ℕ)
      (hp:s.map Prod.fst=(List.range 25).map (fun u=>2*(b+u)+2))
      (hs:∀ x,x∈s → x∈allSheets6) (lb:b ≤ i) (ub:i < b+25) : ∃ T:ℕ,(G,T)∈allSheets6:=by
    have H:G∈s.map Prod.fst:=by
      rw [hp]
      exact List.mem_map.mpr ⟨i-b,List.mem_range.mpr (by omega),by omega⟩
    obtain ⟨⟨g,t⟩,hg,eg⟩:=List.mem_map.mp H
    change g=G at eg
    subst g
    exact ⟨t,hs (G,t) hg⟩
  by_cases u0:i < 25
  · exact bridge sheet0 0 rowKeys0 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u1:i < 50
  · exact bridge sheet1 25 rowKeys1 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u2:i < 75
  · exact bridge sheet2 50 rowKeys2 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u3:i < 100
  · exact bridge sheet3 75 rowKeys3 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u4:i < 125
  · exact bridge sheet4 100 rowKeys4 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u5:i < 150
  · exact bridge sheet5 125 rowKeys5 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u6:i < 175
  · exact bridge sheet6 150 rowKeys6 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u7:i < 200
  · exact bridge sheet7 175 rowKeys7 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  by_cases u8:i < 225
  · exact bridge sheet8 200 rowKeys8 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
  exact bridge sheet9 225 rowKeys9 (by intro x hx;simp only [allSheets6,List.mem_append];tauto) (by omega) (by omega)
end FastCensus
end
section
namespace FastCensus
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate0:sheet0.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate1:sheet1.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate2:sheet2.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate3:sheet3.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate4:sheet4.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate5:sheet5.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate6:sheet6.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate7:sheet7.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate8:sheet8.all namedGate=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem fixedGate9:sheet9.all namedGate=true:=by decide
end FastCensus
end
section
namespace FastCensus
theorem kernelCensus6:allSheets6.all namedGate=true:=by
  simp only [allSheets6,List.all_append,fixedGate0,fixedGate1,fixedGate2,fixedGate3,fixedGate4,fixedGate5,fixedGate6,fixedGate7,fixedGate8,fixedGate9,Bool.true_and]
noncomputable def rest6 (v g s y p:ℝ):ℝ:=
  27930*v+20361*g+6076*g*s+495*g*s^2-317877504-179644416*s-36189440*s^2+
  (18432/40812245)*(2*17142*p*y+p^2*y*s)
theorem boundRest6 (v g s y p:ℝ) (vl:14000≤v) (vh:v≤15000)
    (gl:0 ≤ g) (gh:g≤1) (sl:0 ≤ s) (sh:s≤1/400000)
    (yl:0≤y) (yh:y≤1/28) (pl:0≤p) (ph:p≤9340):
    73000000<rest6 v g s y p ∧ rest6 v g s y p<102000000:=by
  have s1:s≤1:=by linarith
  have s28:s≤1/28:=by linarith
  have ss:s^2≤(1/400000:ℝ)^2:=pow_le_pow_left₀ sl sh 2
  have gs:g*s≤1:=by simpa only [one_mul,mul_one] using mul_le_mul gh s1 sl (zero_le_one' ℝ)
  have gs2:g*s^2≤1:=by
    have Z:s^2≤1:=(pow_le_pow_left₀ sl s1 2).trans (by norm_num)
    simpa only [one_mul,mul_one] using mul_le_mul gh Z (sq_nonneg s) (zero_le_one' ℝ)
  have py:p*y≤9340*(1/28):=mul_le_mul ph yh yl (by norm_num)
  have p2:p^2≤(9340:ℝ)^2:=pow_le_pow_left₀ pl ph 2
  have three:p^2*y*s≤9340^2*(1/28)*(1/28):=by gcongr
  have non:0≤(18432/40812245:ℝ)*(2*17142*p*y+p^2*y*s):=by positivity
  have cap:(18432/40812245:ℝ)*(2*17142*p*y+p^2*y*s)<5800:=by nlinarith only [py,three]
  unfold rest6
  constructor
  · nlinarith only [vl,gl,mul_nonneg gl sl,mul_nonneg gl (sq_nonneg s),sh,ss,non]
  · nlinarith only [vh,gh,gs,gs2,sl,sq_nonneg s,cap]
noncomputable def h6 (I G x:ℝ):ℝ:=40812245*(14285*G*x^2-206378368*I*x)+18432*(17142*I)^2
noncomputable def q6 (I G r:ℝ):ℝ:=40812245*G*(14285*r^4+27930*r^3+20361*r^2+6076*r+495)
   -40812245*I*(206378368*r^3+317877504*r^2+179644416*r+36189440)
   +18432*(I*(17142*r+9339)+G)^2
theorem trueQuadraticBracket (I G r:ℝ) (ipos:1≤I) (gpos:0<G) (gh:G≤500)
    (rlo:400000≤r) (low:14000*I<r*G) (high:r*G<15000*I) (Q:q6 I G r=0):
    h6 I G r<0 ∧ 0<h6 I G (r+1):=by
  have ip:0<I:=by linarith
  have rp:0<r:=by linarith
  have gi:G≤I:=by
    have J:=mul_le_mul_of_nonneg_right rlo gpos.le
    nlinarith only [J,high,ipos]
  have ir:I/r≤1/28:=by
    apply (div_le_iff₀ rp).mpr
    have J:=mul_le_mul_of_nonneg_left gh rp.le
    nlinarith only [low,J]
  let V:=r*G/I
  let g:=G/I
  let s:=1/r
  let y:=I/r
  let p:=9339+G/I
  have C:=boundRest6 V g s y p ((le_div_iff₀ ip).mpr low.le) ((div_le_iff₀ ip).mpr high.le)
    (div_nonneg gpos.le ip.le) ((div_le_one ip).mpr gi) (one_div_pos.mpr rp).le
    (one_div_le_one_div_of_le (by norm_num) rlo) (div_nonneg ip.le rp.le) ir
    (by dsimp only [p];positivity) (by dsimp only [p];linarith only [(div_le_one ip).mpr gi])
  have E:q6 I G r-r^2*h6 I G r=(40812245*I*r^2)*rest6 V g s y p:=by
    dsimp only [q6,h6,rest6,V,g,s,y,p];field_simp [ip.ne',rp.ne'] <;> ring
  have S:0<(40812245:ℝ)*I*r^2:=by positivity
  rw [Q,zero_sub] at E
  have lo' := mul_lt_mul_of_pos_left C.1 S
  have hi' := mul_lt_mul_of_pos_left C.2 S
  rw [←E] at lo' hi'
  have sl:0<r^2:=sq_pos_of_pos rp
  have N:h6 I G r<0:=by
    by_contra! h
    nlinarith only [lo',S,mul_nonneg sl.le h]
  have hh:-(40812245*I*102000000)<h6 I G r:=by
    by_contra! h
    have K:=mul_le_mul_of_nonneg_left h sl.le
    nlinarith only [hi',K]
  have T:h6 I G (r+1)-h6 I G r=40812245*(28570*(r*G)+14285*G-206378368*I):=by unfold h6;ring
  refine ⟨N,?_⟩
  nlinarith only [T,hh,low,gpos,ipos]
/-- Scale-specific version of the same true binomial quadratic; no general root-solver oracle. -/
theorem h6scale (I G S x:ℝ):h6 (S*I) G (S*x)=S^2*h6 I G x:=by unfold h6;ring
theorem h6inc (I G x y:ℝ) (gp:0≤G) (xy:x≤y) (inc:206378368*I≤2*14285*G*x):
    h6 I G x≤h6 I G y:=by
  have h:=mul_nonneg (sub_nonneg.mpr xy) gp
  have h':=mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr inc)
  have B:=mul_nonneg (sq_nonneg (y-x)) gp
  dsimp only [h6];nlinarith only [h',B]
theorem trueTwoRows (I G r T S:ℝ) (ip:0<I) (gp:0<G) (sp:0<S) (imax:I≤S)
   (IR:206378368*I≤2*14285*G*r) (TB:206378368*S≤2*14285*G*T)
   (L:h6 I G r<0) (U:0<h6 I G (r+1)) (A:h6 S G T≤0) (B:0<h6 S G (T+1)):
    I*T<S*(r+1) ∧ S*r<I*T+S:=by
  have i2:0<I^2:=sq_pos_of_pos ip
  have s2:0<S^2:=sq_pos_of_pos sp
  have l:=mul_neg_of_pos_of_neg s2 L
  have u:=mul_pos s2 U
  have a:=mul_nonpos_of_nonneg_of_nonpos i2.le A
  have b:=mul_pos i2 B
  rw [←h6scale] at l u a b
  rw [mul_comm I S] at a b
  constructor
  · by_contra! v
    have slope:206378368*(S*I)≤2*14285*G*(S*(r+1)):=by
      nlinarith only [mul_le_mul_of_nonneg_left IR sp.le,mul_nonneg sp.le gp.le]
    have K:=h6inc (S*I) G (S*(r+1)) (I*T) gp.le v slope
    linarith
  · by_contra! v
    have ord:I*(T+1)≤S*r:=by nlinarith only [v,imax]
    have slope:206378368*(S*I)≤2*14285*G*(I*(T+1)):=by
      nlinarith only [mul_le_mul_of_nonneg_left TB ip.le,mul_nonneg ip.le gp.le]
    have K:=h6inc (S*I) G (I*(T+1)) (S*r) gp.le ord slope
    linarith
end FastCensus
end
section
namespace FastCensus
theorem castZH (I G x:ℤ):((zH I G x:ℤ):ℝ)=h6 (I:ℝ) (G:ℝ) (x:ℝ):=by simp [zH,h6]
theorem castQQ (I G x:ℤ):((Spacing.quarticTest I G x:ℤ):ℝ)=q6 (I:ℝ) (G:ℝ) (x:ℝ):=by
  simp [Spacing.quarticTest,Spacing.R6,Spacing.S6,Spacing.L6,q6]
/-- Complete fixed-binomial high-weight census from two digits; there is no adaptive search in the kernel. -/
theorem fastCensusComplete6 (I G r j:ℕ) (Ipos:0<I) (Iodd:Odd I) (Ihi:I≤400000)
    (Gpos:0<G) (Ghi:G≤500) (je:Odd j) (R:400000≤r)
    (left:14000*I<r*G) (right:r*G<15000*I)
    (J:I*(17142*r+9339)+G=40812245*j) (div:j∣(r+1)^6-r^6)
    (period:2857∣(G:ℤ)+9339*(I:ℤ))
    (Q:Spacing.quarticTest I G r=0):False:=by
  have E:Even G:=by
    obtain ⟨ji,JJ⟩:=je
    obtain ⟨ii,II⟩:=Iodd
    have X:I*(17142*r+9339)=17142*(I*r)+9339*I:=by ring
    rw [X] at J
    exact ⟨G/2,by omega⟩
  obtain ⟨T,mem⟩:=memberSix G E Gpos Ghi
  have C:packedGate G T=true:=List.all_eq_true.mp kernelCensus6 (G,T) mem
  have BC:=C
  simp only [packedGate,Bool.and_eq_true] at BC
  have B:=BC.1
  change decide (_ ∧ _ ∧ _)=true at B
  obtain ⟨db,lb,ub⟩:=of_decide_eq_true B
  have db':206378368*(scale:ℝ)≤2*14285*(G:ℝ)*T:=by exact_mod_cast db
  have lb':h6 scale G T≤0:=by
    have H:((zH scale G T:ℤ):ℝ)≤0:=by exact_mod_cast lb
    simpa only [castZH,Int.cast_natCast] using H
  have ub':0<h6 scale G ((T:ℝ)+1):=by
    have H:(0:ℝ)<((zH scale G ((T:ℤ)+1):ℤ):ℝ):=by exact_mod_cast ub
    simpa only [castZH,Int.cast_natCast,Int.cast_add,Int.cast_one] using H
  have qp:q6 I G r=0:=by
    have H:=castQQ (I:ℤ) (G:ℤ) (r:ℤ)
    rw [Q] at H
    simpa only [Int.cast_zero,Int.cast_natCast] using H.symm
  have RL:(14000:ℝ)*I<(r:ℝ)*G:=by exact_mod_cast left
  have RU:(r:ℝ)*G<15000*(I:ℝ):=by exact_mod_cast right
  have ip:0<(I:ℝ):=by exact_mod_cast Ipos
  have gp:0<(G:ℝ):=by exact_mod_cast Gpos
  have di:206378368*(I:ℝ)≤2*14285*(G:ℝ)*r:=by nlinarith only [RL,ip]
  obtain ⟨L,U⟩:=trueQuadraticBracket I G r (by exact_mod_cast (show 1≤I by omega)) gp (by exact_mod_cast Ghi)
    (by exact_mod_cast R) RL RU qp
  have Is:(I:ℝ)≤ scale:=by exact_mod_cast (show I≤ scale by unfold scale;omega)
  obtain ⟨hl,hu⟩:=trueTwoRows I G r T scale ip gp (by norm_num [scale]) Is di db' L U lb' ub'
  have A:I*T<scale*(r+1):=by exact_mod_cast hl
  have D:scale*r<I*T+scale:=by exact_mod_cast hu
  have opt:r=I*T/scale ∨ r=I*T/scale+1:=by unfold scale at A D ⊢;omega
  exact packedGate_sound G T I r j Ihi Iodd E period C opt J div
end FastCensus
end
section
namespace Spacing
/-- The actual second denominator digit alone excludes all rows below the finite high-row threshold. -/
theorem firstSize (r:ℤ) (R:0 ≤ r) : P6 r ≤ 6*(r+1)^5 ∧ R6 r ≤ 14285*(r+1)^4 := by
  constructor <;> apply sub_nonneg.mp
  · unfold P6;ring_nf;positivity
  · unfold R6;ring_nf;positivity
theorem minimumHighRow (a r j I:ℤ) (A:30000 ≤ a) (R:0 ≤ r) (J:0 ≤ j)
    (P:P6 r=a^6*j) (M:R6 r+18432*j=I*a^6) : 0 < I ∧ 400000 ≤ r := by
  have ap:0<a:=by omega
  have a0:=pow_nonneg ap.le 6
  have ip:0<I:=by
    by_contra! h
    have H:=mul_nonpos_of_nonpos_of_nonneg h a0
    have R0:0<R6 r:=by unfold R6;positivity
    linarith
  refine ⟨ip,?_⟩
  by_contra! small
  have b:r+1 ≤ 400000:=by omega
  have B4:=pow_le_pow_left₀ (show 0≤r+1 by omega) b 4
  have B5:=pow_le_pow_left₀ (show 0≤r+1 by omega) b 5
  have A6:=pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 30000) A 6
  obtain ⟨pU,rU⟩:=firstSize r R
  have jcap:j<1000:=by
    apply lt_of_mul_lt_mul_left _ a0
    nlinarith only [pU,P,B5,A6]
  have V:=mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ I by omega) a0
  nlinarith only [M,rU,B4,jcap,V,A6]
end Spacing
end
section
namespace Spacing
theorem literalBounds (r:ℤ) (hr:400000 ≤ r) :
    14285*r^4 ≤ R6 r ∧ R6 r < 14286*r^4 ∧
    206378368*r^3 ≤ S6 r ∧ S6 r < 206380000*r^3 := by
  obtain ⟨u,U,E⟩ : ∃u:ℤ,0≤u ∧ r=400000+u := ⟨r-400000,by omega,by omega⟩
  subst r
  refine ⟨?_,?_,?_,?_⟩
  · apply sub_nonneg.mp;unfold R6;ring_nf;positivity
  · apply sub_pos.mp;unfold R6;ring_nf;positivity
  · apply sub_nonneg.mp;unfold S6;ring_nf;positivity
  · apply sub_pos.mp;unfold S6;ring_nf;positivity
theorem correctionInterval (I j r:ℤ) (hr:400000 ≤ r) (Ipos:0<I)
    (E:j*(R6 r+18432*j)=I*P6 r)
    (small:1000*40812245*18432*j^2 < I*S6 r) :
    14000*I < r*corr I j r ∧ r*corr I j r < 15000*I := by
  have B:=correctionIdentity r j I E
  obtain ⟨Rlo,Rhi,Slo,Shi⟩:=literalBounds r hr
  have rpos:0<r := by omega
  have Rpos:0<R6 r := lt_of_lt_of_le (by positivity) Rlo
  have A:=mul_le_mul_of_nonneg_left Slo rpos.le
  have A':=mul_lt_mul_of_pos_left Shi rpos
  have J:14000*1000*R6 r < 999*r*S6 r := by nlinarith only [A,Rhi,pow_pos rpos 4]
  have J':r*S6 r < 15000*R6 r := by nlinarith only [A',Rlo,pow_pos rpos 4]
  constructor
  · have K:=mul_lt_mul_of_pos_left J Ipos
    have H:999*I*S6 r < 1000*corr I j r*R6 r := by nlinarith only [B,small]
    have V:=mul_lt_mul_of_pos_left H rpos
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ 1000*R6 r by positivity)
    nlinarith only [K,V]
  · have K:=mul_lt_mul_of_pos_left J' Ipos
    have H:corr I j r*R6 r ≤ I*S6 r := by nlinarith only [B,sq_nonneg j]
    have V:=mul_le_mul_of_nonneg_left H rpos.le
    apply lt_of_mul_lt_mul_right _ Rpos.le
    nlinarith only [K,V]
/-- Polynomial (no real powers) form of the sixth-power high-weight row calibration. -/
theorem sexticScales (a r:ℤ) (A:30000 ≤ a) (R:400000 ≤ r)
    (window:1000000*(r+1)^2 ≤ 5112121*a^3) :
    (r+1)^4 ≤ 27*a^6 ∧ 10000*(r+1) ≤ 131*a^2 := by
  have ap:0<a := by omega
  have W:=pow_le_pow_left₀ (show 0 ≤ 1000000*(r+1)^2 by positivity) window 2
  have V:=mul_le_mul_of_nonneg_right A (pow_nonneg ap.le 3)
  constructor
  · nlinarith only [W,pow_nonneg ap.le 6]
  · by_contra! contra
    have B:=pow_lt_pow_left₀ contra (show 0≤131*a^2 by positivity) (by decide : (2:ℕ)≠0)
    nlinarith only [B,window,V,pow_nonneg ap.le 3]
theorem upperDiff6 (r:ℤ) (R:400000 ≤ r) : P6 r ≤ 6*(r+1)^5 ∧ P6 r ≤ 7*r^5 := by
  obtain ⟨t,T,E⟩ : ∃ t:ℤ,0≤t ∧ r=400000+t:=⟨r-400000,by omega,by omega⟩
  subst r
  constructor <;> apply sub_nonneg.mp <;> unfold P6 <;> ring_nf <;> positivity
theorem sexticFirstQuot (a r j:ℤ) (A:30000 ≤ a) (R:400000 ≤ r)
    (cap:(r+1)^4 ≤ 27*a^6) (digit:P6 r=a^6*j) :
    j ≤ 162*(r+1) ∧ j ≤ 170*r := by
  have ap:0<a:=by omega
  have zp:0<r+1:=by omega
  have C:=mul_le_mul_of_nonneg_right cap zp.le
  have V: j ≤ 162*(r+1) := by
    apply (le_of_mul_le_mul_left _ (pow_pos ap 6))
    nlinarith only [(upperDiff6 r R).1,digit,C]
  constructor
  · exact V
  · omega
end Spacing
end
section
namespace Spacing
theorem sexticSecondQuot (a r j I:ℤ) (A:30000 ≤ a) (R:400000 ≤ r)
    (J:0 ≤ j) (Ipos:0 < I) (P:P6 r=a^6*j) (M:R6 r+18432*j=I*a^6)
    (window:1000000*(r+1)^2 ≤ 5112121*a^3) :
    I ≤ 400000 ∧ 30*I < r ∧ 2000*j ≤ I*r := by
  obtain ⟨win4,win1⟩:=sexticScales a r A R window
  obtain ⟨jn,_⟩:=sexticFirstQuot a r j A R win4 P
  obtain ⟨Rlo,Rhi,_,_⟩:=literalBounds r R
  have ap:0<a:=by omega
  have rp:0<r:=by omega
  have np:0<r+1:=by omega
  have Z: 18432*162 < (r+1)^3 := by
    have V:=pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 400000) (show (400000:ℤ) ≤ r+1 by omega) 3
    norm_num at V;omega
  have ZZ:=mul_lt_mul_of_pos_right Z np
  have r4:=pow_le_pow_left₀ rp.le (show r ≤ r+1 by omega) 4
  have I4:I*a^6 < 14287*(r+1)^4 := by nlinarith only [M,jn,ZZ,Rhi,r4]
  refine ⟨?_,?_,?_⟩
  · apply (le_of_mul_le_mul_right _ (pow_pos ap 6))
    nlinarith only [I4,win4,pow_nonneg ap.le 6]
  · have V:=pow_le_pow_left₀ (show 0≤10000*(r+1) by positivity) win1 3
    have B:=mul_le_mul_of_nonneg_right V np.le
    have gap:1001*r ≥ 1000*(r+1):=by omega
    have E:=mul_le_mul_of_nonneg_right gap (pow_nonneg ap.le 6)
    apply lt_of_mul_lt_mul_right _ (pow_nonneg ap.le 6)
    nlinarith only [I4,B,E,pow_pos ap 6,mul_pos rp (pow_pos ap 6)]
  · have Y:=literalIntegrated a r j I P M
    have C:=mul_le_mul_of_nonneg_left Rlo J
    have D:=mul_le_mul_of_nonneg_left (upperDiff6 r R).2 Ipos.le
    apply (le_of_mul_le_mul_right _ (pow_pos rp 4))
    nlinarith only [Y,C,D,sq_nonneg j,mul_nonneg J (pow_nonneg rp.le 4)]
theorem correctionSmall (a r j I:ℤ) (A:30000 ≤ a) (R:400000 ≤ r)
    (J:0 ≤ j) (Ipos:0 < I) (P:P6 r=a^6*j) (M:R6 r+18432*j=I*a^6)
    (window:1000000*(r+1)^2 ≤ 5112121*a^3) :
    1000*40812245*18432*j^2 < I*S6 r := by
  obtain ⟨win4,_⟩:=sexticScales a r A R window
  obtain ⟨_,jr⟩:=sexticFirstQuot a r j A R win4 P
  obtain ⟨_,_,jI⟩:=sexticSecondQuot a r j I A R J Ipos P M window
  have rp:0<r:=by omega
  have B:=mul_le_mul jr jI (by positivity : 0 ≤ 2000*j) (by positivity : 0≤170*r)
  have V:=mul_le_mul_of_nonneg_right R (mul_nonneg Ipos.le (sq_nonneg r))
  have C:=mul_le_mul_of_nonneg_left (literalBounds r R).2.2.1 Ipos.le
  nlinarith only [B,V,C,mul_pos Ipos (sq_pos_of_pos rp)]
open GPWeightedCutoff
/-- For every high weight in the established binomial window, the actual consecutive
denominator digits are inconsistent. Uses the compact exact quadratic bracket and the three original-digit remainders. -/
theorem highDenomFastExcluded (a r:ℕ) (A:30000 ≤ a) (AO:Odd a) (R:2 ≤ r)
    (win:1000000*((r:ℤ)+1)^2 ≤ 5112121*(a:ℤ)^3)
    :
    ¬ denom r a 6 ≡ denom (r+1) a 6 [MOD a^(6*(r+1))] := by
  intro H
  obtain ⟨j,I,P,M,zero⟩:=statistic6 r a (by omega) R H
  have Ai:(30000:ℤ) ≤ a:=by exact_mod_cast A
  have J:(0:ℤ)≤j:=by exact_mod_cast Nat.zero_le j
  obtain ⟨ip,rmin⟩:=minimumHighRow a r j I Ai (by exact_mod_cast Nat.zero_le r) J P M
  obtain ⟨imax,rate,_⟩:=sexticSecondQuot a r j I Ai rmin J ip P M win
  have tiny:=correctionSmall a r j I Ai rmin J ip P M win
  obtain ⟨left,right⟩:=correctionInterval I j r rmin ip (literalIntegrated a r j I P M) tiny
  let G:=corr I j r
  change 14000*I < (r:ℤ)*G at left
  change (r:ℤ)*G < 15000*I at right
  have gp:0<G:=by by_contra! h;have C:=mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg r) h;omega
  have gh:G<500:=by
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg r);nlinarith only [right,rate]
  have ai:Odd (a:ℤ):=by obtain ⟨v,V⟩:=AO;exact ⟨v,by exact_mod_cast V⟩
  have io:Odd I:=by
    apply oddStatistic a I j r ai
    unfold R6 at M;linear_combination M
  let u:=I.toNat;let g:=G.toNat
  have U:(u:ℤ)=I:=Int.toNat_of_nonneg ip.le
  have B:(g:ℤ)=G:=Int.toNat_of_nonneg gp.le
  have ou:Odd u:=by obtain ⟨w,W⟩:=io;exact ⟨w.toNat,by omega⟩
  have F:2857 ∣ (g:ℤ)+9339*(u:ℤ):=by rw [U,B];exact parameterRemainder r j I
  have L:14000*u<r*g:=by exact_mod_cast (show 14000*(u:ℤ)<(r:ℤ)*(g:ℤ) by simpa only [U,B] using left)
  have V:r*g<15000*u:=by exact_mod_cast (show (r:ℤ)*(g:ℤ)<15000*(u:ℤ) by simpa only [U,B] using right)
  have Pnat:(r+1)^6=r^6+a^6*j:=by
    have X:((r:ℤ)+1)^6=(r:ℤ)^6+(a:ℤ)^6*j:=by unfold P6 at P;linear_combination P
    exact_mod_cast X
  have jo:Odd j:=by
    rcases Nat.even_or_odd j with ⟨z,Z⟩|O
    · rcases Nat.even_or_odd r with ⟨x,X⟩|⟨x,X⟩ <;> rw [X,Z] at Pnat <;> ring_nf at Pnat <;> omega
    · exact O
  have jc:u*(17142*r+9339)+g=40812245*j:=by
    have E:(u:ℤ)*(17142*(r:ℤ)+9339)+g=40812245*(j:ℤ):=by
      rw [U,B];dsimp only [G,corr,L6];ring
    exact_mod_cast E
  have jdiv:j∣(r+1)^6-r^6:=by
    rw [Pnat,Nat.add_sub_cancel_left];exact dvd_mul_left _ _
  exact FastCensus.fastCensusComplete6 u g r j (by omega) ou (by omega) (by omega) (by omega)
    jo (by omega) L V jc jdiv F (by rw [U,B];exact zero)
end Spacing
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower GPAllRows
/-- For every integral weight at least 30000 no actual adjacent pair in the sixth-power registered peak window ties. -/
theorem actualHighNoTie6 (a m r:ℕ) (lp:LowPair 6 a m r) (large:30000≤a):
    OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r≠OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1):=by
  intro tie
  let n:ℝ:=(r:ℝ)+1;let h:ℝ:=n/((a:ℝ)+1)
  have pp:0<(a:ℝ)+1:=by positivity
  have N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h:=by dsimp only [h,n];push_cast;field_simp [pp.ne']
  have coarse:391≤h → h≤(a:ℝ)+1:=by
    intro hg
    have X:=actualCoarseRegistered6 a m r lp (by omega) tie hg
    change h<(261/1000)*((a:ℝ)+1) at X
    linarith
  have fine:∀(_ : 391≤h), |registeredH 6 r a-(5/2+(1/h)*center6_1 (1/a)+(1/h)^2*center6_2 (1/a)+(1/h)^3*center6_3 (1/a))|≤(71/1000)*(1/h)^4:=
    fun L => actualSexticArithmeticBudget6 r a large h L N
  have X:=highWindowFromRegisteredTie6 a m r lp large tie coarse fine
  change 1000000*((r:ℝ)+1)^2≤5112121*(a:ℝ)^3 at X
  obtain ⟨_,_,oddA,_,_,ar,_,_,_,_,digits,_⟩:=lp
  exact highDenomFastExcluded a r large oddA (by omega) (by exact_mod_cast X) digits
end Spacing
end
end
section
namespace GPSexticSmallDirect
open GPWeightedCutoff
def digit6 (a r:ℕ):ℕ:=r^6+a^6*(r*(r-1)/2)^6
def goodRow6 (a r:ℕ):Bool:=
  if r^6 % a^6=(r+1)^6 % a^6 then decide ((digit6 a r)%(a^6)^2≠(digit6 a (r+1))%(a^6)^2) else true
def direct6 (a N:ℕ):Bool:=
  let m:=a^2
  (List.range m).all fun s=>
    if s^6%m=(s+1)^6%m then
      (List.range (N/m+1)).all fun q=>if q*m+s<N then goodRow6 a (q*m+s) else true
    else true
theorem sound (a N r:ℕ) (A:0<a) (R:2≤r) (low:r<N) (test:direct6 a N=true):
    ¬ denom r a 6 ≡ denom (r+1) a 6 [MOD a^(6*(r+1))] := by
  intro tie
  let m:=a^2
  have mp:0 < m:=pow_pos A _
  have P:r^6≡(r+1)^6 [MOD a^6]:=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r≤r+1) 6)).mpr
      (firstDigit r (r+1) a 6 (by omega) (by omega) A tie)
  have Q:r^6≡(r+1)^6 [MOD m]:=P.of_dvd (pow_dvd_pow a (by decide : 2≤6))
  have S:r%m≡r [MOD m]:=by simp [Nat.ModEq]
  have T: (r%m)^6%m=(r%m+1)^6%m:= (S.pow 6).trans (Q.trans (((S.add (Nat.ModEq.refl 1)).pow 6).symm))
  change (List.range m).all _=true at test
  obtain X:=List.all_eq_true.mp test (r%m) (List.mem_range.mpr (Nat.mod_lt _ mp))
  change (if (r%m)^6%m=(r%m+1)^6%m then
      (List.range (N/m+1)).all (fun q=>if q*m+r%m<N then goodRow6 a (q*m+r%m) else true)
      else true)=true at X
  rw [if_pos T] at X
  have sr:r/m<N/m+1:=Nat.lt_succ_of_le (Nat.div_le_div_right low.le)
  have Y:=List.all_eq_true.mp X (r/m) (List.mem_range.mpr sr)
  have id:r/m*m+r%m=r:=by simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div r m
  change (if r/m*m+r%m<N then goodRow6 a (r/m*m+r%m) else true)=true at Y
  rw [id,if_pos low] at Y
  unfold goodRow6 at Y
  have P':r^6 % a^6=(r+1)^6 % a^6:=P
  rw [if_pos P'] at Y
  have G:=secondDigit r (r+1) a 6 R (by omega) A tie
  apply of_decide_eq_true Y
  simpa only [digit6,Nat.choose_two_right,Nat.ModEq] using G
end GPSexticSmallDirect
end
section
namespace GPSexticSmallDirect
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRange0:([3,5,7,9] : List ℕ).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRange1:([11,13,15,17] : List ℕ).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRange2:([19,21,23,25] : List ℕ).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRange3:([27,29,31,33] : List ℕ).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRange4:([35,37,39,41] : List ℕ).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRange5:([43,45,47,49] : List ℕ).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by decide
end GPSexticSmallDirect
end
section
open Finset Set
namespace FluxPoly
open FiniteFlux
noncomputable def seriesP6D1A (u t q s:ℝ):ℝ:=jetsP6I0 u t 0 s+q*jetsP6I1 u t 0 s
noncomputable def centerP6D1A (t q:ℝ):ℝ:=q*(evalMat lambdaP6Round0A 0 t/2)
theorem jointTaylorP6D1A (u t q:ℝ) (Q:0<q) (W:0≤(1-t)*(1-(1-t)*u)) (dn:1-(1-t)*u≠0):
    ∃s0∈Icc 0 q,∃s1∈Icc 0 q,
      let delta:=1-(1-t)*u; let C:=2*u*(6+20*u^2+6*u^4)/delta^6; let B:=(1-u)^6/delta^6
      C*jetsP6I0 u t 0 0-(C*seriesP6D1A u t q 0-B*(seriesP6D1A u t q q-seriesP6D1A u t q 0))=
       centerP6D1A t q+q^2*B*(jetsP6I0 u t 2 s0+jetsP6I1 u t 1 s1):=by
  obtain ⟨s0,S0,T0⟩:=actualTaylorP6I0 u t q Q W 1 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T0
  obtain ⟨s1,S1,T1⟩:=actualTaylorP6I1 u t q Q W 0 (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,Nat.reduceAdd] at T1
  refine ⟨s0,S0,s1,S1,?_⟩
  intro delta C B
  have h0:=trueP6Round0A u t dn
  have e0:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
  have c0:evalMat lambdaP6Round0A u t=evalMat lambdaP6Round0A 0 t:=by simp [lambdaP6Round0A,evalMat,hv]
  dsimp only at h0;rw [e0,c0] at h0
  change C*jetsP6I1 u t 0 0=B*(jetsP6I0 u t 1 0)-evalMat lambdaP6Round0A 0 t/2 at h0
  unfold seriesP6D1A centerP6D1A
  linear_combination -q*h0 + B*T0 + B*q*T1
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row1_0:List (List ℤ):=jet0_2.map fun row=>row++List.replicate (10-row.length) (0:ℤ)
def box1_0:FluxSheet:={
  nu:=15, nt:=9, order:=1, tnum:=1, tden:=2, scale:=1,
  lo:=(-7000), hi:=7000, num:=[],denPoly:=#[216,0,2160,0,7848,0,12320,0,7848,0,2160,0,216] }
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem bound1_0:checkRows box1_0 row1_0=true:=by decide
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D1I0A :
    matSame (row1_0) (jet0_2)=true ∧ box1_0.scale=1 ∧
    matSame (box1_0.denPoly.toList.map (fun v=>[v])) (powerM den0_2 3)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D1I0 (u t s:ℝ) (T:0≤t) (T':2*t≤1)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -7000/1000≤jetsP6I0 u t 2 s/(2-t)^2 ∧
      jetsP6I0 u t 2 s/(2-t)^2≤7000/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D1I0A
  have concreteDen : den0_2=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den0_2 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box1_0.tden=2 := rfl
  have topNum : box1_0.tnum=1 := rfl
  have ord0 : box1_0.order=1 := rfl
  have sc0 : box1_0.scale=1 := rfl
  have lo0 : box1_0.lo=(-7000:ℤ) := rfl
  have hi0 : box1_0.hi=(7000:ℤ) := rfl
  have B:=actualSheet box1_0 _ _ _ 3 bound1_0 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  try rw [←neg_div] at B
  change (-7000:ℝ)/1000≤evalMat jet0_2 v t/(evalMat den0_2 v t)^3/1/(2-t)^2 ∧
    evalMat jet0_2 v t/(evalMat den0_2 v t)^3/1/(2-t)^2≤7000/1000
  norm_num at B ⊢
  exact B
end FluxPoly
end
section
namespace FluxDense
open FiniteFlux FluxPoly
def row1_1:List (List ℤ):=jet1_1.map fun row=>row++List.replicate (10-row.length) (0:ℤ)
def box1_1:FluxSheet:={
  nu:=20, nt:=9, order:=1, tnum:=1, tden:=2, scale:=1,
  lo:=(-9000), hi:=9000, num:=[],denPoly:=#[1296,0,17280,0,91584,0,243840,0,340576,0,243840,0,91584,0,17280,0,1296] }
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem bound1_1:checkRows box1_1 row1_1=true:=by decide
end FluxDense
end
section
namespace FluxPoly
open FluxDense
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem sheetDataP6D1I1A :
    matSame (row1_1) (jet1_1)=true ∧ box1_1.scale=1 ∧
    matSame (box1_1.denPoly.toList.map (fun v=>[v])) (powerM den1_1 4)=true:=by decide
end FluxPoly
end
section
namespace FluxPoly
open FluxDense FiniteFlux
theorem trueColdP6D1I1 (u t s:ℝ) (T:0≤t) (T':2*t≤1)
    (U:-1≤flow (1-t) u s) (U':flow (1-t) u s≤1001/1000):
    -9000/1000≤jetsP6I1 u t 1 s/(2-t)^2 ∧
      jetsP6I1 u t 1 s/(2-t)^2≤9000/1000:=by
  let v:=flow (1-t) u s
  obtain ⟨J,_,D⟩:=sheetDataP6D1I1A
  have concreteDen : den1_1=([[6],[],[20],[],[6]] : Mat) := rfl
  have E:evalMat den1_1 v t=6+20*v^2+6*v^4:=by rw [concreteDen]; simp [evalMat,hv]; ring
  have topDen : box1_1.tden=2 := rfl
  have topNum : box1_1.tnum=1 := rfl
  have ord0 : box1_1.order=1 := rfl
  have sc0 : box1_1.scale=1 := rfl
  have lo0 : box1_1.lo=(-9000:ℤ) := rfl
  have hi0 : box1_1.hi=(9000:ℤ) := rfl
  have B:=actualSheet box1_1 _ _ _ 4 bound1_1 J (by decide) D
    (by decide) (by decide) (by decide) (by decide) v t U U' T
    (by simpa only [topDen,topNum,Nat.cast_one,Nat.cast_ofNat] using T') (by rw [E];positivity) (by linarith)
  dsimp only at B
  norm_num only [ord0,sc0,lo0,hi0,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,Nat.cast_one,Nat.cast_ofNat] at B
  try rw [←neg_div] at B
  change (-9000:ℝ)/1000≤evalMat jet1_1 v t/(evalMat den1_1 v t)^4/1/(2-t)^2 ∧
    evalMat jet1_1 v t/(evalMat den1_1 v t)^4/1/(2-t)^2≤9000/1000
  norm_num at B ⊢
  exact B
end FluxPoly
end
section

end
section
namespace GPFluxBudgets
theorem residualP6D1 (z b r0 r1:ℝ) (Z:0≤z) (B:z≤1+b) (bmax:b≤1/3)
    (H0:(-7000:ℝ)/1000≤r0 ∧ r0≤(7000:ℝ)/1000)
    (H1:(-9000:ℝ)/1000≤r1 ∧ r1≤(9000:ℝ)/1000):
    |z^6*(r0+r1)|≤(900000:ℝ)/10000:=by
  have E:|r0+r1|≤16:=abs_le.mpr ⟨by linarith only [H0.1,H1.1],by linarith only [H0.2,H1.2]⟩
  have F:z^6≤(4/3:ℝ)^6:=pow_le_pow_left₀ Z (by linarith only [B,bmax]) 6
  rw [abs_mul,abs_of_nonneg (pow_nonneg Z _)]
  exact (mul_le_mul F E (abs_nonneg _) (by positivity)).trans (by norm_num)
end GPFluxBudgets
end
section
open Set Finset
namespace GPBinomialPower
open FiniteFlux FluxPoly
theorem registeredResidualP6D1A (r a k:ℕ) (A:3≤a) (k0:k≤r+1) (h:ℝ) (H:1400≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let x:=center h k;let t:=chartT a;let z:=1/h;let q:=z/(2-t)
    let g:ℝ→ℝ:=fun x=>seriesP6D1A (chartU a x) t q 0
    |genuineF 6 a x-(binC 6 a x*g x-binB 6 a x*(g (x+z)-g x))-centerP6D1A t q|
      ≤z^2*(900000/10000):=by
  intro x t z q g
  let u:=chartU a x
  let del:=1-(1-t)*u
  have hp:0<h:=by linarith
  have ap:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have amin:(3:ℝ)≤a:=by exact_mod_cast A
  obtain ⟨tp,tc,ul,uu,dp,qp,Y,B,F,_⟩:=registeredChart 6 r a k (by omega) k0 h hp N
  change 0<del at dp
  change chartU a (x+z)=flow (1-t) u q at F
  have Bc:binB 6 a x=(1-u)^6/del^6:=by simpa only [div_pow] using B
  have Cc:binC 6 a x=2*u*(6+20*u^2+6*u^4)/del^6:=by
    unfold binC;rw [Y,Bc,div_pow];change (1+u)^6/del^6-(1-u)^6/del^6=_;rw [←sub_div];congr 1;ring
  have wu:0≤(1-t)*(1-(1-t)*u):=mul_nonneg (sub_nonneg.mpr tc) dp.le
  obtain ⟨s0,S0,s1,S1,J⟩:=jointTaylorP6D1A u t q qp wu dp.ne'
  dsimp only at J
  rw [←Cc,←Bc] at J
  have f0 (v:ℝ):flow (1-t) v 0=v:=by simp [flow]
  have next:g (x+z)=seriesP6D1A u t q q:=by
    dsimp only [g];rw [F]
    simp only [seriesP6D1A,jetsP6I0,jetsP6I1,f0]
  have init:genuineF 6 a x=binC 6 a x*jetsP6I0 u t 0 0:=by
    have I:=trueSexticFluxStart r a k (by omega) k0 h hp N
    have de:evalMat den0_1 u t=6+20*u^2+6*u^4:=by simp [den0_1,evalMat,hv];ring
    change genuineF 6 a x=binC 6 a x*(evalMat firstP6A u t/(6+20*u^2+6*u^4)) at I
    simpa only [jetsP6I0,f0,de,pow_one,div_one,show prev0_1=firstP6A by rfl] using I
  have tupper:(2:ℝ)*t≤1:=by
    change 2*(2/((a:ℝ)+1))≤1
    rw [←mul_div_assoc];apply (div_le_iff₀ (by linarith : 0<(a:ℝ)+1)).mpr;linarith
  have t6:t≤1/2:=by linarith only [tupper]
  have dd:0<2-t:=by linarith only [tc]
  have z32:z≤1/1400:=one_div_le_one_div_of_le (by norm_num) (by linarith)
  have q32:q≤1/1400:=(div_le_self (one_div_pos.mpr hp).le (by linarith only [tc] : 1≤2-t)).trans z32
  have loc (v:ℝ) (sv:v∈Icc 0 q): (-1:ℝ)≤flow (1-t) u v ∧ flow (1-t) u v≤1001/1000:=by
    obtain ⟨l,hv⟩:=flow_support (1-t) v u (by linarith only [tc]) (by linarith only [tp]) sv.1 ul uu
    have D:v*(1-(1-t))^2≤1/1400*(1/2:ℝ)^2:=by
      rw [show 1-(1-t)=t by ring]
      exact mul_le_mul (sv.2.trans q32) (pow_le_pow_left₀ tp.le t6 _) (sq_nonneg _) (by norm_num)
    exact ⟨l,by linarith only [D,hv]⟩
  have b0:=trueColdP6D1I0 u t s0 tp.le tupper (loc _ S0).1 (loc _ S0).2
  have b1:=trueColdP6D1I1 u t s1 tp.le tupper (loc _ S1).1 (loc _ S1).2
  let b:=1/(a:ℝ)
  have bp:0<b:=one_div_pos.mpr ap
  have ab:b*(a:ℝ)=1:=by dsimp only [b];field_simp [ap.ne']
  have bl:b≤1/3:=one_div_le_one_div_of_le (by norm_num) amin
  have XR:=trueSupport (r+1) a k h hp N k0
  change -1≤x ∧ x≤(a:ℝ) at XR
  have M0:0≤1-b*x:=by nlinarith only [mul_le_mul_of_nonneg_left XR.2 bp.le,ab]
  have M1:1-b*x≤1+b:=by nlinarith only [mul_le_mul_of_nonneg_left XR.1 bp.le]
  have signed:=GPFluxBudgets.residualP6D1 (1-b*x) b (jetsP6I0 u t 2 s0/(2-t)^2) (jetsP6I1 u t 1 s1/(2-t)^2) M0 M1 bl b0 b1
  have eq:genuineF 6 a x-(binC 6 a x*g x-binB 6 a x*(g (x+z)-g x))-centerP6D1A t q=
      z^2*((1-b*x)^6*((jetsP6I0 u t 2 s0+jetsP6I1 u t 1 s1)/(2-t)^2)):=by
    rw [init,next]
    change binC 6 a x*jetsP6I0 u t 0 0-(binC 6 a x*seriesP6D1A u t q 0-binB 6 a x*(seriesP6D1A u t q q-seriesP6D1A u t q 0))-centerP6D1A t q=_
    rw [J];dsimp only [q,binB,b];rw [div_pow];ring
  rw [eq,abs_mul,abs_of_nonneg (pow_nonneg (one_div_pos.mpr hp).le 2)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (one_div_pos.mpr hp).le 2)
  simpa only [add_div] using signed
end GPBinomialPower
end
section
namespace GPBinomialPower
open FluxPoly
noncomputable def registeredMainP6D1A (t z:ℝ):ℝ:=(evalMat lambdaP6Round0A 0 t/((2:ℝ)*(2-t)^1))
theorem registeredSexticMeanP6D1A (r a:ℕ) (A:3≤a) (h:ℝ) (H:1400≤h)
    (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    let z:=1/h;let t:=chartT a
    |registeredH 6 r a-registeredMainP6D1A t z|≤z^1*(900000/10000):=by
  intro z t
  let q:=z/(2-t)
  let g:ℝ→ℝ:=fun x=>seriesP6D1A (chartU a x) t q 0
  have hp:0<h:=by linarith
  have tc:t≤1:=by
    change 2/((a:ℝ)+1)≤1
    have a1:(1:ℝ)≤a:=by exact_mod_cast (show 1≤a by omega)
    exact (div_le_one (by linarith)).mpr (by linarith)
  have dn:2-t≠0:=by linarith
  have E:centerP6D1A t q=z*registeredMainP6D1A t z:=by
    dsimp only [q,centerP6D1A,registeredMainP6D1A]
    field_simp [dn] <;> ring
  apply registeredDefectEnvelope 6 r a 1 (by decide) (by omega) h hp N g
  intro k hk
  have R:=registeredResidualP6D1A r a k A hk h H N
  change |genuineF 6 a (center h k)-(binC 6 a (center h k)*g (center h k)-
    binB 6 a (center h k)*(g (center h k+z)-g (center h k)))-centerP6D1A t q|≤z^2*(900000/10000) at R
  rw [E] at R
  exact R
end GPBinomialPower
end
section
namespace GPBinomialPower
open FluxPoly
theorem actualSmallMean6 (r a:ℕ) (A:3≤a) (h:ℝ) (H:1400≤h) (N:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h):
    |registeredH 6 r a-5/2|≤90*(1/h):=by
  have J:=registeredSexticMeanP6D1A r a A h H N
  let t:=chartT a
  have cap:0<2-t:=by
    have ap:(3:ℝ)≤a:=by exact_mod_cast A
    have C:t≤1:=by dsimp only [t,chartT];apply (div_le_one (by linarith)).mpr;linarith
    linarith
  have id:registeredMainP6D1A t (1/h)=5/2:=by
    unfold registeredMainP6D1A
    have F:evalMat lambdaP6Round0A 0 t=10+(-5)*t:=by simp [lambdaP6Round0A,evalMat,hv];ring
    rw [F];field_simp [cap.ne'] <;> ring
  change |registeredH 6 r a-registeredMainP6D1A t (1/h)|≤(1/h)^1*(900000/10000) at J
  rw [id,pow_one] at J;linarith
end GPBinomialPower
end
section
namespace Spacing
/-- In the four small odd weights the first actual Taylor identity already isolates the
integer gap: two higher-order signed sheets need not be checked. -/
theorem smallMeanToGap6 (a n z H y V:ℝ) (A:3≤a) (N:5600≤n) (Z:0≤z) (U:z≤1/1400)
    (hp:0≤H) (mean:|H-5/2|≤90*z)
    (Y:97/100≤y) (RN:y^6≤1/(1+H/n)) (ern:n*(1/(1+H/n)-y^6)≤13/a^6)
    (ev:V=5-12*n*(1-y)):
    |V|≤18/100:=by
  have ap:0<a:=by linarith
  have np:0<n:=by linarith
  obtain ⟨hl,hu⟩:=abs_le.mp mean
  have hh:H≤257/100:=by linarith
  have h2:H^2≤7:=(pow_le_pow_left₀ hp hh 2).trans (by norm_num)
  have h3:H^3≤17:=(pow_le_pow_left₀ hp hh 3).trans (by norm_num)
  have h4:H^4≤44:=(pow_le_pow_left₀ hp hh 4).trans (by norm_num)
  have v2:H^2/n≤7/5600:=by gcongr
  have n2:(5600:ℝ)^2≤n^2:=pow_le_pow_left₀ (by norm_num) N 2
  have n3:(5600:ℝ)^3≤n^3:=pow_le_pow_left₀ (by norm_num) N 3
  have v3:H^3/n^2≤17/5600^2:=by gcongr
  have v4:H^4/n^3≤44/5600^3:=by gcongr
  have e:36/a^6≤36/(3:ℝ)^6:=by gcongr
  have rt:=GPBinomialFixedRoot.trueSexticRootOffset a n H y V ap np hp (by linarith) Y RN ern ev
  obtain ⟨L,R⟩:=abs_le.mp rt
  have I2:(7/6)*H^2/n=(7/6)*(H^2/n):=by ring
  have I3:(91/108)*H^3/n^2=(91/108)*(H^3/n^2):=by ring
  rw [I2,I3] at L R
  rw [abs_le]
  constructor <;> nlinarith only [hl,hu,U,v2,v3,v4,e,L,R,
     div_nonneg (sq_nonneg H) np.le,div_nonneg (pow_nonneg hp 3) (sq_nonneg n)]
end Spacing
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower GPAllRows
theorem smallOddHighRows6 (a m r:ℕ) (low:LowPair 6 a m r) (cap:a≤9)
    (hi:1400*((a:ℝ)+1)≤(r:ℝ)+1):
    OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r≠OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1):=by
  intro tie
  obtain ⟨_,A3,oddA,m5,rp,_,_,win,_,_,_,_⟩:=low
  have ap:0<(a:ℝ)+1:=by positivity
  let n:ℝ:=(r:ℝ)+1
  let h:=n/((a:ℝ)+1)
  have hp:1400≤h:=(le_div_iff₀ ap).mpr hi
  have hpos:0<h:=by linarith
  have N:n=((a:ℝ)+1)*h:=by dsimp only [h];field_simp [ap.ne']
  have A:(3:ℝ)≤a:=by exact_mod_cast A3
  have Au:(a:ℝ)≤9:=by exact_mod_cast cap
  have big:5600≤n:=by dsimp only [n];nlinarith only [A,hi]
  have np:0<n:=by linarith
  have eqN:((r+1:ℕ):ℝ)=((a:ℝ)+1)*h:=by push_cast;exact N
  have H:=actualSmallMean6 r a A3 h hp eqN
  let w:RowCoords:=⟨a,m,r⟩
  let y:=1-w.c/n
  let v:=off6 a m r
  let V:=((v:ℤ):ℝ)/((a:ℝ)+1)
  have vv:((v:ℤ):ℝ)=((a:ℝ)+1)*V:=by dsimp only [V];field_simp [ap.ne']
  have ev:V=5-12*n*(1-y):=by
    dsimp only [V,v,y,RowCoords.c,RowCoords.A,RowCoords.u,w,off6];push_cast
    field_simp [np.ne',ap.ne'] <;> ring
  obtain ⟨rm,ul⟩:=GPCubicExact.windowGeometryAll3 m a r A3 win
  have right:w.r≤w.U:=by
    have H':(2:ℝ)*r≤(m:ℝ)+1:=by exact_mod_cast rm
    dsimp only [w,RowCoords.U];linarith only [H']
  have lower:-w.a-2≤w.u:=by dsimp only [w,RowCoords.u];exact_mod_cast ul
  have mr:r < m:=by omega
  have HId:registeredH 6 r a=n*(((a:ℝ)+1)^6*(denom r a 6:ℝ)/(denom (r+1) a 6:ℝ)-1):=by simp [registeredH,n]
  have actual:0≤registeredH 6 r a ∧ 97/100≤y ∧ y^6≤1/(1+registeredH 6 r a/n) ∧
       n*(1/(1+registeredH 6 r a/n)-y^6)≤13/(a:ℝ)^6:=by
    rw [HId]
    exact sexticExactNumerator m a r A3 rp mr tie right lower (by change 100≤n;linarith)
  obtain ⟨HP,Y,L,E⟩:=actual
  have G:=smallMeanToGap6 a n (1/h) (registeredH 6 r a) y V A big (one_div_pos.mpr hpos).le
    (one_div_le_one_div_of_le (by norm_num) hp) HP H Y L E ev
  have J:|((v:ℤ):ℝ)| < 2:=by
    rw [vv,abs_mul,abs_of_pos ap]
    have K:=mul_le_mul_of_nonneg_left G ap.le
    nlinarith only [K,Au]
  have I:(-2:ℤ) < v ∧ v < 2:=by
    obtain ⟨ll,uu⟩:=abs_lt.mp J
    exact ⟨by exact_mod_cast ll,by exact_mod_cast uu⟩
  obtain ⟨k,hk⟩:=oddA
  have AA:a=3 ∨ a=5 ∨ a=7 ∨ a=9:=by omega
  let B:ℤ:=(a:ℤ)*m-(2*a+1)*r
  have VEq:v=12*B-7*((a:ℤ)+1):=rfl
  rcases AA with aa|aa|aa|aa <;> rw [aa] at VEq <;> omega
end Spacing
end
end
section
namespace SmallFactors
def f6 (r:ℕ) := 2*r+1
def u6 (r:ℕ) := 3*r*(r+1)+1
def v6 (r:ℕ) := r*(r+1)+1
theorem triple6 (r:ℕ) : (r+1)^6=r^6+f6 r*u6 r*v6 r := by unfold f6 u6 v6;ring
def smallN6 (a:ℕ) := max (1400*(a+1)) (286*(a+1)^2/1000)+1
def limb6 (a d:ℕ) := if a%3=0 then d^6/3 else d^6
def boundSplit6 (b u v N:ℕ):Bool:=decide (2*N<b ∨ 3*(N-1)*N+1<u ∨ (N-1)*N+1<v)
theorem boundSplit6_sound (r b u v N:ℕ) (cap:r+1≤N) (B:b∣f6 r) (U:u∣u6 r) (V:v∣v6 r):
    boundSplit6 b u v N=false:=by
  have B':b≤f6 r:=Nat.le_of_dvd (by unfold f6;omega) B
  have U':u≤u6 r:=Nat.le_of_dvd (by unfold u6;omega) U
  have V':v≤v6 r:=Nat.le_of_dvd (by unfold v6;omega) V
  have T:r*(r+1)≤(N-1)*N:=Nat.mul_le_mul (by omega) cap
  have F:f6 r≤2*N:=by unfold f6;omega
  have BU:u6 r≤3*(N-1)*N+1:=by unfold u6;nlinarith only [T]
  have BV:v6 r≤(N-1)*N+1:=by unfold v6;omega
  unfold boundSplit6
  apply decide_eq_false
  omega
/-- Fixed numeric envelope for the factor coordinates of the sixth-power binomial first digit. -/
theorem nMax6 (a:ℕ) (upper:a<30000):smallN6 a≤257400001:=by
  have E:a+1≤30000:=by omega
  have sq:(a+1)^2≤(30000:ℕ)^2:=Nat.pow_le_pow_left E 2
  unfold smallN6;omega
theorem coords6 (a r d0 d1 d2:ℕ) (U:a<30000) (cap:r+1 ≤ smallN6 a)
    (X:d0^6∣3*f6 r) (Y:d1^6∣u6 r) (Z:d2^6∣v6 r):
    d0<34 ∧ d1<764 ∧ d2<637:=by
  have N:=nMax6 a U
  have R:r≤257400000:=by omega
  have RP:r+1≤257400001:=by omega
  have T:r*(r+1)≤257400000*257400001:=Nat.mul_le_mul R RP
  have x:=Nat.le_of_dvd (show 0<3*f6 r by unfold f6;omega) X
  have y:=Nat.le_of_dvd (show 0<u6 r by unfold u6;omega) Y
  have z:=Nat.le_of_dvd (show 0<v6 r by unfold v6;omega) Z
  unfold f6 at x;unfold u6 at y;unfold v6 at z
  have y':d1^6≤3*(r*(r+1))+1:=by nlinarith only [y]
  constructor
  · by_contra! L
    have H:=Nat.pow_le_pow_left L 6
    norm_num at H;omega
  constructor
  · by_contra! L
    have H:=Nat.pow_le_pow_left L 6
    norm_num at H;omega
  · by_contra! L
    have H:=Nat.pow_le_pow_left L 6
    norm_num at H;omega
end SmallFactors
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower SmallFactors
theorem actualSmallNBound6 (a m r:ℕ) (lp:LowPair 6 a m r) (A:11≤a)
    (tie:OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1)):
    r+1≤ smallN6 a:=by
  let h:=((r:ℝ)+1)/((a:ℝ)+1)
  have ap:0<(a:ℝ)+1:=by positivity
  have E:(r:ℝ)+1=((a:ℝ)+1)*h:=by dsimp only [h];field_simp [ap.ne']
  by_cases L:391≤h
  · have H:=actualCoarseRegistered6 a m r lp A tie L
    change h<(261/1000)*((a:ℝ)+1) at H
    have T:=mul_lt_mul_of_pos_left H ap
    have RR:1000*((r:ℝ)+1)≤286*((a:ℝ)+1)^2:=by
      rw [E];nlinarith only [T,sq_nonneg ((a:ℝ)+1)]
    have NI:1000*(r+1)≤286*(a+1)^2:=by exact_mod_cast RR
    have N:r+1≤286*(a+1)^2/1000:=(Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    unfold smallN6;omega
  · have T:=mul_lt_mul_of_pos_left (lt_of_not_ge L) ap
    have RR:(r:ℝ)+1≤1400*((a:ℝ)+1):=by rw [E];nlinarith only [T,ap]
    have NI:r+1≤1400*(a+1):=by exact_mod_cast RR
    unfold smallN6;omega
end Spacing
end
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower SmallFactors GPSexticSmallDirect
theorem tinyRangeTest6 (a:ℕ) (O:Odd a) (A:3≤a) (B:a≤49):direct6 a (1400*(a+1)+2)=true:=by
  have all:(([3,5,7,9] : List ℕ) ++ ([11,13,15,17] : List ℕ) ++ ([19,21,23,25] : List ℕ) ++ ([27,29,31,33] : List ℕ) ++ ([35,37,39,41] : List ℕ) ++ ([43,45,47,49] : List ℕ)).all (fun a=>direct6 a (1400*(a+1)+2))=true:=by
    simp only [List.all_append,smallRange0,smallRange1,smallRange2,smallRange3,smallRange4,smallRange5,Bool.true_and]
  have mem:a∈(([3,5,7,9] : List ℕ) ++ ([11,13,15,17] : List ℕ) ++ ([19,21,23,25] : List ℕ) ++ ([27,29,31,33] : List ℕ) ++ ([35,37,39,41] : List ℕ) ++ ([43,45,47,49] : List ℕ)):=by
    obtain ⟨j,J⟩:=O
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false];omega
  exact List.all_eq_true.mp all a mem
theorem actualTinyNoTie6 (a m r:ℕ) (lp:LowPair 6 a m r) (tiny:a≤49):
    OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r≠OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1):=by
  intro tie
  have ⟨_,A3,oddA,_,_,ar,_,_,_,_,D,_⟩:=lp
  have lev:r<1400*(a+1)+2:=by
    by_cases small:a≤9
    · by_contra! L
      have N:1400*(a+1)≤r+1:=by omega
      exact smallOddHighRows6 a m r lp small (by exact_mod_cast N) tie
    · have ha:11≤a:=by obtain ⟨k,K⟩:=oddA;omega
      have N:=actualSmallNBound6 a m r lp ha tie
      have X:286*(a+1)^2≤1400000*(a+1):=by
        have L:=Nat.mul_le_mul_right (a+1) (show a+1≤50 by omega)
        nlinarith only [L,Nat.zero_le a]
      unfold smallN6 at N
      omega
  exact GPSexticSmallDirect.sound a _ r (by omega) (by omega) lev (tinyRangeTest6 a oddA A3 tiny) D
end Spacing
end
end
section
namespace SmallFactors
/-- Each of the six digits of v6 on an original rank or its exact shift 3r+1, in the registered moderate binomial rows.
The modulus index is bounded by the fixed 764-coordinate envelope. -/
private def rankDigit6 (d:Fin 764) (m:ℕ) (S:List ℕ):List ℕ:=
  S.flatMap fun x=>
    ((List.range d.val).map (fun h=>x+m*h)).filter (fun z=>decide (z≤772200001 ∧ v6 z%(m*d.val)=0))
private theorem rankDigit6_sound (d:Fin 764) (k:Fin 6) (S:List ℕ) (r:ℕ)
    (bound:r≤772200001) (P:0<d.val) (D:d.val^(k.val+1)∣v6 r)
    (base:r%(d.val^k.val)∈S):r%(d.val^(k.val+1))∈rankDigit6 d (d.val^k.val) S:=by
  let m:=d.val^k.val;let z:=r%(m*d.val)
  have mp:0 < m:=pow_pos P _
  have small:z < m*d.val:=Nat.mod_lt _ (Nat.mul_pos mp P)
  have step:m∣m*d.val:=dvd_mul_right _ _
  have E:z≡r [MOD m*d.val]:=by simp [Nat.ModEq,z]
  have proj:z%m=r%m:=E.of_dvd step
  have K:z/m<d.val:=(Nat.div_lt_iff_lt_mul mp).mpr (by rw [mul_comm];exact small)
  have F:v6 z≡v6 r [MOD m*d.val]:=(E.mul (E.add (Nat.ModEq.refl 1))).add (Nat.ModEq.refl 1)
  have DD:m*d.val∣v6 r:=by simpa only [pow_succ,m] using D
  have test:v6 z%(m*d.val)=0:=by
    change v6 z%(m*d.val)=v6 r%(m*d.val) at F
    exact F.trans (Nat.mod_eq_zero_of_dvd DD)
  change z∈rankDigit6 d m S
  apply List.mem_flatMap.mpr
  have zr:z≤772200001:=(Nat.mod_le r (m*d.val)).trans bound
  refine ⟨z%m,?_,List.mem_filter.mpr ⟨?_,by simpa only [decide_eq_true_eq] using And.intro zr test⟩⟩
  · rw [proj];exact base
  · exact List.mem_map.mpr ⟨z/m,List.mem_range.mpr K,Nat.mod_add_div z m⟩
private def stageR1 (d:Fin 764):List ℕ:=rankDigit6 d (d.val^0) [0]
private def stageR2 (d:Fin 764):List ℕ:=rankDigit6 d (d.val^1) (stageR1 d)
private def stageR3 (d:Fin 764):List ℕ:=rankDigit6 d (d.val^2) (stageR2 d)
private def stageR4 (d:Fin 764):List ℕ:=rankDigit6 d (d.val^3) (stageR3 d)
private def stageR5 (d:Fin 764):List ℕ:=rankDigit6 d (d.val^4) (stageR4 d)
private def stageR6 (d:Fin 764):List ℕ:=rankDigit6 d (d.val^5) (stageR5 d)
theorem trueRankSide6 (d:Fin 764) (r:ℕ) (cap:r≤772200001) (dp:0<d.val) (D:d.val^6∣v6 r):
    r%(d.val^6)∈stageR6 d:=by
  have Z:r%(d.val^0)∈([0]:List ℕ):=by
    simp only [pow_zero,List.mem_singleton]
    omega
  have h1:r%(d.val^1)∈stageR1 d:=rankDigit6_sound d ⟨0,by decide⟩ _ r cap dp ((pow_dvd_pow d.val (by decide : 1≤6)).trans D) Z
  have h2:r%(d.val^2)∈stageR2 d:=rankDigit6_sound d ⟨1,by decide⟩ _ r cap dp ((pow_dvd_pow d.val (by decide : 2≤6)).trans D) h1
  have h3:r%(d.val^3)∈stageR3 d:=rankDigit6_sound d ⟨2,by decide⟩ _ r cap dp ((pow_dvd_pow d.val (by decide : 3≤6)).trans D) h2
  have h4:r%(d.val^4)∈stageR4 d:=rankDigit6_sound d ⟨3,by decide⟩ _ r cap dp ((pow_dvd_pow d.val (by decide : 4≤6)).trans D) h3
  have h5:r%(d.val^5)∈stageR5 d:=rankDigit6_sound d ⟨4,by decide⟩ _ r cap dp ((pow_dvd_pow d.val (by decide : 5≤6)).trans D) h4
  have h6:r%(d.val^6)∈stageR6 d:=rankDigit6_sound d ⟨5,by decide⟩ _ r cap dp ((pow_dvd_pow d.val (by decide : 6≤6)).trans D) h5

  exact h6
/-- Finite certificates on the original v6(r) values, not a reconstruction of any unknown integer modulus. -/
def sideValues6 (d:Fin 764):List ℕ:=stageR6 d
end SmallFactors
end
section
namespace SmallFactors
/-- The seven nonempty original v6 value rows below 772200002; every registered r and its shift 3r+1 lie in this range. -/
def sideTags6 : List ℕ:= [1,7,13,19,31,37,43]
def namedSideValues6 (d:ℕ):List ℕ:=
  if d=1 then [0] else
  if d=7 then [34967,82681] else
  if d=13 then [963446,3863362] else
  if d=19 then [2342958,44702922] else
  if d=31 then [40373092] else
  if d=37 then [140041273] else
  if d=43 then [316164631] else
  []
theorem tagOfSide6 (d x:ℕ) (H:x∈namedSideValues6 d):d∈sideTags6:=by
  by_cases h1:d=1
  · simp [sideTags6,h1]
  by_cases h7:d=7
  · simp [sideTags6,h7]
  by_cases h13:d=13
  · simp [sideTags6,h13]
  by_cases h19:d=19
  · simp [sideTags6,h19]
  by_cases h31:d=31
  · simp [sideTags6,h31]
  by_cases h37:d=37
  · simp [sideTags6,h37]
  by_cases h43:d=43
  · simp [sideTags6,h43]
  simp [namedSideValues6,h1,h7,h13,h19,h31,h37,h43] at H
def sideEntry6 (k:ℕ):Bool:=
  if H:2*k+1<764 then
    if (2*k+1)%3=0 then true else
      (sideValues6 ⟨2*k+1,H⟩).all (fun z=>decide (z∈namedSideValues6 (2*k+1)))
  else true
theorem finiteSideEntry6_sound (d:Fin 764) (k:ℕ) (D:d.val=2*k+1) (not3:d.val%3≠0)
    (test:sideEntry6 k=true) (r:ℕ) (cap:r≤772200001) (P:d.val^6∣v6 r):
    r%(d.val^6)∈namedSideValues6 d.val:=by
  have B:2*k+1<764:=by rw [←D];exact d.isLt
  have E:(⟨2*k+1,B⟩:Fin 764)=d:=Fin.ext D.symm
  have C:(2*k+1)%3≠0:=by rwa [←D]
  simp only [sideEntry6,dif_pos B,if_neg C,E] at test
  have Z:=trueRankSide6 d r cap (by omega) P
  change r%(d.val^6)∈sideValues6 d at Z
  have T:=List.all_eq_true.mp test _ Z
  simpa only [←D,decide_eq_true_eq] using T
def threePreimage6 (d w:ℕ):List ℕ:=
  ((List.range 3).filter (fun j=>decide ((w+d^6*j)%3=1))).map fun j=>(w+d^6*j-1)/3
def namedOtherValues6 (d:ℕ) : List ℕ:= (namedSideValues6 d).flatMap (threePreimage6 d)
theorem finiteOtherEntry6_sound (d:Fin 764) (k:ℕ) (D:d.val=2*k+1) (not3:d.val%3≠0)
    (test:sideEntry6 k=true) (r:ℕ) (cap:r≤257400000) (P:d.val^6∣u6 r):
    r%(d.val^6)∈namedOtherValues6 d.val:=by
  let m:=d.val^6;let z:=r%m;let w:=(3*z+1)%m;let j:=(3*z+1)/m
  have dp:0<d.val:=by omega
  have mp:0 < m:=pow_pos dp 6
  have rz:z < m:=Nat.mod_lt _ mp
  have zcap:z≤257400000:=(Nat.mod_le _ _).trans cap
  have Q:z≡r [MOD m]:=by simp [Nat.ModEq,z]
  have F:u6 z≡u6 r [MOD m]:=((Nat.ModEq.refl 3).mul Q |>.mul (Q.add (Nat.ModEq.refl 1))).add (Nat.ModEq.refl 1)
  have Uz:m∣u6 z:=Nat.modEq_zero_iff_dvd.mp (F.trans (Nat.modEq_zero_iff_dvd.mpr P))
  have V:m∣v6 (3*z+1):=by
    rw [show v6 (3*z+1)=3*u6 z by unfold v6 u6;ring]
    exact dvd_mul_of_dvd_right Uz 3
  have mem:w∈namedSideValues6 d.val:=finiteSideEntry6_sound d k D not3 test (3*z+1) (by omega) V
  have jeq:w+m*j=3*z+1:=Nat.mod_add_div _ _
  have jl:j<3:=(Nat.div_lt_iff_lt_mul mp).mpr (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨w,mem,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr jl,?_⟩,?_⟩⟩
  · change decide ((w+m*j)%3=1)=true
    rw [jeq];apply decide_eq_true;omega
  · change (w+m*j-1)/3=z
    rw [jeq];omega
end SmallFactors
end
section
namespace SmallFactors
/-- Each named individual binomial factor can rule out a moderate-weight split without computing a joint residue. Within the literal census at most one actual rank per surviving split is needed. -/
def oneRank6 (a N m:ℕ) (xs:List ℕ):Bool:=xs.all fun x=>
  if x<N then decide (N≤x+m ∧ ((x+1)^6-x^6)%a^3≠0) else true
theorem oneRank6_sound (a N m r:ℕ) (xs:List ℕ) (M:0 < m) (R:r<N) (E:r%m∈xs)
    (test:oneRank6 a N m xs=true): ¬a^6∣(r+1)^6-r^6:=by
  intro P
  have K:=List.all_eq_true.mp test _ E
  have low:r%m<N:=(Nat.mod_le r m).trans_lt R
  change (if r%m<N then decide (N≤r%m+m ∧ ((r%m+1)^6-(r%m)^6)%a^3≠0) else true)=true at K
  rw [if_pos low] at K
  obtain ⟨step,Z⟩:=of_decide_eq_true K
  have recomb:=Nat.mod_add_div r m
  have eq:r%m=r:=by
    by_cases zero:r/m=0
    · simpa only [zero,Nat.mul_zero,Nat.add_zero] using recomb
    · exfalso
      have positive : 1 ≤ r/m := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero zero)
      have h : m ≤ m*(r/m) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m positive
      have hi : N ≤ r := step.trans ((Nat.add_le_add_left h (r%m)).trans_eq recomb)
      exact (Nat.not_le_of_lt R) hi
  rw [eq] at Z
  exact Z (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow a (by decide : 3≤6)).trans P))
theorem linearRank6 (r b:ℕ) (B:b∣f6 r):r%b=(b-1)/2:=by
  have bp:0<b:=by
    by_contra! h
    have H:b=0:=by omega
    rw [H] at B;unfold f6 at B;simp at B
  let z:=r%b
  have Z:z≡r [MOD b]:=by simp [Nat.ModEq,z]
  have F:2*z+1≡f6 r [MOD b]:=((Nat.ModEq.refl 2).mul Z).add (Nat.ModEq.refl 1)
  have D:b∣2*z+1:=Nat.modEq_zero_iff_dvd.mp (F.trans (Nat.modEq_zero_iff_dvd.mpr B))
  obtain ⟨j,J⟩:=D
  have small:z<b:=Nat.mod_lt _ bp
  have one:j=1:=by
    rcases Nat.lt_trichotomy j 1 with L|E|H
    · have j0:j=0:=by omega
      rw [j0,Nat.mul_zero] at J;omega
    · exact E
    · have U:=Nat.mul_le_mul_left b (show 2≤j by omega);omega
  rw [one,Nat.mul_one] at J;change z=(b-1)/2;omega
def oneOfThree6 (a N b d1 d2:ℕ):Bool:=
  (oneRank6 a N b [(b-1)/2] || oneRank6 a N (d1^6) (namedOtherValues6 d1)) ||
    oneRank6 a N (d2^6) (namedSideValues6 d2)
theorem threeRanks6_sound (a N r b:ℕ) (d1 d2:Fin 764) (k1 k2:ℕ) (X:d1.val=2*k1+1)
    (Y:d2.val=2*k2+1) (n1:d1.val%3≠0) (n2:d2.val%3≠0) (t1:sideEntry6 k1=true) (t2:sideEntry6 k2=true)
    (cap:r≤257400000) (R:r<N) (B:b∣f6 r) (U:d1.val^6∣u6 r) (V:d2.val^6∣v6 r)
    (c:oneOfThree6 a N b d1.val d2.val=true):¬a^6∣(r+1)^6-r^6:=by
  have bp:0<b:=by
    by_contra! h
    have E:b=0:=by omega
    rw [E] at B;unfold f6 at B;simp at B
  have U1:=finiteOtherEntry6_sound d1 k1 X n1 t1 r cap U
  have U2:=finiteSideEntry6_sound d2 k2 Y n2 t2 r (by omega) V
  simp only [oneOfThree6,Bool.or_eq_true] at c
  rcases c with (cf|cu)|cv
  · exact oneRank6_sound a N b r _ bp R (by simp [linearRank6 r b B]) cf
  · exact oneRank6_sound a N _ r _ (pow_pos (by omega : 0<d1.val) 6) R U1 cu
  · exact oneRank6_sound a N _ r _ (pow_pos (by omega : 0<d2.val) 6) R U2 cv
end SmallFactors
end
section
namespace SmallFactors
def actualSplit6 (d0 d1 d2:ℕ):Bool:=
  let a:=d0*(d1*d2);let N:=smallN6 a;let b:=limb6 a d0
  if 51≤a ∧ a<30000 ∧ d0.Coprime d1 ∧ d0.Coprime d2 ∧ d1.Coprime d2 then
    boundSplit6 b (d1^6) (d2^6) N || oneOfThree6 a N b d1 d2
  else true
def actualSideAtlas6 : Bool:=
  (List.range 17).all fun j=>sideTags6.all fun d1=>sideTags6.all fun d2=>actualSplit6 (2*j+1) d1 d2
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem eightHundredThirtyThree6:actualSideAtlas6=true:=by decide
theorem getActualSplit6 (j d1 d2:ℕ) (J:j<17) (S:d1∈sideTags6) (T:d2∈sideTags6):actualSplit6 (2*j+1) d1 d2=true:=by
  have E:=List.all_eq_true.mp eightHundredThirtyThree6 j (List.mem_range.mpr J)
  exact List.all_eq_true.mp (List.all_eq_true.mp E d1 S) d2 T
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch0:(List.range' 0 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch1:(List.range' 8 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch2:(List.range' 16 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch3:(List.range' 24 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch4:(List.range' 32 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch5:(List.range' 40 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch6:(List.range' 48 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch7:(List.range' 56 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch8:(List.range' 64 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch9:(List.range' 72 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch10:(List.range' 80 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch11:(List.range' 88 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch12:(List.range' 96 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch13:(List.range' 104 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch14:(List.range' 112 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch15:(List.range' 120 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch16:(List.range' 128 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch17:(List.range' 136 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch18:(List.range' 144 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch19:(List.range' 152 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch20:(List.range' 160 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch21:(List.range' 168 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch22:(List.range' 176 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch23:(List.range' 184 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch24:(List.range' 192 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch25:(List.range' 200 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch26:(List.range' 208 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch27:(List.range' 216 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch28:(List.range' 224 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch29:(List.range' 232 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch30:(List.range' 240 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch31:(List.range' 248 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch32:(List.range' 256 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch33:(List.range' 264 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch34:(List.range' 272 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch35:(List.range' 280 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch36:(List.range' 288 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch37:(List.range' 296 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch38:(List.range' 304 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch39:(List.range' 312 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch40:(List.range' 320 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch41:(List.range' 328 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch42:(List.range' 336 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch43:(List.range' 344 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch44:(List.range' 352 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch45:(List.range' 360 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch46:(List.range' 368 8).all sideEntry6=true:=by decide
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem namedSideBatch47:(List.range' 376 6).all sideEntry6=true:=by decide
end SmallFactors
end
section
namespace SmallFactors
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem slice6 (j:ℕ) (H:j<48):
    (List.range' (8*j) (min 8 (382-8*j))).all sideEntry6=true:=by
  interval_cases j
  · exact namedSideBatch0
  · exact namedSideBatch1
  · exact namedSideBatch2
  · exact namedSideBatch3
  · exact namedSideBatch4
  · exact namedSideBatch5
  · exact namedSideBatch6
  · exact namedSideBatch7
  · exact namedSideBatch8
  · exact namedSideBatch9
  · exact namedSideBatch10
  · exact namedSideBatch11
  · exact namedSideBatch12
  · exact namedSideBatch13
  · exact namedSideBatch14
  · exact namedSideBatch15
  · exact namedSideBatch16
  · exact namedSideBatch17
  · exact namedSideBatch18
  · exact namedSideBatch19
  · exact namedSideBatch20
  · exact namedSideBatch21
  · exact namedSideBatch22
  · exact namedSideBatch23
  · exact namedSideBatch24
  · exact namedSideBatch25
  · exact namedSideBatch26
  · exact namedSideBatch27
  · exact namedSideBatch28
  · exact namedSideBatch29
  · exact namedSideBatch30
  · exact namedSideBatch31
  · exact namedSideBatch32
  · exact namedSideBatch33
  · exact namedSideBatch34
  · exact namedSideBatch35
  · exact namedSideBatch36
  · exact namedSideBatch37
  · exact namedSideBatch38
  · exact namedSideBatch39
  · exact namedSideBatch40
  · exact namedSideBatch41
  · exact namedSideBatch42
  · exact namedSideBatch43
  · exact namedSideBatch44
  · exact namedSideBatch45
  · exact namedSideBatch46
  · exact namedSideBatch47
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem checkedSevenSide6 (k:ℕ) (K:k<382):sideEntry6 k=true:=by
  have H:=slice6 (k/8) (by omega)
  exact List.all_eq_true.mp H k (List.mem_range'.mpr ⟨k%8,by omega,by omega⟩)
end SmallFactors
end
section
namespace SmallFactors
theorem coprimeFU (r:ℕ) : (f6 r).Coprime (u6 r) := by
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨-3*(f6 r:ℤ),4,?_⟩
  unfold f6 u6;push_cast;ring
theorem coprimeThreeU (r:ℕ) : Nat.Coprime 3 (u6 r) := by
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨-(r:ℤ)*(r+1),1,?_⟩
  unfold u6;push_cast;ring
theorem coprimeUV (r:ℕ) : (u6 r).Coprime (v6 r) := by
  have E:Even (r*(r+1)):=by
    rcases Nat.even_or_odd r with ⟨j,J⟩|⟨j,J⟩
    · use j*(r+1);rw [J];ring
    · use r*(j+1);rw [J];ring
  obtain ⟨k,K⟩:=E
  have K':(r:ℤ)*(r+1)=(k:ℤ)+k:=by exact_mod_cast K
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨k,1-3*(k:ℤ),?_⟩
  unfold u6 v6;push_cast;linear_combination K'
def adjF (r:ℕ) := if r%3=1 then 3*f6 r else f6 r
def adjV (r:ℕ) := if r%3=1 then v6 r/3 else v6 r
theorem middleAdj (k:ℕ) :
    adjF (3*k+1)=9*(2*k+1) ∧ adjV (3*k+1)=3*k*(k+1)+1 ∧ v6 (3*k+1)=3*(3*k*(k+1)+1) := by
  have M:(3*k+1)%3=1:=by omega
  have V:v6 (3*k+1)=3*(3*k*(k+1)+1):=by unfold v6;ring
  refine ⟨?_,?_,V⟩
  · rw [adjF,if_pos M];unfold f6;ring
  · rw [adjV,if_pos M,V];omega
theorem coprimeAdjusted (r:ℕ) :
    (adjF r).Coprime (u6 r) ∧ (adjF r).Coprime (adjV r) ∧ (u6 r).Coprime (adjV r) ∧
    Nat.Coprime 3 (adjV r) ∧ adjF r*u6 r*adjV r=f6 r*u6 r*v6 r := by
  let k:=r/3
  rcases (show r=3*k ∨ r=3*k+1 ∨ r=3*k+2 by dsimp [k];omega) with J|J|J
  · have M:r%3≠1:=by omega
    rw [adjF,adjV,if_neg M,if_neg M]
    refine ⟨coprimeFU r,?_,coprimeUV r,?_,rfl⟩
    · apply Nat.isCoprime_iff_coprime.mp
      refine ⟨1+2*(k:ℤ)*(f6 r:ℤ),-8*(k:ℤ),?_⟩
      rw [J];unfold f6 v6;push_cast;ring
    · apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-(k:ℤ)*(3*k+1),1,?_⟩
      rw [J];unfold v6;push_cast;ring
  · rw [J]
    obtain ⟨F,V,W⟩:=middleAdj k
    have d:adjV (3*k+1)∣v6 (3*k+1):=by rw [V,W];use 3;ring
    refine ⟨?_,?_,(coprimeUV _).of_dvd_right d,?_,?_⟩
    · rw [adjF,if_pos (by omega)]
      exact (coprimeThreeU _).mul_left (coprimeFU _)
    · rw [F,V];apply Nat.isCoprime_iff_coprime.mp
      refine ⟨(2*(k:ℤ)+1)^3,16*(3*(k:ℤ)*(k+1)+1)-24*(2*(k:ℤ)+1)^2,?_⟩
      push_cast;ring
    · rw [V];apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-(k:ℤ)*(k+1),1,?_⟩;push_cast;ring
    · rw [F,V,W];unfold f6;ring
  · have M:r%3≠1:=by omega
    rw [adjF,adjV,if_neg M,if_neg M]
    refine ⟨coprimeFU r,?_,coprimeUV r,?_,rfl⟩
    · apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-1-(2*(k:ℤ)+2)*(f6 r:ℤ),4*(2*(k:ℤ)+2),?_⟩
      rw [J];unfold f6 v6;push_cast;ring
    · apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-(3*(k:ℤ)+2)*(k+1),1,?_⟩
      rw [J];unfold v6;push_cast;ring
/-- Allocate the entire literal sixth power to the three corrected coprime binomial factors. -/
theorem sexticAllocation (a r:ℕ) (A:0<a) (H:a^6∣f6 r*u6 r*v6 r) :
    ∃ d0 d1 d2:ℕ, a=d0*(d1*d2) ∧ d0.Coprime d1 ∧ d0.Coprime d2 ∧ d1.Coprime d2 ∧
    Nat.Coprime 3 d1 ∧ Nat.Coprime 3 d2 ∧
    d0^6∣adjF r ∧ d1^6∣u6 r ∧ d2^6∣adjV r := by
  obtain ⟨FU,FV,UV,V3,productEq⟩:=coprimeAdjusted r
  let f:=adjF r;let u:=u6 r;let v:=adjV r
  have P:a^6 ∣ f*(u*v):=by rw [←mul_assoc];exact productEq.symm ▸ H
  have AD:a∣f*(u*v):=(dvd_pow_self a (by decide : (6:ℕ)≠0)).trans P
  let w:=a.gcd (u*v);let d0:=a.gcd f;let d1:=w.gcd u;let d2:=w.gcd v
  have Fuv:f.Coprime (u*v):=FU.mul_right FV
  have E0:d0*w=a:=(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime Fuv).mpr AD
  have D:w∣u*v:=Nat.gcd_dvd_right _ _
  have E1:d1*d2=w:=(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime UV).mpr D
  have X:d0∣f:=Nat.gcd_dvd_right _ _
  have Y:d1∣u:=Nat.gcd_dvd_right _ _
  have Z:d2∣v:=Nat.gcd_dvd_right _ _
  have a0:d0∣a:=Nat.gcd_dvd_left _ _
  have wa:w∣a:=Nat.gcd_dvd_left _ _
  have a1:d1∣a:=(Nat.gcd_dvd_left _ _).trans wa
  have a2:d2∣a:=(Nat.gcd_dvd_left _ _).trans wa
  have limb (d x y:ℕ) (da:d∣a) (dx:d∣x) (cop:x.Coprime y) (B:a^6∣x*y) : d^6∣x :=
    ((cop.of_dvd_left dx).pow_left 6).dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd da 6).trans B)
  refine ⟨d0,d1,d2,by rw [E1,E0],(FU.of_dvd_left X).of_dvd_right Y,
    (FV.of_dvd_left X).of_dvd_right Z,(UV.of_dvd_left Y).of_dvd_right Z,
    (coprimeThreeU r).of_dvd_right Y,V3.of_dvd_right Z,limb d0 f (u*v) a0 X Fuv P,?_,?_⟩
  · exact limb d1 u (f*v) a1 Y (FU.symm.mul_right UV) (by convert P using 1 <;> ring)
  · exact limb d2 v (f*u) a2 Z (FV.symm.mul_right UV.symm) (by convert P using 1 <;> ring)
end SmallFactors
end
section
namespace SmallFactors
theorem actualSevenClosure (a r:ℕ) (A51:51≤a) (upper:a<30000) (oddA:Odd a) (cap:r+1 ≤ smallN6 a) : ¬ a^6 ∣ (r+1)^6-r^6 := by
  intro first
  have A:0<a:=by omega
  have P:a^6 ∣ f6 r*u6 r*v6 r:=by rw [triple6,Nat.add_sub_cancel_left] at first;exact first
  obtain ⟨d0,d1,d2,F,C1,C2,C3,C4,C5,X,Y,Z⟩:=sexticAllocation a r A P
  have pos:d0≠0 ∧ d1≠0 ∧ d2≠0:=by
    constructor
    · intro c;rw [F,c,zero_mul] at A;omega
    · constructor <;> intro c <;> simp [F,c] at A
  have V:d2^6 ∣ v6 r:=by
    by_cases M:r%3=1
    · have R:r=3*(r/3)+1:=by omega
      obtain ⟨_,v,w⟩:=middleAdj (r/3)
      have V:adjV r∣v6 r:=by rw [R,v,w];use 3;ring
      exact Z.trans V
    · simpa only [adjV,if_neg M] using Z
  have X3:d0^6∣3*f6 r:=by
    by_cases M:r%3=1
    · simpa only [adjF,if_pos M] using X
    · rw [adjF,if_neg M] at X;exact dvd_mul_of_dvd_right X 3
  have B:limb6 a d0∣f6 r:=by
    unfold limb6
    split
    · rename_i h
      have da:3∣a:=Nat.dvd_of_mod_eq_zero h
      rw [F] at da
      have p:Nat.Prime 3:=by decide
      have dd:3∣d0:=by
        rcases p.dvd_mul.mp da with k|k
        · exact k
        · rcases p.dvd_mul.mp k with J|J
          · exact False.elim ((p.coprime_iff_not_dvd.mp C4) J)
          · exact False.elim ((p.coprime_iff_not_dvd.mp C5) J)
      have D:3∣d0^6:=dd.trans (dvd_pow_self d0 (by decide : (6:ℕ)≠0))
      have K:3*(d0^6/3)=d0^6:=by simpa only [mul_comm] using Nat.div_mul_cancel D
      obtain ⟨j,J⟩:=X3
      refine ⟨j,?_⟩
      have E:3*f6 r=3*(d0^6/3*j):=by rw [←mul_assoc,K];exact J
      omega
    · rename_i h
      have no:¬3∣a:=by intro D;exact h (Nat.mod_eq_zero_of_dvd D)
      have C:Nat.Coprime 3 a:=(Nat.prime_three.coprime_iff_not_dvd).mpr no
      have cd:Nat.Coprime 3 d0:=C.of_dvd_right ⟨d1*d2,F⟩
      exact (cd.symm.pow_left 6).dvd_of_dvd_mul_left X3
  obtain ⟨B0,B1,B2⟩:=coords6 a r d0 d1 d2 upper cap X3 Y V
  have oo:Odd (d0*(d1*d2)):=F ▸ oddA
  obtain ⟨O0,O12⟩:=Nat.odd_mul.mp oo
  obtain ⟨O1,O2⟩:=Nat.odd_mul.mp O12
  obtain ⟨j,J⟩:=O0
  obtain ⟨k,K⟩:=O1
  obtain ⟨l,L⟩:=O2
  have m1:d1%3≠0:=by intro H;exact (Nat.prime_three.coprime_iff_not_dvd.mp C4) (Nat.dvd_of_mod_eq_zero H)
  have m2:d2%3≠0:=by intro H;exact (Nat.prime_three.coprime_iff_not_dvd.mp C5) (Nat.dvd_of_mod_eq_zero H)
  let u:Fin 764:=⟨d1,B1⟩;let v:Fin 764:=⟨d2,by omega⟩
  have t1:=checkedSevenSide6 k (by omega)
  have t2:=checkedSevenSide6 l (by omega)
  have top:=nMax6 a upper
  have R:r≤257400000:=by omega
  have s1:=finiteOtherEntry6_sound u k K m1 t1 r R Y
  have s2:=finiteSideEntry6_sound v l L m2 t2 r (by omega) V
  obtain ⟨w,W,_⟩:=List.mem_flatMap.mp s1
  have d1tag:=tagOfSide6 d1 w W
  have d2tag:=tagOfSide6 d2 _ s2
  have check:=getActualSplit6 j d1 d2 (by omega) d1tag d2tag
  rw [←J] at check
  have passes : 51 ≤ a ∧ a < 30000 ∧ d0.Coprime d1 ∧ d0.Coprime d2 ∧ d1.Coprime d2 := ⟨A51,upper,C1,C2,C3⟩
  simp only [actualSplit6,←F,if_pos passes] at check
  have size:=boundSplit6_sound r _ _ _ _ cap B Y V
  rw [size,Bool.false_or] at check
  exact threeRanks6_sound a (smallN6 a) r (limb6 a d0) u v k l K L m1 m2 t1 t2 R (by omega) B Y V check first
end SmallFactors
end
section
noncomputable section
namespace Spacing
open GPWeightedCutoff GPBinomialPower SmallFactors
theorem noSexticLowTie (a m r:ℕ) (lp:LowPair 6 a m r):
    OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) r≠OMA.S_arxiv_2604_14639.x m 6 (a:ℝ) (r+1):=by
  by_cases high:30000≤a
  · exact actualHighNoTie6 a m r lp high
  by_cases small:a≤49
  · exact actualTinyNoTie6 a m r lp small
  have ⟨_,_,oddA,_,_,_,_,_,_,first,_,_⟩:=lp
  have U:51≤a:=by obtain ⟨j,J⟩:=oddA;omega
  intro tie
  exact actualSevenClosure a r U (by omega) oddA (actualSmallNBound6 a m r lp (by omega) tie) first
end Spacing
end
end
end
section
open GPCubicExact
namespace GPSquaredPeak
theorem ratio_sq_diff (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
    (hi : 0 ≤ i) (hi' : i+1 ≤ R) :
    0 ≤ (ratio m a (i+1))^2-(ratio m a i)^2 ∧
        (ratio m a (i+1))^2-(ratio m a i)^2 ≤ (4/R)*(ratio m a R)^2 := by
  let v := ratio m a (i+1);let w:=ratio m a i;let q:=ratio m a R
  obtain ⟨v0,vq⟩ := ratio_nonneg m a R (i+1) ha hR hU (by linarith) hi'
  obtain ⟨w0,wq⟩ := ratio_nonneg m a R i ha hR hU hi (by linarith)
  obtain ⟨D0,DU⟩ := ratio_diff m a R i ha hR hU hi hi'
  change 0 ≤ v-w at D0;change v-w ≤ (2/R)*q at DU
  change 0 ≤ v at v0;change 0 ≤ w at w0;change v ≤ q at vq;change w ≤ q at wq
  have P : 0 ≤ q := v0.trans vq
  have K : v+w≤2*q := by linarith
  change 0 ≤ v^2-w^2 ∧ v^2-w^2 ≤ (4/R)*q^2
  rw [show v^2-w^2=(v-w)*(v+w) by ring]
  refine ⟨by positivity,?_⟩
  calc _ ≤ ((2/R)*q)*(2*q) := mul_le_mul DU K (by positivity) (by positivity)
       _ = _ := by ring
end GPSquaredPeak
end
section
open Finset
noncomputable section
open GPCubicExact
namespace GPSquaredPeak
def term (m a i : ℕ) : ℕ := (m.choose i * a^i)^2
def num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
def rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
theorem term_pos (m a i : ℕ) (ha : 0 < a) (hi : i ≤ m) : 0 < term m a i := by
  unfold term
  exact pow_pos (mul_pos (Nat.choose_pos hi) (pow_pos ha _)) _
theorem num_pos (m a i : ℕ) : 0 < num m a i := by
  have H := single_le_sum (f:=term m a) (fun u _ => Nat.zero_le _) (by simp : 0∈range (i+1))
  have J : term m a 0=1 := by simp [term]
  unfold num;omega
theorem num_step (m a i : ℕ) : num m a (i+1)=num m a i+term m a (i+1) := by
  unfold num;rw [sum_range_succ]
theorem term_step (m a i : ℕ) : (i+1)^2 * term m a (i+1) = (a*(m-i))^2 * term m a i := by
  have H : (i+1)*(m.choose (i+1)*a^(i+1))=(a*(m-i))*(m.choose i*a^i) := by
    calc _ = (m.choose (i+1)*(i+1))*(a^i*a) := by rw [pow_succ];ring
         _ = _ := by rw [Nat.choose_succ_right_eq];ring
  calc _ = ((i+1)*(m.choose (i+1)*a^(i+1)))^2 := by simp only [term,mul_pow]
       _ = _ := by rw [H];simp only [term,mul_pow]
theorem reverse_step (m a i : ℕ) (ha : 0 < a) (hi : i < m) :
    rev m a (i+1) = 1+(ratio m a (i+1))^2 * rev m a i := by
  have p := term_pos m a i ha (by omega)
  have p' := term_pos m a (i+1) ha (by omega)
  have q : 0 < (term m a i:ℝ) := by exact_mod_cast p
  have q' : 0 < (term m a (i+1):ℝ) := by exact_mod_cast p'
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have d : 0 < (m:ℝ)-(i:ℝ) := by
    have H : (i:ℝ) < m := by exact_mod_cast hi
    linarith
  have V := congrArg (fun z : ℕ => (z:ℝ)) (term_step m a i)
  push_cast [Nat.cast_sub (by omega : i ≤ m)] at V
  simp only [rev,num_step,Nat.cast_add]
  unfold ratio
  rw [show (m:ℝ)+1-((i:ℝ)+1)=(m:ℝ)-i by ring]
  field_simp [q.ne',q'.ne',A.ne',d.ne']
  nlinarith only [congrArg (fun z : ℝ => z*(num m a i:ℝ)) V]
theorem rev_zero (m a : ℕ) : rev m a 0 = 1 := by simp [rev,num,term]
end GPSquaredPeak

end
end
section
open GPCubicExact
namespace GPSquaredPeak
theorem trueEnclosure (m a r : ℕ) (ha : 0 < a) (hr : 0 < r) (hrm : r ≤ m)
    (hU : (r:ℝ) ≤ (m:ℝ)+1-r) (hY : (ratio m a r)^2 < 1) :
    let Y:ℝ := (ratio m a r)^2
    let E:ℝ := Y*(4/(r:ℝ)*Y)/(1-Y)^3
    1 ≤ rev m a r ∧ 0 ≤ 1/(rev m a r)-(1-Y) ∧ 1/(rev m a r)-(1-Y) ≤ E := by
  let R : ℝ := r
  let Y : ℝ := (ratio m a R)^2
  let δ : ℝ := 4/R*Y
  let E : ℝ := Y*δ/(1-Y)^3
  let u := fun k : ℕ => (ratio m a k)^2
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have RP : 0<R := by dsimp [R];exact_mod_cast hr
  have Y0 : 0 ≤ Y := by
    have H := (ratio_nonneg m a R R A RP hU RP.le le_rfl).1
    dsimp [Y];positivity
  have Y1 : Y < 1 := hY
  have P : 0 < 1-Y := by linarith
  have d0 : 0 ≤ δ := by dsimp [δ];positivity
  have e0 : 0 ≤ E := by dsimp [E];positivity
  have stable : Y*(δ/(1-Y)^2+E) ≤ E := by dsimp [E];field_simp <;> ring_nf <;> exact le_rfl
  obtain ⟨S,hL,hH⟩ := ratio_enclosure r u (rev m a) Y δ E Y1 d0 e0
      (by simp [u,ratio]) (rev_zero m a) (by
        intro k hk
        have K : (k:ℝ) ≤ R := by dsimp [R];exact_mod_cast hk
        have H := ratio_nonneg m a R k A RP hU (by positivity) K
        exact ⟨pow_nonneg H.1 _,pow_le_pow_left₀ H.1 H.2 2⟩) (by
        intro k hk
        have K : (k:ℝ)+1 ≤ R := by dsimp [R];exact_mod_cast (show k+1≤r by omega)
        simpa [u,Y,δ] using ratio_sq_diff m a R k A RP hU (by positivity) K) (by
        intro k hk;simpa [u] using reverse_step m a k ha (by omega)) stable
  change 1 ≤ rev m a r ∧ 0 ≤ 1/rev m a r-(1-Y) ∧ 1/rev m a r-(1-Y) ≤ E
  change 0 ≤ 1/(1-Y)-rev m a r at hL
  change 1/(1-Y)-rev m a r ≤ E at hH
  let S0 := rev m a r
  have sp : 0 < S0 := by dsimp [S0];linarith
  have eq : 1/S0-(1-Y) = (1/(1-Y)-S0)*(1-Y)/S0 := by field_simp <;> ring
  refine ⟨S,?_,?_⟩
  · change 0 ≤ 1/S0-(1-Y);rw [eq];positivity
  · change 1/S0-(1-Y) ≤ E
    rw [eq]
    apply (div_le_iff₀ sp).mpr
    calc
      _ ≤ E*(1-Y) := mul_le_mul_of_nonneg_right hH P.le
      _ ≤ E*S0 := by apply mul_le_mul_of_nonneg_left _ e0;dsimp [S0];linarith
end GPSquaredPeak
end
section
open GPCubicExact
namespace GPSquaredPeak
theorem numerator_ratio_id (m a r : ℕ) (ha : 0 < a) (hrm : r < m) :
    let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
    (num m a (r+1):ℝ)/(((a:ℝ)+1)^2*(num m a r:ℝ)) =
      1/((a:ℝ)+1)^2+(t0/((a:ℝ)+1))^2/(rev m a r) := by
  let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
  have dp : 0 < (term m a r:ℝ) := by exact_mod_cast term_pos m a r ha (by omega)
  have np : 0 < (num m a r:ℝ) := by exact_mod_cast num_pos m a r
  have ap : 0 < (a:ℝ)+1 := by positivity
  have rp : 0 < (r:ℝ)+1 := by positivity
  have h1 := congrArg (fun z : ℕ => (z:ℝ)) (term_step m a r)
  push_cast [Nat.cast_sub (by omega : r ≤ m)] at h1
  have hT : (term m a (r+1):ℝ)=t0^2*(term m a r:ℝ) := by
    dsimp [t0]
    field_simp [rp.ne']
    linear_combination h1
  rw [num_step,Nat.cast_add,hT]
  unfold rev
  change _ = 1/((a:ℝ)+1)^2+(t0/((a:ℝ)+1))^2/((num m a r:ℝ)/(term m a r:ℝ))
  field_simp [dp.ne',np.ne',ap.ne'] <;> ring

theorem wrong_side (A T RN t0 kap S : ℝ) (ha : 2 ≤ A) (ts : 1 ≤ T) (ss : 1 ≤ S)
    (tSide : A ≤ t0) (kSide : A < kap) (revLo : 0 ≤ 1/S-(1-(1/kap)^2))
    (mul1 : RN*T=1) (id : RN=1/A^2+(t0/A)^2/S) : False := by
  have a0 : 0<A := by linarith
  have k0 : 0<kap := by linarith
  have s0 : 0<S := by linarith
  have t1 : 1 ≤ t0/A := (one_le_div a0).mpr tSide
  have ww : 1 ≤ (t0/A)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) t1 2
  have ks : (1/kap)^2 < 1/A^2 := by
    rw [div_pow,one_pow]
    exact one_div_lt_one_div_of_lt (pow_pos a0 2) (pow_lt_pow_left₀ kSide a0.le (by decide))
  have ws := div_le_div_of_nonneg_right ww s0.le
  have rn : 1 < RN := by linarith
  have H := mul_le_mul_of_nonneg_left ts (by linarith : 0≤RN)
  linarith
end GPSquaredPeak
end
section
open GPWeightedCutoff
namespace GPSquaredPeak
theorem peak_eq_nat (m a r : ℕ) :
    OMA.S_arxiv_2604_14639.x m 2 (a:ℝ) r=(num m a r:ℝ)/(denom r a 2:ℝ) := by
  unfold OMA.S_arxiv_2604_14639.x num term denom
  push_cast
  rfl
theorem actualTie (m a r : ℕ) (ha : 0 < a)
    (H : OMA.S_arxiv_2604_14639.x m 2 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 2 (a:ℝ) (r+1)) :
    ((num m a (r+1):ℝ)/(((a:ℝ)+1)^2*(num m a r:ℝ)))*
      ((((a:ℝ)+1)^2*(denom r a 2:ℝ))/(denom (r+1) a 2:ℝ))=1 := by
  have D (k : ℕ) : 0 < denom k a 2 := by
    unfold denom
    have HH := Finset.single_le_sum (f:=fun i => (k.choose i*a^i)^2) (fun i _ => Nat.zero_le _)
       (by simp : 0∈Finset.range (k+1))
    simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow] at HH
    omega
  have d0 : (denom r a 2:ℝ) ≠ 0 := by exact_mod_cast (D r).ne'
  have d1 : (denom (r+1) a 2:ℝ) ≠ 0 := by exact_mod_cast (D (r+1)).ne'
  have n0 : (num m a r:ℝ) ≠ 0 := by exact_mod_cast (num_pos m a r).ne'
  have a0 : (a:ℝ)+1 ≠ 0 := by positivity
  rw [peak_eq_nat,peak_eq_nat] at H
  have V := (div_eq_div_iff d0 d1).mp H
  field_simp [a0,n0,d1]
  nlinarith only [V]

end GPSquaredPeak
end
section
open GPWeightedCutoff Finset
namespace GPSquaredPeak
theorem twoDigits (a r : ℕ) (ha : 0<a) (hr : 2≤r)
    (H : denom r a 2≡denom (r+1) a 2 [MOD a^(2*(r+1))]) :
    (a:ℤ)^2 ∣ 2*(r:ℤ)+1 ∧ (a:ℤ)^4 ∣ 16*(r:ℤ)+8-(a:ℤ)^2 := by
  obtain ⟨j,J⟩:=firstDigit r (r+1) a 2 (by omega) (by omega) ha H
  have P : 2*(r:ℤ)+1=(a:ℤ)^2*j := by
    have mono : r^2 ≤ (r+1)^2 := by nlinarith
    have N : (r+1)^2=r^2+a^2*j := by omega
    have N' : ((r:ℤ)+1)^2=(r:ℤ)^2+(a:ℤ)^2*j := by exact_mod_cast N
    linarith
  refine ⟨⟨j,P⟩,?_⟩
  have D:=secondDigit r (r+1) a 2 hr (by omega) ha H
  obtain ⟨k,K⟩:=D.dvd
  push_cast at K
  have F:=Nat.choose_succ_right_eq r 1
  simp only [Nat.choose_one_right] at F
  have E : ((r.choose 2:ℕ):ℤ)*2=(r:ℤ)*((r-1:ℕ):ℤ) := by exact_mod_cast F
  rw [Nat.cast_sub (by omega : 1≤r)] at E
  have inc : (r+1).choose 2=r.choose 2+r := by rw [Nat.choose_succ_succ];simp [Nat.add_comm]
  rw [inc] at K;push_cast at K
  have S : 2*(r:ℤ)+1+(a:ℤ)^2*(r:ℤ)^3=(a:ℤ)^4*k := by
    linear_combination K-(a:ℤ)^2*r*E
  refine ⟨8*k-(j:ℤ)*(4*(r:ℤ)^2-2*r+1),?_⟩
  linear_combination 8*S - (a:ℤ)^2*(4*(r:ℤ)^2-2*r+1)*P
theorem lowWeight (a r : ℕ) (ha : 3≤a) (low : r<100*(a+1))
    (d : (a:ℤ)^2 ∣ 2*(r:ℤ)+1) (e : (a:ℤ)^4 ∣ 16*(r:ℤ)+8-(a:ℤ)^2) : a<13 := by
  have q: (a:ℤ)^2≤2*(r:ℤ)+1:=Int.le_of_dvd (by positivity) d
  have big:0<(a:ℤ)^2:=by positivity
  have V:=(Int.le_of_dvd (show 0<16*(r:ℤ)+8-(a:ℤ)^2 by linarith) e)
  by_contra! p
  have p' : (13:ℤ)≤a:=by exact_mod_cast p
  have R : (r:ℤ)<100*((a:ℤ)+1):=by exact_mod_cast low
  have C:=pow_le_pow_left₀ (by norm_num : (0:ℤ)≤13) p' 3
  nlinarith only [mul_le_mul_of_nonneg_right C (show (0:ℤ)≤a by positivity),V,R,p',sq_nonneg (a:ℤ)]
end GPSquaredPeak
end
section
namespace GPSquaredPeak
theorem geomError (n r Y : ℝ) (N : n=r+1) (big : 400≤n) (Y0 : 0≤Y) (Yu : Y≤1/9) :
    n*(Y*(4/r*Y)/(1-Y)^3)≤1/8 := by
  have P : 0<r := by linarith
  have dp : 0<1-Y := by linarith
  have D : 1/2≤(1-Y)^3 := by
    have H:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/9) (by linarith : 8/9≤1-Y) 3
    nlinarith
  have Ysq : Y^2≤1/81 := by nlinarith only [pow_le_pow_left₀ Y0 Yu 2]
  have NR : n≤10/9*r := by linarith
  have K : 32*n*Y^2≤r*(1-Y)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left Ysq (show 0≤32*n by linarith),NR,
      mul_le_mul_of_nonneg_left D P.le,P.le]
  field_simp [P,dp]
  nlinarith only [K]
theorem numBudget (n A c t kap S E RN : ℝ)
    (N : 400≤n) (A4 : 4≤A) (cl : 1/2≤c) (cu : c≤9/4) (K : 0<kap)
    (t0 : 0≤t) (tk : t≤kap) (w : t/A=1-c/n) (geom : n*(1-t/kap)≤2)
    (e0 : 0≤1/S-(1-(1/kap)^2)) (eU : 1/S-(1-(1/kap)^2)≤E) (eB : n*E≤1/8)
    (id : RN=1/A^2+(t/A)^2/S) : 3/5 < n*(1-RN) := by
  have np : 0<n:=by linarith
  have ap : 0<A:=by linarith
  have cpos : 0≤c:=by linarith
  have tq : 0≤t/kap:=div_nonneg t0 K.le
  have tqu : t/kap≤1 := (div_le_one K).mpr tk
  have za : 0≤t/A := div_nonneg t0 ap.le
  have zu : t/A≤1 := by rw [w];linarith [div_nonneg cpos np.le]
  have zsq : (t/A)^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr zu) (show 0≤1+t/A by linarith)]
  have geom2 : n*(1-(t/kap)^2)≤4 := by
    nlinarith only [geom,mul_nonneg np.le (sq_nonneg (1-t/kap))]
  have divA : n*(1-(t/kap)^2)/A^2≤1/4 := (div_le_iff₀ (pow_pos ap _)).mpr (by nlinarith only [geom2,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) A4 2])
  have csmall : c^2/n≤1/50 := (div_le_iff₀ np).mpr (by nlinarith only [pow_le_pow_left₀ cpos cu 2,N])
  let e:=1/S-(1-(1/kap)^2)
  have tail : n*(t/A)^2*e≤1/8 := by
    have q:=mul_le_mul_of_nonneg_right zsq e0
    have z:=mul_le_mul_of_nonneg_left (show (t/A)^2*e≤E by dsimp [e];nlinarith only [q,eU]) np.le
    nlinarith only [z,eB]
  have lin : t/A=1-c/n:=w
  have bare : n*(1-RN)=2*c-c^2/n-n*(1-(t/kap)^2)/A^2 - n*(t/A)^2*e := by
    rw [id];dsimp only [e]
    have w': (t/A)^2=(1-c/n)^2 := congrArg (·^2) w
    have alg : n*(1-(1/A^2+(t/A)^2/S))=n*(1-(t/A)^2)-n*(1-(t/kap)^2)/A^2-
        n*(t/A)^2*(1/S-(1-(1/kap)^2)) := by ring
    rw [alg,w'];field_simp [np.ne'];ring
  linarith
end GPSquaredPeak
end
section
open GPCubicExact GPWeightedCutoff
namespace GPSquaredPeak
theorem offsetAtMostHalf (a m r : ℕ) (u : ℤ) (A : ℤ) (ha : 3≤a)
    (defU : u=(a:ℤ)*m-(2*a+1)*r) (defA : A=(a:ℤ)+1)
    (digit : (a:ℤ)^2 ∣ 2*(r:ℤ)+1) (uA : u<A) : 2*u≤A := by
  obtain ⟨j,J⟩:=digit
  let k:ℤ:=2*m-4*(r:ℤ)-(a:ℤ)*j
  have E : 2*u-1=(a:ℤ)*k := by dsimp [k];rw [defU];linear_combination -J
  have pp:(0:ℤ)<a:=by exact_mod_cast (show 0<a by omega)
  by_cases K:k≤1
  · have H:=mul_le_mul_of_nonneg_left K pp.le
    rw [defA];nlinarith only [H,E]
  · have K2 : 2≤k:=by omega
    have H:=mul_le_mul_of_nonneg_left K2 pp.le
    rw [defA] at uA;omega
theorem region (m a r : ℕ) (ha : 3≤a) (hm : 5 ≤ m) (win : r ≤ middle a m)
    (R : 0<r) :
    (r:ℝ)≤(m:ℝ)+1-r ∧ -(a:ℝ)-2≤(a:ℝ)*m-(2*a+1)*r := by
  have P : 0<2*a+1:=by omega
  have V: r*(2*a+1)≤a*m+a+2 := (Nat.le_div_iff_mul_le P).mp win
  have V' : (r:ℤ)*(2*a+1)≤(a:ℤ)*m+a+2:=by exact_mod_cast V
  have RM : 2*r ≤ m+1 := by
    by_contra! h
    have H:=Nat.mul_le_mul_right (2*a+1) h
    nlinarith
  constructor
  · have V : 2*(r:ℝ) ≤ m+1:=by exact_mod_cast RM
    linarith
  · exact_mod_cast (show -(a:ℤ)-2≤(a:ℤ)*m-(2*a+1)*r by linarith)
theorem geometry (r U a A u t kap : ℝ) (hr : 1≤r) (U0 : r≤U) (ha : 3≤a)
    (AA : A=a+1) (tr : t=a*(U-1)/(r+1)) (kr : kap=a*U/r) (ul : -a-2≤u) :
    0≤t ∧ a≤kap ∧ t≤kap ∧ (r+1)*(1-t/kap)≤2 ∧ 1-u/A≤9/4 ∧ (1/kap)^2≤1/9 := by
  have rp : 0<r := by linarith
  have up : 0<U := by linarith
  have aa : 0<a := by linarith
  have A0 : 0<A := by linarith
  have kp : 0<kap:=by rw [kr];positivity
  have kl : a≤kap := by rw [kr];exact (le_div_iff₀ rp).mpr (mul_le_mul_of_nonneg_left U0 aa.le)
  have rg : t/kap=(r/(r+1))*(1-1/U):=by rw [tr,kr];field_simp <;> ring
  have td : (r+1)*(1-t/kap)=1+r/U := by rw [rg];field_simp <;> ring
  have tp : 0≤t := by rw [tr];exact div_nonneg (mul_nonneg aa.le (by linarith)) (by linarith)
  have tku : t≤kap := by
    apply (div_le_one kp).mp
    have v : 0≤r/U:=div_nonneg rp.le up.le
    have v2 : 0≤(r+1)*(1-t/kap) := by rw [td];linarith
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (show 0<r+1 by linarith)).mp v2)
  have gg : (r+1)*(1-t/kap)≤2 := by rw [td];linarith [(div_le_one up).mpr U0]
  have low : -(5/4)≤u/A := (le_div_iff₀ A0).mpr (by linarith)
  have pp : 0≤1/kap := by positivity
  have k3 : 1/kap≤1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨tp,kl,tku,gg,by linarith,by nlinarith only [pow_le_pow_left₀ pp k3 2]⟩
end GPSquaredPeak
end
section
open Polynomial Finset
open scoped Polynomial
namespace GPSquaredPeak
noncomputable def tri (b c d : ℝ) : ℝ[X] := C c * X^2 + C b * X + C d
noncomputable def ctr (b c d : ℝ) (n : ℕ) := ((tri b c d)^n).coeff n
theorem trinomialRec (b c d : ℝ) (n : ℕ) :
    ((n:ℝ)+2)*ctr b c d (n+2)=(2*n+3)*b*ctr b c d (n+1)-((n:ℝ)+1)*(b^2-4*c*d)*ctr b c d n := by
  let Q:=tri b c d
  let S:ℝ[X]:=C c*X^2-C d
  let V:=Q^(n+1)*S
  have coeffzero : (X*derivative V-C ((n:ℝ)+2)*V).coeff (n+2)=0 := by
    rw [coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast;ring
  have dQ : derivative Q=2*C c*X+C b := by dsimp [Q,tri];simp;ring
  have dS : derivative S=2*C c*X := by dsimp [S];simp;ring
  have poly : C ((n:ℝ)+2)*Q^(n+2) - C ((2*(n:ℝ)+3)*b)*(X*Q^(n+1)) +
      C (((n:ℝ)+1)*(b^2-4*c*d))*(X^2*Q^n)= X*derivative V-C ((n:ℝ)+2)*V := by
    dsimp only [V];rw [derivative_mul,derivative_pow_succ,dQ,dS]
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]
    rw [show Q^(n+2)=Q^n*Q^2 by rw [pow_add],pow_succ]
    dsimp only [Q,tri,S];ring
  rw [← poly,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul] at coeffzero
  change _=((2*(n:ℝ)+3)*b)*((Q^(n+1)).coeff (n+1)) - _ 
  dsimp [ctr,Q] at coeffzero ⊢
  linarith
theorem centerSquared (a : ℝ) (n : ℕ) :
    ctr (1+a^2) 1 (a^2) n=∑i∈range (n+1),((n.choose i:ℝ)*a^i)^2 := by
  have Q : tri (1+a^2) 1 (a^2)=(X+C (1:ℝ))*(X+C (a^2)) := by dsimp [tri];simp;ring
  unfold ctr
  rw [Q,mul_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have k : i≤n := by simpa using mem_range.mp hi
  rw [coeff_X_add_C_pow,coeff_X_add_C_pow,one_pow,one_mul,Nat.choose_symm k,Nat.sub_sub_self k]
  ring
end GPSquaredPeak
end
section
namespace GPSquaredPeak
/-- Elementary comparison for the normalized Legendre three-term recurrence. -/
theorem oneBarrier (n : ℕ) (lam x y : ℝ) (N : 1≤n) (L : 0<lam) (U : lam≤1)
    (x0 : 0≤x) (x1 : x≤1) (crude : y≤((n:ℝ)+1)*lam/2)
    (step : y=lam/2+(1-lam)*x/(1-x/(n:ℝ))) : y≤1 := by
  by_cases sm : ((n:ℝ)+1)*lam≤2
  · linarith
  have high : 2<((n:ℝ)+1)*lam := lt_of_not_ge sm
  have N0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have N1 : 1<(n:ℝ) := by
    by_contra! h
    have H:=mul_le_mul_of_nonneg_right (show (n:ℝ)+1≤2 by linarith) L.le
    linarith
  have dn : 0<1-x/(n:ℝ) := sub_pos.mpr ((div_lt_one N0).mpr (by linarith))
  rw [step]
  have bound : (1-lam)*x/(1-x/(n:ℝ)) ≤ 1-lam/2 := by
    apply (div_le_iff₀ dn).mpr
    apply (mul_le_mul_iff_left₀ N0).mp
    have id : (1-lam/2)*(1-x/(n:ℝ))*(n:ℝ)=(1-lam/2)*((n:ℝ)-x) := by field_simp [N0.ne'] <;> ring
    rw [id]
    have coeff : 0≤(n:ℝ)*(1-lam)+(1-lam/2) := add_nonneg (mul_nonneg N0.le (sub_nonneg.mpr U)) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right x1 coeff,high]
  linarith
theorem secondBarrier (n : ℕ) (lam x y : ℝ) (N : 1≤n) (L : 0<lam) (U : lam≤1)
    (x0 : 0≤x) (x1 : x≤1) (y1 : y≤1)
    (xb : x≤1/2+2/(lam*(n:ℝ)))
    (step : y=lam/2+(1-lam)*x/(1-x/(n:ℝ))) :
    y≤1/2+2/(lam*((n:ℝ)+1)) := by
  have N0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have P : 0<lam*((n:ℝ)+1) := by positivity
  by_cases sm : lam*((n:ℝ)+1)≤4
  · have h : (1/2:ℝ)≤2/(lam*((n:ℝ)+1)) := (le_div_iff₀ P).mpr (by linarith)
    linarith
  have high : 4<lam*((n:ℝ)+1) := lt_of_not_ge sm
  have NL : 3<lam*(n:ℝ) := by nlinarith
  have n1 : 1<(n:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr U) N0.le]
  have NX : 0<(n:ℝ)-x := by linarith
  have den : 1-x/(n:ℝ)≠0 := (sub_pos.mpr ((div_lt_one N0).mpr (by linarith))).ne'
  have corr : (1-lam)*x^2/((n:ℝ)-x)≤1/(n:ℝ) := by
    apply (div_le_div_iff₀ NX N0).mpr
    have s : x^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr x1) (show 0≤1+x by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right s (show 0≤(1-lam)*(n:ℝ) by positivity),NL,x1]
  have Y : y=lam/2+(1-lam)*x+(1-lam)*x^2/((n:ℝ)-x) := by
    rw [step];field_simp [N0.ne',NX.ne',den];ring
  have bx := mul_le_mul_of_nonneg_left xb (sub_nonneg.mpr U)
  have J : lam/2+(1-lam)*(1/2+2/(lam*(n:ℝ)))+1/(n:ℝ)≤1/2+2/(lam*((n:ℝ)+1)) := by
    have d0 : 0<lam*(n:ℝ) := by positivity
    have nplus : 0 < (n:ℝ)+1 := by positivity
    field_simp [L,N0,nplus] <;> nlinarith only [high]
  linarith
end GPSquaredPeak
end
section
namespace GPSquaredPeak
theorem ratioBounds (lam : ℝ) (R : ℕ→ℝ) (L : 0<lam) (U : lam≤1)
    (base : R 0=1-lam/2)
    (step : ∀n:ℕ, ((n:ℝ)+2)*R (n+1)=(2*(n:ℝ)+3)*(1-lam/2)-((n:ℝ)+1)*(1-lam)/R n) :
    ∀n:ℕ, 0≤((n:ℝ)+1)*(1-R n) ∧ ((n:ℝ)+1)*(1-R n)≤1/2+2/(lam*((n:ℝ)+1)) := by
  let B:=1-lam/2
  have B0 : 0<B := by dsimp [B];linarith
  have Bsq : 1-lam≤B^2 := by dsimp [B];nlinarith only [sq_nonneg lam]
  have low (n:ℕ) : B≤R n := by
    induction n with
    | zero => rw [base]
    | succ n ih =>
      have rp:=B0.trans_le ih
      have ue : (1-lam)/R n≤B := (div_le_iff₀ rp).mpr (by nlinarith only [Bsq,mul_le_mul_of_nonneg_left ih B0.le])
      have eq:=step n
      change ((n:ℝ)+2)*R (n+1)=(2*(n:ℝ)+3)*B-((n:ℝ)+1)*(1-lam)/R n at eq
      rw [mul_div_assoc] at eq
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<(n:ℝ)+2 by positivity)).mp
      nlinarith only [eq,mul_le_mul_of_nonneg_left ue (show 0≤(n:ℝ)+1 by positivity)]
  let X (n:ℕ):=((n:ℝ)+1)*(1-R n)
  have recurrence (n:ℕ) : X (n+1)=lam/2+(1-lam)*X n/(1-X n/((n:ℝ)+1)) := by
    have ns : (n:ℝ)+1≠0:=by positivity
    have rp : R n≠0 := (B0.trans_le (low n)).ne'
    have one : 1-X n/((n:ℝ)+1)=R n := by dsimp [X];field_simp;ring
    rw [one];dsimp [X];push_cast
    have eq:=step n
    field_simp [rp] at eq ⊢
    linear_combination -eq
  have crude (n:ℕ) : X n≤((n:ℝ)+1)*lam/2 := by
    have Y := low n
    change 1-lam/2≤R n at Y
    dsimp [X];nlinarith only [mul_le_mul_of_nonneg_left Y (show 0≤(n:ℝ)+1 by positivity)]
  have all (n:ℕ) : 0≤X n ∧ X n≤1 ∧ X n≤1/2+2/(lam*((n:ℝ)+1)) := by
    induction n with
    | zero =>
      have x0 : X 0=lam/2 := by dsimp [X];rw [base];push_cast;ring
      rw [x0];norm_num
      exact ⟨by linarith,by linarith,by linarith [div_pos (by norm_num : (0:ℝ)<2) L]⟩
    | succ n ih =>
      obtain ⟨nn,un,bd⟩:=ih
      have rp : 0<1-X n/((n:ℝ)+1) := by
        have E : 1-X n/((n:ℝ)+1)=R n := by dsimp [X];field_simp;ring
        rw [E];exact B0.trans_le (low n)
      have recStep:=recurrence n
      have F:=crude (n+1)
      have y0 : 0 ≤ X (n+1):=by
        rw [recStep]
        exact add_nonneg (by positivity) (div_nonneg (mul_nonneg (sub_nonneg.mpr U) nn) rp.le)
      have I:=oneBarrier (n+1) lam (X n) (X (n+1)) (by omega) L U nn un (by simpa using F) (by simpa using recStep)
      have J:=secondBarrier (n+1) lam (X n) (X (n+1)) (by omega) L U nn un I (by simpa using bd) (by simpa using recStep)
      exact ⟨y0,I,by simpa using J⟩
  intro n;exact ⟨(all n).1,(all n).2.2⟩
end GPSquaredPeak
end
section
open GPWeightedCutoff Finset
namespace GPSquaredPeak
theorem denomDeficit (a n : ℕ) (ha : 0<a) :
    let A:ℝ:=(a:ℝ)+1
    let lam:ℝ:=4*(a:ℝ)/A^2
    let R:ℝ:=(denom (n+1) a 2:ℝ)/(A^2*(denom n a 2:ℝ))
    0≤((n:ℝ)+1)*(1-R) ∧ ((n:ℝ)+1)*(1-R)≤1/2+2/(lam*((n:ℝ)+1)) := by
  let A:ℝ:=(a:ℝ)+1
  let lam:ℝ:=4*(a:ℝ)/A^2
  let D (k:ℕ):ℝ:=(denom k a 2:ℝ)
  let R (k:ℕ):ℝ:=D (k+1)/(A^2*D k)
  have ap : 0<(a:ℝ):=by exact_mod_cast ha
  have AA : 0<A:=by dsimp [A];positivity
  have L : 0<lam:=by dsimp [lam];positivity
  have U : lam≤1:=by dsimp [lam];apply (div_le_one (pow_pos AA 2)).mpr;dsimp [A];nlinarith only [sq_nonneg ((a:ℝ)-1)]
  have Dpos (k:ℕ) : 0<D k := by
    have H:=single_le_sum (f:=fun i=>((k.choose i)*a^i)^2) (fun i _=>Nat.zero_le _) (by simp : 0∈range (k+1))
    have Z : 1 ≤ denom k a 2 := by simpa [denom] using H
    change (0:ℝ) < (denom k a 2:ℝ)
    exact_mod_cast (show 0 < denom k a 2 by omega)
  have eq (k:ℕ) : ctr (1+(a:ℝ)^2) 1 ((a:ℝ)^2) k=D k := by rw [centerSquared];simp [D,denom]
  have base : R 0=1-lam/2 := by
    dsimp [R,D,denom,lam,A];simp [sum_range_succ];field_simp;ring
  have recStep (k:ℕ) : ((k:ℝ)+2)*R (k+1)=(2*k+3)*(1-lam/2)-((k:ℝ)+1)*(1-lam)/R k := by
    have f:=trinomialRec (1+(a:ℝ)^2) 1 ((a:ℝ)^2) k
    rw [eq,eq,eq] at f
    dsimp [R,lam,A] at *
    field_simp [AA.ne',(Dpos k).ne',(Dpos (k+1)).ne']
    linear_combination 2 * f
  exact ratioBounds lam R L U base recStep n
end GPSquaredPeak
end
section
open GPWeightedCutoff Finset
namespace GPSquaredPeak
def short (a r : ℕ) := ∑i∈range 5,(r.descFactorial i/i.factorial)^2*(a^2)^i
theorem short_eq (a r : ℕ) : short a r=cut r (a^2) 2 5 := by
  unfold short cut;apply sum_congr rfl;intro i hi
  rw [Nat.choose_eq_descFactorial_div_factorial]
def shorts (a : ℕ) : Prop := ∀r : Fin (100*(a+1)),
  (2*(r.val:ℤ)+1)%(a:ℤ)^2=0 →
  (16*(r.val:ℤ)+8-(a:ℤ)^2)%(a:ℤ)^4=0 →
  short a r.val % ((a^2)^5)≠short a (r.val+1)%((a^2)^5)
instance (a : ℕ) : Decidable (shorts a) := by unfold shorts;infer_instance
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem short3 : shorts 3 := by decide
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem short5 : shorts 5 := by decide
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem short7 : shorts 7 := by decide
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem short9 : shorts 9 := by decide
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem short11 : shorts 11 := by decide
theorem smallEnd (a r : ℕ) (ha : 3≤a) (odd : a%2=1) (hr : 2≤r)
    (low : r<100*(a+1)) (dig : denom r a 2≡denom (r+1) a 2 [MOD a^(2*(r+1))]) : False := by
  obtain ⟨d,e⟩:=twoDigits a r (by omega) hr dig
  have B:=lowWeight a r ha low d e
  have h4 : 4≤r := by
    have V:=Int.le_of_dvd (by positivity : 0<2*(r:ℤ)+1) d
    have A : (3:ℤ)≤a:=by exact_mod_cast ha
    nlinarith only [V,pow_le_pow_left₀ (by norm_num : (0:ℤ)≤3) A 2]
  have C : shorts a := by
    rcases (show a=3 ∨ a=5 ∨ a=7 ∨ a=9 ∨ a=11 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact short3
    · exact short5
    · exact short7
    · exact short9
    · exact short11
  have F:=C ⟨r,low⟩ (Int.emod_eq_zero_of_dvd d) (Int.emod_eq_zero_of_dvd e)
  rw [short_eq,short_eq] at F
  have Q : (a^2)^5∣a^(2*(r+1)) := by rw [←pow_mul];apply pow_dvd_pow;omega
  exact F ((trunc r a 2 5 (by omega)).symm.trans ((dig.of_dvd Q).trans (trunc (r+1) a 2 5 (by omega))))
end GPSquaredPeak
end
section
open GPCubicExact GPWeightedCutoff OMA.S_arxiv_2604_14639
namespace GPSquaredPeak
theorem noSquareLowPair (a m r : ℕ) (low : LowPair 2 a m r) : x m 2 a r≠x m 2 a (r+1) := by
  intro tie
  obtain ⟨_,ha,odd,hm,_,ar,_,win,_,_,dg,_⟩:=low
  by_cases sm:r<100*(a+1)
  · exact smallEnd a r ha (Nat.odd_iff.mp odd) (by omega) sm dg
  let A:ℝ:=(a:ℝ)+1;let n:ℝ:=(r:ℝ)+1;let U:ℝ:=(m:ℝ)+1-r
  let u:ℤ:=(a:ℤ)*m-(2*a+1)*r
  let t:ℝ:=(a:ℝ)*((m:ℝ)-r)/n;let kap:ℝ:=(a:ℝ)*U/r
  let Y:ℝ:=(1/kap)^2
  let S:=rev m a r
  let lam:ℝ:=4*(a:ℝ)/A^2
  let RN:ℝ:=(num m a (r+1):ℝ)/(A^2*(num m a r:ℝ))
  let RD:ℝ:=(denom (r+1) a 2:ℝ)/(A^2*(denom r a 2:ℝ))
  have a3 : (3:ℝ)≤a:=by exact_mod_cast ha
  have AA : (4:ℝ)≤A:=by dsimp [A];linarith
  have ap : 0<(a:ℝ):=by linarith
  have A0:0<A:=by linarith
  have hr : 399≤r := by omega
  have RP : 0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have BN : 400≤n := by dsimp [n];exact_mod_cast (show 400≤r+1 by omega)
  have NM : 100*A≤n:=by dsimp [A,n];exact_mod_cast (show 100*(a+1)≤r+1 by omega)
  have eqU : (u:ℝ)=(a:ℝ)*m-(2*a+1)*r := by dsimp [u];push_cast;ring
  obtain ⟨UR,uL⟩:=region m a r ha hm win (by omega)
  obtain ⟨cID,kID⟩:=centerAlgebra m a r (u:ℝ) ap RP eqU
  change t/A=1-(1-(u:ℝ)/A)/n at cID
  change kap=A+((a:ℝ)+u)/r at kID
  obtain ⟨tp,kl,tk,gg,cmax,Ymax⟩:=geometry r U a A u t kap (by exact_mod_cast (show 1≤r by omega)) UR a3 rfl (by dsimp [t,U,n];ring) rfl (by rw [eqU];exact uL)
  have KP:0<kap:=ap.trans_le kl
  have U0:0<U:=RP.trans_le UR
  have ra : ratio m a r=1/kap := by change (r:ℝ)/((a:ℝ)*U)=1/((a:ℝ)*U/r);field_simp <;> ring
  have Y0:0≤Y:=by dsimp [Y];positivity
  have hrm:r < m := by
    have H : (r:ℝ)≤(m:ℝ)+1-r:=UR
    exact_mod_cast (show (r:ℝ) < m by linarith [show (399:ℝ)≤r by exact_mod_cast hr])
  obtain ⟨S1,e0,eU⟩:=trueEnclosure m a r (by omega) (by omega) hrm.le UR (by rw [ra];linarith [Ymax])
  rw [ra] at e0 eU
  have id:=numerator_ratio_id m a r (by omega) hrm
  change RN=1/A^2+(t/A)^2/S at id
  have dpos (k:ℕ) : 0<(denom k a 2:ℝ) := by
    have H:=Finset.single_le_sum (f:=fun i=>(k.choose i*a^i)^2) (fun i _=>Nat.zero_le _) (by simp : 0∈Finset.range (k+1))
    have Z: 1 ≤ denom k a 2:=by simpa [denom] using H
    exact_mod_cast (show 0 < denom k a 2 by omega)
  have rd : RN=RD := by
    have M:=actualTie m a r (by omega) tie
    change RN*(A^2*(denom r a 2:ℝ)/(denom (r+1) a 2:ℝ))=1 at M
    dsimp [RD];field_simp [A0.ne',(dpos r).ne',(dpos (r+1)).ne'] at M ⊢
    linarith
  have DB:=denomDeficit a r (by omega)
  change 0≤n*(1-RD) ∧ n*(1-RD)≤1/2+2/(lam*n) at DB
  have DA:300≤lam*n:=by
    dsimp [lam]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos A0 2)).mpr
    have B:=mul_le_mul_of_nonneg_left NM (show 0≤4*(a:ℝ) by positivity)
    dsimp [A] at B ⊢
    nlinarith only [B,mul_nonneg (sub_nonneg.mpr a3) (show 0≤100*((a:ℝ)+1) by positivity)]
  have ds : n*(1-RN)<3/5 := by
    rw [rd];have V:=div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<300) DA
    linarith [DB.2]
  have RN1 : RN≤1 := by rw [rd];exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (show 0<n by linarith)).mp DB.1)
  have ua : (u:ℝ)<A := by
    by_contra! h
    have c0 : 1-(u:ℝ)/A≤0 := sub_nonpos.mpr ((one_le_div A0).mpr h)
    have tu : 1≤t/A := by rw [cID];linarith [div_nonpos_of_nonpos_of_nonneg c0 (show 0≤n by linarith)]
    have ka : A<kap := by rw [kID];linarith [div_pos (show 0<(a:ℝ)+u by linarith) RP]
    have V : (1/kap)^2<1/A^2 := by rw [div_pow,one_pow];exact one_div_lt_one_div_of_lt (pow_pos A0 2) (pow_lt_pow_left₀ ka A0.le (by decide))
    have y1 : 0≤1-(1/kap)^2 := by linarith [Ymax]
    have ss : 1/S≥1-(1/kap)^2 := by linarith [e0]
    have zz : 1≤(t/A)^2 := by nlinarith only [sq_nonneg (t/A-1),tu]
    have P:=mul_le_mul zz ss y1 (by positivity)
    have id2 : RN=1/A^2+(t/A)^2*(1/S) := by rw [id];ring
    nlinarith only [id2,P,V,RN1]
  have dig: (a:ℤ)^2∣2*(r:ℤ)+1 := (twoDigits a r (by omega) (by omega) dg).1
  have uaZ : u < (a:ℤ)+1 := by
    change (u:ℝ) < (a:ℝ)+1 at ua
    exact_mod_cast ua
  have hu:=offsetAtMostHalf a m r u ((a:ℤ)+1) ha rfl rfl dig uaZ
  have hul : 2*(u:ℝ)≤A := by dsimp [A];exact_mod_cast hu
  have cl : 1/2≤1-(u:ℝ)/A := by
    have V : (u:ℝ)/A≤1/2:=(div_le_iff₀ A0).mpr (by linarith)
    linarith
  have E:=geomError n r Y rfl BN Y0 Ymax
  exact (not_lt_of_ge (le_of_lt (numBudget n A _ t kap S _ RN BN AA cl cmax KP tp tk cID gg e0 eU E id))) ds
end GPSquaredPeak
end
end GlasbyPasemanSextic

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.H4 := by
  intro p a m r h _ low
  rcases h with hp|hp
  · subst p
    exact GlasbyPasemanSextic.GPSquaredPeak.noSquareLowPair a m r low
  · subst p
    exact GlasbyPasemanSextic.Spacing.noSexticLowTie a m r low
