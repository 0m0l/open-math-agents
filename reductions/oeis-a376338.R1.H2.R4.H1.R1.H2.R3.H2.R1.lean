import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3

/-! A376338, exponent four. Credit: @HelpfulEngineer.
Source: https://oeis.org/A376338. We refine the square test of PR #301116 (original batch #275553)
by splitting the cubic cofactor, lifting modulo 49 and bounding the gap via an integer eliminant.
The remaining exclusion H4 is open.
-/
namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1

def H1 : Prop :=
  (∀ p x b c : ℕ, 1 ≤ x → p%7 = 1 →
    2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x) →
    x*b^2 = x*c^2 + 2*(p^4+1) → p%49 = 8) ∧
  (∀ p x b c : ℕ, 6144 ∣ p+1 → p < x → x < 3*p → 8*x < (x-p)^2 →
    2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x) →
    x*b^2 = x*c^2 + 2*(p^4+1) →
    ∃ A B D : ℕ, p*(p-1)^2+(p-2) = A*B*D ∧ 8*A < 3*p ∧
      p < 17*A^4 ∧ p < 17*B^4 ∧ p < 17*D^4 ∧
      64*A < p^2 ∧ 64*B < p^2 ∧ 64*D < p^2 ∧
      ∃ i j k : ℕ, p+1 = 1024*(i*j*k) ∧ x = 8*(A*i)+1 ∧
        b = (8*(B*j)+1)+(8*(D*k)+1) ∧
        p^7 ≤ 17*(128*i*j)^4*(2*x+b-c-2)^6 ∧
        ∀ l m : ℕ, l.Prime → p+1 = 1024*(l*m) →
          (x-p)^6 ≤ 17*(128*m)^4*26^6*p^5 ∧
          (x-p)^5 ≤ 81*(128*m)^6*26^5*p^4)

def H2 : Prop :=
  ∀ p x : ℤ, 1000000000000 < p → p < x → 8*x < (x-p)^2 →
    x ∣ p^4+1 → x-1 ∣ p^3*(p-1)-2 → x^2 < ((x-p)^2-8*x)^3 ∧
    x^3 < 256*((x-p)^2-8*x)^4

def H3 : Prop :=
  ∀ p x b c : ℤ, 1000000000000 < p → p < x → 0 ≤ b → 0 ≤ c →
    2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x) →
    x*b^2 = x*c^2 + 2*(p^4+1) →
    p^3 < 10000*(2*p-x)^4 ∧ p < 9000000*(2*x-3*p)^2 ∧
    (7*p ≤ 5*x → x < 3*p → ∀ n q : ℤ, 1 ≤ q → 8*q ≤ n → n ≤ 20*q →
      (q = 1 ∨ ¬ q ∣ n^4*p^2) → 100000000000*q^4 < p →
      p < 90000*(q*(q*(2*x+b-c-2)-n*p))^2)

theorem oddQuotient {p x g t : ℤ} (hg : g=x-p) (hp : Odd p) (hge : Even g)
    (he : 2*(x-1)*t=p^4-p^3-2) :
    ∃ h : ℤ, (g^4-3*g^3+3*g^2-g-2)=(x-1)*h ∧ Odd h := by
  let a := 1-p
  let h := g^3+g^2*a+g*a^2+a^3-3*(g^2+g*a+a^2)+3*(g+a)-1
  refine ⟨h+2*t, ?_, ?_⟩
  · unfold h a
    rw [hg]
    linear_combination -he
  · obtain ⟨b,hb⟩ := hp
    have ha : Even a := by exact ⟨-b,by unfold a; omega⟩
    unfold h
    simp [Int.odd_iff, Int.add_emod, Int.sub_emod, Int.mul_emod, pow_succ,
      Int.even_iff.mp ha, Int.even_iff.mp hge]

theorem rationalGap {p x : ℤ} (hx : 1<x) (hp : Odd p) (hxodd : Odd x)
    (hm : x ∣ p^4+1) (hf : 2*(x-1) ∣ p^4-p^3-2)
    (a b : ℤ) (hab : Odd b ∨ Odd a) :
    let g := x-p
    let d := b*g^2-a*x
    ∃ k j : ℤ, k*x=d^2+b^2 ∧ (Odd j ∨ j%4=2) ∧ ((4*a^2-6*a*b+6*b^2)*d + (3*k-3*a^2-2*a*b-12*b^2)*b*g + (2*a-6*b)*k+2*a^3)=(x-1)*j ∧
      x-1 ≤ |((4*a^2-6*a*b+6*b^2)*d + (3*k-3*a^2-2*a*b-12*b^2)*b*g + (2*a-6*b)*k+2*a^3)| := by
  let g := x-p
  let d := b*g^2-a*x
  have hge : Even g := hxodd.sub_odd hp
  obtain ⟨t,ht⟩ := hf
  obtain ⟨h,hp',ho⟩ := oddQuotient rfl hp hge ht.symm
  obtain ⟨l,hl⟩ := hm
  have hv : x ∣ d^2+b^2 := by
    refine ⟨(b*x-2*b*p-a)*(d+b*p^2)+b^2*l,?_⟩
    unfold d g
    linear_combination b^2*hl
  obtain ⟨k,hk⟩ := hv
  have hk' : k*x=d^2+b^2 := by rw [hk,mul_comm]
  let u := -k-a*(d+b*g^2-a)
  have hd : d=b*g^2-a*x := rfl
  have h1 : k-((b*g^2-a)^2+b^2)=(x-1)*u := by
    unfold u
    linear_combination hk' + (d+b*g^2-a)*hd
  let j := (3*b*g+2*a-6*b)*u-(4*a^2-6*a*b+6*b^2)*a+
    (3*b*g+2*a+3*b)*b^2*h
  have hj : Odd j ∨ j%4=2 := by
    by_cases hb : Odd b
    · left
      have he : Even (3*b*g+2*a-6*b) := by
        exact ((hge.mul_left _).add (even_two.mul_right _)).sub (Even.mul_right (by decide : Even (6:ℤ)) _)
      have he' : Even (4*a^2-6*a*b+6*b^2) := by
        exact (((show Even (4:ℤ) by decide).mul_right _).sub
          (((show Even (6:ℤ) by decide).mul_right _).mul_right _)).add
            ((show Even (6:ℤ) by decide).mul_right _)
      have ho' : Odd (3*b*g+2*a+3*b) :=
        ((hge.mul_left _).add (even_two.mul_right _)).add_odd ((show Odd (3:ℤ) by decide).mul hb)
      exact ((he.mul_right _).sub (he'.mul_right _)).add_odd ((ho'.mul hb.pow).mul ho)
    · right
      have ha := hab.resolve_left hb
      have hb : Even b := (Int.even_or_odd b).resolve_right hb
      have hdodd : Odd d := (hb.mul_right _).sub_odd (ha.mul hxodd)
      have hko : Odd k := by
        have hko' : Odd (k*x) := by
          rw [hk']
          exact hdodd.pow.add_even (by rw [sq]; exact hb.mul_right _)
        exact (Int.odd_mul.mp hko').1
      have hu : Odd u := by
        have ht : Even (d+b*g^2-a) := (hdodd.add_even (hb.mul_right _)).sub_odd ha
        exact hko.neg.sub_even (ht.mul_left _)
      obtain ⟨r,hr⟩ := hb
      obtain ⟨s,hs⟩ := ha
      obtain ⟨v,hv⟩ := hge
      obtain ⟨w,hw⟩ := hu
      unfold j
      rw [hw,hr,hs,hv]
      have he : 4 ∣ (3*(r+r)*(v+v)+2*(2*s+1)-6*(r+r))*(2*w+1)-
          (4*(2*s+1)^2-6*(2*s+1)*(r+r)+6*(r+r)^2)*(2*s+1)+
          (3*(r+r)*(v+v)+2*(2*s+1)+3*(r+r))*(r+r)^2*h-2 := by
        ring_nf
        repeat' first | apply dvd_add | apply dvd_sub | apply dvd_neg.mpr | apply dvd_mul_of_dvd_right | norm_num
      omega
  have hZ : ((4*a^2-6*a*b+6*b^2)*d + (3*k-3*a^2-2*a*b-12*b^2)*b*g + (2*a-6*b)*k+2*a^3)=(x-1)*j := by
    unfold j
    linear_combination (3*b*g+2*a-6*b)*h1+(4*a^2-6*a*b+6*b^2)*hd+(3*b*g+2*a+3*b)*b^2*hp'
  refine ⟨k,j,hk',hj,hZ,?_⟩
  change x-1 ≤ |((4*a^2-6*a*b+6*b^2)*d + (3*k-3*a^2-2*a*b-12*b^2)*b*g + (2*a-6*b)*k+2*a^3)|
  rw [hZ,abs_mul,abs_of_pos (show 0<x-1 by omega)]
  have h1' : 1 ≤ |j| := by have ht := abs_pos.mpr (show j ≠ 0 by rcases hj with ⟨r,hr⟩ | hr <;> omega); omega
  nlinarith


def H4 : Prop :=
  ∀ p : ℕ, p.Prime → p%8 = 7 →
    ¬ (6144 ∣ p+1 ∧ (p % 5 = 2 ∨ p % 5 = 4) ∧ (p%7 = 1 → p%49 = 8) ∧
    ∃ x b c : ℕ, x.Prime ∧ p < x ∧ x < 3*p ∧ 8*x < (x-p)^2 ∧
    (∃ A B D : ℕ, p*(p-1)^2+(p-2) = A*B*D ∧ 8*A < 3*p ∧
      p < 17*A^4 ∧ p < 17*B^4 ∧ p < 17*D^4 ∧
      64*A < p^2 ∧ 64*B < p^2 ∧ 64*D < p^2 ∧
      ∃ i j k : ℕ, p+1 = 1024*(i*j*k) ∧ x = 8*(A*i)+1 ∧
        b = (8*(B*j)+1)+(8*(D*k)+1) ∧
        p^7 ≤ 17*(128*i*j)^4*(2*x+b-c-2)^6 ∧
        ∀ l m : ℕ, l.Prime → p+1 = 1024*(l*m) →
          (x-p)^6 ≤ 17*(128*m)^4*26^6*p^5 ∧
          (x-p)^5 ≤ 81*(128*m)^6*26^5*p^4) ∧
      x ∣ p^4+1 ∧ x-1 ∣ p^3*(p-1)-2 ∧
      (∀ a b : ℤ, Odd b ∨ Odd a →
    let g := (x:ℤ)-p
    let d := b*g^2-a*x
    ∃ k j : ℤ, k*x=d^2+b^2 ∧ (Odd j ∨ j%4=2) ∧ ((4*a^2-6*a*b+6*b^2)*d + (3*k-3*a^2-2*a*b-12*b^2)*b*g + (2*a-6*b)*k+2*a^3)=((x:ℤ)-1)*j ∧
      (x:ℤ)-1 ≤ |((4*a^2-6*a*b+6*b^2)*d + (3*k-3*a^2-2*a*b-12*b^2)*b*g + (2*a-6*b)*k+2*a^3)|) ∧
      (1000000000000 < p → (x:ℤ)^2 < (((x:ℤ)-p)^2-8*x)^3 ∧
        (x:ℤ)^3 < 256*(((x:ℤ)-p)^2-8*x)^4 ∧
        (p:ℤ)^3 < 10000*(2*(p:ℤ)-x)^4 ∧ (p:ℤ) < 9000000*(2*(x:ℤ)-3*p)^2 ∧
        (7*(p:ℤ) ≤ 5*(x:ℤ) → ∀ n q : ℤ, 1 ≤ q → 8*q ≤ n → n ≤ 20*q →
          (q = 1 ∨ ¬ q ∣ n^4*(p:ℤ)^2) → 100000000000*q^4 < (p:ℤ) →
          (p:ℤ) < 90000*(q*(q*(2*(x:ℤ)+b-c-2)-n*p))^2)) ∧
      2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x) ∧
      x*b^2 = x*c^2 + 2*(p^4+1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.H2 := by
  rintro lift gap pair rest p hp h8 ⟨hd,h5,x,b,c,hx,px,x3,hg,dx,df,e,f⟩
  apply rest p hp h8
  refine ⟨hd,h5,fun h => lift.1 p x b c (by omega) h e f,
    x,b,c,hx,px,x3,hg,lift.2 p x b c hd px x3 hg e f,dx,df,?_,?_,e,f⟩
  · have hxodd : Odd (x:ℤ) := by
      have h := hx.eq_two_or_odd.resolve_left (by omega)
      rw [Int.odd_iff]; omega
    have hpodd : Odd (p:ℤ) := by rw [Int.odd_iff]; omega
    have hdx : (x:ℤ) ∣ (p:ℤ)^4+1 := by exact_mod_cast dx
    zify [show 1 ≤ x by omega] at e
    apply rationalGap (by omega) hpodd hxodd hdx
    have heven : Even ((p:ℤ)^3+3+2*x-2*x*b) := by
      have h : Odd ((p:ℤ)^3) := hpodd.pow
      obtain ⟨u,hu⟩ := h
      exact ⟨u+2+x-x*b,by linarith⟩
    obtain ⟨t,ht⟩ := heven
    exact ⟨t,by linear_combination e + ((x:ℤ)-1)*ht⟩
  intro big
  have hpow : 2 ≤ p^3*(p-1) := by
    have h : 1 ≤ p^3 := Nat.one_le_pow 3 p (by omega)
    exact le_trans (show 2 ≤ 1*2 by decide) (Nat.mul_le_mul h (by omega))
  zify [show 1 ≤ x by omega, show 1 ≤ p by omega, px.le, hpow] at big px hg dx df
  obtain ⟨a,d⟩ := gap p x big px hg dx df
  zify [show 1 ≤ x by omega] at e
  obtain ⟨i,j,k⟩ := pair p x b c big px (by positivity) (by positivity) e (by exact_mod_cast f)
  exact ⟨a,d,i,j,fun l => k l (by exact_mod_cast x3)⟩

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1
