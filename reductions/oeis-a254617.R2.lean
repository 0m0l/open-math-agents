import OMAStatements.S_oeis_a254617
import Mathlib

/-!
Complete squares and replace the two pentagonal indices by their sum and difference.
The difference is uniquely determined by the signed square root of the residual
and a congruence modulo 3. Thus each coefficient is counted by an explicit test
on only O(m) pairs, with no search over a third coordinate. The first hypothesis
is a finite initial range located by exact integer convolution.
-/

namespace OMA.R_oeis_a254617_R2

open OMA.S_oeis_a254617

private theorem half_tri (x : ℕ) :
    2*((x*(x+1)/2:ℕ):ℤ)=(x:ℤ)*((x:ℤ)+1) := by
  have hev : Even (x*(x+1)) := by
    rw [Nat.even_mul,Nat.even_iff,Nat.even_iff]
    omega
  have h := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  exact_mod_cast h

private theorem half_plus (y : ℕ) :
    2*((y*(3*y+1)/2:ℕ):ℤ)=(y:ℤ)*(3*(y:ℤ)+1) := by
  have hev : Even (y*(3*y+1)) := by
    rw [Nat.even_mul,Nat.even_iff,Nat.even_iff]
    omega
  have h := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  exact_mod_cast h

private theorem half_minus (z : ℕ) :
    2*((z*(3*z-1)/2:ℕ):ℤ)=(z:ℤ)*(3*(z:ℤ)-1) := by
  by_cases hz : z=0
  · simp [hz]
  have hev : Even (z*(3*z-1)) := by
    rw [Nat.even_mul,Nat.even_iff,Nat.even_iff]
    omega
  have h := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  have hzcast : ((3*z-1:ℕ):ℤ)=3*(z:ℤ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  rw [←hzcast]
  exact_mod_cast h

private theorem quad_identity (x y z : ℕ) :
    3*(2*(x:ℤ)+1)^2+18*((y:ℤ)+(z:ℤ))^2+2*(3*((y:ℤ)-(z:ℤ))+1)^2 =
      24*((x*(x+1)/2:ℕ):ℤ)+24*((y*(3*y+1)/2:ℕ):ℤ)+24*((z*(3*z-1)/2:ℕ):ℤ)+5 := by
  have hx := half_tri x
  have hy := half_plus y
  have hz := half_minus z
  linear_combination -12*hx-12*hy-12*hz

private theorem plus_ge (y : ℕ) : y ≤ y*(3*y+1)/2 := by
  by_cases hy : y=0
  · simp [hy]
  have h : 2*y ≤ y*(3*y+1) := by
    have he : 2 ≤ 3*y+1 := by omega
    simpa [mul_comm] using Nat.mul_le_mul_left y he
  omega

private theorem minus_ge (z : ℕ) : z ≤ z*(3*z-1)/2 := by
  by_cases hz : z=0
  · simp [hz]
  have h : 2*z ≤ z*(3*z-1) := by
    have he : 2 ≤ 3*z-1 := by omega
    simpa [mul_comm] using Nat.mul_le_mul_left z he
  omega

private theorem quad_unique (d e : ℤ) (h : (3*d+1)^2=(3*e+1)^2) : d=e := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> omega


private theorem quad_of_rep {m x y z : ℕ}
    (h : x*(x+1)/2+y*(3*y+1)/2+z*(3*z-1)/2=m) :
    3*(2*(x:ℤ)+1)^2+18*((y:ℤ)+(z:ℤ))^2+2*(3*((y:ℤ)-(z:ℤ))+1)^2=24*(m:ℤ)+5 := by
  have hq := quad_identity x y z
  have he : ((x*(x+1)/2:ℕ):ℤ)+((y*(3*y+1)/2:ℕ):ℤ)+((z*(3*z-1)/2:ℕ):ℤ)=(m:ℤ) := by exact_mod_cast h
  linarith

private theorem quad_count (m : ℕ) :
    r m = {p : ℕ×ℕ | p.1 ≤ m ∧ p.2 ≤ m ∧ ∃ d : ℤ,
      -(p.2:ℤ) ≤ d ∧ d ≤ (p.2:ℤ) ∧ ((p.2:ℤ)+d)%2=0 ∧
      3*(2*(p.1:ℤ)+1)^2+18*(p.2:ℤ)^2+2*(3*d+1)^2=24*(m:ℤ)+5}.ncard := by
  classical
  let A := ((Finset.range (m+1) ×ˢ Finset.range (m+1) ×ˢ Finset.range (m+1)).filter
    (fun p => p.1*(p.1+1)/2+p.2.1*(3*p.2.1+1)/2+p.2.2*(3*p.2.2-1)/2=m))
  let P := ((Finset.range (m+1) ×ˢ Finset.range (m+1)).filter
    (fun p : ℕ×ℕ => ∃ d : ℤ, -(p.2:ℤ) ≤ d ∧ d ≤ (p.2:ℤ) ∧ ((p.2:ℤ)+d)%2=0 ∧
      3*(2*(p.1:ℤ)+1)^2+18*(p.2:ℤ)^2+2*(3*d+1)^2=24*(m:ℤ)+5))
  have heq : (P : Set (ℕ×ℕ)) = {p | p.1 ≤ m ∧ p.2 ≤ m ∧ ∃ d : ℤ,
      -(p.2:ℤ) ≤ d ∧ d ≤ (p.2:ℤ) ∧ ((p.2:ℤ)+d)%2=0 ∧
      3*(2*(p.1:ℤ)+1)^2+18*(p.2:ℤ)^2+2*(3*d+1)^2=24*(m:ℤ)+5} := by
    ext p
    simp [P,Finset.mem_product,Finset.mem_range,and_assoc]
  rw [←heq,Set.ncard_coe_finset]
  change A.card=P.card
  apply Finset.card_bij (fun p _ => (p.1,p.2.1+p.2.2))
  · rintro ⟨x,y,z⟩ h
    simp only [A,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
    obtain ⟨⟨hx,hy,hz⟩,he⟩ := h
    have hpy := plus_ge y
    have hpz := minus_ge z
    have hsum : y+z < m+1 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx,Finset.mem_range.mpr hsum⟩,?_⟩
    refine ⟨(y:ℤ)-(z:ℤ),by push_cast; omega,by push_cast; omega,by push_cast; omega,?_⟩
    push_cast
    exact quad_of_rep he
  · rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' hv
    simp only [A,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h h'
    obtain ⟨_,he⟩ := h
    obtain ⟨_,he'⟩ := h'
    have hx : x=x' := congrArg Prod.fst hv
    have hsum : y+z=y'+z' := congrArg Prod.snd hv
    have hsumz : (y:ℤ)+(z:ℤ)=(y':ℤ)+(z':ℤ) := by exact_mod_cast hsum
    have hq := quad_of_rep he
    have hq' := quad_of_rep he'
    rw [hx,hsumz] at hq
    have hd : (3*((y:ℤ)-(z:ℤ))+1)^2 = (3*((y':ℤ)-(z':ℤ))+1)^2 := by linarith
    have hdiff := quad_unique _ _ hd
    have hy : y=y' := by omega
    have hz : z=z' := by omega
    simp [hx,hy,hz]
  · rintro ⟨x,t⟩ h
    simp only [P,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
    obtain ⟨⟨hx,ht⟩,d,hd1,hd2,hpar,hquad⟩ := h
    let Y : ℤ := ((t:ℤ)+d)/2
    let Z : ℤ := ((t:ℤ)-d)/2
    have hY : 2*Y=(t:ℤ)+d := by dsimp [Y]; omega
    have hZ : 2*Z=(t:ℤ)-d := by dsimp [Z]; omega
    have hY0 : 0 ≤ Y := by omega
    have hZ0 : 0 ≤ Z := by omega
    let y := Y.toNat
    let z := Z.toNat
    have hy : (y:ℤ)=Y := Int.toNat_of_nonneg hY0
    have hz : (z:ℤ)=Z := Int.toNat_of_nonneg hZ0
    have hsum : y+z=t := by
      have hs : (y:ℤ)+(z:ℤ)=(t:ℤ) := by omega
      exact_mod_cast hs
    have hq := quad_identity x y z
    have hsumz : (y:ℤ)+(z:ℤ)=(t:ℤ) := by exact_mod_cast hsum
    have hdiff : (y:ℤ)-(z:ℤ)=d := by omega
    rw [hsumz,hdiff] at hq
    have he : x*(x+1)/2+y*(3*y+1)/2+z*(3*z-1)/2=m := by
      have hh : ((x*(x+1)/2:ℕ):ℤ)+((y*(3*y+1)/2:ℕ):ℤ)+((z*(3*z-1)/2:ℕ):ℤ)=(m:ℤ) := by linarith
      exact_mod_cast hh
    refine ⟨(x,y,z),?_,?_⟩
    · simp only [A,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact ⟨⟨hx,by omega,by omega⟩,he⟩
    · simp only [hsum]


private theorem square_test (m x t : ℕ) :
  (∃ d : ℤ, -(t:ℤ) ≤ d ∧ d ≤ (t:ℤ) ∧ ((t:ℤ)+d)%2=0 ∧
    3*(2*(x:ℤ)+1)^2+18*(t:ℤ)^2+2*(3*d+1)^2=24*(m:ℤ)+5) ↔
  (let b := 3*(2*x+1)^2+18*t^2
   let k := 24*m+5-b
   let h := Nat.sqrt (k/2)
   let w : ℤ := if h%3=1 then (h:ℤ) else -(h:ℤ)
   let d := (w-1)/3
   b ≤ 24*m+5 ∧ k%2=0 ∧ h*h=k/2 ∧ w=3*d+1 ∧ -(t:ℤ) ≤ d ∧ d≤t ∧ ((t:ℤ)+d)%2=0) := by
  let b := 3*(2*x+1)^2+18*t^2
  let k := 24*m+5-b
  let h := Nat.sqrt (k/2)
  let w : ℤ := if h%3=1 then (h:ℤ) else -(h:ℤ)
  let D := (w-1)/3
  change _ ↔ b ≤ 24*m+5 ∧ k%2=0 ∧ h*h=k/2 ∧ w=3*D+1 ∧ -(t:ℤ) ≤ D ∧ D≤t ∧ ((t:ℤ)+D)%2=0
  have hb : (b:ℤ)=3*(2*(x:ℤ)+1)^2+18*(t:ℤ)^2 := by dsimp [b]
  constructor
  · rintro ⟨d,hd1,hd2,hd3,hq⟩
    let a := 3*d+1
    let s := a.natAbs
    have ha : a=(s:ℤ) ∨ a=-(s:ℤ) := by
      dsimp [s]
      rcases le_total 0 a with hn | hn
      · left; omega
      · right; omega
    have hs : (s:ℤ)^2=a^2 := by rcases ha with ha | ha <;> rw [ha] <;> ring
    have he : b+2*(s*s)=24*m+5 := by
      have hez : (b:ℤ)+2*((s:ℤ)*(s:ℤ))=24*(m:ℤ)+5 := by
        rw [hb]
        dsimp [a] at hs
        nlinarith
      exact_mod_cast hez
    have hb' : b≤24*m+5 := by omega
    have hk : k=2*(s*s) := by dsimp [k]; omega
    have hh : h=s := by dsimp [h]; rw [hk]; simp [Nat.sqrt_eq]
    have hw : w=a := by
      dsimp [w]
      rw [hh]
      rcases ha with ha | ha
      · have hhmod : s%3=1 := by dsimp [a] at ha; omega
        simp [hhmod,ha]
      · have hhmod : s%3≠1 := by dsimp [a] at ha; omega
        simp [hhmod,ha]
    have hD : D=d := by dsimp [D]; rw [hw]; dsimp [a]; omega
    refine ⟨hb',by omega,by rw [hh]; omega,?_,?_,?_,?_⟩
    · rw [hw,hD]
    · simpa [hD] using hd1
    · simpa [hD] using hd2
    · simpa [hD] using hd3
  · rintro ⟨hb',hk,hh,hw,hD1,hD2,hD3⟩
    refine ⟨D,hD1,hD2,hD3,?_⟩
    have he : b+2*(h*h)=24*m+5 := by dsimp [k] at hk hh; omega
    have hez : (b:ℤ)+2*((h:ℤ)*(h:ℤ))=24*(m:ℤ)+5 := by exact_mod_cast he
    have hw2 : w^2=(h:ℤ)^2 := by dsimp [w]; split <;> ring
    rw [hw] at hw2
    rw [hb] at hez
    nlinarith

private theorem tight_bounds (m x t : ℕ) (hm : 0 < m) (d : ℤ)
    (hq : 3*(2*(x:ℤ)+1)^2+18*(t:ℤ)^2+2*(3*d+1)^2=24*(m:ℤ)+5) :
    x≤Nat.sqrt (2*m) ∧ t≤Nat.sqrt (2*m) := by
  have hx : 12*((x:ℤ)^2)≤24*(m:ℤ)+5 := by
    nlinarith [sq_nonneg (t:ℤ),sq_nonneg (3*d+1),show (0:ℤ)≤x by positivity]
  have ht : 18*((t:ℤ)^2)≤24*(m:ℤ)+5 := by
    nlinarith [sq_nonneg (2*(x:ℤ)+1),sq_nonneg (3*d+1)]
  have hx' : x^2≤2*m := by
    have hh : (x:ℤ)^2≤2*(m:ℤ) := by omega
    exact_mod_cast hh
  have ht' : t^2≤2*m := by
    have hh : (t:ℤ)^2≤2*(m:ℤ) := by omega
    exact_mod_cast hh
  exact ⟨Nat.le_sqrt'.mpr hx',Nat.le_sqrt'.mpr ht'⟩

private theorem explicit_count (m : ℕ) (hm : 0 < m) :
    r m = {p : ℕ×ℕ | p.1≤Nat.sqrt (2*m) ∧ p.2≤Nat.sqrt (2*m) ∧
      let b := 3*(2*p.1+1)^2+18*p.2^2
      let k := 24*m+5-b
      let h := Nat.sqrt (k/2)
      let w : ℤ := if h%3=1 then (h:ℤ) else -(h:ℤ)
      let d := (w-1)/3
      b ≤ 24*m+5 ∧ k%2=0 ∧ h*h=k/2 ∧ w=3*d+1 ∧
      -(p.2:ℤ) ≤ d ∧ d≤p.2 ∧ ((p.2:ℤ)+d)%2=0}.ncard := by
  rw [quad_count]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq]
  rw [←square_test]
  have hroot : Nat.sqrt (2*m) ≤ m := by
    have hlt : Nat.sqrt (2*m) < m+1 := Nat.sqrt_lt.mpr (by nlinarith)
    omega
  constructor
  · rintro ⟨_,_,d,h1,h2,h3,hq⟩
    obtain ⟨hx,ht⟩ := tight_bounds m p.1 p.2 hm d hq
    exact ⟨hx,ht,d,h1,h2,h3,hq⟩
  · rintro ⟨hx,ht,h⟩
    exact ⟨hx.trans hroot,ht.trans hroot,h⟩

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 2056 → ∃ m : ℕ, 0 < m ∧ r m = n

def H2 : Prop := ∀ n : ℕ, 2056 < n → ∃ m : ℕ, 0 < m ∧
    {p : ℕ×ℕ | p.1≤Nat.sqrt (2*m) ∧ p.2≤Nat.sqrt (2*m) ∧
      let b := 3*(2*p.1+1)^2+18*p.2^2
      let k := 24*m+5-b
      let h := Nat.sqrt (k/2)
      let w : ℤ := if h%3=1 then (h:ℤ) else -(h:ℤ)
      let d := (w-1)/3
      b ≤ 24*m+5 ∧ k%2=0 ∧ h*h=k/2 ∧ w=3*d+1 ∧
      -(p.2:ℤ) ≤ d ∧ d≤p.2 ∧ ((p.2:ℤ)+d)%2=0}.ncard = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254617.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2056
  · exact h1 n hn h
  · obtain ⟨m,hm,he⟩ := h2 n (by omega)
    exact ⟨m,hm,(explicit_count m hm).trans he⟩

end OMA.R_oeis_a254617_R2
