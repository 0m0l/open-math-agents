import OMAReductions.R_mse_2161989_R2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Lattice.Nat

namespace OMA.R_mse_2161989_R2_H1_R1
open OMA.S_mse_2161989

/-- A positive Pell solution above the fundamental one has second component
at least that of the square of the fundamental unit. -/
theorem next_gap {d x y z w : ℤ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : y < w) (ex : x^2-d*y^2=1) (ez : z^2-d*w^2=1)
    (least : ∀ u v : ℤ, 0 < u → 0 < v → u^2-d*v^2=1 → y ≤ v) :
    2*x*y ≤ w := by
  let u := x*z-d*y*w
  let v := x*w-y*z
  have sq : (x*w)^2-(y*z)^2=w^2-y^2 := by linear_combination w^2*ex-y^2*ez
  have sw : (y*z)^2 < (x*w)^2 := by nlinarith [mul_pos (sub_pos.mpr hw) (show 0<w+y by omega)]
  have hv : 0<v := sub_pos.mpr ((sq_lt_sq₀ (by positivity) (mul_nonneg hx.le (by omega))).mp sw)
  have rel : u*w=z*v+y := by dsimp [u,v]; linear_combination y*ez
  have hu : 0<u := by
    apply (pos_of_mul_pos_left (b := w) (_) (by omega))
    rw [rel]
    positivity
  have pq : u^2-d*v^2=1 := by
    dsimp [u,v]
    calc
      _ = (x^2-d*y^2)*(z^2-d*w^2) := by ring
      _ = 1 := by rw [ex,ez]; norm_num
  have yv := least u v hu hv pq
  have xu : x ≤ u := by
    apply (sq_le_sq₀ hx.le hu.le).mp
    have yy := (sq_le_sq₀ hy.le hv.le).mpr yv
    nlinarith [mul_le_mul_of_nonneg_left yy hd.le]
  have combine : x*v+y*u=w := by dsimp [u,v]; linear_combination w*ex
  nlinarith [mul_le_mul_of_nonneg_left yv hx.le,mul_le_mul_of_nonneg_left xu hy.le]

private theorem min_eq (d y : ℕ) (hy : 0<y) (sq : IsSquare (d*y^2+1))
    (least : ∀ t : ℕ, 0 < t → IsSquare (d*t^2+1) → y ≤ t) : f d = y := by
  have mem : y ∈ {b : ℕ | 0<b ∧ IsSquare (d*b^2+1)} := ⟨hy,sq⟩
  have z := Nat.sInf_mem (s := {b : ℕ | 0<b ∧ IsSquare (d*b^2+1)}) ⟨y,mem⟩
  exact le_antisymm (Nat.sInf_le mem) (least _ z.1 z.2)

theorem doubling {d x y : ℕ} (hd : 0<d) (hx : 0<x) (hy : 0<y) (odd : Odd y)
    (eq : x^2=d*y^2+1)
    (least : ∀ t : ℕ, 0 < t → IsSquare (d*t^2+1) → y ≤ t) :
    ∀ t : ℕ, 0 < t → IsSquare ((4*d)*t^2+1) → x*y ≤ t := by
  intro t ht hs
  obtain ⟨z,zz⟩ := hs
  have z2 : z^2=d*(2*t)^2+1 := by nlinarith
  have zpos : 0<z := by nlinarith
  have ym := least (2*t) (by omega) ⟨z,by nlinarith⟩
  obtain ⟨h,oh⟩ := odd
  have step : (y:ℤ)<(2*t:ℕ) := by exact_mod_cast (by omega : y<2*t)
  have ee : (x:ℤ)^2-(d:ℤ)*y^2=1 := by
    have h : (x:ℤ)^2=(d:ℤ)*y^2+1 := by exact_mod_cast eq
    linarith
  have tot : (z:ℤ)^2-(d:ℤ)*((2*t:ℕ):ℤ)^2=1 := by
    have e : (z:ℤ)^2=(d:ℤ)*((2*t:ℕ):ℤ)^2+1 := by exact_mod_cast z2
    linarith
  have hgap := next_gap (d:=(d:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ)) (z:=(z:ℤ)) (w:=((2*t:ℕ):ℤ))
    (by exact_mod_cast hd) (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast zpos) step ee tot
    (by
      intro u v hu hv e
      lift u to ℕ using (by omega : 0≤u)
      lift v to ℕ using (by omega : 0≤v)
      apply Int.ofNat_le.mpr
      apply least _ (by omega)
      refine ⟨u,?_⟩
      zify
      nlinarith)
  exact_mod_cast (by push_cast at hgap; linarith : (x:ℤ)*y ≤ t)

theorem exponential_pell (e : ℕ) : ∃ x y : ℕ, Odd x ∧ Odd y ∧ 0<x ∧ 0<y ∧
    x^2=(8*4^e)*y^2+1 ∧ f (8*4^e) = y ∧ 2^(2^e) ≤ 2*y ∧
    ∀ t : ℕ, 0 < t → IsSquare ((8*4^e)*t^2+1) → y ≤ t := by
  induction e with
  | zero =>
    have least : ∀ t : ℕ, 0 < t → IsSquare (8*t^2+1) → 1 ≤ t := fun _ h _ => h
    exact ⟨3,1,by decide,by decide,by decide,by decide,by decide,
      min_eq 8 1 (by decide) ⟨3,by decide⟩ least,by decide,least⟩
  | succ e ih =>
    obtain ⟨x,y,ox,oy,xpos,ypos,eq,_,lower,least⟩ := ih
    let d := 8*4^e
    have dp : 0<d := by dsimp [d]; positivity
    have eq' : x^2=d*y^2+1 := eq
    have dstep : 8*4^(e+1)=4*d := by dsimp [d]; rw [pow_succ]; ring
    rw [dstep]
    let X := x*x+d*y*y
    let Y := x*y
    have ym : ∀ t : ℕ, 0 < t → IsSquare (4*d*t^2+1) → Y ≤ t := doubling dp xpos ypos oy eq' least
    have xx : X^2=4*d*Y^2+1 := by
      dsimp [X,Y]
      zify at eq' ⊢
      linear_combination ((x:ℤ)^2-(d:ℤ)*y^2+1)*eq'
    have x2 : 2*y≤x := by
      apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      have d4 : 4≤d := by
        dsimp [d]
        have hp : 0<(4:ℕ)^e := by positivity
        omega
      nlinarith [Nat.mul_le_mul_right (y^2) d4]
    have lo : 2^(2^(e+1)) ≤ 2*Y := by
      rw [pow_succ (2:ℕ) e, pow_mul]
      have sq := Nat.pow_le_pow_left lower 2
      dsimp [Y]
      nlinarith [Nat.mul_le_mul_right y x2]
    have ox' : Odd X := (ox.mul ox).add_even (by
      dsimp [d]; exact (Even.mul_right (Even.mul_right (Even.mul_right (by decide : Even (8:ℕ)) _) _) _))
    have xp : 0<X := by dsimp [X]; positivity
    have yp : 0<Y := by dsimp [Y]; positivity
    exact ⟨X,Y,ox',ox.mul oy,xp,yp,xx,min_eq _ _ yp ⟨X,by nlinarith⟩ ym,lo,ym⟩

end OMA.R_mse_2161989_R2_H1_R1

namespace OMA.R_mse_2161989_R2_H1_R1
open OMA.S_mse_2161989

theorem find_band (s : ℕ) (hs : 8 < s) : ∃ e : ℕ, 8*4^e < s ∧ s≤32*4^e := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases b : s≤32
    · exact ⟨0,by simpa using hs,by simpa using b⟩
    let t := (s+3)/4
    obtain ⟨e,lo,hi⟩ := ih t (by dsimp [t]; omega) (by dsimp [t]; omega)
    refine ⟨e+1,?_,?_⟩ <;> rw [pow_succ] <;> dsimp [t] at lo hi <;> omega

theorem band_nonsquare (e : ℕ) : ¬IsSquare (8*4^e : ℕ) := by
  induction e with
  | zero =>
    rintro ⟨n,hn⟩
    norm_num at hn
    have : n≤2 ∨ 3≤n := by omega
    rcases this with h|h <;> nlinarith [Nat.mul_self_le_mul_self h]
  | succ e ih =>
    rintro ⟨n,hn⟩
    rw [pow_succ] at hn
    rcases Nat.even_or_odd n with ⟨u,hu⟩|⟨u,hu⟩
    · apply ih
      refine ⟨u,?_⟩
      rw [hu] at hn
      nlinarith
    · rw [hu] at hn
      have := congrArg (·%2) hn
      simp [Nat.mul_mod,Nat.add_mod] at this

theorem benchmark (s : ℕ) (hs : 8 < s) : ∃ e : ℕ, 8*4^e < s ∧ s≤32*4^e ∧
    ¬IsSquare (8*4^e : ℕ) ∧ 2^(2^e)≤2*f (8*4^e) := by
  obtain ⟨e,lo,hi⟩ := find_band s hs
  obtain ⟨_,y,_,_,_,_,_,hy,low,_⟩ := exponential_pell e
  exact ⟨e,lo,hi,band_nonsquare e,by simpa [hy] using low⟩

theorem exponential_margin (z : ℕ) (hz : 8≤z) : 24*z≤2^z := by
  induction z, hz using Nat.le_induction with
  | base => decide
  | succ z hz ih => rw [pow_succ]; omega

theorem extreme_cofactor {s b e m : ℕ} (hi : s≤32*4^e) (hb : 226153980≤b)
    (bf : b^2≤4*(s+1)*m^4) (hard : 2^(2^e)<2*b) : 1 < m := by
  by_contra! sm
  have powm := Nat.pow_le_pow_left sm 4
  change m^4≤1 at powm
  have bs : b^2≤4*(s+1) := by
    have := Nat.mul_le_mul_left (4*(s+1)) powm
    exact bf.trans (by simpa only [Nat.mul_one] using this)
  have ep : 3≤e := by
    by_contra! he
    have p := Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) (show e≤2 by omega)
    norm_num at p
    nlinarith
  have z8 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ep
  have twofour : (4:ℕ)^e=(2^e)^2 := by rw [←pow_mul, Nat.mul_comm e 2, pow_mul]; norm_num
  rw [twofour] at hi
  have zpos : 0<(2:ℕ)^e := by positivity
  have bound : b≤12*(2^e) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    nlinarith
  have mag := exponential_margin (2^e) (by exact_mod_cast z8)
  omega

end OMA.R_mse_2161989_R2_H1_R1

namespace OMA.R_mse_2161989_R2_H1_R1
open OMA.S_mse_2161989

private theorem prime_power_between {q a b n : ℕ} (hq : q.Prime)
    (sep : ¬(q∣a ∧ q∣b)) (ha : 0<a) (hb : 0<b)
    (dvd : q^n ∣ a*b) : q^n≤a ∨ q^n≤b := by
  by_cases qa : q∣a
  · have cop := (hq.coprime_iff_not_dvd.mpr (fun h => sep ⟨qa,h⟩)).pow_left n
    exact Or.inl (Nat.le_of_dvd ha (cop.dvd_of_dvd_mul_right dvd))
  · have cop := (hq.coprime_iff_not_dvd.mpr qa).pow_left n
    exact Or.inr (Nat.le_of_dvd hb (cop.dvd_of_dvd_mul_left dvd))

theorem prime_power_divisor {q k d b x : ℕ} (hq : q.Prime) (hd : 0<d)
    (hb : 0<b) (eq : x^2 = d*b^2+1) (div : q^(k+1)∣b) :
    (q^(k+1))^2 ≤ 2*(x+1) := by
  obtain ⟨m,hm⟩ := div
  have xpos : 1<x := by
    have h : 0<d*b^2 := by positivity
    nlinarith
  by_cases two : q=2
  · subst q
    have hodd : x%2=1 := by
      by_contra! hn
      have evenx : x=2*(x/2) := by omega
      rw [evenx,hm,pow_succ (2:ℕ) k] at eq
      have ee : 4*((x/2)^2) = 4*(d*(2^k)^2*m^2)+1 := by nlinarith
      omega
    let u := x/2
    have ux : x=2*u+1 := by dsimp [u]; omega
    have upos : 0<u := by omega
    have ell : u*(u+1)=(2^k)^2*(d*m^2) := by
      rw [hm,ux,pow_succ (2:ℕ) k] at eq
      nlinarith
    have sep : ¬(2∣u ∧ 2∣u+1) := by omega
    have dvd : 2^(k*2) ∣ u*(u+1) := by rw [ell,pow_mul]; exact dvd_mul_right _ _
    have bb := prime_power_between Nat.prime_two sep upos (by omega : 0<u+1) dvd
    rw [pow_mul] at bb
    rw [pow_succ (2:ℕ) k,ux]
    rcases bb with b1|b2 <;> nlinarith
  · let a := x-1
    have ax : x=a+1 := by dsimp [a]; omega
    have apos : 0<a := by omega
    have rel : a*(a+2)=(q^(k+1))^2*(d*m^2) := by
      rw [ax,hm] at eq
      nlinarith
    have sep : ¬(q∣a ∧ q∣a+2) := by
      intro ⟨dv1,dv2⟩
      have d2 : q∣2 := (Nat.dvd_add_iff_right dv1).mpr dv2
      rcases (Nat.dvd_prime Nat.prime_two).mp d2 with e|e
      · exact hq.ne_one e
      · exact two e
    have dvd : q^((k+1)*2)∣a*(a+2) := by rw [rel,pow_mul]; exact dvd_mul_right _ _
    have bb := prime_power_between hq sep apos (by omega : 0<a+2) dvd
    rw [pow_mul] at bb
    omega

theorem cofactor_bound {q k d m x : ℕ} (hq : q.Prime) (hd : 0<d)
    (hm : 0 < m) (eq : x^2 = d*(q^(k+1)*m)^2+1) :
    (q^(k+1)*m)^2 ≤ 4*(d+1)*m^4 := by
  let Q := q^(k+1)
  have qp : 0<Q := pow_pos hq.pos _
  have bound : Q^2 ≤ 2*(x+1) :=
    prime_power_divisor hq hd (mul_pos qp hm) eq (dvd_mul_right _ _)
  have q2 : 2≤Q := by
    dsimp [Q]; rw [pow_succ]
    have hh := Nat.mul_le_mul (show 1≤q^k from pow_pos hq.pos _) hq.two_le
    omega
  have lo : Q^2-2 ≤ 2*x := by omega
  have sqlo := Nat.pow_le_pow_left lo 2
  have q4 := Nat.pow_le_pow_left q2 2
  have adjust : Q^2-2+2=Q^2 := by omega
  have e : x^2=d*(Q*m)^2+1 := eq
  have right : Q^2≤4*(d*m^2+1) := by
    apply Nat.le_of_mul_le_mul_right (a := Q^2)
    · nlinarith only [sqlo,congrArg (·^2) adjust,e,adjust]
    · positivity
  change (Q*m)^2 ≤ _
  have mult := Nat.mul_le_mul_right (m^2) right
  have onesq : 1 ≤ m^2 := pow_pos hm _
  nlinarith [Nat.mul_le_mul_right (m^2) onesq]

end OMA.R_mse_2161989_R2_H1_R1

namespace OMA.R_mse_2161989_R2_H1_R1
open OMA.S_mse_2161989

private theorem solution_mem {s : ℕ} (hs : 0<f s) :
    ∃ x : ℕ, x^2=s*(f s)^2+1 := by
  let S := {b : ℕ | 0<b ∧ IsSquare (s*b^2+1)}
  have ne : S.Nonempty := by
    by_contra! h
    have he : S=∅ := h
    change 0 < sInf S at hs
    rw [he,Nat.sInf_empty] at hs
    omega
  obtain ⟨x,hx⟩ := (Nat.sInf_mem (s:=S) ne).2
  change s*(f s)^2+1=x*x at hx
  exact ⟨x,by simpa only [pow_two] using hx.symm⟩

private theorem quadratic_margin (z : ℕ) (hz : 32≤z) : 528*z^2≤2^z := by
  induction z,hz using Nat.le_induction with
  | base => decide +kernel
  | succ z hz ih =>
    rw [pow_succ (2:ℕ) z]
    have zz : (z+1)^2≤2*z^2 := by nlinarith
    omega

/-- In every surviving dyadic band, a cofactor bounded by 2^h forces
the explicit finite search bound 32(4h+32)^2 on the radicand. -/
theorem cofactor_cutoff {s e m h : ℕ} (hi : s≤32*4^e) (size : m≤2^h)
    (thin : 2^(2*2^e)<16*(s+1)*m^4) : s≤32*(4*h+32)^2 := by
  by_contra! big
  let z := 2^e
  have identity : (4:ℕ)^e=z^2 := by
    dsimp [z]
    rw [←pow_mul, Nat.mul_comm e 2, pow_mul]
    norm_num
  rw [identity] at hi
  have zbig : 4*h+32<z := by
    by_contra! le
    have sq := Nat.pow_le_pow_left le 2
    omega
  have zm : 16*(s+1)≤2^z := by
    have margin := quadratic_margin z (by omega)
    nlinarith
  have mm : m^4≤2^z := by
    have m4 := Nat.pow_le_pow_left size 4
    rw [←pow_mul] at m4
    exact m4.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have prod := Nat.mul_le_mul zm mm
  change 2^(2*z)<_ at thin
  rw [two_mul,pow_add] at thin
  omega

/-- The actual parent threshold on f(s) excludes every cofactor up to
512, irrespective of the prime or its exponent. -/
theorem large_cofactor {s e b m : ℕ} (hi : s≤32*4^e) (large : 226153980≤b)
    (cf : b^2≤4*(s+1)*m^4) (thin : 2^(2*2^e)<16*(s+1)*m^4) : 512 < m := by
  by_contra! sm
  have cutoff := cofactor_cutoff (h:=9) hi sm thin
  norm_num at cutoff
  have m4 := Nat.pow_le_pow_left sm 4
  have cap := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right cutoff 1)) m4
  have bound := cf.trans cap
  norm_num at bound
  nlinarith

/-- The remaining even-numerator branch, where the adjacent factors on either
side of the square root are coprime odd numbers at distance two. -/
def H1 : Prop := ∀ s e u : ℕ, 61 < s → ¬s.Prime → ¬IsSquare s →
    226153980≤f s → s≤2*(f s)^2+4 →
    8*4^e < s → s≤32*4^e → 2^(2^e)<2*f s →
    s*(f s)^2=(2*u+1)*(2*u+3) →
    (∀ q k m : ℕ, q.Prime → f s=q^(k+1)*m →
      512 < m ∧ 2^(2*2^e)<16*(s+1)*m^4 ∧
      ∀ h : ℕ, m≤2^h → s≤32*(4*h+32)^2) →
    ∃ n < s, ¬IsSquare n ∧ f s≤f n

/-- The remaining odd-numerator branch, with consecutive factors after
removing the factor of four from the product. -/
def H2 : Prop := ∀ s e u : ℕ, 61 < s → ¬s.Prime → ¬IsSquare s →
    226153980≤f s → s≤2*(f s)^2+4 →
    8*4^e < s → s≤32*4^e → 2^(2^e)<2*f s →
    s*(f s)^2=4*u*(u+1) →
    (∀ q k m : ℕ, q.Prime → f s=q^(k+1)*m →
      512 < m ∧ 2^(2*2^e)<16*(s+1)*m^4 ∧
      ∀ h : ℕ, m≤2^h → s≤32*(4*h+32)^2) →
    ∃ n < s, ¬IsSquare n ∧ f s≤f n

theorem main : H1 → H2 → OMA.R_mse_2161989_R2.H1 := by
  intro evenNumerator oddNumerator s hs comp ns large upper
  obtain ⟨e,lo,hi,notSq,lb⟩ := benchmark s (by omega)
  by_cases easy : f s ≤ f (8*4^e)
  · exact ⟨_,lo,notSq,easy⟩
  have hard : 2^(2^e) < 2*f s := by omega
  obtain ⟨x,eq⟩ := solution_mem (s:=s) (by omega)
  have cop : ∀ q k m : ℕ, q.Prime → f s=q^(k+1)*m →
      512 < m ∧ 2^(2*2^e)<16*(s+1)*m^4 ∧
      ∀ h : ℕ, m≤2^h → s≤32*(4*h+32)^2 := by
    intro q k m hq factor
    have mp : 0 < m := by by_contra! z; simp [show m=0 by omega] at factor; omega
    have low := cofactor_bound hq (d:=s) (k:=k) (by omega) mp (factor ▸ eq)
    rw [←factor] at low
    have thin : 2^(2*2^e)<16*(s+1)*m^4 := by
      have sq := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).2 hard
      rw [Nat.mul_comm 2 (2^e),pow_mul]
      nlinarith
    exact ⟨large_cofactor hi large low thin,thin,fun _ bound => cofactor_cutoff hi bound thin⟩
  rcases Nat.even_or_odd x with ⟨v,hv⟩|⟨u,hu⟩
  · have xp : 1<x := by
      have ps : 0 < s*(f s)^2 := mul_pos (by omega) (pow_pos (by omega) _)
      nlinarith
    have vv : v=(v-1)+1 := by omega
    apply evenNumerator s e (v-1) hs comp ns large upper lo hi hard _ cop
    nlinarith only [eq,hv,congrArg (fun z : ℕ => (z+z)^2) vv,congrArg (·^2) hv]
  · apply oddNumerator s e u hs comp ns large upper lo hi hard _ cop
    rw [hu] at eq
    nlinarith

end OMA.R_mse_2161989_R2_H1_R1
