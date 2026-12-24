import OMAReductions.R_oeis_a373867_R1_H3_R1
import Mathlib

/-! A373867 for an even dyadic smaller base and an even nondyadic larger base.
Credit: @ordinarybob. Removing the exact common power of two leaves a primitive
sum of two squares whose larger leg is a power of two. Gaussian factorization
excludes every odd exponent. The fourth-power obstruction and the elementary
case x=2 exclude square exponents outside the stated exceptions. -/
/-! Square obstructions for dyadic bases in A373867. -/
namespace OMA.DyadicMixed
private theorem not_consecutive_squares (v w : ℕ) (hv : 0 < v) : v^2+1 ≠ w^2 := by
  intro eq
  by_cases small : w ≤ v
  · have h := Nat.pow_le_pow_left small 2
    omega
  · have h := Nat.pow_le_pow_left (by omega : v+1 ≤ w) 2
    nlinarith

theorem pure_two_fourth (d v z : ℕ) (hd : 0 < d) (hv : Odd v) :
    z^2 ≠ 2^(2*d)+v^4 := by
  intro eq
  let w := v^2
  have hwo : Odd w := hv.pow
  have hw : 0 < w := hwo.pos
  have powerpos : 0 < (2:ℕ)^(2*d) := by positivity
  have square : z^2 = 2^(2*d)+w^2 := by simpa [w,← pow_mul] using eq
  have hz : w < z := by
    by_contra! small
    have h := Nat.pow_le_pow_left small 2
    omega
  let L := z-w
  let H := z+w
  have zl : z = L+w := by dsimp [L]; omega
  have prod : L*H = 2^(2*d) := by dsimp [H]; nlinarith [zl]
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show L ∣ 2^(2*d) from ⟨H,prod.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show H ∣ 2^(2*d) from ⟨L,by rw [←prod,mul_comm]⟩)
  have ij : i+j = 2*d := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
    change (2:ℕ)^(i+j) = 2^(2*d)
    rw [pow_add,←hi,←hj,prod]
  have gap : (2:ℕ)^j = 2^i+2*w := by rw [←hi,←hj]; dsimp [H]; omega
  have lt : i < j := by
    by_contra! back
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) back
    omega
  have i1 : i=1 := by
    by_cases zero : i=0
    · subst i
      have h := dvd_pow_self 2 (by omega : j≠0)
      simp at gap
      omega
    · by_contra bad
      have div4 (e : ℕ) (hh : 2 ≤ e) : 4 ∣ (2:ℕ)^e := by
        obtain ⟨k,rfl⟩ : ∃ k, e=2+k := ⟨e-2,by omega⟩
        exact ⟨2^k,by rw [pow_add]; norm_num⟩
      have hi4 := div4 i (by omega)
      have hj4 := div4 j (by omega)
      have oddw := Nat.odd_iff.mp hwo
      omega
  have je : j=2*(d-1)+1 := by omega
  rw [i1,je,pow_succ] at gap
  have wp : v^2+1 = (2^(d-1))^2 := by
    rw [←pow_mul,mul_comm (d-1) 2]
    dsimp [w] at gap
    omega
  exact not_consecutive_squares v _ hv.pos wp

private theorem gap_bound (k : ℕ) : (2*(k+7))^2 < 2*(2:ℕ)^(k+7)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+7=k+7+1 by omega,show (2:ℕ)^(k+7+1)=2^(k+7)*2 from pow_succ _ _]
    have h : (2*(k+7+1))^2 ≤ 2*(2*(k+7))^2 := by ring_nf; omega
    omega

theorem two_square (y z : ℕ) (hy : 2 < y) (even : Even y) (other : y ≠ 6) :
    z^2 ≠ 2^y+y^2 := by
  obtain ⟨k,hk⟩ := even
  have ey : y=2*k := by omega
  intro eq
  by_cases large : 7 ≤ k
  · have powEq : (2:ℕ)^y = (2^k)^2 := by rw [ey,←pow_mul,mul_comm]
    have gap := gap_bound (k-7)
    rw [show k-7+7=k by omega,←ey] at gap
    rw [powEq] at eq
    by_cases low : z ≤ 2^k
    · have := Nat.pow_le_pow_left low 2
      have : 0 < y^2 := by positivity
      omega
    · have := Nat.pow_le_pow_left (by omega : 2^k+1 ≤ z) 2
      nlinarith
  · have : k ≤ 6 := by omega
    have eliminate (a b : ℕ) (ha : a^2 < b) (hb : b < (a+1)^2) : z^2 ≠ b := by
      intro eq'
      by_cases hz : z ≤ a
      · have := Nat.pow_le_pow_left hz 2; omega
      · have := Nat.pow_le_pow_left (by omega : a+1 ≤ z) 2; omega
    interval_cases k <;> subst y <;> first | omega | exact eliminate 5 _ (by decide) (by decide) eq | exact eliminate 17 _ (by decide) (by decide) eq | exact eliminate 33 _ (by decide) (by decide) eq | exact eliminate 65 _ (by decide) (by decide) eq
end OMA.DyadicMixed

namespace OMA.DyadicMixed
private theorem exp_growth (a j : ℕ) (ha : 0 < a) : a+j ≤ a*2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc]
    omega

theorem exp_order {a t u x y : ℕ} (ha : 0 < a) (hu : 1 < u) (ex : x=2^a)
    (ey : y=2^t*u) (xy : x < y) : t*x < a*y := by
  by_cases ta : t ≤ a
  · exact (Nat.mul_le_mul_right x ta).trans_lt (Nat.mul_lt_mul_of_pos_left xy ha)
  · let j := t-a
    have eq : t=a+j := by dsimp [j]; omega
    have h1 := Nat.mul_le_mul_right (2^a) (exp_growth a j ha)
    rw [←eq] at h1
    have hj : a*2^j*2^a=a*2^t := by rw [eq,pow_add]; ring
    rw [hj,←ex] at h1
    apply h1.trans_lt
    rw [ey,←mul_assoc]
    simpa using (Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < a*2^t))

theorem normalize {a t u x y : ℕ} (ha : 0 < a) (hu : 1 < u) (ou : Odd u)
    (ex : x=2^a) (ey : y=2^t*u) (xy : x < y) :
    0 < a*y-t*x ∧ Odd (2^(a*y-t*x)+u^x) ∧
    x^y+y^x = 2^(t*x)*(2^(a*y-t*x)+u^x) := by
  have order := exp_order ha hu ex ey xy
  have diff : t*x+(a*y-t*x)=a*y := by omega
  have hodd := Nat.odd_iff.mp (ou.pow (n:=x))
  have hdvd : 2 ∣ (2:ℕ)^(a*y-t*x) := dvd_pow_self 2 (by omega)
  refine ⟨by omega,Nat.odd_iff.mpr (by omega),?_⟩
  have leq : x^y=2^(a*y) := by rw [ex,pow_mul]
  have req : y^x=2^(t*x)*u^x := by rw [ey,mul_pow,pow_mul]
  have expand : (2:ℕ)^(a*y)=2^(t*x)*2^(a*y-t*x) := (congrArg (fun e : ℕ => (2:ℕ)^e) diff.symm).trans (pow_add _ _ _)
  rw [leq,req,expand]; ring

theorem strip_power {z b A M : ℕ} (hb : 0 < b) (odd : Odd M)
    (he : z^b=2^A*M) : b ∣ A ∧ ∃ c : ℕ, c^b=M := by
  have hn : z ≠ 0 := by
    intro zero
    have h := odd.pos
    have pos : 0 < 2^A*M := by positivity
    rw [zero,zero_pow (by omega)] at he; omega
  have hodd : ¬ 2 ∣ M := by have h := Nat.odd_iff.mp odd; omega
  have hf := congrArg (fun n : ℕ => n.factorization 2) he
  rw [Nat.factorization_pow, Nat.factorization_mul (by positivity) odd.pos.ne',
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hodd, add_zero] at hf
  change b*z.factorization 2=A at hf
  obtain ⟨c,hc⟩ := Nat.ordProj_dvd z 2
  rw [hc,mul_pow,←pow_mul,mul_comm (z.factorization 2) b,hf] at he
  exact ⟨⟨z.factorization 2,hf.symm⟩,c,Nat.eq_of_mul_eq_mul_left (by positivity) he⟩

theorem no_square {a t u x y z : ℕ} (ha : 0 < a) (ht : 0 < t) (hu : 1 < u)
    (ou : Odd u) (ex : x=2^a) (ey : y=2^t*u) (xy : x < y)
    (he : ¬ (x=2 ∧ y=6)) : z^2 ≠ x^y+y^x := by
  have evenY : 2 ∣ y := by rw [ey]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 ht.ne') _
  by_cases a1 : a=1
  · subst a
    have x2 : x=2 := by simpa using ex
    subst x
    exact two_square y z xy (even_iff_two_dvd.mpr evenY) (by rintro rfl; exact he ⟨rfl,rfl⟩)
  · obtain ⟨hd,odd,norm⟩ := normalize ha hu ou ex ey xy
    intro hz
    rw [norm] at hz
    obtain ⟨_,c,hc⟩ := strip_power (by decide : 0 < 2) odd hz
    have eX : 2 ∣ x := by rw [ex]; exact dvd_pow_self 2 ha.ne'
    have eb := dvd_mul_of_dvd_right evenY a
    have ea := dvd_mul_of_dvd_right eX t
    have four : 4 ∣ x := by
      rw [ex,show a=2+(a-2) by omega,pow_add]
      exact ⟨2^(a-2),by norm_num⟩
    obtain ⟨s,hs⟩ := four
    let d := (a*y-t*x)/2
    have ed : a*y-t*x=2*d := by dsimp [d]; omega
    have hdx : 0 < d := by omega
    have p4 : u^x=(u^s)^4 := by rw [hs,←pow_mul,mul_comm]
    rw [ed,p4] at hc
    exact pure_two_fourth d (u^s) c hdx ou.pow hc

theorem prime_residual {a t u x y z b : ℕ} (ha : 0 < a) (ht : 0 < t) (hu : 1 < u)
    (ou : Odd u) (ex : x=2^a) (ey : y=2^t*u) (xy : x < y)
    (he : ¬ (x=2 ∧ y=6)) (hb : 2 ≤ b) (hz : z^b=x^y+y^x) :
    ∃ p w : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ t ∧ w^p=2^(a*y-t*x)+u^x := by
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have eq : (z^k)^p=x^y+y^x := by rw [←pow_mul,mul_comm,←hk,hz]
  have p2 : p ≠ 2 := by rintro rfl; exact no_square ha ht hu ou ex ey xy he eq
  obtain ⟨_,odd,norm⟩ := normalize ha hu ou ex ey xy
  rw [norm] at eq
  obtain ⟨divide,w,hw⟩ := strip_power hp.pos odd eq
  have pt : p ∣ t := by
    rcases hp.dvd_mul.mp divide with good|bad
    · exact good
    · rw [ex] at bad
      have h := hp.dvd_of_dvd_pow bad
      have h' := (Nat.dvd_prime Nat.prime_two).mp h
      rcases h' with one|two
      · exact (hp.ne_one one).elim
      · exact (p2 two).elim
  exact ⟨p,w,hp,p2,pt,hw⟩
end OMA.DyadicMixed

namespace OMA.DyadicMixed
theorem large_base_dominates (x y : ℕ) (hx : 3 ≤ x) (xy : x ≤ y) : y^x ≤ x^y := by
  have hxr : (3:ℝ) ≤ x := by exact_mod_cast hx
  have xyr : (x:ℝ) ≤ y := by exact_mod_cast xy
  have xp : 0 < (x:ℝ) := by linarith
  have yp : 0 < (y:ℝ) := xp.trans_le xyr
  have h := Real.log_div_self_antitoneOn (Real.exp_one_lt_three.le.trans hxr)
    (Real.exp_one_lt_three.le.trans (hxr.trans xyr)) xyr
  change Real.log y / y ≤ Real.log x / x at h
  have lhs := (div_le_div_iff₀ yp xp).mp h
  have hlog : Real.log ((y:ℝ)^x) ≤ Real.log ((x:ℝ)^y) := by
    rw [Real.log_pow,Real.log_pow]
    simpa [mul_comm] using lhs
  have hreal := (Real.log_le_log_iff (pow_pos yp x) (pow_pos xp y)).mp hlog
  exact_mod_cast hreal

theorem two_dominates (y : ℕ) (hy : 4 ≤ y) : y^2 ≤ 2^y := by
  have base := large_base_dominates 4 y (by decide) hy
  have powEq : (4:ℕ)^y=((2:ℕ)^y)^2 := by rw [←pow_mul,mul_comm y 2,pow_mul]; norm_num
  have lhs : y^4=(y^2)^2 := by ring
  rw [lhs,powEq] at base
  by_contra! bad
  have contrad := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
  omega
end OMA.DyadicMixed

/-! Gaussian integer factorization for a primitive norm with dyadic imaginary part. -/
namespace OMA.DyadicGaussian
open Zsqrtd

theorem fourth_unit (u : GaussianIntˣ) : (u : GaussianInt)^4=1 := by
  let v : GaussianInt := u
  have n : v.norm=1 := (Zsqrtd.norm_eq_one_iff' (by decide) v).mpr u.isUnit
  have sq : v.re^2+v.im^2=1 := by simpa [Zsqrtd.norm,sq] using n
  have loci (a b : ℤ) (h : a^2+b^2=1) : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra! lo
      nlinarith [sq_nonneg (a+2),sq_nonneg b, mul_nonneg (by omega : 0 ≤ -a-2) (by omega : 0 ≤ -a)]
    · by_contra! hi
      nlinarith [sq_nonneg (a-2),sq_nonneg b,mul_nonneg (by omega : 0 ≤ a-2) (by omega : 0 ≤ a)]
  obtain ⟨r0,r1⟩ := loci _ _ sq
  obtain ⟨i0,i1⟩ := loci v.im v.re (by simpa [add_comm] using sq)
  change v^4=1
  interval_cases hr : v.re <;> interval_cases hi : v.im <;>
    norm_num [hr,hi] at sq <;> ext <;> norm_num [pow_succ,hr,hi]

theorem root_unit (u : GaussianIntˣ) {p : ℕ} (op : Odd p) :
    ∃ v : GaussianInt, v^p=(u : GaussianInt) := by
  obtain ⟨j,hj⟩ := op
  let k := j*j+j
  have hp : p*p=4*k+1 := by rw [hj]; dsimp [k]; ring
  refine ⟨(u : GaussianInt)^p,?_⟩
  rw [←pow_mul,hp,pow_succ,pow_mul,fourth_unit]
  simp

theorem norm_pow_gauss (s : GaussianInt) (p : ℕ) : (s^p).norm=s.norm^p :=
  map_pow Zsqrtd.normMonoidHom s p

theorem coprime_conjugates {r d : ℕ} (orr : Odd r) (hd : 0 < d) :
    let g : GaussianInt := ⟨r,2^d⟩
    IsCoprime g (star g) := by
  let g : GaussianInt := ⟨r,2^d⟩
  change IsCoprime g (star g)
  have rOdd : Odd (r : ℤ) := by exact_mod_cast orr
  have ev : Even ((2:ℤ)^d) := (by decide : Even (2:ℤ)).pow_of_ne_zero hd.ne'
  have nOdd : Odd g.norm := by
    change Odd ((r:ℤ)*r-(-1)*(2:ℤ)^d*2^d)
    have h := ((rOdd.mul rOdd).add_even (ev.mul_right ((2:ℤ)^d)))
    simpa using h
  obtain ⟨k,hk⟩ := nOdd
  have cop : IsCoprime (g.norm : GaussianInt) (2 : GaussianInt) := by
    refine ⟨1,-(k : GaussianInt),?_⟩
    rw [hk]; push_cast; ring
  have cp : IsCoprime (g.norm : GaussianInt) (2^(d+1) : GaussianInt) := cop.pow_right
  apply IsRelPrime.isCoprime
  intro z hz hzb
  apply cp.isUnit_of_dvd'
  · rw [Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_of_dvd_left hz _
  · let Ineg : GaussianInt := ⟨0,-1⟩
    have eq : (g-star g)*Ineg = (2:GaussianInt)^(d+1) := by
      have cast : (2:GaussianInt)^(d+1)=(((2:ℤ)^(d+1):ℤ):GaussianInt) := by norm_cast
      rw [cast]; apply Zsqrtd.ext
      · change ((g-star g)*Ineg).re=(2:ℤ)^(d+1)
        simp [g,Ineg,pow_succ] <;> ring
      · change ((g-star g)*Ineg).im=0
        simp [g,Ineg]
    rw [←eq]
    exact dvd_mul_of_dvd_left (dvd_sub hz hzb) _

theorem gauss_root {r d w p : ℕ} (orr : Odd r) (hd : 0 < d) (op : Odd p)
    (he : w^p=r^2+(2^d)^2) :
    ∃ s : GaussianInt, s^p=(⟨r,2^d⟩ : GaussianInt) := by
  let g : GaussianInt := ⟨r,2^d⟩
  have n : g.norm=(w:ℤ)^p := by
    have z : (w:ℤ)^p=(r:ℤ)^2+((2:ℤ)^d)^2 := by exact_mod_cast he
    simpa [g,Zsqrtd.norm,sq] using z.symm
  have prod : g*star g=(w:GaussianInt)^p := by
    rw [←Zsqrtd.norm_eq_mul_conj,n]; push_cast; rfl
  obtain ⟨v,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' (coprime_conjugates (d:=d) orr hd) prod
  obtain ⟨b,hb⟩ := root_unit u op
  exact ⟨v*b,by rw [mul_pow,hb]; exact hu⟩

theorem odd_im_quotient (s : GaussianInt) (hn : Odd s.norm) (j : ℕ) :
    ∃ t : ℤ, Odd t ∧ (s^(2*j+1)).im=s.im*t := by
  induction j with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ j ih =>
    obtain ⟨q,oq,hq⟩ := ih
    let V := s^(2*j+1)
    let C := s.re*s.re-s.im*s.im
    have oc : Odd C := by
      obtain ⟨k,hk⟩ := hn
      refine ⟨k-s.im*s.im,?_⟩
      simp [Zsqrtd.norm] at hk
      dsimp [C]; linarith
    refine ⟨2*(V.re*s.re)+q*C,?_,?_⟩
    · exact (even_two_mul _).add_odd (oq.mul oc)
    · rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,Zsqrtd.im_mul,hq]
      dsimp [C,V]; simp only [sq,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
end OMA.DyadicGaussian

namespace OMA.DyadicGaussian
open Zsqrtd

theorem odd_factor_of_dyadic {a b d : ℕ} (ob : Odd b) (eq : 2^d=a*b) : b=1 := by
  have dvd : b ∣ (2:ℕ)^d := ⟨a,by rw [eq,mul_comm]⟩
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  by_cases h0 : j=0
  · simpa [h0] using hj
  · have div2 : 2 ∣ b := hj ▸ dvd_pow_self 2 h0
    have := Nat.odd_iff.mp ob
    omega

theorem dominated_odd_power {r d w p : ℕ} (orr : Odd r) (hd : 0 < d)
    (op : Odd p) (hp : 2 ≤ p) (small : r ≤ 2^d) : w^p ≠ r^2+(2^d)^2 := by
  intro he
  obtain ⟨s,hs⟩ := gauss_root orr hd op he
  let g : GaussianInt := ⟨r,2^d⟩
  have nz : s.norm^p=(w:ℤ)^p := by
    rw [←norm_pow_gauss,hs]
    have z : (w:ℤ)^p=(r:ℤ)^2+((2:ℤ)^d)^2 := by exact_mod_cast he
    simpa [Zsqrtd.norm,sq] using z.symm
  have nw : s.norm.natAbs=w := by
    apply Nat.pow_left_injective (by omega : p ≠ 0)
    simpa [Int.natAbs_pow] using congrArg Int.natAbs nz
  have ev : Even ((2:ℕ)^d) := (by decide : Even (2:ℕ)).pow_of_ne_zero hd.ne'
  have ow : Odd (w^p) := he ▸ (orr.pow.add_even (ev.pow_of_ne_zero (by decide)))
  have on : Odd s.norm := (Int.odd_pow' (by omega : p ≠ 0)).mp (by
    rw [nz]; exact_mod_cast ow)
  obtain ⟨j,hj⟩ := op
  obtain ⟨t,ot,fact⟩ := odd_im_quotient s on j
  rw [←hj,hs] at fact
  change (2:ℤ)^d=s.im*t at fact
  have facN : (2:ℕ)^d=s.im.natAbs*t.natAbs := by simpa [Int.natAbs_pow,Int.natAbs_mul] using congrArg Int.natAbs fact
  have lone := odd_factor_of_dyadic ot.natAbs facN
  rw [lone,mul_one] at facN
  have lower : (2^d)^2 ≤ w := by
    rw [←nw,GaussianInt.natAbs_norm_eq,facN,sq]
    omega
  have big : 2 < w := by
    have r2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ d)
    have r4 := Nat.pow_le_pow_left r2 2
    norm_num at r4; omega
  have rw2 := Nat.pow_le_pow_left small 2
  have strict : 2*((2:ℕ)^d)^2 < w^p := calc
    2*((2:ℕ)^d)^2 ≤ 2*w := Nat.mul_le_mul_left 2 lower
    _ < w*w := Nat.mul_lt_mul_of_pos_right big (by omega)
    _ = w^2 := by ring
    _ ≤ w^p := Nat.pow_le_pow_right (by omega : 0 < w) hp
  omega
end OMA.DyadicGaussian

namespace OMA.DyadicMixed

theorem full_dyadic {x y a : ℕ} (hx : 1 < x) (xy : x < y) (hy : y%2=0)
    (he : ¬ (x=2 ∧ y=6)) (ex : x=2^a) (ny : ¬ ∃ j : ℕ, y=2^j) :
    ∀ z b : ℕ, 2 ≤ b → z^b ≠ x^y+y^x := by
  have ha : 0 < a := by by_contra! h; simp [show a=0 by omega] at ex; omega
  let t := y.factorization 2
  let u := y / (2^t)
  have ey : y=2^t*u := (Nat.ordProj_mul_ordCompl_eq_self y 2).symm
  have ht : 0 < t := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have ou : Odd u := Nat.odd_iff.mpr (by
    have not2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega)
  have hu : 1 < u := by
    have up := ou.pos
    by_contra! lo
    apply ny; exact ⟨t,by simpa [show u=1 by omega] using ey⟩
  have order := exp_order ha hu ex ey xy
  have ex2 : 2 ∣ x := ex ▸ dvd_pow_self 2 ha.ne'
  have ey2 : 2 ∣ y := by omega
  have eB := dvd_mul_of_dvd_right ey2 a
  have eA := dvd_mul_of_dvd_right ex2 t
  let d := (a*y-t*x)/2
  have ed : a*y-t*x=2*d := by dsimp [d]; omega
  have hd : 0 < d := by omega
  let k := x/2
  have ek : x=2*k := by dsimp [k]; omega
  have oddSq : u^x=(u^k)^2 := by rw [ek,←pow_mul,mul_comm]
  have evenSq : (2:ℕ)^(a*y-t*x)=(2^d)^2 := by rw [ed,←pow_mul,mul_comm]
  have dom : y^x ≤ x^y := by
    by_cases two : x=2
    · rw [two]; exact two_dominates y (by omega)
    · exact large_base_dominates x y (by omega) xy.le
  have ypow : y^x=2^(t*x)*u^x := by rw [ey,mul_pow,pow_mul]
  have xpow : x^y=2^(t*x)*2^(a*y-t*x) := by
    calc x^y=2^(a*y) := by rw [ex,pow_mul]
         _ = 2^(t*x+(a*y-t*x)) := by congr 1; omega
         _ = _ := pow_add _ _ _
  rw [ypow,xpow] at dom
  have norm_le := Nat.le_of_mul_le_mul_left dom (by positivity : 0 < (2:ℕ)^(t*x))
  rw [oddSq,evenSq] at norm_le
  have small : u^k ≤ 2^d := by
    by_contra! big
    have h := Nat.pow_lt_pow_left big (by decide : 2 ≠ 0)
    omega
  intro z b hb eq
  obtain ⟨p,w,hp,notTwo,_,hw⟩ := prime_residual ha ht hu ou ex ey xy he hb eq
  rw [evenSq,oddSq,add_comm] at hw
  exact OMA.DyadicGaussian.dominated_odd_power ou.pow hd (hp.odd_of_ne_two notTwo) hp.two_le small hw

end OMA.DyadicMixed

theorem OMA.solution : OMA.R_oeis_a373867_R1_H3_R1.H2 := by
  intro x y hx xy _ hy he dy ny perfect
  obtain ⟨a,ex⟩ := dy
  obtain ⟨_,z,b,hb,hz⟩ := perfect
  exact OMA.DyadicMixed.full_dyadic hx xy hy (fun h => he (Or.inr h)) ex ny z b hb hz
