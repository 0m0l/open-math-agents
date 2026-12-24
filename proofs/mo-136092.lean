import OMAStatements.S_mo_136092
import Mathlib

namespace OMA.Aux136092

open OMA.S_mo_136092

def Normal (a k c t : ℤ) : Prop :=
  ∃ s A B C D : ℤ, (s = 1 ∨ s = -1) ∧ A*D-B*C=1 ∧
    ∀ x y : ℤ, a*x^2 + 2*k*x*y + c*y^2 =
      s*((A*x+B*y)^2 - t*(C*x+D*y)^2)

private theorem shift_back {a k c t j : ℤ}
    (h : Normal a (k+a*j) (c+2*k*j+a*j^2) t) : Normal a k c t := by
  obtain ⟨s,A,B,C,D,hs,hd,h⟩ := h
  refine ⟨s,A,B-A*j,C,D-C*j,hs,?_,?_⟩
  · linear_combination hd
  · intro x y
    linear_combination h (x-j*y) y

private theorem turn_back {a k c t : ℤ} (h : Normal c (-k) a t) : Normal a k c t := by
  obtain ⟨s,A,B,C,D,hs,hd,h⟩ := h
  refine ⟨s,-B,A,-D,C,hs,?_,?_⟩
  · linear_combination hd
  · intro x y
    linear_combination h y (-x)

private theorem centered (a k : ℤ) (ha : a ≠ 0) :
    ∃ j : ℤ, |2*(k+a*j)| ≤ |a| := by
  let d := |a|
  have hd : 0 < d := abs_pos.mpr ha
  let m := (k+d/2)/d
  let r := (k+d/2)%d
  have h : r + d*m = k+d/2 := Int.emod_add_mul_ediv .. 
  have hr : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have hr' : r < d := Int.emod_lt_of_pos _ hd
  have h₀ : |2*(k-d*m)| ≤ d := by rw [abs_le]; constructor <;> omega
  rcases le_total 0 a with hpos | hneg
  · refine ⟨-m,?_⟩
    simpa [d,abs_of_nonneg hpos,sub_eq_add_neg] using h₀
  · refine ⟨m,?_⟩
    simpa [d,abs_of_nonpos hneg] using h₀

private theorem nonsq {t k : ℤ} (ht : t=2 ∨ t=3 ∨ t=6) : k^2 ≠ t := by
  intro h
  have hk : -2 ≤ k ∧ k ≤ 2 := by
    rcases ht with rfl | rfl | rfl <;> constructor <;> by_contra! he <;> nlinarith
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> omega

private theorem unit_norm {a k c t : ℤ} (h : k^2-a*c=t) (ha : a=1 ∨ a= -1) :
    Normal a k c t := by
  rcases ha with rfl | rfl
  · refine ⟨1,1,k,0,1,Or.inl rfl,by norm_num,fun x y => ?_⟩
    linear_combination -y^2*h
  · refine ⟨-1,1,-k,0,1,Or.inr rfl,by norm_num,fun x y => ?_⟩
    linear_combination y^2*h

private theorem falls {a k c t : ℤ} (ht : t=2 ∨ t=3 ∨ t=6) (h : k^2-a*c=t)
    (hc : |2*k|≤|a|) (ha : 3 ≤ |a|) : |c| < |a| := by
  have hs : (2*k)^2 ≤ a^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (2*k)) hc 2
  have ht' : 0 < t ∧ t ≤ 6 := by omega
  have hbig : 9 ≤ a^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℤ)≤3) ha 2
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn (abs_nonneg a)
  rw [← sq, sq_abs,← abs_mul] at hh
  rw [le_abs] at hh
  rcases hh with hh | hh <;> nlinarith [sq_nonneg k]

private theorem exceptional {a r u t : ℤ} (ha : a=2 ∨ a= -2) (hr : -1 ≤ r ∧ r ≤ 1)
    (ht : t=2 ∨ t=3 ∨ t=6) (hh : r^2-a*u=t) (hf : ¬ |u| < |a|) :
    (a=2 ∧ r=0 ∧ u= -3 ∧ t=6) ∨ (a= -2 ∧ r=0 ∧ u=3 ∧ t=6) := by
  rw [not_lt,le_abs] at hf
  obtain ⟨h₁,h₂⟩ := hr
  rcases ha with rfl | rfl <;> interval_cases r <;> rcases ht with rfl | rfl | rfl <;>
    norm_num at hh hf ⊢ <;> omega

theorem small_discriminant {a k c t : ℤ} (ht : t=2 ∨ t=3 ∨ t=6)
    (h : k^2 - a*c = t) : Normal a k c t := by
  generalize hn : a.natAbs = n
  induction n using Nat.strong_induction_on generalizing a k c with
  | h n ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at h; exact nonsq ht h
    by_cases hu : a=1 ∨ a= -1
    · exact unit_norm h hu
    obtain ⟨j,hj⟩ := centered a k ha
    apply shift_back (j:=j)
    let r := k+a*j
    change |2*r| ≤ |a| at hj
    change Normal a r _ t
    set u := c+2*k*j+a*j^2
    have hh : r^2-a*u=t := by dsimp [r,u]; linear_combination h
    by_cases hf : |u| < |a|
    · apply turn_back
      exact ih u.natAbs (by rw [←hn]; exact_mod_cast (show (u.natAbs:ℤ)<(a.natAbs:ℤ) by simpa [Int.natCast_natAbs] using hf))
        (by simpa [neg_sq,mul_comm] using hh) rfl
    have ha' : |a| ≤ 2 := by by_contra! hb; exact hf (falls ht hh hj (by omega))
    have ha'' : a=2 ∨ a= -2 := by rw [abs_le] at ha'; omega
    have hr : -1 ≤ r ∧ r ≤ 1 := by have hle := hj.trans ha'; rw [abs_le] at hle; omega
    rcases exceptional ha'' hr ht hh hf with ⟨ha,hr,hu,ht⟩ | ⟨ha,hr,hu,ht⟩
    · rw [ha,hr,hu,ht]
      exact ⟨-1,2,-3,1,-1,Or.inr rfl,by norm_num,fun x y => by ring⟩
    · rw [ha,hr,hu,ht]
      exact ⟨1,2,-3,1,-1,Or.inl rfl,by norm_num,fun x y => by ring⟩

private theorem square_choice (p : ℕ) [Fact p.Prime] :
    ∃ t : ℤ, (t=2 ∨ t=3 ∨ t=6) ∧ IsSquare (t : ZMod p) := by
  by_cases h₂ : IsSquare ((2:ℤ) : ZMod p)
  · exact ⟨2,Or.inl rfl,h₂⟩
  by_cases h₃ : IsSquare ((3:ℤ) : ZMod p)
  · exact ⟨3,Or.inr (Or.inl rfl),h₃⟩
  refine ⟨6,Or.inr (Or.inr rfl),?_⟩
  by_contra h
  have h₆ := (legendreSym.eq_neg_one_iff p).mpr h
  have h₂' := (legendreSym.eq_neg_one_iff p).mpr h₂
  have h₃' := (legendreSym.eq_neg_one_iff p).mpr h₃
  rw [show (6:ℤ)=2*3 by norm_num,legendreSym.mul,h₂',h₃'] at h₆
  norm_num at h₆

theorem prime_cover (p : ℕ) (hp : p.Prime) :
    ∃ t s x y : ℤ, (t=2 ∨ t=3 ∨ t=6) ∧ (s=1 ∨ s= -1) ∧
      (p:ℤ) = s*(x^2-t*y^2) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,z,hz⟩ := square_choice p
  let k : ℤ := z.val
  have hk : (k : ZMod p) = z := by simp [k]
  have hz' : ((k^2-t : ℤ) : ZMod p) = 0 := by push_cast; rw [hk,hz]; ring
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz'
  have hd : k^2 - (p:ℤ)*c=t := by linarith
  obtain ⟨s,A,B,C,D,hs,_,H⟩ := small_discriminant ht hd
  exact ⟨t,s,A,C,ht,hs,by simpa using H 1 0⟩

def canonical (s t : ℤ) : BinaryForm := ⟨s,0,-s*t⟩

private theorem cv {R : Type*} [CommRing R] (s t : ℤ) (x y : R) :
    (canonical s t).value x y = (s:R)*(x^2-(t:R)*y^2) := by
  simp [canonical,BinaryForm.value]; ring

private theorem eq_trans {R : Type*} [CommRing R] {P Q T : BinaryForm}
    (h : equivalentOver R P Q) (j : equivalentOver R Q T) : equivalentOver R P T := by
  obtain ⟨g,h⟩ := h
  obtain ⟨f,j⟩ := j
  refine ⟨f*g,fun v => ?_⟩
  rw [h,j]
  simp only [Matrix.mulVec_mulVec,Matrix.SpecialLinearGroup.coe_mul]

private theorem eq_sym {R : Type*} [CommRing R] {P Q : BinaryForm}
    (h : equivalentOver R P Q) : equivalentOver R Q P := by
  obtain ⟨g,h⟩ := h
  refine ⟨g⁻¹,fun v => ?_⟩
  have hh := h (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).mulVec v)
  simpa only [Matrix.mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec] using hh.symm

private theorem eq_matrix {R : Type*} [CommRing R] (P Q : BinaryForm) (A B C D : R)
    (hd : A*D-B*C=1) (h : ∀ x y, P.value x y = Q.value (A*x+B*y) (C*x+D*y)) :
    equivalentOver R P Q := by
  refine ⟨⟨!![A,B;C,D],by simpa [Matrix.det_fin_two] using hd⟩,fun v => ?_⟩
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h (v 0) (v 1)

private theorem equiv_all {Q : BinaryForm} {t : ℤ} (ht : t=2 ∨ t=3 ∨ t=6)
    (hd : Q.discriminant = 4*t) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ (R : Type) [CommRing R], equivalentOver R Q (canonical s t) := by
  obtain ⟨a,b,c⟩ := Q
  change b^2-4*a*c=4*t at hd
  have hb : 2 ∣ b := by
    by_contra hf
    obtain ⟨j,hj⟩ := Int.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hf)
    have h4 : 4*(j^2+j-a*c-t) = -1 := by rw [hj] at hd; linear_combination hd
    omega
  obtain ⟨k,rfl⟩ := hb
  have hk : k^2-a*c=t := by nlinarith only [hd]
  obtain ⟨s,A,B,C,D,hs,hd',h⟩ := small_discriminant ht hk
  refine ⟨s,hs,fun R inst => ?_⟩
  have ha : a=s*(A^2-t*C^2) := by simpa using h 1 0
  have hc : c=s*(B^2-t*D^2) := by simpa using h 0 1
  have hb' : 2*k=2*s*(A*B-t*C*D) := by have hv := h 1 1; simp at hv; nlinarith only [hv,ha,hc]
  apply eq_matrix _ _ (A:R) B C D
  · simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) hd'
  · intro x y
    rw [cv]
    simp only [BinaryForm.value]
    rw [ha,hb',hc]
    push_cast
    ring

private theorem flips (s : ℤ) : equivalentOver ℤ (canonical s 2) (canonical (-s) 2) := by
  apply eq_matrix _ _ 1 2 (-1) (-1) (by norm_num)
  intro x y
  rw [cv,cv]
  push_cast
  ring

private theorem sign_eq {t s z : ℤ} (ht : t=3 ∨ t=6) (hs : s=1 ∨ s= -1)
    (hz : z=1 ∨ z= -1)
    (h : equivalentOver (PadicInt 3) (canonical s t) (canonical z t)) : s=z := by
  obtain ⟨g,h⟩ := h
  let v : Fin 2 → PadicInt 3 := ![1,0]
  let w := (g:Matrix (Fin 2) (Fin 2) (PadicInt 3)).mulVec v
  have he : (s : PadicInt 3) = (z:PadicInt 3)*((w 0)^2-(t:PadicInt 3)*(w 1)^2) := by
    simpa [v,w,cv] using h v
  have h₃ := congrArg (PadicInt.toZMod (p:=3)) he
  simp only [map_intCast,map_mul,map_sub,map_pow] at h₃
  generalize PadicInt.toZMod (p:=3) (w 0) = r at h₃
  generalize PadicInt.toZMod (p:=3) (w 1) = v₁ at h₃
  have fin : ∀ r v₁ : ZMod 3, ∀ q : ℤ, q=3 ∨ q=6 →
      (1:ZMod 3) ≠ -(r^2-(q:ZMod 3)*v₁^2) ∧
      (-1:ZMod 3) ≠ r^2-(q:ZMod 3)*v₁^2 := by
    intro i j q hq
    rcases hq with rfl | rfl <;> revert i j <;> decide
  have hh := fin r v₁ t ht
  rcases hs with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exfalso; first | apply hh.1; simpa using h₃ | apply hh.2; simpa using h₃

theorem small_genus {t : ℤ} (ht : t=2 ∨ t=3 ∨ t=6) : oneClassPerGenus (4*t) := by
  intro Q P _ _ hQ hP _ H
  obtain ⟨s,hs,S⟩ := equiv_all ht hQ
  obtain ⟨z,hz,Z⟩ := equiv_all ht hP
  by_cases he : s=z
  · subst z; exact eq_trans (S ℤ) (eq_sym (Z ℤ))
  rcases ht with rfl | ht
  · have hn : z= -s := by omega
    subst z; exact eq_trans (eq_trans (S ℤ) (flips s)) (eq_sym (Z ℤ))
  · have eq := sign_eq ht hs hz (eq_trans (eq_trans (eq_sym (S (PadicInt 3))) (H 3)) (Z (PadicInt 3)))
    contradiction

def rad : Fin 6 → ℤ := ![2,2,3,3,6,6]
def sign : Fin 6 → ℤ := ![1,-1,1,-1,1,-1]
def sheared (i : Fin 6) : BinaryForm :=
  if sign i=1 then ⟨1-10000*rad i,-200*rad i,-rad i⟩
  else ⟨-1,-200,rad i-10000⟩

private theorem rad_cases (i : Fin 6) : rad i=2 ∨ rad i=3 ∨ rad i=6 := by
  revert i; decide
private theorem sign_cases (i : Fin 6) : sign i=1 ∨ sign i= -1 := by revert i; decide
private theorem choose_index {t s : ℤ} (ht : t=2 ∨ t=3 ∨ t=6) (hs : s=1 ∨ s= -1) :
    ∃ i : Fin 6, rad i=t ∧ sign i=s := by
  rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> decide

private theorem properties (i : Fin 6) : (sheared i).primitive ∧
    0 < (sheared i).discriminant ∧ ¬ IsSquare (sheared i).discriminant ∧
    oneClassPerGenus (sheared i).discriminant := by
  have hd : (sheared i).discriminant = 4*rad i := by revert i; decide
  have hp : (sheared i).primitive := by
    clear hd
    revert i
    change ∀ i : Fin 6, Nat.gcd (sheared i).a.natAbs (Nat.gcd (sheared i).b.natAbs (sheared i).c.natAbs)=1
    decide
  rw [hd]
  have ht := rad_cases i
  refine ⟨hp,by omega,?_,small_genus ht⟩
  rintro ⟨x,hx⟩
  have hx' : -4 ≤ x ∧ x ≤ 4 := by
    rcases ht with ht | ht | ht <;> rw [ht] at hx <;> constructor <;>
      by_contra! hh <;> nlinarith
  obtain ⟨hl,hu⟩ := hx'
  interval_cases x <;> rcases ht with ht | ht | ht <;> rw [ht] at hx <;> norm_num at hx

private theorem sv (i : Fin 6) (x y : ℤ) :
    (sheared i).value x y = if sign i=1 then x^2-rad i*(y+100*x)^2
      else rad i*y^2-(x+100*y)^2 := by
  by_cases h : sign i=1 <;> simp [sheared,h,BinaryForm.value] <;> ring

private theorem covers (p : ℕ) (hp : p.Prime) : ∃ i : Fin 6, ∃ x y : ℤ, (sheared i).value x y=p := by
  obtain ⟨t,s,x,y,ht,hs,h⟩ := prime_cover p hp
  obtain ⟨i,hi,hi'⟩ := choose_index ht hs
  rcases hs with rfl | rfl
  · refine ⟨i,x,y-100*x,?_⟩
    rw [sv,hi',if_pos rfl,hi,h]; ring
  · refine ⟨i,x-100*y,y,?_⟩
    rw [sv,hi',if_neg (by decide),hi,h]; ring

private theorem mag_le (i : Fin 6) (B : ℕ) : 9000*B^2 ≤ boxMagnitude (sheared i) B := by
  classical
  have hx : ((B:ℤ),0) ∈ box B := by simp [box]
  have hy : (0,(B:ℤ)) ∈ box B := by simp [box]
  have L (v : ℤ × ℤ) (hv : v ∈ box B) :
      ((sheared i).value v.1 v.2).natAbs ≤ boxMagnitude (sheared i) B := Finset.le_sup (f:=fun w : ℤ × ℤ => ((sheared i).value w.1 w.2).natAbs) hv
  have rt := rad_cases i
  rcases sign_cases i with pos | neg
  · refine le_trans ?_ (L _ hx)
    rw [sv,if_pos pos]
    have hz : (9000:ℤ)*(B:ℤ)^2 ≤ |(B:ℤ)^2-rad i*(0+100*(B:ℤ))^2| := by
      apply le_abs.mpr; right
      rcases rt with h | h | h <;> rw [h] <;> nlinarith [sq_nonneg (B:ℤ)]
    exact_mod_cast (show (↑(9000*B^2 : ℕ):ℤ) ≤ _ by simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hz : (↑(9000*B^2 : ℕ):ℤ) ≤ (((B:ℤ)^2-rad i*(0+100*(B:ℤ))^2).natAbs:ℤ))
  · refine le_trans ?_ (L _ hy)
    rw [sv,neg,if_neg (by decide)]
    have hz : (9000:ℤ)*(B:ℤ)^2 ≤ |rad i*(B:ℤ)^2-(0+100*(B:ℤ))^2| := by
      apply le_abs.mpr; right
      rcases rt with h | h | h <;> rw [h] <;> nlinarith [sq_nonneg (B:ℤ)]
    exact_mod_cast (show (↑(9000*B^2 : ℕ):ℤ) ≤ _ by simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hz : (↑(9000*B^2 : ℕ):ℤ) ≤ ((rad i*(B:ℤ)^2-(0+100*(B:ℤ))^2).natAbs:ℤ))

private theorem box_le (i : Fin 6) (B : ℕ) :
    (boxPrimes (sheared i) B).card ≤ (6*B^2).primeCounting := by
  classical
  have hsub : boxPrimes (sheared i) B ⊆ (6*B^2).primesLE := by
    intro p hp
    obtain ⟨h,prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_product.mp hh with ⟨hx,hy⟩
    have ax := abs_le.mpr (Finset.mem_Icc.mp hx)
    have ay := abs_le.mpr (Finset.mem_Icc.mp hy)
    have xx : x^2 ≤ (B:ℤ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ax 2
    have yy : y^2 ≤ (B:ℤ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ay 2
    apply Nat.mem_primesLE.mpr ⟨?_,prime⟩
    apply Int.toNat_le.mpr
    push_cast
    rw [sv]
    have rt := rad_cases i
    split <;> rcases rt with h | h | h <;> rw [h] <;>
      nlinarith only [xx,yy,sq_nonneg (B:ℤ),sq_nonneg (y+100*x),sq_nonneg (x+100*y)]
  simpa using Finset.card_le_card hsub

open Filter
open scoped Topology BigOperators

private theorem count_gap : ∀ᶠ n : ℕ in atTop,
    12*(6*n).primeCounting ≤ (9000*n).primeCounting := by
  have hg : Tendsto (fun n : ℕ => (6:ℝ)*(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (show (n:ℝ)≤6*n by linarith [Nat.cast_nonneg (α:=ℝ) n])) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000,hg.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))] with n hn h
  have hx : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 0 < Real.log (6*(n:ℝ)) := Real.log_pos (by linarith)
  have hlarge : 0 < Real.log (9000*(n:ℝ)) := Real.log_pos (by linarith)
  have floorEq : ⌊(6:ℝ)*(n:ℝ)⌋₊ = 6*n := by exact_mod_cast Nat.floor_natCast (R:=ℝ) (6*n)
  change ((⌊(6:ℝ)*(n:ℝ)⌋₊).primeCounting:ℝ) ≤ _ at h
  rw [floorEq] at h
  have hu := (le_div_iff₀ hsmall).mp h
  have log4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have U : ((6*n).primeCounting:ℝ)*Real.log (6*(n:ℝ)) ≤ 24*n := by
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr log4) (show 0 ≤ (n:ℝ) by positivity)]
  have hl := Chebyshev.pi_ge (9000*n)
  push_cast at hl
  have hl' := (div_le_iff₀ hlarge).mp hl
  have log2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at log2
  have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ)<(9000*(n:ℝ)+1)/8 by linarith)
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  have L : 2250*(n:ℝ) ≤ ((9000*n).primeCounting:ℝ)*Real.log (9000*(n:ℝ)) := by
    nlinarith only [hl',h8,hlog,hx,mul_nonneg (show 0 ≤ Real.log 2-1/2 by linarith) (show 0 ≤ (n:ℝ) by positivity)]
  have hs : 9000*(n:ℝ) ≤ (6*(n:ℝ))^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (n:ℝ) by positivity)]
  have hh := Real.log_le_log (show 0<9000*(n:ℝ) by linarith) hs
  rw [Real.log_pow] at hh
  have L' := L.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  norm_num at L'
  have res : 12*((6*n).primeCounting:ℝ) ≤ ((9000*n).primeCounting:ℝ) := by
    apply (mul_le_mul_iff_left₀ hsmall).mp
    nlinarith only [U,L',hx]
  exact_mod_cast res

private theorem box_small (i : Fin 6) : ∀ᶠ B : ℕ in atTop,
    ((boxPrimes (sheared i) B).card : ℝ) / ((boxMagnitude (sheared i) B).primeCounting:ℝ) ≤ 1/12 := by
  have sq : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [sq.eventually count_gap,eventually_ge_atTop 2] with B hg hB
  have hc := box_le i B
  have hm := Nat.monotone_primeCounting (mag_le i B)
  have hden : 0 < (boxMagnitude (sheared i) B).primeCounting := by
    have hl := Nat.monotone_primeCounting (show 2 ≤ 9000*B^2 by nlinarith)
    have h₂ : Nat.primeCounting 2=1 := by decide
    omega
  apply (div_le_iff₀ (by exact_mod_cast hden)).mpr
  have h : 12 * (boxPrimes (sheared i) B).card ≤ (boxMagnitude (sheared i) B).primeCounting := by omega
  have h' : (12:ℝ)*((boxPrimes (sheared i) B).card:ℝ) ≤ ((boxMagnitude (sheared i) B).primeCounting:ℝ) := by exact_mod_cast h
  linarith

private theorem all_counts (N : ℕ) :
    N.primeCounting ≤ ∑ i : Fin 6, (representedPrimes (sheared i) N).card := by
  classical
  rw [←Nat.primesLE_card_eq_primeCounting]
  refine (Finset.card_le_card (t:=Finset.univ.biUnion (fun i : Fin 6 => representedPrimes (sheared i) N)) ?_).trans
    Finset.card_biUnion_le
  intro p hp
  rcases Nat.mem_primesLE.mp hp with ⟨hle,hp⟩
  obtain ⟨i,x,y,h⟩ := covers p hp
  apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,x,y,h⟩

theorem impossible (H : ∀ i : Fin 6, ∃ d : ℝ,
    Tendsto (fun B : ℕ => ((boxPrimes (sheared i) B).card : ℝ) / (boxMagnitude (sheared i) B).primeCounting)
      atTop (𝓝 d) ∧ Tendsto (fun N : ℕ => ((representedPrimes (sheared i) N).card : ℝ) / N.primeCounting)
      atTop (𝓝 d)) : False := by
  classical
  choose d hd using H
  have hsmall (i : Fin 6) : d i ≤ 1/12 := le_of_tendsto (hd i).1 (box_small i)
  have hsum := tendsto_finset_sum Finset.univ (fun (i : Fin 6) _ => (hd i).2)
  have lower : (1:ℝ) ≤ ∑ i, d i := by
    apply ge_of_tendsto hsum
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hp : 0 < N.primeCounting := by
      have h := Nat.monotone_primeCounting hN
      have h₂ : Nat.primeCounting 2=1 := by decide
      omega
    rw [← Finset.sum_div]
    apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
    rw [one_mul]
    exact_mod_cast all_counts N
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsmall i)
  norm_num at upper
  linarith

end OMA.Aux136092

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136092.main) := by
  intro H
  have h (i : Fin 6) := H (OMA.Aux136092.sheared i) (OMA.Aux136092.properties i).1
    (OMA.Aux136092.properties i).2.1 (OMA.Aux136092.properties i).2.2.1 (OMA.Aux136092.properties i).2.2.2
  exact OMA.Aux136092.impossible h
