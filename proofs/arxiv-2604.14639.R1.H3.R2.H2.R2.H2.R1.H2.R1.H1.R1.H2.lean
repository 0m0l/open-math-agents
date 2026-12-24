import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2

This proves the remaining weighted fourth-power low-adjacent leaf at every integer weight and row in its registered range. A hypothetical tie satisfies the first two binomial-digit identities. For large rows, two summation-by-parts identities confine its offset; explicit integer bounds and exact finite tables exclude all remaining offsets.
The question and centered-peak notation are due to Byun and Poznanović (arXiv:2604.14639). Schubr, Location and uniqueness of the maximum in generalized Glasby–Paseman sequences, ed. 6, treats fixed-weight asymptotics. The modular necessary condition follows the reduction of @MatEE404 in arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H1. This file closes only the quartic leaf; it does not claim uniqueness at all powers.
-/
-- Credit: @damred

namespace GlasbyPasemanQuartic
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
theorem expDominates(p:ℕ)(P:9≤p):4*p^2≤2^p:=by
  induction p,P using Nat.le_induction with
  | base=>decide
  | succ p h ih=>rw [pow_succ 2 p];nlinarith only [ih,h,Nat.mul_le_mul_right p h]
theorem twoOddBound (r s p:ℕ)(R:0<r)(S:s=r+2)(O:r%2=1)(P:0<p)(B:s≤2*p)(Z:2^p∣s^p-r^p):p≤8:=by
  have T:r<s:=by omega
  have SO:s%2=1:=by omega
  have S2:¬2∣s:=by omega
  have evenSum:2∣s^p+r^p:=by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.pow_mod s,Nat.pow_mod r,SO,O]
    simp
  have key:2^(p+1)∣s^(2*p)-r^(2*p):=by
    rw [Nat.mul_comm 2 p,pow_mul,pow_mul,Nat.pow_two_sub_pow_two,pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_dvd_mul evenSum Z
  have pp:2*p≠0:=by omega
  have NZ:s^(2*p)-r^(2*p)≠0:=Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left T pp)
  have vs:padicValNat 2 (s-r)=1:=by rw [show s-r=2 by omega];exact padicValNat.self (by decide)
  have pv:padicValNat 2 (2*p)=1+padicValNat 2 p:=by rw [padicValNat.mul (by decide) P.ne',padicValNat.self (by decide)]
  have H:=padicValNat.pow_two_sub_pow T (by omega : 2∣s-r) S2 pp (show Even (2*p) from ⟨p,by omega⟩)
  rw [vs,pv] at H
  have L: p+1≤padicValNat 2 (s^(2*p)-r^(2*p)):=(padicValNat_dvd_iff_le NZ).mp key
  have u:p≤padicValNat 2 (s+r)+padicValNat 2 p:=by omega
  have V:=Nat.pow_le_pow_right (by decide : 0<2) u
  rw [pow_add] at V
  have F:2^(padicValNat 2 (s+r)) ≤ s+r:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have G:2^(padicValNat 2 p)≤p:=Nat.le_of_dvd P pow_padicValNat_dvd
  have bound:=V.trans (Nat.mul_le_mul F G)
  by_contra! D
  have J:=expDominates p D
  nlinarith only [bound,J,Nat.mul_le_mul_right p B,S,P]
end GPWeightedCutoff
namespace GPWeightedCutoff
theorem stripOddPow (w p:ℕ)(P:0<p)(Z:2^p∣1+w^p):2^p∣1+w:=by
  by_cases W:2∣w
  · have V:2∣w^p:=dvd_pow W P.ne'
    have U:2∣1+w^p:=(dvd_pow_self 2 P.ne').trans Z
    omega
  · rcases Nat.even_or_odd p with ev|op
    · obtain ⟨i,I⟩:=ev
      have Q:2≤p:=by omega
      have U:4∣1+w^p:=(pow_dvd_pow (2:ℕ) Q).trans Z
      have J:1+(w^i)^2 ≡0 [MOD 4]:=Nat.modEq_zero_iff_dvd.mpr (by simpa only [I,pow_add,pow_two] using U)
      have V:=Nat.mod_lt (w^i) (by decide : 0<4)
      change (1+(w^i)^2)%4=0 at J
      rw [Nat.add_mod,Nat.pow_mod] at J
      interval_cases h:w^i%4 <;> norm_num [h] at J
    · have hp:Prime (2:ℤ):=by decide
      have a:(2:ℤ)∣(w:ℤ)-(-1):=by
        have E:2∣w+1:=by omega
        simp only [sub_neg_eq_add];exact_mod_cast E
      have b:¬(2:ℤ)∣(w:ℤ):=by exact_mod_cast W
      have c:¬(2:ℤ)∣(p:ℤ):=by have O:=Nat.odd_iff.mp op;exact_mod_cast (show ¬2∣p by omega)
      have E:=emultiplicity_pow_sub_pow_of_prime (x:=(w:ℤ)) (y:=(-1:ℤ)) hp a b (n:=p) c
      have Zi:(2:ℤ)^p∣(w:ℤ)^p-(-1)^p:=by
        rw [op.neg_one_pow,sub_neg_eq_add];exact_mod_cast (by simpa [add_comm] using Z : (2:ℕ)^p∣w^p+1)
      have U:=pow_dvd_iff_le_emultiplicity.mp Zi
      rw [E] at U
      have V:(2:ℤ)^p∣(w:ℤ)-(-1):=pow_dvd_iff_le_emultiplicity.mpr U
      simp only [sub_neg_eq_add] at V
      exact_mod_cast (by simpa [add_comm] using V : (2:ℤ)^p∣1+(w:ℤ))
end GPWeightedCutoff
end

section
namespace GPQuarticExact
open GPWeightedCutoff
def P (r : ℤ) := (r+1)^4-r^4
def Q (r : ℤ) := 26*r^2+50*r+21
def coeff (r : ℤ) := 16*r^4-24*r^3+36*r^2-34*r+21
theorem chooseID (r : ℕ) (hr : 1≤r) :
    128*((((r+1).choose 2:ℕ):ℤ)^4-((r.choose 2:ℕ):ℤ)^4)+Q r=coeff r*P r := by
  have E := Nat.choose_succ_right_eq r 1
  simp only [Nat.choose_one_right] at E
  have H : ((r.choose 2:ℕ):ℤ)*2=(r:ℤ)*((r-1:ℕ):ℤ) := by exact_mod_cast E
  rw [Nat.cast_sub hr] at H
  have B : (r+1).choose 2=r.choose 2+r := by rw [Nat.choose_succ_succ];simp [Nat.add_comm]
  have C : (((r+1).choose 2:ℕ):ℤ)*2=(r:ℤ)*(r+1) := by rw [B];push_cast;linear_combination H
  calc
    _ = 8*(((((r+1).choose 2:ℕ):ℤ)*2)^4-(((r.choose 2:ℕ):ℤ)*2)^4)+Q r := by ring
    _ = _ := by rw [C,H];unfold Q coeff P;push_cast;ring

theorem digits (r a : ℕ) (ha : 0 < a) (hr : 2 ≤ r)
    (H : denom r a 4 ≡ denom (r+1) a 4 [MOD a^(4*(r+1))]) :
    ∃ j : ℕ, P r=(a:ℤ)^4*j ∧ (a:ℤ)^4 ∣ 128*(j:ℤ)-Q r := by
  have D := firstDigit r (r+1) a 4 (by omega) (by omega) ha H
  obtain ⟨j,hj⟩ := D
  have hpp : r^4 ≤ (r+1)^4 := Nat.pow_le_pow_left (by omega) _
  have Pj : P r=(a:ℤ)^4*j := by
    change ((r:ℤ)+1)^4-(r:ℤ)^4=(a:ℤ)^4*j
    have L : ((r:ℤ)+1)^4=(r:ℤ)^4+(a:ℤ)^4*j := by exact_mod_cast (show (r+1)^4=r^4+a^4*j by omega)
    linear_combination L
  refine ⟨j,Pj,?_⟩
  have D2 := secondDigit r (r+1) a 4 hr (by omega) ha H
  obtain ⟨k,hk⟩ := D2.dvd
  push_cast at hk
  have nz : (a:ℤ)^4 ≠ 0 := by positivity
  have J : (j:ℤ)+((((r+1).choose 2:ℕ):ℤ)^4-((r.choose 2:ℕ):ℤ)^4)=(a:ℤ)^4*k := by
    apply mul_left_cancel₀ nz
    unfold P at Pj
    linear_combination hk - Pj
  refine ⟨128*k-coeff r*j,?_⟩
  have E := chooseID r (by omega)
  linear_combination 128*J - E - coeff r*Pj
end GPQuarticExact
end

section
namespace GPQuarticExact
def Z (a r : ℤ) := 128*P r-a^4*Q r
def sec (a r R : ℤ) := 128*(4*(r^2+r*R+R^2)+6*(r+R)+4)-a^4*(26*(r+R)+50)
def der (R : ℤ) := 512*(3*R^2+3*R+1)
theorem secant (a r R : ℤ) : Z a r-Z a R=(r-R)*sec a r R := by unfold Z sec P Q;ring
theorem witnessed (a r R : ℤ) (e : ℕ) (hres : a ∣ r-R)
    (hcop : IsCoprime a (der R)) (fz : a^e ∣ Z a r) (lz : a^e ∣ Z a R) : a^e ∣ r-R := by
  obtain ⟨d,D⟩ := hres
  have E : r=R+a*d := by linarith
  let k := 128*d*(12*R+4*a*d+6) - a^3*(26*(r+R)+50)
  have deta : sec a r R = der R+a*k := by dsimp [sec,der,k];rw [E];ring
  have co : IsCoprime a (sec a r R) := by
    obtain ⟨x,y,xy⟩ := hcop
    refine ⟨x-y*k,y,?_⟩
    rw [deta]
    linear_combination xy
  have delta := dvd_sub fz lz
  rw [secant] at delta
  exact co.pow_left.dvd_of_dvd_mul_right delta
theorem outside (a r R : ℕ) (e : ℕ) (lo : r<R) (hi : R<a^e)
    (hres : (a:ℤ) ∣ (r:ℤ)-R) (hc : IsCoprime (a:ℤ) (der R))
    (fz : (a:ℤ)^e ∣ Z a r) (lz : (a:ℤ)^e ∣ Z a R) : False := by
  have D := witnessed a r R e hres hc fz lz
  have D' : (a:ℤ)^e ∣ (R:ℤ)-r := by simpa only [neg_sub] using dvd_neg.mpr D
  have hn : a^e ∣ R-r := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub lo.le, Nat.cast_pow]
    exact D'
  have C := Nat.le_of_dvd (by omega : 0<R-r) hn
  omega
end GPQuarticExact
end

section
namespace GPQuarticExact
def WitnessOK (a s c : ℕ) (w : ℕ×ℕ×ℕ) : Prop :=
  let e:=w.1
  let L:=w.2.1
  let k:=w.2.2
  e≤8 ∧ L%a=s ∧ c<L ∧ L<a^e ∧
    Z a L % (a:ℤ)^e=0 ∧ ((k:ℤ)*der L-1)%(a:ℤ)=0
instance (a s c : ℕ) (w : ℕ×ℕ×ℕ) : Decidable (WitnessOK a s c w) := by
  unfold WitnessOK;infer_instance
theorem rulesOut (a s c r : ℕ) (w : ℕ×ℕ×ℕ) (E : WitnessOK a s c w)
    (rs : r%a=s) (hr : r≤c) (z : (a:ℤ)^8 ∣ Z a r) : False := by
  rcases w with ⟨e,L,k⟩
  rcases E with ⟨e8,LS,low,hi,lz,inv⟩
  have res : L ≡ r [MOD a] := LS.trans rs.symm
  have dr : (a:ℤ) ∣ (r:ℤ)-L := Nat.modEq_iff_dvd.mp res
  have co : IsCoprime (a:ℤ) (der L) := by
    obtain ⟨q,Q⟩ := Int.dvd_of_emod_eq_zero inv
    refine ⟨-q,k,?_⟩
    linear_combination Q
  apply outside a r L e (lt_of_le_of_lt hr low) hi dr co
  · exact (pow_dvd_pow _ e8).trans z
  · exact Int.dvd_of_emod_eq_zero lz
def LowTest (a : ℕ) (l : List (ℕ×ℕ×ℕ)) : Prop :=
  ∀ i : Fin a, P i.val % (a:ℤ)=0 →
    ∃ k : Fin l.length, WitnessOK a i.val (100*(a+1)-1) (l.get k)
instance (a : ℕ) (l : List (ℕ×ℕ×ℕ)) : Decidable (LowTest a l) := by
  unfold LowTest; infer_instance
theorem pResidue (a r : ℕ) (h : (a:ℤ) ∣ P r) : P (r%a:ℕ) % (a:ℤ)=0 := by
  let s : ℕ := r%a
  have rs : s ≡ r [MOD a] := by simp [s, Nat.ModEq]
  have dr : (a:ℤ) ∣ (r:ℤ)-s := Nat.modEq_iff_dvd.mp rs
  have E : P r-P s=((r:ℤ)-s)*(4*((r:ℤ)^2+r*s+(s:ℤ)^2)+6*((r:ℤ)+s)+4) := by unfold P;ring
  have delta : (a:ℤ) ∣ P r-P s := E ▸ dvd_mul_of_dvd_left dr _
  exact Int.emod_eq_zero_of_dvd (by simpa only [sub_sub_cancel] using dvd_sub h delta)
theorem lowExcluded (a r : ℕ) (l : List (ℕ×ℕ×ℕ)) (cert : LowTest a l) (ha : 0<a)
    (hr : r<100*(a+1)) (h : (a:ℤ) ∣ P r) (z : (a:ℤ)^8 ∣ Z a r) : False := by
  let s:Fin a:=⟨r%a,Nat.mod_lt _ ha⟩
  obtain ⟨k,K⟩ := cert s (pResidue a r h)
  exact rulesOut a s.val _ r (l.get k) K rfl (by omega) z
end GPQuarticExact
end

section
namespace GPQuarticExact
def off (a m r : ℤ) := 8*(a*m-(2*a+1)*r)-5*(a+1)
theorem offsetResidue (a m r : ℤ) (hp : a ∣ P r) :
    a ∣ (off a m r+1)*((off a m r+1)^2+16) ∧
    a ∣ 8*r+off a m r+5 ∧ 8 ∣ off a m r+5*(a+1) := by
  let z := off a m r+1
  let w := -8*r-4
  let k := 8*m-16*r-5
  have E : z-w=a*k := by dsimp [z,w,k,off];ring
  have G : w*(w^2+16) = -128*P r := by dsimp [w,P];ring
  obtain ⟨j,J⟩ := hp
  constructor
  · refine ⟨k*(z^2+z*w+w^2+16)-128*j,?_⟩
    change z*(z^2+16)=_
    calc
      _ = (z-w)*(z^2+z*w+w^2+16)+w*(w^2+16) := by ring
      _ = _ := by rw [E,G,J];ring
  · exact ⟨⟨k,by dsimp [k,off];ring⟩,⟨a*m-(2*a+1)*r,by unfold off;ring⟩⟩
theorem offsetClose (a u : ℤ) (h n A D T RN : ℝ) (ha : A=(a:ℝ)+1) (A0 : 0<A) (h0 : 0<h)
    (N : n=A*h) (T0 : 0<T) (tie : RN*T=1)
    (db : |n*(1-1/T)-3/2|≤D/h)
    (nb : |n*(1-RN)-4*(1-(u:ℝ)/A)|≤31/n+9/A^4) :
    |((8*u-5*(a+1):ℤ):ℝ)|≤(2*D*A+62)/h+18/A^3 := by
  have R : RN=1/T := (eq_div_iff T0.ne').mpr tie
  rw [← R] at db
  let c:=1-(u:ℝ)/A
  have L : |4*c-3/2|≤31/n+9/A^4+D/h := by
    calc _ = |-(n*(1-RN)-4*c)+(n*(1-RN)-3/2)| := by congr 1;ring
         _ ≤ |n*(1-RN)-4*c|+|n*(1-RN)-3/2| := by simpa only [abs_neg] using abs_add_le (-(n*(1-RN)-4*c)) (n*(1-RN)-3/2)
         _ ≤ _ := add_le_add nb db
  have ID : ((8*u-5*(a+1):ℤ):ℝ)=-(2*A)*(4*c-3/2) := by
    push_cast;dsimp [c];change _= -(2*A)*(4*(1-(u:ℝ)/A)-3/2)
    field_simp [A0.ne']
    rw [ha];ring
  rw [ID,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤2*A)]
  calc
    _ ≤ 2*A*(31/n+9/A^4+D/h) := mul_le_mul_of_nonneg_left L (by positivity)
    _ = _ := by rw [N];field_simp <;> ring
end GPQuarticExact
end

section
namespace GPQuarticExact
def K (v : ℤ) := ((v+1)*((v+1)^2+16)).natAbs
def cap (a : ℕ) (v : ℤ) := (a+1)*(82*(a+1)+62)/(v.natAbs-1)
def HighOK (a : ℕ) (v : ℤ) (w : ℕ×ℕ×ℕ) : Prop :=
  WitnessOK a (w.2.1%a) (cap a v) w ∧ (8*(w.2.1:ℤ)+v+5)%(a:ℤ)=0
instance (a : ℕ) (v : ℤ) (w : ℕ×ℕ×ℕ) : Decidable (HighOK a v w) := by
  unfold HighOK;infer_instance
theorem copEight (a : ℕ) (odd : a%2=1) : IsCoprime (a:ℤ) 8 := by
  have H : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  have E : (a:ℤ)=8*((a/8:ℕ):ℤ)+(a%8:ℕ) := by exact_mod_cast (show a=8*(a/8)+a%8 by omega)
  rcases H with h|h|h|h <;> rw [h] at E <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] at E
  · exact ⟨1,-((a/8:ℕ):ℤ),by linarith⟩
  · exact ⟨3,-3*((a/8:ℕ):ℤ)-1,by linarith⟩
  · exact ⟨5,-5*((a/8:ℕ):ℤ)-3,by linarith⟩
  · exact ⟨7,-7*((a/8:ℕ):ℤ)-6,by linarith⟩
theorem highExcludes (a r : ℕ) (v : ℤ) (w : ℕ×ℕ×ℕ) (h : HighOK a v w)
    (odd : a%2=1) (hr : r≤cap a v) (fz : (a:ℤ)^8 ∣ Z a r)
    (lin : (a:ℤ) ∣ 8*(r:ℤ)+v+5) : False := by
  rcases h with ⟨W,S⟩
  have s := Int.dvd_of_emod_eq_zero S
  have M := dvd_sub lin s
  rw [show 8*(r:ℤ)+v+5-(8*(w.2.1:ℤ)+v+5)=8*((r:ℤ)-w.2.1) by ring] at M
  have D : (a:ℤ) ∣ (r:ℤ)-w.2.1 := (copEight a odd).dvd_of_dvd_mul_left M
  have MD : w.2.1 ≡ r [MOD a] := Nat.modEq_iff_dvd.mpr D
  exact rulesOut a _ _ r w W MD.symm hr fz
def HighRow (a : ℕ) (v : ℤ) (l : List (ℕ×ℕ×ℕ)) : Prop :=
  7≤a → a%2=1 → (v+5*((a:ℤ)+1))%8=0 → ∃ k : Fin l.length, HighOK a v (l.get k)
instance (a : ℕ) (v : ℤ) (l : List (ℕ×ℕ×ℕ)) : Decidable (HighRow a v l) := by
  unfold HighRow;infer_instance
end GPQuarticExact
end

section
namespace GPQuarticCert
theorem weightBound (a H j Q : ℝ) (ha : 101≤a) (hH : 100≤H)
    (hj : j*a≤5*H^3) (hQ : Q≤27*a^2*H^2) (hdiv : a^4≤128*j+Q) : a<6*H := by
  by_contra! hbig
  have ap : 0<a := by linarith
  have HP : 0<H := by linarith
  have ac : 107≤a^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤101) ha]
  have aa : 640*H≤a^3 := by nlinarith only [mul_le_mul_of_nonneg_right ac ap.le,hbig,HP]
  have a5 : a^5≤28*a^3*H^2 := by
    have H1 := mul_le_mul_of_nonneg_right hdiv ap.le
    have H2 := mul_le_mul_of_nonneg_right hQ ap.le
    have H3 := mul_le_mul_of_nonneg_right aa (sq_nonneg H)
    nlinarith only [H1,H2,H3,hj]
  have a2 : a^2≤28*H^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos ap 3)
    nlinarith only [a5]
  have lo := mul_self_le_mul_self (show 0≤6*H by positivity) hbig
  nlinarith only [a2,lo,sq_pos_of_pos HP]
theorem Qsize (a H r : ℝ) (ha : 101≤a) (hH : 100≤H) (hr : 0≤r) (rd : r≤(a+1)*H) :
    26*r^2+50*r+21≤27*a^2*H^2 := by
  let V:=a*H
  have HP : 0<H := by linarith
  have ap : 0<a := by linarith
  have Vmin : 10100≤V := by
    dsimp [V];nlinarith only [mul_le_mul ha hH (by norm_num : (0:ℝ)≤100) ap.le]
  have pv : 0<V := by linarith
  have rV : r≤(102/101)*V := by
    have A : a+1≤(102/101)*a := by linarith
    dsimp [V];nlinarith only [rd,mul_le_mul_of_nonneg_right A HP.le]
  have sV := mul_self_le_mul_self hr rV
  have V2 := mul_le_mul_of_nonneg_right Vmin pv.le
  have V3 := mul_self_le_mul_self (by norm_num : (0:ℝ)≤10100) Vmin
  change _≤27*a^2*H^2
  have bound : 26*r^2+50*r+21≤27*V^2 := by nlinarith only [rV,sV,V2,V3]
  calc _ ≤ 27*V^2 := bound
       _ = _ := by dsimp [V];ring
theorem Jsize (a H r j : ℝ) (ha : 101≤a) (hH : 0≤H) (hr : 0≤r) (rd : r+1≤(a+1)*H)
    (dig : j*a^4=(r+1)^4-r^4) : j*a≤5*H^3 := by
  have ap : 0<a := by linarith
  have A : a+1≤(102/101)*a := by linarith
  have rA : r+1≤((102/101)*a)*H := rd.trans (mul_le_mul_of_nonneg_right A hH)
  have V := pow_le_pow_left₀ (show 0≤r+1 by linarith) rA 3
  have W : j*a^4≤4*(r+1)^3 := by rw [dig];nlinarith only [hr,sq_nonneg r]
  apply le_of_mul_le_mul_right _ (pow_pos ap 3)
  nlinarith only [W,V,mul_nonneg (pow_pos ap 3).le (pow_nonneg hH 3)]
end GPQuarticCert
end

section
namespace GPQuarticExact
theorem digitWeight (a r j : ℕ) (H : ℝ) (ha : 101≤a) (hh : 100≤H)
    (hr : (r:ℝ)+1≤((a:ℝ)+1)*H) (d : P r=(a:ℤ)^4*j) (q : (a:ℤ)^4∣128*(j:ℤ)-Q r) : (a:ℝ)<6*H := by
  have E : 128*(j:ℤ) ≠ Q r := by
    unfold Q
    omega
  have qp : (0:ℤ)≤Q r := by unfold Q;positivity
  have B : (a:ℤ)^4≤128*(j:ℤ)+Q r := by
    rcases lt_or_gt_of_ne E with h|h
    · have dd : (a:ℤ)^4 ∣ Q r-128*(j:ℤ) := by simpa only [neg_sub] using dvd_neg.mpr q
      have V := Int.le_of_dvd (sub_pos.mpr h) dd
      linarith [show (0:ℤ)≤j from (Int.ofNat_zero_le _)]
    · have V := Int.le_of_dvd (sub_pos.mpr h) q
      linarith
  have B' : (a:ℝ)^4≤128*(j:ℝ)+(26*(r:ℝ)^2+50*r+21) := by
    unfold Q at B; exact_mod_cast B
  have J : (j:ℝ)*(a:ℝ)^4=((r:ℝ)+1)^4-r^4 := by
    unfold P at d;rw [mul_comm];exact_mod_cast d.symm
  have A : (101:ℝ)≤a := by exact_mod_cast ha
  have R : (r:ℝ)≤((a:ℝ)+1)*H := by linarith
  exact GPQuarticCert.weightBound a H j _ A hh
    (GPQuarticCert.Jsize a H r j A (by linarith) (Nat.cast_nonneg _) hr J)
    (GPQuarticCert.Qsize a H r A hh (Nat.cast_nonneg _) R) B'
theorem highCoarse (a : ℕ) (h : ℝ) (hh : 100≤h) (small : 101≤a → (a:ℝ)<6*h) :
    ((a:ℝ)+1)/h≤601/100 := by
  have H : 0<h := by linarith
  by_cases ha : 101≤a
  · have S := small ha
    apply (div_le_iff₀ H).mpr
    linarith
  · have B : (a:ℝ)≤100 := by exact_mod_cast (show a≤100 by omega)
    exact (div_le_iff₀ H).mpr (by linarith)
theorem offsetBound (a : ℕ) (v : ℤ) (h : ℝ) (ha : 7≤a) (hh : 100≤h) (A : ((a:ℝ)+1)/h≤601/100)
    (V : |(v:ℝ)|≤(82*((a:ℝ)+1)+62)/h+18/((a:ℝ)+1)^3) : |v|<494 := by
  have P : 0<h := by linarith
  have A0 : (8:ℝ)≤(a:ℝ)+1 := by exact_mod_cast (show 8≤a+1 by omega)
  have D : (512:ℝ)≤((a:ℝ)+1)^3 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) A0 3]
  have z := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤18) (by norm_num : (0:ℝ)<512) D
  have k := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤62) (by norm_num : (0:ℝ)<100) hh
  have eq : (82*((a:ℝ)+1)+62)/h=82*(((a:ℝ)+1)/h)+62/h := by ring
  rw [eq] at V
  have R : |(v:ℝ)|<494 := by linarith
  exact_mod_cast R
end GPQuarticExact
end

section
namespace GPQuarticExact
theorem absCast (v : ℤ) : (v.natAbs:ℝ)=|(v:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]
theorem scaleCap (a r : ℕ) (v : ℤ) (h : ℝ) (ha : 7≤a) (hh : 100≤h)
    (n : (r:ℝ)+1=((a:ℝ)+1)*h) (large : 2≤v.natAbs)
    (V : |(v:ℝ)|≤(82*((a:ℝ)+1)+62)/h+18/((a:ℝ)+1)^3) : r≤cap a v := by
  have H : 0<h := by linarith
  have A : (8:ℝ)≤(a:ℝ)+1 := by exact_mod_cast (show 8≤a+1 by omega)
  have D : (512:ℝ)≤((a:ℝ)+1)^3 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) A 3]
  have e : 18/((a:ℝ)+1)^3≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have c : ((v.natAbs:ℝ)-1)*h≤82*((a:ℝ)+1)+62 := (le_div_iff₀ H).mp (by rw [absCast]; linarith)
  have capR : ((v.natAbs:ℝ)-1)*((r:ℝ)+1)≤((a:ℝ)+1)*(82*((a:ℝ)+1)+62) := by
    rw [n]
    nlinarith only [mul_le_mul_of_nonneg_left c (show 0≤(a:ℝ)+1 by positivity)]
  have C : (v.natAbs-1)*(r+1)≤(a+1)*(82*(a+1)+62) := by
    have realBound : (((v.natAbs-1)*(r+1):ℕ):ℝ)≤(((a+1)*(82*(a+1)+62):ℕ):ℝ) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 1≤v.natAbs),Nat.cast_one,Nat.cast_ofNat] using capR
    exact_mod_cast realBound
  unfold cap
  apply (Nat.le_div_iff_mul_le (by omega : 0<v.natAbs-1)).mpr
  calc r*(v.natAbs-1) = (v.natAbs-1)*r := Nat.mul_comm _ _
       _ ≤ (v.natAbs-1)*(r+1) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ _ := C
theorem indexOfEven (v : ℤ) (even : v%2=0) (bound : |v|<494) :
    ∃ i : ℕ, i≤492 ∧ 2*(i:ℤ)-492=v := by
  have B := abs_lt.mp bound
  refine ⟨((v+492)/2).toNat,?_,?_⟩ <;> omega
theorem zeroImpossible (a : ℕ) (ha : 7≤a) (d : (a:ℤ) ∣ (17:ℤ))
    (e : 8 ∣ 5*((a:ℤ)+1)) : False := by
  have D : a∣17 := by exact_mod_cast d
  have PA : a=1 ∨ a=17 := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp D
  rcases PA with H|rfl
  · omega
  · norm_num at e
end GPQuarticExact
end

section
namespace GPQuarticExact
def pnat (s : ℕ) := ((4*s+6)*s+4)*s+1
def roots (a : ℕ) := (List.range a).filter (fun s => pnat s % a == 0)
def lowFast (a : ℕ) (l : List (ℕ×ℕ×ℕ)) : Bool :=
  (roots a == l.map (fun w=>w.2.1%a)) &&
  l.all (fun w=>decide (WitnessOK a (w.2.1%a) (100*(a+1)-1) w))
theorem lowFastSound (a : ℕ) (l : List (ℕ×ℕ×ℕ)) (ok : lowFast a l=true) : LowTest a l := by
  simp only [lowFast,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  intro i hi
  have E : (pnat i.val:ℤ)=P i.val := by dsimp [pnat,P];push_cast;ring
  have mod : pnat i.val % a=0 := by
    have H : ((pnat i.val%a:ℕ):ℤ)=0 := by rw [Int.natCast_mod,E];exact hi
    exact_mod_cast H
  have H : i.val∈roots a := by
    unfold roots
    exact List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,by simpa using mod⟩
  rw [ok.1] at H
  obtain ⟨w,W,hw⟩:=List.mem_map.mp H
  obtain ⟨k,Ew⟩:=List.mem_iff_get.mp W
  refine ⟨k,?_⟩;rw [Ew,←hw];exact ok.2 w W
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage00 (a : ℕ) (lo : 7≤a) (hi : a≤161) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 7 => [(4,1200,4)]
    | 9 => [(4,3280,5)]
    | 11 => [(4,7320,8)]
    | 13 => [(5,285729,10),(4,14280,6),(3,2077,10)]
    | 15 => [(4,18346,14),(3,1687,2),(3,1903,14)]
    | 17 => [(4,69774,16),(3,2456,2),(3,3920,16)]
    | 19 => [(3,3429,15)]
    | 21 => [(3,4630,11)]
    | 23 => [(3,6083,16)]
    | 25 => [(3,7278,4),(3,7812,17),(3,8346,4)]
    | 27 => [(3,9841,23)]
    | 29 => [(3,19322,6),(3,12194,17),(3,5066,6)]
    | 31 => [(3,14895,8)]
    | 33 => [(3,17968,8)]
    | 35 => [(3,8403,4),(3,21437,32),(3,34471,4)]
    | 37 => [(3,30059,25),(3,25326,24),(3,20593,25)]
    | 39 => [(3,35032,23),(3,29659,32),(3,24286,23)]
    | 41 => [(3,63226,4),(3,34460,33),(3,5694,4)]
    | 43 => [(3,39753,42)]
    | 45 => [(3,12028,14),(3,45562,32),(3,79096,14)]
    | 47 => [(3,51911,18)]
    | 49 => [(3,58824,18)]
    | 51 => [(3,97267,50),(3,66325,2),(3,35383,50)]
    | 53 => [(3,60643,6),(3,74438,41),(3,88233,6)]
    | 55 => [(3,135096,19),(3,83187,52),(3,31278,19)]
    | 57 => [(3,92596,53)]
    | 59 => [(3,102689,6)]
    | 61 => [(3,87784,5),(3,113490,51),(3,139196,5)]
    | 63 => [(3,125023,32)]
    | 65 => [(3,261562,62),(3,130721,19),(4,9082278,49),(3,268153,49),(3,137312,32),(4,13737721,49),(3,254971,49),(3,143903,19),(3,13062,62)]
    | 67 => [(3,150381,11)]
    | 69 => [(3,164254,62)]
    | 71 => [(3,178955,5)]
    | 73 => [(3,76882,71),(3,194508,4),(3,312134,71)]
    | 75 => [(4,3069778,29),(3,210937,17),(3,305221,29)]
    | 77 => [(3,228266,74)]
    | 79 => [(3,246519,50)]
    | 81 => [(3,265720,50)]
    | 83 => [(3,285893,24)]
    | 85 => [(3,531596,84),(3,464278,19),(3,231903,84),(3,539437,67),(3,307062,2),(3,74687,67),(3,382221,84),(3,149846,19),(3,82528,84)]
    | 87 => [(3,336379,35),(3,329251,17),(3,322123,35)]
    | 89 => [(3,180252,81),(3,352484,16),(3,524716,81)]
    | 91 => [(3,606252,88),(3,376785,32),(3,147318,88)]
    | 93 => [(3,402178,8)]
    | 95 => [(3,764778,34),(3,428687,72),(3,92596,34)]
    | 97 => [(4,32910003,61),(3,456336,72),(3,858897,61)]
    | 99 => [(3,485149,41)]
    | 101 => [(3,366978,43),(3,515150,15),(3,663322,43)]
    | 103 => [(3,546363,33)]
    | 105 => [(3,291721,74),(3,578812,32),(3,865903,74)]
    | 107 => [(3,612521,51)]
    | 109 => [(3,561475,43),(3,647514,23),(3,733553,43)]
    | 111 => [(2,12262,62),(3,683815,98),(3,1084306,62)]
    | 113 => [(3,505230,64),(3,721448,98),(3,937666,64)]
    | 115 => [(3,480596,39),(3,760437,62),(3,1040278,39)]
    | 117 => [(3,746860,23),(3,800806,32),(3,854752,23)]
    | 119 => [(3,642610,67),(3,842579,53),(3,1042548,67)]
    | 121 => [(3,885780,52)]
    | 123 => [(3,476752,86),(3,930433,74),(3,1384114,86)]
    | 125 => [(3,1116653,104),(3,976562,42),(3,836471,104)]
    | 127 => [(3,1024191,1)]
    | 129 => [(3,1073344,128)]
    | 131 => [(3,1124045,87)]
    | 133 => [(3,1176318,53)]
    | 135 => [(3,285403,104),(3,1230187,77),(3,2174971,104)]
    | 137 => [(3,2105434,99),(3,1285676,76),(2,15462,99)]
    | 139 => [(3,1342809,101)]
    | 141 => [(3,1401610,65)]
    | 143 => [(3,2888935,140),(3,1462103,19),(2,14822,140)]
    | 145 => [(3,2555778,64),(3,872937,122),(3,158528,104),(3,2238721,64),(3,1524312,17),(3,809903,64),(3,2890096,104),(3,2175687,122),(3,492846,64)]
    | 147 => [(3,1588261,116)]
    | 149 => [(3,1277429,110),(3,1653974,78),(3,2030519,110)]
    | 151 => [(3,1721475,105)]
    | 153 => [(3,168034,50),(3,1790788,104),(2,19237,50)]
    | 155 => [(3,342596,39),(3,1861937,132),(2,17778,39)]
    | 157 => [(3,3531622,111),(3,1934946,92),(2,17833,111)]
    | 159 => [(3,2293798,59),(3,2009839,41),(3,1725880,59)]
    | 161 => [(3,2086640,39)]
    | _ => []
  have cert : (List.range' 7 78 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 7 78 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-7)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage01 (a : ℕ) (lo : 163≤a) (hi : a≤227) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 163 => [(3,2165373,149)]
    | 165 => [(2,20146,74),(3,2246062,107),(3,197653,74)]
    | 167 => [(3,2328731,137)]
    | 169 => [(2,28441,101),(3,2413404,136),(3,999754,101)]
    | 171 => [(3,2500105,167)]
    | 173 => [(3,4017106,25),(3,2588858,123),(2,23308,25)]
    | 175 => [(3,522903,4),(3,2679687,67),(2,28346,4)]
    | 177 => [(3,2772616,65)]
    | 179 => [(3,2867669,7)]
    | 181 => [(3,1951008,111),(3,2964870,140),(3,3978732,111)]
    | 183 => [(3,4678816,5),(3,3064243,173),(3,1449670,5)]
    | 185 => [(3,1747528,24),(3,3870221,99),(3,3879687,62),(3,1033653,99),(3,3165812,172),(2,27321,99),(2,21962,62),(2,31428,99),(2,32171,24)]
    | 187 => [(3,3718148,118),(3,3269601,19),(2,23534,118)]
    | 189 => [(3,3375634,158)]
    | 191 => [(3,3483935,97)]
    | 193 => [(3,5291907,49),(3,3594528,95),(2,34699,49)]
    | 195 => [(2,27328,179),(3,4537903,149),(3,261562,62),(2,36553,179),(3,3707437,32),(3,6845971,179),(3,7153312,62),(2,25096,149),(3,6322846,179)]
    | 197 => [(2,38112,10),(3,3822686,177),(3,6792271,10)]
    | 199 => [(3,3940299,14)]
    | 201 => [(2,20200,11)]
    | 203 => [(3,7726246,151),(2,20604,46),(2,21045,151)]
    | 205 => [(2,34271,4),(3,2860221,74),(4,181474687,127),(3,6610721,4),(2,21012,197),(2,29228,4),(2,31287,127),(2,39503,74),(3,890278,4)]
    | 207 => [(2,21424,131)]
    | 209 => [(2,21840,129)]
    | 211 => [(2,22260,61)]
    | 213 => [(2,22684,5)]
    | 215 => [(3,3935596,214),(2,23112,42),(2,39753,214)]
    | 217 => [(2,23544,39)]
    | 219 => [(2,28921,71),(2,23980,77),(3,10426576,71)]
    | 221 => [(2,36250,84),(2,26751,101),(3,2590143,101),(3,10462233,36),(2,24420,19),(2,38581,36),(2,47270,101),(3,1926888,101),(3,3138414,84)]
    | 223 => [(2,24864,169)]
    | 225 => [(2,32278,104),(2,25312,167),(3,1992721,104)]
    | 227 => [(2,25764,94)]
    | _ => []
  have cert : (List.range' 163 33 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 163 33 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-163)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage02 (a : ℕ) (lo : 229≤a) (hi : a≤277) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 229 => [(3,3583903,212),(2,26220,34),(2,34525,212)]
    | 231 => [(2,26680,74)]
    | 233 => [(2,40586,81),(2,27144,71),(3,5605469,81)]
    | 235 => [(2,25403,159),(2,27612,112),(2,29821,159)]
    | 237 => [(2,28084,50)]
    | 239 => [(2,28560,211)]
    | 241 => [(3,1473562,16),(2,29040,209),(2,36543,16)]
    | 243 => [(2,29524,131)]
    | 245 => [(3,8411903,214),(2,30012,67),(2,51621,214)]
    | 247 => [(2,57579,205),(2,30504,110),(3,13913481,205)]
    | 249 => [(2,31000,107)]
    | 251 => [(2,31500,151)]
    | 253 => [(2,32004,85)]
    | 255 => [(2,42646,254),(2,55921,104),(3,1759846,254),(3,6066562,152),(2,32512,2),(2,45787,152),(2,60853,254),(3,464278,104),(3,2688403,254)]
    | 257 => [(2,31988,1),(2,33024,255),(2,34060,1)]
    | 259 => [(3,11477637,25),(2,33540,172),(2,60294,25)]
    | 261 => [(2,26932,122),(2,34060,104),(2,41188,122)]
    | 263 => [(2,34584,150)]
    | 265 => [(2,38171,59),(2,37921,94),(2,37671,59),(3,3335937,112),(2,35112,147),(2,34862,112),(2,32553,59),(2,32303,94),(2,32053,59)]
    | 267 => [(3,8984344,170),(2,35644,194),(2,69358,170)]
    | 269 => [(3,2828897,207),(2,36180,124),(2,65542,207)]
    | 271 => [(2,36720,36)]
    | 273 => [(3,14924101,179),(2,37264,32),(2,56227,179)]
    | 275 => [(2,74596,129),(2,37812,217),(3,19663528,129)]
    | 277 => [(3,18782924,66),(2,38364,145),(3,2471008,66)]
    | _ => []
  have cert : (List.range' 229 25 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 229 25 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-229)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage03 (a : ℕ) (lo : 279≤a) (hi : a≤321) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 279 => [(2,38920,194)]
    | 281 => [(2,76739,45),(2,39480,191),(3,15794421,45)]
    | 283 => [(2,40044,241)]
    | 285 => [(2,69853,224),(2,40612,167),(3,92596,224)]
    | 287 => [(2,53140,4),(2,41184,74),(2,29228,4)]
    | 289 => [(2,69774,254),(2,41760,70),(3,11873728,254)]
    | 291 => [(2,63184,158),(2,42340,266),(3,20937703,158)]
    | 293 => [(2,29670,198),(2,42924,190),(2,56178,198)]
    | 295 => [(2,81803,124),(2,43512,242),(3,1745721,124)]
    | 297 => [(2,44104,239)]
    | 299 => [(2,65860,62),(2,44700,292),(3,24072409,62)]
    | 301 => [(2,45300,214)]
    | 303 => [(3,663322,245),(2,45904,116),(2,71149,245)]
    | 305 => [(2,76621,249),(2,61396,234),(3,5813721,249),(3,8713062,127),(2,46512,112),(2,31287,127),(2,46853,249),(2,31628,234),(3,5132778,249)]
    | 307 => [(2,47124,12)]
    | 309 => [(2,47740,239)]
    | 311 => [(2,48360,294)]
    | 313 => [(2,52909,11),(2,48984,291),(2,45059,11)]
    | 315 => [(2,93271,284),(2,49612,32),(3,10126903,284)]
    | 317 => [(3,16411191,26),(2,50244,265),(2,69004,26)]
    | 319 => [(2,62254,151),(2,50880,162),(2,39506,151)]
    | 321 => [(2,51520,158)]
    | _ => []
  have cert : (List.range' 279 22 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 279 22 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-279)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage04 (a : ℕ) (lo : 323≤a) (hi : a≤359) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 323 => [(2,79600,186),(2,52164,53),(3,24750701,186)]
    | 325 => [(2,99153,179),(2,55312,192),(3,18805221,279),(2,104153,179),(2,52812,292),(3,4648971,179),(2,101653,279),(2,50312,192),(3,32961471,179)]
    | 327 => [(2,62473,152),(2,53464,23),(2,44455,152)]
    | 329 => [(2,54120,18)]
    | 331 => [(2,54780,75)]
    | 333 => [(2,86305,284),(2,55444,320),(3,31738837,284)]
    | 335 => [(3,20903028,279),(2,56112,212),(2,83046,279)]
    | 337 => [(2,41208,233),(2,56784,208),(2,72360,233)]
    | 339 => [(2,58315,290),(2,57460,98),(2,56605,290)]
    | 341 => [(2,58140,8)]
    | 343 => [(2,58824,67)]
    | 345 => [(2,88078,269),(2,59512,62),(3,12647596,269)]
    | 347 => [(2,60204,122)]
    | 349 => [(3,31587398,334),(2,60900,30),(2,80861,334)]
    | 351 => [(2,115546,23),(2,61600,266),(3,24771055,23)]
    | 353 => [(2,106055,222),(2,62304,262),(3,30049322,222)]
    | 355 => [(2,57971,289),(2,63012,147),(2,68053,289)]
    | 357 => [(2,47848,305),(2,63724,53),(2,79600,305)]
    | 359 => [(2,64440,115)]
    | _ => []
  have cert : (List.range' 323 19 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 323 19 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-323)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage05 (a : ℕ) (lo : 361≤a) (hi : a≤393) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 361 => [(2,65160,110)]
    | 363 => [(2,65884,173)]
    | 365 => [(2,71553,144),(2,45296,4),(3,16415596,144),(3,32989562,217),(2,66612,77),(2,50237,217),(2,104303,144),(2,87928,4),(2,61671,144)]
    | 367 => [(2,67344,324)]
    | 369 => [(3,7920220,86),(2,68080,320),(2,113278,86)]
    | 371 => [(3,24801815,165),(2,68820,200),(2,111205,165)]
    | 373 => [(3,1457818,322),(2,69564,102),(2,72600,322)]
    | 375 => [(2,116653,104),(2,70312,167),(3,49664596,104)]
    | 377 => [(3,28881642,296),(2,113955,75),(3,34808169,6),(3,12847936,296),(2,71064,162),(2,85802,296),(3,18774463,6),(3,32717843,75),(2,112673,296)]
    | 379 => [(2,71820,228)]
    | 381 => [(2,72580,128)]
    | 383 => [(2,73344,3)]
    | 385 => [(2,97828,74),(2,74112,382),(2,50396,74)]
    | 387 => [(2,74884,257)]
    | 389 => [(3,19673732,117),(2,75660,155),(2,149318,117)]
    | 391 => [(2,57925,16),(2,76440,223),(2,94955,16)]
    | 393 => [(2,77224,218)]
    | _ => []
  have cert : (List.range' 361 17 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 361 17 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-361)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage06 (a : ℕ) (lo : 395≤a) (hi : a≤425) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 395 => [(2,84253,129),(2,78012,287),(2,71771,129)]
    | 397 => [(2,141363,107),(2,78804,183),(3,48402208,107)]
    | 399 => [(2,79600,53)]
    | 401 => [(2,78385,177),(2,80400,47),(2,82415,177)]
    | 403 => [(3,1146953,101),(2,81204,318),(2,152318,101)]
    | 405 => [(3,19397596,374),(2,82012,212),(2,121378,374)]
    | 407 => [(2,95771,173),(2,82824,283),(2,69877,173)]
    | 409 => [(2,145675,270),(2,83640,278),(3,58068112,270)]
    | 411 => [(3,28750801,236),(2,84460,350),(2,134689,236)]
    | 413 => [(2,85284,242)]
    | 415 => [(2,127446,24),(2,86112,107),(2,44778,24)]
    | 417 => [(2,86944,101)]
    | 419 => [(2,87780,383)]
    | 421 => [(2,94739,74),(2,88620,273),(2,82501,74)]
    | 423 => [(2,89464,347)]
    | 425 => [(2,154778,254),(2,105937,67),(3,26789596,254),(2,139153,104),(2,90312,342),(3,22258346,104),(2,123528,254),(2,74687,67),(3,17727096,254)]
    | _ => []
  have cert : (List.range' 395 16 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 395 16 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-395)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage07 (a : ℕ) (lo : 427≤a) (hi : a≤453) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 427 => [(3,59102844,249),(2,91164,417),(2,154080,249)]
    | 429 => [(2,66973,140),(2,92020,305),(2,117067,140)]
    | 431 => [(2,92880,165)]
    | 433 => [(3,58524369,137),(2,93744,159),(2,159687,137)]
    | 435 => [(3,40505062,122),(3,6255778,104),(3,76708471,209),(2,94171,209),(2,94612,17),(2,95053,209),(2,116878,209),(2,177871,104),(2,178312,122)]
    | 437 => [(2,95484,338)]
    | 439 => [(2,96360,415)]
    | 441 => [(2,97240,410)]
    | 443 => [(2,98124,45)]
    | 445 => [(2,61437,437),(2,168271,259),(2,93121,259),(2,67328,194),(2,99012,372),(2,130696,194),(2,104903,259),(3,73497028,259),(2,136587,437)]
    | 447 => [(2,189580,110),(2,99904,227),(3,54957703,110)]
    | 449 => [(2,176041,114),(2,100800,221),(3,86109186,114)]
    | 451 => [(3,38394691,250),(2,101700,74),(2,48097,250)]
    | 453 => [(2,102604,407)]
    | _ => []
  have cert : (List.range' 427 14 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 427 14 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-427)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage08 (a : ℕ) (lo : 455≤a) (hi : a≤481) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 455 => [(2,183921,179),(3,50112471,214),(3,13711596,179),(3,83499062,452),(2,103512,32),(2,139037,452),(2,159078,179),(2,194603,214),(3,7683028,179)]
    | 457 => [(3,93992615,216),(2,104424,25),(2,198283,216)]
    | 459 => [(2,168034,50),(2,105340,104),(3,92952967,50)]
    | 461 => [(2,78576,9),(2,106260,443),(2,133944,9)]
    | 463 => [(2,107184,293)]
    | 465 => [(3,59924596,194),(2,108112,287),(2,185953,194)]
    | 467 => [(2,109044,135)]
    | 469 => [(2,109980,11)]
    | 471 => [(2,204007,425),(2,110920,92),(3,31297414,425)]
    | 473 => [(2,111864,85)]
    | 475 => [(2,87903,129),(2,112812,167),(2,137721,129)]
    | 477 => [(2,209020,59),(2,113764,41),(3,2293798,59)]
    | 479 => [(2,114720,363)]
    | 481 => [(2,123151,62),(2,124637,136),(2,141065,62),(3,53312282,283),(2,115680,357),(2,132108,283),(2,90295,62),(2,106723,136),(2,108209,62)]
    | _ => []
  have cert : (List.range' 455 14 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 455 14 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-455)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage09 (a : ℕ) (lo : 483≤a) (hi : a≤507) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 483 => [(2,116644,200)]
    | 485 => [(2,223137,352),(2,108203,169),(3,35540471,449),(2,232546,449),(2,117612,72),(3,43754528,449),(2,213728,449),(2,127021,169),(3,96689562,352)]
    | 487 => [(2,118584,156)]
    | 489 => [(2,119560,149)]
    | 491 => [(2,120540,234)]
    | 493 => [(3,994882,325),(2,116919,441),(2,162292,441),(2,224967,220),(2,121524,104),(3,65155213,220),(2,80756,441),(2,126129,441),(2,220362,325)]
    | 495 => [(3,45118903,239),(2,122512,437),(2,210721,239)]
    | 497 => [(2,123504,431)]
    | 499 => [(2,124500,269)]
    | 501 => [(2,125500,137)]
    | 503 => [(2,126504,224)]
    | 505 => [(3,96184971,144),(2,219321,419),(2,143071,144),(2,203762,447),(2,127512,217),(2,51262,447),(2,111953,144),(3,106636153,419),(2,214478,144)]
    | 507 => [(2,114124,101),(2,128524,305),(2,142924,101)]
    | _ => []
  have cert : (List.range' 483 13 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 483 13 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-483)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage10 (a : ℕ) (lo : 509≤a) (hi : a≤531) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 509 => [(2,211385,169),(2,129540,171),(3,13519907,169)]
    | 511 => [(2,216212,144),(2,130560,4),(3,80992418,144)]
    | 513 => [(2,131584,509)]
    | 515 => [(2,143221,239),(2,132612,342),(2,122003,239)]
    | 517 => [(2,133644,206)]
    | 519 => [(2,66478,371),(2,134680,296),(2,202882,371)]
    | 521 => [(2,123073,116),(2,135720,289),(2,148367,116)]
    | 523 => [(2,136764,380)]
    | 525 => [(3,54116653,179),(2,137812,242),(2,181471,179)]
    | 527 => [(2,265716,101),(2,138864,70),(3,83608441,101)]
    | 529 => [(2,139920,62)]
    | 531 => [(2,140980,419)]
    | _ => []
  have cert : (List.range' 509 12 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 509 12 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-509)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage11 (a : ℕ) (lo : 533≤a) (hi : a≤555) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 533 => [(2,239353,127),(2,177534,45),(3,66503070,127),(3,94042704,361),(2,142044,279),(2,274843,361),(2,257844,127),(2,106554,45),(3,103169042,127)]
    | 535 => [(2,246153,479),(2,143112,372),(3,31238596,479)]
    | 537 => [(2,144184,365)]
    | 539 => [(2,145260,459)]
    | 541 => [(2,111149,112),(2,146340,317),(2,181531,112)]
    | 543 => [(3,150194533,473),(2,147424,140),(2,178456,473)]
    | 545 => [(2,157521,479),(3,157432062,152),(2,279203,459),(3,119876221,479),(2,148512,132),(2,121878,479),(3,43383471,459),(2,288212,152),(2,139503,479)]
    | 547 => [(2,149604,500)]
    | 549 => [(2,258268,5),(2,150700,356),(3,44349079,5)]
    | 551 => [(2,100899,528),(2,151800,452),(2,202701,528)]
    | 553 => [(2,152904,445)]
    | 555 => [(3,168501937,62),(2,246478,284),(2,271003,284),(2,203296,209),(2,154012,542),(2,104728,209),(3,124171096,284),(2,61546,284),(2,295762,62)]
    | _ => []
  have cert : (List.range' 533 12 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 533 12 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-533)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage12 (a : ℕ) (lo : 557≤a) (hi : a≤577) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 557 => [(3,137649958,359),(2,155124,396),(2,100597,359)]
    | 559 => [(2,306009,257),(2,156240,214),(3,105625049,257)]
    | 561 => [(3,173737426,305),(2,157360,206),(2,303286,305)]
    | 563 => [(2,158484,22)]
    | 565 => [(2,224312,177),(2,300071,324),(3,139455778,64),(3,85636153,64),(2,159612,437),(2,235371,64),(3,40906346,64),(3,22364903,324),(2,94912,177)]
    | 567 => [(2,160744,536)]
    | 569 => [(2,164682,20),(2,161880,529),(2,159078,20)]
    | 571 => [(2,163020,58)]
    | 573 => [(2,164164,479)]
    | 575 => [(2,312903,154),(2,165312,292),(3,62836471,154)]
    | 577 => [(2,162990,435),(2,166464,284),(2,169938,435)]
    | _ => []
  have cert : (List.range' 557 11 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 557 11 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-557)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem lowPage13 (a : ℕ) (lo : 579≤a) (hi : a≤599) (odd : a%2=1) : ∃ l, LowTest a l := by
  let tab : ℕ → List (ℕ×ℕ×ℕ)
    | 579 => [(2,300541,242),(2,167620,95),(3,73787719,242)]
    | 581 => [(2,168780,522)]
    | 583 => [(2,195475,536),(2,169944,41),(2,144413,536)]
    | 585 => [(2,88978,149),(3,193048312,257),(3,35982346,374),(2,226678,374),(2,171112,32),(2,115546,374),(2,293503,374),(2,308812,257),(2,253246,149)]
    | 587 => [(2,172284,133)]
    | 589 => [(2,173460,566)]
    | 591 => [(2,309775,404),(2,174640,374),(3,29728390,404)]
    | 593 => [(2,290015,410),(2,175824,366),(2,61633,410)]
    | 595 => [(3,161132653,424),(2,261978,529),(3,162817812,67),(3,46141903,424),(2,177012,172),(2,235371,424),(3,47827062,67),(2,92046,529),(2,302746,424)]
    | 597 => [(2,178204,14)]
    | 599 => [(2,179400,117)]
    | _ => []
  have cert : (List.range' 579 11 2).all (fun u=>lowFast u (tab u))=true := by decide
  have ar : a∈List.range' 579 11 2 := by
    apply List.mem_range'.mpr
    exact ⟨(a-579)/2,by omega,by omega⟩
  exact ⟨tab a,lowFastSound a (tab a) (List.all_eq_true.mp cert a ar)⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
theorem lowAll (a : ℕ) (lo : 7≤a) (hi : a<600) (odd : a%2=1) : ∃ l, LowTest a l := by
  by_cases cut0 : a≤161
  · exact lowPage00 a (by omega) cut0 odd
  by_cases cut1 : a≤227
  · exact lowPage01 a (by omega) cut1 odd
  by_cases cut2 : a≤277
  · exact lowPage02 a (by omega) cut2 odd
  by_cases cut3 : a≤321
  · exact lowPage03 a (by omega) cut3 odd
  by_cases cut4 : a≤359
  · exact lowPage04 a (by omega) cut4 odd
  by_cases cut5 : a≤393
  · exact lowPage05 a (by omega) cut5 odd
  by_cases cut6 : a≤425
  · exact lowPage06 a (by omega) cut6 odd
  by_cases cut7 : a≤453
  · exact lowPage07 a (by omega) cut7 odd
  by_cases cut8 : a≤481
  · exact lowPage08 a (by omega) cut8 odd
  by_cases cut9 : a≤507
  · exact lowPage09 a (by omega) cut9 odd
  by_cases cut10 : a≤531
  · exact lowPage10 a (by omega) cut10 odd
  by_cases cut11 : a≤555
  · exact lowPage11 a (by omega) cut11 odd
  by_cases cut12 : a≤577
  · exact lowPage12 a (by omega) cut12 odd
  exact lowPage13 a (by omega) (by omega) odd
end GPQuarticExact
end

section
namespace GPQuarticExact
def parts : List ℕ → List ℕ
  | [] => [1]
  | p::l => let s:=parts l; s++s.map (p*·)
theorem listed (a : ℕ) (ps : List ℕ) (h : ∀p∈ps,p.Prime) (d : a∣ps.prod) : a∈parts ps := by
  induction ps generalizing a with
  | nil =>
    have : a=1 := Nat.dvd_one.mp (by simpa using d)
    simp [parts,this]
  | cons p l ih =>
    have P := h p (by simp)
    have H : ∀q∈l,q.Prime := fun q hq => h q (by simp [hq])
    change a∣p*l.prod at d
    by_cases D : p∣a
    · obtain ⟨b,rfl⟩ := D
      have B : b∣l.prod := (Nat.mul_dvd_mul_iff_left P.pos).mp d
      have L := ih b H B
      exact List.mem_append_right _ (List.mem_map.mpr ⟨b,L,rfl⟩)
    · have C := (P.coprime_iff_not_dvd.mpr D).symm
      have B : a∣l.prod := C.dvd_of_dvd_mul_left d
      exact List.mem_append_left _ (ih a H B)
def Cover (v : ℤ) (ps : List ℕ) (l : List (ℕ×ℕ×ℕ)) : Prop :=
  ps.prod=K v ∧ (∀p∈ps,Nat.Prime p) ∧ (∀a∈parts ps,HighRow a v l)
instance (v : ℤ) (ps : List ℕ) (l : List (ℕ×ℕ×ℕ)) : Decidable (Cover v ps l) := by
  unfold Cover;infer_instance
theorem coverSelect (a : ℕ) (v : ℤ) (ps : List ℕ) (l : List (ℕ×ℕ×ℕ)) (cert : Cover v ps l)
    (d : a ∣ K v) : HighRow a v l := by
  obtain ⟨mul,prime,cover⟩ := cert
  exact cover a (listed a ps prime (mul.symm ▸ d))
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage00 (i : ℕ) (lo : 0 ≤ i) (hi : i≤20) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 0 => ([53,491,4549],[(2,120540,234),(2,10157713352458895,47368968)])
    | 1 => ([3,163,239137],[(2,119560,149),(2,33731559272,210179),(2,4683894404664217,3797234)])
    | 2 => ([5,13,41,89,487],[(2,118584,156),(3,6495735530068,6974),(3,8828977351971,9409),(2,1349847363,14766),(2,376778176096,705819),(2,884299202393,1185027),(2,1911901962396,2225259),(2,8407354934891871,114917059)])
    | 3 => ([5,97,235241],[(2,117612,72),(2,733881788837,1022747),(2,2818838239313762,75123662)])
    | 4 => ([3,5,7,23,29,1609],[(3,8403,4),(3,1040278,39),(2,21045,151),(2,95053,209),(2,116644,200),(2,439863,499),(2,5992177,1565),(2,2908127778,35354),(3,169190335077403,57194),(2,27696663353,51444),(2,28279161578,305666),(2,300435276703,445649),(3,101045737173042805,643556),(2,502919426356,865598),(2,7294628632856953,62038169)])
    | 5 => ([13,37,401,577],[(2,82415,177),(2,115680,357),(2,162990,435),(2,10958992167,47495),(2,16521098757,44287),(2,47090639537,225465),(2,5669834781688889,102081544)])
    | 6 => ([269,479,853],[(2,114720,363),(3,356725705940954387651673,58899640)])
    | 7 => ([3,3,5,17,53,2677],[(3,79096,14),(3,74438,41),(3,531596,84),(2,113764,41),(3,200736346,509),(2,667137,730),(2,1403811,2311),(3,166758393154,4334),(2,309555958,13019),(2,1577996191,2311),(3,66362522555610031,229856),(2,394615310196,334259),(2,26563898919496,4590689),(2,56759226160996,6009499),(2,7037918884395796,30129269)])
    | 8 => ([5,5,13,17,19,1021],[(3,3429,15),(3,24750701,186),(2,112812,167),(2,789687,452),(3,140984601562,7292),(2,226522987,20212),(2,6930717162,23822),(3,63601826795353,217812),(2,1305238860612,1284757),(2,5981782425439,4252804),(2,13422781532812,4000617),(2,2358609466014687,98570742)])
    | 9 => ([5,11,43,73,613],[(3,76882,71),(2,111864,85),(2,2431753,874),(2,744458247,27519),(2,26400204003,874),(3,2471573937035058278,1018454),(2,7467748839183253,74955449)])
    | 10 => ([3,61,157,3637],[(3,1449670,5),(2,110920,92),(2,78999790,4049),(2,4961043386815108,17832623)])
    | 11 => ([7,67,219977],[(2,109980,11),(2,2097057698119583,69946671)])
    | 12 => ([5,181,241,467],[(2,109044,135),(2,11589794682,11343),(2,36801101171,31424),(2,8999108313119896,26234794)])
    | 13 => ([3,5,31,101,2141],[(2,108112,287),(2,203762,447),(3,618312845506,7820),(2,80163112,8472),(3,3931141545958189,106958),(2,11507778445,68420),(2,2219108899312462,15637772)])
    | 14 => ([5,53,463,809],[(2,107184,293),(2,3162264303,22054),(2,78028065125,11405),(2,9614446107873828,64436929)])
    | 15 => ([13,461,16349],[(3,2077,10),(2,106260,443),(2,237393668,7472),(2,2547639297110242,59730369)])
    | 16 => ([3,3,3,17,109,1933],[(3,9841,23),(3,66325,2),(2,105340,104),(2,307458148765,46913),(2,10295933955790,1943186),(2,77818030411279,8896187),(2,7583158751809864,30387281)])
    | 17 => ([5,37,457,1129],[(2,27321,99),(2,104424,25),(2,726427,957),(2,1723735221,16934),(2,20278990096,26924),(3,131918369381522669,346431),(2,3334291181615071,862384)])
    | 18 => ([5,7,13,207041],[(4,1200,4),(2,103512,32),(2,1161567841864,1294815),(2,8018513597386337,67962017)])
    | 19 => ([3,5,5,151,8209],[(2,102604,407),(2,28011028,11279),(2,704511828,40564),(2,11137327449250,2092814),(3,793859350027622809757278,76466354)])
    | 20 => ([11,41,203417],[(4,7320,8),(2,101700,74),(2,3781766766134,947955),(2,2402036850816685,77025913)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit151 : Nat.Prime 151 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit163 : Nat.Prime 163 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit241 : Nat.Prime 241 := by norm_num
  have lit269 : Nat.Prime 269 := by norm_num
  have lit401 : Nat.Prime 401 := by norm_num
  have lit457 : Nat.Prime 457 := by norm_num
  have lit461 : Nat.Prime 461 := by norm_num
  have lit463 : Nat.Prime 463 := by norm_num
  have lit467 : Nat.Prime 467 := by norm_num
  have lit479 : Nat.Prime 479 := by norm_num
  have lit487 : Nat.Prime 487 := by norm_num
  have lit491 : Nat.Prime 491 := by norm_num
  have lit577 : Nat.Prime 577 := by norm_num
  have lit613 : Nat.Prime 613 := by norm_num
  have lit809 : Nat.Prime 809 := by norm_num
  have lit853 : Nat.Prime 853 := by norm_num
  have lit1021 : Nat.Prime 1021 := by norm_num
  have lit1129 : Nat.Prime 1129 := by norm_num
  have lit1609 : Nat.Prime 1609 := by norm_num
  have lit1933 : Nat.Prime 1933 := by norm_num
  have lit2141 : Nat.Prime 2141 := by norm_num
  have lit2677 : Nat.Prime 2677 := by norm_num
  have lit3637 : Nat.Prime 3637 := by norm_num
  have lit4549 : Nat.Prime 4549 := by norm_num
  have lit8209 : Nat.Prime 8209 := by norm_num
  have lit16349 : Nat.Prime 16349 := by norm_num
  have lit203417 : Nat.Prime 203417 := by norm_num
  have lit207041 : Nat.Prime 207041 := by norm_num
  have lit219977 : Nat.Prime 219977 := by norm_num
  have lit235241 : Nat.Prime 235241 := by norm_num
  have lit239137 : Nat.Prime 239137 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([53,491,4549] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,163,239137] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,41,89,487] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,97,235241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,23,29,1609] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,37,401,577] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([269,479,853] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,17,53,2677] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,17,19,1021] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,43,73,613] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,61,157,3637] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,67,219977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,181,241,467] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,31,101,2141] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,53,463,809] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,461,16349] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,17,109,1933] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,457,1129] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,13,207041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,151,8209] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,41,203417] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage01 (i : ℕ) (lo : 21 ≤ i) (hi : i≤42) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 21 => ([13,13,449,1193],[(3,999754,101),(2,100800,221),(2,1237644,713),(2,3685568681,32549),(2,7463332151,88995),(2,119098713964,94960),(2,2919041932149241,1701931)])
    | 22 => ([3,5,5,149,7993],[(4,18346,14),(2,99904,227),(2,92611471,7379),(2,12634460221,48239),(2,9152714302357,1558916),(2,3889836497825221,12277529)])
    | 23 => ([5,29,89,6829],[(3,19322,6),(2,99012,372),(2,1825790,2152),(2,32952541,987),(2,190584547267,403898),(2,906202320412,922902),(2,6278105243164462,5873927)])
    | 24 => ([5,17,443,2309],[(2,98124,45),(2,31301715,2260),(2,11080149165978,4723754),(2,4091641626765078,50753669)])
    | 25 => ([3,3,7,7,17,17,673],[(4,3280,5),(3,3920,16),(3,58824,18),(2,19237,50),(3,11873728,254),(2,97240,410),(2,404107,255),(2,246102,67),(2,4607401,1121),(2,23503486,5639),(2,38409997,1733),(2,36638427,3620),(2,167473351,2566),(2,507231658,15061),(2,8021323768,72266),(3,2043596236252126,16727),(2,15220630223,49384),(2,52706393050,48038),(2,83155903862,15061),(2,2701085523862,1410863),(2,5425957568839,4499933),(2,59482539120371,3939324),(2,3238449529781686,80182148)])
    | 26 => ([439,192737],[(2,96360,415),(2,7000048701034355,54762153)])
    | 27 => ([5,19,23,38197],[(2,95484,338),(2,518958820,4327),(2,5453803349152146,7681924)])
    | 28 => ([3,5,13,29,14557],[(3,7153312,62),(2,94612,17),(2,1108858,452),(3,343432985627812,181337),(2,137233622848,6653),(2,1367349398293,356021),(2,5613477826383112,24418742)])
    | 29 => ([5,433,37501],[(2,93744,159),(3,2470917284503403,106204),(2,5721110152439528,41169799)])
    | 30 => ([37,431,5021],[(2,92880,165),(2,4002285164592787,58781)])
    | 31 => ([3,11,13,184057],[(4,14280,6),(2,92020,305),(2,2626921851742,972770),(2,1411028457149668,51220331)])
    | 32 => ([5,7,61,36469],[(3,34471,4),(2,91164,417),(2,33275979551,31483),(2,2405110355314096,56704309)])
    | 33 => ([5,5,17,29,6229],[(3,2456,2),(3,7812,17),(3,2175687,122),(2,90312,342),(3,1197236687,2297),(3,24395925353812,31072),(2,11089799424,68446),(2,193180269037,217942),(2,8266776032317,429728),(3,90505000537876304687,1152292),(2,5242143429490312,37280492)])
    | 34 => ([3,3,5,13,47,2753],[(3,1903,14),(3,24286,23),(3,51911,18),(2,89464,347),(2,5824028,1804),(2,584471578,23189),(2,1019465203,28229),(3,885740664297478,36488),(2,6711300962,75030),(2,442004103868,721985),(2,59206532496178,4474324),(2,3878900877996328,71757644)])
    | 35 => ([421,177257],[(2,88620,273),(2,2163113301048603,36310681)])
    | 36 => ([337,419,521],[(2,87780,383),(2,19517555272,75384),(2,19032480229,187676),(2,2686205261787797,46248765)])
    | 37 => ([3,5,139,34781],[(2,86944,101),(3,1627193401672221,120239),(2,3968572272238696,44987729)])
    | 38 => ([5,41,83,4201],[(2,86112,107),(2,102215537,1767),(2,2553331295987,1394092),(2,1972146650017787,17084827)])
    | 39 => ([5,7,59,109,313],[(3,733553,43),(2,85284,242),(3,2202004153,324),(2,595900367,18791),(2,12147327188,111752),(2,43827960403,76234),(2,2577435712767828,25060669)])
    | 40 => ([3,137,168937],[(2,84460,350),(2,149499298885,227669),(2,1818442961133844,51922391)])
    | 41 => ([13,17,409,757],[(4,69774,16),(2,83640,278),(3,116755195838,4368),(3,335583919772,5574),(2,7762643587,84302),(2,3832085944996,979833),(2,3341109428842962,45254492)])
    | 42 => ([5,11,17,37,1949],[(3,135096,19),(2,82824,283),(2,815721,679),(2,10187413,5167),(2,94768470,16970),(2,95238327717,145604),(2,5541402740846,2396699),(3,108343898897238663882096,42058849)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit83 : Nat.Prime 83 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit139 : Nat.Prime 139 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit313 : Nat.Prime 313 := by norm_num
  have lit337 : Nat.Prime 337 := by norm_num
  have lit409 : Nat.Prime 409 := by norm_num
  have lit419 : Nat.Prime 419 := by norm_num
  have lit421 : Nat.Prime 421 := by norm_num
  have lit431 : Nat.Prime 431 := by norm_num
  have lit433 : Nat.Prime 433 := by norm_num
  have lit439 : Nat.Prime 439 := by norm_num
  have lit443 : Nat.Prime 443 := by norm_num
  have lit449 : Nat.Prime 449 := by norm_num
  have lit521 : Nat.Prime 521 := by norm_num
  have lit673 : Nat.Prime 673 := by norm_num
  have lit757 : Nat.Prime 757 := by norm_num
  have lit1193 : Nat.Prime 1193 := by norm_num
  have lit1949 : Nat.Prime 1949 := by norm_num
  have lit2309 : Nat.Prime 2309 := by norm_num
  have lit2753 : Nat.Prime 2753 := by norm_num
  have lit4201 : Nat.Prime 4201 := by norm_num
  have lit5021 : Nat.Prime 5021 := by norm_num
  have lit6229 : Nat.Prime 6229 := by norm_num
  have lit6829 : Nat.Prime 6829 := by norm_num
  have lit7993 : Nat.Prime 7993 := by norm_num
  have lit14557 : Nat.Prime 14557 := by norm_num
  have lit34781 : Nat.Prime 34781 := by norm_num
  have lit36469 : Nat.Prime 36469 := by norm_num
  have lit37501 : Nat.Prime 37501 := by norm_num
  have lit38197 : Nat.Prime 38197 := by norm_num
  have lit168937 : Nat.Prime 168937 := by norm_num
  have lit177257 : Nat.Prime 177257 := by norm_num
  have lit184057 : Nat.Prime 184057 := by norm_num
  have lit192737 : Nat.Prime 192737 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,13,449,1193] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,149,7993] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,89,6829] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,443,2309] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,7,7,17,17,673] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([439,192737] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,19,23,38197] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,29,14557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,433,37501] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([37,431,5021] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,11,13,184057] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,61,36469] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,17,29,6229] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,13,47,2753] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([421,177257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([337,419,521] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,139,34781] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,41,83,4201] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,59,109,313] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,137,168937] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,17,409,757] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,17,37,1949] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage02 (i : ℕ) (lo : 43 ≤ i) (hi : i≤57) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 43 => ([3,3,3,3,5,41,4001],[(3,45562,32),(2,31287,127),(2,82012,212),(2,703687,1562),(2,232177387,7097),(3,5871337014937,5517),(2,18411649312,45527),(2,550277482537,405617),(2,1606805548537,405617),(2,20732364743287,405617),(2,3835146857025037,405617)])
    | 44 => ([5,5,13,31,73,89],[(2,17778,39),(2,81204,318),(2,50590403,5154),(2,39538903,5619),(2,62482778,5154),(2,597746324,12408),(2,1128174118,5154),(2,315631578528,277179),(2,567162517278,5154),(2,317295958453,322439),(2,5590717312823,2336509),(2,1239571314235403,54702329)])
    | 45 => ([401,160817],[(2,80400,47),(2,25761335586,131292),(3,94543468670414919163029,23128123)])
    | 46 => ([3,7,19,113,1409],[(4,1200,4),(2,79600,53),(2,390309,403),(2,37976298,6346),(3,16535235072289,39953),(2,204712506274,174017),(2,637019355710,647441),(2,3118440048771820,54144353)])
    | 47 => ([5,5,5,13,97,397],[(5,285729,10),(3,836471,104),(3,4648971,179),(2,78804,183),(2,232546,449),(2,1455716,1128),(3,157709633346,7329),(2,93852096,11604),(3,12843933859096,7329),(2,446689596,21304),(3,45731194718669,3359),(2,155246992721,136354),(2,600787934596,195904),(2,3344232634446,1736264),(2,2691215640523971,11748604)])
    | 48 => ([5,79,156041],[(2,78012,287),(2,1833651060434112,39591137)])
    | 49 => ([3,5,131,30893],[(2,77224,218),(2,5126287928,97144),(2,3363875461342003,28055309)])
    | 50 => ([17,23,152897],[(3,6083,16),(2,76440,223),(2,8365581172707,1644240),(2,3396839624876821,40327181)])
    | 51 => ([389,151337],[(2,75660,155),(2,777573341617396,38303040)])
    | 52 => ([3,3,5,29,43,1033],[(3,39753,42),(2,74884,257),(2,94171,209),(2,8517262,230),(2,33334696,644),(2,1872721745,28121),(2,849714421,644),(2,147878241259,28121),(2,48113956471,173774),(2,32736704806296,1671624),(3,116438720907815997699721,53197664)])
    | 53 => ([5,7,11,53,2797],[(2,34862,112),(2,74112,382),(2,9661305,536),(2,50798812,2502),(2,20516313556,139555),(3,2435666565912926,66833),(2,2127260638748437,41202312)])
    | 54 => ([5,13,37,61,383],[(2,73344,3),(2,419017128,4599),(2,4706003153,40984),(2,8717947303,37154),(2,28804072073,69326),(2,77492498197,153969),(3,456074916365370794,551140),(2,2476492962877203,47230414)])
    | 55 => ([3,127,145177],[(2,72580,128),(2,2234091254897263,8007986)])
    | 56 => ([97,379,1481],[(2,71820,228),(2,1005702461,35854),(2,273099677685,533860),(2,2113987610370994,22424521)])
    | 57 => ([5,13,29,28429],[(3,130721,19),(3,2890096,104),(2,71064,162),(3,2561618464294971,107164),(2,55611868136,277738),(2,559125477679,590457),(2,1398708119301096,47583594)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit79 : Nat.Prime 79 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit127 : Nat.Prime 127 := by norm_num
  have lit131 : Nat.Prime 131 := by norm_num
  have lit379 : Nat.Prime 379 := by norm_num
  have lit383 : Nat.Prime 383 := by norm_num
  have lit389 : Nat.Prime 389 := by norm_num
  have lit397 : Nat.Prime 397 := by norm_num
  have lit401 : Nat.Prime 401 := by norm_num
  have lit1033 : Nat.Prime 1033 := by norm_num
  have lit1409 : Nat.Prime 1409 := by norm_num
  have lit1481 : Nat.Prime 1481 := by norm_num
  have lit2797 : Nat.Prime 2797 := by norm_num
  have lit4001 : Nat.Prime 4001 := by norm_num
  have lit28429 : Nat.Prime 28429 := by norm_num
  have lit30893 : Nat.Prime 30893 := by norm_num
  have lit145177 : Nat.Prime 145177 := by norm_num
  have lit151337 : Nat.Prime 151337 := by norm_num
  have lit152897 : Nat.Prime 152897 := by norm_num
  have lit156041 : Nat.Prime 156041 := by norm_num
  have lit160817 : Nat.Prime 160817 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,3,5,41,4001] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,31,73,89] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([401,160817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,7,19,113,1409] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,13,97,397] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,79,156041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,131,30893] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,23,152897] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([389,151337] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,29,43,1033] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,11,53,2797] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,37,61,383] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,127,145177] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([97,379,1481] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,29,28429] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage03 (i : ℕ) (lo : 58 ≤ i) (hi : i≤77) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 58 => ([3,5,5,5,17,8273],[(3,1687,2),(2,45787,152),(2,70312,167),(2,24820312,917),(3,1845654288812437,80177),(2,4050628250737,1072937),(2,6021773085937,2189792),(2,1459356099820312,5292167)])
    | 59 => ([5,17,373,1637],[(3,82528,84),(2,69564,102),(2,1490330,697),(2,29843170,475),(3,18929267999922,17067),(2,4161326338053,436139),(2,1225191304771328,21807174)])
    | 60 => ([7,13,53,10589],[(3,147318,88),(2,68820,200),(3,40955071589925,52490),(2,652686923631914,44674536)])
    | 61 => ([3,3,41,136177],[(4,3280,5),(3,34460,33),(2,68080,320),(2,16153911560,9043),(2,776465100049,145220),(2,26441603755385,2187875),(2,1678597816341982,35687417)])
    | 62 => ([5,29,367,929],[(2,67344,324),(2,1669268121,20509),(2,55883072200,190797),(2,1029263695442846,10078144)])
    | 63 => ([5,73,133241],[(2,66612,77),(3,120268460204765187,371097),(2,1533079685527062,11030377)])
    | 64 => ([3,5,11,11,26357],[(4,7320,8),(2,65884,173),(2,61667621203,325859),(2,1485785091653,1248354),(3,11636055099383927874403,2697989)])
    | 65 => ([19,19,130337],[(2,65160,110),(3,1795333160931724,114554),(2,965856106224592,44168460)])
    | 66 => ([157,359,821],[(2,64440,115),(2,1550022641270695,41698683)])
    | 67 => ([3,5,7,13,17,37,53],[(3,2077,10),(3,4630,11),(3,20593,25),(3,60643,6),(3,149846,19),(2,38581,36),(2,63724,53),(2,258799,580),(2,254464,801),(3,2253029971,179),(2,4041346,1024),(2,9588771,2974),(2,9585796,284),(2,27777046,1649),(2,70403621,5094),(2,37357330,7277),(3,185289397303,10553),(3,6535996189096,2909),(3,14308723362723,18821),(3,22830678601221,10644),(3,67126354396447,30587),(2,2644290321,30534),(2,2183010196,54674),(2,6500345071,35039),(2,18048214296,152169),(3,1734678131101744,67883),(2,17598476542,53960),(2,59168370349,18821),(2,132517837903,318854),(2,6641285170621,936569),(2,1160217694471846,14320394)])
    | 68 => ([5,71,126041],[(2,63012,147),(2,837289527111887,31624967)])
    | 69 => ([5,5,5,353,997],[(3,7278,4),(2,62304,262),(2,9393653,3914),(2,60622278,5204),(2,12558757278,23854),(3,604409189055152403,153464),(3,32062726840304926897903,14231104)])
    | 70 => ([3,3,3,13,123217],[(3,29659,32),(2,61600,266),(2,7195581961717,2303099),(2,1277281687402012,40746803)])
    | 71 => ([61,349,1997],[(3,87784,5),(2,60900,30),(3,2094166824,39),(2,797375325418998,18444331)])
    | 72 => ([5,5,347,4817],[(2,60204,122),(2,22697096,2204),(3,3060940016439302704,665668),(2,958782497876471,24066654)])
    | 73 => ([3,5,13,23,9157],[(3,261562,62),(2,59512,62),(2,602266,62),(2,1813103212,9622),(3,1494675435755335,465),(3,154919010702848809,595670),(2,1282709212446937,25237157)])
    | 74 => ([5,7,7,7,101,233],[(4,1200,4),(2,58824,67),(2,1913817,81),(2,6845128,144),(2,3590471006,66952),(2,13552753028,159219),(2,659857510028,632909),(2,892765797627903,3103874)])
    | 75 => ([11,17,31,6841],[(2,58140,8),(3,154622275989,2736),(2,1536447423208,1590773),(2,850467729681124,13254678)])
    | 76 => ([3,17,113,6761],[(3,97267,50),(2,57460,98),(2,9021298,4844),(2,278168710,19253),(3,5984448128810770,262649),(2,2788747971952,80102),(2,1079688133942357,16123955)])
    | 77 => ([5,337,22717],[(2,56784,208),(2,9625917046,35939),(2,1191558284761371,21503504)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit71 : Nat.Prime 71 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit233 : Nat.Prime 233 := by norm_num
  have lit337 : Nat.Prime 337 := by norm_num
  have lit347 : Nat.Prime 347 := by norm_num
  have lit349 : Nat.Prime 349 := by norm_num
  have lit353 : Nat.Prime 353 := by norm_num
  have lit359 : Nat.Prime 359 := by norm_num
  have lit367 : Nat.Prime 367 := by norm_num
  have lit373 : Nat.Prime 373 := by norm_num
  have lit821 : Nat.Prime 821 := by norm_num
  have lit929 : Nat.Prime 929 := by norm_num
  have lit997 : Nat.Prime 997 := by norm_num
  have lit1637 : Nat.Prime 1637 := by norm_num
  have lit1997 : Nat.Prime 1997 := by norm_num
  have lit4817 : Nat.Prime 4817 := by norm_num
  have lit6761 : Nat.Prime 6761 := by norm_num
  have lit6841 : Nat.Prime 6841 := by norm_num
  have lit8273 : Nat.Prime 8273 := by norm_num
  have lit9157 : Nat.Prime 9157 := by norm_num
  have lit10589 : Nat.Prime 10589 := by norm_num
  have lit22717 : Nat.Prime 22717 := by norm_num
  have lit26357 : Nat.Prime 26357 := by norm_num
  have lit123217 : Nat.Prime 123217 := by norm_num
  have lit126041 : Nat.Prime 126041 := by norm_num
  have lit130337 : Nat.Prime 130337 := by norm_num
  have lit133241 : Nat.Prime 133241 := by norm_num
  have lit136177 : Nat.Prime 136177 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,5,17,8273] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,373,1637] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,13,53,10589] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,41,136177] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,367,929] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,73,133241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,11,11,26357] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([19,19,130337] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([157,359,821] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,13,17,37,53] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,71,126041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,353,997] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,13,123217] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([61,349,1997] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,347,4817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,23,9157] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,7,7,101,233] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,17,31,6841] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,17,113,6761] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,337,22717] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage04 (i : ℕ) (lo : 78 ≤ i) (hi : i≤98) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 78 => ([5,67,112241],[(2,56112,212),(2,805277922462362,2083912)])
    | 79 => ([3,3,5,37,41,541],[(3,25326,24),(3,12028,14),(2,29228,4),(2,55444,320),(2,111149,112),(2,1881690,209),(3,544757278,824),(2,14745199,653),(3,2179651649017,9311),(3,6925936563881,3899),(3,51808637279278,60704),(2,36997916359,136985),(2,361288171678,360959),(2,14134673106053,3663764),(3,42908241322998922409653,28284674)])
    | 80 => ([13,331,8429],[(2,54780,75),(3,3638620768027586877741,35198615)])
    | 81 => ([7,29,47,3733],[(2,54120,18),(2,11307700801,13955),(2,583165791840992,32599312)])
    | 82 => ([3,5,73,109,293],[(4,18346,14),(2,53464,23),(3,433567120,491),(3,745822471,509),(2,230913175,13430),(2,2718266557,5765),(2,155317954621,393404),(2,1219684802689471,21950879)])
    | 83 => ([5,5,13,149,709],[(4,14280,6),(3,2030519,110),(2,52812,292),(3,74426872,36),(2,6315312,2792),(2,57377612,2047),(2,195070312,6417),(2,2092691087,31232),(3,14940228379887187,63137),(2,1223548204729,1330829),(2,467076299840312,16437492)])
    | 84 => ([5,17,19,41,509],[(3,3429,15),(2,52164,53),(2,555759,414),(2,109180298,5867),(2,749569028,5259),(3,417775922598611528,682229),(2,1272733646628,1842749),(3,4286526130462928035028,33563629)])
    | 85 => ([3,107,257,401],[(2,34060,1),(2,51520,158),(2,78385,177),(2,4978477435,36752),(2,7260404336,45490),(3,1326160180182298,30653),(2,1039597667612203,14061242)])
    | 86 => ([11,13,29,7829],[(2,14822,140),(2,50880,162),(2,4411564228,84070),(3,7097680261490882713171,17652346)])
    | 87 => ([5,317,20101],[(2,50244,265),(3,5670091836364,6046),(2,661921155396946,7101699)])
    | 88 => ([3,3,5,7,99241],[(3,21437,32),(2,49612,32),(3,12713330652872971,59312),(2,8271625517837,555517),(2,864868925162812,7502387)])
    | 89 => ([5,313,19597],[(2,48984,291),(2,8663576528,24879),(2,502220921825828,25794934)])
    | 90 => ([311,96737],[(2,48360,294),(3,22568612599063207624335,16651234)])
    | 91 => ([3,29,37,89,103],[(3,5066,6),(3,30059,25),(2,47740,239),(2,4148673,615),(2,4647696,1505),(2,755875336,25268),(2,70695039469,198308),(3,1382344227247822627954,22081070)])
    | 92 => ([5,17,307,1109],[(2,47124,12),(2,18237181,1240),(3,46184156075978346,1189944),(2,562888552699171,13106149)])
    | 93 => ([5,13,17,61,421],[(3,3920,16),(3,13062,62),(2,46512,112),(3,114511914,478),(2,1052412,322),(2,3804562,1337),(2,21535287,3467),(2,14970745,3442),(2,59173202,7615),(2,385404435,5968),(3,36790870844937,9757),(2,5376688236,52699),(2,103929064912,160054),(2,1175638926537,879122),(2,371772909076462,25918097)])
    | 94 => ([3,5,5,101,3673],[(3,1903,14),(2,45904,116),(3,18652054153,6479),(2,960546928,29054),(3,735605582178982873,194339),(3,14881091459920174382278,11323529)])
    | 95 => ([7,43,90617],[(2,45300,214),(3,19519867113463108720233,21955154)])
    | 96 => ([13,23,89417],[(2,44700,292),(2,529289882222757,10280510)])
    | 97 => ([3,3,3,5,5,11,3529],[(4,3280,5),(3,8346,4),(3,17968,8),(3,1992721,104),(2,44104,239),(3,354680221,404),(2,11340037,1668),(2,32063971,6179),(2,721208974,8726),(2,6537152721,33429),(3,671317797086194,19313),(2,411286985221,739229),(2,516198141805,834512),(2,5385039734596,1533254),(2,675020286653971,10267529)])
    | 98 => ([5,59,87041],[(2,43512,242),(2,508165305675612,21934672)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit103 : Nat.Prime 103 := by norm_num
  have lit107 : Nat.Prime 107 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit257 : Nat.Prime 257 := by norm_num
  have lit293 : Nat.Prime 293 := by norm_num
  have lit307 : Nat.Prime 307 := by norm_num
  have lit311 : Nat.Prime 311 := by norm_num
  have lit313 : Nat.Prime 313 := by norm_num
  have lit317 : Nat.Prime 317 := by norm_num
  have lit331 : Nat.Prime 331 := by norm_num
  have lit401 : Nat.Prime 401 := by norm_num
  have lit421 : Nat.Prime 421 := by norm_num
  have lit509 : Nat.Prime 509 := by norm_num
  have lit541 : Nat.Prime 541 := by norm_num
  have lit709 : Nat.Prime 709 := by norm_num
  have lit1109 : Nat.Prime 1109 := by norm_num
  have lit3529 : Nat.Prime 3529 := by norm_num
  have lit3673 : Nat.Prime 3673 := by norm_num
  have lit3733 : Nat.Prime 3733 := by norm_num
  have lit7829 : Nat.Prime 7829 := by norm_num
  have lit8429 : Nat.Prime 8429 := by norm_num
  have lit19597 : Nat.Prime 19597 := by norm_num
  have lit20101 : Nat.Prime 20101 := by norm_num
  have lit87041 : Nat.Prime 87041 := by norm_num
  have lit89417 : Nat.Prime 89417 := by norm_num
  have lit90617 : Nat.Prime 90617 := by norm_num
  have lit96737 : Nat.Prime 96737 := by norm_num
  have lit99241 : Nat.Prime 99241 := by norm_num
  have lit112241 : Nat.Prime 112241 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,67,112241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,37,41,541] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,331,8429] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,29,47,3733] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,73,109,293] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,149,709] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,19,41,509] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,107,257,401] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,13,29,7829] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,317,20101] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,7,99241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,313,19597] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([311,96737] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,29,37,89,103] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,307,1109] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,17,61,421] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,101,3673] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,43,90617] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,23,89417] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,5,5,11,3529] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,59,87041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage05 (i : ℕ) (lo : 99 ≤ i) (hi : i≤122) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 99 => ([5,13,293,1321],[(5,285729,10),(2,42924,190),(2,21059253,129),(2,233954255,4092),(2,291586128,12789),(2,65971393766,109772),(2,463428378128003,3593249)])
    | 100 => ([3,97,84697],[(2,42340,266),(2,55735464352,34739),(2,206590329327271,19345655)])
    | 101 => ([17,17,83537],[(3,2456,2),(2,41760,70),(2,3898201930,57758),(2,1378648984623,642517),(2,203055286648723,642517)])
    | 102 => ([5,7,41,16477],[(4,1200,4),(2,41184,74),(2,310120836021,262924),(2,547732065335171,15256994)])
    | 103 => ([3,5,19,137,593],[(2,40612,167),(2,453762,647),(2,7446262,2782),(2,1117209262,23252),(2,22715180437,23537),(2,82372433287,73942),(2,194620322320762,11853887)])
    | 104 => ([5,37,283,433],[(2,40044,241),(3,36859385017278,50049),(2,4979173174,91933),(2,370504989272328,9159819)])
    | 105 => ([281,78977],[(2,39480,191),(2,4848664612,39797),(2,397636964888362,12597140)])
    | 106 => ([3,3,13,31,53,113],[(3,14895,8),(3,35032,23),(3,1725880,59),(2,38920,194),(2,7641391,2550),(2,6836944,2324),(3,4085856701257,14528),(2,200077797,907),(2,338958634,6053),(2,23922835609,171779),(2,4033525112718,1859140),(3,7075942072472368020325,11513408)])
    | 107 => ([5,277,15349],[(2,38364,145),(2,172175523,5576),(3,5308638426774653265221,14080609)])
    | 108 => ([5,5,11,75641],[(4,7320,8),(2,37812,217),(3,556760438885736937,664518),(3,8425087425115729757812,20633742)])
    | 109 => ([3,5,7,13,17,877],[(4,69774,16),(3,143903,19),(3,865903,74),(2,37264,32),(2,426978,84),(2,2883478,1019),(2,7215003,3854),(3,65159400442,305),(2,126429998,3854),(3,4266327321553,3854),(2,2756851178,60859),(2,15204434914,60859),(2,67884387511,224858),(2,458965717528,3854),(2,252677592777928,15566219)])
    | 110 => ([17,29,149,271],[(2,36720,36),(2,7013615,849),(2,1240592802213,462904),(2,145218684620718,5146868)])
    | 111 => ([157,269,461],[(2,17833,111),(2,36180,124),(2,78576,9),(2,201281009637810,6697417)])
    | 112 => ([3,5,13,89,1097],[(3,6845971,179),(2,35644,194),(2,5701279,1067),(3,3850240008721,9539),(3,3259504900681096,122834),(2,51137346280,119543),(2,299543413631971,5684624)])
    | 113 => ([5,53,70241],[(2,35112,147),(2,3526967465,44175),(3,813611506442913060687,6857552)])
    | 114 => ([5,101,137,263],[(2,34584,150),(2,915417130,11196),(2,5990139153,75894),(3,1147541001219374958528,10568279)])
    | 115 => ([3,3,29,61,1117],[(3,12194,17),(3,139196,5),(2,34060,104),(2,258268,5),(3,331930405,1069),(2,88631050,8888),(3,5369098268233375932,1505668),(2,179672380229902,5457614)])
    | 116 => ([7,37,229,293],[(2,33540,172),(3,1449503765,1586),(3,698351944,1663),(3,2794000802771475625212,1285589)])
    | 117 => ([5,73,181,257],[(3,312134,71),(2,33024,255),(2,575046,654),(2,165948112,18759),(2,1892522796,62194),(2,17390932871,83009),(3,539506226649938598971,2176274)])
    | 118 => ([3,5,17,193,337],[(3,1687,2),(2,32512,2),(2,6069037,242),(2,15177037,4277),(2,1204555612,8927),(2,3618153562,54827),(3,32355651954962812,191312),(2,104026252186912,4093772)])
    | 119 => ([5,5,11,13,23,197],[(3,2077,10),(3,6792271,10),(2,32004,85),(2,104153,179),(3,70221897903,404),(2,13537903,5904),(2,145456828,10254),(2,191162878,8434),(3,4868887444562278,141259),(2,307441211841,340623),(2,150601988962903,4876154)])
    | 120 => ([29,41,53,251],[(2,31500,151),(2,96801036,7179),(2,92035420356,305869),(3,2443200272950063312893,1077443)])
    | 121 => ([3,83,62017],[(2,31000,107),(2,2509045056,46755),(2,138500868531946,12264104)])
    | 122 => ([5,5,13,19,2441],[(3,92596,34),(2,30504,110),(2,32853346,604),(2,40983817921,99404),(2,182950586227,99404),(2,140502043975221,99404)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit83 : Nat.Prime 83 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit193 : Nat.Prime 193 := by norm_num
  have lit197 : Nat.Prime 197 := by norm_num
  have lit229 : Nat.Prime 229 := by norm_num
  have lit251 : Nat.Prime 251 := by norm_num
  have lit257 : Nat.Prime 257 := by norm_num
  have lit263 : Nat.Prime 263 := by norm_num
  have lit269 : Nat.Prime 269 := by norm_num
  have lit271 : Nat.Prime 271 := by norm_num
  have lit277 : Nat.Prime 277 := by norm_num
  have lit281 : Nat.Prime 281 := by norm_num
  have lit283 : Nat.Prime 283 := by norm_num
  have lit293 : Nat.Prime 293 := by norm_num
  have lit337 : Nat.Prime 337 := by norm_num
  have lit433 : Nat.Prime 433 := by norm_num
  have lit461 : Nat.Prime 461 := by norm_num
  have lit593 : Nat.Prime 593 := by norm_num
  have lit877 : Nat.Prime 877 := by norm_num
  have lit1097 : Nat.Prime 1097 := by norm_num
  have lit1117 : Nat.Prime 1117 := by norm_num
  have lit1321 : Nat.Prime 1321 := by norm_num
  have lit2441 : Nat.Prime 2441 := by norm_num
  have lit15349 : Nat.Prime 15349 := by norm_num
  have lit16477 : Nat.Prime 16477 := by norm_num
  have lit62017 : Nat.Prime 62017 := by norm_num
  have lit70241 : Nat.Prime 70241 := by norm_num
  have lit75641 : Nat.Prime 75641 := by norm_num
  have lit78977 : Nat.Prime 78977 := by norm_num
  have lit83537 : Nat.Prime 83537 := by norm_num
  have lit84697 : Nat.Prime 84697 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,293,1321] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,97,84697] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,17,83537] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,41,16477] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,19,137,593] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,283,433] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([281,78977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,13,31,53,113] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,277,15349] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,11,75641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,13,17,877] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,29,149,271] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([157,269,461] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,89,1097] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,53,70241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,101,137,263] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,29,61,1117] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,37,229,293] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,73,181,257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,17,193,337] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,11,13,23,197] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([29,41,53,251] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,83,62017] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,19,2441] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage06 (i : ℕ) (lo : 123 ≤ i) (hi : i≤143) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 123 => ([5,7,7,60041],[(2,30012,67),(2,35415596662,223512),(2,172801287158587,1124127)])
    | 124 => ([3,3,3,3,3,5,11813],[(3,9841,23),(2,29524,131),(2,21218281753,90674),(2,1559723614978,445064),(3,732760979862895151278,445064)])
    | 125 => ([13,41,109,241],[(3,63226,4),(2,29040,209),(2,1678289,1024),(2,39349877,209),(2,1252593136,3858),(2,71010672774,264586),(3,1682659765059600917670,1630574)])
    | 126 => ([17,239,3361],[(2,28560,211),(2,12023970,2362),(3,413444198799828393,298722),(3,1601508618470817856264,8331512)])
    | 127 => ([3,5,17,79,661],[(3,382221,84),(2,28084,50),(3,197627379,488),(2,13957996,50),(2,104126285,10403),(3,233169321905627971,401054),(2,87226779250471,5100764)])
    | 128 => ([5,37,47,1493],[(2,27612,112),(3,3051721350,1616),(2,3409424720,58956),(2,69490463353712,9251357)])
    | 129 => ([5,233,10861],[(2,27144,71),(2,1739518153,47729),(2,84857215779503,10691509)])
    | 130 => ([3,7,11,53377],[(4,1200,4),(2,26680,74),(2,54767397485,240405),(2,124304198463175,9955019)])
    | 131 => ([229,52457],[(2,26220,34),(2,130457812502322,11663691)])
    | 132 => ([5,13,13,61,227],[(2,25764,94),(3,786166796971,5769),(2,1174114029,8720),(2,3978476796,59114),(2,25261551195,17573),(3,1533704130234920535096,10098189)])
    | 133 => ([3,3,5,5,89,569],[(4,3280,5),(3,7812,17),(3,524716,81),(2,25312,167),(2,164682,20),(2,429664,437),(2,3899062,2217),(3,74670782917,3434),(2,147475937,7417),(3,4289566992187,4442),(3,27497477102648,9693),(3,1268504041851562,121217),(3,46650610470477487,110975),(3,1436253142584992187,718667),(2,83773103875312,8314817)])
    | 134 => ([5,223,9949],[(2,24864,169),(3,1350592380601647785153,3864759)])
    | 135 => ([13,17,48857],[(4,14280,6),(2,24420,19),(3,114649999378259676,20039),(3,1192299223718184811989,6371449)])
    | 136 => ([3,73,47977],[(2,23980,77),(2,17236510906,136622),(2,98563880054983,2439518)])
    | 137 => ([5,7,31,9421],[(2,23544,39),(2,1170152996,184),(2,89255659383621,5323049)])
    | 138 => ([5,13,43,3557],[(2,23112,42),(2,306009,257),(2,18333987851,138459),(2,63439490762962,9774372)])
    | 139 => ([3,5,29,71,313],[(3,19322,6),(2,22684,5),(3,281803903,324),(2,39624535,7836),(3,26039436672028,644),(2,4408845997,41327),(2,82659083258353,9574994)])
    | 140 => ([211,44537],[(2,22260,61),(2,49005361986826,5357140)])
    | 141 => ([11,19,37,1181],[(2,21840,129),(3,77391488460529,13826),(2,33944368094543,8840620)])
    | 142 => ([3,3,5,23,8573],[(4,18346,14),(3,6083,16),(2,21424,131),(2,622743817,7133),(3,407457019303364346,152874),(3,174814243549787576596,4096454)])
    | 143 => ([5,17,41,2473],[(3,74687,67),(2,21012,197),(3,39013593562,1427),(3,608417480312,8897),(2,34762100112,169642),(3,129989307605141062,342752),(2,70776775482137,7947227)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit71 : Nat.Prime 71 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit79 : Nat.Prime 79 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit211 : Nat.Prime 211 := by norm_num
  have lit223 : Nat.Prime 223 := by norm_num
  have lit227 : Nat.Prime 227 := by norm_num
  have lit229 : Nat.Prime 229 := by norm_num
  have lit233 : Nat.Prime 233 := by norm_num
  have lit239 : Nat.Prime 239 := by norm_num
  have lit241 : Nat.Prime 241 := by norm_num
  have lit313 : Nat.Prime 313 := by norm_num
  have lit569 : Nat.Prime 569 := by norm_num
  have lit661 : Nat.Prime 661 := by norm_num
  have lit1181 : Nat.Prime 1181 := by norm_num
  have lit1493 : Nat.Prime 1493 := by norm_num
  have lit2473 : Nat.Prime 2473 := by norm_num
  have lit3361 : Nat.Prime 3361 := by norm_num
  have lit3557 : Nat.Prime 3557 := by norm_num
  have lit8573 : Nat.Prime 8573 := by norm_num
  have lit9421 : Nat.Prime 9421 := by norm_num
  have lit9949 : Nat.Prime 9949 := by norm_num
  have lit10861 : Nat.Prime 10861 := by norm_num
  have lit11813 : Nat.Prime 11813 := by norm_num
  have lit44537 : Nat.Prime 44537 := by norm_num
  have lit47977 : Nat.Prime 47977 := by norm_num
  have lit48857 : Nat.Prime 48857 := by norm_num
  have lit52457 : Nat.Prime 52457 := by norm_num
  have lit53377 : Nat.Prime 53377 := by norm_num
  have lit60041 : Nat.Prime 60041 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,7,60041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,3,3,5,11813] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,41,109,241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,239,3361] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,17,79,661] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,47,1493] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,233,10861] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,7,11,53377] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([229,52457] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,13,61,227] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,5,89,569] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,223,9949] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,17,48857] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,73,47977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,31,9421] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,43,3557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,29,71,313] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([211,44537] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,19,37,1181] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,23,8573] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,41,2473] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage07 (i : ℕ) (lo : 144 ≤ i) (hi : i≤168) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 144 => ([5,5,7,17,29,97],[(3,8403,4),(2,20604,46),(3,46141903,424),(2,4683003,2874),(3,7733837261,2685),(2,15927278,2279),(3,7019626383234,6948),(2,1641378553,50404),(3,90097493366653,68254),(2,48142434854,223549),(3,64819680262616653,322004),(2,34897419731653,5244754)])
    | 145 => ([3,13,67,3109],[(2,20200,11),(2,759369777,5210),(2,36526577127817,6674015)])
    | 146 => ([173,199,229],[(3,3940299,14),(3,34242527826877086262,4209461)])
    | 147 => ([5,5,197,1553],[(3,3822686,177),(3,107383086471,3329),(2,25231421,7674),(2,46011193624,114831),(2,43289162905846,1032654)])
    | 148 => ([3,5,13,109,349],[(3,3707437,32),(3,4366276312,152),(2,10416568,1787),(2,12382762,2777),(2,115426408,12200),(2,6359432872,101195),(2,53535242453062,1128302)])
    | 149 => ([5,29,193,257],[(3,809903,64),(3,3594528,95),(2,31988,1),(2,523218078,18044),(3,2567924717153,16449),(3,24893486566915,26729),(2,28123806897828,5978849)])
    | 150 => ([191,36497],[(3,3483935,97),(2,32803017117824,6622067)])
    | 151 => ([3,3,3,7,13,2749],[(5,285729,10),(3,4630,11),(3,854752,23),(3,3375634,158),(2,6255029,1600),(2,542802100,12596),(3,350675100519693484,309488),(2,22620717413374,2560919)])
    | 152 => ([5,11,17,6997],[(4,7320,8),(3,3269601,19),(3,43747862632327221,90879),(3,33555799481077457721,5863404)])
    | 153 => ([5,37,97,353],[(3,858897,61),(3,3165812,172),(2,106055,222),(2,249585812,14417),(3,9303831403855,8694),(2,3650900537,31992),(2,25186958463162,4733952)])
    | 154 => ([3,5,61,6701],[(3,1903,14),(3,3064243,173),(3,7080811890142,4319),(3,88619540520816213403,2818739)])
    | 155 => ([73,181,449],[(3,2964870,140),(3,1894436619550,8466),(3,46153655799608,43218),(2,16558217531967,2400019)])
    | 156 => ([179,32057],[(3,2867669,7),(2,16985874903862,3495340)])
    | 157 => ([3,5,59,6269],[(3,2772616,65),(3,2400388545471,17754),(3,107275814653110050596,1773074)])
    | 158 => ([5,5,7,13,2357],[(4,1200,4),(3,2679687,67),(3,83499062,452),(2,4766097087,70977),(3,3193752619949447,70977),(2,23340568507812,4360717)])
    | 159 => ([5,53,113,173],[(3,88233,6),(3,2588858,123),(3,85636153,64),(2,20616405,2550),(2,228163731,13963),(2,1035289003,28149),(2,24524417932703,4979409)])
    | 160 => ([3,3,17,19,1721],[(3,3429,15),(3,35383,50),(3,2500105,167),(2,79600,186),(2,6652327,509),(3,95091185965,2642),(2,646961998,7805),(2,4965326176,28457),(3,439127982918895,203999),(2,254053192435,203999),(3,103251182077525095616,203999)])
    | 161 => ([13,13,17,41,41],[(3,3920,16),(3,5694,4),(3,2413404,136),(3,18614364,373),(3,1181794081,742),(2,7582945,305),(2,33344967,5375),(3,599694928447,10828),(3,1055933504185722,26162),(3,4931188896669483,19233),(3,75070698670070345989,1439678)])
    | 162 => ([5,167,5581],[(3,2328731,137),(2,18774171118696,3544044)])
    | 163 => ([3,5,11,27241],[(3,2246062,107),(2,12623939112,50332),(3,52893933401013055312,3591662)])
    | 164 => ([5,13,163,409],[(3,2165373,149),(2,93695578,9929),(2,3093840489,11722),(3,19302099582641988153,4078409)])
    | 165 => ([7,23,37,701],[(3,2086640,39),(3,8942612325903,17933),(2,16428729164935,1807586)])
    | 166 => ([3,41,53,617],[(3,2009839,41),(3,181896504268,5129),(3,541457632941250,11012),(2,9277946657986,207218)])
    | 167 => ([5,157,4933],[(3,1934946,92),(3,111245416779,2717),(3,13349135399853321096,2587609)])
    | 168 => ([5,29,31,829],[(3,1861937,132),(3,24383933,876),(3,11243412864251,19135),(3,10912789492759665687,224727)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit163 : Nat.Prime 163 := by norm_num
  have lit167 : Nat.Prime 167 := by norm_num
  have lit173 : Nat.Prime 173 := by norm_num
  have lit179 : Nat.Prime 179 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit191 : Nat.Prime 191 := by norm_num
  have lit193 : Nat.Prime 193 := by norm_num
  have lit197 : Nat.Prime 197 := by norm_num
  have lit199 : Nat.Prime 199 := by norm_num
  have lit229 : Nat.Prime 229 := by norm_num
  have lit257 : Nat.Prime 257 := by norm_num
  have lit349 : Nat.Prime 349 := by norm_num
  have lit353 : Nat.Prime 353 := by norm_num
  have lit409 : Nat.Prime 409 := by norm_num
  have lit449 : Nat.Prime 449 := by norm_num
  have lit617 : Nat.Prime 617 := by norm_num
  have lit701 : Nat.Prime 701 := by norm_num
  have lit829 : Nat.Prime 829 := by norm_num
  have lit1553 : Nat.Prime 1553 := by norm_num
  have lit1721 : Nat.Prime 1721 := by norm_num
  have lit2357 : Nat.Prime 2357 := by norm_num
  have lit2749 : Nat.Prime 2749 := by norm_num
  have lit3109 : Nat.Prime 3109 := by norm_num
  have lit4933 : Nat.Prime 4933 := by norm_num
  have lit5581 : Nat.Prime 5581 := by norm_num
  have lit6269 : Nat.Prime 6269 := by norm_num
  have lit6701 : Nat.Prime 6701 := by norm_num
  have lit6997 : Nat.Prime 6997 := by norm_num
  have lit27241 : Nat.Prime 27241 := by norm_num
  have lit32057 : Nat.Prime 32057 := by norm_num
  have lit36497 : Nat.Prime 36497 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,7,17,29,97] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,13,67,3109] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([173,199,229] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,197,1553] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,109,349] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,193,257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([191,36497] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,7,13,2749] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,17,6997] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,97,353] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,61,6701] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([73,181,449] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([179,32057] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,59,6269] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,7,13,2357] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,53,113,173] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,17,19,1721] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,13,17,41,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,167,5581] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,11,27241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,163,409] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,23,37,701] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,41,53,617] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,157,4933] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,31,829] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage08 (i : ℕ) (lo : 169 ≤ i) (hi : i≤186) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 169 => ([3,3,5,5,17,937],[(4,3280,5),(3,2456,2),(3,7278,4),(3,1790788,104),(2,32278,104),(2,139153,104),(3,261069184,560),(2,13144153,104),(3,409944231778,3371),(3,1338723931715,9930),(3,12544134288528,11804),(3,2491034307746539,121433),(3,3148923767601028,11804),(2,157089159778,105504),(2,11575076004778,1698404)])
    | 170 => ([151,22817],[(3,1721475,105),(3,26677172537697865856,1503159)])
    | 171 => ([13,149,1709],[(3,2077,10),(3,1653974,78),(2,2694043,247),(2,6097108284446,1054700)])
    | 172 => ([3,5,5,5,7,7,173],[(3,34471,4),(3,305221,29),(3,1588261,116),(3,47711471,354),(2,1370113,25),(2,6667546,1409),(3,21506648971,704),(3,10031222055221,16979),(3,252817608258346,16979),(3,358784764380346,89639),(2,9870821320846,471104)])
    | 173 => ([5,29,53,397],[(3,1524312,17),(3,3335937,112),(3,446989397,1119),(3,3051799312,107),(3,1104735399523,4077),(2,441006227,17178),(3,22380748667174324187,522162)])
    | 174 => ([5,11,13,4093],[(3,31278,19),(3,1462103,19),(2,1712511729,9545),(2,8223510577353,1945534)])
    | 175 => ([3,47,101,197],[(3,663322,43),(3,1401610,65),(2,38112,10),(3,3553183780967799805,1403438)])
    | 176 => ([61,139,317],[(3,1342809,101),(3,2988408426785587854,2566458)])
    | 177 => ([5,13,17,17,137],[(4,69774,16),(3,254971,49),(3,1285676,76),(2,69774,254),(3,34308471,764),(3,7622775968,1172),(3,143071366596,3364),(3,3860188848596,11814),(2,1444565469,33778),(2,22854044696,101319),(3,15050535903512838471,706859)])
    | 178 => ([3,3,3,5,17,29,37],[(3,1687,2),(3,322123,35),(3,1084306,62),(3,1230187,77),(3,6066562,152),(2,571900,644),(3,965264161,617),(3,3119650834,1427),(3,4675647064,1172),(3,5411594812,1427),(2,140356192,1427),(2,232546612,8387),(3,1724783449432,10607),(2,18106929337,40577),(3,3655005303861562,104957),(3,5309071353309655687,1199417)])
    | 179 => ([5,7,19,3541],[(3,1176318,53),(3,13982744636,1729),(2,5056187612528,2267969)])
    | 180 => ([89,131,193],[(3,1124045,87),(3,763569728377,5065),(3,13403038734769,12401),(2,4530525099449,518061)])
    | 181 => ([3,43,16657],[(3,1073344,128),(2,259039269,15681),(2,3881031201832,1148357)])
    | 182 => ([5,127,3229],[(3,1024191,1),(2,4086139545446,1339089)])
    | 183 => ([5,5,5,15641],[(3,976562,42),(3,46855298664687,33787),(3,643365066114257812,894042)])
    | 184 => ([3,5,13,41,233],[(3,930433,74),(2,36553,179),(2,474898,314),(2,47149528,6224),(3,13732494121840,2411),(3,77304254433403,31769),(3,3416590326662968153,1349384)])
    | 185 => ([11,11,14657],[(3,885780,52),(3,1086416155585,11050),(3,3127142252804005177,1242238)])
    | 186 => ([7,17,14177],[(4,1200,4),(3,842579,53),(2,7996318893,51447),(2,2026914038698,1540032)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit127 : Nat.Prime 127 := by norm_num
  have lit131 : Nat.Prime 131 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit139 : Nat.Prime 139 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit151 : Nat.Prime 151 := by norm_num
  have lit173 : Nat.Prime 173 := by norm_num
  have lit193 : Nat.Prime 193 := by norm_num
  have lit197 : Nat.Prime 197 := by norm_num
  have lit233 : Nat.Prime 233 := by norm_num
  have lit317 : Nat.Prime 317 := by norm_num
  have lit397 : Nat.Prime 397 := by norm_num
  have lit937 : Nat.Prime 937 := by norm_num
  have lit1709 : Nat.Prime 1709 := by norm_num
  have lit3229 : Nat.Prime 3229 := by norm_num
  have lit3541 : Nat.Prime 3541 := by norm_num
  have lit4093 : Nat.Prime 4093 := by norm_num
  have lit14177 : Nat.Prime 14177 := by norm_num
  have lit14657 : Nat.Prime 14657 := by norm_num
  have lit15641 : Nat.Prime 15641 := by norm_num
  have lit16657 : Nat.Prime 16657 := by norm_num
  have lit22817 : Nat.Prime 22817 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,5,17,937] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([151,22817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,149,1709] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,5,7,7,173] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,53,397] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,13,4093] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,47,101,197] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([61,139,317] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,17,17,137] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,5,17,29,37] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,19,3541] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([89,131,193] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,43,16657] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,127,3229] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,15641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,41,233] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,11,14657] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,17,14177] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage09 (i : ℕ) (lo : 187 ≤ i) (hi : i≤218) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 187 => ([3,3,5,13,2741],[(4,14280,6),(3,79096,14),(3,800806,32),(3,8114926153,1681),(3,6680361952957,15386),(3,4755178536115221,105839),(3,3895704862913897221,1174829)])
    | 188 => ([5,23,13241],[(3,760437,62),(2,2174295978537,285147)])
    | 189 => ([5,113,2557],[(3,721448,98),(2,142391353,849),(2,1778873031803,755164)])
    | 190 => ([3,13,13,37,73],[(3,24286,23),(3,683815,98),(3,16637402173,2480),(3,498431066503,6203),(3,6469479292252,3650),(3,1858290427243489189,22409)])
    | 191 => ([109,11897],[(3,647514,23),(3,284355816124343944,699367)])
    | 192 => ([5,107,2293],[(3,612521,51),(3,387336452907100971,452554)])
    | 193 => ([3,5,7,61,181],[(3,578812,32),(3,8713062,127),(3,33627437,292),(3,2005464919,1103),(3,17140930222,473),(3,1028268506060,9704),(3,702866286122155312,870902)])
    | 194 => ([5,5,5,5,17,103],[(3,546363,33),(2,2593900,33),(3,12042397903,754),(3,15702919163528,36804),(3,260029846819778,8479),(2,1091508147903,780979)])
    | 195 => ([17,101,601],[(3,515150,15),(2,2881782,1631),(3,4641184035937,40213),(3,105124651610523407,647223)])
    | 196 => ([3,3,11,9817],[(4,7320,8),(3,485149,41),(3,3487758453013,18752),(3,686570905425399,18752),(3,388537775801596723,18752)])
    | 197 => ([5,5,13,29,97],[(3,8346,4),(4,13737721,49),(3,456336,72),(3,2238721,64),(3,12847936,296),(3,109977096,654),(3,111113830721,4534),(3,262299836471,1804),(3,1144373750846,11809),(3,24427477910508,14622),(3,23595877078570846,124329)])
    | 198 => ([5,19,9041],[(3,428687,72),(2,642060408187,648162)])
    | 199 => ([3,5,31,1733],[(3,402178,8),(3,5169449545,88),(3,219186096717312778,601439)])
    | 200 => ([7,13,8297],[(3,376785,32),(3,31299595999041415,670793)])
    | 201 => ([89,7937],[(3,352484,16),(3,169586873864,31),(2,473038456537,301637)])
    | 202 => ([3,5,29,37,41],[(4,18346,14),(3,329251,17),(2,12262,62),(2,370471,209),(3,17729864023,1931),(3,68591080867,4391),(3,4117201438846,7499),(3,69716385840748846,586919)])
    | 203 => ([5,13,17,557],[(5,285729,10),(3,307062,2),(3,10462233,36),(3,137649958,359),(3,57510136034,359),(2,1268817812,36007),(3,187242224363036312,398057)])
    | 204 => ([5,83,1381],[(3,285893,24),(3,85671576871162778,416269)])
    | 205 => ([3,3,3,3,6577],[(4,3280,5),(3,265720,50),(3,79408740530,2081),(3,161960376477307,21812),(3,62382290155094407,199391)])
    | 206 => ([79,6257],[(3,246519,50),(3,90728781113886991,429020)])
    | 207 => ([5,7,11,29,41],[(3,5066,6),(3,228266,74),(3,6610721,4),(3,673214633,209),(3,4823499411,1152),(3,706946144096,2384),(3,7332698373558596,35879)])
    | 208 => ([3,5,5,5641],[(3,210937,17),(3,1456073423194,1256),(3,75142257543351562,119717)])
    | 209 => ([5,73,1069],[(3,194508,4),(3,87134523403,689),(3,22025895343232028,283974)])
    | 210 => ([13,71,389],[(3,178955,5),(3,2194926326986676,158051)])
    | 211 => ([3,17,23,281],[(3,164254,62),(3,1124650561,407),(3,5893581056800,8756),(3,6879393385756267,260813)])
    | 212 => ([5,17,53,67],[(3,150381,11),(3,175795973,815),(3,2366194404096,4299),(3,6355059535202221,93074)])
    | 213 => ([5,13,4241],[(3,137312,32),(3,49671865898,1872),(3,17171132221768687,65487)])
    | 214 => ([3,3,5,7,797],[(4,1200,4),(3,1903,14),(3,125023,32),(3,7799992834,962),(3,3148140530153,5744),(3,15674854828924903,89429)])
    | 215 => ([37,61,101],[(3,20593,25),(3,113490,51),(3,366978,43),(3,2702893628126704,122051)])
    | 216 => ([13,59,269],[(3,102689,6),(3,7408211115858698,113994)])
    | 217 => ([3,5,19,653],[(3,92596,53),(3,33354803721,829),(3,4189483177711096,121634)])
    | 218 => ([5,11,3041],[(3,83187,52),(3,2644103966211812,61212)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit71 : Nat.Prime 71 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit79 : Nat.Prime 79 := by norm_num
  have lit83 : Nat.Prime 83 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit103 : Nat.Prime 103 := by norm_num
  have lit107 : Nat.Prime 107 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit269 : Nat.Prime 269 := by norm_num
  have lit281 : Nat.Prime 281 := by norm_num
  have lit389 : Nat.Prime 389 := by norm_num
  have lit557 : Nat.Prime 557 := by norm_num
  have lit601 : Nat.Prime 601 := by norm_num
  have lit653 : Nat.Prime 653 := by norm_num
  have lit797 : Nat.Prime 797 := by norm_num
  have lit1069 : Nat.Prime 1069 := by norm_num
  have lit1381 : Nat.Prime 1381 := by norm_num
  have lit1733 : Nat.Prime 1733 := by norm_num
  have lit2293 : Nat.Prime 2293 := by norm_num
  have lit2557 : Nat.Prime 2557 := by norm_num
  have lit2741 : Nat.Prime 2741 := by norm_num
  have lit3041 : Nat.Prime 3041 := by norm_num
  have lit4241 : Nat.Prime 4241 := by norm_num
  have lit5641 : Nat.Prime 5641 := by norm_num
  have lit6257 : Nat.Prime 6257 := by norm_num
  have lit6577 : Nat.Prime 6577 := by norm_num
  have lit7937 : Nat.Prime 7937 := by norm_num
  have lit8297 : Nat.Prime 8297 := by norm_num
  have lit9041 : Nat.Prime 9041 := by norm_num
  have lit9817 : Nat.Prime 9817 := by norm_num
  have lit11897 : Nat.Prime 11897 := by norm_num
  have lit13241 : Nat.Prime 13241 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,13,2741] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,23,13241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,113,2557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,13,13,37,73] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([109,11897] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,107,2293] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,61,181] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,5,17,103] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,101,601] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,11,9817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,29,97] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,19,9041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,31,1733] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,13,8297] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([89,7937] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,29,37,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,17,557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,83,1381] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,3,6577] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([79,6257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,11,29,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,5641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,73,1069] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,71,389] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,17,23,281] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,53,67] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,4241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,7,797] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([37,61,101] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,59,269] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,19,653] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,3041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage10 (i : ℕ) (lo : 219 ≤ i) (hi : i≤250) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 219 => ([5,5,53,113],[(3,74438,41),(3,139455778,64),(3,2258538528,1154),(3,23596632307,3115),(3,1301582693069778,9104)])
    | 220 => ([3,17,2617],[(3,66325,2),(3,364585384732,92),(3,1488907168757608,102155)])
    | 221 => ([7,7,2417],[(3,58824,18),(3,13124511523,1369),(3,1457181202093123,85964)])
    | 222 => ([5,5,47,89],[(3,51911,18),(3,1009211471,629),(3,54039923411,2039),(3,1006809951602096,22954)])
    | 223 => ([3,3,5,13,157],[(3,2077,10),(3,45562,32),(3,746860,23),(3,3531622,111),(3,386651029,896),(3,326835344937,582),(3,774022933155937,10787)])
    | 224 => ([5,43,373],[(3,39753,42),(3,258551383403528,55899)])
    | 225 => ([41,1697],[(3,34460,33),(3,11058293,643),(3,216246461402670,14219)])
    | 226 => ([3,13,29,53],[(3,29659,32),(3,336379,35),(3,2293798,59),(3,36768689452228,39968)])
    | 227 => ([5,37,277],[(3,25326,24),(3,18782924,66),(3,69318318502846,23334)])
    | 228 => ([5,7,17,73],[(3,21437,32),(3,162817812,67),(3,13290842687,1677),(3,42244781854187,4232)])
    | 229 => ([3,5,11,13,17],[(3,3920,16),(3,17968,8),(3,268153,49),(3,173737426,305),(3,828537153,764),(3,1172642278,569),(3,10186185623278,30599)])
    | 230 => ([31,977],[(3,14895,8),(3,22101636663415,13865)])
    | 231 => ([29,857],[(3,12194,17),(3,7891403676422,20491)])
    | 232 => ([3,3,3,5,149],[(3,9841,23),(3,10415453971,1004),(3,6842984113471,14414)])
    | 233 => ([5,5,641],[(3,7812,17),(3,53323110,323),(3,3999925210937,6092)])
    | 234 => ([5,23,109],[(3,6083,16),(3,471108801153,4294)])
    | 235 => ([3,7,457],[(3,4630,11),(3,617905862059,9356)])
    | 236 => ([13,19,29],[(3,3429,15),(3,284445497606,2181)])
    | 237 => ([5,17,61],[(3,2456,2),(3,5813721,249),(3,61801390971,2994)])
    | 238 => ([3,5,241],[(3,1687,2),(3,5247596812,257)])
    | 239 => ([5,13,37],[(4,14280,6),(3,30059,25),(3,12494757528,1579)])
    | 240 => ([11,137],[(4,7320,8),(3,2522031374,921)])
    | 241 => ([3,3,97],[(4,3280,5),(4,32910003,61),(3,176199664,158)])
    | 242 => ([5,7,13],[(4,1200,4),(3,13711596,179)])
    | 243 => ([5,41],[(4,181474687,127)])
    | 244 => ([3,5,5],[(4,3069778,29)])
    | 245 => ([17],[(4,69774,16)])
    | 246 => ([17],[])
    | 247 => ([3,5,5],[])
    | 248 => ([5,41],[])
    | 249 => ([5,7,13],[(4,9082278,49)])
    | 250 => ([3,3,97],[])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit241 : Nat.Prime 241 := by norm_num
  have lit277 : Nat.Prime 277 := by norm_num
  have lit373 : Nat.Prime 373 := by norm_num
  have lit457 : Nat.Prime 457 := by norm_num
  have lit641 : Nat.Prime 641 := by norm_num
  have lit857 : Nat.Prime 857 := by norm_num
  have lit977 : Nat.Prime 977 := by norm_num
  have lit1697 : Nat.Prime 1697 := by norm_num
  have lit2417 : Nat.Prime 2417 := by norm_num
  have lit2617 : Nat.Prime 2617 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,53,113] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,17,2617] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,7,2417] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,47,89] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,13,157] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,43,373] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([41,1697] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,13,29,53] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,277] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,17,73] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,11,13,17] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([31,977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([29,857] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,5,149] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,23,109] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,7,457] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,19,29] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,61] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,37] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,137] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,97] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,13] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,13] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,97] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage11 (i : ℕ) (lo : 251 ≤ i) (hi : i≤282) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 251 => ([11,137],[])
    | 252 => ([5,13,37],[])
    | 253 => ([3,5,241],[(3,1473562,16)])
    | 254 => ([5,17,61],[])
    | 255 => ([13,19,29],[(5,285729,10),(3,19322,6)])
    | 256 => ([3,7,457],[(3,571212580,1130)])
    | 257 => ([5,23,109],[(3,119876221,479)])
    | 258 => ([5,5,641],[])
    | 259 => ([3,3,3,5,149],[(3,12028,14),(3,1277429,110),(3,838188526,1004)])
    | 260 => ([29,857],[])
    | 261 => ([31,977],[(3,386878684,187)])
    | 262 => ([3,5,11,13,17],[(4,18346,14),(3,35032,23),(3,135096,19),(3,2888935,140),(3,1759846,254),(3,24177865,101),(3,257849971,679),(3,14120960331,1427)])
    | 263 => ([5,7,17,73],[(3,539437,67),(3,32989562,217),(3,41414672937,4232)])
    | 264 => ([5,37,277],[])
    | 265 => ([3,13,29,53],[(3,34808169,6),(3,320024906,6),(3,2054144202,6)])
    | 266 => ([41,1697],[])
    | 267 => ([5,43,373],[(3,1457818,322)])
    | 268 => ([3,3,5,13,157],[(3,261562,62),(3,4524243187,1367),(3,47259471586,4664)])
    | 269 => ([5,5,47,89],[(3,7278,4),(3,180252,81),(3,6946944778,704)])
    | 270 => ([7,7,2417],[(4,1200,4),(3,594028854135,1369)])
    | 271 => ([3,17,2617],[])
    | 272 => ([5,5,53,113],[])
    | 273 => ([5,11,3041],[(3,1326716449,392)])
    | 274 => ([3,5,19,653],[(3,1903,14),(3,764778,34),(3,7019732443,176),(3,738216504645,9971)])
    | 275 => ([13,59,269],[(3,2077,10),(3,2828897,207)])
    | 276 => ([37,61,101],[])
    | 277 => ([3,3,5,7,797],[(4,3280,5),(3,291721,74),(3,15994301096,1759),(3,3450472812328,5744),(3,10394356547596,17699)])
    | 278 => ([5,13,4241],[])
    | 279 => ([5,17,53,67],[(3,60643,6),(3,231903,84),(3,70330587,271)])
    | 280 => ([3,17,23,281],[(3,97267,50),(3,139521865,326),(3,1962117047290,2855)])
    | 281 => ([13,71,389],[(3,88570449112,1284)])
    | 282 => ([5,73,1069],[])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit71 : Nat.Prime 71 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit241 : Nat.Prime 241 := by norm_num
  have lit269 : Nat.Prime 269 := by norm_num
  have lit277 : Nat.Prime 277 := by norm_num
  have lit281 : Nat.Prime 281 := by norm_num
  have lit373 : Nat.Prime 373 := by norm_num
  have lit389 : Nat.Prime 389 := by norm_num
  have lit457 : Nat.Prime 457 := by norm_num
  have lit641 : Nat.Prime 641 := by norm_num
  have lit653 : Nat.Prime 653 := by norm_num
  have lit797 : Nat.Prime 797 := by norm_num
  have lit857 : Nat.Prime 857 := by norm_num
  have lit977 : Nat.Prime 977 := by norm_num
  have lit1069 : Nat.Prime 1069 := by norm_num
  have lit1697 : Nat.Prime 1697 := by norm_num
  have lit2417 : Nat.Prime 2417 := by norm_num
  have lit2617 : Nat.Prime 2617 := by norm_num
  have lit3041 : Nat.Prime 3041 := by norm_num
  have lit4241 : Nat.Prime 4241 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,137] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,37] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,61] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,19,29] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,7,457] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,23,109] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,5,149] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([29,857] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([31,977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,11,13,17] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,17,73] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,277] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,13,29,53] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([41,1697] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,43,373] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,13,157] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,47,89] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,7,2417] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,17,2617] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,53,113] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,3041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,19,653] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,59,269] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([37,61,101] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,7,797] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,4241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,53,67] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,17,23,281] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,71,389] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,73,1069] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage12 (i : ℕ) (lo : 283 ≤ i) (hi : i≤312) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 283 => ([3,5,5,5641],[(3,1595453602062,6897)])
    | 284 => ([5,7,11,29,41],[(4,7320,8),(3,8403,4),(3,7726246,151),(3,38394691,250),(3,613678278,4),(3,3154834028,789),(3,486791923376,2587),(3,218178637073028,35879)])
    | 285 => ([79,6257],[(3,191331028348,3544)])
    | 286 => ([3,3,3,3,6577],[])
    | 287 => ([5,83,1381],[(3,1490585619,588)])
    | 288 => ([5,13,17,557],[])
    | 289 => ([3,5,29,37,41],[(3,63226,4),(3,158528,104),(3,1033653,99),(3,306825814,1061),(3,163808877028,4309),(3,427138787778,2874),(3,16018192262236,15010)])
    | 290 => ([89,7937],[])
    | 291 => ([7,13,8297],[(4,14280,6),(3,71763233918109,23627)])
    | 292 => ([3,5,31,1733],[(3,342596,39),(3,728693227471,3554),(3,59146244197959,10486)])
    | 293 => ([5,19,9041],[(3,528860522137,6251)])
    | 294 => ([5,5,13,29,97],[])
    | 295 => ([3,3,11,9817],[])
    | 296 => ([17,101,601],[])
    | 297 => ([5,5,5,5,17,103],[(3,3920,16),(3,8346,4),(3,26789596,254),(3,182477096,354),(3,514586773971,5354)])
    | 298 => ([3,5,7,61,181],[(4,1200,4),(3,1687,2),(3,4678816,5),(3,150194533,473),(3,6091401312,1957),(3,125232151187,3007),(3,237202853413956,20745),(3,1227813620267812,42827)])
    | 299 => ([5,107,2293],[(3,7924785407,833)])
    | 300 => ([109,11897],[])
    | 301 => ([3,13,13,37,73],[(3,76882,71),(2,28441,101),(3,53312282,283),(2,151601668,10072),(3,2240546989535,22409)])
    | 302 => ([5,113,2557],[])
    | 303 => ([5,23,13241],[(2,4105727887,20327)])
    | 304 => ([3,3,5,13,2741],[(3,4537903,149),(3,53369861288278,23609),(2,11156126611,105839)])
    | 305 => ([7,17,14177],[(3,2456,2),(3,1525737988705,8916),(3,11470350125001530,93978)])
    | 306 => ([11,11,14657],[])
    | 307 => ([3,5,13,41,233],[(5,285729,10),(3,2860221,74),(3,94042704,361),(2,1153771,314),(3,9176374794,1479),(3,13293459494846,11964),(2,13240829357,107494)])
    | 308 => ([5,5,5,15641],[])
    | 309 => ([5,127,3229],[(2,243343478,15199)])
    | 310 => ([3,43,16657],[])
    | 311 => ([89,131,193],[])
    | 312 => ([5,7,19,3541],[(3,3429,15),(3,34471,4),(3,5713548810672,12352),(3,21015276082011346,249599)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit79 : Nat.Prime 79 := by norm_num
  have lit83 : Nat.Prime 83 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit103 : Nat.Prime 103 := by norm_num
  have lit107 : Nat.Prime 107 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit127 : Nat.Prime 127 := by norm_num
  have lit131 : Nat.Prime 131 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit193 : Nat.Prime 193 := by norm_num
  have lit233 : Nat.Prime 233 := by norm_num
  have lit557 : Nat.Prime 557 := by norm_num
  have lit601 : Nat.Prime 601 := by norm_num
  have lit1381 : Nat.Prime 1381 := by norm_num
  have lit1733 : Nat.Prime 1733 := by norm_num
  have lit2293 : Nat.Prime 2293 := by norm_num
  have lit2557 : Nat.Prime 2557 := by norm_num
  have lit2741 : Nat.Prime 2741 := by norm_num
  have lit3229 : Nat.Prime 3229 := by norm_num
  have lit3541 : Nat.Prime 3541 := by norm_num
  have lit5641 : Nat.Prime 5641 := by norm_num
  have lit6257 : Nat.Prime 6257 := by norm_num
  have lit6577 : Nat.Prime 6577 := by norm_num
  have lit7937 : Nat.Prime 7937 := by norm_num
  have lit8297 : Nat.Prime 8297 := by norm_num
  have lit9041 : Nat.Prime 9041 := by norm_num
  have lit9817 : Nat.Prime 9817 := by norm_num
  have lit11897 : Nat.Prime 11897 := by norm_num
  have lit13241 : Nat.Prime 13241 := by norm_num
  have lit14177 : Nat.Prime 14177 := by norm_num
  have lit14657 : Nat.Prime 14657 := by norm_num
  have lit15641 : Nat.Prime 15641 := by norm_num
  have lit16657 : Nat.Prime 16657 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,5641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,11,29,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([79,6257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,3,6577] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,83,1381] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,17,557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,29,37,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([89,7937] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,13,8297] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,31,1733] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,19,9041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,29,97] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,11,9817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,101,601] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,5,17,103] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,61,181] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,107,2293] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([109,11897] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,13,13,37,73] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,113,2557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,23,13241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,13,2741] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,17,14177] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,11,14657] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,41,233] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,15641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,127,3229] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,43,16657] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([89,131,193] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,19,3541] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage13 (i : ℕ) (lo : 313 ≤ i) (hi : i≤330) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 313 => ([3,3,3,5,17,29,37],[(4,3280,5),(4,69774,16),(3,872937,122),(3,168034,50),(3,3879687,62),(3,416802943,876),(2,1335487,122),(3,1878040687,617),(2,4257962,1427),(3,6025255062,1172),(2,78312217,1949),(3,4844326165600,13752),(3,7269666686437,1427),(2,783011812,10607),(2,26003938639,50234)])
    | 314 => ([5,13,17,17,137],[])
    | 315 => ([61,139,317],[(3,87784,5),(3,16411191,26)])
    | 316 => ([3,47,101,197],[(2,16056116,3073),(3,594403961529,5329),(3,60261907130491,30545)])
    | 317 => ([5,11,13,4093],[(3,130721,19),(2,364816746,1359),(3,105500037873054,30010)])
    | 318 => ([5,29,53,397],[])
    | 319 => ([3,5,5,5,7,7,173],[(3,4630,11),(3,1116653,104),(3,4017106,25),(3,8411903,214),(3,54116653,179),(3,604632278,4004),(2,27319778,5604),(3,6486518790,4869),(3,846514147153,16979),(3,5123594281616653,47254),(3,39338514530413528,16979)])
    | 320 => ([13,149,1709],[])
    | 321 => ([151,22817],[(3,8518357391588,20054)])
    | 322 => ([3,3,5,5,17,937],[(4,18346,14),(2,55921,104),(2,155088121,11804),(3,9731107649162596,25859)])
    | 323 => ([5,29,31,829],[(3,5066,6),(2,401527,68),(2,11999629387,104522)])
    | 324 => ([5,157,4933],[])
    | 325 => ([3,41,53,617],[(3,5694,4),(3,234201688,523),(2,517434304,4842)])
    | 326 => ([7,23,37,701],[(4,1200,4),(3,6083,16),(2,20142405083,173555),(2,297306328311,17933)])
    | 327 => ([5,13,163,409],[(3,2077,10),(3,3205292846,679),(3,38851033855,270)])
    | 328 => ([3,5,11,27241],[(4,7320,8),(3,13847056317724,77573),(2,82361287255,295501)])
    | 329 => ([5,167,5581],[(3,17216056927778,109)])
    | 330 => ([13,13,17,41,41],[])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit139 : Nat.Prime 139 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit151 : Nat.Prime 151 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit163 : Nat.Prime 163 := by norm_num
  have lit167 : Nat.Prime 167 := by norm_num
  have lit173 : Nat.Prime 173 := by norm_num
  have lit197 : Nat.Prime 197 := by norm_num
  have lit317 : Nat.Prime 317 := by norm_num
  have lit397 : Nat.Prime 397 := by norm_num
  have lit409 : Nat.Prime 409 := by norm_num
  have lit617 : Nat.Prime 617 := by norm_num
  have lit701 : Nat.Prime 701 := by norm_num
  have lit829 : Nat.Prime 829 := by norm_num
  have lit937 : Nat.Prime 937 := by norm_num
  have lit1709 : Nat.Prime 1709 := by norm_num
  have lit4093 : Nat.Prime 4093 := by norm_num
  have lit4933 : Nat.Prime 4933 := by norm_num
  have lit5581 : Nat.Prime 5581 := by norm_num
  have lit22817 : Nat.Prime 22817 := by norm_num
  have lit27241 : Nat.Prime 27241 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,5,17,29,37] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,17,17,137] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([61,139,317] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,47,101,197] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,13,4093] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,53,397] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,5,7,7,173] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,149,1709] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([151,22817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,5,17,937] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,31,829] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,157,4933] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,41,53,617] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,23,37,701] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,163,409] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,11,27241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,167,5581] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,13,17,41,41] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage14 (i : ℕ) (lo : 331 ≤ i) (hi : i≤357) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 331 => ([3,3,17,19,1721],[])
    | 332 => ([5,53,113,173],[])
    | 333 => ([5,5,7,13,2357],[(3,7812,17),(3,261562,62),(2,94920787,267),(2,700464728,9695),(3,95624130433367187,530592)])
    | 334 => ([3,5,59,6269],[(3,1903,14),(2,81803,124),(3,5976326200234,5216),(2,72704571536,293590)])
    | 335 => ([179,32057],[])
    | 336 => ([73,181,449],[])
    | 337 => ([3,5,61,6701],[(2,61396,234),(2,1083095171,4319),(2,135703491369,366173)])
    | 338 => ([5,37,97,353],[])
    | 339 => ([5,11,17,6997],[(3,464278,19),(2,44916343,6915),(3,1403836388636989,34903)])
    | 340 => ([3,3,3,7,13,2749],[(3,9841,23),(3,606252,88),(2,390946,725),(3,1674950117613,1600),(2,11359474474,95066),(2,24553998220,136301),(2,655034591650,631121)])
    | 341 => ([191,36497],[(2,910540818,16110)])
    | 342 => ([5,29,193,257],[])
    | 343 => ([3,5,13,109,349],[(4,14280,6),(3,561475,43),(3,31587398,334),(2,47812212,1787),(3,5276872826062,16737),(3,6012420296878687,177277),(3,91339616036406237,139236)])
    | 344 => ([5,5,197,1553],[])
    | 345 => ([173,199,229],[(2,1416203730,10059)])
    | 346 => ([3,13,67,3109],[(3,24286,23),(3,492499412,413),(3,701959844803,5210),(3,7749530280618569,8319)])
    | 347 => ([5,5,7,17,29,97],[(3,12194,17),(3,531596,84),(3,35540471,449),(2,224967,220),(2,367096,104),(3,14275064617,1322),(2,58122071,934),(3,1642111211471,6629),(2,2168222047,32265),(2,3719163971,40704),(2,834580908971,462654)])
    | 348 => ([5,17,41,2473],[])
    | 349 => ([3,3,5,23,8573],[(4,3280,5),(2,88078,269),(2,1141168078,24279),(2,89336762878,238604),(3,90848085069447688,547232)])
    | 350 => ([11,19,37,1181],[(2,95771,173),(2,483198,395),(3,1956396486181,6740),(3,8848334594525,22093)])
    | 351 => ([211,44537],[])
    | 352 => ([3,5,29,71,313],[(2,57971,289),(3,76708471,209),(2,640723,11),(2,2523020,644),(3,910645012279346,19104),(3,2370369041481721,44144),(2,408459559446,552456)])
    | 353 => ([5,13,43,3557],[(3,13062,62),(2,150947937,10407),(2,1795740307,17521)])
    | 354 => ([5,7,31,9421],[(4,1200,4),(3,14895,8),(3,10335748562470278,47289),(3,129698034722028028,942284)])
    | 355 => ([3,73,47977],[])
    | 356 => ([13,17,48857],[])
    | 357 => ([5,223,9949],[(2,1382233196,34394)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit71 : Nat.Prime 71 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit173 : Nat.Prime 173 := by norm_num
  have lit179 : Nat.Prime 179 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit191 : Nat.Prime 191 := by norm_num
  have lit193 : Nat.Prime 193 := by norm_num
  have lit197 : Nat.Prime 197 := by norm_num
  have lit199 : Nat.Prime 199 := by norm_num
  have lit211 : Nat.Prime 211 := by norm_num
  have lit223 : Nat.Prime 223 := by norm_num
  have lit229 : Nat.Prime 229 := by norm_num
  have lit257 : Nat.Prime 257 := by norm_num
  have lit313 : Nat.Prime 313 := by norm_num
  have lit349 : Nat.Prime 349 := by norm_num
  have lit353 : Nat.Prime 353 := by norm_num
  have lit449 : Nat.Prime 449 := by norm_num
  have lit1181 : Nat.Prime 1181 := by norm_num
  have lit1553 : Nat.Prime 1553 := by norm_num
  have lit1721 : Nat.Prime 1721 := by norm_num
  have lit2357 : Nat.Prime 2357 := by norm_num
  have lit2473 : Nat.Prime 2473 := by norm_num
  have lit2749 : Nat.Prime 2749 := by norm_num
  have lit3109 : Nat.Prime 3109 := by norm_num
  have lit3557 : Nat.Prime 3557 := by norm_num
  have lit6269 : Nat.Prime 6269 := by norm_num
  have lit6701 : Nat.Prime 6701 := by norm_num
  have lit6997 : Nat.Prime 6997 := by norm_num
  have lit8573 : Nat.Prime 8573 := by norm_num
  have lit9421 : Nat.Prime 9421 := by norm_num
  have lit9949 : Nat.Prime 9949 := by norm_num
  have lit32057 : Nat.Prime 32057 := by norm_num
  have lit36497 : Nat.Prime 36497 := by norm_num
  have lit44537 : Nat.Prime 44537 := by norm_num
  have lit47977 : Nat.Prime 47977 := by norm_num
  have lit48857 : Nat.Prime 48857 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,17,19,1721] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,53,113,173] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,7,13,2357] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,59,6269] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([179,32057] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([73,181,449] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,61,6701] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,97,353] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,17,6997] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,7,13,2749] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([191,36497] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,193,257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,109,349] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,197,1553] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([173,199,229] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,13,67,3109] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,7,17,29,97] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,41,2473] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,23,8573] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,19,37,1181] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([211,44537] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,29,71,313] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,43,3557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,31,9421] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,73,47977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,17,48857] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,223,9949] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage15 (i : ℕ) (lo : 358 ≤ i) (hi : i≤375) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 358 => ([3,3,5,5,89,569],[(3,1687,2),(2,853537,437),(2,54874687,1727),(2,471078565537,718667)])
    | 359 => ([5,13,13,61,227],[(5,285729,10),(3,139196,5),(2,542778,439),(3,25597240528,3299),(3,903767890105,5678)])
    | 360 => ([229,52457],[])
    | 361 => ([3,7,11,53377],[(3,17968,8),(2,2214685094,26897),(2,2905451792545,1147814)])
    | 362 => ([5,233,10861],[])
    | 363 => ([5,37,47,1493],[(3,20593,25),(2,1020249,729),(3,6379312073021562,136592)])
    | 364 => ([3,5,17,79,661],[(3,35383,50),(2,84253,129),(2,31133228,4079),(2,41805328,4454),(2,1592437957,35521),(2,22750774303,44114),(3,370430452652458729,662149)])
    | 365 => ([17,239,3361],[(3,3920,16),(2,4138621,2954),(2,1619512524,46647)])
    | 366 => ([13,41,109,241],[])
    | 367 => ([3,3,3,3,3,5,11813],[(3,79096,14),(3,19397596,374),(2,132404503,7983),(3,781962736953523,19796),(2,780060414244,445064)])
    | 368 => ([5,7,7,60041],[(3,21437,32),(2,3839875210412,1124127)])
    | 369 => ([5,5,13,19,2441],[(3,7278,4),(3,143903,19),(2,4572877,1764),(2,2662055403,38379),(2,22474004728,99404)])
    | 370 => ([3,83,62017],[])
    | 371 => ([29,41,53,251],[(3,19322,6),(3,88233,6),(3,847171237,209),(3,6980037501,1808)])
    | 372 => ([5,5,11,13,23,197],[(4,7320,8),(3,480596,39),(2,74596,129),(2,65860,62),(3,292455971,569),(2,15484094,798),(2,30104596,2454),(2,101950546,404),(2,477621666,2571),(2,10937423346,5329),(2,63802072921,163914),(2,183006827096,650504)])
    | 373 => ([3,5,17,193,337],[(3,2456,2),(3,5291907,49),(2,41208,233),(3,26676693377,2365),(2,25026388,3266),(2,1834180558,61230),(2,1114411412661,776681)])
    | 374 => ([5,73,181,257],[])
    | 375 => ([7,37,229,293],[(3,25326,24),(3,3583903,212),(2,29670,198),(2,3080973322786,1285589)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit79 : Nat.Prime 79 := by norm_num
  have lit83 : Nat.Prime 83 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit193 : Nat.Prime 193 := by norm_num
  have lit197 : Nat.Prime 197 := by norm_num
  have lit227 : Nat.Prime 227 := by norm_num
  have lit229 : Nat.Prime 229 := by norm_num
  have lit233 : Nat.Prime 233 := by norm_num
  have lit239 : Nat.Prime 239 := by norm_num
  have lit241 : Nat.Prime 241 := by norm_num
  have lit251 : Nat.Prime 251 := by norm_num
  have lit257 : Nat.Prime 257 := by norm_num
  have lit293 : Nat.Prime 293 := by norm_num
  have lit337 : Nat.Prime 337 := by norm_num
  have lit569 : Nat.Prime 569 := by norm_num
  have lit661 : Nat.Prime 661 := by norm_num
  have lit1493 : Nat.Prime 1493 := by norm_num
  have lit2441 : Nat.Prime 2441 := by norm_num
  have lit3361 : Nat.Prime 3361 := by norm_num
  have lit10861 : Nat.Prime 10861 := by norm_num
  have lit11813 : Nat.Prime 11813 := by norm_num
  have lit52457 : Nat.Prime 52457 := by norm_num
  have lit53377 : Nat.Prime 53377 := by norm_num
  have lit60041 : Nat.Prime 60041 := by norm_num
  have lit62017 : Nat.Prime 62017 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,5,89,569] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,13,61,227] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([229,52457] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,7,11,53377] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,233,10861] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,47,1493] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,17,79,661] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,239,3361] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,41,109,241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,3,3,5,11813] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,7,60041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,19,2441] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,83,62017] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([29,41,53,251] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,11,13,23,197] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,17,193,337] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,73,181,257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,37,229,293] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage16 (i : ℕ) (lo : 376 ≤ i) (hi : i≤397) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 376 => ([3,3,29,61,1117],[(2,9888898,2018),(2,4560258163,15590),(2,39988387318,142928)])
    | 377 => ([5,101,137,263],[(3,2105434,99),(2,143071,144),(2,3122414146,52159)])
    | 378 => ([5,53,70241],[])
    | 379 => ([3,5,13,89,1097],[(3,2077,10),(2,67328,194),(2,986164,283),(3,84969415028,2164),(2,123063483,8746),(3,10350310040653278,314809),(3,1791628851429305496,607708)])
    | 380 => ([157,269,461],[])
    | 381 => ([17,29,149,271],[(4,69774,16),(3,57940757254,557),(2,2002318418,4878)])
    | 382 => ([3,5,7,13,17,877],[(4,1200,4),(4,18346,14),(3,29659,32),(3,642610,67),(2,42646,254),(3,50112471,214),(3,121870885,305),(3,13540992331,1223),(2,45971971,3399),(2,819598671,3854),(3,87086095922902,1223),(2,5982761648,3854),(2,8972366071,3854),(3,77669896771167221,433584),(2,1337136626689,642310),(3,1759912187532813346,1029944)])
    | 383 => ([5,5,11,75641],[(2,73195668262,210672)])
    | 384 => ([5,277,15349],[])
    | 385 => ([3,3,13,31,53,113],[(4,3280,5),(3,505230,64),(2,254464,218),(3,120265681,968),(2,497317,101),(2,7779775,4193),(2,33010213,4352),(2,3575378315,68429),(3,2454811612421872,37580),(2,171725129563,373868),(2,361216412806,302000)])
    | 386 => ([281,78977],[])
    | 387 => ([5,37,283,433],[(3,30059,25),(3,9521038596,1869),(2,139276525,11828)])
    | 388 => ([3,5,19,137,593],[(3,3429,15),(3,28750801,236),(2,2048260,410),(3,9879604144,2428),(3,103468436828,1003),(2,36429368170,155183),(2,755840276999,1048834)])
    | 389 => ([5,7,41,16477],[(3,34460,33),(2,2094422328,15769),(2,11330078469853,1745854)])
    | 390 => ([17,17,83537],[])
    | 391 => ([3,97,84697],[])
    | 392 => ([5,13,293,1321],[])
    | 393 => ([5,59,87041],[(2,3995127462,340)])
    | 394 => ([3,3,3,5,5,11,3529],[(3,1903,14),(3,31278,19),(3,285403,104),(3,45118903,239),(3,59652031427653,51074),(3,6465306943999403,174589),(2,219188715403,262814),(2,2413244153578,1533254)])
    | 395 => ([13,23,89417],[(4,14280,6),(2,389369623714,981142)])
    | 396 => ([7,43,90617],[(3,39753,42),(2,8605236900146,2472499)])
    | 397 => ([3,5,5,101,3673],[(3,8346,4),(2,219321,419),(2,10799959,3343),(3,258446115398971,29054),(2,3256761533346,194339)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit263 : Nat.Prime 263 := by norm_num
  have lit269 : Nat.Prime 269 := by norm_num
  have lit271 : Nat.Prime 271 := by norm_num
  have lit277 : Nat.Prime 277 := by norm_num
  have lit281 : Nat.Prime 281 := by norm_num
  have lit283 : Nat.Prime 283 := by norm_num
  have lit293 : Nat.Prime 293 := by norm_num
  have lit433 : Nat.Prime 433 := by norm_num
  have lit461 : Nat.Prime 461 := by norm_num
  have lit593 : Nat.Prime 593 := by norm_num
  have lit877 : Nat.Prime 877 := by norm_num
  have lit1097 : Nat.Prime 1097 := by norm_num
  have lit1117 : Nat.Prime 1117 := by norm_num
  have lit1321 : Nat.Prime 1321 := by norm_num
  have lit3529 : Nat.Prime 3529 := by norm_num
  have lit3673 : Nat.Prime 3673 := by norm_num
  have lit15349 : Nat.Prime 15349 := by norm_num
  have lit16477 : Nat.Prime 16477 := by norm_num
  have lit70241 : Nat.Prime 70241 := by norm_num
  have lit75641 : Nat.Prime 75641 := by norm_num
  have lit78977 : Nat.Prime 78977 := by norm_num
  have lit83537 : Nat.Prime 83537 := by norm_num
  have lit84697 : Nat.Prime 84697 := by norm_num
  have lit87041 : Nat.Prime 87041 := by norm_num
  have lit89417 : Nat.Prime 89417 := by norm_num
  have lit90617 : Nat.Prime 90617 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,29,61,1117] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,101,137,263] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,53,70241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,89,1097] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([157,269,461] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,29,149,271] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,13,17,877] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,11,75641] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,277,15349] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,13,31,53,113] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([281,78977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,283,433] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,19,137,593] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,41,16477] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,17,83537] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,97,84697] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,293,1321] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,59,87041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,5,5,11,3529] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,23,89417] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,43,90617] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,101,3673] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage17 (i : ℕ) (lo : 398 ≤ i) (hi : i≤421) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 398 => ([5,13,17,61,421],[])
    | 399 => ([5,17,307,1109],[(3,82528,84),(2,1208078,1096),(2,248414159,3314)])
    | 400 => ([3,29,37,89,103],[(3,8984344,170),(2,4227686,1166),(2,4620433,1949),(2,6434358,136),(2,59916592521,16101),(2,63160772728,21263),(2,110168858143,34435)])
    | 401 => ([311,96737],[(2,4349912179,12470)])
    | 402 => ([5,313,19597],[])
    | 403 => ([3,3,5,7,99241],[(3,4630,11),(3,45562,32),(2,99834151012,59312),(2,3793125181387,1250204),(2,12657023654287,3036542)])
    | 404 => ([5,317,20101],[])
    | 405 => ([11,13,29,7829],[(2,113955,75),(3,480607904592007,44925),(2,29238425080,170189)])
    | 406 => ([3,107,257,401],[])
    | 407 => ([5,17,19,41,509],[(3,149846,19),(2,34271,4),(2,211385,169),(3,20916633221,3079),(2,44514236,7295),(2,277168974,6277),(2,55152079260,214967)])
    | 408 => ([5,5,13,149,709],[])
    | 409 => ([3,5,73,109,293],[(3,312134,71),(2,279203,459),(3,1000197028,784),(2,737756635,10160),(2,1098677653,29344),(2,4601562578,27154),(2,3287087440753,968270)])
    | 410 => ([7,29,47,3733],[(4,1200,4),(3,51911,18),(2,281681750423,13955),(2,12270810094550,2070838)])
    | 411 => ([13,331,8429],[(5,285729,10),(3,516735313317,7540)])
    | 412 => ([3,3,5,37,41,541],[(3,476752,86),(2,203296,209),(2,48473896,3899),(3,10922279315971,209),(2,2930211022,653),(2,47133529771,3899),(2,2703916039171,1201673)])
    | 413 => ([5,67,112241],[(3,684654720331264,63574)])
    | 414 => ([5,337,22717],[])
    | 415 => ([3,17,113,6761],[])
    | 416 => ([11,17,31,6841],[(4,7320,8),(3,3718148,118),(2,3810513063,10502),(2,524780109155,462008)])
    | 417 => ([5,7,7,7,101,233],[(3,58824,18),(2,40586,81),(3,96184971,144),(2,59269885,9867),(2,530492546,10749),(2,4704996771,44584),(3,126015594164532241221,3103874)])
    | 418 => ([3,5,13,23,9157],[(3,1687,2),(3,6083,16),(3,35032,23),(2,1990362,62),(2,450864310,18779),(2,316819362987,1016892),(2,2224421627737,238547),(2,6659869407890,595670)])
    | 419 => ([5,5,347,4817],[(2,169784153,5739)])
    | 420 => ([61,349,1997],[])
    | 421 => ([3,3,3,13,123217],[(4,3280,5),(3,1718758139304891,85193),(2,456362299138,824495)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit103 : Nat.Prime 103 := by norm_num
  have lit107 : Nat.Prime 107 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit233 : Nat.Prime 233 := by norm_num
  have lit257 : Nat.Prime 257 := by norm_num
  have lit293 : Nat.Prime 293 := by norm_num
  have lit307 : Nat.Prime 307 := by norm_num
  have lit311 : Nat.Prime 311 := by norm_num
  have lit313 : Nat.Prime 313 := by norm_num
  have lit317 : Nat.Prime 317 := by norm_num
  have lit331 : Nat.Prime 331 := by norm_num
  have lit337 : Nat.Prime 337 := by norm_num
  have lit347 : Nat.Prime 347 := by norm_num
  have lit349 : Nat.Prime 349 := by norm_num
  have lit401 : Nat.Prime 401 := by norm_num
  have lit421 : Nat.Prime 421 := by norm_num
  have lit509 : Nat.Prime 509 := by norm_num
  have lit541 : Nat.Prime 541 := by norm_num
  have lit709 : Nat.Prime 709 := by norm_num
  have lit1109 : Nat.Prime 1109 := by norm_num
  have lit1997 : Nat.Prime 1997 := by norm_num
  have lit3733 : Nat.Prime 3733 := by norm_num
  have lit4817 : Nat.Prime 4817 := by norm_num
  have lit6761 : Nat.Prime 6761 := by norm_num
  have lit6841 : Nat.Prime 6841 := by norm_num
  have lit7829 : Nat.Prime 7829 := by norm_num
  have lit8429 : Nat.Prime 8429 := by norm_num
  have lit9157 : Nat.Prime 9157 := by norm_num
  have lit19597 : Nat.Prime 19597 := by norm_num
  have lit20101 : Nat.Prime 20101 := by norm_num
  have lit22717 : Nat.Prime 22717 := by norm_num
  have lit96737 : Nat.Prime 96737 := by norm_num
  have lit99241 : Nat.Prime 99241 := by norm_num
  have lit112241 : Nat.Prime 112241 := by norm_num
  have lit123217 : Nat.Prime 123217 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,17,61,421] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,307,1109] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,29,37,89,103] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([311,96737] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,313,19597] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,7,99241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,317,20101] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,13,29,7829] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,107,257,401] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,19,41,509] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,149,709] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,73,109,293] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,29,47,3733] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,331,8429] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,37,41,541] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,67,112241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,337,22717] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,17,113,6761] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,17,31,6841] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,7,7,101,233] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,23,9157] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,347,4817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([61,349,1997] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,13,123217] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage18 (i : ℕ) (lo : 422 ≤ i) (hi : i≤443) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 422 => ([5,5,5,353,997],[])
    | 423 => ([5,71,126041],[(2,317416218837,114717)])
    | 424 => ([3,5,7,13,17,37,53],[(3,8403,4),(3,66325,2),(3,147318,88),(2,27328,179),(3,11477637,25),(3,24801815,165),(2,271003,284),(2,261978,529),(3,49962028,59),(3,1813762030,62),(2,1182443,1362),(2,4178137,218),(2,10218028,2909),(2,7654020,1838),(3,64549731262,1172),(2,23287764,3504),(2,42470428,7499),(2,75243028,8009),(3,24404544153,10644),(2,405792103,20199),(2,206265802,18821),(2,922763272,18821),(3,119107828357528,44314),(2,7512963790,18821),(2,14269544187,44314),(3,20206602647019778,10644),(2,85107886528,171779),(2,89961908753,381924),(2,1065523465478,318854),(2,8580509823056,2185726),(2,23042579842453,1318964)])
    | 425 => ([157,359,821],[(2,4607729350,64952)])
    | 426 => ([19,19,130337],[])
    | 427 => ([3,5,11,11,26357],[(2,20146,74),(2,168371,294),(2,159917757,9575),(2,363483545584,88646),(2,5743174126640,2697989)])
    | 428 => ([5,73,133241],[])
    | 429 => ([5,29,367,929],[(3,2555778,64),(2,558631,352),(2,18074363253,109974)])
    | 430 => ([3,3,41,136177],[])
    | 431 => ([7,13,53,10589],[(3,2077,10),(3,74438,41),(2,71193771,10134),(2,39290129200618,899610)])
    | 432 => ([5,17,373,1637],[])
    | 433 => ([3,5,5,5,17,8273],[(3,3920,16),(3,7812,17),(2,105937,67),(3,239349466982,5720),(3,1359179451267782,88450),(2,9724782187,121542),(2,11773284454062,1776142)])
    | 434 => ([5,13,29,28429],[])
    | 435 => ([97,379,1481],[])
    | 436 => ([3,127,145177],[(2,45198699394,168428)])
    | 437 => ([5,13,37,61,383],[(3,254971,49),(3,3870221,99),(2,76621,249),(2,141065,62),(2,564072,127),(2,1989215,432),(2,20092918471,138109)])
    | 438 => ([5,7,11,53,2797],[(4,1200,4),(3,83187,52),(2,195475,536),(3,6256169937,907),(3,10774401210765,5299),(2,2296163887,86412),(2,484917750306,732519),(2,66433075387387,436037)])
    | 439 => ([3,3,5,29,43,1033],[(3,5066,6),(3,12028,14),(2,26932,122),(2,224653,644),(2,3985519,644),(2,11757428,3329),(2,346823374,23989),(2,1825808728,18824),(2,56884399861,83903),(3,177195668547750403,561149),(2,5427954166126,2959775)])
    | 440 => ([389,151337],[])
    | 441 => ([17,23,152897],[(3,2456,2),(3,898166827219094,115270),(2,1476343215681,1338446)])
    | 442 => ([3,5,131,30893],[(4,18346,14),(2,111546,349),(2,7280618908,66251),(2,10007247529530,3773411)])
    | 443 => ([5,79,156041],[(2,421823587212,580887)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit71 : Nat.Prime 71 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit79 : Nat.Prime 79 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit127 : Nat.Prime 127 := by norm_num
  have lit131 : Nat.Prime 131 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit353 : Nat.Prime 353 := by norm_num
  have lit359 : Nat.Prime 359 := by norm_num
  have lit367 : Nat.Prime 367 := by norm_num
  have lit373 : Nat.Prime 373 := by norm_num
  have lit379 : Nat.Prime 379 := by norm_num
  have lit383 : Nat.Prime 383 := by norm_num
  have lit389 : Nat.Prime 389 := by norm_num
  have lit821 : Nat.Prime 821 := by norm_num
  have lit929 : Nat.Prime 929 := by norm_num
  have lit997 : Nat.Prime 997 := by norm_num
  have lit1033 : Nat.Prime 1033 := by norm_num
  have lit1481 : Nat.Prime 1481 := by norm_num
  have lit1637 : Nat.Prime 1637 := by norm_num
  have lit2797 : Nat.Prime 2797 := by norm_num
  have lit8273 : Nat.Prime 8273 := by norm_num
  have lit10589 : Nat.Prime 10589 := by norm_num
  have lit26357 : Nat.Prime 26357 := by norm_num
  have lit28429 : Nat.Prime 28429 := by norm_num
  have lit30893 : Nat.Prime 30893 := by norm_num
  have lit126041 : Nat.Prime 126041 := by norm_num
  have lit130337 : Nat.Prime 130337 := by norm_num
  have lit133241 : Nat.Prime 133241 := by norm_num
  have lit136177 : Nat.Prime 136177 := by norm_num
  have lit145177 : Nat.Prime 145177 := by norm_num
  have lit151337 : Nat.Prime 151337 := by norm_num
  have lit152897 : Nat.Prime 152897 := by norm_num
  have lit156041 : Nat.Prime 156041 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,353,997] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,71,126041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,13,17,37,53] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([157,359,821] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([19,19,130337] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,11,11,26357] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,73,133241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,367,929] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,41,136177] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,13,53,10589] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,373,1637] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,5,17,8273] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,29,28429] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([97,379,1481] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,127,145177] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,37,61,383] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,11,53,2797] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,29,43,1033] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([389,151337] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([17,23,152897] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,131,30893] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,79,156041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage19 (i : ℕ) (lo : 444 ≤ i) (hi : i≤459) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 444 => ([5,5,5,13,97,397],[])
    | 445 => ([3,7,19,113,1409],[(3,92596,53),(3,937666,64),(2,1729321,710),(2,31659880,1307),(2,1693188733,13391),(2,22082024603,10573),(3,255548060175692021827,8767508)])
    | 446 => ([401,160817],[])
    | 447 => ([5,5,13,31,73,89],[(4,14280,6),(3,18805221,279),(3,16415596,144),(2,93121,259),(2,252739,71),(2,306988,526),(2,141647096,16204),(3,13851760523971,5154),(2,341884271,30074),(2,2072535640,56062),(2,4360739113971,1914204)])
    | 448 => ([3,3,3,3,5,41,4001],[(3,9841,23),(3,1384114,86),(2,657922,455),(2,29567839,9518),(2,3631368064,81536),(2,95549309806,405617),(2,9782951194966,405617)])
    | 449 => ([5,11,17,37,1949],[(4,69774,16),(3,1747528,24),(2,4451303,764),(2,91362978,9174),(2,2100822907,16970),(3,3047291183907028,145604),(2,470126452117,377535)])
    | 450 => ([13,17,409,757],[])
    | 451 => ([3,137,168937],[])
    | 452 => ([5,7,59,109,313],[(3,34471,4),(3,102689,6),(3,260862304,697),(3,465428525096,6584),(2,129756015,950),(2,631632671,11924),(3,4977356112474231,223493),(2,56220304048021,4931639)])
    | 453 => ([5,41,83,4201],[(3,63226,4),(2,4063890,3561),(2,23988240849,32968)])
    | 454 => ([3,5,139,34781],[(3,1903,14),(2,164228,379),(2,5485976644,15896),(2,4831050923073,1476698)])
    | 455 => ([337,419,521],[])
    | 456 => ([421,177257],[])
    | 457 => ([3,3,5,13,47,2753],[(4,3280,5),(4,13737721,49),(3,35982346,374),(3,256494721,629),(3,5100460609,1193),(2,3701011,699),(3,13374423197005,3452),(3,1406280879405971,699),(2,1313749121071,895424),(2,1064778675421,1886504),(2,17187354413824,1110158)])
    | 458 => ([5,5,17,29,6229],[])
    | 459 => ([5,7,61,36469],[(3,113490,51),(2,1303707434,31483),(2,69332246126403,1089084)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit47 : Nat.Prime 47 := by norm_num
  have lit59 : Nat.Prime 59 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit83 : Nat.Prime 83 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit113 : Nat.Prime 113 := by norm_num
  have lit137 : Nat.Prime 137 := by norm_num
  have lit139 : Nat.Prime 139 := by norm_num
  have lit313 : Nat.Prime 313 := by norm_num
  have lit337 : Nat.Prime 337 := by norm_num
  have lit397 : Nat.Prime 397 := by norm_num
  have lit401 : Nat.Prime 401 := by norm_num
  have lit409 : Nat.Prime 409 := by norm_num
  have lit419 : Nat.Prime 419 := by norm_num
  have lit421 : Nat.Prime 421 := by norm_num
  have lit521 : Nat.Prime 521 := by norm_num
  have lit757 : Nat.Prime 757 := by norm_num
  have lit1409 : Nat.Prime 1409 := by norm_num
  have lit1949 : Nat.Prime 1949 := by norm_num
  have lit2753 : Nat.Prime 2753 := by norm_num
  have lit4001 : Nat.Prime 4001 := by norm_num
  have lit4201 : Nat.Prime 4201 := by norm_num
  have lit6229 : Nat.Prime 6229 := by norm_num
  have lit34781 : Nat.Prime 34781 := by norm_num
  have lit36469 : Nat.Prime 36469 := by norm_num
  have lit160817 : Nat.Prime 160817 := by norm_num
  have lit168937 : Nat.Prime 168937 := by norm_num
  have lit177257 : Nat.Prime 177257 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,5,13,97,397] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,7,19,113,1409] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([401,160817] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,31,73,89] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,3,5,41,4001] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,17,37,1949] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,17,409,757] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,137,168937] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,59,109,313] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,41,83,4201] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,139,34781] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([337,419,521] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([421,177257] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,13,47,2753] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,17,29,6229] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,61,36469] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage20 (i : ℕ) (lo : 460 ≤ i) (hi : i≤481) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 460 => ([3,11,13,184057],[(4,7320,8),(3,44742730932833188,420599),(2,3166041599836,604656)])
    | 461 => ([37,431,5021],[(2,25749690697,58781)])
    | 462 => ([5,433,37501],[])
    | 463 => ([3,5,13,29,14557],[(5,285729,10),(3,12194,17),(2,2302237,452),(2,81626503,6653),(3,716853796520494687,763617),(3,7404525166710918687,1200327),(2,18592524007514,2466786)])
    | 464 => ([5,19,23,38197],[(3,3429,15),(3,1040278,39),(2,625396678240,653676),(2,10739259606228,424494)])
    | 465 => ([439,192737],[(2,35841252004,24845)])
    | 466 => ([3,3,7,7,17,17,673],[(4,1200,4),(3,125023,32),(3,1042548,67),(2,589396,662),(3,4960465485,543),(3,2599861281,928),(2,225409432,16727),(2,1223862979,5639),(3,164151873427951,15061),(2,288851895139,175235),(2,1687088105181,1216366),(2,64710340398175,6662282)])
    | 467 => ([5,17,443,2309],[(3,382221,84),(2,1222271,1849),(2,1414064736,38793)])
    | 468 => ([5,29,89,6829],[])
    | 469 => ([3,5,5,149,7993],[(3,7278,4),(3,71120903,674),(2,15373480,281),(2,27295570403,88204),(2,10704585759528,367959)])
    | 470 => ([13,13,449,1193],[])
    | 471 => ([11,41,203417],[])
    | 472 => ([3,5,5,151,8209],[(3,305221,29),(2,490221,709),(2,238915705,24146),(2,78476013346,122654),(2,7300750724521,2092814)])
    | 473 => ([5,7,13,207041],[(3,137312,32),(2,38679477203,52569),(2,131380028963787,673692)])
    | 474 => ([5,37,457,1129],[])
    | 475 => ([3,3,3,17,109,1933],[(3,733553,43),(2,686029,806),(2,3228563,1787),(2,2585088,521),(2,71900743,1787),(2,107206780,12119),(2,1022646585,23717),(3,3881727477117211,220883)])
    | 476 => ([13,461,16349],[])
    | 477 => ([5,53,463,809],[(2,37671,59),(2,468656,79),(2,28545657471,121429)])
    | 478 => ([3,5,31,101,2141],[(3,1687,2),(3,14895,8),(3,663322,245),(3,107801476222,4190),(2,60747212,14082),(2,75210082312,40587),(3,16459197265292618812,2663312),(2,27717273079587,2230830)])
    | 479 => ([5,181,241,467],[(3,1951008,111),(2,617353,739),(3,59313961858139,18573)])
    | 480 => ([7,67,219977],[(3,150381,11),(2,75164038827226,10992835)])
    | 481 => ([3,61,157,3637],[(3,130796578560,249),(2,41337144948,84063),(2,152860465387,131344)])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit31 : Nat.Prime 31 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit61 : Nat.Prime 61 := by norm_num
  have lit67 : Nat.Prime 67 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit101 : Nat.Prime 101 := by norm_num
  have lit109 : Nat.Prime 109 := by norm_num
  have lit149 : Nat.Prime 149 := by norm_num
  have lit151 : Nat.Prime 151 := by norm_num
  have lit157 : Nat.Prime 157 := by norm_num
  have lit181 : Nat.Prime 181 := by norm_num
  have lit241 : Nat.Prime 241 := by norm_num
  have lit431 : Nat.Prime 431 := by norm_num
  have lit433 : Nat.Prime 433 := by norm_num
  have lit439 : Nat.Prime 439 := by norm_num
  have lit443 : Nat.Prime 443 := by norm_num
  have lit449 : Nat.Prime 449 := by norm_num
  have lit457 : Nat.Prime 457 := by norm_num
  have lit461 : Nat.Prime 461 := by norm_num
  have lit463 : Nat.Prime 463 := by norm_num
  have lit467 : Nat.Prime 467 := by norm_num
  have lit673 : Nat.Prime 673 := by norm_num
  have lit809 : Nat.Prime 809 := by norm_num
  have lit1129 : Nat.Prime 1129 := by norm_num
  have lit1193 : Nat.Prime 1193 := by norm_num
  have lit1933 : Nat.Prime 1933 := by norm_num
  have lit2141 : Nat.Prime 2141 := by norm_num
  have lit2309 : Nat.Prime 2309 := by norm_num
  have lit3637 : Nat.Prime 3637 := by norm_num
  have lit5021 : Nat.Prime 5021 := by norm_num
  have lit6829 : Nat.Prime 6829 := by norm_num
  have lit7993 : Nat.Prime 7993 := by norm_num
  have lit8209 : Nat.Prime 8209 := by norm_num
  have lit14557 : Nat.Prime 14557 := by norm_num
  have lit16349 : Nat.Prime 16349 := by norm_num
  have lit37501 : Nat.Prime 37501 := by norm_num
  have lit38197 : Nat.Prime 38197 := by norm_num
  have lit184057 : Nat.Prime 184057 := by norm_num
  have lit192737 : Nat.Prime 192737 := by norm_num
  have lit203417 : Nat.Prime 203417 := by norm_num
  have lit207041 : Nat.Prime 207041 := by norm_num
  have lit219977 : Nat.Prime 219977 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,11,13,184057] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([37,431,5021] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,433,37501] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,13,29,14557] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,19,23,38197] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([439,192737] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,7,7,17,17,673] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,443,2309] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,29,89,6829] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,149,7993] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,13,449,1193] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([11,41,203417] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,5,151,8209] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,7,13,207041] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,37,457,1129] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,3,17,109,1933] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,461,16349] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,53,463,809] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,31,101,2141] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,181,241,467] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([7,67,219977] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,61,157,3637] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem offsetPage21 (i : ℕ) (lo : 482 ≤ i) (hi : i≤492) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  let tab : ℕ → List ℕ × List (ℕ×ℕ×ℕ)
    | 482 => ([5,11,43,73,613],[(3,135096,19),(3,3935596,214),(2,7389046,3429),(3,37153231197,261),(2,132487321,11824),(2,296680370,16812),(2,155824839087,135121),(3,3564055976154035240,1835583)])
    | 483 => ([5,5,13,17,19,1021],[(3,2077,10),(3,74687,67),(3,2590143,101),(2,55312,192),(2,473046,339),(2,20124062,4742),(2,144329904,339),(2,600919062,18717),(2,1565176987,18717),(2,110708749687,69767),(2,1247985819662,416907)])
    | 484 => ([3,3,5,17,53,2677],[(3,97267,50),(2,594103,359),(2,93501778,4334),(2,786892378,13019),(2,68379707506,334259),(2,402280474603,93329),(2,30505269566938,1185545)])
    | 485 => ([269,479,853],[(2,29409819133,158648)])
    | 486 => ([13,37,401,577],[])
    | 487 => ([3,5,7,23,29,1609],[(3,4630,11),(3,19322,6),(3,164254,62),(2,427696,39),(2,4635571,2384),(3,73380886463,1166),(3,101617942596,3174),(2,28477921,7169),(2,390106615,1565),(3,9203256263461,25700),(2,6541287871,88451),(2,1513011141771,1161654),(3,19603319596016885221,3245309),(2,42112373704376,1938801),(2,220635898981771,13744034)])
    | 488 => ([5,97,235241],[])
    | 489 => ([5,13,41,89,487],[(3,5694,4),(3,268153,49),(3,524716,81),(2,1962378,2259),(2,3241619,2751),(2,23471853,3819),(2,43730361703,119519)])
    | 490 => ([3,163,239137],[])
    | 491 => ([53,491,4549],[(3,60643,6),(2,6893379,231)])
    | 492 => ([5,17,29,173,281],[])
    | _ => ([],[])
  refine ⟨(tab i).1,(tab i).2,?_⟩
  have lit3 : Nat.Prime 3 := by norm_num
  have lit5 : Nat.Prime 5 := by norm_num
  have lit7 : Nat.Prime 7 := by norm_num
  have lit11 : Nat.Prime 11 := by norm_num
  have lit13 : Nat.Prime 13 := by norm_num
  have lit17 : Nat.Prime 17 := by norm_num
  have lit19 : Nat.Prime 19 := by norm_num
  have lit23 : Nat.Prime 23 := by norm_num
  have lit29 : Nat.Prime 29 := by norm_num
  have lit37 : Nat.Prime 37 := by norm_num
  have lit41 : Nat.Prime 41 := by norm_num
  have lit43 : Nat.Prime 43 := by norm_num
  have lit53 : Nat.Prime 53 := by norm_num
  have lit73 : Nat.Prime 73 := by norm_num
  have lit89 : Nat.Prime 89 := by norm_num
  have lit97 : Nat.Prime 97 := by norm_num
  have lit163 : Nat.Prime 163 := by norm_num
  have lit173 : Nat.Prime 173 := by norm_num
  have lit269 : Nat.Prime 269 := by norm_num
  have lit281 : Nat.Prime 281 := by norm_num
  have lit401 : Nat.Prime 401 := by norm_num
  have lit479 : Nat.Prime 479 := by norm_num
  have lit487 : Nat.Prime 487 := by norm_num
  have lit491 : Nat.Prime 491 := by norm_num
  have lit577 : Nat.Prime 577 := by norm_num
  have lit613 : Nat.Prime 613 := by norm_num
  have lit853 : Nat.Prime 853 := by norm_num
  have lit1021 : Nat.Prime 1021 := by norm_num
  have lit1609 : Nat.Prime 1609 := by norm_num
  have lit2677 : Nat.Prime 2677 := by norm_num
  have lit4549 : Nat.Prime 4549 := by norm_num
  have lit235241 : Nat.Prime 235241 := by norm_num
  have lit239137 : Nat.Prime 239137 := by norm_num
  interval_cases i
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,11,43,73,613] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,5,13,17,19,1021] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,3,5,17,53,2677] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([269,479,853] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([13,37,401,577] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,5,7,23,29,1609] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,97,235241] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,13,41,89,487] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([3,163,239137] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([53,491,4549] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp
    all_goals subst p <;> assumption
  · refine ⟨by decide, ?_, by decide⟩
    intro p hp
    change p∈([5,17,29,173,281] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    all_goals subst p <;> assumption
end GPQuarticExact
end

section
namespace GPQuarticExact
theorem highAll (i : ℕ) (hi : i≤492) : ∃ ps l, Cover (2*(i:ℤ)-492) ps l := by
  by_cases cut0 : i≤20
  · exact offsetPage00 i (by omega) cut0
  by_cases cut1 : i≤42
  · exact offsetPage01 i (by omega) cut1
  by_cases cut2 : i≤57
  · exact offsetPage02 i (by omega) cut2
  by_cases cut3 : i≤77
  · exact offsetPage03 i (by omega) cut3
  by_cases cut4 : i≤98
  · exact offsetPage04 i (by omega) cut4
  by_cases cut5 : i≤122
  · exact offsetPage05 i (by omega) cut5
  by_cases cut6 : i≤143
  · exact offsetPage06 i (by omega) cut6
  by_cases cut7 : i≤168
  · exact offsetPage07 i (by omega) cut7
  by_cases cut8 : i≤186
  · exact offsetPage08 i (by omega) cut8
  by_cases cut9 : i≤218
  · exact offsetPage09 i (by omega) cut9
  by_cases cut10 : i≤250
  · exact offsetPage10 i (by omega) cut10
  by_cases cut11 : i≤282
  · exact offsetPage11 i (by omega) cut11
  by_cases cut12 : i≤312
  · exact offsetPage12 i (by omega) cut12
  by_cases cut13 : i≤330
  · exact offsetPage13 i (by omega) cut13
  by_cases cut14 : i≤357
  · exact offsetPage14 i (by omega) cut14
  by_cases cut15 : i≤375
  · exact offsetPage15 i (by omega) cut15
  by_cases cut16 : i≤397
  · exact offsetPage16 i (by omega) cut16
  by_cases cut17 : i≤421
  · exact offsetPage17 i (by omega) cut17
  by_cases cut18 : i≤443
  · exact offsetPage18 i (by omega) cut18
  by_cases cut19 : i≤459
  · exact offsetPage19 i (by omega) cut19
  by_cases cut20 : i≤481
  · exact offsetPage20 i (by omega) cut20
  exact offsetPage21 i (by omega) (by omega)
end GPQuarticExact
end

section
open GPWeightedCutoff Finset
namespace GPQuarticExact
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
theorem small3 : ∀ r : Fin 800, Z 3 (r.val:ℤ)%6561=0 → r.val=283 := by decide
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
theorem small5 : ∀ r : Fin 1200, Z 5 (r.val:ℤ)%390625≠0 := by decide
theorem readZ (a r j : ℤ) (h1 : P r=a^4*j) (h2 : a^4 ∣ 128*j-Q r) : a^8 ∣ Z a r := by
  obtain ⟨k,K⟩ := h2
  refine ⟨k,?_⟩
  unfold Z;rw [h1];linear_combination a^4*K
theorem small3third :
    ¬ (denom 283 3 4 ≡ denom 284 3 4 [MOD 3^(4*(283+1))]) := by
  intro H
  have K : (3^4)^4 ∣ 3^(4*(283+1)) := by rw [← pow_mul];apply pow_dvd_pow;decide
  have G := (trunc 283 3 4 4 (by decide)).symm.trans ((H.of_dvd K).trans (trunc 284 3 4 4 (by decide)))
  have choose3 (n : ℕ) (hn : 2≤n) : n.choose 3=n*(n-1)*(n-2)/6 := by
    have e := Nat.choose_succ_right_eq n 2
    have f := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right] at f
    have O : 6*n.choose 3=n*(n-1)*(n-2) := by
      calc _ = (n.choose 3*3)*2 := by ring
           _ = ((n-2)*n.choose 2)*2 := by rw [e];ring
           _ = (n-2)*(n.choose 2*2) := by ring
           _ = _ := by rw [f];ring
    omega
  norm_num [cut,Finset.sum_range_succ, Nat.choose_two_right,choose3] at G
end GPQuarticExact
end

section
open GPWeightedCutoff
namespace GPQuarticExact
theorem lowAllContradiction (a r j : ℕ) (ha : 7≤a) (odd : a%2=1)
    (low : r<100*(a+1)) (D : P r=(a:ℤ)^4*j) (Q4 : (a:ℤ)^4∣128*(j:ℤ)-Q r) : False := by
  have B : a<600 := by
    by_cases q : 101≤a
    · have R : (r:ℝ)+1≤((a:ℝ)+1)*100 := by exact_mod_cast (show r+1≤(a+1)*100 by omega)
      have V:=digitWeight a r j 100 q (by norm_num) R D Q4
      exact_mod_cast (show (a:ℝ)<600 by linarith)
    · omega
  obtain ⟨l,L⟩:=lowAll a ha B odd
  have ap : (a:ℤ) ∣ P r := ⟨(a:ℤ)^3*j,by rw [D];ring⟩
  exact lowExcluded a r l L (by omega) low ap (readZ _ _ _ D Q4)
theorem highAllContradiction (a m r j : ℕ) (h : ℝ) (ha : 7≤a) (odd : a%2=1)
    (hh : 100≤h) (N : (r:ℝ)+1=((a:ℝ)+1)*h)
    (D : P r=(a:ℤ)^4*j) (Q4 : (a:ℤ)^4∣128*(j:ℤ)-Q r)
    (V : |((off a m r:ℤ):ℝ)|≤(82*((a:ℝ)+1)+62)/h+18/((a:ℝ)+1)^3) : False := by
  let v:=off a m r
  have ap : (a:ℤ) ∣ P r := ⟨(a:ℤ)^3*j,by rw [D];ring⟩
  obtain ⟨kd,rd,ed⟩:=offsetResidue a m r ap
  change (a:ℤ)∣(v+1)*((v+1)^2+16) at kd
  change (a:ℤ)∣8*(r:ℤ)+v+5 at rd
  change 8∣v+5*((a:ℤ)+1) at ed
  have M8:=Int.emod_eq_zero_of_dvd ed
  have oa : (a:ℤ)%2=1 := by exact_mod_cast odd
  have ev : v%2=0 := by omega
  have nv : v≠0 := by
    intro z;rw [z] at kd ed
    apply zeroImpossible a ha
    · norm_num at kd ⊢;exact kd
    · simpa only [zero_add] using ed
  have VA (w : ℤ) (hn : w ≠ 0) (he : w%2=0) : 2 ≤ w.natAbs := by
    cases w with
    | ofNat k =>
      cases k with
      | zero => exact (hn rfl).elim
      | succ k =>
        cases k with
        | zero => norm_num at he
        | succ k => change 2 ≤ k+1+1; omega
    | negSucc k =>
      cases k with
      | zero => norm_num at he
      | succ k => change 2 ≤ k+1+1; omega
  have va := VA v nv ev
  have small := highCoarse a h hh (fun hA=> digitWeight a r j h hA hh N.le D Q4)
  have size := offsetBound a v h ha hh small V
  have capR := scaleCap a r v h ha hh N va V
  obtain ⟨i,hi,iv⟩:=indexOfEven v ev size
  obtain ⟨ps,l,C⟩:=highAll i hi
  rw [iv] at C
  have kn : a∣K v := by
    obtain ⟨q,E⟩:=kd
    exact ⟨q.natAbs,by unfold K;rw [E,Int.natAbs_mul];rfl⟩
  obtain ⟨k,W⟩:=coverSelect a v ps l C kn ha odd M8
  exact highExcludes a r v (l.get k) W odd capR (readZ _ _ _ D Q4) rd
end GPQuarticExact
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

theorem ratio_cube_diff (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
    (hi : 0 ≤ i) (hi' : i+1 ≤ R) :
    0 ≤ (ratio m a (i+1))^3-(ratio m a i)^3 ∧
        (ratio m a (i+1))^3-(ratio m a i)^3 ≤ (6/R)*(ratio m a R)^3 := by
  let v := ratio m a (i+1);let w:=ratio m a i;let q:=ratio m a R
  obtain ⟨v0,vq⟩ := ratio_nonneg m a R (i+1) ha hR hU (by linarith) hi'
  obtain ⟨w0,wq⟩ := ratio_nonneg m a R i ha hR hU hi (by linarith)
  obtain ⟨D0,DU⟩ := ratio_diff m a R i ha hR hU hi hi'
  change 0 ≤ v-w at D0;change v-w ≤ (2/R)*q at DU
  change 0 ≤ v at v0;change 0 ≤ w at w0;change v ≤ q at vq;change w ≤ q at wq
  have P : 0 ≤ q := v0.trans vq
  have c2 : v^2+v*w+w^2 ≤ 3*q^2 := by
    nlinarith only [mul_self_le_mul_self v0 vq,mul_self_le_mul_self w0 wq,mul_le_mul vq wq w0 P]
  change 0 ≤ v^3-w^3 ∧ v^3-w^3 ≤ (6/R)*q^3
  rw [show v^3-w^3 = (v-w)*(v^2+v*w+w^2) by ring]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ((2/R)*q)*(3*q^2) := mul_le_mul DU c2 (by positivity) (by positivity)
    _ = _ := by ring
end GPCubicExact

end
end

section
open GPCubicExact
namespace GPQuarticExact
theorem ratio_four_diff (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
    (hi : 0 ≤ i) (hi' : i+1 ≤ R) :
    0 ≤ (ratio m a (i+1))^4-(ratio m a i)^4 ∧
        (ratio m a (i+1))^4-(ratio m a i)^4 ≤ (8/R)*(ratio m a R)^4 := by
  let v := ratio m a (i+1);let w:=ratio m a i;let q:=ratio m a R
  obtain ⟨v0,vq⟩ := ratio_nonneg m a R (i+1) ha hR hU (by linarith) hi'
  obtain ⟨w0,wq⟩ := ratio_nonneg m a R i ha hR hU hi (by linarith)
  obtain ⟨D0,DU⟩ := ratio_diff m a R i ha hR hU hi hi'
  change 0 ≤ v-w at D0;change v-w ≤ (2/R)*q at DU
  change 0 ≤ v at v0;change 0 ≤ w at w0;change v ≤ q at vq;change w ≤ q at wq
  have P : 0 ≤ q := v0.trans vq
  have vv : v^3≤q^3 := pow_le_pow_left₀ v0 vq 3
  have ww : w^3≤q^3 := pow_le_pow_left₀ w0 wq 3
  have vw : v^2*w≤q^3 := by
    have H := mul_le_mul (pow_le_pow_left₀ v0 vq 2) wq w0 (sq_nonneg q)
    nlinarith only [H]
  have wv : v*w^2≤q^3 := by
    have H := mul_le_mul vq (pow_le_pow_left₀ w0 wq 2) (sq_nonneg w) P
    nlinarith only [H]
  have K : v^3+v^2*w+v*w^2+w^3≤4*q^3 := by linarith
  change 0 ≤ v^4-w^4 ∧ v^4-w^4 ≤ (8/R)*q^4
  rw [show v^4-w^4=(v-w)*(v^3+v^2*w+v*w^2+w^3) by ring]
  refine ⟨by positivity,?_⟩
  calc _ ≤ ((2/R)*q)*(4*q^3) := mul_le_mul DU K (by positivity) (by positivity)
       _ = _ := by ring
end GPQuarticExact
end

section
open Finset
noncomputable section
open GPCubicExact
namespace GPQuarticExact
def term (m a i : ℕ) : ℕ := (m.choose i * a^i)^4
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
theorem term_step (m a i : ℕ) : (i+1)^4 * term m a (i+1) = (a*(m-i))^4 * term m a i := by
  have H : (i+1)*(m.choose (i+1)*a^(i+1))=(a*(m-i))*(m.choose i*a^i) := by
    calc _ = (m.choose (i+1)*(i+1))*(a^i*a) := by rw [pow_succ];ring
         _ = _ := by rw [Nat.choose_succ_right_eq];ring
  calc _ = ((i+1)*(m.choose (i+1)*a^(i+1)))^4 := by simp only [term,mul_pow]
       _ = _ := by rw [H];simp only [term,mul_pow]
theorem reverse_step (m a i : ℕ) (ha : 0 < a) (hi : i < m) :
    rev m a (i+1) = 1+(ratio m a (i+1))^4 * rev m a i := by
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
end GPQuarticExact

end
end

section
open GPCubicExact
namespace GPQuarticExact
theorem trueEnclosure (m a r : ℕ) (ha : 0 < a) (hr : 0 < r) (hrm : r ≤ m)
    (hU : (r:ℝ) ≤ (m:ℝ)+1-r) (hY : (ratio m a r)^4 < 1) :
    let Y:ℝ := (ratio m a r)^4
    let E:ℝ := Y*(8/(r:ℝ)*Y)/(1-Y)^3
    1 ≤ rev m a r ∧ 0 ≤ 1/(rev m a r)-(1-Y) ∧ 1/(rev m a r)-(1-Y) ≤ E := by
  let R : ℝ := r
  let Y : ℝ := (ratio m a R)^4
  let δ : ℝ := 8/R*Y
  let E : ℝ := Y*δ/(1-Y)^3
  let u := fun k : ℕ => (ratio m a k)^4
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
        exact ⟨pow_nonneg H.1 _,pow_le_pow_left₀ H.1 H.2 4⟩) (by
        intro k hk
        have K : (k:ℝ)+1 ≤ R := by dsimp [R];exact_mod_cast (show k+1≤r by omega)
        simpa [u,Y,δ] using ratio_four_diff m a R k A RP hU (by positivity) K) (by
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
end GPQuarticExact
end

section
open GPCubicExact
namespace GPQuarticExact
theorem numerator_ratio_id (m a r : ℕ) (ha : 0 < a) (hrm : r < m) :
    let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
    (num m a (r+1):ℝ)/(((a:ℝ)+1)^4*(num m a r:ℝ)) =
      1/((a:ℝ)+1)^4+(t0/((a:ℝ)+1))^4/(rev m a r) := by
  let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
  have dp : 0 < (term m a r:ℝ) := by exact_mod_cast term_pos m a r ha (by omega)
  have np : 0 < (num m a r:ℝ) := by exact_mod_cast num_pos m a r
  have ap : 0 < (a:ℝ)+1 := by positivity
  have rp : 0 < (r:ℝ)+1 := by positivity
  have h1 := congrArg (fun z : ℕ => (z:ℝ)) (term_step m a r)
  push_cast [Nat.cast_sub (by omega : r ≤ m)] at h1
  have hT : (term m a (r+1):ℝ)=t0^4*(term m a r:ℝ) := by
    dsimp [t0]
    field_simp [rp.ne']
    linear_combination h1
  rw [num_step,Nat.cast_add,hT]
  unfold rev
  change _ = 1/((a:ℝ)+1)^4+(t0/((a:ℝ)+1))^4/((num m a r:ℝ)/(term m a r:ℝ))
  field_simp [dp.ne',np.ne',ap.ne'] <;> ring

theorem wrong_side (A T RN t0 kap S : ℝ) (ha : 4 ≤ A) (ts : 1 ≤ T) (ss : 1 ≤ S)
    (tSide : A ≤ t0) (kSide : A < kap) (revLo : 0 ≤ 1/S-(1-(1/kap)^4))
    (mul1 : RN*T=1) (id : RN=1/A^4+(t0/A)^4/S) : False := by
  have a0 : 0<A := by linarith
  have k0 : 0<kap := by linarith
  have s0 : 0<S := by linarith
  have t1 : 1 ≤ t0/A := (one_le_div a0).mpr tSide
  have ww : 1 ≤ (t0/A)^4 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) t1 4
  have ks : (1/kap)^4 < 1/A^4 := by
    rw [div_pow,one_pow]
    exact one_div_lt_one_div_of_lt (pow_pos a0 4) (pow_lt_pow_left₀ kSide a0.le (by decide))
  have ws := div_le_div_of_nonneg_right ww s0.le
  have rn : 1 < RN := by linarith
  have H := mul_le_mul_of_nonneg_left ts (by linarith : 0≤RN)
  linarith
end GPQuarticExact
end

section
namespace GPQuarticExact
theorem geomBudget (R U A a u t0 kap : ℝ) (hr : 399 ≤ R) (hU : R ≤ U) (hA : 4 ≤ A)
    (aA : A=a+1) (ul : -a-2 ≤ u)
    (tk : t0=a*(U-1)/(R+1)) (ck : kap=a*U/R) (kapid : kap=A+(a+u)/R) :
    0 < kap ∧ 0 ≤ t0 ∧ t0 ≤ kap ∧ (1/kap)^4 ≤ 2/A^4 ∧
    (R+1)*(1-t0/kap) ≤ 2 ∧ 1-u/A ≤ 9/4 := by
  have P : 0<R := by linarith
  have A0 : 0<A := by linarith
  have a0 : 0<a := by linarith
  have U0 : 0<U := by linarith
  have kp : 0<kap := by rw [ck];positivity
  have tp : 0≤t0 := by rw [tk];exact div_nonneg (mul_nonneg a0.le (by linarith)) (by linarith)
  have rg : t0/kap = (R/(R+1))*(1-1/U) := by rw [tk,ck];field_simp <;> ring
  have t1 : t0/kap ≤ 1 := by
    rw [rg]
    apply (mul_le_mul (show R/(R+1)≤1 from (div_le_one (by linarith)).mpr (by linarith))
        (show 1-1/U≤1 by linarith [div_nonneg (show (0:ℝ)≤1 by norm_num) U0.le])
        (show 0≤1-1/U by have H := (div_le_one U0).mpr (show 1≤U by linarith);linarith)
        (show (0:ℝ)≤1 by norm_num)).trans
    norm_num
  have ratio : (R+1)*(1-t0/kap) ≤ 2 := by
    rw [rg]
    have id : (R+1)*(1-R/(R+1)*(1-1/U))=1+R/U := by field_simp <;> ring
    rw [id];linarith [(div_le_one U0).mpr hU]
  have k4 : (99/100)*A ≤ kap := by
    rw [kapid]
    have H : -(2:ℝ)/R ≤ (a+u)/R := div_le_div_of_nonneg_right (by linarith) P.le
    have R399 : -(2:ℝ)/399≤ -2/R := by
      have z := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<399) hr
      simpa only [neg_div] using neg_le_neg z
    linarith
  have powB : (1/kap)^4 ≤ 2/A^4 := by
    rw [div_pow,one_pow]
    apply (div_le_div_iff₀ (pow_pos kp 4) (pow_pos A0 4)).mpr
    have F := pow_le_pow_left₀ (by positivity : 0 ≤ (99/100)*A) k4 4
    nlinarith only [F,pow_nonneg A0.le 4]
  have cmax : 1-u/A ≤ 9/4 := by
    have uA : -(5/4) ≤ u/A := (le_div_iff₀ A0).mpr (by linarith)
    linarith
  exact ⟨kp,tp,(div_le_one kp).mp t1,powB,ratio,cmax⟩
end GPQuarticExact
end

section
namespace GPQuarticExact
theorem reverse_error (n R A Y : ℝ) (hR : 1 ≤ R) (hA : 4 ≤ A) (hn : n=R+1)
    (hy : 0 ≤ Y) (Y1 : Y ≤ 2/A^4) :
    n*(Y*(8/R*Y)/(1-Y)^3) ≤ 1/A^4 := by
  have P : 0<A := by linarith
  have Q : 0<R := by linarith
  have A3 : 256 ≤ A^4 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hA 4]
  have B : Y*A^4 ≤ 2 := (le_div_iff₀ (pow_pos P 4)).mp Y1
  have small : Y ≤ 1/10 := by
    have H := mul_le_mul_of_nonneg_left A3 hy
    nlinarith
  have base : (1/2:ℝ) ≤ (1-Y)^3 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) (by linarith : 9/10 ≤ 1-Y) 3
    nlinarith
  have Pos : 0<1-Y := by linarith
  have H2 : (Y*A^4)^2 ≤ 4 := by nlinarith only [mul_self_le_mul_self (mul_nonneg hy (pow_pos P 4).le) B]
  have D : n*(Y*(8/R*Y)/(1-Y)^3)*A^4 ≤ 1 := by
    have hnr : n ≤ 2*R := by linarith
    have hq : 8*n*Y^2*A^4 ≤ R*(1-Y)^3 := by
      have hh := mul_le_mul_of_nonneg_right hnr (show 0≤8*Y^2*A^4 by positivity)
      have A32 : Y ≤ 2/256 := by
        apply Y1.trans
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) A3
      have E : 16*Y^2*A^4 ≤ 1/2 := by
        have hprod := mul_le_mul (by exact A32) B (by positivity : 0≤Y*A^4) (by norm_num : 0≤(2:ℝ)/256)
        nlinarith
      have EU := mul_le_mul_of_nonneg_left (E.trans base) Q.le
      nlinarith only [hh,EU]
    field_simp [Q.ne',Pos.ne']
    nlinarith only [hq]
  exact (le_div_iff₀ (pow_pos P 4)).mpr D

theorem upper_ratio (n A c t0 kap S E RN : ℝ) (hn : 10 ≤ n) (ha : 4 ≤ A)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 9/4) (hs : 1 ≤ S) (hk : 0 < kap)
    (tRel : t0/A=1-c/n) (t0n : 0 ≤ t0) (t0le : t0 ≤ kap)
    (ratio : n*(1-t0/kap) ≤ 2)
    (revLo : 0 ≤ 1/S-(1-(1/kap)^4)) (revHi : 1/S-(1-(1/kap)^4) ≤ E)
    (Ebound : n*E ≤ 1/A^4) (calcRN : RN=1/A^4+(t0/A)^4/S) :
    |n*(1-RN)-4*c| ≤ 31/n+9/A^4 := by
  have N : 0<n := by linarith
  have H : 0<A := by linarith
  have wt : 0 ≤ t0/A := div_nonneg t0n H.le
  have wl : t0/A ≤ 1 := by rw [tRel];linarith [div_nonneg hc0 N.le]
  have K : 0 ≤ t0/kap := div_nonneg t0n hk.le
  have K1 : t0/kap ≤ 1 := (div_le_one hk).mpr t0le
  have R0 : 0 ≤ n*(1-(t0/kap)^4) := by
    have HH := pow_le_pow_left₀ K K1 4
    exact mul_nonneg N.le (sub_nonneg.mpr (by simpa using HH))
  have R1 : n*(1-(t0/kap)^4) ≤ 8 := by
    have HH : 1+t0/kap+(t0/kap)^2+(t0/kap)^3 ≤ 4 := by
      have A2 := pow_le_pow_left₀ K K1 2
      have A3 := pow_le_pow_left₀ K K1 3
      norm_num1 at A2 A3
      linarith
    have Q := mul_le_mul_of_nonneg_left HH (mul_nonneg N.le (sub_nonneg.mpr K1))
    nlinarith only [Q,ratio]
  let e := 1/S-(1-(1/kap)^4)
  have e0 : 0 ≤ e := revLo
  have e1 : n*(t0/A)^4*e ≤ 1/A^4 := by
    have hh := pow_le_pow_left₀ wt wl 4
    norm_num1 at hh
    have QR := mul_le_mul_of_nonneg_right hh e0
    change e ≤ E at revHi
    calc n*(t0/A)^4*e = n*((t0/A)^4*e) := by ring
         _ ≤ n*e := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using QR) N.le
         _ ≤ n*E := mul_le_mul_of_nonneg_left revHi N.le
         _ ≤ _ := Ebound
  have eq : RN = (t0/A)^4+(1-(t0/kap)^4)/A^4+(t0/A)^4*e := by rw [calcRN];dsimp [e];ring
  have tpos : 0 ≤ c/n := div_nonneg hc0 N.le
  have tsmall : c/n ≤ 1 := sub_nonneg.mp (tRel ▸ wt)
  have res : n*((1-c/n)^4-(1-4*c/n))*n=c^2*(6-4*(c/n)+(c/n)^2) := by
    field_simp [N.ne'];ring
  have t2 : (c/n)^2≤c/n := by nlinarith only [mul_le_mul_of_nonneg_left tsmall tpos]
  have low : 0≤6-4*(c/n)+(c/n)^2 := by linarith [sq_nonneg (c/n)]
  have up : 6-4*(c/n)+(c/n)^2≤6 := by linarith
  have Z0 : 0≤n*((1-c/n)^4-(1-4*c/n)) := by
    apply nonneg_of_mul_nonneg_left _ N
    rw [res];positivity
  have Z1 : n*((1-c/n)^4-(1-4*c/n)) ≤ 31/n := by
    apply (le_div_iff₀ N).mpr
    rw [res]
    have v := mul_le_mul (mul_self_le_mul_self hc0 hc1) up low (show 0≤(9/4:ℝ)*(9/4) by norm_num)
    nlinarith only [v]
  have divA := div_le_div_of_nonneg_right R1 (pow_pos H 4).le
  have divA0 := div_nonneg R0 (pow_pos H 4).le
  have Q0 : 0≤n*(t0/A)^4*e := by positivity
  have Ebase : n*(1-4*c/n)=n-4*c := by field_simp <;> ring
  have Etotal : n*(1-RN)-4*c =
      -(n*((1-c/n)^4-(1-4*c/n))+n*(1-(t0/kap)^4)/A^4+n*(t0/A)^4*e) := by
    rw [eq,← tRel]
    linear_combination -Ebase
  rw [Etotal,abs_neg,abs_of_nonneg (add_nonneg (add_nonneg Z0 divA0) Q0)]
  calc _ ≤ (31/n+8/A^4)+1/A^4 := add_le_add (add_le_add Z1 divA) e1
       _ = _ := by ring
end GPQuarticExact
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
namespace GPCubicExact
theorem centerAlgebra (m a R u : ℝ) (ha : 0<a) (hr : 0<R) (hu : u=a*m-(2*a+1)*R) :
    a*(m-R)/(R+1)/(a+1)=1-(1-u/(a+1))/(R+1) ∧
    a*(m+1-R)/R=(a+1)+(a+u)/R := by
  rw [hu]
  constructor <;> field_simp <;> ring
end GPCubicExact
end

section
open GPWeightedCutoff
namespace GPQuarticExact
theorem peak_eq_nat (m a r : ℕ) :
    OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) r=(num m a r:ℝ)/(denom r a 4:ℝ) := by
  unfold OMA.S_arxiv_2604_14639.x num term denom
  push_cast
  rfl
theorem actualTie (m a r : ℕ) (ha : 0 < a)
    (H : OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) (r+1)) :
    ((num m a (r+1):ℝ)/(((a:ℝ)+1)^4*(num m a r:ℝ)))*
      ((((a:ℝ)+1)^4*(denom r a 4:ℝ))/(denom (r+1) a 4:ℝ))=1 := by
  have D (k : ℕ) : 0 < denom k a 4 := by
    unfold denom
    have HH := Finset.single_le_sum (f:=fun i => (k.choose i*a^i)^4) (fun i _ => Nat.zero_le _)
       (by simp : 0∈Finset.range (k+1))
    simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow] at HH
    omega
  have d0 : (denom r a 4:ℝ) ≠ 0 := by exact_mod_cast (D r).ne'
  have d1 : (denom (r+1) a 4:ℝ) ≠ 0 := by exact_mod_cast (D (r+1)).ne'
  have n0 : (num m a r:ℝ) ≠ 0 := by exact_mod_cast (num_pos m a r).ne'
  have a0 : (a:ℝ)+1 ≠ 0 := by positivity
  rw [peak_eq_nat,peak_eq_nat] at H
  have V := (div_eq_div_iff d0 d1).mp H
  field_simp [a0,n0,d1]
  nlinarith only [V]

end GPQuarticExact
end

section
open GPCubicExact
namespace GPQuarticExact
theorem windowGeometry3 (m a r : ℕ) (ha : 3 ≤ a) (hm : 5 ≤ m)
    (hr : r ≤ GPWeightedCutoff.middle a m) :
    (2*r ≤ m+1) ∧ (-(a:ℤ)-2 ≤ (a:ℤ)*m-(2*a+1)*r) := by
  have P : 0 < 2*a+1 := by omega
  have R := (Nat.le_div_iff_mul_le P).mp hr
  have R' : (r:ℤ)*(2*a+1) ≤ (a:ℤ)*m+a+2 := by exact_mod_cast R
  constructor
  · by_contra! h
    have H := Nat.mul_le_mul_right (2*a+1) h
    nlinarith
  · linarith
theorem windowNum (m a r : ℕ) (ha : 3 ≤ a) (hm : 5 ≤ m) (hr : 399 ≤ r)
    (win : r ≤ GPWeightedCutoff.middle a m)
    (tie : OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) (r+1))
    (T : ℝ) (hT : T=((a:ℝ)+1)^4*(GPWeightedCutoff.denom r a 4:ℝ)/(GPWeightedCutoff.denom (r+1) a 4:ℝ))
    (t1 : 1 ≤ T) :
    let A : ℝ := (a:ℝ)+1
    let u : ℝ := (a:ℝ)*m-(2*a+1)*r
    let n : ℝ := (r:ℝ)+1
    let RN := (num m a (r+1):ℝ)/(A^4*(num m a r:ℝ))
    |n*(1-RN)-4*(1-u/A)| ≤ 31/n+9/A^4 := by
  let A : ℝ := (a:ℝ)+1
  let u : ℝ := (a:ℝ)*m-(2*a+1)*r
  let n : ℝ := (r:ℝ)+1
  let U : ℝ := (m:ℝ)+1-r
  let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/n
  let kap : ℝ := (a:ℝ)*U/r
  let Y := (1/kap)^4
  let E := Y*(8/(r:ℝ)*Y)/(1-Y)^3
  let S := rev m a r
  let RN := (num m a (r+1):ℝ)/(A^4*(num m a r:ℝ))
  have hrp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hr1 : 1≤(r:ℝ) := by exact_mod_cast (show 1≤r by omega)
  have na : 10≤n := by
    have X : 399≤(r:ℝ) := by exact_mod_cast hr
    dsimp [n];linarith
  have AA : 4≤A := by
    have X : 3≤(a:ℝ) := by exact_mod_cast ha
    dsimp [A];linarith
  have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have A0 : 0<A := by linarith
  have N0 : 0<n := by linarith
  obtain ⟨rm,ul⟩ := windowGeometry3 m a r ha hm win
  have ur : (r:ℝ)≤U := by
    have L : 2*(r:ℝ) ≤ m+1 := by exact_mod_cast rm
    dsimp [U];linarith
  have uL : -(a:ℝ)-2 ≤ u := by dsimp [u];exact_mod_cast ul
  have U0 : 0<U := hrp.trans_le ur
  obtain ⟨tc,kc⟩ := GPCubicExact.centerAlgebra m a r u ap hrp rfl
  change t0/A=1-(1-u/A)/n at tc
  change kap=A+((a:ℝ)+u)/r at kc
  have dt : t0=(a:ℝ)*(U-1)/n := by dsimp [t0,U];ring
  obtain ⟨kp,tp,tk,Yub,diff,cb⟩ := geomBudget r U A a u t0 kap (by exact_mod_cast hr : 399≤(r:ℝ)) ur AA rfl uL dt rfl kc
  have Ys : Y<1 := by
    have B : 256≤A^4 := by
      calc (256:ℝ) = 4^4 := by norm_num
           _ ≤ A^4 := pow_le_pow_left₀ (by norm_num) AA 4
    have V : 2/A^4<1 := (div_lt_one (pow_pos A0 4)).mpr (by linarith)
    exact Yub.trans_lt V
  have ra : ratio m a r=1/kap := by
    change (r:ℝ)/((a:ℝ)*U)=1/((a:ℝ)*U/r)
    field_simp [hrp.ne',U0.ne',ap.ne'] <;> ring
  obtain ⟨S1,e0,eU⟩ := trueEnclosure m a r (by omega) (by omega) (by omega) ur (by rw [ra];exact Ys)
  rw [ra] at e0 eU
  have ecap := reverse_error n r A Y hr1 AA rfl (by dsimp [Y];positivity) Yub
  have numId := numerator_ratio_id m a r (by omega) (by omega)
  have mul1 : RN*T=1 := by rw [hT];exact actualTie m a r (by omega) tie
  by_cases side : u<A
  · have c0 : 0≤1-u/A := sub_nonneg.mpr ((div_le_one A0).mpr side.le)
    exact upper_ratio n A (1-u/A) t0 kap S E RN na AA c0 cb S1 kp tc tp tk diff e0 eU ecap numId
  · push_neg at side
    have ts : A≤t0 := by
      have c0 : 1-u/A ≤ 0 := sub_nonpos.mpr ((one_le_div A0).mpr side)
      have V : 1 ≤ t0/A := by rw [tc];linarith [div_nonpos_of_nonpos_of_nonneg c0 N0.le]
      exact (one_le_div A0).mp V
    have ks : A<kap := by rw [kc];linarith [div_pos (show 0<(a:ℝ)+u by linarith) hrp]
    exact (wrong_side A T RN t0 kap S AA t1 S1 ts ks e0 mul1 numId).elim
end GPQuarticExact
end

section
namespace GPCubicCert
def horner {α R : Type} [Semiring R] (f : α → R) (x : R) : List α → R
  | [] => 0
  | h :: t => f h + x * horner f x t

theorem real_horner_bound {α : Type} (f g : α → ℝ) (x X : ℝ) (l : List α)
    (hx : |x| ≤ X) (h : ∀ a ∈ l, |f a| ≤ g a) : |horner f x l| ≤ horner g X l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    simp only [horner]
    refine (abs_add_le _ _).trans (add_le_add (h a (by simp)) ?_)
    rw [abs_mul]
    exact mul_le_mul hx (ih (fun u hu => h u (by simp [hu]))) (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem real_rat_horner {α : Type} (f : α → ℚ) (x : ℚ) (l : List α) :
    ((horner f x l : ℚ) : ℝ) = horner (fun a => (f a : ℝ)) (x : ℝ) l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp [horner, ih]

abbrev Inner := List (List ℤ)
def val2 (p : Inner) (b t : ℝ) : ℝ :=
  horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
def up2 (p : Inner) : ℚ :=
  horner (fun q => horner (fun a : ℤ => (a.natAbs : ℚ)) (1/1000) q) (1/7) p
theorem val2_bound (p : Inner) (b t : ℝ) (hb : |b| ≤ 1/7) (ht : |t| ≤ 1/1000) :
    |val2 p b t| ≤ (up2 p : ℝ) := by
  unfold val2 up2
  rw [real_rat_horner]
  apply real_horner_bound
  · norm_num at hb ⊢
    exact hb
  · intro l hl
    rw [real_rat_horner]
    apply real_horner_bound
    · norm_num at ht ⊢
      exact ht
    · intro a ha
      simp

end GPCubicCert
end

section
open GPCubicCert
namespace GPQuarticReflect
structure Ops (α : Type) where
  z : α
  plus : α → α → α
  times : α → α → α
structure Laws {α : Type} (o : Ops α) (f : α → ℝ) : Prop where
  zero : f o.z = 0
  add : ∀ a b, f (o.plus a b) = f a+f b
  mul : ∀ a b, f (o.times a b) = f a*f b
def trim {α : Type} [DecidableEq α] (z : α) : List α → List α
  | [] => []
  | a::l => let q := trim z l; if a=z ∧ q=[] then [] else a::q
def add {α : Type} (o : Ops α) : List α → List α → List α
  | [],q => q
  | p,[] => p
  | a::p,b::q => o.plus a b :: add o p q
def scale {α : Type} (o : Ops α) (c : α) (p : List α) := p.map (o.times c)
def prod {α : Type} (o : Ops α) : List α → List α → List α
  | [],_ => []
  | a::p,q => add o (scale o a q) (o.z::prod o p q)
def lift {α : Type} [DecidableEq α] (o : Ops α) : Ops (List α) :=
  ⟨[],fun p q => trim o.z (add o p q),fun p q => trim o.z (prod o p q)⟩
theorem trim_val {α : Type} [DecidableEq α] (o : Ops α) (f : α → ℝ) (L : Laws o f)
    (x : ℝ) (p : List α) : horner f x (trim o.z p) = horner f x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    split
    · rename_i h
      simp only [horner]
      rw [←ih,h.1,h.2]
      simp [horner,L.zero]
    · simp [horner,ih]
theorem add_val {α : Type} (o : Ops α) (f : α → ℝ) (L : Laws o f)
    (x : ℝ) (p q : List α) : horner f x (add o p q) = horner f x p+horner f x q := by
  induction p generalizing q with
  | nil => simp [add,horner]
  | cons a p ih =>
    cases q with
    | nil => simp [add,horner]
    | cons b q => simp [add,horner,ih,L.add];ring
theorem scale_val {α : Type} (o : Ops α) (f : α → ℝ) (L : Laws o f)
    (c : α) (x : ℝ) (p : List α) : horner f x (scale o c p) = f c*horner f x p := by
  induction p with
  | nil => simp [scale,horner]
  | cons a p ih =>
    change f (o.times c a)+x*horner f x (scale o c p)=_
    rw [L.mul,ih];simp only [horner];ring
theorem prod_val {α : Type} (o : Ops α) (f : α → ℝ) (L : Laws o f)
    (x : ℝ) (p q : List α) : horner f x (prod o p q) = horner f x p*horner f x q := by
  induction p with
  | nil => simp [prod,horner]
  | cons a p ih =>
    rw [prod,add_val o f L,scale_val o f L]
    simp only [horner,L.zero,ih];ring
theorem lift_laws {α : Type} [DecidableEq α] (o : Ops α) (f : α → ℝ) (L : Laws o f)
    (x : ℝ) : Laws (lift o) (horner f x) := by
  refine ⟨rfl,?_,?_⟩
  · intro p q
    change horner f x (trim o.z (add o p q))=_
    rw [trim_val o f L,add_val o f L]
  · intro p q
    change horner f x (trim o.z (prod o p q))=_
    rw [trim_val o f L,prod_val o f L]
def integers : Ops ℤ := ⟨0,(·+·),(·*·)⟩
theorem int_laws : Laws integers (fun i : ℤ => (i:ℝ)) := by
  exact ⟨Int.cast_zero,Int.cast_add,Int.cast_mul⟩
abbrev oneOps := lift integers
abbrev twoOps := lift oneOps
abbrev threeOps := lift twoOps
end GPQuarticReflect
end

section
namespace GPQuarticCert
def shape (x b : ℝ) := ((1+x)+(1-b*x))*((1+x)^2+(1-b*x)^2)
noncomputable def low (y : ℝ) := 1+(4/7)*y+(5/7)*y^2+(6/7)*y^3
theorem shape_expand (y b : ℝ) : shape (y-1) b =
    (1+b)^3+(1+b)^2*(1-3*b)*y+(1+b)*(1-2*b+3*b^2)*y^2+(1-b)*(1+b^2)*y^3 := by unfold shape;ring
theorem low_mono (y d : ℝ) (hy : 0≤y) (hd : 0≤d) : low y ≤ low (y+d) := by
  apply sub_nonneg.mp
  unfold low;ring_nf;positivity
theorem shape_lower (y b : ℝ) (hy : 0≤y) (hb : 0≤b) (h7 : b≤1/7) : low y ≤ shape (y-1) b := by
  rw [shape_expand];unfold low
  have B : 1≤1+b := by linarith
  have B2 : 1≤(1+b)^2 := one_le_pow₀ B
  have B3 : 1≤(1+b)^3 := one_le_pow₀ B
  have L : (4/7:ℝ)≤(1+b)^2*(1-3*b) := by
    have H := mul_le_mul B2 (show 4/7≤1-3*b by linarith) (by norm_num : (0:ℝ)≤4/7) (by positivity : 0≤(1+b)^2)
    linarith
  have Q : (5/7:ℝ)≤(1+b)*(1-2*b+3*b^2) := by
    have H := mul_le_mul B (show 5/7≤1-2*b+3*b^2 by nlinarith [sq_nonneg b]) (by norm_num : (0:ℝ)≤5/7) (by positivity : 0≤1+b)
    linarith
  have K : (6/7:ℝ)≤(1-b)*(1+b^2) := by
    have H := mul_le_mul (show 6/7≤1-b by linarith) (show 1≤1+b^2 by linarith [sq_nonneg b]) (by norm_num : (0:ℝ)≤1) (by linarith : 0≤1-b)
    linarith
  linarith only [B3,mul_le_mul_of_nonneg_right L hy,mul_le_mul_of_nonneg_right Q (sq_nonneg y),mul_le_mul_of_nonneg_right K (pow_nonneg hy 3)]
theorem shape_shifted (y d b : ℝ) (hy : 0≤y) (hd : 0≤d) (hb : 0≤b) (h7 : b≤1/7) :
    low y ≤ shape (y-1+d) b := by
  rw [show y-1+d=y+d-1 by ring]
  exact (low_mono y d hy hd).trans (shape_lower (y+d) b (by positivity) hb h7)
theorem shape_base (t b : ℝ) (hd : 0≤t) (hb : 0≤b) (h7 : b≤1/3) : 4 ≤ shape t b := by
  have C : shape t b = 4+6*(1-b)*t+4*(1-b+b^2)*t^2+(1-b)*(1+b^2)*t^3 := by unfold shape;ring
  have L : 0≤1-b := by linarith
  have Q : 0≤1-b+b^2 := by linarith [sq_nonneg b]
  rw [C];linarith [mul_nonneg L hd,mul_nonneg Q (sq_nonneg t),mul_nonneg (mul_nonneg L (by positivity : 0≤1+b^2)) (pow_nonneg hd 3)]
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
abbrev Sheet := List Inner
def val3 (y b t : ℝ) (p : Sheet) := horner (fun r => val2 r b t) y p
def constRow (k : ℤ) : Inner := [[k]]
def coordT : Inner := [[0,1]]
def shiftY (d : Inner) : Sheet → Sheet
  | [] => []
  | a::p => threeOps.plus [a] (threeOps.times [d,constRow 1] (shiftY d p))
theorem two_laws (b t : ℝ) : Laws twoOps (fun r => val2 r b t) :=
  lift_laws oneOps _ (lift_laws integers _ int_laws t) b
theorem three_laws (y b t : ℝ) : Laws threeOps (val3 y b t) :=
  lift_laws twoOps _ (two_laws b t) y
theorem shift_eval (y b t : ℝ) (d : Inner) (p : Sheet) :
    val3 y b t (shiftY d p)=val3 (y+val2 d b t) b t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [shiftY,(three_laws y b t).add,(three_laws y b t).mul,ih]
    simp only [val3,horner,val2,constRow,Int.cast_one,mul_zero,add_zero]
    ring
theorem coord_eval (b t : ℝ) : val2 coordT b t=t := by simp [val2,coordT,horner]
theorem const_eval (k : ℤ) (b t : ℝ) : val2 (constRow k) b t=(k:ℝ) := by
  simp [val2,constRow,horner]
end GPQuarticCert
end

section
open GPCubicCert
namespace GPBinomialPower
def boundRow (p : Inner) (B T : ℚ) : ℚ :=
  horner (fun q => horner (fun a : ℤ => (a.natAbs : ℚ)) T q) B p
theorem rowAbs (p : Inner) (b t : ℝ) (B T : ℚ) (hb : |b|≤(B:ℝ)) (ht : |t|≤(T:ℝ)) :
    |val2 p b t|≤(boundRow p B T:ℝ) := by
  unfold val2 boundRow
  rw [real_rat_horner]
  apply real_horner_bound
  · exact hb
  · intro l hl
    rw [real_rat_horner]
    apply real_horner_bound
    · exact ht
    · intro a ha;simp
theorem tailBound (y b r0 r1 : ℝ) (by0 : |b*y|≤8/7) (h0 : |r0|≤1/3) (h1 : |r1|≤1/3) :
    |r0+b*y*r1|≤1 := by
  calc _ ≤ |r0|+|b*y*r1| := abs_add_le _ _
       _ ≤ 1/3+(8/7)*(1/3) := by
         rw [abs_mul]
         exact add_le_add h0 (mul_le_mul by0 h1 (abs_nonneg _) (by norm_num))
       _ ≤ _ := by norm_num
end GPBinomialPower
end

section
open GPCubicCert
namespace GPQuarticCert
def n1rows : List Inner := [[[4,4,4],[24,18,18],[60,30,34],[80,20,36],[60,0,24],[24,-6,10],[4,-2,2]],[[8,12],[20,32,-22],[-20,16,-82],[-120,-16,-124],[-160,-4,-100],[-92,16,-46],[-20,8,-10]],[[12],[16,-66],[-16,-198,52],[16,-216,156],[124,-120,180],[128,-54,100],[40,-18,24]],[[],[-60],[-148,152],[-128,400,-68],[-96,384,-156],[-100,176,-124],[-44,40,-36]],[[],[],[124],[288,-188],[244,-392,52],[120,-274,82],[40,-70,34]],[[],[],[],[-136],[-256,132],[-164,192,-22],[-44,72,-18]],[[],[],[],[],[84],[112,-50],[40,-38,4]],[[],[],[],[],[],[-28],[-20,8]],[[],[],[],[],[],[],[4]]]
def n1 (y b t : ℝ) := horner (fun r => val2 r b t) y n1rows
def n2rows : List Inner := [[[-40,-120,-180,-132,-60,-12],[-240,-640,-860,-572,-260,-52],[-600,-1320,-1520,-816,-400,-80],[-800,-1200,-1140,-340,-332,-60],[-600,-200,-320,112,-304,-16],[-240,480,-260,76,-292,44],[-40,360,-480,96,-160,80],[0,80,-300,180,-68,60],[0,0,-60,100,-36,28],[0,0,0,16,-8,8]],[[-120,-400,-444,-256,-76,-8],[-464,-1360,-1092,-464,-36,24],[-520,-1008,496,656,560,160],[160,1264,3188,1168,820,200],[760,1936,2336,-672,576,112],[560,144,132,-1328,876,8],[136,-784,320,-368,880,-160],[0,-304,716,-208,364,-200],[0,0,236,-256,108,-104],[0,0,0,-64,24,-32]],[[-240,-496,-432,-192,-44,-4],[-672,-416,136,312,132,12],[-432,2640,2888,1704,360,-24],[192,4544,824,104,-548,-236],[48,1488,-4856,-280,-584,-184],[-288,-576,-3720,3096,-388,-76],[-144,336,-520,2792,-1400,24],[0,416,-504,680,-1164,236],[0,0,-344,264,-348,188],[0,0,0,96,-48,64]],[[-144,-288,-224,-80,-12],[288,672,600,240,36],[1840,2112,1032,64,-72],[2432,-1952,-3128,-2352,-644],[1296,-6080,-664,-224,424,208],[352,-3264,6024,-496,-4,32],[80,-608,3864,-3952,248,48],[0,-320,792,-2368,1300,-48],[0,0,280,-480,724,-160],[0,0,0,-80,112,-80]],[[-72,-120,-60,-12],[144,288,180,36],[-216,-456,-312,-72],[-2080,-2768,-1764,-436],[-2776,952,2200,1848,528],[-1328,4608,-564,-436,-312,-88],[-200,2152,-4536,728,256,32],[0,400,-1948,2420,-256,-32],[0,0,-300,900,-624,32],[0,0,0,80,-168,56]],[[-24,-16,-4],[48,48,12],[-72,-80,-24],[96,112,36],[1272,1904,1304,336],[1392,-720,-1164,-800,-200],[360,-1968,904,512,144,16],[0,-560,1692,-512,-144,-16],[0,0,380,-720,144,16],[0,0,0,-96,120,-16]],[[],[],[],[],[],[-448,-672,-448,-112],[-256,416,384,176,32],[0,384,-384,-176,-32],[0,0,-256,176,32],[0,0,0,64,-32]],[[],[],[],[],[],[],[64,96,64,16],[0,-96,-64,-16],[0,0,64,16],[0,0,0,-16]]]
def n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2rows
def sh (y b : ℝ) := shape (y-1) b
def nu (y b : ℝ) := (y-1)*(6+4*(1-b)*(y-1)+(1-b+b^2)*(y-1)^2)
def B (y b : ℝ) := (1-b*(y-1))^4
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem firstPoly (y b t : ℝ) :
    t*n1 y b t=B y b*(nu (y+t) b*sh y b-nu y b*sh (y+t) b) := by
  simp only [n1,n1rows,val2,horner,B,nu,sh,shape]
  push_cast
  ring
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def sRows : Sheet := [[[1],[3],[3],[1]],[[1],[-1],[-5],[-3]],[[1],[-1],[1],[3]],[[1],[-1],[1],[-1]]]
def bRows : Sheet := [[[1],[4],[6],[4],[1]],[[],[-4],[-12],[-12],[-4]],[[],[],[6],[12],[6]],[[],[],[],[-4],[-4]],[[],[],[],[],[1]]]
theorem sval (y b t : ℝ) : val3 y b t sRows=sh y b := by
  simp only [sRows,val3,val2,horner,sh,shape];push_cast;ring
theorem bval (y b t : ℝ) : val3 y b t bRows=B y b := by
  simp only [bRows,val3,val2,horner,B];push_cast;ring
theorem nval (y b t : ℝ) : val3 y b t n2rows=n2 y b t := rfl
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nOne : Sheet := [[[-40,-240,-820,-1216,-1108,-648,-208,-32],[-240,-1104,-2892,-1792,228,1160,624,96],[-600,-1840,-2960,4160,5040,2688,192,-192],[-800,-1040,316,9824,-2372,-4936,-4352,-1280],[-600,560,1664,5232,-14688,1840,3408,3392,1072],[-240,1040,-404,-16,-9932,16040,-2608,-2352,-1528,-400],[-40,496,-1408,832,-1856,10128,-12272,2384,1296,416,64],[0,80,-604,1312,-1100,2296,-6240,6032,-1296,-416,-64],[0,0,-60,336,-636,680,-1232,2192,-1760,416,64],[0,0,0,16,-72,128,-160,256,-344,240,-64]],[[-120,-880,-1868,-2272,-1732,-656,-112],[-464,-2704,-1060,2400,3780,1968,336],[-520,-1872,11296,11904,4880,-576,-672],[160,1648,19572,-11360,-18948,-14448,-3968],[760,2032,9200,-39728,8192,16592,14816,4416],[560,-432,36,-23872,50532,-10800,-11760,-7840,-2024],[136,-1072,1232,-4032,28464,-44336,11168,6704,2352,384],[0,-304,1548,-2176,5700,-20224,24816,-6704,-2352,-384],[0,0,236,-944,1476,-3440,8048,-8112,2352,384],[0,0,0,-64,216,-368,784,-1392,1208,-384]],[[-240,-928,-1728,-1824,-804,-152],[-672,448,3016,4320,2412,456],[-432,8160,7928,1344,-2120,-912],[192,11840,-17512,-24928,-17068,-4424],[48,5376,-39752,16160,30984,25216,7152],[-288,480,-21480,62736,-19180,-24424,-16496,-4208],[-144,576,-3544,30896,-63992,21760,14576,5616,976],[0,416,-1464,5456,-25556,41336,-14576,-5616,-976],[0,0,-344,1104,-3588,11560,-15264,5616,976],[0,0,0,96,-288,880,-2208,2496,-976]],[[-144,-576,-944,-480,-100],[288,1248,2232,1440,300],[1840,1248,-1512,-1984,-600],[2432,-10272,-13240,-8288,-2028],[1296,-17184,15864,27616,20856,5680],[352,-8576,38376,-18912,-26828,-18176,-4592],[80,-1408,16072,-46896,22760,17232,7328,1360],[0,-320,2392,-15760,35580,-17232,-7328,-1360],[0,0,280,-1680,8124,-14976,7328,1360],[0,0,0,-80,432,-1712,2704,-1360]],[[-72,-240,-140,-32],[144,528,420,96],[-216,-816,-712,-192],[-2080,-2288,-1204,-256],[-2776,7312,11720,8368,2208],[-1328,11568,-10884,-16336,-11032,-2768],[-200,3952,-18216,13728,11936,5632,1120],[0,400,-4748,16640,-11936,-5632,-1120],[0,0,-300,2800,-8064,5632,1120],[0,0,0,80,-648,1616,-1120]],[[-24,-16,-4],[48,48,12],[-72,-80,-24],[96,112,36],[1272,1904,1304,336],[1392,-3408,-5196,-3488,-872],[360,-3504,4744,4832,2544,544],[0,-560,3996,-4832,-2544,-544],[0,0,380,-2256,2544,544],[0,0,0,-96,504,-544]],[[],[],[],[],[],[-448,-672,-448,-112],[-256,864,1056,624,144],[0,384,-1056,-624,-144],[0,0,-256,624,144],[0,0,0,64,-144]],[[],[],[],[],[],[],[64,96,64,16],[0,-96,-64,-16],[0,0,64,16],[0,0,0,-16]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nOneCalc : shiftY coordT n2rows=nOne := by decide
theorem nOneVal (y b t : ℝ) : val3 y b t nOne=n2 (y+t) b t := by
  rw [←nOneCalc]
  rw [shift_eval,coord_eval,nval]
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def shSquared : Sheet := [[[1],[6],[15],[20],[15],[6],[1]],[[2],[4],[-10],[-40],[-50],[-28],[-6]],[[3],[2],[-7],[12],[53],[50],[15]],[[4],[],[-4],[8],[-12],[-40],[-20]],[[3],[-6],[-3],[4],[-7],[10],[15]],[[2],[-4],[6],[],[-2],[4],[-6]],[[1],[-2],[3],[-4],[3],[-2],[1]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem shSquaredCalc : threeOps.times sRows sRows=shSquared := by decide
theorem shSquaredVal (y b t : ℝ) : val3 y b t shSquared=(sh y b)^2 := by
  rw [←shSquaredCalc]
  rw [(three_laws y b t).mul,sval];ring
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nLeft : Sheet := [[[-40,-240,-820,-1216,-1108,-648,-208,-32],[-480,-2544,-7812,-9088,-6420,-2728,-624,-96],[-2640,-12064,-32612,-24832,-10212,-72,816,-96],[-8800,-33440,-77224,-16416,9128,15632,2000,-1632],[-19800,-58960,-110980,72496,34620,26024,-10464,-5728,1072],[-31680,-66000,-93180,227760,-36068,20312,-35488,-3792,4904,-400],[-36960,-40128,-35124,326128,-253348,81880,-57424,11216,8208,-1984,64],[-31680,2112,2256,281232,-460088,283712,-114336,32640,5000,-3920,320],[-19800,29040,-8988,161952,-463228,487848,-249712,70112,-4576,-3840,640],[-8800,29040,-33340,79328,-296988,487912,-369616,135360,-20912,-1184,640],[-2640,15840,-34860,48992,-134092,306888,-340560,180096,-43040,3200,256],[-480,5216,-19112,31616,-51368,126768,-196880,150112,-53552,7776,-256],[-40,976,-5932,14064,-19436,36664,-71392,76576,-39760,8960,-640],[0,80,-964,3568,-5996,8296,-16032,23024,-17016,5680,-640],[0,0,-60,432,-1068,1448,-2192,3728,-3824,1856,-320],[0,0,0,16,-72,128,-160,256,-344,240,-64]],[[-200,-1360,-3508,-4704,-3948,-1952,-528,-64],[-1824,-11152,-21332,-19680,-10588,-2240,80,64],[-6864,-36992,-32372,5536,23652,17888,4624,320],[-12320,-56544,84600,153472,89848,13696,-11056,-3008],[-3960,-11920,437724,225232,-25660,-106160,-41104,5760,2144],[31680,103440,836276,-292288,-277500,-172480,27424,44096,-792,-800],[81312,180096,892284,-1373904,116308,-46240,154512,45648,-24032,-384,128],[107712,117696,568848,-2075680,1500472,-358928,185200,-17520,-43608,6752,128],[91080,-22128,248868,-1767488,2668092,-1546464,436944,-72192,-31104,14848,-768],[51040,-100720,158420,-976480,2456684,-2536992,1162320,-223744,-3504,13504,-1792],[18480,-83200,158884,-429824,1384876,-2236224,1660976,-542048,58240,5376,-1536],[3936,-35552,109816,-202944,532296,-1177600,1322352,-695776,153488,-9024,-512],[376,-8112,42420,-91696,165740,-388816,612816,-486080,177952,-25088,768],[0,-784,8268,-26880,45804,-85600,164800,-186624,104136,-24992,1792],[0,0,596,-3792,8604,-13312,24624,-36784,29792,-11136,1408],[0,0,0,-160,648,-1136,1744,-2928,3272,-1824,384]],[[-600,-3408,-7924,-10016,-7592,-3408,-848,-96],[-4320,-17840,-27260,-18720,-3312,3040,1680,224],[-11760,-14880,28212,73440,65824,27744,4400,-160],[-12000,105056,215816,138976,-8512,-56064,-29040,-5280],[5400,361904,76204,-360272,-379928,-116528,16432,17248,3216],[14400,519120,-1064516,-923296,-138136,328144,169488,7648,-6488,-1200],[-30240,360384,-2666508,491136,832624,592736,-46256,-124256,-9088,1216,192],[-112320,86976,-3157392,3891472,-247560,18864,-392864,-115840,52088,3152,-64],[-153000,30096,-2204988,5892352,-4260440,833520,-253968,41344,84032,-11904,-384],[-117600,142704,-1060036,4682464,-6947808,4004576,-829232,50432,44912,-22496,1152],[-54000,178528,-515012,2322080,-5563968,5861440,-2591184,364608,22816,-14592,2048],[-13920,102624,-302328,871616,-2616144,4305216,-3295888,1056064,-91696,-7008,1024],[-1560,29456,-134524,313072,-807144,1784080,-2104912,1171456,-266704,14976,384],[0,3440,-31484,93536,-189848,435184,-716400,616128,-247576,38032,-1152],[0,0,-2660,14976,-33360,64384,-125232,153920,-96416,26688,-2240],[0,0,0,720,-2664,5008,-9312,14688,-13384,5904,-960]],[[-1144,-6032,-13284,-15808,-11336,-4864,-1168,-128],[-5472,-19312,-22796,-4608,10096,9536,3280,384],[-3632,16224,79204,115584,72064,21664,1040,-640],[28576,101280,100520,-40512,-151296,-106688,-38512,-5760],[84024,-91728,-437700,-505008,-194904,64320,73968,28736,4288],[107328,-846384,-605428,371168,827336,414016,26640,-28800,-12184,-1600],[90720,-1613376,1593508,1943392,646544,-560384,-411056,-45888,5856,2816,256],[101952,-1579968,5098032,-616080,-1448040,-1174976,38624,243072,23272,-448,-256],[147576,-943536,6158708,-7029344,644360,168608,632976,164576,-87424,-5504],[149024,-465488,4146764,-9897600,7605184,-1391008,81136,-90656,-91952,17664,512],[88272,-296992,1835596,-6885120,10568672,-6389952,1086576,61152,-21440,18304,-1536],[28192,-179424,709544,-2862880,6924208,-7737120,3565904,-435744,-43888,4864,-1024],[3784,-62832,275508,-858544,2538136,-4410720,3652368,-1265184,112832,7552],[0,-8976,71988,-218592,578056,-1317984,1694640,-1053280,274120,-18112,-512],[0,0,7084,-36192,88848,-207968,367920,-355744,166112,-31360,1280],[0,0,0,-1936,6840,-15072,30912,-42336,30856,-10560,1280]],[[-1680,-8416,-17144,-19200,-12864,-5024,-1072,-96],[-5120,-13920,-2136,21696,28280,16304,4464,480],[3040,41728,120552,115520,48616,2608,-4784,-1056],[17280,49152,-5904,-212736,-234672,-128032,-35024,-3104],[-37360,-166624,-301544,-256352,122784,210496,127152,36704,3216],[-197120,-18304,515464,816048,663976,58000,-101360,-69312,-19112,-1200],[-333760,1264416,1237752,-133360,-1050664,-873040,-138416,28096,22176,5184,192],[-331520,2743648,-1794304,-2666144,-1129920,579808,703616,99328,-5080,-4080,-576],[-254320,2793472,-6721064,937888,1829920,1413952,-5488,-361088,-37056,896,384],[-181760,1675136,-7637864,8964928,-1388024,-569360,-636560,-133120,114928,7008,-128],[-107040,713312,-4531592,10782528,-9226824,1829680,276880,103232,49632,-20480,-512],[-39040,281376,-1672432,6100704,-10125680,6766976,-1165424,-176832,-2672,-4128,1536],[-6160,95040,-489336,1964736,-5029120,6206112,-3214992,449408,51760,128,-384],[0,15840,-117960,427344,-1308584,2492240,-2338928,952800,-113736,-6832,128],[0,0,-12760,63600,-189432,465520,-677040,492320,-159360,16320,320],[0,0,0,3520,-12960,34368,-68544,77280,-43960,11280,-960]],[[-2000,-9056,-17272,-18048,-10928,-3872,-752,-64],[-3200,352,22664,42816,36968,16576,3760,320],[8160,62016,93384,49600,-6088,-17760,-7056,-960],[8960,10112,-187728,-306752,-222864,-82816,-15056,-1216],[-21040,-94304,-249064,140768,390224,318528,126800,24064,2144],[43200,191712,341416,718848,97624,-256448,-245232,-93120,-13416,-800],[300160,153376,-490376,-783440,-1185576,-268768,104560,115936,38240,3584,128],[537280,-1388896,-1570848,-50160,901392,1268032,246720,-36512,-35944,-8352,-384],[518160,-3105408,1729080,2672224,1101360,-467136,-884944,-124512,13312,7296,768],[327360,-2935104,6452376,-1472864,-1829384,-1057312,72592,396704,33872,-3648,-768],[151200,-1526752,6312888,-8253248,2046184,873088,368208,1440,-108160,-3968,512],[48960,-506016,3012080,-7741504,7692592,-1920160,-452816,-35168,14672,15552],[7920,-128832,839208,-3257792,6108720,-4763104,1048432,163232,-9312,-7296,-768],[0,-21120,165048,-729312,2073928,-2954336,1839792,-366624,-26600,4448,768],[0,0,17160,-93744,326664,-717248,798672,-407488,76064,384,-640],[0,0,0,-4752,20304,-59808,104160,-92736,39704,-7200,384]],[[-1840,-7840,-13944,-13248,-7384,-2416,-432,-32],[256,10528,33432,44416,30192,11296,2160,160],[11680,33792,24312,-17920,-34912,-19552,-5040,-480],[2944,-89344,-206704,-203008,-101120,-28800,-5264,-480],[-10960,-118496,135832,429344,438904,232560,72720,13728,1072],[21440,54624,503064,59968,-424480,-490304,-239440,-57824,-7720,-400],[-43456,-206912,-218296,-1040128,-305904,261248,335248,140384,23296,1984,64],[-327872,-230464,433376,569184,1438416,350976,-143488,-153344,-47800,-4752,-192],[-556496,1183584,1409720,33600,-702120,-1325808,-215216,78080,48128,8704,384],[-473280,2475424,-1504440,-2009216,-609840,476096,786544,65536,-31632,-9312,-640],[-234720,1972544,-4537592,1760000,1374656,398528,-235056,-285504,-2720,7552,768],[-69312,790080,-3444208,5360512,-2046080,-706912,-23728,107456,54928,-3424,-768],[-10032,178464,-1182936,3532768,-4261880,1499376,271184,-56192,-34096,-3072,640],[0,24288,-216696,980544,-2186912,2101344,-677520,-43456,24248,4080,-384],[0,0,-19272,123264,-428400,747040,-591024,181184,-5472,-3904,192],[0,0,0,5280,-27216,77280,-108864,73248,-22232,2544,-64]],[[-1392,-5472,-8728,-7488,-3640,-960,-112],[1792,13088,29688,30464,16784,4800,560],[4128,5504,-16168,-39040,-29888,-11040,-1680],[-16768,-63360,-96176,-69056,-25408,-7232,-1168],[-20880,76704,250104,330080,246808,113920,33360,4416],[-832,190560,-35528,-415168,-551936,-355264,-124752,-25088,-2024],[-23488,3008,-572376,-165696,395824,543456,284272,67776,8352,384],[35648,189120,132704,1025568,270416,-308832,-345376,-132480,-18984,-1152],[263792,202912,-334376,-461376,-1227912,-180128,217200,145568,33920,2304],[390720,-800608,-901400,97536,634096,929376,32912,-109920,-37744,-3840],[266400,-1393216,1127336,1074816,50400,-488128,-417264,30240,32960,4608],[91200,-831552,2253008,-1435200,-649088,96544,242672,93472,-19568,-4608],[13200,-218592,1163592,-2300768,1335464,244320,-136528,-74208,-2432,3840],[0,-26400,246888,-934848,1443712,-756064,-22640,59232,8280,-2304],[0,0,19800,-136512,401328,-506624,248592,-22240,-9824,1152],[0,0,0,-5280,29808,-71808,76992,-36768,7064,-384]],[[-840,-2864,-4052,-2880,-1004,-152],[2016,10320,16860,13248,5020,760],[368,-6624,-25220,-26432,-12356,-2280],[-6432,-21856,-25544,-7392,-2232,-624],[16456,67376,131948,153904,99748,40408,7152],[29312,-47376,-217100,-350448,-315108,-150184,-39984,-4208],[8736,-175808,-8228,341904,510556,337080,105408,16752,976],[19456,-6464,444496,85520,-376920,-444320,-203424,-37632,-2928],[-24888,-129744,-144732,-694112,-34308,329176,239712,66848,5856],[-156768,-112080,231492,407200,655604,-67032,-198432,-76992,-9760],[-184464,427040,378324,-208352,-463532,-346616,91968,70464,11712],[-87264,527904,-646408,-323008,203032,277840,79680,-47264,-11712],[-15048,196944,-719292,732784,105804,-176920,-87888,7392,9760],[0,25872,-213396,582288,-515756,23944,79440,6960,-5856],[0,0,-18348,115344,-253548,204328,-38400,-12976,2928],[0,0,0,4752,-24840,46272,-35232,10656,-976]],[[-360,-1104,-1236,-544,-100],[1440,4656,5580,2720,500],[-1040,-8640,-12884,-7264,-1500],[-1760,-4256,3416,2752,472],[5800,25328,54156,48720,26028,5680],[-12160,-52464,-121244,-166720,-104636,-35072,-4592],[-22880,25856,157580,278544,239284,94592,18752,1360],[-5120,106432,-15920,-262848,-337096,-184240,-42480,-4080],[-10520,-18672,-228316,57472,289172,231776,75776,8160],[14560,72784,135124,264032,-122788,-206912,-90464,-13600],[67440,31808,-151388,-229248,-153876,121792,86016,16320],[54240,-169376,-64808,165056,173640,23584,-62432,-16320],[12760,-117040,236836,3664,-132060,-57232,19712,13600],[0,-20240,126460,-209344,43884,61760,-432,-8160],[0,0,13860,-68400,99132,-36160,-9280,4080],[0,0,0,-3520,14760,-19568,9424,-1360]],[[-120,-272,-148,-32],[480,1168,740,160],[-1200,-3040,-2092,-480],[-160,2720,2280,544],[1720,9520,12220,8496,2208],[-3840,-20528,-50324,-41376,-17192,-2768],[6880,33664,84740,99968,49632,12256,1120],[10880,-17536,-100432,-148848,-99528,-28464,-3360],[-520,-39152,46468,147904,133760,51392,6720],[4640,21744,52604,-86624,-128560,-63904,-11200],[-6960,-36768,-55748,-25504,88448,62976,13440],[-19680,5600,63592,55488,-13424,-48608,-13440],[-7480,40656,-15276,-56272,-17184,20800,11200],[0,11440,-46284,27744,26968,-5520,-6720],[0,0,-7700,26112,-19296,-3040,3360],[0,0,0,1936,-5832,4880,-1120]],[[-24,-16,-4],[96,80,20],[-240,-224,-60],[480,480,136],[600,1200,1100,336],[-1280,-7728,-8452,-4384,-872],[2144,12928,22900,14560,4576,544],[-3200,-18432,-35728,-30864,-11112,-1632],[-2664,13584,41652,44448,20480,3264],[1440,2736,-30260,-46464,-26736,-5440],[-2160,-5024,4748,36224,27328,6528],[2976,10272,6152,-13728,-22256,-6528],[2856,-5552,-12284,528,11520,5440],[0,-4304,8228,5536,-4392,-3264],[0,0,2876,-5472,96,1632],[0,0,0,-720,1368,-544]],[[],[],[],[],[],[-448,-672,-448,-112],[768,2400,2080,880,144],[-1088,-3936,-4896,-2304,-432],[1408,5472,7584,4384,864],[-320,-4896,-8864,-6080,-1440],[0,2208,7776,6464,1728],[320,-672,-4320,-5536,-1728],[-640,-864,1632,3296,1440],[0,960,96,-1488,-864],[0,0,-640,336,432],[0,0,0,160,-144]],[[],[],[],[],[],[],[64,96,64,16],[-128,-288,-192,-48],[192,480,384,96],[-256,-672,-576,-160],[192,672,640,192],[-128,-480,-576,-192],[64,288,384,160],[0,-96,-192,-96],[0,0,64,48],[0,0,0,-16]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nLeftCalc : threeOps.times nOne shSquared=nLeft := by decide
theorem nLeftVal (y b t : ℝ) : val3 y b t nLeft=n2 (y+t) b t*(sh y b)^2 := by
  rw [←nLeftCalc]
  rw [(three_laws y b t).mul,nOneVal,shSquaredVal]
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def shOne : Sheet := [[[1,1,1,1],[3,-1,-1,-1],[3,-5,1,1],[1,-3,3,-1]],[[1,2,3],[-1,-2,-3],[-5,2,3],[-3,6,-3]],[[1,3],[-1,-3],[1,3],[3,-3]],[[1],[-1],[1],[-1]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem shOneCalc : shiftY coordT sRows=shOne := by decide
theorem shOneVal (y b t : ℝ) : val3 y b t shOne=sh (y+t) b := by
  rw [←shOneCalc]
  rw [shift_eval,coord_eval,sval]
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def shTwo : Sheet := [[[1,2,4,8],[3,-2,-4,-8],[3,-10,4,8],[1,-6,12,-8]],[[1,4,12],[-1,-4,-12],[-5,4,12],[-3,12,-12]],[[1,6],[-1,-6],[1,6],[3,-6]],[[1],[-1],[1],[-1]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem shTwoCalc : shiftY coordT shOne=shTwo := by decide
theorem shTwoVal (y b t : ℝ) : val3 y b t shTwo=sh (y+2*t) b := by
  rw [←shTwoCalc]
  rw [shift_eval,coord_eval,shOneVal];ring_nf
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def shPair : Sheet := [[[1,3,7,15,14,12,8],[6,6,6,6,-28,-24,-16],[15,-15,-13,-9,-18,36,24],[20,-60,28,24,16,0,-32],[15,-75,117,-39,-30,-12,24],[6,-42,110,-126,44,24,-16],[1,-9,33,-63,66,-36,8]],[[2,9,28,39,44,36],[4,6,4,-78,-88,-72],[-10,-21,-24,-45,132,108],[-40,36,52,48,0,-144],[-50,159,-80,-87,-44,108],[-28,150,-264,126,88,-72],[-6,45,-132,189,-132,36]],[[3,18,40,63,66],[2,0,-80,-126,-132],[-7,-18,-42,189,198],[12,36,52,0,-264],[53,-54,-92,-63,198],[50,-180,132,126,-132],[15,-90,198,-189,66]],[[4,18,44,63],[0,-36,-88,-126],[-4,-18,132,189],[8,24,0,-252],[-12,-42,-44,189],[-40,60,88,-126],[-20,90,-132,63]],[[3,15,33],[-6,-30,-66],[-3,45,99],[4,0,-132],[-7,-15,99],[10,30,-66],[15,-45,33]],[[2,9],[-4,-18],[6,27],[0,-36],[-2,27],[4,-18],[-6,9]],[[1],[-2],[3],[-4],[3],[-2],[1]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem shPairCalc : threeOps.times shOne shTwo=shPair := by decide
theorem shPairVal (y b t : ℝ) : val3 y b t shPair=sh (y+t) b*sh (y+2*t) b := by
  rw [←shPairCalc]
  rw [(three_laws y b t).mul,shOneVal,shTwoVal]
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
theorem valJoin (y b t:ℝ) (left right:Sheet) :
    val3 y b t (left++right)=val3 y b t left+y^(left.length)*val3 y b t right := by
  induction left with
  | nil=>simp [val3,horner]
  | cons c cs ih=>
    change val2 c b t+y*val3 y b t (cs++right)=
      (val2 c b t+y*val3 y b t cs)+y^(cs.length+1)*val3 y b t right
    rw [ih,pow_succ];ring
theorem valPad (y b t:ℝ) (s:ℕ) (v:Sheet) :
    val3 y b t (List.replicate s ([]:Inner)++v)=y^s*val3 y b t v := by
  induction s with
  | zero=>simp
  | succ s ih=>
    simp only [List.replicate_succ,List.cons_append]
    change 0+y*val3 y b t (List.replicate s ([]:Inner)++v)=_
    rw [ih,pow_succ];ring
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nRightHead : Sheet := [[[-40,-240,-820,-2112,-4076,-5976,-6716,-5952,-4044,-1944,-624,-96],[-480,-2320,-6500,-14064,-22788,-27560,-24860,-18208,-10508,-4536,-1456,-224],[-2640,-9600,-20500,-34848,-43740,-37480,-19116,-8048,-2180,-712,-624,-96],[-8800,-21120,-28680,-31056,-21968,2128,21960,11072,4304,-768,-1248,-64],[-19800,-22000,-3060,16512,19060,25512,17076,-14080,-6668,-5048,-1328,288],[-31680,7920,42660,40336,-18972,-18232,-19284,-24864,8124,568,1168,672],[-36960,63360,33900,-12512,-95996,312,10180,8432,22428,-4968,272,288],[-31680,105600,-63600,-36432,-75192,108992,6384,-1056,2456,-12880,2144,192],[-19800,102960,-168060,76224,-32292,133432,-93940,1920,1788,-4552,4528,-288],[-8800,66000,-182620,220848,-121916,94568,-132036,68704,-4052,-2888,2032,-672],[-2640,28160,-117020,236064,-241908,141512,-100292,90032,-36652,1832,1328,-288],[-480,7680,-46600,139152,-222048,195472,-108920,64960,-40992,12704,-544,-192],[-40,1200,-11100,47616,-109412,142712,-109700,56512,-26916,11544,-2576,96],[0,80,-1380,8880,-28964,53624,-59340,40928,-19164,6856,-1744,224],[0,0,-60,736,-3636,9576,-14932,14544,-9196,3848,-976,96],[0,0,0,16,-152,608,-1344,1824,-1608,944,-352,64]],[[-200,-1360,-5044,-12992,-24420,-33728,-35548,-28272,-15668,-5760,-1136,-64],[-1824,-10032,-30004,-62672,-93804,-97200,-77020,-45648,-17460,-3936,400,320],[-6864,-27712,-57444,-81072,-64532,8096,44628,47280,29796,10400,3856,704],[-12320,-25344,440,52416,138160,204752,96344,20144,-18400,-16288,-1696,-128],[-3960,36080,141644,135200,115196,28576,-175852,-95696,-46100,-2336,7952,576],[31680,108240,137684,-162416,-150228,-144336,-141972,120368,42116,25824,7056,-1344],[81312,59136,-95460,-470032,132524,147040,120676,174832,-82204,-12544,-3824,-1728],[107712,-130944,-188016,-239136,772024,-51888,-78816,-55664,-135400,42080,5024],[91080,-290928,118788,48384,707636,-835200,56172,33584,-316,62912,-12496,-960],[51040,-280720,479540,-251312,311788,-915152,709180,-74800,-29292,11360,-15312,1728],[18480,-158400,496628,-683984,480740,-524448,764348,-455728,50188,18464,-3920,1344],[3936,-53632,268344,-629760,747968,-532240,448056,-428144,200048,-20960,-4960,384],[376,-10032,80228,-288864,537396,-552544,365916,-238320,154244,-54816,5680,448],[0,-784,11948,-66832,185556,-285872,261428,-159664,80412,-33248,7856,-704],[0,0,596,-6512,28292,-64608,86412,-72560,41132,-16320,3888,-320],[0,0,0,-160,1368,-4880,9552,-11472,9048,-4832,1632,-256]],[[-600,-4176,-15748,-39904,-70168,-90544,-86052,-55936,-24024,-6000,-688,-32],[-4320,-22544,-65756,-126832,-150984,-124160,-63772,-2208,16976,12576,3440,160],[-11760,-31904,-44892,-1232,173856,269472,252372,167296,65656,20624,2160,-480],[-12000,43808,148616,304496,466984,152336,-93336,-178080,-126472,-32560,-7968,-1088],[5400,180752,133516,19840,-167016,-741904,-396484,-109152,70056,77136,12688,1248],[14400,176016,-466340,-433072,-288440,-265696,667436,315296,135824,2432,-25840,-2208],[-30240,-2496,-946860,583312,619152,386592,528148,-529216,-154472,-49360,-6864,3744],[-112320,-37440,-572304,2100464,-471176,-571056,-340400,-535040,337272,64144,5952,384],[-153000,208848,-110220,1830304,-2916200,400176,349236,158144,319544,-142416,-17168,-96],[-117600,417552,-376804,797104,-2892664,2975424,-454980,-213472,-19472,-103008,35216,1632],[-54000,349792,-765332,835152,-1497088,2908000,-2287332,381568,127336,-12304,13392,-3744],[-13920,156448,-620664,1120464,-1204264,1524912,-1959320,1234784,-206040,-43920,5856,192],[-1560,36464,-246652,728256,-1100312,1047952,-973132,867616,-432136,71280,5168,-1120],[0,3440,-45596,217968,-508424,661280,-561868,400608,-242896,88000,-12816,416],[0,0,-2660,25584,-96688,190688,-223236,174400,-100984,41040,-8688,480],[0,0,0,720,-5496,17392,-30240,32832,-24216,12336,-3840,512]],[[-1000,-7712,-30020,-71408,-117628,-137372,-105408,-52140,-15280,-2288,-144],[-4896,-28976,-83236,-119672,-102780,-29932,64048,77548,43928,11440,720],[-5040,-10688,31644,252424,427468,457652,357464,154708,46320,1872,-2160],[13664,69024,208904,435312,33344,-328776,-441192,-342992,-114424,-32800,-4896],[36936,704,-86084,-277024,-1147564,-603644,-46560,259092,236000,47984,5616],[22464,-316272,-270028,-125496,-210916,1372508,753560,267964,-57224,-95792,-9936],[-8736,-460800,755548,759656,358348,734868,-1220248,-469532,-151824,-6992,16848],[22464,-203712,1770800,-908512,-1104472,-515296,-879520,890528,207672,25664,1728],[103464,-37152,1227220,-3370928,800652,956876,428288,614620,-443056,-61456,-432],[131936,-223376,390660,-2740776,4234364,-856692,-605696,-157756,-233400,129616,7344],[83664,-361280,499572,-1136104,3511300,-3875652,854696,334652,-2736,36016,-16848],[27360,-238304,691784,-979152,1579888,-2883048,2479416,-559056,-123272,19424,864],[3704,-73344,401076,-921536,1146140,-1293620,1528736,-1021252,222336,15760,-5040],[0,-8656,96876,-380840,715108,-778236,667448,-516460,246696,-45264,1872],[0,0,6804,-56072,178148,-292100,290968,-207220,108240,-30896,2160],[0,0,0,-1856,12328,-33520,49872,-46848,30024,-12288,2304]],[[-1320,-10528,-37740,-84544,-125704,-114364,-64216,-21140,-3660,-264],[-4832,-27408,-52708,-51960,4464,110356,122672,68740,18300,1320],[-2800,10816,146076,307160,411760,403828,193384,58172,-612,-3960],[4832,58112,205640,-71360,-362064,-486744,-454408,-177696,-56520,-8976],[-10264,-24480,-134908,-840032,-411672,93748,363688,344892,79908,10296],[-42944,-5968,1380,-120968,1357816,814460,237656,-133276,-158172,-18216],[-32032,332608,256428,77656,580384,-1395388,-649144,-208452,5292,30888],[7360,491456,-741072,-763408,-249976,-768400,1134016,310112,45072,3168],[-11608,203872,-1605700,843360,1036776,384460,579000,-639420,-98148,-792],[-67424,27280,-916188,2687448,-839648,-814388,-238656,-242772,210756,13464],[-71664,150400,-233260,1683496,-2994608,904988,450104,25044,41940,-30888],[-32160,192576,-349304,591296,-1774592,2276904,-698728,-166496,28728,1584],[-5480,86880,-354388,583872,-716744,1154236,-1094792,315668,21900,-9240],[0,13520,-122020,369960,-523912,500388,-477768,307308,-70884,3432],[0,0,-10780,73000,-184544,237612,-197352,125236,-46620,3960],[0,0,0,2960,-16440,36544,-44112,34080,-17280,4224]],[[-1400,-9904,-33948,-68000,-73916,-46648,-16840,-3212,-252],[-3680,-12400,-18540,5984,84628,99760,58064,16060,1260],[336,37376,107508,201280,265700,140560,43920,-2004,-3780],[5408,48256,-56376,-181968,-273560,-333120,-147088,-51064,-8568],[-232,-25616,-311004,-116144,119492,250024,275336,70772,9828],[6336,-528,-48196,713472,442708,87264,-130256,-139388,-17388],[28000,-704,-10956,272864,-879580,-474480,-146736,16012,29484],[16576,-217664,-170640,-11232,-392808,793168,251136,41216,3024],[-9672,-274704,437004,480288,120556,296024,-497464,-83524,-756],[6048,-66896,780236,-486976,-549732,-141520,-124368,182212,12852],[31056,1216,284092,-1142368,529996,339376,30000,22372,-29484],[22560,-69184,60104,-449456,1058328,-467168,-124496,22376,1512],[5160,-59440,153452,-173776,387340,-599240,238968,15964,-8820],[0,-13360,90340,-188960,190844,-209856,196560,-58884,3276],[0,0,10780,-56256,103852,-99152,72816,-36380,3780],[0,0,0,-2976,13032,-22064,20448,-12528,4032]],[[-1000,-7088,-21324,-28064,-19784,-7720,-1584,-132],[-1184,-4688,-644,34048,44624,27424,7920,660],[3312,15840,52204,102784,59632,19760,-1296,-1980],[3680,-16352,-41672,-76480,-138320,-67536,-25392,-4488],[-2680,-52400,420,54288,85928,123176,34704,5148],[-1344,-3856,195636,114496,-2248,-64656,-68112,-9108],[-2400,2240,62972,-309120,-188640,-53168,12720,15444],[-10304,832,7120,-111888,312344,114064,20688,1584],[-2520,86512,77788,3200,83080,-214936,-39312,-396],[5600,79760,-153884,-176832,-30304,-27776,87120,6732],[-3984,-2208,-198652,179136,141168,12304,3792,-15444],[-8736,-352,-22792,242592,-173120,-53232,9456,792],[-3016,20592,-18996,42512,-165864,99480,6192,-4620],[0,8144,-35988,40832,-39464,65008,-26928,1716],[0,0,-6636,23872,-27776,21104,-15216,1980],[0,0,0,1840,-5768,6704,-4752,2112]],[[-600,-3552,-5772,-4528,-1892,-412,-36],[-608,-1136,6980,10440,6820,2060,180],[432,6208,21844,13704,4868,-356,-540],[-1632,-3168,-8392,-30592,-16248,-6584,-1224],[-2408,5280,10132,12560,29004,8900,1404],[1216,23280,8956,-9784,-15932,-17420,-2484],[672,3456,-56108,-38104,-8668,4444,4212],[192,-1600,-13552,65152,27400,5408,432],[2008,96,-1284,11888,-48492,-9652,-108],[-608,-19344,-21572,792,-756,21748,1836],[-1104,-9664,31964,28824,1196,-908,-4212],[1440,4768,21944,-33920,-12328,2024,216],[1000,-1824,-3076,-19920,21380,1164,-1260],[0,-2800,5636,-1448,9868,-6388,468],[0,0,2300,-4424,2604,-3180,540],[0,0,0,-640,1176,-848,576]],[[-240,-496,-432,-192,-44,-4],[-192,576,1000,696,220,20],[192,1984,1320,504,-36,-60],[0,0,-2816,-1600,-696,-136],[336,496,320,2800,932,156],[384,-736,-1816,-1528,-1820,-276],[-384,-3968,-2984,-360,588,468],[0,0,5632,2720,576,48],[48,496,656,-4448,-964,-12],[-192,-256,632,392,2212,204],[192,1984,2008,-216,-300,-468],[0,0,-2816,-1216,168,24],[-144,-496,-544,1840,76,-140],[0,416,184,440,-612,52],[0,0,-344,72,-252,60],[0,0,0,96,-48,64]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nRightHeadCalc : threeOps.times (n2rows.take 3) shPair=nRightHead := by decide
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nRightTail : Sheet := [[[-144,-720,-2096,-4928,-8156,-9716,-9028,-6292,-2920,-784,-96],[-576,-1056,696,6648,19476,33276,37556,28628,14024,3920,480],[1408,11232,32440,63544,75124,50124,10172,-15988,-16392,-7408,-1440],[14912,37696,41888,24960,-90552,-182904,-180176,-115792,-48928,-16224,-2752],[47088,7408,-84704,-131824,-243068,-60532,123452,185548,131272,48784,13024,1664],[84864,-172032,-150600,45144,91404,420948,187924,-19388,-122712,-91344,-23520,-3072],[99456,-426816,285352,352888,56996,38764,-505876,-200900,-16008,59792,37728,4864],[79488,-535296,1050368,-335760,-456208,-160160,-161200,463008,134160,-1056,-21824,-7040],[44112,-415344,1366480,-1750176,409420,400324,162644,155300,-302424,-51184,9440,4608],[17088,-211872,999336,-2222744,2209068,-514076,-296324,-82564,-58280,126896,6304,-3328],[4608,-73632,460936,-1474968,2530012,-2120380,513396,192100,6440,-80,-27744,1280],[832,-18240,146016,-607520,1461000,-2032216,1477520,-367568,-83136,14944,4416,1536],[80,-3248,34368,-176304,528268,-982620,1117876,-704732,177144,15472,-5984,-128],[0,-320,5352,-35896,131892,-299316,437692,-405396,217144,-51760,352,256],[0,0,280,-3480,18316,-54140,99812,-119084,90472,-40016,7840],[0,0,0,-80,832,-3728,9456,-14976,15312,-9952,3776,-640]],[[-360,-2208,-7996,-17968,-27848,-32468,-26716,-13900,-4032,-528],[-288,1488,12652,47512,100192,136540,120908,66332,20160,2640],[5840,31872,94236,143368,110072,9628,-86172,-87340,-40512,-7920],[12448,22080,2472,-263696,-537832,-582664,-435776,-205216,-74176,-13472],[-27096,-117824,-200044,-505696,-9256,593100,803764,625188,268176,81456,11712],[-154176,-92016,215908,246680,1263536,568356,-267044,-684564,-526648,-159808,-25824,-704],[-301728,546528,599212,-143112,-3192,-1811668,-806844,47300,421648,264880,44096,1664],[-338880,1429152,-905776,-1273616,-171000,-290960,1948016,618016,-77928,-188848,-66528,-2880],[-242712,1650240,-3326548,1154544,1531848,447428,324108,-1498468,-255328,95312,50944,4352],[-114336,1103376,-3795884,5223784,-1546208,-1305980,-343996,-66732,729520,24848,-36800,-3968],[-35376,459552,-2295436,5490648,-6051416,1859316,885356,32252,-83424,-188944,14336,3072],[-6880,124320,-842360,2895856,-5386744,5049944,-1616128,-405728,95888,48320,16448,-1664],[-680,22560,-208772,937376,-2390872,3553604,-2851940,913804,83344,-47216,-6336,-256],[0,2320,-34340,203880,-658480,1283836,-1530220,1037732,-315192,3296,6304,576],[0,0,-1980,21800,-101032,260420,-410388,401004,-228080,61008,-2112,-640],[0,0,0,560,-5160,20288,-44592,60000,-50280,24976,-6240,448]],[[-600,-4432,-15052,-32080,-48324,-47656,-28172,-8900,-1256],[480,7536,42452,118496,203308,213728,133324,44500,6280],[7824,47680,103140,92992,-21932,-191184,-199908,-95740,-18840],[3552,-6848,-250776,-591328,-751840,-677328,-346440,-135512,-26512],[-20808,-78608,-381964,197552,1030412,1408232,1263812,632156,219688,35424],[36864,168240,176492,1479616,555684,-838128,-1583836,-1317940,-473216,-92640,-4768],[272160,188256,-378716,-29584,-2712156,-1265392,446012,1254740,815560,169696,12032,128],[520704,-926880,-1064592,302832,-161976,3476880,1171728,-425600,-691256,-266592,-21792,-384],[527832,-2269968,1545084,2069552,192372,66440,-3178468,-504812,397896,231168,34048,768],[321312,-2265808,4886956,-2146944,-2312204,-384480,325844,1809004,-888,-172928,-33216,-1280],[120144,-1229088,4568204,-7041280,2899708,1770224,-30540,-430900,-551144,75008,27392,1536],[26400,-388640,2145192,-5683360,7155600,-3036432,-859592,292232,202816,62592,-16576,-1536],[2760,-74000,590428,-2251280,4602180,-4866632,2041132,186196,-167816,-37728,768,1280],[0,-7760,101780,-533920,1493180,-2396944,2121788,-840204,19312,36704,3168,-768],[0,0,6380,-62256,253964,-566576,743412,-557604,202936,-15840,-4608,384],[0,0,0,-1776,14472,-49840,94464,-106416,70536,-24864,3552,-128]],[[-840,-5648,-18460,-37968,-46208,-31752,-11036,-1692],[1440,16592,68924,158720,204664,148608,55180,8460],[8368,32736,35996,-43616,-227184,-255152,-127524,-25380],[-736,-100576,-307752,-493104,-556408,-291904,-120760,-25752],[-8280,-132336,232468,864144,1296160,1410440,832852,333092,60048],[22784,28144,849636,124832,-1162984,-1985440,-1871820,-798604,-186744,-13904],[-41056,-213056,36268,-2155680,-934512,1019184,2065484,1439628,366400,37600,832],[-317568,-231872,496912,-49200,3408840,1145168,-1016032,-1410320,-599016,-71088,-2496],[-553976,1025168,1154284,-386608,-324096,-3754200,-460276,913868,576576,114368,4992],[-478880,2175024,-1745532,-2004928,82472,912608,2514068,-171724,-451760,-118048,-8320],[-230736,1755232,-4243180,2567904,1927152,-309872,-934540,-890988,221024,102144,9984],[-60576,709792,-2999400,5402736,-3178728,-1017984,544584,448552,115632,-66656,-9984],[-7016,151152,-1009380,3080560,-4512544,2566744,213692,-346708,-99792,11584,8320],[0,16144,-187428,855712,-1984824,2394176,-1272660,63308,101672,6000,-4992],[0,0,-12636,109472,-390544,734448,-752796,375300,-50592,-13792,2496],[0,0,0,3440,-24808,74608,-120240,109440,-53448,11792,-832]],[[-792,-5280,-16572,-26272,-21796,-8436,-1416],[2400,19696,68500,114488,100484,42180,7080],[3696,5632,-29804,-156488,-197220,-104508,-21240],[-15136,-74976,-170728,-255408,-114736,-44936,-10944],[-18472,101376,374532,675248,945372,669196,309960,62304],[-2048,244464,-112068,-838792,-1471700,-1655364,-843400,-233536,-22776],[-24160,43264,-957260,-271144,1130860,2066884,1600840,491968,66528,2336],[35456,207552,-48560,1981952,564632,-1346880,-1772512,-837600,-131256,-7008],[261784,187360,-429140,-321728,-2687308,-99420,1285800,884064,216960,14016],[391328,-801200,-814836,438696,991004,2127132,-424136,-728800,-235536,-23360],[267504,-1350400,1405788,1168360,-564140,-1095604,-860040,399136,212160,28032],[89760,-798688,2309400,-2025136,-710816,662584,584480,104928,-146832,-28032],[12200,-208704,1105420,-2431440,1976212,115524,-453608,-145344,39552,23360],[0,-23600,238756,-908248,1598772,-1190812,119720,161312,1800,-14016],[0,0,17500,-133624,405156,-602068,421176,-90080,-22176,7008],[0,0,0,-4640,29496,-76144,100224,-68352,21576,-2336]],[[-600,-3808,-8756,-9360,-4088,-756],[2208,15504,37364,42264,20440,3780],[176,-9088,-62540,-93752,-53832,-11340],[-6432,-28736,-62952,-3168,7136,984],[16120,78560,197340,386768,334888,180956,40464],[28928,-71600,-322132,-657208,-940176,-575924,-188080,-22896],[9120,-227200,37764,689032,1298232,1161124,428544,73264,3696],[19456,-30464,684624,77264,-1071496,-1426864,-761856,-151104,-11088],[-24936,-140320,-116060,-1186768,183288,1159172,875232,256416,22176],[-156576,-96464,304588,554568,1110200,-517828,-761824,-292032,-36960],[-184656,456576,347804,-477704,-744312,-490372,462720,272704,44352],[-87264,537024,-799208,-271520,527184,464120,22080,-198432,-44352],[-14904,196000,-750284,947600,-3624,-386540,-122352,69216,36960],[0,25456,-215020,626392,-700928,137140,156560,-10704,-22176],[0,0,-18004,117432,-283512,293420,-97920,-20336,11088],[0,0,0,4656,-25512,53984,-53568,23904,-3696]],[[-360,-1584,-2468,-1232,-252],[1440,6576,10828,6160,1260],[-1040,-13440,-26484,-16976,-3780],[-1760,-6976,13976,12592,2920],[5800,29488,93276,101600,64628,16048],[-12160,-60144,-171068,-340560,-253316,-97600,-14448],[-22880,40576,230604,508720,549804,244192,51904,3600],[-5120,131072,-51120,-517568,-738456,-455824,-112368,-10800],[-10520,-15312,-313612,188112,675532,567456,195840,21600],[14560,77264,164372,341648,-371900,-524160,-233952,-36000],[67440,23168,-204924,-290064,-142796,350784,226048,43200],[54240,-184896,-34536,264528,219256,-47328,-172128,-43200],[12760,-120240,274260,-43488,-212804,-55120,72192,36000],[0,-20240,132060,-252240,96852,93376,-19632,-21600],[0,0,13860,-72400,123876,-66592,-9920,10800],[0,0,0,-3520,15800,-25232,16464,-3600]],[[-120,-368,-212,-48],[480,1552,1060,240],[-1200,-4000,-2988,-720],[-160,4640,4200,1088],[1720,11920,17020,12896,3552],[-3840,-23408,-75188,-68912,-31480,-5584],[6880,38080,118916,164880,89120,23552,2208],[10880,-24256,-145616,-238896,-176472,-53904,-6624],[-520,-45008,80452,248592,237440,96640,13248],[4640,23984,52988,-161968,-234704,-121312,-22080],[-6960,-39968,-59076,-3696,172544,121216,26496],[-19680,10144,76904,54624,-50960,-96352,-26496],[-7480,43440,-25580,-72000,-7008,46720,22080],[0,11440,-50540,41200,32200,-16464,-13248],[0,0,-7700,28976,-27680,-1408,6624],[0,0,0,1936,-6552,6896,-2208]],[[-24,-16,-4],[96,80,20],[-240,-224,-60],[480,480,136],[600,1200,1100,336],[-1280,-9072,-10468,-5728,-1208],[2144,14912,29044,19616,6560,832],[-3200,-21056,-44944,-42000,-16056,-2496],[-2664,16848,53940,60960,29696,4992],[1440,1776,-41204,-65408,-39312,-8320],[-2160,-4704,10124,52864,40640,9984],[2976,10592,3848,-23328,-33680,-9984],[2856,-6512,-13052,4752,18432,8320],[0,-4304,9668,5088,-7608,-4992],[0,0,2876,-6432,928,2496],[0,0,0,-720,1608,-832]],[[],[],[],[],[],[-448,-672,-448,-112],[768,2528,2272,1008,176],[-1088,-4192,-5472,-2688,-528],[1408,5856,8544,5152,1056],[-320,-5408,-10208,-7232,-1760],[0,2592,9120,7744,2112],[320,-928,-5280,-6688,-2112],[-640,-736,2208,4064,1760],[0,960,-96,-1872,-1056],[0,0,-640,464,528],[0,0,0,160,-176]],[[],[],[],[],[],[],[64,96,64,16],[-128,-288,-192,-48],[192,480,384,96],[-256,-672,-576,-160],[192,672,640,192],[-128,-480,-576,-192],[64,288,384,160],[0,-96,-192,-96],[0,0,64,48],[0,0,0,-16]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nRightTailCalc : threeOps.times (n2rows.drop 3) shPair=nRightTail := by decide
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nRight : Sheet := [[[-40,-240,-820,-2112,-4076,-5976,-6716,-5952,-4044,-1944,-624,-96],[-480,-2320,-6500,-14064,-22788,-27560,-24860,-18208,-10508,-4536,-1456,-224],[-2640,-9600,-20500,-34848,-43740,-37480,-19116,-8048,-2180,-712,-624,-96],[-8800,-21120,-28680,-31056,-21968,2128,21960,11072,4304,-768,-1248,-64],[-19800,-22000,-3060,16512,19060,25512,17076,-14080,-6668,-5048,-1328,288],[-31680,7920,42660,40336,-18972,-18232,-19284,-24864,8124,568,1168,672],[-36960,63360,33900,-12512,-95996,312,10180,8432,22428,-4968,272,288],[-31680,105600,-63600,-36432,-75192,108992,6384,-1056,2456,-12880,2144,192],[-19800,102960,-168060,76224,-32292,133432,-93940,1920,1788,-4552,4528,-288],[-8800,66000,-182620,220848,-121916,94568,-132036,68704,-4052,-2888,2032,-672],[-2640,28160,-117020,236064,-241908,141512,-100292,90032,-36652,1832,1328,-288],[-480,7680,-46600,139152,-222048,195472,-108920,64960,-40992,12704,-544,-192],[-40,1200,-11100,47616,-109412,142712,-109700,56512,-26916,11544,-2576,96],[0,80,-1380,8880,-28964,53624,-59340,40928,-19164,6856,-1744,224],[0,0,-60,736,-3636,9576,-14932,14544,-9196,3848,-976,96],[0,0,0,16,-152,608,-1344,1824,-1608,944,-352,64]],[[-200,-1360,-5044,-12992,-24420,-33728,-35548,-28272,-15668,-5760,-1136,-64],[-1824,-10032,-30004,-62672,-93804,-97200,-77020,-45648,-17460,-3936,400,320],[-6864,-27712,-57444,-81072,-64532,8096,44628,47280,29796,10400,3856,704],[-12320,-25344,440,52416,138160,204752,96344,20144,-18400,-16288,-1696,-128],[-3960,36080,141644,135200,115196,28576,-175852,-95696,-46100,-2336,7952,576],[31680,108240,137684,-162416,-150228,-144336,-141972,120368,42116,25824,7056,-1344],[81312,59136,-95460,-470032,132524,147040,120676,174832,-82204,-12544,-3824,-1728],[107712,-130944,-188016,-239136,772024,-51888,-78816,-55664,-135400,42080,5024],[91080,-290928,118788,48384,707636,-835200,56172,33584,-316,62912,-12496,-960],[51040,-280720,479540,-251312,311788,-915152,709180,-74800,-29292,11360,-15312,1728],[18480,-158400,496628,-683984,480740,-524448,764348,-455728,50188,18464,-3920,1344],[3936,-53632,268344,-629760,747968,-532240,448056,-428144,200048,-20960,-4960,384],[376,-10032,80228,-288864,537396,-552544,365916,-238320,154244,-54816,5680,448],[0,-784,11948,-66832,185556,-285872,261428,-159664,80412,-33248,7856,-704],[0,0,596,-6512,28292,-64608,86412,-72560,41132,-16320,3888,-320],[0,0,0,-160,1368,-4880,9552,-11472,9048,-4832,1632,-256]],[[-600,-4176,-15748,-39904,-70168,-90544,-86052,-55936,-24024,-6000,-688,-32],[-4320,-22544,-65756,-126832,-150984,-124160,-63772,-2208,16976,12576,3440,160],[-11760,-31904,-44892,-1232,173856,269472,252372,167296,65656,20624,2160,-480],[-12000,43808,148616,304496,466984,152336,-93336,-178080,-126472,-32560,-7968,-1088],[5400,180752,133516,19840,-167016,-741904,-396484,-109152,70056,77136,12688,1248],[14400,176016,-466340,-433072,-288440,-265696,667436,315296,135824,2432,-25840,-2208],[-30240,-2496,-946860,583312,619152,386592,528148,-529216,-154472,-49360,-6864,3744],[-112320,-37440,-572304,2100464,-471176,-571056,-340400,-535040,337272,64144,5952,384],[-153000,208848,-110220,1830304,-2916200,400176,349236,158144,319544,-142416,-17168,-96],[-117600,417552,-376804,797104,-2892664,2975424,-454980,-213472,-19472,-103008,35216,1632],[-54000,349792,-765332,835152,-1497088,2908000,-2287332,381568,127336,-12304,13392,-3744],[-13920,156448,-620664,1120464,-1204264,1524912,-1959320,1234784,-206040,-43920,5856,192],[-1560,36464,-246652,728256,-1100312,1047952,-973132,867616,-432136,71280,5168,-1120],[0,3440,-45596,217968,-508424,661280,-561868,400608,-242896,88000,-12816,416],[0,0,-2660,25584,-96688,190688,-223236,174400,-100984,41040,-8688,480],[0,0,0,720,-5496,17392,-30240,32832,-24216,12336,-3840,512]],[[-1144,-8432,-32116,-76336,-125784,-147088,-114436,-58432,-18200,-3072,-240],[-5472,-30032,-82540,-113024,-83304,3344,101604,106176,57952,15360,1200],[-3632,544,64084,315968,502592,507776,367636,138720,29928,-5536,-3600],[28576,106720,250792,460272,-57208,-511680,-621368,-458784,-163352,-49024,-7648],[84024,8112,-170788,-408848,-1390632,-664176,76892,444640,367272,96768,18640,1664],[107328,-488304,-420628,-80352,-119512,1793456,941484,248576,-179936,-187136,-33456,-3072],[90720,-887616,1040900,1112544,415344,773632,-1726124,-670432,-167832,52800,54576,4864],[101952,-739008,2821168,-1244272,-1560680,-675456,-1040720,1353536,341832,24608,-20096,-7040],[147576,-452496,2593700,-5121104,1210072,1357200,590932,769920,-745480,-112640,9008,4608],[149024,-435248,1389996,-4963520,6443432,-1370768,-902020,-240320,-291680,256512,13648,-3328],[88272,-434912,960508,-2611072,6041312,-5996032,1368092,526752,3704,35936,-44592,1280],[28192,-256544,837800,-1586672,3040888,-4915264,3956936,-926624,-206408,34368,5280,1536],[3784,-76592,435444,-1097840,1674408,-2276240,2646612,-1725984,399480,31232,-11024,-128],[0,-8976,102228,-416736,847000,-1077552,1105140,-921856,463840,-97024,2224,256],[0,0,7084,-59552,196464,-346240,390780,-326304,198712,-70912,10000],[0,0,0,-1936,13160,-37248,59328,-61824,45336,-22240,6080,-640]],[[-1680,-12736,-45736,-102512,-153552,-146832,-90932,-35040,-7692,-792],[-5120,-25920,-40056,-4448,104656,246896,243580,135072,38460,3960],[3040,42688,240312,450528,521832,413456,107212,-29168,-41124,-11880],[17280,80192,208112,-335056,-899896,-1069408,-890184,-382912,-130696,-22448],[-37360,-142304,-334952,-1345728,-420928,686848,1167452,970080,348084,91752,11712],[-197120,-97984,217288,125712,2621352,1382816,-29388,-817840,-684820,-178024,-25824,-704],[-333760,879136,855640,-65456,577192,-3207056,-1455988,-161152,426940,295768,44096,1664],[-331520,1920608,-1646848,-2037024,-420976,-1059360,3082032,928128,-32856,-185680,-66528,-2880],[-254320,1854112,-4932248,1997904,2568624,831888,903108,-2137888,-353476,94520,50944,4352],[-181760,1130656,-4712072,7911232,-2385856,-2120368,-582652,-309504,940276,38312,-36800,-3968],[-107040,609952,-2528696,7174144,-9046024,2764304,1335460,57296,-41484,-219832,14336,3072],[-39040,316896,-1191664,3487152,-7161336,7326848,-2314856,-572224,124616,49904,16448,-1664],[-6160,109440,-563160,1521248,-3107616,4707840,-3946732,1229472,105244,-56456,-6336,-256],[0,15840,-156360,573840,-1182392,1784224,-2007988,1345040,-386076,6728,6304,576],[0,0,-12760,94800,-285576,498032,-607740,526240,-274700,64968,-2112,-640],[0,0,0,3520,-21600,56832,-88704,94080,-67560,29200,-6240,448]],[[-2000,-14336,-49000,-100080,-122240,-94304,-45012,-12112,-1508],[-3200,-4864,23912,124480,287936,313488,191388,60560,7540],[8160,85056,210648,294272,243768,-50624,-155988,-97744,-22620],[8960,41408,-307152,-773296,-1025400,-1010448,-493528,-186576,-35080],[-21040,-104224,-692968,81408,1149904,1658256,1539148,702928,229516,35424],[43200,167712,128296,2193088,998392,-750864,-1714092,-1457328,-490604,-92640,-4768],[300160,187552,-389672,243280,-3591736,-1739872,299276,1270752,845044,169696,12032,128],[537280,-1144544,-1235232,291600,-554784,4270048,1422864,-384384,-688232,-266592,-21792,-384],[518160,-2544672,1982088,2549840,312928,362464,-3675932,-588336,397140,231168,34048,768],[327360,-2332704,5667192,-2633920,-2861936,-526000,201476,1991216,11964,-172928,-33216,-1280],[151200,-1227872,4852296,-8183648,3429704,2109600,-540,-408528,-580628,75008,27392,1536],[48960,-457824,2205296,-6132816,8213928,-3503600,-984088,314608,204328,62592,-16576,-1536],[7920,-133440,743880,-2425056,4989520,-5465872,2280100,202160,-176636,-37728,768,1280],[0,-21120,192120,-722880,1684024,-2606800,2318348,-899088,22588,36704,3168,-768],[0,0,17160,-118512,357816,-665728,816228,-593984,206716,-15840,-4608,384],[0,0,0,-4752,27504,-71904,114912,-118944,74568,-24864,3552,-128]],[[-1840,-12736,-39784,-66032,-65992,-39472,-12620,-1824],[256,11904,68280,192768,249288,176032,63100,9120],[11680,48576,88200,59168,-167552,-235392,-128820,-27360],[2944,-116928,-349424,-569584,-694728,-359440,-146152,-30240],[-10960,-184736,232888,918432,1382088,1533616,867556,338240,60048],[21440,24288,1045272,239328,-1165232,-2050096,-1939932,-807712,-186744,-13904],[-43456,-210816,99240,-2464800,-1123152,966016,2078204,1455072,366400,37600,832],[-327872,-231040,504032,-161088,3721184,1259232,-995344,-1408736,-599016,-71088,-2496],[-556496,1111680,1232072,-383408,-241016,-3969136,-499588,913472,576576,114368,4992],[-473280,2254784,-1899416,-2181760,52168,884832,2601188,-164992,-451760,-118048,-8320],[-234720,1753024,-4441832,2747040,2068320,-297568,-930748,-906432,221024,102144,9984],[-69312,709440,-3022192,5645328,-3351848,-1071216,554040,449344,115632,-66656,-9984],[-10032,171744,-1028376,3123072,-4678408,2666224,219884,-351328,-99792,11584,8320],[0,24288,-223416,896544,-2024288,2459184,-1299588,65024,101672,6000,-4992],[0,0,-19272,133344,-418320,755552,-768012,377280,-50592,-13792,2496],[0,0,0,5280,-30576,81312,-124992,111552,-53448,11792,-832]],[[-1392,-8832,-22344,-30800,-23688,-8848,-1452],[1792,18560,75480,124928,107304,44240,7260],[4128,11840,-7960,-142784,-192352,-104864,-21780],[-16768,-78144,-179120,-286000,-130984,-51520,-12168],[-20880,106656,384664,687808,974376,678096,311364,62304],[-832,267744,-103112,-848576,-1487632,-1672784,-845884,-233536,-22776],[-23488,46720,-1013368,-309248,1122192,2071328,1605052,491968,66528,2336],[35648,205952,-62112,2047104,592032,-1341472,-1772080,-837600,-131256,-7008],[263792,187456,-430424,-309840,-2735800,-109072,1285692,884064,216960,14016],[390720,-820544,-836408,439488,990248,2148880,-422300,-728800,-235536,-23360],[266400,-1360064,1437752,1197184,-562944,-1096512,-864252,399136,212160,28032],[91200,-793920,2331344,-2059056,-723144,664608,584696,104928,-146832,-28032],[13200,-210528,1102344,-2451360,1997592,116688,-454868,-145344,39552,23360],[0,-26400,244392,-909696,1608640,-1197200,120188,161312,1800,-14016],[0,0,19800,-138048,407760,-605248,421716,-90080,-22176,7008],[0,0,0,-5280,30672,-76992,100800,-68352,21576,-2336]],[[-840,-4304,-9188,-9552,-4132,-760],[2016,16080,38364,42960,20660,3800],[368,-7104,-61220,-93248,-53868,-11400],[-6432,-28736,-65768,-4768,6440,848],[16456,79056,197660,389568,335820,181112,40464],[29312,-72336,-323948,-658736,-941996,-576200,-188080,-22896],[8736,-231168,34780,688672,1298820,1161592,428544,73264,3696],[19456,-30464,690256,79984,-1070920,-1426816,-761856,-151104,-11088],[-24888,-139824,-115404,-1191216,182324,1159160,875232,256416,22176],[-156768,-96720,305220,554960,1112412,-517624,-761824,-292032,-36960],[-184464,458560,349812,-477920,-744612,-490840,462720,272704,44352],[-87264,537024,-802024,-272736,527352,464144,22080,-198432,-44352],[-15048,195504,-750828,949440,-3548,-386680,-122352,69216,36960],[0,25872,-214836,626832,-701540,137192,156560,-10704,-22176],[0,0,-18348,117504,-283764,293480,-97920,-20336,11088],[0,0,0,4752,-25560,54048,-53568,23904,-3696]],[[-360,-1584,-2468,-1232,-252],[1440,6576,10828,6160,1260],[-1040,-13440,-26484,-16976,-3780],[-1760,-6976,13976,12592,2920],[5800,29488,93276,101600,64628,16048],[-12160,-60144,-171068,-340560,-253316,-97600,-14448],[-22880,40576,230604,508720,549804,244192,51904,3600],[-5120,131072,-51120,-517568,-738456,-455824,-112368,-10800],[-10520,-15312,-313612,188112,675532,567456,195840,21600],[14560,77264,164372,341648,-371900,-524160,-233952,-36000],[67440,23168,-204924,-290064,-142796,350784,226048,43200],[54240,-184896,-34536,264528,219256,-47328,-172128,-43200],[12760,-120240,274260,-43488,-212804,-55120,72192,36000],[0,-20240,132060,-252240,96852,93376,-19632,-21600],[0,0,13860,-72400,123876,-66592,-9920,10800],[0,0,0,-3520,15800,-25232,16464,-3600]],[[-120,-368,-212,-48],[480,1552,1060,240],[-1200,-4000,-2988,-720],[-160,4640,4200,1088],[1720,11920,17020,12896,3552],[-3840,-23408,-75188,-68912,-31480,-5584],[6880,38080,118916,164880,89120,23552,2208],[10880,-24256,-145616,-238896,-176472,-53904,-6624],[-520,-45008,80452,248592,237440,96640,13248],[4640,23984,52988,-161968,-234704,-121312,-22080],[-6960,-39968,-59076,-3696,172544,121216,26496],[-19680,10144,76904,54624,-50960,-96352,-26496],[-7480,43440,-25580,-72000,-7008,46720,22080],[0,11440,-50540,41200,32200,-16464,-13248],[0,0,-7700,28976,-27680,-1408,6624],[0,0,0,1936,-6552,6896,-2208]],[[-24,-16,-4],[96,80,20],[-240,-224,-60],[480,480,136],[600,1200,1100,336],[-1280,-9072,-10468,-5728,-1208],[2144,14912,29044,19616,6560,832],[-3200,-21056,-44944,-42000,-16056,-2496],[-2664,16848,53940,60960,29696,4992],[1440,1776,-41204,-65408,-39312,-8320],[-2160,-4704,10124,52864,40640,9984],[2976,10592,3848,-23328,-33680,-9984],[2856,-6512,-13052,4752,18432,8320],[0,-4304,9668,5088,-7608,-4992],[0,0,2876,-6432,928,2496],[0,0,0,-720,1608,-832]],[[],[],[],[],[],[-448,-672,-448,-112],[768,2528,2272,1008,176],[-1088,-4192,-5472,-2688,-528],[1408,5856,8544,5152,1056],[-320,-5408,-10208,-7232,-1760],[0,2592,9120,7744,2112],[320,-928,-5280,-6688,-2112],[-640,-736,2208,4064,1760],[0,960,-96,-1872,-1056],[0,0,-640,464,528],[0,0,0,160,-176]],[[],[],[],[],[],[],[64,96,64,16],[-128,-288,-192,-48],[192,480,384,96],[-256,-672,-576,-160],[192,672,640,192],[-128,-480,-576,-192],[64,288,384,160],[0,-96,-192,-96],[0,0,64,48],[0,0,0,-16]]]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem nRightJoin : threeOps.plus nRightHead (List.replicate 3 ([]:Inner)++nRightTail)=nRight := by decide
theorem nRightVal (y b t:ℝ) : val3 y b t nRight=n2 y b t*(sh (y+t) b*sh (y+2*t) b) := by
  have E:=valJoin y b t (n2rows.take 3) (n2rows.drop 3)
  rw [List.take_append_drop,nval,show (n2rows.take 3).length=3 by decide] at E
  rw [←nRightJoin,(three_laws y b t).add,valPad,←nRightHeadCalc,←nRightTailCalc,
    (three_laws y b t).mul,(three_laws y b t).mul,←shPairVal,E]
  ring
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nNegRight : Sheet := [[[40,240,820,2112,4076,5976,6716,5952,4044,1944,624,96],[480,2320,6500,14064,22788,27560,24860,18208,10508,4536,1456,224],[2640,9600,20500,34848,43740,37480,19116,8048,2180,712,624,96],[8800,21120,28680,31056,21968,-2128,-21960,-11072,-4304,768,1248,64],[19800,22000,3060,-16512,-19060,-25512,-17076,14080,6668,5048,1328,-288],[31680,-7920,-42660,-40336,18972,18232,19284,24864,-8124,-568,-1168,-672],[36960,-63360,-33900,12512,95996,-312,-10180,-8432,-22428,4968,-272,-288],[31680,-105600,63600,36432,75192,-108992,-6384,1056,-2456,12880,-2144,-192],[19800,-102960,168060,-76224,32292,-133432,93940,-1920,-1788,4552,-4528,288],[8800,-66000,182620,-220848,121916,-94568,132036,-68704,4052,2888,-2032,672],[2640,-28160,117020,-236064,241908,-141512,100292,-90032,36652,-1832,-1328,288],[480,-7680,46600,-139152,222048,-195472,108920,-64960,40992,-12704,544,192],[40,-1200,11100,-47616,109412,-142712,109700,-56512,26916,-11544,2576,-96],[0,-80,1380,-8880,28964,-53624,59340,-40928,19164,-6856,1744,-224],[0,0,60,-736,3636,-9576,14932,-14544,9196,-3848,976,-96],[0,0,0,-16,152,-608,1344,-1824,1608,-944,352,-64]],[[200,1360,5044,12992,24420,33728,35548,28272,15668,5760,1136,64],[1824,10032,30004,62672,93804,97200,77020,45648,17460,3936,-400,-320],[6864,27712,57444,81072,64532,-8096,-44628,-47280,-29796,-10400,-3856,-704],[12320,25344,-440,-52416,-138160,-204752,-96344,-20144,18400,16288,1696,128],[3960,-36080,-141644,-135200,-115196,-28576,175852,95696,46100,2336,-7952,-576],[-31680,-108240,-137684,162416,150228,144336,141972,-120368,-42116,-25824,-7056,1344],[-81312,-59136,95460,470032,-132524,-147040,-120676,-174832,82204,12544,3824,1728],[-107712,130944,188016,239136,-772024,51888,78816,55664,135400,-42080,-5024],[-91080,290928,-118788,-48384,-707636,835200,-56172,-33584,316,-62912,12496,960],[-51040,280720,-479540,251312,-311788,915152,-709180,74800,29292,-11360,15312,-1728],[-18480,158400,-496628,683984,-480740,524448,-764348,455728,-50188,-18464,3920,-1344],[-3936,53632,-268344,629760,-747968,532240,-448056,428144,-200048,20960,4960,-384],[-376,10032,-80228,288864,-537396,552544,-365916,238320,-154244,54816,-5680,-448],[0,784,-11948,66832,-185556,285872,-261428,159664,-80412,33248,-7856,704],[0,0,-596,6512,-28292,64608,-86412,72560,-41132,16320,-3888,320],[0,0,0,160,-1368,4880,-9552,11472,-9048,4832,-1632,256]],[[600,4176,15748,39904,70168,90544,86052,55936,24024,6000,688,32],[4320,22544,65756,126832,150984,124160,63772,2208,-16976,-12576,-3440,-160],[11760,31904,44892,1232,-173856,-269472,-252372,-167296,-65656,-20624,-2160,480],[12000,-43808,-148616,-304496,-466984,-152336,93336,178080,126472,32560,7968,1088],[-5400,-180752,-133516,-19840,167016,741904,396484,109152,-70056,-77136,-12688,-1248],[-14400,-176016,466340,433072,288440,265696,-667436,-315296,-135824,-2432,25840,2208],[30240,2496,946860,-583312,-619152,-386592,-528148,529216,154472,49360,6864,-3744],[112320,37440,572304,-2100464,471176,571056,340400,535040,-337272,-64144,-5952,-384],[153000,-208848,110220,-1830304,2916200,-400176,-349236,-158144,-319544,142416,17168,96],[117600,-417552,376804,-797104,2892664,-2975424,454980,213472,19472,103008,-35216,-1632],[54000,-349792,765332,-835152,1497088,-2908000,2287332,-381568,-127336,12304,-13392,3744],[13920,-156448,620664,-1120464,1204264,-1524912,1959320,-1234784,206040,43920,-5856,-192],[1560,-36464,246652,-728256,1100312,-1047952,973132,-867616,432136,-71280,-5168,1120],[0,-3440,45596,-217968,508424,-661280,561868,-400608,242896,-88000,12816,-416],[0,0,2660,-25584,96688,-190688,223236,-174400,100984,-41040,8688,-480],[0,0,0,-720,5496,-17392,30240,-32832,24216,-12336,3840,-512]],[[1144,8432,32116,76336,125784,147088,114436,58432,18200,3072,240],[5472,30032,82540,113024,83304,-3344,-101604,-106176,-57952,-15360,-1200],[3632,-544,-64084,-315968,-502592,-507776,-367636,-138720,-29928,5536,3600],[-28576,-106720,-250792,-460272,57208,511680,621368,458784,163352,49024,7648],[-84024,-8112,170788,408848,1390632,664176,-76892,-444640,-367272,-96768,-18640,-1664],[-107328,488304,420628,80352,119512,-1793456,-941484,-248576,179936,187136,33456,3072],[-90720,887616,-1040900,-1112544,-415344,-773632,1726124,670432,167832,-52800,-54576,-4864],[-101952,739008,-2821168,1244272,1560680,675456,1040720,-1353536,-341832,-24608,20096,7040],[-147576,452496,-2593700,5121104,-1210072,-1357200,-590932,-769920,745480,112640,-9008,-4608],[-149024,435248,-1389996,4963520,-6443432,1370768,902020,240320,291680,-256512,-13648,3328],[-88272,434912,-960508,2611072,-6041312,5996032,-1368092,-526752,-3704,-35936,44592,-1280],[-28192,256544,-837800,1586672,-3040888,4915264,-3956936,926624,206408,-34368,-5280,-1536],[-3784,76592,-435444,1097840,-1674408,2276240,-2646612,1725984,-399480,-31232,11024,128],[0,8976,-102228,416736,-847000,1077552,-1105140,921856,-463840,97024,-2224,-256],[0,0,-7084,59552,-196464,346240,-390780,326304,-198712,70912,-10000],[0,0,0,1936,-13160,37248,-59328,61824,-45336,22240,-6080,640]],[[1680,12736,45736,102512,153552,146832,90932,35040,7692,792],[5120,25920,40056,4448,-104656,-246896,-243580,-135072,-38460,-3960],[-3040,-42688,-240312,-450528,-521832,-413456,-107212,29168,41124,11880],[-17280,-80192,-208112,335056,899896,1069408,890184,382912,130696,22448],[37360,142304,334952,1345728,420928,-686848,-1167452,-970080,-348084,-91752,-11712],[197120,97984,-217288,-125712,-2621352,-1382816,29388,817840,684820,178024,25824,704],[333760,-879136,-855640,65456,-577192,3207056,1455988,161152,-426940,-295768,-44096,-1664],[331520,-1920608,1646848,2037024,420976,1059360,-3082032,-928128,32856,185680,66528,2880],[254320,-1854112,4932248,-1997904,-2568624,-831888,-903108,2137888,353476,-94520,-50944,-4352],[181760,-1130656,4712072,-7911232,2385856,2120368,582652,309504,-940276,-38312,36800,3968],[107040,-609952,2528696,-7174144,9046024,-2764304,-1335460,-57296,41484,219832,-14336,-3072],[39040,-316896,1191664,-3487152,7161336,-7326848,2314856,572224,-124616,-49904,-16448,1664],[6160,-109440,563160,-1521248,3107616,-4707840,3946732,-1229472,-105244,56456,6336,256],[0,-15840,156360,-573840,1182392,-1784224,2007988,-1345040,386076,-6728,-6304,-576],[0,0,12760,-94800,285576,-498032,607740,-526240,274700,-64968,2112,640],[0,0,0,-3520,21600,-56832,88704,-94080,67560,-29200,6240,-448]],[[2000,14336,49000,100080,122240,94304,45012,12112,1508],[3200,4864,-23912,-124480,-287936,-313488,-191388,-60560,-7540],[-8160,-85056,-210648,-294272,-243768,50624,155988,97744,22620],[-8960,-41408,307152,773296,1025400,1010448,493528,186576,35080],[21040,104224,692968,-81408,-1149904,-1658256,-1539148,-702928,-229516,-35424],[-43200,-167712,-128296,-2193088,-998392,750864,1714092,1457328,490604,92640,4768],[-300160,-187552,389672,-243280,3591736,1739872,-299276,-1270752,-845044,-169696,-12032,-128],[-537280,1144544,1235232,-291600,554784,-4270048,-1422864,384384,688232,266592,21792,384],[-518160,2544672,-1982088,-2549840,-312928,-362464,3675932,588336,-397140,-231168,-34048,-768],[-327360,2332704,-5667192,2633920,2861936,526000,-201476,-1991216,-11964,172928,33216,1280],[-151200,1227872,-4852296,8183648,-3429704,-2109600,540,408528,580628,-75008,-27392,-1536],[-48960,457824,-2205296,6132816,-8213928,3503600,984088,-314608,-204328,-62592,16576,1536],[-7920,133440,-743880,2425056,-4989520,5465872,-2280100,-202160,176636,37728,-768,-1280],[0,21120,-192120,722880,-1684024,2606800,-2318348,899088,-22588,-36704,-3168,768],[0,0,-17160,118512,-357816,665728,-816228,593984,-206716,15840,4608,-384],[0,0,0,4752,-27504,71904,-114912,118944,-74568,24864,-3552,128]],[[1840,12736,39784,66032,65992,39472,12620,1824],[-256,-11904,-68280,-192768,-249288,-176032,-63100,-9120],[-11680,-48576,-88200,-59168,167552,235392,128820,27360],[-2944,116928,349424,569584,694728,359440,146152,30240],[10960,184736,-232888,-918432,-1382088,-1533616,-867556,-338240,-60048],[-21440,-24288,-1045272,-239328,1165232,2050096,1939932,807712,186744,13904],[43456,210816,-99240,2464800,1123152,-966016,-2078204,-1455072,-366400,-37600,-832],[327872,231040,-504032,161088,-3721184,-1259232,995344,1408736,599016,71088,2496],[556496,-1111680,-1232072,383408,241016,3969136,499588,-913472,-576576,-114368,-4992],[473280,-2254784,1899416,2181760,-52168,-884832,-2601188,164992,451760,118048,8320],[234720,-1753024,4441832,-2747040,-2068320,297568,930748,906432,-221024,-102144,-9984],[69312,-709440,3022192,-5645328,3351848,1071216,-554040,-449344,-115632,66656,9984],[10032,-171744,1028376,-3123072,4678408,-2666224,-219884,351328,99792,-11584,-8320],[0,-24288,223416,-896544,2024288,-2459184,1299588,-65024,-101672,-6000,4992],[0,0,19272,-133344,418320,-755552,768012,-377280,50592,13792,-2496],[0,0,0,-5280,30576,-81312,124992,-111552,53448,-11792,832]],[[1392,8832,22344,30800,23688,8848,1452],[-1792,-18560,-75480,-124928,-107304,-44240,-7260],[-4128,-11840,7960,142784,192352,104864,21780],[16768,78144,179120,286000,130984,51520,12168],[20880,-106656,-384664,-687808,-974376,-678096,-311364,-62304],[832,-267744,103112,848576,1487632,1672784,845884,233536,22776],[23488,-46720,1013368,309248,-1122192,-2071328,-1605052,-491968,-66528,-2336],[-35648,-205952,62112,-2047104,-592032,1341472,1772080,837600,131256,7008],[-263792,-187456,430424,309840,2735800,109072,-1285692,-884064,-216960,-14016],[-390720,820544,836408,-439488,-990248,-2148880,422300,728800,235536,23360],[-266400,1360064,-1437752,-1197184,562944,1096512,864252,-399136,-212160,-28032],[-91200,793920,-2331344,2059056,723144,-664608,-584696,-104928,146832,28032],[-13200,210528,-1102344,2451360,-1997592,-116688,454868,145344,-39552,-23360],[0,26400,-244392,909696,-1608640,1197200,-120188,-161312,-1800,14016],[0,0,-19800,138048,-407760,605248,-421716,90080,22176,-7008],[0,0,0,5280,-30672,76992,-100800,68352,-21576,2336]],[[840,4304,9188,9552,4132,760],[-2016,-16080,-38364,-42960,-20660,-3800],[-368,7104,61220,93248,53868,11400],[6432,28736,65768,4768,-6440,-848],[-16456,-79056,-197660,-389568,-335820,-181112,-40464],[-29312,72336,323948,658736,941996,576200,188080,22896],[-8736,231168,-34780,-688672,-1298820,-1161592,-428544,-73264,-3696],[-19456,30464,-690256,-79984,1070920,1426816,761856,151104,11088],[24888,139824,115404,1191216,-182324,-1159160,-875232,-256416,-22176],[156768,96720,-305220,-554960,-1112412,517624,761824,292032,36960],[184464,-458560,-349812,477920,744612,490840,-462720,-272704,-44352],[87264,-537024,802024,272736,-527352,-464144,-22080,198432,44352],[15048,-195504,750828,-949440,3548,386680,122352,-69216,-36960],[0,-25872,214836,-626832,701540,-137192,-156560,10704,22176],[0,0,18348,-117504,283764,-293480,97920,20336,-11088],[0,0,0,-4752,25560,-54048,53568,-23904,3696]],[[360,1584,2468,1232,252],[-1440,-6576,-10828,-6160,-1260],[1040,13440,26484,16976,3780],[1760,6976,-13976,-12592,-2920],[-5800,-29488,-93276,-101600,-64628,-16048],[12160,60144,171068,340560,253316,97600,14448],[22880,-40576,-230604,-508720,-549804,-244192,-51904,-3600],[5120,-131072,51120,517568,738456,455824,112368,10800],[10520,15312,313612,-188112,-675532,-567456,-195840,-21600],[-14560,-77264,-164372,-341648,371900,524160,233952,36000],[-67440,-23168,204924,290064,142796,-350784,-226048,-43200],[-54240,184896,34536,-264528,-219256,47328,172128,43200],[-12760,120240,-274260,43488,212804,55120,-72192,-36000],[0,20240,-132060,252240,-96852,-93376,19632,21600],[0,0,-13860,72400,-123876,66592,9920,-10800],[0,0,0,3520,-15800,25232,-16464,3600]],[[120,368,212,48],[-480,-1552,-1060,-240],[1200,4000,2988,720],[160,-4640,-4200,-1088],[-1720,-11920,-17020,-12896,-3552],[3840,23408,75188,68912,31480,5584],[-6880,-38080,-118916,-164880,-89120,-23552,-2208],[-10880,24256,145616,238896,176472,53904,6624],[520,45008,-80452,-248592,-237440,-96640,-13248],[-4640,-23984,-52988,161968,234704,121312,22080],[6960,39968,59076,3696,-172544,-121216,-26496],[19680,-10144,-76904,-54624,50960,96352,26496],[7480,-43440,25580,72000,7008,-46720,-22080],[0,-11440,50540,-41200,-32200,16464,13248],[0,0,7700,-28976,27680,1408,-6624],[0,0,0,-1936,6552,-6896,2208]],[[24,16,4],[-96,-80,-20],[240,224,60],[-480,-480,-136],[-600,-1200,-1100,-336],[1280,9072,10468,5728,1208],[-2144,-14912,-29044,-19616,-6560,-832],[3200,21056,44944,42000,16056,2496],[2664,-16848,-53940,-60960,-29696,-4992],[-1440,-1776,41204,65408,39312,8320],[2160,4704,-10124,-52864,-40640,-9984],[-2976,-10592,-3848,23328,33680,9984],[-2856,6512,13052,-4752,-18432,-8320],[0,4304,-9668,-5088,7608,4992],[0,0,-2876,6432,-928,-2496],[0,0,0,720,-1608,832]],[[],[],[],[],[],[448,672,448,112],[-768,-2528,-2272,-1008,-176],[1088,4192,5472,2688,528],[-1408,-5856,-8544,-5152,-1056],[320,5408,10208,7232,1760],[0,-2592,-9120,-7744,-2112],[-320,928,5280,6688,2112],[640,736,-2208,-4064,-1760],[0,-960,96,1872,1056],[0,0,640,-464,-528],[0,0,0,-160,176]],[[],[],[],[],[],[],[-64,-96,-64,-16],[128,288,192,48],[-192,-480,-384,-96],[256,672,576,160],[-192,-672,-640,-192],[128,480,576,192],[-64,-288,-384,-160],[0,96,192,96],[0,0,-64,-48],[0,0,0,16]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nNegRightCalc : threeOps.times [constRow (-1)] nRight=nNegRight := by decide
theorem nNegRightVal (y b t : ℝ) : val3 y b t nNegRight=-(n2 y b t*(sh (y+t) b*sh (y+2*t) b)) := by
  rw [←nNegRightCalc]
  rw [(three_laws y b t).mul,nRightVal];simp [val3,horner,const_eval]
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nDifference : Sheet := [[[0,0,0,896,2968,5328,6508,5920,4044,1944,624,96],[0,-224,-1312,4976,16368,24832,24236,18112,10508,4536,1456,224],[0,-2464,-12112,10016,33528,37408,19932,7952,2180,712,624,96],[0,-12320,-48544,14640,31096,13504,-19960,-12704,-4304,768,1248,64],[0,-36960,-107920,55984,15560,512,-27540,8352,7740,5048,1328,-288],[0,-73920,-135840,187424,-17096,38544,-16204,21072,-3220,-968,-1168,-672],[0,-103488,-69024,338640,-157352,81568,-67604,2784,-14220,2984,-208,-288],[0,-103488,65856,317664,-384896,174720,-120720,33696,2544,8960,-1824,-192],[0,-73920,159072,85728,-430936,354416,-155772,68192,-6364,712,-3888,288],[0,-36960,149280,-141520,-175072,393344,-237580,66656,-16860,1704,-1392,672],[0,-12320,82160,-187072,107816,165376,-240268,90064,-6388,1368,-1072,288],[0,-2464,27488,-107536,170680,-68704,-87960,85152,-12560,-4928,288,192],[0,-224,5168,-33552,89976,-106048,38308,20064,-12844,-2584,1936,-96],[0,0,416,-5312,22968,-45328,43308,-17904,2148,-1176,1104,-224],[0,0,0,-304,2568,-8128,12740,-10816,5372,-1992,656,-96],[0,0,0,0,80,-480,1184,-1568,1264,-704,288,-64]],[[0,0,1536,8288,20472,31776,35020,28208,15668,5760,1136,64],[0,-1120,8672,42992,83216,94960,77100,45712,17460,3936,-400,-320],[0,-9280,25072,86608,88184,9792,-40004,-46960,-29796,-10400,-3856,-704],[0,-31200,84160,101056,-48312,-191056,-107400,-23152,18400,16288,1696,128],[0,-48000,296080,90032,-140856,-134736,134748,101456,48244,2336,-7952,-576],[0,-4800,698592,-129872,-127272,-28144,169396,-76272,-42908,-26624,-7056,1344],[0,120960,987744,-903872,-16216,-193280,33836,-129184,58172,12160,3952,1728],[0,248640,756864,-1836544,728448,-307040,264016,38144,91792,-35328,-4896],[0,268800,130080,-1815872,1960456,-711264,380772,-105776,-30788,-48064,11728,960],[0,180000,-321120,-725168,2144896,-1621840,453140,-148944,25788,2144,13520,-1728],[0,75200,-337744,254160,904136,-1711776,896628,-86320,8052,-13088,2384,-1344],[0,18080,-158528,426816,-215672,-645360,874296,-267632,-46560,11936,4448,-384],[0,1920,-37808,197168,-371656,163728,246900,-247760,23708,29728,-4912,-448],[0,0,-3680,39952,-139752,200272,-96628,-26960,23724,8256,-6064,704],[0,0,0,2720,-19688,51296,-61788,35776,-11340,5184,-2480,320],[0,0,0,0,-720,3744,-7808,8544,-5776,3008,-1248,256]],[[0,768,7824,29888,62576,87136,85204,55840,24024,6000,688,32],[0,4704,38496,108112,147672,127200,65452,2432,-16976,-12576,-3440,-160],[0,17024,73104,74672,-108032,-241728,-247972,-167456,-65656,-20624,-2160,480],[0,61248,67200,-165520,-475496,-208400,64296,172800,126472,32560,7968,1088],[0,181152,-57312,-380112,-212912,625376,412916,126400,-66840,-77136,-12688,-1248],[0,343104,-598176,-490224,150304,593840,-497948,-307648,-142312,-3632,25840,2208],[0,362880,-1719648,-92176,213472,206144,-574404,404960,145384,50576,7056,-3744],[0,124416,-2585088,1791008,223616,589920,-52464,419200,-285184,-60992,-6016,-384],[0,-178752,-2094768,4062048,-1344240,433344,-603204,-116800,-235512,130512,16784,96],[0,-274848,-683232,3885360,-4055144,1029152,-374252,263904,64384,80512,-34064,-1632],[0,-171264,250320,1486928,-4066880,2953440,-303852,-16960,-104520,-2288,-11344,3744],[0,-53824,318336,-248848,-1411880,2780304,-1336568,-178720,114344,36912,-4832,-192],[0,-7008,112128,-415184,293168,736128,-1131780,303840,165432,-56304,-4784,1120],[0,0,14112,-124432,318576,-226096,-154532,215520,-4680,-49968,11664,-416],[0,0,0,-10608,63328,-126304,98004,-20480,4568,-14352,6448,-480],[0,0,0,0,2832,-12384,20928,-18144,10832,-6432,2880,-512]],[[0,2400,18832,60528,114448,142224,113268,58304,18200,3072,240],[0,10720,59744,108416,93400,6192,-98324,-105792,-57952,-15360,-1200],[0,15680,15120,-200384,-430528,-486112,-366596,-139360,-29928,5536,3600],[0,-5440,-150272,-500784,-94088,404992,582856,453024,163352,49024,7648],[0,-99840,-266912,-96160,1195728,728496,-2924,-415904,-362984,-96768,-18640,-1664],[0,-358080,-184800,451520,946848,-1379440,-914844,-277376,167752,185536,33456,3072],[0,-725760,552608,830848,231200,-1334016,1315068,624544,173688,-49984,-54320,-4864],[0,-840960,2276864,628192,112640,-499520,1079344,-1110464,-318560,-25056,19840,7040],[0,-491040,3565008,-1908240,-565712,-1188592,42044,-605344,658056,107136,-9008,-4608],[0,-30240,2756768,-4934080,1161752,-20240,983156,149664,199728,-238848,-13136,3328],[0,137920,875088,-4274048,4527360,-393920,-281516,-465600,-25144,-17632,43056,-1280],[0,77120,-128256,-1276208,3883320,-2821856,-391032,490880,162520,-29504,-6304,-1536],[0,13760,-159936,239296,863728,-2134480,1005756,460800,-286648,-23680,11024,128],[0,0,-30240,198144,-268944,-240432,589500,-131424,-189720,78912,-2736,-256],[0,0,0,23360,-107616,138272,-22860,-29440,-32600,39552,-8720],[0,0,0,0,-6320,22176,-28416,19488,-14480,11680,-4800,640]],[[0,4320,28592,83312,140688,141808,89860,34944,7692,792],[0,12000,37920,26144,-76376,-230592,-239116,-134592,-38460,-3960],[0,-960,-119760,-335008,-473216,-410848,-111996,28112,41124,11880],[0,-31040,-214016,122320,665224,941376,855160,379808,130696,22448],[0,-24320,33408,1089376,543712,-476352,-1040300,-933376,-344868,-91752,-11712],[0,79680,298176,690336,-1957376,-1324816,-71972,748528,665708,176824,25824,704],[0,385280,382112,-67904,-1627856,2334016,1317572,189248,-404764,-290584,-43904,-1664],[0,823040,-147456,-629120,-708944,1639168,-2378416,-828800,27776,181600,65952,2880],[0,939360,-1788816,-1060016,-738704,582064,-908596,1776800,316420,-93624,-50560,-4352],[0,544480,-2925792,1053696,997832,1551008,-53908,176384,-825348,-31304,36672,3968],[0,103360,-2002896,3608384,-180800,-934624,-1058580,45936,91116,199352,-14848,-3072],[0,-35520,-480768,2613552,-2964344,-559872,1149432,395392,-127288,-54032,-14912,1664],[0,-14400,73824,443488,-1921504,1498272,731740,-780064,-53484,56584,5952,256],[0,0,38400,-146496,-126192,708016,-330940,-392240,272340,-13560,-6176,-576],[0,0,0,-31200,96144,-32512,-69300,-33920,115340,-48648,2432,640],[0,0,0,0,8640,-22464,20160,-16800,23600,-17920,5280,-448]],[[0,5280,31728,82032,111312,90432,44260,12048,1508],[0,5216,-1248,-81664,-250968,-296912,-187628,-60240,-7540],[0,-23040,-117264,-244672,-249856,32864,148932,96784,22620],[0,-31296,119424,466544,802536,927632,478472,185360,35080],[0,9920,443904,59360,-759680,-1339728,-1412348,-678864,-227372,-35424],[0,24000,213120,-1474240,-900768,494416,1468860,1364208,477188,91840,4768],[0,-34176,-100704,-1026720,2406160,1471104,-194716,-1154816,-806804,-166112,-11904,-128],[0,-244352,-335616,-341760,1456176,-3002016,-1176144,347872,652288,258240,21408,384],[0,-560736,-253008,122384,788432,-829600,2790988,463824,-383828,-223872,-33280,-768],[0,-602400,785184,1161056,1032552,-531312,-128884,-1594512,21908,169280,32448,1280],[0,-298880,1460592,-69600,-1383520,-1236512,368748,409968,472468,-78976,-26880,-1536],[0,-48192,806784,-1608688,-521336,1583440,531272,-349776,-189656,-47040,16576,1536],[0,4608,95328,-832736,1119200,702768,-1231668,-38928,167324,30432,-1536,-1280],[0,0,-27072,-6432,389904,-347536,-478556,532464,-49188,-32256,-2400,768],[0,0,0,24768,-31152,-51520,-17556,186496,-130652,16224,3968,-384],[0,0,0,0,-7200,12096,-10752,26208,-34864,17664,-3168,128]],[[0,4896,25840,52784,58608,37056,12188,1792],[0,-1376,-34848,-148352,-219096,-164736,-60940,-8960],[0,-14784,-63888,-77088,132640,215840,123780,26880],[0,27584,142720,366576,593608,330640,140888,29760],[0,66240,-97056,-489088,-943184,-1301056,-794836,-324512,-58976],[0,30336,-542208,-179360,740752,1559792,1700492,749888,179024,13504],[0,3904,-317536,1424672,817248,-704768,-1742956,-1314688,-343104,-35616,-768],[0,576,-70656,730272,-2282768,-908256,851856,1255392,551216,66336,2304],[0,71904,177648,417008,-461104,2643328,284372,-835392,-528448,-105664,-4608],[0,220640,394976,172544,-662008,-408736,-1814644,230528,420128,108736,7680],[0,219520,-95760,-987040,-693664,696096,695692,620928,-223744,-94592,-9216],[0,80640,-422016,-284816,1305768,364304,-577768,-341888,-60704,63232,9216],[0,6720,-154560,409696,416528,-1166848,51300,295136,65696,-14656,-7680],[0,0,6720,84000,-162624,-357840,622068,-108480,-77424,-1920,4608],[0,0,0,-10080,-10080,-8512,176988,-196096,45120,9888,-2304],[0,0,0,0,3360,-4032,16128,-38304,31216,-9248,768]],[[0,3360,13616,23312,20048,7888,1340],[0,-5472,-45792,-94464,-90520,-39440,-6700],[0,-6336,-8208,103744,162464,93824,20100],[0,14784,82944,216944,105576,44288,11000],[0,-29952,-134560,-357728,-727568,-564176,-278004,-57888],[0,-77184,67584,433408,935696,1317520,721132,208448,20752],[0,-43712,440992,143552,-726368,-1527872,-1320780,-424192,-58176,-1952],[0,-16832,194816,-1021536,-321616,1032640,1426704,705120,112272,5856],[0,15456,96048,-151536,1507888,-71056,-1068492,-738496,-183040,-11712],[0,19936,-64992,-341952,-356152,-1219504,455212,618880,197792,19520],[0,-33152,-310416,-122368,613344,608384,446988,-368896,-179200,-23424],[0,-37632,-78336,623856,74056,-568064,-342024,-11456,127264,23424],[0,-8064,61248,150592,-662128,127632,318340,71136,-41984,-19520],[0,0,2496,-25152,-164928,441136,-142828,-102080,6480,11712],[0,0,0,1536,-6432,98624,-173124,67840,12352,-5856],[0,0,0,0,-864,5184,-23808,31584,-14512,1952]],[[0,1440,5136,6672,3128,608],[0,-5760,-21504,-29712,-15640,-3040],[0,480,36000,66816,41512,9120],[0,6880,40224,-2624,-8672,-1472],[0,-11680,-65712,-235664,-236072,-140704,-33312],[0,24960,106848,308288,626888,426016,148096,18688],[0,55360,-43008,-346768,-788264,-824512,-323136,-56512,-2720],[0,24000,-245760,5536,694000,982496,558432,113472,8160],[0,10080,-29328,497104,-216632,-829984,-635520,-189568,-16320],[0,-15360,-73728,-147760,-456808,450592,563392,215040,27200],[0,-31520,28512,269568,281080,144224,-370752,-202240,-32640],[0,-9120,155616,-50272,-324320,-186304,57600,151168,32640],[0,1440,31536,-216656,109352,209760,34464,-61824,-27200],[0,0,1440,-44544,185784,-113248,-77120,17664,16320],[0,0,0,-2160,30216,-89152,59520,7360,-8160],[0,0,0,0,720,-7776,18336,-13248,2720]],[[0,480,1232,688,152],[0,-1920,-5248,-3440,-760],[0,4800,13600,9712,2280],[0,2720,-10560,-9840,-2448],[0,-4160,-39120,-52880,-38600,-10368],[0,7680,49824,173840,148680,62528,9856],[0,-14720,-73024,-230176,-310520,-149600,-33152,-2240],[0,-24640,35200,254720,401360,271584,69888,6720],[0,-3360,85296,-130640,-386360,-335680,-120064,-13440],[0,-4480,-29248,-77616,249112,317248,143488,22400],[0,8640,53536,60816,-11080,-228992,-140032,-26880],[0,15520,-30272,-99472,-45616,70912,109696,26880],[0,3200,-37424,47152,80744,-2112,-52480,-22400],[0,0,-5600,42896,-52968,-31616,19200,13440],[0,0,0,4000,-24744,30432,640,-6720],[0,0,0,0,-1040,5664,-7040,2240]],[[0,96,64,16],[0,-384,-320,-80],[0,960,896,240],[0,-1920,-1920,-544],[0,-2400,-4800,-4400,-1344],[0,2880,24864,27536,14288,2816],[0,-4416,-34176,-64912,-39488,-11296,-1088],[0,6720,45184,90048,76944,25440,3264],[0,5856,-33984,-100688,-103680,-45248,-6528],[0,-2240,-384,75344,106144,57408,10880],[0,3200,3328,-21808,-84096,-58240,-13056],[0,-4544,-13312,864,37536,47744,13056],[0,-2784,10304,15728,-10176,-25920,-10880],[0,0,4256,-13456,-5232,10944,6528],[0,0,0,-2864,8384,-1632,-3264],[0,0,0,0,720,-2016,1088]],[[],[],[],[],[],[0,1344,2016,1344,336],[0,-1984,-6144,-5056,-1984,-288],[0,2624,9216,11136,4944,864],[0,-3264,-12288,-16512,-9216,-1728],[0,960,10944,18944,12576,2880],[0,-320,-5376,-16640,-13312,-3456],[0,-320,2304,9600,11424,3456],[0,960,768,-4224,-6912,-2880],[0,0,-1440,448,3216,1728],[0,0,0,960,-832,-864],[0,0,0,0,-240,288]],[[],[],[],[],[],[],[0,-128,-192,-128,-32],[0,256,576,384,96],[0,-384,-960,-768,-192],[0,512,1344,1152,320],[0,-384,-1344,-1280,-384],[0,256,960,1152,384],[0,-128,-576,-768,-320],[0,0,192,384,192],[0,0,0,-128,-96],[0,0,0,0,32]]]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nDifferenceCalc : threeOps.plus nLeft nNegRight=nDifference := by decide
theorem nDifferenceVal (y b t : ℝ) : val3 y b t nDifference=n2 (y+t) b t*(sh y b)^2-n2 y b t*(sh (y+t) b*sh (y+2*t) b) := by
  rw [←nDifferenceCalc]
  rw [(three_laws y b t).add,nLeftVal,nNegRightVal];ring
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def nProductRow00 : Inner := [[0,0,0,896,2968,5328,6508,5920,4044,1944,624,96],[0,-224,-1312,8560,28240,46144,50268,41792,26684,12312,3952,608],[0,-3360,-17360,35296,116808,168704,155924,115920,68476,30520,10192,1568],[0,-23520,-104864,88144,275288,333440,231216,151456,83640,38608,14976,2176],[0,-101920,-380016,195440,409552,383632,115664,83616,49680,32480,16512,1536],[0,-305760,-908544,544240,382200,296080,-142160,28176,21144,31216,15584,-832],[0,-672672,-1466192,1492816,25536,330240,-357568,94320,4304,33184,8704,-4352],[0,-1121120,-1505504,3035344,-1023544,747808,-618480,191968,-47000,36048,-3104,-6464],[0,-1441440,-642928,4193904,-2967456,1697392,-1136632,312320,-86648,55632,-15776,-5184],[0,-1441440,768768,3649360,-4854696,3224144,-1871608,573808,-87152,69280,-29888,-1152],[0,-1121120,1828112,1370512,-4875024,4645696,-2675704,903408,-116056,51280,-37472,3648],[0,-672672,1953952,-1044368,-2557128,4545248,-3218320,1151808,-162184,22576,-29728,6336],[0,-305760,1364272,-2066480,288368,2539184,-2861232,1235872,-175216,-6560,-12800,5376],[0,-101920,663936,-1674544,1663144,173104,-1529872,1000176,-167000,-33904,4896,2368],[0,-23520,224784,-840080,1424832,-935168,-176288,468624,-119728,-40544,16768,-512],[0,-3360,50656,-274832,678744,-797856,377264,13152,-28296,-30992,17568,-1984],[0,-224,6832,-56624,197576,-338048,292716,-122720,33036,-22056,11440,-1824],[0,0,416,-6528,33720,-80720,101372,-70576,31220,-13368,5456,-992],[0,0,0,-304,2888,-10048,17476,-17088,10428,-4808,1808,-352],[0,0,0,0,80,-480,1184,-1568,1264,-704,288,-64]]
def nProductRow01 : Inner := [[0,0,1536,8288,20472,31776,35020,28208,15668,5760,1136,64],[0,-1120,14816,72560,153232,200752,191148,134864,63956,19200,1648,-448],[0,-12864,74224,277648,442792,417024,303476,161648,43492,-1568,-11952,-3648],[0,-62496,306816,628064,519464,33424,-113392,-144080,-116696,-59264,-39040,-8576],[0,-151424,1174640,952112,-186672,-1250800,-667664,-347488,-122640,-47232,-57216,-9984],[0,-96096,3661632,686304,-1447816,-2291616,-5376,-320,111240,-13312,-78112,-4992],[0,576576,8389680,-2029584,-2101104,-2340704,1605392,-28976,182736,-94336,-97792,8448],[0,2274272,13563264,-10104096,-188328,-2827984,2722512,-866960,298264,-184768,-67616,25216],[0,4612608,14801072,-22822096,7697728,-5488688,4050920,-1386400,730168,-300800,-1824,29568],[0,6301152,9335040,-31721536,22464376,-11757696,6812856,-1731008,821616,-522368,84416,17664],[0,6214208,153296,-27420976,35263712,-22137440,10622360,-2793776,521976,-556864,186144,-3456],[0,4516512,-6451328,-11860448,33220936,-30709104,15130928,-4004752,403080,-325440,212064,-24192],[0,2411136,-7376304,2743184,16578608,-27734480,18026288,-5031776,312816,-60544,136960,-29440],[0,923104,-4711744,7916576,-160536,-13795168,14912224,-5567488,243384,194816,31264,-18560],[0,240576,-1935600,5769552,-6418192,-841632,6810576,-4266704,369424,340608,-62848,-3840],[0,38304,-508800,2363808,-4668600,3543952,348656,-1592048,296584,276928,-103008,7040],[0,2816,-78192,574896,-1718328,2355152,-1372116,163888,-16460,157056,-79056,9792],[0,0,-5344,75728,-346472,712528,-730948,387632,-144516,84096,-39216,6336],[0,0,0,3936,-33800,104544,-158188,132032,-71100,33632,-13552,2496],[0,0,0,0,-1040,5664,-12544,14816,-10832,5824,-2400,512]]
def nProductRow02 : Inner := [[0,768,7824,29888,62576,87136,85204,55840,24024,6000,688,32],[0,7776,63648,194512,316088,348640,266188,112960,16448,-11616,-5232,-288],[0,44928,220912,420400,297392,60704,-164532,-308512,-223008,-108128,-20080,1120],[0,209856,391232,-19792,-1234456,-1410640,-1155976,-778560,-308688,-125600,4256,10560],[0,780000,-24208,-1999216,-3639872,-1128160,-176880,173760,176432,-55200,57856,20736],[0,2085408,-3067584,-5143168,-3399560,4018416,1799352,947904,6880,-267264,93856,18880],[0,3706560,-12874576,-6469472,621248,9630912,-1210400,-44832,-885712,-348768,209408,4864],[0,3734016,-31839808,2368528,4398552,11080976,-7524744,1329120,-1020992,80576,308384,-29760],[0,123552,-52342576,32339824,-465056,12409824,-10637512,5112320,-1960864,440448,207072,-62400],[0,-6246240,-57547776,77782848,-27265912,18940336,-13305104,5806784,-3829024,1095808,23232,-54912],[0,-11202048,-39090480,105175840,-76175008,36428608,-18678600,5173920,-3416272,1982624,-262240,-21312],[0,-11389248,-9928256,85957840,-111489208,66826160,-25931352,5958624,-1646304,1789120,-552352,25920],[0,-7698912,9318608,36016496,-94927552,87396704,-36846064,6492224,-357808,838944,-513664,62464],[0,-3542304,12128192,-3244096,-41389784,70293584,-43178424,8380480,1000352,-98944,-251808,54336],[0,-1074240,6828432,-13786336,607552,28817856,-31882560,10253216,1212304,-953760,22656,23552],[0,-194688,2212928,-8341904,11248328,-97872,-11239448,7098016,222912,-1143872,230112,-4800],[0,-16032,399968,-2544176,6192432,-5893312,692436,1662176,-21944,-701808,248048,-20832],[0,0,31328,-394832,1561888,-2639568,2004548,-645888,274016,-312480,139952,-18016],[0,0,0,-23312,178416,-480480,613212,-422400,209968,-117312,50256,-8224],[0,0,0,0,6192,-30240,59264,-61728,41520,-22688,9600,-1920]]
def nProductRow03 : Inner := [[0,2400,18832,60528,114448,142224,113268,58304,18200,3072,240],[0,17248,103776,230976,300888,226544,13932,-95936,-81248,-27072,-2992,-128],[0,44928,128432,-144928,-589008,-971776,-1154420,-723264,-278912,-24608,12560,640],[0,-9280,-433792,-2010576,-2155768,-1608768,-979576,53696,223376,237664,66208,-1920],[0,-559264,-1889808,-3396496,1473440,2726464,2213456,1600800,353392,311808,32128,-18944],[0,-2693856,-2730688,390848,11867864,3709440,458008,-997952,-1069408,290560,-34016,-27648],[0,-7771456,2787056,10240128,17323616,-11005088,-3860112,-2929472,-253456,1086272,-94208,-18176],[0,-14879744,25511552,17875088,10276344,-28402912,6661480,-984864,1934656,1129600,-419424,1280],[0,-18612000,70426576,1229616,-616512,-32903072,23233176,-7374816,2210720,92736,-569632,56832],[0,-13182048,116537344,-64445472,5087336,-32959648,27241584,-16780224,6033120,-591424,-315712,83712],[0,-568832,124524048,-158507808,57851840,-38295776,27607592,-14718528,10343344,-2526144,-16224,50688],[0,9779904,82400384,-202236592,151007592,-63721248,28762264,-9721248,7537632,-4223360,563040,7680],[0,11488928,25137488,-149723760,201481568,-114692032,32299024,-5636512,2901776,-3054976,947712,-56832],[0,7155680,-7578432,-54695680,149244104,-139550848,48468136,-1140672,-1234208,-1099392,658400,-83968],[0,2682816,-11536048,4399424,51970208,-95837536,56643376,-4505024,-5099312,776512,219776,-49408],[0,573824,-5295232,14207472,-4293976,-28970272,35266552,-9149792,-4422848,2212096,-184864,-11520],[0,54208,-1192096,6287456,-11126736,3454864,7859348,-5250912,-1601080,1922368,-410448,18944],[0,0,-110432,1211424,-3986784,5067824,-2073756,-97152,-631552,898944,-305680,28032],[0,0,0,83328,-557552,1267936,-1299796,714880,-402672,298848,-121904,16256],[0,0,0,0,-22288,96096,-163712,149600,-97520,58272,-24960,4480]]
def nProductRow04 : Inner := [[0,4320,28592,83312,140688,141808,89860,34944,7692,792],[0,19680,76960,117280,28584,-232256,-332748,-228032,-80492,-13080,-960],[0,5888,-214544,-711232,-1306112,-1691008,-983996,-242032,90988,61368,6048,192],[0,-128320,-1035840,-979216,-340152,326848,1894056,1523616,815696,148192,-19808,-832],[0,-238880,-826864,4341616,5252136,3710912,3003148,217344,24892,-311720,-124496,2272],[0,679296,2532224,12871056,-554104,-5203376,-4300764,-3340432,208060,-315336,-56912,23008],[0,5149408,6936480,10983232,-27049944,-8044800,-1366132,2467616,3367508,-442168,-11408,19680],[0,16038176,1457760,-7108992,-46102240,24723552,4799248,5456544,980816,-2151520,84192,9664],[0,31162560,-33239840,-26150816,-37102376,59780016,-21141804,3001280,-2304284,-1735256,624624,-6816],[0,39679200,-103230208,-7202976,-14968032,64500608,-49026668,19549952,-2795772,-295864,611184,-69024],[0,31618752,-168941648,87263824,-12327768,56325664,-46525660,32905488,-11750084,568856,262640,-60192],[0,12071936,-170048000,212921456,-77337352,46217344,-37413464,22689504,-16732464,4139744,-44640,-24000],[0,-3322912,-103030128,249106160,-191131624,63806208,-22594748,11259904,-9632172,5504840,-825456,6816],[0,-6912320,-29238400,159582928,-228329624,120388400,-14228484,-2209936,-2801132,2993000,-961648,69024],[0,-3868320,4811456,45386208,-140204936,135723488,-34048668,-12605312,4699996,710296,-462128,60576],[0,-1056224,6993120,-6679520,-33776336,74778688,-42754496,-5015456,9696528,-1750112,-66784,22336],[0,-119392,2243280,-8974896,7371736,13104288,-20256040,2794816,6455936,-2912864,325328,-2272],[0,0,259168,-2394080,6102344,-4518592,-1178472,901728,2243480,-1811664,408336,-23008],[0,0,0,-199472,1135160,-2076288,1574056,-745920,745128,-616752,204848,-20256],[0,0,0,0,53872,-200928,291808,-239360,170880,-115968,47040,-7168]]
def nProductRow05 : Inner := [[0,5280,31728,82032,111312,90432,44260,12048,1508],[0,9056,11296,-86784,-368472,-502416,-370028,-151824,-32276,-3168],[0,-55936,-313680,-820288,-1281920,-538176,221732,396976,172244,24768,1440],[0,-172992,3840,609840,1547144,3743440,2792984,1184112,65664,-88800,-7072,-128],[0,-37728,2705424,3014864,1834024,2020720,-2145316,-1927600,-1343820,-324032,20784,576],[0,354048,5155520,-6854672,-9793912,-5815888,-5386684,581520,-46156,326208,155504,-1600],[0,-570048,1379104,-28246352,-1695128,8640672,7698860,6639680,-1026916,48288,18864,-19904],[0,-6689952,-7384832,-33330224,46425136,10966368,2300304,-3831200,-5929328,495552,52192,-2688],[0,-21807264,-6195968,-9155040,80404376,-45332768,-2521516,-5750448,-1034980,2821408,-96848,-6720],[0,-41732256,29870016,22510096,68022080,-90700208,42547220,-4631760,1369852,1374304,-651408,9792],[0,-51172864,105284848,12616384,33180056,-85578624,69725444,-32423184,2634692,449664,-320912,54720],[0,-39510784,167647488,-80597168,11267992,-63067696,52285016,-40580944,15938464,-620384,-161568,13824],[0,-16739616,154160208,-194985776,61928088,-27121968,32419508,-21572944,16849500,-4825600,127504,11712],[0,-1102272,80716992,-203523440,157905320,-27108176,-1332932,-7438416,7401436,-4316800,797648,-14784],[0,2532672,18032192,-106254928,166398488,-76161600,-16732572,13653088,1154068,-1724640,532112,-49728],[0,1174368,-3148544,-19286352,78518400,-80689184,7529728,23001472,-7720080,-40064,182304,-19072],[0,174720,-2634320,5957840,8965848,-31696224,16864568,10301984,-10296848,2158240,-51440,-5568],[0,0,-422240,3102320,-5140888,-693792,4521816,1781280,-5129848,2275392,-301744,6592],[0,0,0,334880,-1554072,2098272,-1040952,876096,-1456968,962304,-231504,14912],[0,0,0,0,-91728,288288,-353408,291456,-265248,188160,-65856,8064]]
def nProductRow06 : Inner := [[0,4896,25840,52784,58608,37056,12188,1792],[0,-2912,-58400,-265344,-429912,-378240,-189228,-49984,-6032],[0,-49216,-252432,-511648,120160,732544,711700,307840,58216,4752],[0,60224,380032,1268016,3491528,2449360,634360,-339584,-229352,-26544,-960],[0,517664,396032,-146544,83312,-5096896,-4323532,-2297376,-371880,83664,4528,32],[0,765120,-4915712,-5619536,-2397760,-4559952,2949156,2091328,1571816,435408,-13040,-160],[0,322816,-12177664,8600112,15112544,8158560,7947804,-2334208,-526056,-372592,-137264,480],[0,827968,-10156928,43152992,3231776,-11452576,-10808544,-9524800,1671152,310496,55968,12480],[0,6479808,1762544,54432032,-62296144,-8022112,-810612,5201440,6735432,-604336,-95760,-8416],[0,20765088,7684928,27503472,-98186056,64509408,-2416732,2376672,-303344,-2504576,133104,10912],[0,38201152,-16971792,-11599184,-78980864,97510336,-57515100,5693856,594024,-264304,432208,-13984],[0,43631168,-74539136,-17816784,-36805768,77114576,-65444296,36665248,-2785032,-692016,-6144,-22784],[0,30548384,-115065696,46669008,4240272,45439264,-38381188,31257152,-15131704,916080,152976,8288],[0,11753984,-93547008,121086416,-20627568,-7895600,-16339876,13055968,-10060760,3749200,-201360,-12896],[0,1377024,-39324384,109620816,-82727456,-14905984,24420148,1510752,-3717784,1790320,-456336,18080],[0,-558272,-5343360,42246336,-75941456,24595104,32448112,-19231520,652192,691648,-116064,16576],[0,-160160,1592448,2346960,-23586464,26790336,7079592,-20649664,7489944,-392336,-61744,96],[0,0,480480,-2491632,991056,5352864,-1436664,-7807296,6517616,-1591968,81296,2144],[0,0,0,-400400,1413984,-1196448,569976,-1795584,2279088,-1030176,161392,-4576],[0,0,0,0,112112,-288288,314688,-340032,381024,-240576,67200,-6272]]
def nProductRow07 : Inner := [[0,3360,13616,23312,20048,7888,1340],[0,-11616,-94688,-212352,-244760,-156112,-50092,-7168],[0,-29632,-90000,317952,761632,740256,364404,86624,9048],[0,64320,452352,1774704,954984,-380224,-807624,-378144,-57912,-3168],[0,-70208,-286400,-527296,-5229584,-4383792,-1887340,-12128,195560,15744,240],[0,-1018560,-780992,417664,-2244736,5718448,4834276,2863360,624728,-47040,-1200],[0,-1978048,6847104,8335296,2311776,5852768,-4667972,-2546976,-1508312,-400288,3600],[0,-1753408,18173696,-8885888,-18267232,-9994016,-9031008,3881024,1301104,430656,86176],[0,-1509792,17668208,-48618992,-993712,12829552,12031756,9058720,-2125144,-544192,-89296,-5248],[0,-4684128,4586816,-58134464,65737720,-366640,-3544316,-6152928,-4953152,747712,119984,7680],[0,-13800384,-6903184,-32406400,84748800,-67862048,7860932,2579840,1688632,1330240,-156720,-10496],[0,-24096448,2346496,4176560,61780312,-71209216,53392088,-7085952,-2288824,-416288,-127168,13696],[0,-24967296,34199520,22004064,23504720,-47415536,38289404,-28268864,3488504,821120,74960,-1536],[0,-14993792,53272896,-10681152,-22276528,-18676304,19232252,-13679840,9352984,-1125312,-128848,-1792],[0,-4635840,36855456,-48588928,-11705760,30625472,1843892,-6019136,2943416,-1657376,190512,5888],[0,-430144,10965504,-36851232,24248304,29135232,-29498672,2534176,1696608,-249728,105376,-10752],[0,64064,247104,-8340288,19290656,361824,-25080792,15248768,-1532296,-302912,-2288,640],[0,0,-370656,933504,2308944,-3124704,-6739896,10768704,-4450096,434880,26448,256],[0,0,0,338624,-809952,396000,-1230504,3045120,-2391408,688512,-53776,-1536],[0,0,0,0,-98384,205920,-261888,428736,-457440,228288,-48000,3200]]
def nProductRow08 : Inner := [[0,1440,5136,6672,3128,608],[0,-13440,-55424,-96272,-83320,-32160,-5360],[0,-2976,155616,402816,470872,286048,83848,10752],[0,60064,468768,-32928,-784672,-882944,-412504,-80448,-6032],[0,-47264,-247728,-2874032,-2229296,-456464,504388,292224,31820,792],[0,119136,424960,-736272,5602520,5056032,2661180,416832,-98780,-3960],[0,1485344,1187472,-1151120,2957040,-6164608,-4648796,-2650032,-629260,11880],[0,2953568,-7320288,-9554288,-2483304,-5109856,6043712,3027168,1247256,252976],[0,2789184,-18841408,8239744,17104976,9954112,6732244,-4511296,-1608324,-369064,-35392],[0,1741504,-17654112,41299120,-4308096,-12624368,-10424124,-5154320,2248364,525560,58976,1216],[0,2191648,-6022592,42426352,-53096944,8712608,7415796,5120896,1897492,-710744,-86528,-2688],[0,5845728,5838688,23302240,-49990400,50462944,-11366168,-5106624,-1460528,-196832,118048,4416],[0,9959904,6248400,-2755152,-33854736,32349616,-32978292,7779104,2292484,228040,-38016,-6400],[0,9203040,-7438656,-21364944,-6890600,21227968,-11886588,13585152,-3331236,-495816,5184,4992],[0,4438368,-15355824,-6675408,27121488,427328,-8224884,2476144,-3057508,806712,35584,-3072],[0,947232,-8596896,10891056,17504952,-29006688,4776016,2961472,-218952,227824,-84288,640],[0,41184,-1283568,6479088,-1725768,-19086528,19176924,-3461728,-790220,12232,17088,2304],[0,0,178464,192192,-1579512,-3495888,10812012,-7319088,1255892,102216,-7840,-2112],[0,0,0,-199056,298584,-551232,2410452,-3216960,1550172,-235848,-5376,1664],[0,0,0,0,61776,-123552,273504,-491040,411120,-151872,22560,-960]]
def nProductRow09 : Inner := [[0,480,1232,688,152],[0,-5760,-20864,-27376,-12664,-2432],[0,25920,106080,178736,145464,52192,8040],[0,50144,-145024,-477840,-550160,-297504,-72872,-7168],[0,-33920,-824208,-415408,436208,658272,287508,40720,1508],[0,55776,-168576,3029792,2735480,1157904,-28884,-131920,-7540],[0,-152000,-696496,1154096,-4970144,-4439840,-2511532,-554096,22620],[0,-1600096,-1382272,1247744,-1889880,6097104,4062560,1919952,406376],[0,-2921376,6078496,8180928,2571664,2390864,-5974092,-2771472,-807596,-101152],[0,-2511040,13954400,-7207136,-12656128,-7370960,-2237676,4014512,1233540,192000,7840],[0,-1135296,11296192,-26251184,8311968,10349504,6078468,853440,-1739284,-300704,-18048,-128],[0,-251616,3658368,-20812528,30901328,-11883040,-7136520,-2193952,192480,427264,30624,384],[0,-943296,-4441168,-11658640,18448880,-24409792,10645596,3665488,249516,-212736,-45568,-768],[0,-2187680,-7189440,3268480,14232600,-7455312,11807124,-5782544,-963692,89280,38592,1280],[0,-1890240,-1583472,15097904,-2469504,-8338208,1132764,-2970768,1810324,69888,-26880,-1536],[0,-672672,2161280,6997760,-18406968,5507472,3602000,-101264,121672,-264768,10432,1536],[0,-73216,880880,-526768,-9202952,15150224,-4767780,-1176656,114204,85024,10752,-1280],[0,0,-50336,-171600,-1263768,6719504,-7398356,2141872,180060,-52416,-11616,768],[0,0,0,86944,-211640,1155616,-2600092,2041920,-536028,1952,10112,-384],[0,0,0,0,-29744,96096,-298496,424160,-257680,66368,-6240,128]]
def nProductRow10 : Inner := [[0,96,64,16],[0,-1920,-4992,-2768,-608],[0,10560,37024,45552,19984,3648],[0,-32640,-128064,-197280,-138320,-42496,-5360],[0,-97376,72080,377680,410256,185152,33628,1792],[0,-22368,863872,656672,13768,-255616,-114540,-8960],[0,-79872,313744,-2369088,-2312608,-1269504,-241004,26880],[0,139712,685504,-578256,3888264,3238640,1710984,382400],[0,1271424,1131136,-742496,114960,-4993536,-2928884,-1041568,-158304],[0,1973760,-3989728,-5252032,-1760336,573616,4460620,1727680,345040,21312],[0,1391360,-7336320,5617984,7360128,3228064,-1053372,-2553216,-575808,-51232,-768],[0,361920,-4623552,11824384,-8118192,-6061376,-1473536,1058272,850608,89760,2304],[0,-486048,-1406256,6428944,-11335248,9098112,3460564,-127296,-554816,-136896,-4608],[0,-564256,2696128,4704928,-3694616,6006752,-6146516,-999040,313120,124352,7680],[0,-78144,4336464,-3046464,-5165408,659264,-1257220,2371968,16640,-94592,-9216],[0,109824,1657920,-7278480,4086888,2846384,-231832,-282624,-434464,47616,9216],[0,32032,41184,-2746128,7427376,-4077248,-1012284,304096,191392,16576,-7680],[0,0,32032,-359216,2558336,-4627216,2247412,143296,-136432,-25344,4608],[0,0,0,-48048,331760,-1251360,1624876,-708608,37440,25504,-2304],[0,0,0,0,16016,-96096,250624,-253088,105584,-17056,768]]
def nProductRow11 : Inner := [[],[0,-384,-256,-64],[0,3264,7904,4256,912],[0,-11904,-37760,-39264,-15248,-2432],[0,29664,105616,136784,75568,17616,1340],[0,102048,-640,-183104,-180184,-63760,-6700],[0,40576,-613424,-581568,-257856,-10528,20100],[0,68800,-148608,1502704,1500392,874848,207736],[0,-102336,-428096,-151488,-2601392,-1914896,-817780,-146080],[0,-742400,-655008,388384,1061072,3120976,1501932,373184,31632],[0,-897152,2091328,2485728,339424,-1758368,-2342604,-665472,-79936,-1952],[0,-457536,2579328,-3504192,-2963824,-86432,1561488,1022944,144912,5856],[0,-3936,1153360,-3148784,4806352,1865456,-618700,-813504,-226560,-11712],[0,415200,486208,-1281344,1613064,-4017712,-476628,540800,219552,19520],[0,465984,-1305072,-1604288,688832,167456,1860876,-137728,-179200,-23424],[0,179712,-1616000,1897904,1312072,-457056,-553608,-395712,105504,23424],[0,17472,-459680,2153312,-2142288,-467888,408324,234336,1536,-19520],[0,0,-55328,559520,-1739776,1460208,8212,-188736,-26160,11712],[0,0,0,46592,-335088,767904,-565188,77952,34112,-5856],[0,0,0,0,-13104,78624,-143744,98016,-25392,1952]]
def nProductRow12 : Inner := [[],[],[0,576,384,96],[0,-3072,-6080,-3040,-608],[0,8928,23120,18256,5560,608],[0,-19584,-57600,-55664,-21720,-3040],[0,-66784,-30880,30336,32744,9120],[0,-18848,319200,361376,228992,58048],[0,-35040,-31152,-804944,-749928,-383328,-79264],[0,57728,214240,447776,1347784,808288,247808,27648],[0,314112,259584,-348880,-1078312,-1346432,-476608,-74432,-2720],[0,252096,-865600,-713600,481616,1189536,765664,140352,8160],[0,75808,-469328,1499280,479432,-688288,-716160,-225408,-16320],[0,-34304,-223488,140848,-1556008,29600,536512,232960,27200],[0,-186720,-152288,398464,378808,844512,-236352,-202240,-32640],[0,-155168,494368,275136,-391232,-416960,-184320,133248,32640],[0,-32032,330928,-661136,-75288,310688,161056,-25984,-27200],[0,0,55328,-360672,570168,-74528,-149952,-9216,16320],[0,0,0,-39312,198536,-267520,78592,25280,-8160],[0,0,0,0,10192,-43680,53024,-22208,2720]]
def nProductRow13 : Inner := [[],[],[],[0,-384,-256,-64],[0,1632,2256,944,152],[0,-4224,-7552,-4080,-760],[0,8640,17696,10928,2280],[0,28576,29184,18512,5072],[0,-1344,-132048,-159632,-98248,-23360],[0,13824,79968,337552,257352,98176,14208],[0,-23936,-117056,-325984,-468216,-207904,-41856,-2240],[0,-93632,-37632,278592,502448,352544,82944,6720],[0,-28832,248112,-848,-380472,-380864,-137472,-13440],[0,-8320,-24512,-320176,145176,317120,152192,22400],[0,14016,93472,133584,190904,-183552,-140032,-26880],[0,54944,-3072,-155728,-149776,-19840,100992,26880],[0,20608,-108336,23856,134504,56064,-35072,-22400],[0,0,-32032,122384,-57704,-67136,6144,13440],[0,0,0,21728,-69032,43296,9344,-6720],[0,0,0,0,-5488,15456,-11392,2240]]
def nProductRow14 : Inner := [[],[],[],[],[0,96,64,16],[0,-384,-320,-80],[0,960,896,240],[0,-1920,-1920,-544],[0,-8544,-14016,-10544,-2880],[0,5440,42528,43152,21072,3968],[0,-6976,-46464,-90000,-51520,-13600,-1088],[0,9280,57472,111552,94224,28896,3264],[0,16608,-26304,-108880,-116736,-49856,-6528],[0,-4800,-24960,64592,108704,59712,10880],[0,5760,15616,7888,-76160,-58240,-13056],[0,-7104,-25600,-20640,19104,45440,13056],[0,-7392,11840,30064,4416,-21312,-10880],[0,0,11168,-18320,-14576,7488,6528],[0,0,0,-7472,12480,672,-3264],[0,0,0,0,1872,-3168,1088]]
def nProductRow15 : Inner := [[],[],[],[],[],[],[],[],[],[0,1856,2784,1856,464],[0,-2496,-7680,-6080,-2240,-288],[0,3136,10752,12672,5328,864],[0,-3776,-13824,-18048,-9728,-1728],[0,448,10944,19456,12832,2880],[0,192,-3840,-16128,-13312,-3456],[0,-832,768,8064,11168,3456],[0,1472,2304,-2688,-6400,-2880],[0,0,-2208,-576,2832,1728],[0,0,0,1472,-576,-864],[0,0,0,0,-368,288]]
def nProductRow16 : Inner := [[],[],[],[],[],[],[],[],[],[],[0,-128,-192,-128,-32],[0,256,576,384,96],[0,-384,-960,-768,-192],[0,512,1344,1152,320],[0,-384,-1344,-1280,-384],[0,256,960,1152,384],[0,-128,-576,-768,-320],[0,0,192,384,192],[0,0,0,-128,-96],[0,0,0,0,32]]
def nProduct : Sheet := [nProductRow00,nProductRow01,nProductRow02,nProductRow03,nProductRow04,nProductRow05,nProductRow06,nProductRow07,nProductRow08,nProductRow09,nProductRow10,nProductRow11,nProductRow12,nProductRow13,nProductRow14,nProductRow15,nProductRow16]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem nProductCalc : threeOps.times bRows nDifference=nProduct := by decide
theorem nProductVal (y b t : ℝ) : val3 y b t nProduct=B y b*(n2 (y+t) b t*(sh y b)^2-n2 y b t*(sh (y+t) b*sh (y+2*t) b)) := by
  rw [←nProductCalc]
  rw [(three_laws y b t).mul,bval,nDifferenceVal]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def row00 : Inner := [[0,0,896,2968,5328,6508,5920,4044,1944,624,96],[-224,-1312,8560,28240,46144,50268,41792,26684,12312,3952,608],[-3360,-17360,35296,116808,168704,155924,115920,68476,30520,10192,1568],[-23520,-104864,88144,275288,333440,231216,151456,83640,38608,14976,2176],[-101920,-380016,195440,409552,383632,115664,83616,49680,32480,16512,1536],[-305760,-908544,544240,382200,296080,-142160,28176,21144,31216,15584,-832],[-672672,-1466192,1492816,25536,330240,-357568,94320,4304,33184,8704,-4352],[-1121120,-1505504,3035344,-1023544,747808,-618480,191968,-47000,36048,-3104,-6464],[-1441440,-642928,4193904,-2967456,1697392,-1136632,312320,-86648,55632,-15776,-5184],[-1441440,768768,3649360,-4854696,3224144,-1871608,573808,-87152,69280,-29888,-1152],[-1121120,1828112,1370512,-4875024,4645696,-2675704,903408,-116056,51280,-37472,3648],[-672672,1953952,-1044368,-2557128,4545248,-3218320,1151808,-162184,22576,-29728,6336],[-305760,1364272,-2066480,288368,2539184,-2861232,1235872,-175216,-6560,-12800,5376],[-101920,663936,-1674544,1663144,173104,-1529872,1000176,-167000,-33904,4896,2368],[-23520,224784,-840080,1424832,-935168,-176288,468624,-119728,-40544,16768,-512],[-3360,50656,-274832,678744,-797856,377264,13152,-28296,-30992,17568,-1984],[-224,6832,-56624,197576,-338048,292716,-122720,33036,-22056,11440,-1824],[0,416,-6528,33720,-80720,101372,-70576,31220,-13368,5456,-992],[0,0,-304,2888,-10048,17476,-17088,10428,-4808,1808,-352],[0,0,0,80,-480,1184,-1568,1264,-704,288,-64]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff00 : boundRow row00 (1/7) (1/100) ≤ (249:ℚ) := by
  norm_num [boundRow,row00,horner]
def row01 : Inner := [[0,1536,8288,20472,31776,35020,28208,15668,5760,1136,64],[-1120,14816,72560,153232,200752,191148,134864,63956,19200,1648,-448],[-12864,74224,277648,442792,417024,303476,161648,43492,-1568,-11952,-3648],[-62496,306816,628064,519464,33424,-113392,-144080,-116696,-59264,-39040,-8576],[-151424,1174640,952112,-186672,-1250800,-667664,-347488,-122640,-47232,-57216,-9984],[-96096,3661632,686304,-1447816,-2291616,-5376,-320,111240,-13312,-78112,-4992],[576576,8389680,-2029584,-2101104,-2340704,1605392,-28976,182736,-94336,-97792,8448],[2274272,13563264,-10104096,-188328,-2827984,2722512,-866960,298264,-184768,-67616,25216],[4612608,14801072,-22822096,7697728,-5488688,4050920,-1386400,730168,-300800,-1824,29568],[6301152,9335040,-31721536,22464376,-11757696,6812856,-1731008,821616,-522368,84416,17664],[6214208,153296,-27420976,35263712,-22137440,10622360,-2793776,521976,-556864,186144,-3456],[4516512,-6451328,-11860448,33220936,-30709104,15130928,-4004752,403080,-325440,212064,-24192],[2411136,-7376304,2743184,16578608,-27734480,18026288,-5031776,312816,-60544,136960,-29440],[923104,-4711744,7916576,-160536,-13795168,14912224,-5567488,243384,194816,31264,-18560],[240576,-1935600,5769552,-6418192,-841632,6810576,-4266704,369424,340608,-62848,-3840],[38304,-508800,2363808,-4668600,3543952,348656,-1592048,296584,276928,-103008,7040],[2816,-78192,574896,-1718328,2355152,-1372116,163888,-16460,157056,-79056,9792],[0,-5344,75728,-346472,712528,-730948,387632,-144516,84096,-39216,6336],[0,0,3936,-33800,104544,-158188,132032,-71100,33632,-13552,2496],[0,0,0,-1040,5664,-12544,14816,-10832,5824,-2400,512]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff01 : boundRow row01 (1/7) (1/100) ≤ (754:ℚ) := by
  norm_num [boundRow,row01,horner]
def row02 : Inner := [[768,7824,29888,62576,87136,85204,55840,24024,6000,688,32],[7776,63648,194512,316088,348640,266188,112960,16448,-11616,-5232,-288],[44928,220912,420400,297392,60704,-164532,-308512,-223008,-108128,-20080,1120],[209856,391232,-19792,-1234456,-1410640,-1155976,-778560,-308688,-125600,4256,10560],[780000,-24208,-1999216,-3639872,-1128160,-176880,173760,176432,-55200,57856,20736],[2085408,-3067584,-5143168,-3399560,4018416,1799352,947904,6880,-267264,93856,18880],[3706560,-12874576,-6469472,621248,9630912,-1210400,-44832,-885712,-348768,209408,4864],[3734016,-31839808,2368528,4398552,11080976,-7524744,1329120,-1020992,80576,308384,-29760],[123552,-52342576,32339824,-465056,12409824,-10637512,5112320,-1960864,440448,207072,-62400],[-6246240,-57547776,77782848,-27265912,18940336,-13305104,5806784,-3829024,1095808,23232,-54912],[-11202048,-39090480,105175840,-76175008,36428608,-18678600,5173920,-3416272,1982624,-262240,-21312],[-11389248,-9928256,85957840,-111489208,66826160,-25931352,5958624,-1646304,1789120,-552352,25920],[-7698912,9318608,36016496,-94927552,87396704,-36846064,6492224,-357808,838944,-513664,62464],[-3542304,12128192,-3244096,-41389784,70293584,-43178424,8380480,1000352,-98944,-251808,54336],[-1074240,6828432,-13786336,607552,28817856,-31882560,10253216,1212304,-953760,22656,23552],[-194688,2212928,-8341904,11248328,-97872,-11239448,7098016,222912,-1143872,230112,-4800],[-16032,399968,-2544176,6192432,-5893312,692436,1662176,-21944,-701808,248048,-20832],[0,31328,-394832,1561888,-2639568,2004548,-645888,274016,-312480,139952,-18016],[0,0,-23312,178416,-480480,613212,-422400,209968,-117312,50256,-8224],[0,0,0,6192,-30240,59264,-61728,41520,-22688,9600,-1920]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff02 : boundRow row02 (1/7) (1/100) ≤ (4129:ℚ) := by
  norm_num [boundRow,row02,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def row03 : Inner := [[2400,18832,60528,114448,142224,113268,58304,18200,3072,240],[17248,103776,230976,300888,226544,13932,-95936,-81248,-27072,-2992,-128],[44928,128432,-144928,-589008,-971776,-1154420,-723264,-278912,-24608,12560,640],[-9280,-433792,-2010576,-2155768,-1608768,-979576,53696,223376,237664,66208,-1920],[-559264,-1889808,-3396496,1473440,2726464,2213456,1600800,353392,311808,32128,-18944],[-2693856,-2730688,390848,11867864,3709440,458008,-997952,-1069408,290560,-34016,-27648],[-7771456,2787056,10240128,17323616,-11005088,-3860112,-2929472,-253456,1086272,-94208,-18176],[-14879744,25511552,17875088,10276344,-28402912,6661480,-984864,1934656,1129600,-419424,1280],[-18612000,70426576,1229616,-616512,-32903072,23233176,-7374816,2210720,92736,-569632,56832],[-13182048,116537344,-64445472,5087336,-32959648,27241584,-16780224,6033120,-591424,-315712,83712],[-568832,124524048,-158507808,57851840,-38295776,27607592,-14718528,10343344,-2526144,-16224,50688],[9779904,82400384,-202236592,151007592,-63721248,28762264,-9721248,7537632,-4223360,563040,7680],[11488928,25137488,-149723760,201481568,-114692032,32299024,-5636512,2901776,-3054976,947712,-56832],[7155680,-7578432,-54695680,149244104,-139550848,48468136,-1140672,-1234208,-1099392,658400,-83968],[2682816,-11536048,4399424,51970208,-95837536,56643376,-4505024,-5099312,776512,219776,-49408],[573824,-5295232,14207472,-4293976,-28970272,35266552,-9149792,-4422848,2212096,-184864,-11520],[54208,-1192096,6287456,-11126736,3454864,7859348,-5250912,-1601080,1922368,-410448,18944],[0,-110432,1211424,-3986784,5067824,-2073756,-97152,-631552,898944,-305680,28032],[0,0,83328,-557552,1267936,-1299796,714880,-402672,298848,-121904,16256],[0,0,0,-22288,96096,-163712,149600,-97520,58272,-24960,4480]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff03 : boundRow row03 (1/7) (1/100) ≤ (6686:ℚ) := by
  norm_num [boundRow,row03,horner]
def row04 : Inner := [[4320,28592,83312,140688,141808,89860,34944,7692,792],[19680,76960,117280,28584,-232256,-332748,-228032,-80492,-13080,-960],[5888,-214544,-711232,-1306112,-1691008,-983996,-242032,90988,61368,6048,192],[-128320,-1035840,-979216,-340152,326848,1894056,1523616,815696,148192,-19808,-832],[-238880,-826864,4341616,5252136,3710912,3003148,217344,24892,-311720,-124496,2272],[679296,2532224,12871056,-554104,-5203376,-4300764,-3340432,208060,-315336,-56912,23008],[5149408,6936480,10983232,-27049944,-8044800,-1366132,2467616,3367508,-442168,-11408,19680],[16038176,1457760,-7108992,-46102240,24723552,4799248,5456544,980816,-2151520,84192,9664],[31162560,-33239840,-26150816,-37102376,59780016,-21141804,3001280,-2304284,-1735256,624624,-6816],[39679200,-103230208,-7202976,-14968032,64500608,-49026668,19549952,-2795772,-295864,611184,-69024],[31618752,-168941648,87263824,-12327768,56325664,-46525660,32905488,-11750084,568856,262640,-60192],[12071936,-170048000,212921456,-77337352,46217344,-37413464,22689504,-16732464,4139744,-44640,-24000],[-3322912,-103030128,249106160,-191131624,63806208,-22594748,11259904,-9632172,5504840,-825456,6816],[-6912320,-29238400,159582928,-228329624,120388400,-14228484,-2209936,-2801132,2993000,-961648,69024],[-3868320,4811456,45386208,-140204936,135723488,-34048668,-12605312,4699996,710296,-462128,60576],[-1056224,6993120,-6679520,-33776336,74778688,-42754496,-5015456,9696528,-1750112,-66784,22336],[-119392,2243280,-8974896,7371736,13104288,-20256040,2794816,6455936,-2912864,325328,-2272],[0,259168,-2394080,6102344,-4518592,-1178472,901728,2243480,-1811664,408336,-23008],[0,0,-199472,1135160,-2076288,1574056,-745920,745128,-616752,204848,-20256],[0,0,0,53872,-200928,291808,-239360,170880,-115968,47040,-7168]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff04 : boundRow row04 (1/7) (1/100) ≤ (8324:ℚ) := by
  norm_num [boundRow,row04,horner]
def row05 : Inner := [[5280,31728,82032,111312,90432,44260,12048,1508],[9056,11296,-86784,-368472,-502416,-370028,-151824,-32276,-3168],[-55936,-313680,-820288,-1281920,-538176,221732,396976,172244,24768,1440],[-172992,3840,609840,1547144,3743440,2792984,1184112,65664,-88800,-7072,-128],[-37728,2705424,3014864,1834024,2020720,-2145316,-1927600,-1343820,-324032,20784,576],[354048,5155520,-6854672,-9793912,-5815888,-5386684,581520,-46156,326208,155504,-1600],[-570048,1379104,-28246352,-1695128,8640672,7698860,6639680,-1026916,48288,18864,-19904],[-6689952,-7384832,-33330224,46425136,10966368,2300304,-3831200,-5929328,495552,52192,-2688],[-21807264,-6195968,-9155040,80404376,-45332768,-2521516,-5750448,-1034980,2821408,-96848,-6720],[-41732256,29870016,22510096,68022080,-90700208,42547220,-4631760,1369852,1374304,-651408,9792],[-51172864,105284848,12616384,33180056,-85578624,69725444,-32423184,2634692,449664,-320912,54720],[-39510784,167647488,-80597168,11267992,-63067696,52285016,-40580944,15938464,-620384,-161568,13824],[-16739616,154160208,-194985776,61928088,-27121968,32419508,-21572944,16849500,-4825600,127504,11712],[-1102272,80716992,-203523440,157905320,-27108176,-1332932,-7438416,7401436,-4316800,797648,-14784],[2532672,18032192,-106254928,166398488,-76161600,-16732572,13653088,1154068,-1724640,532112,-49728],[1174368,-3148544,-19286352,78518400,-80689184,7529728,23001472,-7720080,-40064,182304,-19072],[174720,-2634320,5957840,8965848,-31696224,16864568,10301984,-10296848,2158240,-51440,-5568],[0,-422240,3102320,-5140888,-693792,4521816,1781280,-5129848,2275392,-301744,6592],[0,0,334880,-1554072,2098272,-1040952,876096,-1456968,962304,-231504,14912],[0,0,0,-91728,288288,-353408,291456,-265248,188160,-65856,8064]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff05 : boundRow row05 (1/7) (1/100) ≤ (8699:ℚ) := by
  norm_num [boundRow,row05,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def row06 : Inner := [[4896,25840,52784,58608,37056,12188,1792],[-2912,-58400,-265344,-429912,-378240,-189228,-49984,-6032],[-49216,-252432,-511648,120160,732544,711700,307840,58216,4752],[60224,380032,1268016,3491528,2449360,634360,-339584,-229352,-26544,-960],[517664,396032,-146544,83312,-5096896,-4323532,-2297376,-371880,83664,4528,32],[765120,-4915712,-5619536,-2397760,-4559952,2949156,2091328,1571816,435408,-13040,-160],[322816,-12177664,8600112,15112544,8158560,7947804,-2334208,-526056,-372592,-137264,480],[827968,-10156928,43152992,3231776,-11452576,-10808544,-9524800,1671152,310496,55968,12480],[6479808,1762544,54432032,-62296144,-8022112,-810612,5201440,6735432,-604336,-95760,-8416],[20765088,7684928,27503472,-98186056,64509408,-2416732,2376672,-303344,-2504576,133104,10912],[38201152,-16971792,-11599184,-78980864,97510336,-57515100,5693856,594024,-264304,432208,-13984],[43631168,-74539136,-17816784,-36805768,77114576,-65444296,36665248,-2785032,-692016,-6144,-22784],[30548384,-115065696,46669008,4240272,45439264,-38381188,31257152,-15131704,916080,152976,8288],[11753984,-93547008,121086416,-20627568,-7895600,-16339876,13055968,-10060760,3749200,-201360,-12896],[1377024,-39324384,109620816,-82727456,-14905984,24420148,1510752,-3717784,1790320,-456336,18080],[-558272,-5343360,42246336,-75941456,24595104,32448112,-19231520,652192,691648,-116064,16576],[-160160,1592448,2346960,-23586464,26790336,7079592,-20649664,7489944,-392336,-61744,96],[0,480480,-2491632,991056,5352864,-1436664,-7807296,6517616,-1591968,81296,2144],[0,0,-400400,1413984,-1196448,569976,-1795584,2279088,-1030176,161392,-4576],[0,0,0,112112,-288288,314688,-340032,381024,-240576,67200,-6272]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff06 : boundRow row06 (1/7) (1/100) ≤ (7180:ℚ) := by
  norm_num [boundRow,row06,horner]
def row07 : Inner := [[3360,13616,23312,20048,7888,1340],[-11616,-94688,-212352,-244760,-156112,-50092,-7168],[-29632,-90000,317952,761632,740256,364404,86624,9048],[64320,452352,1774704,954984,-380224,-807624,-378144,-57912,-3168],[-70208,-286400,-527296,-5229584,-4383792,-1887340,-12128,195560,15744,240],[-1018560,-780992,417664,-2244736,5718448,4834276,2863360,624728,-47040,-1200],[-1978048,6847104,8335296,2311776,5852768,-4667972,-2546976,-1508312,-400288,3600],[-1753408,18173696,-8885888,-18267232,-9994016,-9031008,3881024,1301104,430656,86176],[-1509792,17668208,-48618992,-993712,12829552,12031756,9058720,-2125144,-544192,-89296,-5248],[-4684128,4586816,-58134464,65737720,-366640,-3544316,-6152928,-4953152,747712,119984,7680],[-13800384,-6903184,-32406400,84748800,-67862048,7860932,2579840,1688632,1330240,-156720,-10496],[-24096448,2346496,4176560,61780312,-71209216,53392088,-7085952,-2288824,-416288,-127168,13696],[-24967296,34199520,22004064,23504720,-47415536,38289404,-28268864,3488504,821120,74960,-1536],[-14993792,53272896,-10681152,-22276528,-18676304,19232252,-13679840,9352984,-1125312,-128848,-1792],[-4635840,36855456,-48588928,-11705760,30625472,1843892,-6019136,2943416,-1657376,190512,5888],[-430144,10965504,-36851232,24248304,29135232,-29498672,2534176,1696608,-249728,105376,-10752],[64064,247104,-8340288,19290656,361824,-25080792,15248768,-1532296,-302912,-2288,640],[0,-370656,933504,2308944,-3124704,-6739896,10768704,-4450096,434880,26448,256],[0,0,338624,-809952,396000,-1230504,3045120,-2391408,688512,-53776,-1536],[0,0,0,-98384,205920,-261888,428736,-457440,228288,-48000,3200]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff07 : boundRow row07 (1/7) (1/100) ≤ (6234:ℚ) := by
  norm_num [boundRow,row07,horner]
def row08 : Inner := [[1440,5136,6672,3128,608],[-13440,-55424,-96272,-83320,-32160,-5360],[-2976,155616,402816,470872,286048,83848,10752],[60064,468768,-32928,-784672,-882944,-412504,-80448,-6032],[-47264,-247728,-2874032,-2229296,-456464,504388,292224,31820,792],[119136,424960,-736272,5602520,5056032,2661180,416832,-98780,-3960],[1485344,1187472,-1151120,2957040,-6164608,-4648796,-2650032,-629260,11880],[2953568,-7320288,-9554288,-2483304,-5109856,6043712,3027168,1247256,252976],[2789184,-18841408,8239744,17104976,9954112,6732244,-4511296,-1608324,-369064,-35392],[1741504,-17654112,41299120,-4308096,-12624368,-10424124,-5154320,2248364,525560,58976,1216],[2191648,-6022592,42426352,-53096944,8712608,7415796,5120896,1897492,-710744,-86528,-2688],[5845728,5838688,23302240,-49990400,50462944,-11366168,-5106624,-1460528,-196832,118048,4416],[9959904,6248400,-2755152,-33854736,32349616,-32978292,7779104,2292484,228040,-38016,-6400],[9203040,-7438656,-21364944,-6890600,21227968,-11886588,13585152,-3331236,-495816,5184,4992],[4438368,-15355824,-6675408,27121488,427328,-8224884,2476144,-3057508,806712,35584,-3072],[947232,-8596896,10891056,17504952,-29006688,4776016,2961472,-218952,227824,-84288,640],[41184,-1283568,6479088,-1725768,-19086528,19176924,-3461728,-790220,12232,17088,2304],[0,178464,192192,-1579512,-3495888,10812012,-7319088,1255892,102216,-7840,-2112],[0,0,-199056,298584,-551232,2410452,-3216960,1550172,-235848,-5376,1664],[0,0,0,61776,-123552,273504,-491040,411120,-151872,22560,-960]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff08 : boundRow row08 (1/7) (1/100) ≤ (3820:ℚ) := by
  norm_num [boundRow,row08,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def row09 : Inner := [[480,1232,688,152],[-5760,-20864,-27376,-12664,-2432],[25920,106080,178736,145464,52192,8040],[50144,-145024,-477840,-550160,-297504,-72872,-7168],[-33920,-824208,-415408,436208,658272,287508,40720,1508],[55776,-168576,3029792,2735480,1157904,-28884,-131920,-7540],[-152000,-696496,1154096,-4970144,-4439840,-2511532,-554096,22620],[-1600096,-1382272,1247744,-1889880,6097104,4062560,1919952,406376],[-2921376,6078496,8180928,2571664,2390864,-5974092,-2771472,-807596,-101152],[-2511040,13954400,-7207136,-12656128,-7370960,-2237676,4014512,1233540,192000,7840],[-1135296,11296192,-26251184,8311968,10349504,6078468,853440,-1739284,-300704,-18048,-128],[-251616,3658368,-20812528,30901328,-11883040,-7136520,-2193952,192480,427264,30624,384],[-943296,-4441168,-11658640,18448880,-24409792,10645596,3665488,249516,-212736,-45568,-768],[-2187680,-7189440,3268480,14232600,-7455312,11807124,-5782544,-963692,89280,38592,1280],[-1890240,-1583472,15097904,-2469504,-8338208,1132764,-2970768,1810324,69888,-26880,-1536],[-672672,2161280,6997760,-18406968,5507472,3602000,-101264,121672,-264768,10432,1536],[-73216,880880,-526768,-9202952,15150224,-4767780,-1176656,114204,85024,10752,-1280],[0,-50336,-171600,-1263768,6719504,-7398356,2141872,180060,-52416,-11616,768],[0,0,86944,-211640,1155616,-2600092,2041920,-536028,1952,10112,-384],[0,0,0,-29744,96096,-298496,424160,-257680,66368,-6240,128]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff09 : boundRow row09 (1/7) (1/100) ≤ (2072:ℚ) := by
  norm_num [boundRow,row09,horner]
def row10 : Inner := [[96,64,16],[-1920,-4992,-2768,-608],[10560,37024,45552,19984,3648],[-32640,-128064,-197280,-138320,-42496,-5360],[-97376,72080,377680,410256,185152,33628,1792],[-22368,863872,656672,13768,-255616,-114540,-8960],[-79872,313744,-2369088,-2312608,-1269504,-241004,26880],[139712,685504,-578256,3888264,3238640,1710984,382400],[1271424,1131136,-742496,114960,-4993536,-2928884,-1041568,-158304],[1973760,-3989728,-5252032,-1760336,573616,4460620,1727680,345040,21312],[1391360,-7336320,5617984,7360128,3228064,-1053372,-2553216,-575808,-51232,-768],[361920,-4623552,11824384,-8118192,-6061376,-1473536,1058272,850608,89760,2304],[-486048,-1406256,6428944,-11335248,9098112,3460564,-127296,-554816,-136896,-4608],[-564256,2696128,4704928,-3694616,6006752,-6146516,-999040,313120,124352,7680],[-78144,4336464,-3046464,-5165408,659264,-1257220,2371968,16640,-94592,-9216],[109824,1657920,-7278480,4086888,2846384,-231832,-282624,-434464,47616,9216],[32032,41184,-2746128,7427376,-4077248,-1012284,304096,191392,16576,-7680],[0,32032,-359216,2558336,-4627216,2247412,143296,-136432,-25344,4608],[0,0,-48048,331760,-1251360,1624876,-708608,37440,25504,-2304],[0,0,0,16016,-96096,250624,-253088,105584,-17056,768]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff10 : boundRow row10 (1/7) (1/100) ≤ (745:ℚ) := by
  norm_num [boundRow,row10,horner]
def row11 : Inner := [[],[-384,-256,-64],[3264,7904,4256,912],[-11904,-37760,-39264,-15248,-2432],[29664,105616,136784,75568,17616,1340],[102048,-640,-183104,-180184,-63760,-6700],[40576,-613424,-581568,-257856,-10528,20100],[68800,-148608,1502704,1500392,874848,207736],[-102336,-428096,-151488,-2601392,-1914896,-817780,-146080],[-742400,-655008,388384,1061072,3120976,1501932,373184,31632],[-897152,2091328,2485728,339424,-1758368,-2342604,-665472,-79936,-1952],[-457536,2579328,-3504192,-2963824,-86432,1561488,1022944,144912,5856],[-3936,1153360,-3148784,4806352,1865456,-618700,-813504,-226560,-11712],[415200,486208,-1281344,1613064,-4017712,-476628,540800,219552,19520],[465984,-1305072,-1604288,688832,167456,1860876,-137728,-179200,-23424],[179712,-1616000,1897904,1312072,-457056,-553608,-395712,105504,23424],[17472,-459680,2153312,-2142288,-467888,408324,234336,1536,-19520],[0,-55328,559520,-1739776,1460208,8212,-188736,-26160,11712],[0,0,46592,-335088,767904,-565188,77952,34112,-5856],[0,0,0,-13104,78624,-143744,98016,-25392,1952]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff11 : boundRow row11 (1/7) (1/100) ≤ (179:ℚ) := by
  norm_num [boundRow,row11,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def row12 : Inner := [[],[],[576,384,96],[-3072,-6080,-3040,-608],[8928,23120,18256,5560,608],[-19584,-57600,-55664,-21720,-3040],[-66784,-30880,30336,32744,9120],[-18848,319200,361376,228992,58048],[-35040,-31152,-804944,-749928,-383328,-79264],[57728,214240,447776,1347784,808288,247808,27648],[314112,259584,-348880,-1078312,-1346432,-476608,-74432,-2720],[252096,-865600,-713600,481616,1189536,765664,140352,8160],[75808,-469328,1499280,479432,-688288,-716160,-225408,-16320],[-34304,-223488,140848,-1556008,29600,536512,232960,27200],[-186720,-152288,398464,378808,844512,-236352,-202240,-32640],[-155168,494368,275136,-391232,-416960,-184320,133248,32640],[-32032,330928,-661136,-75288,310688,161056,-25984,-27200],[0,55328,-360672,570168,-74528,-149952,-9216,16320],[0,0,-39312,198536,-267520,78592,25280,-8160],[0,0,0,10192,-43680,53024,-22208,2720]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff12 : boundRow row12 (1/7) (1/100) ≤ (27:ℚ) := by
  norm_num [boundRow,row12,horner]
def row13 : Inner := [[],[],[],[-384,-256,-64],[1632,2256,944,152],[-4224,-7552,-4080,-760],[8640,17696,10928,2280],[28576,29184,18512,5072],[-1344,-132048,-159632,-98248,-23360],[13824,79968,337552,257352,98176,14208],[-23936,-117056,-325984,-468216,-207904,-41856,-2240],[-93632,-37632,278592,502448,352544,82944,6720],[-28832,248112,-848,-380472,-380864,-137472,-13440],[-8320,-24512,-320176,145176,317120,152192,22400],[14016,93472,133584,190904,-183552,-140032,-26880],[54944,-3072,-155728,-149776,-19840,100992,26880],[20608,-108336,23856,134504,56064,-35072,-22400],[0,-32032,122384,-57704,-67136,6144,13440],[0,0,21728,-69032,43296,9344,-6720],[0,0,0,-5488,15456,-11392,2240]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff13 : boundRow row13 (1/7) (1/100) ≤ (3:ℚ) := by
  norm_num [boundRow,row13,horner]
def row14 : Inner := [[],[],[],[],[96,64,16],[-384,-320,-80],[960,896,240],[-1920,-1920,-544],[-8544,-14016,-10544,-2880],[5440,42528,43152,21072,3968],[-6976,-46464,-90000,-51520,-13600,-1088],[9280,57472,111552,94224,28896,3264],[16608,-26304,-108880,-116736,-49856,-6528],[-4800,-24960,64592,108704,59712,10880],[5760,15616,7888,-76160,-58240,-13056],[-7104,-25600,-20640,19104,45440,13056],[-7392,11840,30064,4416,-21312,-10880],[0,11168,-18320,-14576,7488,6528],[0,0,-7472,12480,672,-3264],[0,0,0,1872,-3168,1088]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff14 : boundRow row14 (1/7) (1/100) ≤ (1:ℚ) := by
  norm_num [boundRow,row14,horner]
def row15 : Inner := [[],[],[],[],[],[],[],[],[],[1856,2784,1856,464],[-2496,-7680,-6080,-2240,-288],[3136,10752,12672,5328,864],[-3776,-13824,-18048,-9728,-1728],[448,10944,19456,12832,2880],[192,-3840,-16128,-13312,-3456],[-832,768,8064,11168,3456],[1472,2304,-2688,-6400,-2880],[0,-2208,-576,2832,1728],[0,0,1472,-576,-864],[0,0,0,-368,288]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff15 : boundRow row15 (1/7) (1/100) ≤ (1/3:ℚ) := by
  norm_num [boundRow,row15,horner]
def row16 : Inner := [[],[],[],[],[],[],[],[],[],[-128,-192,-128,-32],[256,576,384,96],[-384,-960,-768,-192],[512,1344,1152,320],[-384,-1344,-1280,-384],[256,960,1152,384],[-128,-576,-768,-320],[0,192,384,192],[0,0,-128,-96],[0,0,0,32]]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem coeff16 : boundRow row16 (1/7) (1/100) ≤ (1/3:ℚ) := by
  norm_num [boundRow,row16,horner]
end GPQuarticCert
end

section
namespace GPQuarticCert
def mass (x b t : ℝ) := (shape x b)^2*(shape (x+t) b)^2*shape (x+2*t) b*shape 0 b*shape t b*(1+b)
theorem mass_lower (y b t : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7) (ht : 0 ≤ t) :
    16*(low y)^5 ≤ mass (y-1) b t := by
  have L : 0 ≤ low y := by unfold low;positivity
  have h0 := shape_lower y b hy hb hb'
  have h1 := shape_shifted y t b hy ht hb hb'
  have h2 := shape_shifted y (2*t) b hy (by positivity) hb hb'
  have st := shape_base t b ht hb (by linarith)
  have sz : (4:ℝ)=shape 0 b := by simp [shape];norm_num
  have P0 := L.trans h0
  have P1 := L.trans h1
  have P2 := L.trans h2
  have PT : 0 ≤ shape t b := by linarith
  have PS : 0 ≤ shape 0 b := by linarith
  have PB : 0 ≤ 1+b := by linarith
  calc
    _ = (low y)^2*(low y)^2*low y*4*4*1 := by ring
    _ ≤ _ := by
      unfold mass
      gcongr <;> (first | assumption | exact sz.le | positivity | linarith)
theorem center_error (b t : ℝ) (hb : 0≤b) (b3 : b≤1/3) (ht : 0≤t) (th : t≤1/100) :
    |(6+4*(1-b)*t+(1-b+b^2)*t^2)/shape t b-3/2| ≤ 2*t := by
  let k1 := 1-b
  let k2 := 1-b+b^2
  let k3 := (1-b)*(1+b^2)
  have k10 : 0≤k1 := by dsimp [k1];linarith
  have k1m : k1≤1 := by dsimp [k1];linarith
  have k20 : 0≤k2 := by dsimp [k2];nlinarith only [k10,sq_nonneg b]
  have k2m : k2≤1 := by dsimp [k2];nlinarith only [mul_nonneg hb k10]
  have k30 : 0≤k3 := by dsimp [k3];exact mul_nonneg k10 (by positivity)
  have k3m : k3≤1 := by dsimp [k3];change 0≤1-b+b^2 at k20;nlinarith only [mul_nonneg hb k20]
  have H := shape_base t b ht hb b3
  have S : 0<shape t b := by linarith
  have s0 := sq_nonneg t
  have t2 : t^2≤t/100 := by nlinarith only [mul_le_mul_of_nonneg_right th ht]
  have t3 : t^3≤t/100 := by
    have X := mul_le_mul_of_nonneg_right (show t≤1 by linarith) s0
    nlinarith only [X,t2]
  let V := 6+4*k1*t+k2*t^2
  have residual : 3/2*shape t b-V = 5*k1*t+5*k2*t^2+(3/2)*k3*t^3 := by dsimp [V,k1,k2,k3,shape];ring
  have lo : 0≤3/2*shape t b-V := by rw [residual];positivity
  have hi : 3/2*shape t b-V≤8*t := by
    rw [residual]
    nlinarith only [mul_le_mul_of_nonneg_right k1m ht,mul_le_mul_of_nonneg_right k2m s0,
      mul_le_mul_of_nonneg_right k3m (pow_nonneg ht 3),t2,t3,ht]
  have err : V/shape t b-3/2=-(3/2*shape t b-V)/shape t b := by field_simp <;> ring
  change |V/shape t b-3/2|≤2*t
  rw [err,abs_div,abs_neg,abs_of_nonneg lo,abs_of_pos S]
  apply (div_le_iff₀ S).mpr
  nlinarith only [hi,mul_le_mul_of_nonneg_right H ht]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def pref : List (ℕ × Inner) := [(249,row00),(754,row01),(4129,row02),(6686,row03),(8324,row04),(8699,row05),(7180,row06),(6234,row07),(3820,row08),(2072,row09),(745,row10),(179,row11),(27,row12),(3,row13),(1,row14)]
def raw (y b t : ℝ) :=
  horner (fun z : ℕ×Inner => val2 z.2 b t) y pref+y^15*(val2 row15 b t+b*y*val2 row16 b t)
def top (y : ℝ) := horner (fun z : ℕ×Inner => (z.1:ℝ)) y pref+y^15
theorem allBounds (w : ℕ×Inner) (hw : w∈pref) :
    boundRow w.2 (1/7) (1/100)≤(w.1:ℚ) := by
  simp only [pref,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coeff00
  · exact coeff01
  · exact coeff02
  · exact coeff03
  · exact coeff04
  · exact coeff05
  · exact coeff06
  · exact coeff07
  · exact coeff08
  · exact coeff09
  · exact coeff10
  · exact coeff11
  · exact coeff12
  · exact coeff13
  · exact coeff14
theorem rawBound (y b t : ℝ) (hy : 0≤y) (hb : |b|≤1/7) (ht : |t|≤1/100) (sup : |b*y|≤8/7) :
    |raw y b t|≤top y := by
  have br (p : Inner) : |val2 p b t| ≤ (boundRow p (1/7) (1/100):ℝ) :=
    rowAbs p b t (1/7) (1/100) (by norm_num at hb ⊢;exact hb) (by norm_num at ht ⊢;exact ht)
  have tail : |val2 row15 b t+b*y*val2 row16 b t|≤1 := by
    have lift {u v:ℚ} (H:u≤v) : (u:ℝ)≤(v:ℝ) := by exact_mod_cast H
    have v15 := lift coeff15
    have v16 := lift coeff16
    have cast : ((1/3:ℚ):ℝ)=(1/3:ℝ) := by norm_num
    rw [cast] at v15 v16
    exact tailBound y b _ _ sup ((br _).trans v15) ((br _).trans v16)
  have pre : |horner (fun z : ℕ×Inner => val2 z.2 b t) y pref|≤horner (fun z : ℕ×Inner => (z.1:ℝ)) y pref := by
    apply real_horner_bound
    · exact (abs_of_nonneg hy).le
    · intro w hw;exact (br w.2).trans (by exact_mod_cast allBounds w hw)
  unfold raw top
  apply (abs_add_le _ _).trans
  apply add_le_add pre
  rw [abs_mul,abs_of_nonneg (pow_nonneg hy 15)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left tail (pow_nonneg hy 15)
set_option maxHeartbeats 1500000 in
theorem dominates (y : ℝ) (hy : 0≤y) : top y≤38*(16*(low y)^5) := by
  apply sub_nonneg.mp
  simp only [top,pref,horner,low]
  push_cast
  ring_nf
  positivity
end GPQuarticCert
end

section
open GPCubicCert GPQuarticReflect
namespace GPQuarticCert
def rawRows : Sheet := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,[]::row16]
theorem rawRowsVal (y b t : ℝ) : val3 y b t rawRows=raw y b t := by
  simp only [val3,rawRows,raw,pref,horner,List.getElem_cons_zero,Prod.snd]
  change _ = _
  have K : val2 ([]::row16) b t=b*val2 row16 b t := by simp [val2,horner]
  rw [K];ring
set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem tRows : threeOps.times [coordT] rawRows=nProduct := by decide
theorem lastPoly (y b t : ℝ) :
    t*raw y b t=B y b*(n2 (y+t) b t*(sh y b)^2-n2 y b t*sh (y+t) b*sh (y+2*t) b) := by
  have E := congrArg (val3 y b t) tRows
  rw [(three_laws y b t).mul,rawRowsVal,nProductVal] at E
  simpa only [val3,horner,coord_eval,mul_zero,add_zero,mul_assoc] using E
end GPQuarticCert
end

section
open GPCubicCert
namespace GPQuarticCert
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem quotientPoly (y b t : ℝ) :
    (y-1)*n2 y b t=n1 y b t*sh 1 b*sh (1+t) b - n1 1 b t*sh y b*sh (y+t) b := by
  simp only [n1,n1rows,n2,n2rows,val2,horner,sh,shape]
  push_cast
  ring
end GPQuarticCert
end

section
namespace GPQuarticCert
theorem shape_pos_real (y b : ℝ) (hy : 0≤y) (hb : 0≤b) (hu : b≤1/3) : 0<shape (y-1) b := by
  rw [shape_expand]
  have F : 0≤1-3*b := by linarith
  have K : 0≤1-2*b+3*b^2 := by nlinarith [sq_nonneg b]
  have L : 0≤1-b := by linarith
  positivity
theorem shift_mono_real (y d b : ℝ) (hy : 0≤y) (hd : 0≤d) (hb : 0≤b) (hu : b≤1/3) :
    shape (y-1) b≤ shape (y-1+d) b := by
  rw [show y-1+d=(y+d)-1 by ring,shape_expand,shape_expand]
  have F : 0≤1-3*b := by linarith
  have K : 0≤1-2*b+3*b^2 := by nlinarith [sq_nonneg b]
  have L : 0≤1-b := by linarith
  gcongr <;> (first | positivity | linarith)
theorem mass_true_lower (y b t : ℝ) (hy : 0≤y) (hb : 0≤b) (hu : b≤1/3) (ht : 0≤t) :
    16*(shape (y-1) b)^5 ≤ mass (y-1) b t := by
  have L := (shape_pos_real y b hy hb hu).le
  have h1 := shift_mono_real y t b hy ht hb hu
  have h2 := shift_mono_real y (2*t) b hy (by positivity) hb hu
  have st := shape_base t b ht hb hu
  have sz : (4:ℝ)=shape 0 b := by norm_num [shape]
  have P1 := L.trans h1
  have P2 := L.trans h2
  have PT : 0≤ shape t b := by linarith
  have PS : 0≤ shape 0 b := by linarith
  have PB : 0≤1+b := by linarith
  calc _ = (shape (y-1) b)^2*(shape (y-1) b)^2*shape (y-1) b*4*4*1 := by ring
       _ ≤ _ := by unfold mass;gcongr <;> (first | assumption | exact sz.le | positivity | linarith)
end GPQuarticCert
end

section
noncomputable section
namespace GPQuarticCert
def vG (b x : ℝ) := nu (x+1) b/sh (x+1) b
def vF (b t x : ℝ) := n1 (x+1) b t/(sh (x+1) b*sh (x+1+t) b)
def vH (b t x : ℝ) := n2 (x+1) b t/
  ((sh (x+1) b)^2*sh (x+1+t) b*sh 1 b*sh (1+t) b*(1+b))
def vJ (b t x : ℝ) := raw (x+1) b t / mass x b t

theorem sharedQuarticShape (y b t : ℝ) :
    mass (y-1) b t=(sh y b)^2*(sh (y+t) b)^2*sh (y+2*t) b*sh 1 b*sh (1+t) b*(1+b) := by
  unfold mass sh
  ring_nf
theorem analyticIds (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/3) (ht : 0 ≤ t) :
    x*(1+b)*shape x b*vG b x=(1+b)*x^2*(6+4*(1-b)*x+(1-b+b^2)*x^2) ∧
    (1-b*x)^4*(vG b (x+t)-vG b x)=t*vF b t x ∧
    vF b t x-vF b t 0=x*(1+b)*shape x b*vH b t x ∧
    (1-b*x)^4*(vH b t (x+t)-vH b t x)=t*vJ b t x := by
  let y := x+1
  have hy : 0 ≤ y := by dsimp [y];linarith
  have hpos : 0 < 1+b := by linarith
  have p := shape_pos_real y b hy hb hu
  have q := shape_pos_real (y+t) b (by positivity) hb hu
  have z := shape_pos_real (y+2*t) b (by positivity) hb hu
  have v := shape_pos_real 1 b (by norm_num) hb hu
  have w := shape_pos_real (1+t) b (by positivity) hb hu
  change 0<sh y b at p
  change 0<sh (y+t) b at q
  change 0<sh (y+2*t) b at z
  change 0<sh 1 b at v
  change 0<sh (1+t) b at w
  have xy : x=y-1 := by dsimp [y];ring
  have Esh : shape x b = sh y b := by rw [xy];rfl
  have mg := sharedQuarticShape y b t
  rw [← xy] at mg
  have f1 := firstPoly y b t
  have f2 := quotientPoly y b t
  have f3 := lastPoly y b t
  have tick : (x+t)+1=y+t := by dsimp [y];ring
  have tick2 : (y+t)+t=y+2*t := by ring
  have kx : (1-b*x)^4=B y b := by rw [xy];rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [vG,Esh];change (x*(1+b)*sh y b)*(nu y b/sh y b)=_
    field_simp [p.ne'];rw [xy];unfold nu;ring
  · rw [kx];simp only [vG,vF,tick];change _*(nu (y+t) b/sh (y+t) b-nu y b/sh y b)=_
    change _ = t*(n1 y b t/(sh y b*sh (y+t) b))
    field_simp [p.ne',q.ne'];linear_combination -f1
  · rw [Esh];simp only [vF,vH,zero_add];change n1 y b t/(sh y b*sh (y+t) b)-n1 1 b t/(sh 1 b*sh (1+t) b)=_
    change _ = x*(1+b)*sh y b*(n2 y b t/((sh y b)^2*sh (y+t) b*sh 1 b*sh (1+t) b*(1+b)))
    rw [xy];field_simp [p.ne',q.ne',v.ne',w.ne',hpos.ne'];linear_combination -f2
  · rw [kx];simp only [vJ,vH,tick,tick2,mg]
    change B y b* (n2 (y+t) b t/((sh (y+t) b)^2*sh (y+2*t) b*sh 1 b*sh (1+t) b*(1+b))-
           n2 y b t/((sh y b)^2*sh (y+t) b*sh 1 b*sh (1+t) b*(1+b)))=
           t*(raw y b t/((sh y b)^2*(sh (y+t) b)^2*sh (y+2*t) b*sh 1 b*sh (1+t) b*(1+b)))
    generalize e0 : sh y b = d0 at p f3 ⊢
    generalize e1 : sh (y+t) b = d1 at q f3 ⊢
    generalize e2 : sh (y+2*t) b = d2 at z f3 ⊢
    generalize e3 : sh 1 b = d3 at v ⊢
    generalize e4 : sh (1+t) b = d4 at w ⊢
    field_simp [p.ne',q.ne',z.ne',v.ne',w.ne',hpos.ne']
    linear_combination -f3

theorem registeredSteinInput (a b x : ℝ) (ab : a*b=1) :
    (1+x)^4-(1-b*x)^4=x*(1+b)*shape x b ∧
    (1+x)^4+a*(1-b*x)^4-(1+a)=(1+b)*x^2*(6+4*(1-b)*x+(1-b+b^2)*x^2) := by
  constructor
  · unfold shape;ring
  · linear_combination (-4*x+6*b*x^2-4*b^2*x^3+b^3*x^4)*(ab)
theorem realCenter (b t : ℝ) (hb : 0≤b) (hu : b≤1/3) (ht : 0<t) (ht' : t≤1/100) :
    |vF b t 0-3/2|≤2*t := by
  have E := (analyticIds b t 0 (by norm_num) hb hu ht.le).2.1
  have g0 : vG b 0=0 := by simp [vG,nu]
  have gt : vG b t=t*(6+4*(1-b)*t+(1-b+b^2)*t^2)/shape t b := by simp [vG,nu,sh]
  rw [g0] at E
  simp only [mul_zero,sub_zero,one_pow,one_mul,zero_add] at E
  rw [gt] at E
  have F : vF b t 0=(6+4*(1-b)*t+(1-b+b^2)*t^2)/shape t b := by
    apply mul_left_cancel₀ ht.ne'
    rw [←E];ring
  rw [F]
  exact center_error b t hb hu ht.le ht'
end GPQuarticCert
end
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
theorem ex_bound (p n a : ℕ) (ha : 0 < a) (c : ℝ) (f : ℕ → ℝ)
    (H : ∀ k ≤ n, |f k| ≤ c) : |ex p n a f| ≤ c := by
  rw [ex,abs_div,abs_of_pos (M_pos p n a ha)]
  apply (div_le_iff₀ (M_pos p n a ha)).mpr
  calc
    _ ≤ ∑ k ∈ range (n+1), |(W p n a k : ℝ)*f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n+1), (W p n a k : ℝ)*c := by
      apply sum_le_sum;intro k hk
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (W p n a k : ℝ))]
      exact mul_le_mul_of_nonneg_left (H k (by have := mem_range.mp hk;omega)) (by positivity)
    _ = _ := by rw [← sum_mul];simp [M,mul_comm]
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
theorem twice (p n a : ℕ) (hp : 0 < p) (ha : 0 < a) (h T : ℝ) (hh : 0 < h)
    (N : (n:ℝ)=((a:ℝ)+1)*h) (G F H J : ℝ → ℝ)
    (mom : ex p n a (fun k => (1+center h k)^p)=T)
    (grel : ∀ x ≥ -1, ((1+x)^p-(1-(1/(a:ℝ))*x)^p)*G x =
       (1+x)^p+(a:ℝ)*(1-(1/(a:ℝ))*x)^p-(1+(a:ℝ)))
    (frel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^p*(G (x+1/h)-G x) = (1/h)*F x)
    (hrel : ∀ x ≥ -1, F x-F 0=((1+x)^p-(1-(1/(a:ℝ))*x)^p)*H x)
    (jrel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^p*(H (x+1/h)-H x)=(1/h)*J x) :
    (n:ℝ)*(T-1)=F 0+(1/h)*ex p n a (fun k => J (center h k)) := by
  let x := center h
  let B := fun z : ℝ => (1-(1/(a:ℝ))*z)^p
  let C := fun z : ℝ => (1+z)^p-B z
  have X (k : ℕ) : -1 ≤ x k := by dsimp [x,center];linarith [div_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hh.le]
  have posmom : ex p n a (fun k => B (x k))=T := by
    have H0 := shiftBalance p n a hp ha h hh N (fun _ => 1)
    simpa only [mul_one] using H0.symm.trans (by simpa only [mul_one] using mom)
  have f1 : ex p n a (fun k => C (x k)*G (x k))=(1+(a:ℝ))*(T-1) := by
    calc
      _ = ex p n a (fun k => ((1+x k)^p+(a:ℝ)*B (x k))-(1+(a:ℝ))) := by
        apply ex_congr;intro k hk;exact grel _ (X k)
      _ = _ := by
        rw [ex_sub,ex_add,ex_scale,ex_const _ _ _ ha,mom,posmom]
        ring
  have ste (g : ℝ→ℝ) : ex p n a (fun k => C (x k)*g (x k))=
      ex p n a (fun k => B (x k)*(g (x k+1/h)-g (x k))) := powerStein p n a hp ha h hh N g
  have B1 : (1+(a:ℝ))*(T-1)=(1/h)*ex p n a (fun k => F (x k)) := by
    calc
      _ = _ := f1.symm
      _ = _ := ste G
      _ = ex p n a (fun k => (1/h)*F (x k)) := by apply ex_congr;intro k hk;exact frel _ (X k)
      _ = _ := ex_scale _ _ _ _ _
  have B2 : ex p n a (fun k => F (x k))-F 0=(1/h)*ex p n a (fun k => J (x k)) := by
    calc
      _ = ex p n a (fun k => F (x k)-F 0) := by rw [ex_sub,ex_const _ _ _ ha]
      _ = ex p n a (fun k => C (x k)*H (x k)) := by apply ex_congr;intro k hk;exact hrel _ (X k)
      _ = _ := ste H
      _ = ex p n a (fun k => (1/h)*J (x k)) := by apply ex_congr;intro k hk;exact jrel _ (X k)
      _ = _ := ex_scale _ _ _ _ _
  change (n:ℝ)*(T-1)=F 0+(1/h)*ex p n a (fun k => J (x k))
  rw [N]
  have B1' : ((a:ℝ)+1)*h*(T-1)=ex p n a (fun k => F (x k)) := by
    calc _ = h*((1+(a:ℝ))*(T-1)) := by ring
         _ = h*((1/h)*ex p n a (fun k => F (x k))) := by rw [B1]
         _ = _ := by field_simp
  rw [B1']
  linarith only [B2]
end GPBinomialPower
end

section
open GPBinomialPower GPQuarticCert
namespace GPQuarticExact
theorem trueQ (a r : ℕ) (ha : 3≤a) (h C : ℝ) (hh : 100≤h)
    (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h)
    (jb : ∀k≤r+1, |vJ (1/(a:ℝ)) (1/h) (center h k)|≤C) :
    let T:=((a:ℝ)+1)^4*(GPWeightedCutoff.denom r a 4:ℝ)/(GPWeightedCutoff.denom (r+1) a 4:ℝ)
    |((r+1:ℕ):ℝ)*(T-1)-3/2|≤(C+2)/h := by
  let T:=((a:ℝ)+1)^4*(GPWeightedCutoff.denom r a 4:ℝ)/(GPWeightedCutoff.denom (r+1) a 4:ℝ)
  let b:=1/(a:ℝ)
  let t:=1/h
  have P : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have A : (3:ℝ)≤a := by exact_mod_cast ha
  have hh0 : 0<h := by linarith
  have t0 : 0<t := by unfold t;positivity
  have hu : t≤1/100 := by unfold t;exact one_div_le_one_div_of_le (by norm_num) hh
  have b0 : 0≤b := by unfold b;positivity
  have bu : b≤1/3 := by unfold b;exact one_div_le_one_div_of_le (by norm_num) A
  have ab : (a:ℝ)*b=1 := by dsimp [b];field_simp
  have E (x:ℝ) (hx:-1≤x) := analyticIds b t x hx b0 bu t0.le
  have I (x:ℝ) := registeredSteinInput (a:ℝ) b x ab
  have Q : ((r+1:ℕ):ℝ)*(T-1)=vF b t 0+t*ex 4 (r+1) a (fun k => vJ b t (center h k)) := by
    apply twice 4 (r+1) a (by decide) (by omega) h T hh0 N (vG b) (vF b t) (vH b t) (vJ b t)
    · exact trueRatio 4 r a (by decide) h hh0 N
    · intro x hx;rw [(I x).1,(I x).2];exact (E x hx).1
    · intro x hx;exact (E x hx).2.1
    · intro x hx;rw [(I x).1];exact (E x hx).2.2.1
    · intro x hx;exact (E x hx).2.2.2
  have f0 := realCenter b t b0 bu t0 hu
  have je := ex_bound 4 (r+1) a (by omega) C _ jb
  change |((r+1:ℕ):ℝ)*(T-1)-3/2|≤(C+2)/h
  rw [Q]
  calc _ = |(vF b t 0-3/2)+t*ex 4 (r+1) a (fun k=>vJ b t (center h k))| := by congr 1;ring
       _ ≤ |vF b t 0-3/2|+|t*ex 4 (r+1) a (fun k=>vJ b t (center h k))| := abs_add_le _ _
       _ ≤ 2*t+t*C := by rw [abs_mul,abs_of_pos t0];exact add_le_add f0 (mul_le_mul_of_nonneg_left je t0.le)
       _ = (C+2)/h := by dsimp [t];ring
theorem reciprocalQ (n A h T D : ℝ) (hA : 4≤A) (hh : 100≤h) (N : n=A*h) (D0 : 0≤D) (D1 : D≤40)
    (E : |n*(T-1)-3/2|≤D/h) : 1≤T ∧ |n*(1-1/T)-3/2|≤(D+1)/h := by
  have HP : 0<h := by linarith
  have AP : 0<A := by linarith
  have NP : 0<n := by rw [N];positivity
  have sm : D/h≤1/2 := (div_le_iff₀ HP).mpr (by linarith)
  let q:=n*(T-1)
  have Q0 : 0≤q := by dsimp [q];linarith [(abs_le.mp (E.trans sm)).1]
  have Q2 : q≤2 := by dsimp [q];linarith [(abs_le.mp (E.trans sm)).2]
  have T1 : 1≤T := by by_contra! h;have G := mul_neg_of_pos_of_neg NP (sub_neg.mpr h);change 0≤n*(T-1) at Q0;linarith
  have TP : 0<T := by linarith
  have diff : q-n*(1-1/T)=q^2/(n*T) := by dsimp [q];field_simp [NP.ne',TP.ne'] <;> ring
  have d0 : 0≤q^2/(n*T) := by positivity
  have dh : q^2/(n*T)≤1/h := by
    apply (div_le_div_iff₀ (mul_pos NP TP) HP).mpr
    have H : q^2≤A := by nlinarith only [mul_self_le_mul_self Q0 Q2,hA]
    have K := mul_le_mul_of_nonneg_right H HP.le
    have L := mul_le_mul_of_nonneg_left T1 NP.le
    nlinarith only [K,L,N]
  refine ⟨T1,?_⟩
  have lo := (abs_le.mp E).1
  have hi := (abs_le.mp E).2
  change _ ≤ q-3/2 at lo
  change q-3/2 ≤ _ at hi
  rw [add_div]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end GPQuarticExact
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row00 : boundRow row00 (1/3) (1/100)≤(5766:ℚ) := by
  norm_num [row00,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row01 : boundRow row01 (1/3) (1/100)≤(10146:ℚ) := by
  norm_num [row01,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row02 : boundRow row02 (1/3) (1/100)≤(43005:ℚ) := by
  norm_num [row02,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row03 : boundRow row03 (1/3) (1/100)≤(54100:ℚ) := by
  norm_num [row03,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row04 : boundRow row04 (1/3) (1/100)≤(45463:ℚ) := by
  norm_num [row04,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row05 : boundRow row05 (1/3) (1/100)≤(34646:ℚ) := by
  norm_num [row05,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row06 : boundRow row06 (1/3) (1/100)≤(28315:ℚ) := by
  norm_num [row06,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row07 : boundRow row07 (1/3) (1/100)≤(23395:ℚ) := by
  norm_num [row07,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row08 : boundRow row08 (1/3) (1/100)≤(14280:ℚ) := by
  norm_num [row08,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row09 : boundRow row09 (1/3) (1/100)≤(9727:ℚ) := by
  norm_num [row09,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row10 : boundRow row10 (1/3) (1/100)≤(5073:ℚ) := by
  norm_num [row10,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row11 : boundRow row11 (1/3) (1/100)≤(1925:ℚ) := by
  norm_num [row11,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row12 : boundRow row12 (1/3) (1/100)≤(495:ℚ) := by
  norm_num [row12,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row13 : boundRow row13 (1/3) (1/100)≤(80:ℚ) := by
  norm_num [row13,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row14 : boundRow row14 (1/3) (1/100)≤(7:ℚ) := by
  norm_num [row14,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row15 : boundRow row15 (1/3) (1/100)≤(1/3:ℚ) := by
  norm_num [row15,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight3Row16 : boundRow row16 (1/3) (1/100)≤(1/3:ℚ) := by
  norm_num [row16,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def pref3 : List (ℕ×Inner) := [(5766,row00),(10146,row01),(43005,row02),(54100,row03),(45463,row04),(34646,row05),(28315,row06),(23395,row07),(14280,row08),(9727,row09),(5073,row10),(1925,row11),(495,row12),(80,row13),(7,row14)]
def top3 (y:ℝ) := horner (fun z : ℕ×Inner => (z.1:ℝ)) y pref3+y^15
theorem smallRows3 (w : ℕ×Inner) (hw : w∈pref3) : boundRow w.2 (1/3) (1/100)≤(w.1:ℚ) := by
  simp only [pref3,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact weight3Row00
  · exact weight3Row01
  · exact weight3Row02
  · exact weight3Row03
  · exact weight3Row04
  · exact weight3Row05
  · exact weight3Row06
  · exact weight3Row07
  · exact weight3Row08
  · exact weight3Row09
  · exact weight3Row10
  · exact weight3Row11
  · exact weight3Row12
  · exact weight3Row13
  · exact weight3Row14
theorem smallRaw3 (y t : ℝ) (hy : 0≤y) (sup : y≤4) (ht : |t|≤1/100) :
    |raw y (1/3) t|≤top3 y := by
  have br (p : Inner) : |val2 p (1/3) t|≤(boundRow p (1/3) (1/100):ℝ) :=
    rowAbs p (1/3) t (1/3) (1/100) (by norm_num) (by norm_num at ht ⊢;exact ht)
  have tail : |val2 row15 (1/3) t+1/3*y*val2 row16 (1/3) t|≤1 := by
    have H0 : |val2 row15 (1/3) t|≤1/3 := (br _).trans (((Rat.cast_le (K:=ℝ)).mpr weight3Row15).trans_eq (by norm_num))
    have H1 : |val2 row16 (1/3) t|≤1/3 := (br _).trans (((Rat.cast_le (K:=ℝ)).mpr weight3Row16).trans_eq (by norm_num))
    have C : |1/3*y|≤4/3 := by rw [abs_of_nonneg (by positivity)];linarith
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [H0,mul_le_mul C H1 (abs_nonneg _) (by norm_num : (0:ℝ)≤4/3)]
  have pre : |horner (fun z : ℕ×Inner => val2 z.2 (1/3) t) y pref3|≤horner (fun z : ℕ×Inner => (z.1:ℝ)) y pref3 := by
    apply real_horner_bound
    · exact (abs_of_nonneg hy).le
    · intro w hw;exact (br w.2).trans (by exact_mod_cast smallRows3 w hw)
  change |horner (fun z : ℕ×Inner => val2 z.2 (1/3) t) y pref3+y^15*(val2 row15 (1/3) t+1/3*y*val2 row16 (1/3) t)| ≤ _
  apply (abs_add_le _ _).trans
  apply add_le_add pre
  rw [abs_mul,abs_of_nonneg (pow_nonneg hy 15)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left tail (pow_nonneg hy 15)
set_option maxHeartbeats 1800000 in
theorem smallTop3 (y : ℝ) (hy : 0≤y) : top3 y≤29*(16*(shape (y-1) (1/3))^5) := by
  let adj (z:ℝ) := horner (fun i:ℕ => (i:ℝ)) z [10839,0,48078,54100,45463,34646,28315,23395,14280,9727,5073,1925,495,80,7,1]
  apply le_trans (b:=adj y)
  · have H : 0≤5073*(y-1)^2 := by positivity
    unfold adj top3
    simp only [pref3,horner];push_cast
    nlinarith only [H]
  · apply sub_nonneg.mp
    simp only [adj,horner,shape];push_cast;ring_nf;positivity
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row00 : boundRow row00 (1/5) (1/100)≤(719:ℚ) := by
  norm_num [row00,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row01 : boundRow row01 (1/5) (1/100)≤(1735:ℚ) := by
  norm_num [row01,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row02 : boundRow row02 (1/5) (1/100)≤(8364:ℚ) := by
  norm_num [row02,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row03 : boundRow row03 (1/5) (1/100)≤(10763:ℚ) := by
  norm_num [row03,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row04 : boundRow row04 (1/5) (1/100)≤(11408:ℚ) := by
  norm_num [row04,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row05 : boundRow row05 (1/5) (1/100)≤(11635:ℚ) := by
  norm_num [row05,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row06 : boundRow row06 (1/5) (1/100)≤(9618:ℚ) := by
  norm_num [row06,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row07 : boundRow row07 (1/5) (1/100)≤(8401:ℚ) := by
  norm_num [row07,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row08 : boundRow row08 (1/5) (1/100)≤(5257:ℚ) := by
  norm_num [row08,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row09 : boundRow row09 (1/5) (1/100)≤(3306:ℚ) := by
  norm_num [row09,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row10 : boundRow row10 (1/5) (1/100)≤(1379:ℚ) := by
  norm_num [row10,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row11 : boundRow row11 (1/5) (1/100)≤(396:ℚ) := by
  norm_num [row11,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row12 : boundRow row12 (1/5) (1/100)≤(75:ℚ) := by
  norm_num [row12,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row13 : boundRow row13 (1/5) (1/100)≤(9:ℚ) := by
  norm_num [row13,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row14 : boundRow row14 (1/5) (1/100)≤(1:ℚ) := by
  norm_num [row14,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row15 : boundRow row15 (1/5) (1/100)≤(1/3:ℚ) := by
  norm_num [row15,boundRow,horner]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem weight5Row16 : boundRow row16 (1/5) (1/100)≤(1/3:ℚ) := by
  norm_num [row16,boundRow,horner]
end GPQuarticCert
end

section
open GPCubicCert GPBinomialPower
namespace GPQuarticCert
def pref5 : List (ℕ×Inner) := [(719,row00),(1735,row01),(8364,row02),(10763,row03),(11408,row04),(11635,row05),(9618,row06),(8401,row07),(5257,row08),(3306,row09),(1379,row10),(396,row11),(75,row12),(9,row13),(1,row14)]
def top5 (y:ℝ) := horner (fun z : ℕ×Inner => (z.1:ℝ)) y pref5+y^15
theorem smallRows5 (w : ℕ×Inner) (hw : w∈pref5) : boundRow w.2 (1/5) (1/100)≤(w.1:ℚ) := by
  simp only [pref5,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact weight5Row00
  · exact weight5Row01
  · exact weight5Row02
  · exact weight5Row03
  · exact weight5Row04
  · exact weight5Row05
  · exact weight5Row06
  · exact weight5Row07
  · exact weight5Row08
  · exact weight5Row09
  · exact weight5Row10
  · exact weight5Row11
  · exact weight5Row12
  · exact weight5Row13
  · exact weight5Row14
theorem smallRaw5 (y t : ℝ) (hy : 0≤y) (sup : y≤6) (ht : |t|≤1/100) :
    |raw y (1/5) t|≤top5 y := by
  have br (p : Inner) : |val2 p (1/5) t|≤(boundRow p (1/5) (1/100):ℝ) :=
    rowAbs p (1/5) t (1/5) (1/100) (by norm_num) (by norm_num at ht ⊢;exact ht)
  have tail : |val2 row15 (1/5) t+1/5*y*val2 row16 (1/5) t|≤1 := by
    have H0 : |val2 row15 (1/5) t|≤1/3 := (br _).trans (((Rat.cast_le (K:=ℝ)).mpr weight5Row15).trans_eq (by norm_num))
    have H1 : |val2 row16 (1/5) t|≤1/3 := (br _).trans (((Rat.cast_le (K:=ℝ)).mpr weight5Row16).trans_eq (by norm_num))
    have C : |1/5*y|≤4/3 := by rw [abs_of_nonneg (by positivity)];linarith
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [H0,mul_le_mul C H1 (abs_nonneg _) (by norm_num : (0:ℝ)≤4/3)]
  have pre : |horner (fun z : ℕ×Inner => val2 z.2 (1/5) t) y pref5|≤horner (fun z : ℕ×Inner => (z.1:ℝ)) y pref5 := by
    apply real_horner_bound
    · exact (abs_of_nonneg hy).le
    · intro w hw;exact (br w.2).trans (by exact_mod_cast smallRows5 w hw)
  change |horner (fun z : ℕ×Inner => val2 z.2 (1/5) t) y pref5+y^15*(val2 row15 (1/5) t+1/5*y*val2 row16 (1/5) t)| ≤ _
  apply (abs_add_le _ _).trans
  apply add_le_add pre
  rw [abs_mul,abs_of_nonneg (pow_nonneg hy 15)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left tail (pow_nonneg hy 15)
set_option maxHeartbeats 1800000 in
theorem smallTop5 (y : ℝ) (hy : 0≤y) : top5 y≤10*(16*(shape (y-1) (1/5))^5) := by
  apply sub_nonneg.mp
  simp only [top5,pref5,horner,shape];push_cast;ring_nf;positivity
end GPQuarticCert
end

section
open GPBinomialPower GPQuarticCert
namespace GPQuarticExact
theorem gridSupport (a n k : ℕ) (h : ℝ) (hh : 0<h) (N : (n:ℝ)=((a:ℝ)+1)*h) (hk:k≤n) :
    0≤center h k+1 ∧ center h k+1≤(a:ℝ)+1 := by
  have K : (k:ℝ)≤n := by exact_mod_cast hk
  have C : center h k+1=(k:ℝ)/h := by unfold center;ring
  rw [C];exact ⟨div_nonneg (Nat.cast_nonneg _) hh.le,(div_le_iff₀ hh).mpr (K.trans_eq N)⟩
theorem gridMajorant (x b t C : ℝ) (hx : 0≤x+1) (hb : 0≤b) (hu : b≤1/3) (ht : 0≤t)
    (bound : |raw (x+1) b t|≤C*mass x b t) : |vJ b t x|≤C := by
  have M := mass_true_lower (x+1) b t hx hb hu ht
  have S := shape_pos_real (x+1) b hx hb hu
  simp only [add_sub_cancel_right] at M S
  have m0 : 0 < mass x b t := lt_of_lt_of_le (by positivity) M
  rw [vJ,abs_div,abs_of_pos m0]
  exact (div_le_iff₀ m0).mpr bound
theorem gridLarge (a n k : ℕ) (ha : 7≤a) (h t : ℝ) (hh : 0<h) (N : (n:ℝ)=((a:ℝ)+1)*h) (hk : k≤n)
    (ht : 0≤t) (th : t≤1/100) : |vJ (1/(a:ℝ)) t (center h k)|≤38 := by
  let b:=1/(a:ℝ);let x:=center h k;let y:=x+1
  obtain ⟨L,H⟩ := gridSupport a n k h hh N hk
  change 0≤y at L;change y≤(a:ℝ)+1 at H
  have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have A : (7:ℝ)≤a := by exact_mod_cast ha
  have b0 : 0≤b := by dsimp [b];positivity
  have bu : b≤1/7 := one_div_le_one_div_of_le (by norm_num) A
  have S : |b*y|≤8/7 := by
    rw [abs_of_nonneg (mul_nonneg b0 L)]
    rw [show b*y=y/(a:ℝ) by dsimp [b];ring]
    exact (div_le_iff₀ ap).mpr (by linarith)
  have U := (rawBound y b t L (by simpa [abs_of_nonneg b0] using bu) (by simpa [abs_of_nonneg ht] using th) S).trans (dominates y L)
  have M := mass_lower y b t L b0 bu ht
  have X : y-1=x := by dsimp [y];ring
  rw [X] at M
  exact gridMajorant x b t 38 L b0 (by linarith) ht (U.trans (mul_le_mul_of_nonneg_left M (by norm_num)))
theorem grid3 (n k : ℕ) (h t : ℝ) (hh : 0<h) (N : (n:ℝ)=(3+1)*h) (hk : k≤n)
    (ht : 0≤t) (th : t≤1/100) : |vJ (1/3) t (center h k)|≤29 := by
  let x:=center h k;let y:=x+1
  obtain ⟨L,H⟩ := gridSupport 3 n k h hh N hk
  change 0≤y at L
  have H' : y≤4 := H.trans_eq (by norm_num)
  have U := (smallRaw3 y t L H' (by simpa [abs_of_nonneg ht] using th)).trans (smallTop3 y L)
  have M := mass_true_lower y (1/3) t L (by norm_num) (by norm_num) ht
  rw [show y-1=x by dsimp [y];ring] at M U
  exact gridMajorant x (1/3) t 29 L (by norm_num) (by norm_num) ht (U.trans (mul_le_mul_of_nonneg_left M (by norm_num)))
theorem grid5 (n k : ℕ) (h t : ℝ) (hh : 0<h) (N : (n:ℝ)=(5+1)*h) (hk : k≤n)
    (ht : 0≤t) (th : t≤1/100) : |vJ (1/5) t (center h k)|≤10 := by
  let x:=center h k;let y:=x+1
  obtain ⟨L,H⟩ := gridSupport 5 n k h hh N hk
  change 0≤y at L
  have H' : y≤6 := H.trans_eq (by norm_num)
  have U := (smallRaw5 y t L H' (by simpa [abs_of_nonneg ht] using th)).trans (smallTop5 y L)
  have M := mass_true_lower y (1/5) t L (by norm_num) (by norm_num) ht
  rw [show y-1=x by dsimp [y];ring] at M U
  exact gridMajorant x (1/5) t 10 L (by norm_num) (by norm_num) ht (U.trans (mul_le_mul_of_nonneg_left M (by norm_num)))
end GPQuarticExact
end

section
open GPWeightedCutoff GPBinomialPower GPQuarticCert
namespace GPQuarticExact
theorem trueOffset (a m r : ℕ) (h C : ℝ) (ha : 3≤a) (hm : 5 ≤ m) (hh : 100≤h)
    (N : (r:ℝ)+1=((a:ℝ)+1)*h) (win : r ≤ middle a m)
    (tie : OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 4 (a:ℝ) (r+1))
    (cb : 0≤C) (cu : C≤38)
    (grid : ∀k≤r+1, |vJ (1/(a:ℝ)) (1/h) (center h k)|≤C) :
    |((off a m r:ℤ):ℝ)| ≤ (2*(C+3)*((a:ℝ)+1)+62)/h+18/((a:ℝ)+1)^3 := by
  let A:ℝ:=(a:ℝ)+1
  let T:=A^4*(denom r a 4:ℝ)/(denom (r+1) a 4:ℝ)
  let RN:=(num m a (r+1):ℝ)/(A^4*(num m a r:ℝ))
  let u:ℤ:=(a:ℤ)*m-(2*a+1)*r
  have AA : (4:ℝ)≤A := by dsimp [A];exact_mod_cast (show 4≤a+1 by omega)
  have NY : ((r+1:ℕ):ℝ)=A*h := by simpa [A] using N
  have Q:=trueQ a r ha h C hh NY grid
  change |((r+1:ℕ):ℝ)*(T-1)-3/2|≤(C+2)/h at Q
  obtain ⟨t1,DB⟩:=reciprocalQ ((r+1:ℕ):ℝ) A h T (C+2) AA hh NY (by linarith) (by linarith) Q
  have R : 399≤r := by
    have H:=mul_le_mul AA hh (by norm_num : (0:ℝ)≤100) (show 0≤A by linarith)
    rw [← NY] at H
    exact_mod_cast (show (399:ℝ)≤r by push_cast at H;linarith)
  have NB:=windowNum m a r ha hm R win tie T rfl t1
  change |((r:ℝ)+1)*(1-RN)-4*(1-((a:ℝ)*m-(2*a+1)*r)/A)|≤31/((r:ℝ)+1)+9/A^4 at NB
  have B : |((r+1:ℕ):ℝ)*(1-RN)-4*(1-(u:ℝ)/A)|≤31/((r+1:ℕ):ℝ)+9/A^4 := by simpa [u] using NB
  have R0 : (C+2)+1=C+3 := by ring
  rw [R0] at DB
  exact offsetClose a u h ((r+1:ℕ):ℝ) A (C+3) T RN rfl (by linarith) (by linarith)
    NY (by linarith) (actualTie m a r (by omega) tie) DB B
end GPQuarticExact
end

section
open OMA.S_arxiv_2604_14639 GPWeightedCutoff GPBinomialPower GPQuarticCert
namespace GPQuarticExact
theorem tinyOffset (a m r : ℕ) (h : ℝ) (small : a=3 ∨ a=5) (hh : 200≤h)
    (N : (r:ℝ)+1=((a:ℝ)+1)*h) (hm : 5 ≤ m) (win : r ≤ middle a m)
    (tie : x m 4 (a:ℝ) r=x m 4 (a:ℝ) (r+1)) (ap : (a:ℤ) ∣ P r) : False := by
  let v:=off a m r
  have E:8∣v+5*((a:ℤ)+1):=(offsetResidue a m r ap).2.2
  have eq:=Int.emod_eq_zero_of_dvd E
  have pos : 0<h := by linarith
  have T : 0≤1/h:=by positivity
  have tu : 1/h≤1/100:= one_div_le_one_div_of_le (by norm_num) (by linarith)
  have NY : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h := by simpa using N
  rcases small with rfl|rfl
  · have g (k : ℕ) (hk:k≤r+1) := grid3 (r+1) k h (1/h) pos (by norm_num at NY ⊢;exact NY) hk T tu
    have V:=trueOffset 3 m r h 29 (by decide) hm (by linarith) N win tie (by norm_num) (by norm_num) (by simpa using g)
    have D:=div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤318) (by norm_num : (0:ℝ)<200) hh
    change |(v:ℝ)|≤_ at V;norm_num at V D
    have ab : |(v:ℝ)|<2 := by linarith
    have abI : |v|<2 := by exact_mod_cast ab
    have B:=abs_lt.mp abI
    norm_num at eq;omega
  · have g (k : ℕ) (hk:k≤r+1) := grid5 (r+1) k h (1/h) pos (by norm_num at NY ⊢;exact NY) hk T tu
    have V:=trueOffset 5 m r h 10 (by decide) hm (by linarith) N win tie (by norm_num) (by norm_num) (by simpa using g)
    have D:=div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤218) (by norm_num : (0:ℝ)<200) hh
    change |(v:ℝ)|≤_ at V;norm_num at V D
    have ab : |(v:ℝ)|<2 := by linarith
    have abI : |v|<2 := by exact_mod_cast ab
    have B:=abs_lt.mp abI
    norm_num at eq;omega
theorem tinyLow (a r : ℕ) (small : a=3 ∨ a=5) (lo : r<200*(a+1))
    (z : (a:ℤ)^8 ∣ Z a r) (dig : denom r a 4 ≡ denom (r+1) a 4 [MOD a^(4*(r+1))]) : False := by
  have rem:=Int.emod_eq_zero_of_dvd z
  rcases small with rfl|rfl
  · have R : r=283 := small3 ⟨r,by omega⟩ (by norm_num at rem; exact Int.emod_eq_zero_of_dvd rem)
    subst r;exact small3third dig
  · exact small5 ⟨r,by omega⟩ (by norm_num at rem; exact Int.emod_eq_zero_of_dvd rem)
end GPQuarticExact
end

section
open OMA.S_arxiv_2604_14639 GPWeightedCutoff GPBinomialPower GPQuarticCert
namespace GPQuarticExact
theorem noQuarticLowPair (a m r : ℕ) (L : LowPair 4 a m r) : x m 4 a r≠x m 4 a (r+1) := by
  intro tie
  obtain ⟨_,ha,odd,hm,_,ar,_,win,_,_,dg,_⟩:=L
  obtain ⟨j,D,Q4⟩:=digits r a (by omega) (by omega) dg
  let A : ℝ := (a:ℝ)+1
  let h:=((r:ℝ)+1)/A
  have ap : 0<A := by dsimp [A];positivity
  have N : (r:ℝ)+1=A*h := by dsimp [h];field_simp
  have odd' := Nat.odd_iff.mp odd
  by_cases large : 7≤a
  · by_cases lo : r<100*(a+1)
    · exact lowAllContradiction a r j large odd' lo D Q4
    · have R : 100*((a:ℝ)+1)≤r := by exact_mod_cast (show 100*(a+1)≤r by omega)
      have hh : 100≤h := (le_div_iff₀ ap).mpr (by dsimp [A];linarith)
      have pos : 0<h := by linarith
      have NY : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h := by simpa [A] using N
      have g (k : ℕ) (hk:k≤r+1) := gridLarge a (r+1) k large h (1/h) pos NY hk (by positivity) (one_div_le_one_div_of_le (by norm_num) hh)
      have V:=trueOffset a m r h 38 ha hm hh N win tie (by norm_num) (by norm_num) g
      apply highAllContradiction a m r j h large odd' hh N D Q4
      convert V using 1 <;> ring
  · have small : a=3 ∨ a=5 := by omega
    by_cases lo : r<200*(a+1)
    · exact tinyLow a r small lo (readZ _ _ _ D Q4) dg
    · have R : 200*((a:ℝ)+1)≤r := by exact_mod_cast (show 200*(a+1)≤r by omega)
      have hh : 200≤h := (le_div_iff₀ ap).mpr (by dsimp [A];linarith)
      exact tinyOffset a m r h small hh N hm win tie ⟨(a:ℤ)^3*j,by rw [D];ring⟩
end GPQuarticExact
end
end GlasbyPasemanQuartic

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  change ∀ a m r : ℕ, 16 < r+1 → GlasbyPasemanQuartic.GPWeightedCutoff.LowPair 4 a m r → OMA.S_arxiv_2604_14639.x m 4 a r ≠ OMA.S_arxiv_2604_14639.x m 4 a (r+1)
  intro a m r _ low
  exact GlasbyPasemanQuartic.GPQuarticExact.noQuarticLowPair a m r low
