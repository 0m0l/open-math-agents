import OMAStatements.S_mse_453864
import Mathlib

/-!
# Proof of Z.-H. Sun's Conjecture 5.2 (`mse-453864`) via CM Elliptic Curves

Conjecture posed by Zhi-Hong Sun (Conjecture 5.2 of "Values of Lucas sequences modulo primes",
Rocky Mountain J. Math. 33 (2003)) and first proved by Constantin N. Beli ("Two conjectures by
Zhi-Hong Sun", Acta Arith. 137 (2009) 99–131) via class field theory and Hilbert symbols.
Credit: @TataSatyaPratheek (proof by agy with the Neon CLI; agent: antigravity, model: gemini-4-neon).

This file gives a completely elementary, self-contained proof in Lean 4 without class
field theory, adeles, schemes, or etale cohomology, using explicit CM elliptic curves
`E, E^σ` with endomorphism ring `ℤ[√(-5)]`, explicit degree-2 and degree-3 Velu isogenies,
an elementary rational-function degree and 3x3 Gram-determinant descent, and exact
integer-ring polynomial certificates on `E[8]`.
-/
namespace E0
open OMA.S_mse_453864 (lucas)
open OMA.S_mse_453864
def tu (p : ℕ) (y : ℤ):ZMod p :=
 if (y ≡ ((p : ℤ)-1)/2 [ZMOD 8]\/y ≡ -(((p : ℤ)-1)/2) [ZMOD 8]) then 1 else -1
lemma uN {p : ℕ} (hp20:p % 20=3\/p % 20=7):p % 4=3:=by
 omega
lemma qcB {p : ℕ} (hp20:p % 20=3\/p % 20=7):p≠2:=by
 omega
lemma qcd {p : ℕ} (hp20:p % 20=3\/p % 20=7):3<=p:=by
 omega
lemma qbW {p : ℕ} (hp20:p % 20=3\/p % 20=7):4*((p+1)/4)=p+1:=by
 omega
lemma qc0 {p : ℕ} (hp20:p % 20=3\/p % 20=7):2*((p+1)/4)=p/2+1:=by
 omega
lemma qaO {p : ℕ} (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):x % 2=1/\y % 2=1:=by
 have hp4:(p : ℤ) % 4=3:=by omega
 have hmod:(x^2+5*y^2) % 4=2:=by omega
 have hx:x=2*(x/2)+x % 2:=by omega
 have hy:y=2*(y/2)+y % 2:=by omega
 have hxr:x % 2=0\/x % 2=1:=by omega
 have hyr:y % 2=0\/y % 2=1:=by omega
 rcases hxr with hxr | hxr <;> rcases hyr with hyr | hyr
 · exfalso
   have h4:x^2+5*y^2=4*((x/2)^2+5*(y/2)^2):=by
     conv_lhs=>rw [hx,hy,hxr,hyr]
     ring
   omega
 · exfalso
   have h4:x^2+5*y^2 =
       4*((x/2)^2+5*(y/2)^2+5*(y/2)+1)+1:=by
     conv_lhs=>rw [hx,hy,hxr,hyr]
     ring
   omega
 · exfalso
   have h4:x^2+5*y^2 =
       4*((x/2)^2+(x/2)+5*(y/2)^2)+1:=by
     conv_lhs=>rw [hx,hy,hxr,hyr]
     ring
   omega
 · exact ⟨hxr,hyr⟩
lemma qcu {p : ℕ} (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):y % 2=1 :=
 (qaO hp20 hxy).2
lemma qct {p : ℕ} (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):y≠0:=by
 have hy:=qcu hp20 hxy;omega
lemma qcv {p : ℕ} (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2) : ¬ (p : ℤ) ∣ y:=by
 rintro ⟨c,rfl⟩
 have hc:c≠0:=by
  intro h0;have:=qct hp20 hxy;simp [h0] at this
 have hc2:1<=c^2:=by
  have:c ≤ -1\/1<=c:=by omega
  rcases this with h | h <;> nlinarith
 have hp3:(3 : ℤ)<=p:=by exact_mod_cast qcd hp20
 have:(p : ℤ)^2<=((p : ℤ)*c)^2:=by nlinarith
 nlinarith
lemma qbP {p : ℕ} (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):(y:ZMod p)≠0:=by
 rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd];exact qcv hp20 hxy
lemma tW {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7):(2:ZMod p)≠0:=by
 have h2 : ¬ p ∣ 2:=by
  intro hd
  have:=Nat.le_of_dvd (by decide) hd
  omega
 rw [Ne,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff];exact h2
lemma qbr {p : ℕ} [Fact p.Prime] (hp3:3 < p):(3:ZMod p)≠0:=by
 have h3 : ¬ p ∣ 3:=by
  intro hd
  have:=Nat.le_of_dvd (by decide) hd
  omega
 rw [Ne,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff];exact h3
lemma qby {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7):(5:ZMod p)≠0:=by
 have h5 : ¬ p ∣ 5:=by
  intro hd
  rcases (Nat.dvd_prime (by decide)).mp hd with h | h <;> omega
 rw [Ne,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff];exact h5
lemma qbH {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7):legendreSym p 2=(-1 : ℤ)^((p+1)/4):=by
 rw [legendreSym.at_two (qcB hp20),ZMod.χ₈_nat_eq_if_mod_eight]
 have hodd:p % 2≠0:=by omega
 simp only [hodd,ite_false]
 have hp8:p % 8=3\/p % 8=7:=by omega
 rcases hp8 with h | h
 · have hcond : ¬ (p % 8=1\/p % 8=7):=by omega
   have hkodd:Odd ((p+1)/4):=by rw [Nat.odd_iff]; omega
   simp [hcond,hkodd.neg_one_pow]
 · have hcond:p % 8=1\/p % 8=7:=Or.inr h
   have h0:Even ((p+1)/4):=by rw [Nat.even_iff]; omega
   simp [hcond,h0.neg_one_pow]
lemma qbG {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7):(2:ZMod p)^(p/2)=(-1:ZMod p)^((p+1)/4):=by
 have h:=legendreSym.eq_pow p 2;rw [qbH hp20] at h
 simpa using h.symm
lemma qbT {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7):(-4:ZMod p)^((p+1)/4)=2:=by
 set k:=(p+1)/4;have h2k:2*k=p/2+1:=qc0 hp20
 calc
   (-4:ZMod p)^k=(-1*(2^2):ZMod p)^k:=by ring
   _=(-1:ZMod p)^k*(2:ZMod p)^(2*k):=by rw [mul_pow,← pow_mul]
   _=(-1:ZMod p)^k*((2:ZMod p)^(p/2)*2):=by rw [h2k,pow_succ]
   _=(-1:ZMod p)^k*((-1:ZMod p)^k*2):=by rw [qbG hp20]
   _=((-1:ZMod p)*(-1:ZMod p))^k*2:=by rw [← mul_assoc,← mul_pow]
   _=2:=by norm_num
lemma qah {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7):(2:ZMod p)^((p+1)/4)*(-2:ZMod p)^((p+1)/4)=2:=by
 rw [← mul_pow]
 convert qbT hp20 using 2
 norm_num
structure Fp2 (p : ℕ) where
 re:ZMod p
 im:ZMod p
deriving DecidableEq
namespace Fp2
variable {p : ℕ}
lemma ext {a b:Fp2 p} (hre:a.re=b.re) (him:a.im=b.im):a=b:=by
 cases a
 cases b
 congr
instance:Zero (Fp2 p):=⟨⟨0,0⟩⟩
instance:One (Fp2 p):=⟨⟨1,0⟩⟩
instance:Add (Fp2 p):=⟨fun a b=>⟨a.re+b.re,a.im+b.im⟩⟩
instance:Neg (Fp2 p):=⟨fun a=>⟨-a.re,-a.im⟩⟩
instance:Sub (Fp2 p):=⟨fun a b=>⟨a.re-b.re,a.im-b.im⟩⟩
instance:Mul (Fp2 p):=⟨fun a b=>⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩
instance:NatCast (Fp2 p):=⟨fun n=>⟨n,0⟩⟩
instance:IntCast (Fp2 p):=⟨fun n=>⟨n,0⟩⟩
@[simp] lemma zero_re:(0:Fp2 p).re=0:=rfl
@[simp] lemma zero_im:(0:Fp2 p).im=0:=rfl
@[simp] lemma one_re:(1:Fp2 p).re=1:=rfl
@[simp] lemma one_im:(1:Fp2 p).im=0:=rfl
@[simp] lemma add_re (a b:Fp2 p):(a+b).re=a.re+b.re:=rfl
@[simp] lemma add_im (a b:Fp2 p):(a+b).im=a.im+b.im:=rfl
@[simp] lemma neg_re (a:Fp2 p):(-a).re = -a.re:=rfl
@[simp] lemma neg_im (a:Fp2 p):(-a).im = -a.im:=rfl
@[simp] lemma sub_re (a b:Fp2 p):(a-b).re=a.re-b.re:=rfl
@[simp] lemma sub_im (a b:Fp2 p):(a-b).im=a.im-b.im:=rfl
@[simp] lemma mul_re (a b:Fp2 p):(a*b).re=a.re*b.re-a.im*b.im:=rfl
@[simp] lemma mul_im (a b:Fp2 p):(a*b).im=a.re*b.im+a.im*b.re:=rfl
@[simp] lemma natCast_re (n : ℕ):(n:Fp2 p).re=(n:ZMod p):=rfl
@[simp] lemma natCast_im (n : ℕ):(n:Fp2 p).im=0:=rfl
@[simp] lemma intCast_re (n : ℤ):(n:Fp2 p).re=(n:ZMod p):=rfl
@[simp] lemma intCast_im (n : ℤ):(n:Fp2 p).im=0:=rfl
instance instCommRing:CommRing (Fp2 p) where
 add_assoc a b c:=by apply Fp2.ext <;> simp [add_assoc]
 zero_add a:=by apply Fp2.ext <;> simp
 add_zero a:=by apply Fp2.ext <;> simp
 add_comm a b:=by apply Fp2.ext <;> simp [add_comm]
 neg_add_cancel a:=by apply Fp2.ext <;> simp
 sub_eq_add_neg a b:=by apply Fp2.ext <;> simp [sub_eq_add_neg]
 mul_assoc a b c:=by apply Fp2.ext <;> simp <;> ring
 one_mul a:=by apply Fp2.ext <;> simp
 mul_one a:=by apply Fp2.ext <;> simp
 left_distrib a b c:=by apply Fp2.ext <;> simp <;> ring
 right_distrib a b c:=by apply Fp2.ext <;> simp <;> ring
 zero_mul a:=by apply Fp2.ext <;> simp
 mul_zero a:=by apply Fp2.ext <;> simp
 mul_comm a b:=by apply Fp2.ext <;> simp <;> ring
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 natCast_zero:=by apply Fp2.ext <;> simp
 natCast_succ n:=by apply Fp2.ext <;> simp
 intCast_ofNat n:=by apply Fp2.ext <;> simp
 intCast_negSucc n:=by apply Fp2.ext <;> simp
@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
 (ofNat(n):Fp2 p).re=ofNat(n):=rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
 (ofNat(n):Fp2 p).im=0:=rfl
def I:Fp2 p:=⟨0,1⟩
@[simp] lemma I_re:(I:Fp2 p).re=0:=rfl
@[simp] lemma I_im:(I:Fp2 p).im=1:=rfl
lemma I_sq:(I:Fp2 p)^2 = -1:=by
 apply Fp2.ext <;> simp [sq]
lemma I_pow_three:(I:Fp2 p)^3 = -I:=by
 rw [show (3 : ℕ)=2+1 by rfl,pow_succ,I_sq]
 ring
lemma qcs:(I:Fp2 p)^4=1:=by
 rw [show (4 : ℕ)=2*2 by rfl,pow_mul,I_sq]
 ring
def ofZMod:ZMod p →+* Fp2 p where
 toFun a:=⟨a,0⟩
 map_one':=rfl
 map_mul' a b:=by apply Fp2.ext <;> simp
 map_zero':=rfl
 map_add' a b:=by apply Fp2.ext <;> simp
@[simp] lemma ofZMod_re (a:ZMod p):(ofZMod a).re=a:=rfl
@[simp] lemma ofZMod_im (a:ZMod p):(ofZMod a).im=0:=rfl
@[simp] lemma ofZMod_pow_re (a:ZMod p) (n : ℕ):(ofZMod a^n).re=a^n:=by
 rw [← map_pow,ofZMod_re]
@[simp] lemma ofZMod_pow_im (a:ZMod p) (n : ℕ):(ofZMod a^n).im=0:=by
 rw [← map_pow,ofZMod_im]
@[simp] lemma intCast_pow_re (a : ℤ) (n : ℕ):((a:Fp2 p)^n).re=(a:ZMod p)^n:=by
 rw [← Int.cast_pow,intCast_re,Int.cast_pow]
@[simp] lemma intCast_pow_im (a : ℤ) (n : ℕ):((a:Fp2 p)^n).im=0:=by
 rw [← Int.cast_pow,intCast_im]
lemma qbn (z:Fp2 p):z=ofZMod z.re+ofZMod z.im*I:=by
 apply Fp2.ext <;> simp
def qa1:GaussianInt →+* Fp2 p :=
 Zsqrtd.lift ⟨I,by rw [← sq,Int.cast_neg,Int.cast_one]; exact I_sq (p:=p)⟩
@[simp] lemma ofGaussianInt_re (z:GaussianInt) :
  (qa1 (p:=p) z).re=(z.re:ZMod p):=by
 simp [qa1,Zsqrtd.lift]
@[simp] lemma ofGaussianInt_im (z:GaussianInt) :
  (qa1 (p:=p) z).im=(z.im:ZMod p):=by
 simp [qa1,Zsqrtd.lift]
def conj:Fp2 p →+* Fp2 p where
 toFun z:=⟨z.re,-z.im⟩
 map_one':=by apply Fp2.ext <;> simp
 map_mul' a b:=by apply Fp2.ext <;> simp; ring
 map_zero':=by apply Fp2.ext <;> simp
 map_add' a b:=by apply Fp2.ext; simp; simp [add_comm]
@[simp] lemma conj_re (z:Fp2 p):(conj z).re=z.re:=rfl
@[simp] lemma conj_im (z:Fp2 p):(conj z).im = -z.im:=rfl
@[simp] lemma conj_conj (z:Fp2 p):conj (conj z)=z:=by
 apply Fp2.ext <;> simp
@[simp] lemma conj_ofZMod (a:ZMod p):conj (ofZMod a)=ofZMod a:=by
 apply Fp2.ext <;> simp
@[simp] lemma conj_I:conj (I:Fp2 p) = -I:=by
 apply Fp2.ext <;> simp
lemma add_conj (z:Fp2 p):z+conj z=ofZMod (2*z.re):=by
 apply Fp2.ext <;> simp [two_mul]
def norm (z:Fp2 p):ZMod p:=z.re^2+z.im^2
@[simp] lemma norm_mk (a b:ZMod p):norm (⟨a,b⟩:Fp2 p)=a^2+b^2:=rfl
lemma mul_conj_eq_norm (z:Fp2 p):z*conj z=ofZMod (norm z):=by
 apply Fp2.ext <;> simp [norm] <;> ring
instance instAlgebra:Algebra (ZMod p) (Fp2 p) :=
 ofZMod.toAlgebra
instance instCharP [NeZero p]:CharP (Fp2 p) p where
 cast_eq_zero_iff n:=by
   constructor
   · intro h
     have hre:(n:ZMod p)=0:=by simpa using congrArg Fp2.re h
     exact (ZMod.natCast_eq_zero_iff n p).mp hre
   · intro h;apply Fp2.ext
     · simp [(ZMod.natCast_eq_zero_iff n p).mpr h]
     · simp
def qcw:Fp2 p ≃ ZMod p × ZMod p where
 toFun z:=(z.re,z.im)
 invFun ab:=⟨ab.1,ab.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance instFintype [NeZero p]:Fintype (Fp2 p) :=
 Fintype.ofEquiv (ZMod p × ZMod p) qcw.symm
lemma qc1 [Fact p.Prime] (hp4:p % 4=3) {z:Fp2 p} (hz:z≠0):norm z≠0:=by
 intro hnorm;unfold norm at hnorm
 by_cases him:z.im=0
 · rw [him,zero_pow two_ne_zero,add_zero,sq_eq_zero_iff] at hnorm;exact hz (Fp2.ext hnorm him)
 · have hsq:z.re^2 = -(z.im^2):=eq_neg_of_add_eq_zero_left hnorm;exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' him hsq hp4
instance instInv [Fact p.Prime]:Inv (Fp2 p) :=
 ⟨fun z=>⟨z.re*(norm z)⁻¹,-z.im*(norm z)⁻¹⟩⟩
lemma qc3 [Fact p.Prime] (z:Fp2 p):z⁻¹ = ⟨z.re*(norm z)⁻¹,-z.im*(norm z)⁻¹⟩:=rfl
instance instField [Fact p.Prime] [Fact (p % 4=3)]:Field (Fp2 p) where
 inv:=Inv.inv
 inv_zero:=by
   apply Fp2.ext <;> simp [qc3,norm]
 mul_inv_cancel z hz:=by
   have hn:norm z≠0:=qc1 Fact.out hz;apply Fp2.ext
   · simp only [mul_re,qc3,one_re]
     calc
       z.re*(z.re*(norm z)⁻¹)-z.im*(-z.im*(norm z)⁻¹)
           = (z.re^2+z.im^2)*(norm z)⁻¹ := by ring
       _=norm z*(norm z)⁻¹ := rfl
       _=1:=mul_inv_cancel₀ hn
   · simp only [mul_im,qc3,one_im];ring
 exists_pair_ne:=⟨0,1,by
   intro h;have:=congrArg Fp2.re h
   simp at this⟩
 nnqsmul:=_
 qsmul:=_
lemma I_pow_p (hp4:p % 4=3):(I:Fp2 p)^p = -I:=by
 have hdiv:4*(p/4)+3=p:=by omega
 rw [← hdiv,pow_add,pow_mul,qcs,one_pow,one_mul,I_pow_three]
theorem frobenius_eq_conj [Fact p.Prime] (hp4:p % 4=3) (z:Fp2 p):z^p=conj z:=by
 have:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
 conv_lhs=>rw [qbn z]
 rw [add_pow_char,mul_pow,← map_pow,← map_pow,ZMod.pow_card,ZMod.pow_card,I_pow_p hp4];apply Fp2.ext <;> simp
lemma qaN (w:Fp2 p):w^4+4=(w-⟨1,1⟩)*(w-⟨1,-1⟩)*(w-⟨-1,1⟩)*(w-⟨-1,-1⟩):=by
 apply Fp2.ext <;> simp [pow_succ] <;> ring
theorem eq_pm_one_pm_I_of_pow_four_eq_neg_four [Fact p.Prime] (hp4:p % 4=3) {w:Fp2 p} (hw:w^4 = -4):w=⟨1,1⟩\/w=⟨1,-1⟩\/w=⟨-1,1⟩\/w=⟨-1,-1⟩:=by
 have:Fact (p % 4=3):=⟨hp4⟩
 have h0:(w-⟨1,1⟩)*(w-⟨1,-1⟩)*(w-⟨-1,1⟩)*(w-⟨-1,-1⟩)=0:=by
   rw [← qaN,hw];ring
 rcases mul_eq_zero.mp h0 with h0 | h4
 · rcases mul_eq_zero.mp h0 with h0 | h3
   · rcases mul_eq_zero.mp h0 with h1 | h2
     · exact Or.inl (sub_eq_zero.mp h1)
     · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
   · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
 · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))
end Fp2
def qce (p : ℕ) (x y : ℤ):ZMod p :=
 (x:ZMod p)*(y:ZMod p)⁻¹
def s5 (p : ℕ) (x y : ℤ):Fp2 p :=
 ⟨0,qce p x y⟩
def uG (p : ℕ) (x y : ℤ):Fp2 p :=
 ⟨1,qce p x y⟩
def uO (p : ℕ) (x y : ℤ):Fp2 p :=
 ⟨1,-qce p x y⟩
lemma qbu {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):qce p x y^2 = -5:=by
 have hy0:(y:ZMod p)≠0:=qbP hp20 hxy
 have hzmod:(x:ZMod p)^2+5*(y:ZMod p)^2=0:=by
   have h0:((2*(p : ℤ) : ℤ):ZMod p)=((x^2+5*y^2 : ℤ):ZMod p) :=
     congrArg (Int.cast : ℤ → ZMod p) hxy
   push_cast at h0;rw [ZMod.natCast_self,mul_zero] at h0;exact h0.symm
 have hx2:(x:ZMod p)^2 = -5*(y:ZMod p)^2:=by
   linear_combination hzmod
 unfold qce;rw [mul_pow,hx2]
 calc
   -5*(y:ZMod p)^2*((y:ZMod p)⁻¹)^2 = -5*((y:ZMod p)*(y:ZMod p)⁻¹)^2:=by
     ring
   _ = -5*1^2:=by rw [mul_inv_cancel₀ hy0]
   _ = -5:=by ring
lemma s5_sq {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):s5 p x y^2=5:=by
 have ht:=qbu hp20 hxy;apply Fp2.ext
 · simp only [sq,Fp2.mul_re,Fp2.ofNat_re,s5];linear_combination -ht
 · simp [sq,s5]
lemma qcy {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) (x y : ℤ):s5 p x y^p = -(s5 p x y):=by
 rw [Fp2.frobenius_eq_conj (uN hp20)];apply Fp2.ext <;> simp [s5]
lemma qaX (p : ℕ) (x y : ℤ):uO p x y=Fp2.conj (uG p x y):=rfl
lemma qbl (p : ℕ) (x y : ℤ):uG p x y=1+s5 p x y:=by
 apply Fp2.ext <;> simp [uG,s5]
lemma qcD {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):uG p x y^2=2*uG p x y+4:=by
 have ht:=qbu hp20 hxy;apply Fp2.ext
 · simp only [sq,Fp2.mul_re,Fp2.add_re,Fp2.ofNat_re,Fp2.ofNat_im,uG];linear_combination -ht
 · simp only [sq,Fp2.mul_im,Fp2.add_im,Fp2.ofNat_re,Fp2.ofNat_im,uG];ring
lemma qch {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):uO p x y^2=2*uO p x y+4:=by
 have ht:=qbu hp20 hxy;apply Fp2.ext
 · simp only [sq,Fp2.mul_re,Fp2.add_re,Fp2.ofNat_re,Fp2.ofNat_im,uO];linear_combination -ht
 · simp only [sq,Fp2.mul_im,Fp2.add_im,Fp2.ofNat_re,Fp2.ofNat_im,uO];ring
lemma qbt {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):uG p x y*uO p x y = -4:=by
 have ht:=qbu hp20 hxy;apply Fp2.ext
 · simp only [Fp2.mul_re,Fp2.neg_re,Fp2.ofNat_re,uG,uO];linear_combination ht
 · simp only [Fp2.mul_im,Fp2.neg_im,Fp2.ofNat_im,uG,uO];ring
lemma qcg {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) (x y : ℤ):uG p x y^p=uO p x y:=by
 rw [Fp2.frobenius_eq_conj (uN hp20),← qaX]
lemma qbx {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):uG p x y^(p+1) = -4:=by
 rw [pow_succ,qcg hp20,mul_comm,qbt hp20 hxy]
lemma qba {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):(uG p x y^((p+1)/4))^4 = -4:=by
 rw [← pow_mul,mul_comm,qbW hp20,qbx hp20 hxy]
lemma qbI {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):uG p x y^((p+1)/4)=⟨1,1⟩\/uG p x y^((p+1)/4)=⟨1,-1⟩\/uG p x y^((p+1)/4)=⟨-1,1⟩\/uG p x y^((p+1)/4)=⟨-1,-1⟩ :=
 Fp2.eq_pm_one_pm_I_of_pow_four_eq_neg_four (uN hp20)
  (qba hp20 hxy)
theorem qbD {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2) (n : ℕ):Fp2.ofZMod ((2:ZMod p)^n*(lucas n:ZMod p))=uG p x y^n+uO p x y^n:=by
 induction n using Nat.twoStepInduction with
 | zero =>
   apply Fp2.ext <;> simp [lucas]; ring
 | one =>
   apply Fp2.ext <;> simp [lucas,uG,uO]; ring
 | more m ih0 ih1 =>
   have hg2:=qcD hp20 hxy;have hgb2:=qch hp20 hxy;have hl:lucas (m+2)=lucas (m+1)+lucas m:=rfl;rw [hl,Int.cast_add]
   calc
     Fp2.ofZMod ((2:ZMod p)^(m+2)*((lucas (m+1):ZMod p)+(lucas m:ZMod p)))
         = 2*Fp2.ofZMod ((2:ZMod p)^(m+1)*(lucas (m+1):ZMod p)) +
             4*Fp2.ofZMod ((2:ZMod p)^m*(lucas m:ZMod p)):=by
           apply Fp2.ext <;> simp [pow_succ]; ring
     _=2*(uG p x y^(m+1)+uO p x y^(m+1)) +
           4*(uG p x y^m+uO p x y^m):=by rw [ih1,ih0]
     _=(2*uG p x y+4)*uG p x y^m +
           (2*uO p x y+4)*uO p x y^m:=by
           rw [pow_succ' (uG p x y),pow_succ' (uO p x y)]; ring
     _=uG p x y^2*uG p x y^m+uO p x y^2*uO p x y^m:=by
           rw [← hg2,← hgb2]
     _=uG p x y^(m+2)+uO p x y^(m+2):=by
           rw [← pow_add,← pow_add,add_comm 2 m]
theorem qcr {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2):(lucas ((p+1)/4):ZMod p)=(uG p x y^((p+1)/4)).re*(-2:ZMod p)^((p+1)/4):=by
 set k:=(p+1)/4;have h2:(2:ZMod p)≠0:=tW hp20
 have hre:(2:ZMod p)^k*(lucas k:ZMod p)=2*(uG p x y^k).re:=by
   have h:=congrArg Fp2.re (qbD hp20 hxy k);rw [qaX,← map_pow,Fp2.add_conj,Fp2.ofZMod_re,Fp2.ofZMod_re] at h;exact h
 have hmul:2*(lucas k:ZMod p)=2*((uG p x y^k).re*(-2:ZMod p)^k):=by
   calc
     2*(lucas k:ZMod p)
         = ((2:ZMod p)^k*(-2:ZMod p)^k)*(lucas k:ZMod p):=by
           rw [qah hp20]
     _=(-2:ZMod p)^k*((2:ZMod p)^k*(lucas k:ZMod p)):=by ring
     _=(-2:ZMod p)^k*(2*(uG p x y^k).re):=by rw [hre]
     _=2*((uG p x y^k).re*(-2:ZMod p)^k):=by ring
 exact mul_left_cancel₀ h2 hmul
theorem qbs {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7)
   {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2) :
   (let k:=(p+1)/4
    if (y ≡ ((p : ℤ)-1)/2 [ZMOD 8]\/y ≡ -(((p : ℤ)-1)/2) [ZMOD 8]) then
      lucas k ≡ (-2 : ℤ)^k [ZMOD (p : ℤ)]
    else
      lucas k ≡ -((-2 : ℤ)^k) [ZMOD (p : ℤ)]) ↔
     (uG p x y^((p+1)/4)).re=tu p y:=by
 dsimp only;set k:=(p+1)/4;have hlk:=qcr hp20 hxy
 have h1:(-2:ZMod p)^k≠0:=by
   apply pow_ne_zero;intro h0;exact tW hp20 (neg_eq_zero.mp h0)
 unfold tu;split_ifs with hcond
 · rw [← ZMod.intCast_eq_intCast_iff];push_cast;rw [hlk]
   constructor
   · intro h
     have h':(uG p x y^k).re*(-2:ZMod p)^k=1*(-2:ZMod p)^k:=by
       simpa using h
     exact mul_right_cancel₀ h1 h'
   · intro h;rw [h,one_mul]
 · rw [← ZMod.intCast_eq_intCast_iff];push_cast;rw [hlk]
   constructor
   · intro h
     have h':(uG p x y^k).re*(-2:ZMod p)^k=(-1)*(-2:ZMod p)^k:=by
       simpa using h
     exact mul_right_cancel₀ h1 h'
   · intro h;rw [h,neg_one_mul]
theorem qc9
  (hsign : ∀ (p : ℕ) [Fact p.Prime],(p % 20=3\/p % 20=7) → ∀ (x y : ℤ),2*(p : ℤ)=x^2+5*y^2->(uG p x y^((p+1)/4)).re=tu p y) :
  ∀ (p : ℕ),p.Prime->(p % 20=3\/p % 20=7) →
   ∀ (x y : ℤ),2*(p : ℤ)=x^2+5*y^2 →
    let k:=(p+1)/4
    if (y ≡ ((p : ℤ)-1)/2 [ZMOD 8]\/y ≡ -(((p : ℤ)-1)/2) [ZMOD 8]) then
     lucas k ≡ (-2 : ℤ)^k [ZMOD (p : ℤ)]
    else
     lucas k ≡ -((-2 : ℤ)^k) [ZMOD (p : ℤ)]:=by
 intro p hp hp20 x y hxy;have:Fact p.Prime:=⟨hp⟩;exact (qbs hp20 hxy).mpr (hsign p hp20 x y hxy)
lemma qay {x y : ℤ} (hxy:2*(3 : ℤ)=x^2+5*y^2):(uG 3 x y^((3+1)/4)).re=tu 3 y:=by
 have hy:y=1\/y = -1:=by
   have hle:y^2<=1:=by nlinarith
   have hne:y≠0:=by
     intro h0;rw [h0] at hxy
     have:x^2=6:=by linarith
     have hx2:x ≤ -3\/x = -2\/x = -1\/x=0\/x=1\/x=2\/3<=x:=by omega
     rcases hx2 with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith
   have:y ≤ -2\/y = -1\/y=1\/2<=y:=by omega
   rcases this with h | rfl | rfl | h
   · exfalso; nlinarith
   · exact Or.inr rfl
   · exact Or.inl rfl
   · exfalso; nlinarith
 have hcond :
     y ≡ (((3 : ℕ) : ℤ)-1)/2 [ZMOD 8]\/y ≡ -((((3 : ℕ) : ℤ)-1)/2) [ZMOD 8]:=by
   simp only [Int.ModEq]
   rcases hy with rfl | rfl <;> omega
 unfold tu;rw [if_pos hcond];simp [uG]
theorem qb9
   (hsign : ∀ (p : ℕ) [Fact p.Prime],3 < p->(p % 20=3\/p % 20=7) → ∀ (x y : ℤ),2*(p : ℤ)=x^2+5*y^2->(uG p x y^((p+1)/4)).re=tu p y) :
   ∀ (p : ℕ),p.Prime->(p % 20=3\/p % 20=7) →
     ∀ (x y : ℤ),2*(p : ℤ)=x^2+5*y^2 →
       let k:=(p+1)/4
       if (y ≡ ((p : ℤ)-1)/2 [ZMOD 8]\/y ≡ -(((p : ℤ)-1)/2) [ZMOD 8]) then
         lucas k ≡ (-2 : ℤ)^k [ZMOD (p : ℤ)]
       else
         lucas k ≡ -((-2 : ℤ)^k) [ZMOD (p : ℤ)]:=by
 apply qc9;intro p _ hp20 x y hxy
 rcases eq_or_lt_of_le (qcd hp20) with rfl | hgt
 · exact qay hxy
 · exact hsign p hgt hp20 x y hxy
end E0
namespace CM
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open AddMonoidHom (comp_apply id_apply zsmul_apply)
lemma n4 {K:Type*} [Field K] (t:(2:K)≠0):(4:K)≠0:=by rw [show (4:K)=2^2 by norm_num];exact pow_ne_zero 2 t
lemma n6 {K:Type*} [Field K] (t:(2:K)≠0) (o:(3:K)≠0):(6:K)≠0:=by rw [show (6:K)=2*3 by norm_num];exact mul_ne_zero t o
lemma n8 {K:Type*} [Field K] (t:(2:K)≠0):(8:K)≠0:=by rw [show (8:K)=2^3 by norm_num];exact pow_ne_zero 3 t
lemma n9 {K:Type*} [Field K] (o:(3:K)≠0):(9:K)≠0:=by rw [show (9:K)=3^2 by norm_num];exact pow_ne_zero 2 o
lemma N2 {K:Type*} [Field K] (t:(2:K)≠0):(16:K)≠0:=by rw [show (16:K)=2^4 by norm_num];exact pow_ne_zero 4 t
noncomputable section
def curveAB (K:Type*) [CommRing K] (A B:K):WeierstrassCurve K where
 a₁:=0
 a₂:=A
 a₃:=0
 a₄:=B
 a₆:=0
section CurveABBasic
variable {K:Type*} [CommRing K] (A B:K)
@[simp] lemma f7:(curveAB K A B).a₁=0:=rfl
@[simp] lemma f8:(curveAB K A B).a₂=A:=rfl
@[simp] lemma D9:(curveAB K A B).a₃=0:=rfl
@[simp] lemma n0:(curveAB K A B).a₄=B:=rfl
@[simp] lemma E0:(curveAB K A B).a₆=0:=rfl
@[simp] lemma b4 (x y:K):(curveAB K A B).toAffine.negY x y = -y:=by
 simp [negY]
lemma F6:(curveAB K A B).Δ=16*B^2*(A^2-4*B):=by
 simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,f7,f8,D9,n0,E0];ring
lemma g6 (x y:K):(curveAB K A B).toAffine.Equation x y↔y^2=x^3+A*x^2+B*x:=by
 rw [equation_iff];simp
end CurveABBasic
section CurveABField
variable {K:Type*} [Field K] [DecidableEq K]
omit [DecidableEq K] in
lemma y3 {A B:K} (t:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):(curveAB K A B).Δ≠0:=by
 rw [F6];have a:=N2 t;exact mul_ne_zero (mul_ne_zero a (pow_ne_zero 2 hB)) hD
omit [DecidableEq K] in
lemma a8 {A B x y:K} (t:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):(curveAB K A B).toAffine.Nonsingular x y↔y^2=x^3+A*x^2+B*x:=by
 rw [<- equation_iff_nonsingular_of_Δ_ne_zero (y3 t hB hD),g6]
omit [DecidableEq K] in
lemma g4 {A B:K} (hB:B≠0):(curveAB K A B).toAffine.Nonsingular 0 0:=by
 rw [nonsingular_zero];exact ⟨rfl,Or.inr hB⟩
def l3 (A B:K) (hB:B≠0):(curveAB K A B).toAffine.Point :=
 .some 0 0 (g4 hB)
lemma s2 {A B:K} (hB:B≠0):l3 A B hB+l3 A B hB=0 :=
 Point.add_of_Y_eq rfl (by simp)
omit [DecidableEq K] in
lemma B3 {A B:K} (hB:B≠0) : -l3 A B hB=l3 A B hB:=by
 simp [l3]
lemma t8 {A B x y:K} (t:(2:K)≠0) (h:(curveAB K A B).toAffine.Nonsingular x y):(2 : ℤ)•(Point.some x y h)=0↔y=0:=by
 classical
 rw [two_zsmul];constructor
 · intro hadd
   by_cases hy:y=(curveAB K A B).toAffine.negY x y
   · simp only [b4] at hy
     have a:(2:K)*y=0:=by linear_combination hy
     exact (mul_eq_zero.mp a).resolve_left t
   · rw [Point.add_self_of_Y_ne hy] at hadd;exact (Point.some_ne_zero _ hadd).elim
 · intro hy;exact Point.add_of_Y_eq rfl (by simp [hy])
lemma v1 {A B x y:K} (t:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (h:(curveAB K A B).toAffine.Nonsingular x y) (hx:x≠0):∃ h':(curveAB K A B).toAffine.Nonsingular (B/x) (-B*y/x^2),Point.some x y h+l3 A B hB = .some (B/x) (-B*y/x^2) h':=by
 have a:y^2=x^3+A*x^2+B*x:=(a8 t hB hD).mp h;have b:=Point.add_of_X_ne (W:=(curveAB K A B).toAffine)
  (h₁:=h) (h₂:=g4 hB) hx
 have e:(curveAB K A B).toAffine.addX x 0 ((curveAB K A B).toAffine.slope x 0 y 0)=B/x:=by
  rw [slope_of_X_ne hx];simp only [addX,f7,f8,sub_zero];field_simp [hx];linear_combination a
 have g:(curveAB K A B).toAffine.addY x 0 y ((curveAB K A B).toAffine.slope x 0 y 0) = -B*y/x^2:=by
  rw [addY,negAddY,e,slope_of_X_ne hx];simp only [b4,sub_zero];field_simp [hx];ring
 have c:(curveAB K A B).toAffine.Nonsingular (B/x) (-B*y/x^2):=by
  rw [a8 t hB hD];field_simp [hx,hB];linear_combination a
 refine ⟨c,?_⟩;change Point.some x y h + .some 0 0 (g4 hB)=_;rw [b];congr 1
lemma q5 (A B:K) (t:(2:K)≠0):{P:(curveAB K A B).toAffine.Point | (2 : ℤ)•P=0}.Finite:=by
 let : ∀ x:K,Decidable ((curveAB K A B).toAffine.Nonsingular x 0) :=
  fun _=>Classical.propDecidable _
 let f:K[X]:=X^3+C A*X^2+C B*X
 have b:f≠0:=by
  intro h0;have c:=congr_arg (fun p:K[X]=>p.coeff 3) h0;simp [f] at c
 let S:Set (curveAB K A B).toAffine.Point :=
  {0}∪(fun x:K=>if h:(curveAB K A B).toAffine.Nonsingular x 0 then Point.some x 0 h else 0) '' (f.roots.toFinset:Set K)
 have e:S.Finite:=(Set.finite_singleton 0).union ((Finset.finite_toSet _).image _);refine e.subset ?_;intro P hP
 cases P with
 | zero=>exact Or.inl rfl
 | some x y h =>
  have g:y=0:=(t8 t h).mp hP;subst g;right;refine ⟨x,?_,by simp [h]⟩;rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots b,IsRoot];have a:=(g6 A B x 0).mp h.1;simp only [f,eval_add,eval_mul,eval_pow,eval_X,eval_C];linear_combination -a
lemma j0 (A B:K) (t:(2:K)≠0) (C:(curveAB K A B).toAffine.Point):{R:(curveAB K A B).toAffine.Point | (2 : ℤ)•R=C}.Finite:=by
 by_cases hne:{R:(curveAB K A B).toAffine.Point | (2 : ℤ)•R=C}.Nonempty
 · rcases hne with ⟨K7,M3⟩
   have a:{R:(curveAB K A B).toAffine.Point | (2 : ℤ)•R=C} ⊆
    (fun T=>T+K7) '' {T:(curveAB K A B).toAffine.Point | (2 : ℤ)•T=0}:=by
    intro R hR;refine ⟨R-K7,?_,sub_add_cancel R K7⟩;change (2 : ℤ)•(R-K7)=0;rw [smul_sub,hR,M3,sub_self]
   exact ((q5 A B t).image _).subset a
 · rw [Set.not_nonempty_iff_eq_empty] at hne;rw [hne];exact Set.finite_empty
omit [DecidableEq K] in
lemma j7 [IsAlgClosed K]:Infinite K:=by
 refine Infinite.of_not_fintype fun hfin => ?_
 classical
 let p:K[X]:=(∏ a:K,(X-C a))+1
 have g:p.degree≠0:=by
  have b:(∏ a:K,(X-C a)).Monic :=
   monic_prod_of_monic _ _ (fun a _=>monic_X_sub_C a)
  have e:0 < Fintype.card K:=Fintype.card_pos
  have c:(∏ a:K,(X-C a)).natDegree=Fintype.card K:=by
   rw [natDegree_prod_of_monic _ _ (fun a _=>monic_X_sub_C a)];simp
  have k:(1:K[X]).degree < (∏ a:K,(X-C a)).degree:=by
   rw [degree_one,degree_eq_natDegree b.ne_zero,c];exact WithBot.coe_lt_coe.mpr e
  rw [degree_add_eq_left_of_degree_lt k,degree_eq_natDegree b.ne_zero,c];exact ne_of_gt (WithBot.coe_lt_coe.mpr e)
 obtain ⟨r,hr⟩:=IsAlgClosed.exists_root p g;rw [IsRoot,eval_add,eval_prod,eval_one] at hr
 have i : ∏ a:K,(X-C a).eval r=0 :=
  Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
 rw [i,zero_add] at hr;exact one_ne_zero hr
omit [DecidableEq K] in
lemma i4 [IsAlgClosed K] {A B:K} (t:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):Infinite (curveAB K A B).toAffine.Point:=by
 have:Infinite K:=j7
 have a:∀ x:K,∃ y:K,(curveAB K A B).toAffine.Nonsingular x y:=fun x=>by
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_eq_mul_self (x^3+A*x^2+B*x);refine ⟨y,(a8 t hB hD).mpr ?_⟩;rw [sq,<- hy]
 let f:K->(curveAB K A B).toAffine.Point:=fun x =>
  .some x (Classical.choose (a x)) (Classical.choose_spec (a x))
 have b:Function.Injective f:=by
  intro I b6 h;exact (Point.some.inj h).1
 exact Infinite.of_injective f b
def d6 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {F D:K} {O N:L} (hA:f F=O) (hB:f D=N):(curveAB K F D).toAffine.Point →+ (curveAB L O N).toAffine.Point:=by
 have a:(curveAB K F D).map f=curveAB L O N:=by
  ext <;> simp [WeierstrassCurve.map,curveAB,hA,hB]
 refine
  { toFun:=fun P=>match P with
     | 0=>0
     | .some x y h =>
      .some (f x) (f y) (by
       rw [<- a]
       exact ((curveAB K F D).toAffine.map_nonsingular f.injective x y).mpr h)
    map_zero':=rfl
    map_add' := ?_ }
 intro P Q
 rcases P with _ | ⟨I,d5,h₁⟩ <;> rcases Q with _ | ⟨b6,d9,h₂⟩
 · rfl
 · rfl
 · rfl
 · by_cases hxy:I=b6 /\ d5=(curveAB K F D).toAffine.negY b6 d9
   · rw [Point.add_of_Y_eq hxy.1 hxy.2]
     have b:f I=f b6 /\ f d5=(curveAB L O N).toAffine.negY (f b6) (f d9):=by
      refine ⟨congr_arg f hxy.1,?_⟩;rw [hxy.2,b4,b4,map_neg]
     exact (Point.add_of_Y_eq b.1 b.2).symm
   · have b:¬(f I=f b6 /\ f d5=(curveAB L O N).toAffine.negY (f b6) (f d9)):=by
      intro h';apply hxy;refine ⟨f.injective h'.1,f.injective ?_⟩;rw [b4,map_neg,<- b4 (A:=O) (B:=N) (f b6) (f d9)];exact h'.2
     rw [Point.add_some hxy,Point.add_some b]
     have c:(curveAB L O N).toAffine.slope (f I) (f b6) (f d5) (f d9)=f ((curveAB K F D).toAffine.slope I b6 d5 d9):=by
      rw [<- a];exact map_slope f I b6 d5 d9
     have e:(curveAB L O N).toAffine.addX (f I) (f b6)
      ((curveAB L O N).toAffine.slope (f I) (f b6) (f d5) (f d9)) =
      f ((curveAB K F D).toAffine.addX I b6 ((curveAB K F D).toAffine.slope I b6 d5 d9)):=by
      rw [c,<- a];exact map_addX f I b6 _
     have g:(curveAB L O N).toAffine.addY (f I) (f b6) (f d5)
      ((curveAB L O N).toAffine.slope (f I) (f b6) (f d5) (f d9)) =
      f ((curveAB K F D).toAffine.addY I b6 d5 ((curveAB K F D).toAffine.slope I b6 d5 d9)):=by
      rw [c,<- a];exact map_addY f I d5 b6 _
     dsimp only;rw [Point.some.injEq];exact ⟨e.symm,g.symm⟩
lemma g7 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {F D:K} {O N:L} (hA:f F=O) (hB:f D=N):Function.Injective (d6 f hA hB):=by
 rintro (_ | ⟨I,d5,h₁⟩) (_ | ⟨b6,d9,h₂⟩) h
 · rfl
 · cases h
 · cases h
 · have a:=Point.some.inj h;congr 1
   · exact f.injective a.1
   · exact f.injective a.2
lemma l0 {A B I d5 b6 d9 i5 p4 M C:K} {h₁:(curveAB K A B).toAffine.Nonsingular I d5} {h₂:(curveAB K A B).toAffine.Nonsingular b6 d9} {L5:(curveAB K A B).toAffine.Nonsingular i5 p4} (h12:I≠b6) (h13:I≠i5) (h23:b6≠i5) (w5:d5=M*I+C) (A6:d9=M*b6+C) (A7:p4=M*i5+C):Point.some I d5 h₁+Point.some b6 d9 h₂+Point.some i5 p4 L5=0:=by
 classical
 have e:(curveAB K A B).toAffine.slope I b6 d5 d9=M:=by
  rw [slope_of_X_ne h12,w5,A6];field_simp [sub_ne_zero.mpr h12];ring
 have a:∀ x y,(curveAB K A B).toAffine.Equation x y->y=M*x+C->x^3+(A-M^2)*x^2+(B-2*M*C)*x-C^2=0:=by
  intro x y heq hl;rw [g6] at heq;linear_combination -heq+(y+M*x+C)*hl
 have y1:=a I d5 h₁.1 w5;have C2:=a b6 d9 h₂.1 A6;have C3:=a i5 p4 L5.1 A7;have g:I-b6≠0:=sub_ne_zero.mpr h12;have i:I-i5≠0:=sub_ne_zero.mpr h13;have k:b6-i5≠0:=sub_ne_zero.mpr h23
 have b:I^2+I*b6+b6^2+(A-M^2)*(I+b6)+(B-2*M*C)=0:=by
  apply mul_left_cancel₀ g;linear_combination y1-C2
 have c:I^2+I*i5+i5^2+(A-M^2)*(I+i5)+(B-2*M*C)=0:=by
  apply mul_left_cancel₀ i;linear_combination y1-C3
 have m:I+b6+i5=M^2-A:=by
  apply mul_left_cancel₀ k;linear_combination b-c
 have n:(curveAB K A B).toAffine.addX I b6 ((curveAB K A B).toAffine.slope I b6 d5 d9)=i5:=by
  rw [e];simp only [addX,f7,f8];linear_combination -m
 have p:(curveAB K A B).toAffine.addY I b6 d5 ((curveAB K A B).toAffine.slope I b6 d5 d9) = -p4:=by
  rw [addY,negAddY,n,e,b4,w5,A7];ring
 rw [Point.add_of_X_ne h12];exact Point.add_of_Y_eq n (by rw [p,b4])
lemma u7 {A B I d5 b6 d9 i5 p4:K} {h₁:(curveAB K A B).toAffine.Nonsingular I d5} {h₂:(curveAB K A B).toAffine.Nonsingular b6 d9} {L5:(curveAB K A B).toAffine.Nonsingular i5 p4} (h12:I≠b6) (h13:I≠i5) (h23:b6≠i5) (hcol:(d9-d5)*(i5-I)=(p4-d5)*(b6-I)):Point.some I d5 h₁+Point.some b6 d9 h₂+Point.some i5 p4 L5=0:=by
 let M:K:=(d9-d5)/(b6-I);let C:K:=d5-M*I;have a:b6-I≠0:=sub_ne_zero.mpr h12.symm;refine l0 h12 h13 h23 (M:=M) (C:=C) ?_ ?_ ?_
 · simp [C]
 · simp only [C,M];field_simp [a];ring
 · simp only [C,M];field_simp [a];linear_combination -hcol
lemma q6 {n5 J4:Type*} [AddCommGroup n5] [AddCommGroup J4] [Infinite n5] (h2fin:∀ C:n5,{R:n5 | (2 : ℤ)•R=C}.Finite) (K_ker:Finset n5) (_hK0:(0:n5)∈K_ker) (hKneg:∀ k∈K_ker,-k∈K_ker) (_hKadd:∀ H2∈K_ker,∀ H3∈K_ker,H2+H3∈K_ker) (φ:n5->J4) (C5:∀ k∈K_ker,φ k=0) (w7:∀ P,φ (-P) = -φ P) (r8:∀ P,∀ k∈K_ker,φ (P+k) = φ P) (hgen:∀ d2 d1:n5,d2∉K_ker->d1∉K_ker->d2+d1∉K_ker->(∀ k∈K_ker,d2≠d1+k /\ d2 ≠ -d1+k)->(∀ k∈K_ker,d2 ≠ -(d2+d1)+k /\ d2≠(d2+d1)+k)->(∀ k∈K_ker,d1 ≠ -(d2+d1)+k /\ d1≠(d2+d1)+k) -> φ (d2+d1) = φ d2 + φ d1):∀ d2 d1:n5,φ (d2+d1) = φ d2 + φ d1:=by
 intro d2 d1
 by_cases h1:d2∈K_ker
 · rw [add_comm,r8 d1 d2 h1,C5 d2 h1,zero_add]
 by_cases t:d1∈K_ker
 · rw [r8 d2 d1 t,C5 d1 t,add_zero]
 by_cases h12:d2+d1∈K_ker
 · have kj:d1 = -d2+(d2+d1):=by abel
   rw [C5 _ h12,kj,r8 (-d2) _ h12,w7,add_neg_cancel]
 let shiftSet (X:n5):Set n5:=(fun k=>X+k) '' (K_ker:Set n5);have g:∀ X:n5,(shiftSet X).Finite:=fun X=>(Finset.finite_toSet K_ker).image _;let dblSet (X:n5):Set n5 := ⋃ k∈(K_ker:Set n5),{R:n5 | (2 : ℤ)•R=X+k}
 have n:∀ X:n5,(dblSet X).Finite:=fun X =>
  (Finset.finite_toSet K_ker).biUnion fun k _=>h2fin (X+k)
 let r:Set n5 :=
  shiftSet 0∪shiftSet (-d2)∪shiftSet d1 ∪
  shiftSet d2∪shiftSet (-d1) ∪
  shiftSet (-(2 : ℤ)•d2)∪shiftSet ((2 : ℤ)•d1) ∪
  shiftSet (-d2-(d2+d1))∪shiftSet ((d2+d1)-d2) ∪
  shiftSet (d1+(d2+d1))∪shiftSet (d1-(d2+d1)) ∪
  dblSet (-d2)∪dblSet d1∪dblSet (d1-d2)
 have p:r.Finite:=by
  repeat apply Set.Finite.union
  all_goals first | apply g | apply n
 have q:r≠Set.univ:=fun h =>
  Set.infinite_univ (h ▸ p)
 obtain ⟨R,hR⟩:∃ R:n5,R∉r:=by
  by_contra hall
  push Not at hall
  exact q (Set.eq_univ_iff_forall.mpr hall)
 simp only [r,Set.mem_union,not_or] at hR;rcases hR with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR_0,hR_nP1⟩,hR_P2⟩,hR_P1⟩,hR_nP2⟩,hR_n2P1⟩,hR_2P2⟩,hR_s1⟩,hR_s2⟩,hR_s3⟩,hR_s4⟩,hR_d1⟩,hR_d2⟩,hR_d3⟩;have i:R∉K_ker:=fun hk=>hR_0 ⟨R,hk,zero_add R⟩
 have b:d2+R∉K_ker:=fun hk=>hR_nP1 ⟨d2+R,hk,by abel⟩
 have c:d1+(-R)∉K_ker:=fun hk=>hR_P2 ⟨-(d1+(-R)),hKneg _ hk,by abel⟩
 have m : -R∉K_ker:=fun hk=>i (by simpa using hKneg _ hk)
 have s : φ (d2+R) = φ d2 + φ R:=by
  refine hgen d2 R h1 i b ?_ ?_ ?_
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_P1 ⟨-k,hKneg _ hk,eq_of_sub_eq_zero (by
       have:d2 + -k-R=d2-(R+k):=by abel
       rw [this,heq,sub_self])⟩
    · intro heq
      exact hR_nP1 ⟨k,hk,eq_of_sub_eq_zero (by
       have : -d2+k-R=(-R+k)-d2:=by abel
       rw [this,<- heq,sub_self])⟩
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_n2P1 ⟨k,hk,by
       dsimp only;rw [neg_zsmul,two_zsmul];have e:(-(d2+R)+k)-d2=0:=sub_eq_zero.mpr heq.symm
       exact eq_of_sub_eq_zero (by
        have : -(d2+d2)+k-R=(-(d2+R)+k)-d2:=by abel
        rw [this,e])⟩
    · intro heq
      exact hR_0 ⟨-k,hKneg _ hk,by
       have e:d2-(d2+R+k)=0:=sub_eq_zero.mpr heq
       exact eq_of_sub_eq_zero (by
        have:(0:n5) + -k-R=d2-(d2+R+k):=by abel
        rw [this,e])⟩
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_d1 (Set.mem_biUnion hk (show (2 : ℤ)•R = -d2+k by
       rw [two_zsmul];have e:R-(-(d2+R)+k)=0:=sub_eq_zero.mpr heq
       exact eq_of_sub_eq_zero (by
        have:R+R-(-d2+k)=R-(-(d2+R)+k):=by abel
        rw [this,e])))
    · intro heq;have e:(d2+R+k)-R=0:=sub_eq_zero.mpr heq.symm
      have y:d2 = -k:=eq_of_sub_eq_zero (by
       have:d2 - -k=(d2+R+k)-R:=by abel
       rw [this,e])
      exact h1 (y ▸ hKneg _ hk)
 have u : φ (d1+(-R)) = φ d1 + φ (-R):=by
  refine hgen d1 (-R) t m c ?_ ?_ ?_
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_nP2 ⟨k,hk,by
       have e:(-R+k)-d1=0:=sub_eq_zero.mpr heq.symm
       exact eq_of_sub_eq_zero (by
        have : -d1+k-R=(-R+k)-d1:=by abel
        rw [this,e])⟩
    · intro heq
      exact hR_P2 ⟨-k,hKneg _ hk,by
       rw [neg_neg] at heq;have e:d1-(R+k)=0:=sub_eq_zero.mpr heq
       exact eq_of_sub_eq_zero (by
        have:d1 + -k-R=d1-(R+k):=by abel
        rw [this,e])⟩
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_2P2 ⟨-k,hKneg _ hk,by
       dsimp only;rw [two_zsmul];have e:d1-(-(d1 + -R)+k)=0:=sub_eq_zero.mpr heq
       exact eq_of_sub_eq_zero (by
        have:d1+d1 + -k-R=d1-(-(d1 + -R)+k):=by abel
        rw [this,e])⟩
    · intro heq
      exact hR_0 ⟨k,hk,by
       have e:(d1 + -R+k)-d1=0:=sub_eq_zero.mpr heq.symm
       exact eq_of_sub_eq_zero (by
        have:(0:n5)+k-R=(d1 + -R+k)-d1:=by abel
        rw [this,e])⟩
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_d2 (Set.mem_biUnion (hKneg _ hk) (show (2 : ℤ)•R=d1 + -k by
       rw [two_zsmul];have e:(-(d1 + -R)+k)-(-R)=0:=sub_eq_zero.mpr heq.symm
       exact eq_of_sub_eq_zero (by
        have:R+R-(d1 + -k)=(-(d1 + -R)+k)-(-R):=by abel
        rw [this,e])))
    · intro heq;have e:(d1 + -R+k)-(-R)=0:=sub_eq_zero.mpr heq.symm
      have ki:d1 = -k:=eq_of_sub_eq_zero (by
       have:d1 - -k=(d1 + -R+k)-(-R):=by abel
       rw [this,e])
      exact t (ki ▸ hKneg _ hk)
 have a:(d2+R)+(d1+(-R))=d2+d1:=by abel
 have v : φ ((d2+R)+(d1+(-R))) = φ (d2+R) + φ (d1+(-R)):=by
  refine hgen (d2+R) (d1+(-R)) b c (a.symm ▸ h12) ?_ ?_ ?_
  · intro k hk;refine ⟨?_,?_⟩
    · intro heq
      exact hR_d3 (Set.mem_biUnion hk (show (2 : ℤ)•R=(d1-d2)+k by
       rw [two_zsmul]
       exact eq_of_sub_eq_zero (by
        have:R+R-(d1-d2+k)=(d2+R)-(d1 + -R+k):=by abel
        rw [this,heq,sub_self])))
    · intro heq
      have x:d2+d1=k:=eq_of_sub_eq_zero (by
       have:d2+d1-k=(d2+R)-(-(d1 + -R)+k):=by abel
       rw [this,heq,sub_self])
      exact h12 (x ▸ hk)
  · intro k hk;rw [a];refine ⟨?_,?_⟩
    · intro heq
      exact hR_s1 ⟨k,hk,eq_of_sub_eq_zero (by
       have : -d2-(d2+d1)+k-R=(-(d2+d1)+k)-(d2+R):=by abel
       rw [this,heq,sub_self])⟩
    · intro heq
      exact hR_s2 ⟨k,hk,eq_of_sub_eq_zero (by
       have:(d2+d1)-d2+k-R=(d2+d1+k)-(d2+R):=by abel
       rw [this,heq,sub_self])⟩
  · intro k hk;rw [a];refine ⟨?_,?_⟩
    · intro heq
      exact hR_s3 ⟨-k,hKneg _ hk,eq_of_sub_eq_zero (by
       have:d1+(d2+d1) + -k-R=(d1 + -R)-(-(d2+d1)+k):=by abel
       rw [this,heq,sub_self])⟩
    · intro heq
      exact hR_s4 ⟨-k,hKneg _ hk,eq_of_sub_eq_zero (by
       have:d1-(d2+d1) + -k-R=(d1 + -R)-((d2+d1)+k):=by abel
       rw [this,heq,sub_self])⟩
 rw [<- a,v,s,u,w7];abel
lemma j1 {n5 J4:Type*} [AddCommGroup n5] [AddCommGroup J4] [Infinite n5] {S:Set n5} (hS:S.Finite) (h:n5 →+ J4) (hvan:∀ P,P∉S->h P=0):h=0:=by
 ext P;have a:(S∪(fun Q=>Q-P) '' S).Finite:=hS.union (hS.image _)
 have b:(S∪(fun Q=>Q-P) '' S)≠Set.univ:=fun heq =>
  Set.infinite_univ (heq ▸ a)
 obtain ⟨Q,hQ⟩:∃ Q:n5,Q∉S∪(fun Q=>Q-P) '' S:=by
  by_contra hall
  push Not at hall
  exact b (Set.eq_univ_iff_forall.mpr hall)
 have c:Q∉S:=fun g=>hQ (Or.inl g)
 have e:P+Q∉S:=fun t=>hQ (Or.inr ⟨P+Q,t,by abel⟩)
 have g:=hvan Q c;have t:=hvan (P+Q) e;rw [map_add,g,add_zero] at t;exact t
lemma t9 {G:Type*} [AddCommGroup G] [Infinite G] (z6 x2:AddSubgroup G) {S:Set G} (hS:S.Finite) (hcov:∀ x,x∉S->x∈z6 \/ x∈x2):z6 = ⊤ \/ x2 = ⊤:=by
 by_contra hboth
 push Not at hboth
 rcases hboth with ⟨h1ne,h2ne⟩
 have r:∃ a:G,a∉z6:=by
  by_contra hall
  push Not at hall
  exact h1ne (eq_top_iff.mpr fun x _=>hall x)
 rcases r with ⟨a,r⟩
 by_cases h1fin:(z6:Set G).Finite
 · have b:∀ x:G,x∉S∪(z6:Set G)->x∈x2:=fun x e =>
    (hcov x (fun h=>e (Or.inl h))).resolve_left (fun h=>e (Or.inr h))
   have c:x2 = ⊤:=eq_top_iff.mpr fun x _=>by
    let T:Set G:=S∪(z6:Set G);have u:T.Finite:=hS.union h1fin;have v:(T∪(fun q=>q-x) '' T).Finite:=u.union (u.image _)
    have g:(T∪(fun q=>q-x) '' T)≠Set.univ:=fun heq =>
     Set.infinite_univ (heq ▸ v)
    obtain ⟨q,hq⟩:∃ q:G,q∉T∪(fun q=>q-x) '' T:=by
     by_contra hall;push Not at hall
     exact g (Set.eq_univ_iff_forall.mpr hall)
    have i:q∈x2:=b q (fun h=>hq (Or.inl h));have k:x+q∈x2:=b (x+q) (fun h=>hq (Or.inr ⟨x+q,h,by abel⟩))
    have e:x=(x+q)-q:=by abel
    rw [e];exact x2.sub_mem k i
   exact h2ne c
 · have y:z6 <= x2:=by
    intro x e;let T:Set G:=(fun s=>s-a) '' S∪(fun s=>s-a-x) '' S;have u:T.Finite:=(hS.image _).union (hS.image _)
    have m:((z6:Set G) \ T).Nonempty:=by
     by_contra hemp
     rw [Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at hemp;exact h1fin (u.subset hemp)
    rcases m with ⟨h,hh1,hhT⟩
    have ki:a+h∉S:=fun hs=>hhT (Or.inl ⟨a+h,hs,by abel⟩)
    have kj:a+h+x∉S:=fun hs=>hhT (Or.inr ⟨a+h+x,hs,by abel⟩)
    have kk:a+h∉z6:=fun hmem =>
     r (by have:=z6.sub_mem hmem hh1;simpa [add_sub_cancel_right] using this)
    have kl:a+h+x∉z6:=fun hmem =>
     r (by
      have n:a+(h+x)∈z6:=by simpa [add_assoc] using hmem
      have:=z6.sub_mem n (z6.add_mem hh1 e)
      simpa [add_sub_cancel_right] using this)
    have km:a+h∈x2:=(hcov _ ki).resolve_left kk;have kn:a+h+x∈x2:=(hcov _ kj).resolve_left kl
    have p:x=(a+h+x)-(a+h):=by abel
    rw [p];exact x2.sub_mem kn km
   have b:∀ x:G,x∉S->x∈x2:=fun x e =>
    (hcov x e).elim (fun h=>y h) id
   have c:x2 = ⊤:=eq_top_iff.mpr fun x _=>by
    have v:(S∪(fun q=>q-x) '' S).Finite:=hS.union (hS.image _)
    have g:(S∪(fun q=>q-x) '' S)≠Set.univ:=fun heq =>
     Set.infinite_univ (heq ▸ v)
    obtain ⟨q,hq⟩:∃ q:G,q∉S∪(fun q=>q-x) '' S:=by
     by_contra hall;push Not at hall
     exact g (Set.eq_univ_iff_forall.mpr hall)
    have i:q∈x2:=b q (fun h=>hq (Or.inl h));have k:x+q∈x2:=b (x+q) (fun h=>hq (Or.inr ⟨x+q,h,by abel⟩))
    have e:x=(x+q)-q:=by abel
    rw [e];exact x2.sub_mem k i
   exact h2ne c
omit [DecidableEq K] in
lemma i8 {A B:K} (badX:Finset K):{P:(curveAB K A B).toAffine.Point | match P with | 0=>True | .some x _ _=>x∈badX}.Finite:=by
 have a:∀ x:K,{P:(curveAB K A B).toAffine.Point | match P with | 0=>False | .some x' _ _=>x'=x}.Finite:=by
  intro x
  by_cases hne:∃ y:K,(curveAB K A B).toAffine.Nonsingular x y
  · rcases hne with ⟨s1,K2⟩
    refine (({Point.some x s1 K2,-Point.some x s1 K2}:Set _).toFinite).subset ?_
    rintro (_ | ⟨x',y',h'⟩) hmem
    · exact False.elim hmem
    · exact (Point.X_eq_iff (h₁:=h') (h₂:=K2)).mp hmem
  · refine Set.finite_empty.subset ?_
    rintro (_ | ⟨x',y',h'⟩) hmem
    · exact False.elim hmem
    · exact False.elim (hne ⟨y',hmem ▸ h'⟩)
 have b:{P:(curveAB K A B).toAffine.Point | match P with | 0=>True | .some x _ _=>x∈badX} ⊆
  {0} ∪ ⋃ x∈(badX:Set K),{P:(curveAB K A B).toAffine.Point | match P with | 0=>False | .some x' _ _=>x'=x}:=by
  rintro (_ | ⟨x,y,h⟩) hmem
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_biUnion hmem rfl)
 exact ((Set.finite_singleton 0).union ((Finset.finite_toSet badX).biUnion fun x _=>a x)).subset b
lemma k0 {F D O N:K} [Infinite (curveAB K F D).toAffine.Point] (f g:(curveAB K F D).toAffine.Point →+ (curveAB K O N).toAffine.Point) (badX:Finset K) (hX:∀ x y (h:(curveAB K F D).toAffine.Nonsingular x y),x∉badX->∃ x' d5 d9 h₁ h₂,f (.some x y h) = .some x' d5 h₁ /\ g (.some x y h) = .some x' d9 h₂):f=g \/ f = -g:=by
 let S:Set (curveAB K F D).toAffine.Point :=
  {P | match P with | 0=>True | .some x _ _=>x∈badX}
 have e:S.Finite:=i8 badX
 have b:∀ P,P∉S->P∈(f-g).ker \/ P∈(f+g).ker:=by
  intro P a
  cases P with
  | zero=>exact False.elim (a trivial)
  | some x y h =>
   obtain ⟨x',d5,d9,h₁,h₂,hf,hg⟩:=hX x y h a;have c:=(Point.X_eq_iff (h₁:=h₁) (h₂:=h₂)).mp rfl
   rcases c with heq | hneg
   · left;change f (.some x y h)-g (.some x y h)=0;rw [hf,hg,heq,sub_self]
   · right;change f (.some x y h)+g (.some x y h)=0;rw [hf,hg,hneg,neg_add_cancel]
 rcases t9 (f-g).ker (f+g).ker e b with h1 | t
 · left;ext P
   have a:(f-g) P=0:=by
    have:P∈(f-g).ker:=h1 ▸ trivial;exact this
   exact sub_eq_zero.mp a
 · right;ext P
   have a:(f+g) P=0:=by
    have:P∈(f+g).ker:=t ▸ trivial;exact this
   exact eq_neg_of_add_eq_zero_left a
omit [DecidableEq K] in
lemma n7 {W:WeierstrassCurve K} {I d5 b6 d9:K} {h₁:W.toAffine.Nonsingular I d5} {h₂:W.toAffine.Nonsingular b6 d9} (hx:I=b6):∃ x' K3 K4 L8 L9,Point.some I d5 h₁ = .some x' K3 L8 /\ Point.some b6 d9 h₂ = .some x' K4 L9 :=
 ⟨I,d5,d9,h₁,hx ▸ h₂,rfl,by subst hx;rfl⟩
omit [DecidableEq K] in
lemma v5 {W:WeierstrassCurve K} {I d5 b6 d9:K} (h₁:W.toAffine.Nonsingular I d5) (hx:I=b6) (hy:d5=d9):∃ h₂:W.toAffine.Nonsingular b6 d9,Point.some I d5 h₁ = .some b6 d9 h₂ :=
 ⟨hx ▸ hy ▸ h₁,by subst hx;subst hy;rfl⟩
omit [DecidableEq K] in
lemma x3 {p q:K[X]} {D3 C1 : ℕ} (hp:p.natDegree <= D3) (hq:q.natDegree <= C1):(p*q).coeff (D3+C1)=p.coeff D3*q.coeff C1:=by
 by_cases hp0:p=0
 · simp [hp0]
 by_cases hq0:q=0
 · simp [hq0]
 rcases eq_or_lt_of_le hp with rfl | hlt1
 · rcases eq_or_lt_of_le hq with rfl | hlt2
   · rw [<- natDegree_mul hp0 hq0,<- leadingCoeff,<- leadingCoeff,<- leadingCoeff,leadingCoeff_mul]
   · rw [coeff_eq_zero_of_natDegree_lt hlt2,mul_zero,coeff_eq_zero_of_natDegree_lt (by
      calc (p*q).natDegree <= p.natDegree+q.natDegree:=natDegree_mul_le
       _ < p.natDegree+C1:=by omega)]
 · rw [coeff_eq_zero_of_natDegree_lt hlt1,zero_mul,coeff_eq_zero_of_natDegree_lt (by
    calc (p*q).natDegree <= p.natDegree+q.natDegree:=natDegree_mul_le
     _ < D3+C1:=by omega)]
omit [DecidableEq K] in
lemma l4 {p q:K[X]} {D3 C1 : ℕ} (hp:p.natDegree <= D3) (hq:q.natDegree <= C1):(p*q).natDegree <= D3+C1 :=
 le_trans natDegree_mul_le (add_le_add hp hq)
omit [DecidableEq K] in
lemma g8 {p:K[X]} {d : ℕ} (n : ℕ) (hp:p.natDegree <= d):(p^n).natDegree <= n*d :=
 le_trans natDegree_pow_le (Nat.mul_le_mul_left n hp)
omit [DecidableEq K] in
lemma D0 {p:K[X]} {d : ℕ} (n : ℕ) (hp:p.natDegree <= d):(p^n).coeff (n*d)=(p.coeff d)^n:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [pow_succ,pow_succ,show (k+1)*d=k*d+d by ring,x3 (g8 k hp) hp,ih]
omit [DecidableEq K] in
def d8 (p:K[X]) (d : ℕ) (c:K):Prop:=p.natDegree <= d /\ p.coeff d=c
omit [DecidableEq K] in
lemma d8.X:d8 (X:K[X]) 1 1:=⟨natDegree_X_le,by simp⟩
omit [DecidableEq K] in
lemma d8.C_mul {p:K[X]} {d : ℕ} {c:K} (a:K) (h:d8 p d c):d8 (C a*p) d (a*c) :=
 ⟨le_trans (natDegree_C_mul_le _ _) h.1,by rw [coeff_C_mul,h.2]⟩
omit [DecidableEq K] in
lemma d8.neg {p:K[X]} {d : ℕ} {c:K} (h:d8 p d c):d8 (-p) d (-c) :=
 ⟨by rw [natDegree_neg];exact h.1,by rw [coeff_neg,h.2]⟩
omit [DecidableEq K] in
lemma d8.mul {p q:K[X]} {D3 C1 : ℕ} {b9 e5:K} (h1:d8 p D3 b9) (t:d8 q C1 e5):d8 (p*q) (D3+C1) (b9*e5) :=
 ⟨l4 h1.1 t.1,by rw [x3 h1.1 t.1,h1.2,t.2]⟩
omit [DecidableEq K] in
lemma d8.pow {p:K[X]} {d : ℕ} {c:K} (h:d8 p d c) (n : ℕ):d8 (p^n) (n*d) (c^n) :=
 ⟨g8 n h.1,by rw [D0 n h.1,h.2]⟩
omit [DecidableEq K] in
lemma d8.add_lt {p q:K[X]} {d : ℕ} {c:K} (h1:d8 p d c) (t:q.natDegree < d):d8 (p+q) d c :=
 ⟨le_trans (natDegree_add_le _ _) (max_le h1.1 t.le),by
  rw [coeff_add,h1.2,coeff_eq_zero_of_natDegree_lt t,add_zero]⟩
omit [DecidableEq K] in
lemma d8.sub_lt {p q:K[X]} {d : ℕ} {c:K} (h1:d8 p d c) (t:q.natDegree < d):d8 (p-q) d c :=
 ⟨le_trans (natDegree_sub_le _ _) (max_le h1.1 t.le),by
  rw [coeff_sub,h1.2,coeff_eq_zero_of_natDegree_lt t,sub_zero]⟩
omit [DecidableEq K] in
lemma d8.add {p q:K[X]} {d : ℕ} {b9 e5:K} (h1:d8 p d b9) (t:d8 q d e5):d8 (p+q) d (b9+e5) :=
 ⟨le_trans (natDegree_add_le _ _) (max_le h1.1 t.1),by
  rw [coeff_add,h1.2,t.2]⟩
omit [DecidableEq K] in
lemma d8.sub {p q:K[X]} {d : ℕ} {b9 e5:K} (h1:d8 p d b9) (t:d8 q d e5):d8 (p-q) d (b9-e5) :=
 ⟨le_trans (natDegree_sub_le _ _) (max_le h1.1 t.1),by
  rw [coeff_sub,h1.2,t.2]⟩
omit [DecidableEq K] in
lemma d8.cast {p:K[X]} {d d' : ℕ} {c c':K} (h:d8 p d c) (hd:d=d') (hc:c=c'):d8 p d' c':=hd ▸ hc ▸ h
lemma j8 [Infinite K] {p:K[X]} (badX:Finset K) (hvan:∀ x:K,x∉badX->p.eval x=0):p=0:=by
 by_contra hp
 have a:(Set.univ:Set K) ⊆ (badX:Set K)∪(p.roots.toFinset:Set K):=by
  intro x _
  by_cases hx:x∈badX
  · exact Or.inl hx
  · right;rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp,IsRoot];exact hvan x hx
 exact Set.infinite_univ (((Finset.finite_toSet badX).union (Finset.finite_toSet _)).subset a)
end CurveABField
section Iso2
variable {K:Type*} [Field K] [DecidableEq K]
def e4 (F D b9 x:K):K:=b9*(x+F+D/x)
def iso2S (D e5 x:K):K:=e5*(1-D/x^2)
omit [DecidableEq K] in
lemma D1 {F D O N b9 e5 x y:K} (hc:e5^2=b9^3) (d0:O = -2*b9*F) (c4:N=b9^2*(F^2-4*D)) (hx:x≠0) (heq:y^2=x^3+F*x^2+D*x):(y*iso2S D e5 x)^2=(e4 F D b9 x)^3+O*(e4 F D b9 x)^2+N*e4 F D b9 x:=by
 simp only [e4,iso2S,d0,c4];field_simp [hx];linear_combination (x^2-D)^2*(e5^2*heq+(x^3+F*x^2+D*x)*hc)
omit [DecidableEq K] in
lemma l7 {F D O N b9 e5 x y:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)) (hx:x≠0) (h:(curveAB K F D).toAffine.Nonsingular x y):(curveAB K O N).toAffine.Nonsingular (e4 F D b9 x) (y*iso2S D e5 x) :=
 (a8 t c4 c9).mpr
  (D1 hc d0 a5 hx ((a8 t b3 c1).mp h))
def g5 (F D O N b9 e5:K) (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)):(curveAB K F D).toAffine.Point->(curveAB K O N).toAffine.Point
 | 0=>0
 | .some x y h =>
  if hx:x=0 then 0
  else .some (e4 F D b9 x) (y*iso2S D e5 x)
   (l7 t b3 c1 c4 c9 hc d0 a5 hx h)
lemma v4 [IsAlgClosed K] {F D O N b9 e5:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (m2:b9≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)):let φ:=g5 F D O N b9 e5 t b3 c1 c4 c9 hc d0 a5
 ∀ d2 d1,φ (d2+d1) = φ d2 + φ d1:=by
 let:DecidableEq (curveAB K F D).toAffine.Point:=Classical.decEq _;intro φ;have:Infinite (curveAB K F D).toAffine.Point:=i4 t b3 c1;let T:(curveAB K F D).toAffine.Point:=l3 F D b3;let t4:Finset (curveAB K F D).toAffine.Point:={0,T}
 have v:(0:(curveAB K F D).toAffine.Point)∈t4:=by simp [t4]
 have r:∀ k∈t4,-k∈t4:=by
  intro k hk;simp only [t4,Finset.mem_insert,Finset.mem_singleton] at hk ⊢
  rcases hk with rfl | rfl
  · left;simp
  · right;exact B3 b3
 have kn:∀ H2∈t4,∀ H3∈t4,H2+H3∈t4:=by
  intro H2 F3 H3 F4;simp only [t4,Finset.mem_insert,Finset.mem_singleton] at F3 F4 ⊢
  rcases F3 with rfl | rfl <;> rcases F4 with rfl | rfl
  · left;simp
  · right;simp
  · right;simp
  · left;exact s2 b3
 have C5:∀ k∈t4,φ k=0:=by
  intro k hk;simp only [t4,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rfl
  · simp [φ,g5,T,l3]
 have w7:∀ P,φ (-P) = -φ P:=by
  rintro (_ | ⟨x,y,h⟩)
  · rfl
  · by_cases hx:x=0
    · simp [φ,g5,hx]
    · simp only [φ,g5,Point.neg_some,b4,dif_neg hx];congr 1;ring
 have r8:∀ P,∀ k∈t4,φ (P+k) = φ P:=by
  intro P k hk;simp only [t4,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · simp
  · cases P with
    | zero =>
     change φ (0+T) = φ 0;rw [zero_add];exact C5 T (by simp [t4])
    | some x y h =>
     by_cases hx:x=0
     · have hy:y=0:=by
        have i:=(a8 t b3 c1).mp h;rw [hx] at i;simpa using i
       subst hx;subst hy;have kq:Point.some 0 0 h=T:=rfl;rw [kq,s2 b3,C5 T (by simp [t4])];rfl
     · obtain ⟨h',hadd⟩:=v1 t b3 c1 h hx;rw [show T=l3 F D b3 from rfl,hadd];have ko:D/x≠0:=div_ne_zero b3 hx;simp only [φ,g5,dif_neg hx,dif_neg ko,e4,iso2S];congr 1
       · field_simp [hx,b3];ring
       · field_simp [hx,b3];ring
 refine q6 (j0 F D t)
  t4 v r kn φ C5 w7 r8 ?_
 intro d2 d1 h1 h2_notK h12 horb12 horb13 horb23
 have a:∀ P:(curveAB K F D).toAffine.Point,P∉t4->∃ x y h,P = .some x y h /\ x≠0:=by
  intro P hP
  cases P with
  | zero=>exact False.elim (hP v)
  | some x y h =>
   refine ⟨x,y,h,rfl,?_⟩;intro hx
   have hy:y=0:=by
    have i:=(a8 t b3 c1).mp h;rw [hx] at i;simpa using i
   subst hx;subst hy;exact hP (by simp [t4,T,l3])
 have b:∀ {I d5 b6 d9:K} {ha:(curveAB K F D).toAffine.Nonsingular I d5}
  {hb:(curveAB K F D).toAffine.Nonsingular b6 d9},I≠0->b6≠0 ->
  (∀ k∈t4,Point.some I d5 ha≠Point.some b6 d9 hb+k /\ Point.some I d5 ha ≠ -Point.some b6 d9 hb+k) ->
  e4 F D b9 I≠e4 F D b9 b6:=by
  intro I d5 b6 d9 ha hb m8 o9 horb heqX
  have kr:b9*(I-b6)*(I*b6-D)=0:=by
   have kj:e4 F D b9 I-e4 F D b9 b6=0:=sub_eq_zero.mpr heqX;simp only [e4] at kj;have:=congr_arg (·*(I*b6)) kj;field_simp [m8,o9] at this;linear_combination this
  rcases mul_eq_zero.mp kr with hc12 | ko
  · have g:I=b6:=sub_eq_zero.mp ((mul_eq_zero.mp hc12).resolve_left m2)
    rcases (Point.X_eq_iff (h₁:=ha) (h₂:=hb)).mp g with he | hn
    · exact (horb 0 v).1 (by simpa using he)
    · exact (horb 0 v).2 (by simpa using hn)
  · have ki:I=D/b6:=by
     field_simp [o9];linear_combination ko
    obtain ⟨h',hadd⟩:=v1 t b3 c1 hb o9
    rcases (Point.X_eq_iff (h₁:=ha) (h₂:=h')).mp ki with he | hn
    · exact (horb T (by simp [t4])).1 (by rw [show T=l3 F D b3 from rfl,hadd];exact he)
    · have p : -Point.some b6 d9 hb+T = -(Point.some b6 d9 hb+T):=by
       rw [neg_add,B3 b3]
      have hT:=(horb T (by simp [t4])).2;rw [p,show T=l3 F D b3 from rfl,hadd] at hT;exact hT hn
 obtain ⟨I,d5,u4,rfl,m8⟩:=a d2 h1;obtain ⟨b6,d9,u5,rfl,o9⟩:=a d1 h2_notK;obtain ⟨i5,p4,u6,hP3_eq,w6⟩:=a (-(Point.some I d5 u4+Point.some b6 d9 u5)) (fun hk=>h12 (by simpa using r _ hk));have kk:e4 F D b9 I≠e4 F D b9 b6:=b m8 o9 horb12
 have kl:e4 F D b9 I≠e4 F D b9 i5:=by
  refine b (ha:=u4) (hb:=u6) m8 w6 fun k hk => ?_
  rw [<- hP3_eq,neg_neg];exact horb13 k hk
 have km:e4 F D b9 b6≠e4 F D b9 i5:=by
  refine b (ha:=u5) (hb:=u6) o9 w6 fun k hk => ?_
  rw [<- hP3_eq,neg_neg];exact horb23 k hk
 have g:I≠b6:=fun h=>kk (by rw [h])
 have ks:I≠i5:=fun h=>kl (by rw [h])
 have kt:b6≠i5:=fun h=>km (by rw [h])
 let m:K:=(d5-d9)/(I-b6);let c:K:=d5-m*I
 have w5:d5=m*I+c:=by simp [c]
 have A6:d9=m*b6+c:=by
  simp only [c,m];field_simp [sub_ne_zero.mpr g];ring
 have n:Point.some I d5 u4+Point.some b6 d9 u5 = -Point.some i5 p4 u6:=by
  rw [<- hP3_eq,neg_neg]
 rw [Point.add_of_X_ne g,Point.neg_some] at n;have s:=Point.some.inj n
 have ku:(curveAB K F D).toAffine.slope I b6 d5 d9=m :=
  slope_of_X_ne g
 have kw:i5=m^2-F-I-b6:=by
  have:=s.1.symm;rw [ku] at this;simpa [addX] using this
 have A7:p4=m*i5+c:=by
  have:=s.2;rw [addY,negAddY,s.1,ku,b4,b4] at this;have kv:m*(i5-I)+d5=p4:=neg_inj.mp this;linear_combination -kv+w5
 have hg:∀ x y,(curveAB K F D).toAffine.Equation x y->y=m*x+c->x^3+(F-m^2)*x^2+(D-2*m*c)*x-c^2=0:=by
  intro x y i hl;rw [g6] at i;linear_combination -i+(y+m*x+c)*hl
 have y1:=hg I d5 u4.1 w5;have C2:=hg b6 d9 u5.1 A6;have C3:=hg i5 p4 u6.1 A7
 have kp:c≠0:=by
  intro hc0
  have h0:∀ x,x^3+(F-m^2)*x^2+(D-2*m*c)*x-c^2=0->x≠0->x^2+(F-m^2)*x+D=0:=by
   intro x hx_g hx0;apply mul_left_cancel₀ hx0;rw [hc0] at hx_g;linear_combination hx_g
  have M5:=h0 I y1 m8;have N4:=h0 b6 C2 o9;have N5:=h0 i5 C3 w6
  have kx:I+b6+(F-m^2)=0:=by
   apply mul_left_cancel₀ (sub_ne_zero.mpr g);linear_combination M5-N4
  have ky:I+i5+(F-m^2)=0:=by
   apply mul_left_cancel₀ (sub_ne_zero.mpr ks);linear_combination M5-N5
  exact kt (by linear_combination kx-ky)
 let k:K:=e5*D/c;let M':K:=(e5/b9)*(m-D/c);let C':K:=e5*c-b9*M'*F-k*(F-m^2)
 have e:∀ x y,x≠0->y=m*x+c->x^3+(F-m^2)*x^2+(D-2*m*c)*x-c^2=0->y*iso2S D e5 x=M'*e4 F D b9 x+C':=by
  intro x y hx hl hgx;simp only [iso2S,e4,hl,M',C',k];field_simp [hx,m2,kp];linear_combination e5*D*hgx
 have q : φ (.some I d5 u4) + φ (.some b6 d9 u5) + φ (.some i5 p4 u6)=0:=by
  simp only [φ,g5,dif_neg m8,dif_neg o9,dif_neg w6];exact l0 kk kl km
   (e I d5 m8 w5 y1) (e b6 d9 o9 A6 C2) (e i5 p4 w6 A7 C3)
 have u : φ (.some I d5 u4 + .some b6 d9 u5) = -φ (.some i5 p4 u6):=by
  rw [<- w7,<- hP3_eq,neg_neg]
 rw [u,neg_eq_iff_add_eq_zero,add_comm];exact q
lemma i9 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {F D O N b9 e5:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)) {i1 g3 n2 l6 g9 j4:L} (h2':(2:L)≠0) (k4:g3≠0) (k6:i1^2-4*g3≠0) (k5:l6≠0) (k7:n2^2-4*l6≠0) (hc':j4^2=g9^3) (k3:n2 = -2*g9*i1) (f1:l6=g9^2*(i1^2-4*g3)) (p2:f F=i1) (o3:f D=g3) (o2:f O=n2) (o4:f N=l6) (G9:f b9=g9) (H0:f e5=j4) (P:(curveAB K F D).toAffine.Point):d6 f o2 o4 (g5 F D O N b9 e5 t b3 c1 c4 c9 hc d0 a5 P)=g5 i1 g3 n2 l6 g9 j4 h2' k4 k6 k5 k7 hc' k3 f1 (d6 f p2 o3 P):=by
 cases P with
 | zero=>rfl
 | some x y h =>
  by_cases hx:x=0
  · change d6 f o2 o4 (g5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some x y h))=g5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some (f x) (f y) _);simp [g5,hx]
  · have a:f x≠0:=fun h0=>hx (f.injective (by rw [h0,map_zero]))
    change d6 f o2 o4 (g5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some x y h))=g5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some (f x) (f y) _);simp only [g5,dif_neg hx,dif_neg a,e4,iso2S];change Point.some _ _ _=_;rw [Point.some.injEq];refine ⟨?_,?_⟩
    · simp [p2,o3,G9]
    · simp [o3,H0]
def A8 (F D O N b9 e5:K) (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (m2:b9≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)):(curveAB K F D).toAffine.Point →+ (curveAB K O N).toAffine.Point where
 toFun:=g5 F D O N b9 e5 t b3 c1 c4 c9 hc d0 a5
 map_zero':=rfl
 map_add' d2 d1:=by
  let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
  have a:(2:L)≠0:=by
   rw [<- map_ofNat f 2];exact map_ne_zero_iff f f.injective |>.mpr t
  have k4:f D≠0:=map_ne_zero_iff f f.injective |>.mpr b3
  have k6:f F^2-4*f D≠0:=by
   have:f F^2-4*f D=f (F^2-4*D):=by simp [map_ofNat]
   rw [this];exact map_ne_zero_iff f f.injective |>.mpr c1
  have k5:f N≠0:=map_ne_zero_iff f f.injective |>.mpr c4
  have k7:f O^2-4*f N≠0:=by
   have:f O^2-4*f N=f (O^2-4*N):=by simp [map_ofNat]
   rw [this];exact map_ne_zero_iff f f.injective |>.mpr c9
  have t5:f b9≠0:=map_ne_zero_iff f f.injective |>.mpr m2
  have b:f e5^2=f b9^3:=by rw [<- map_pow,<- map_pow,hc]
  have k3:f O = -2*f b9*f F:=by rw [d0];simp [map_ofNat];ring
  have f1:f N=f b9^2*(f F^2-4*f D):=by rw [a5];simp [map_ofNat]
  apply g7 f (F:=O) (D:=N) rfl rfl;rw [map_add,i9 f t b3 c1 c4 c9 hc d0 a5 a k4 k6 k5 k7 b k3 f1 rfl rfl rfl rfl rfl rfl (d2+d1),i9 f t b3 c1 c4 c9 hc d0 a5 a k4 k6 k5 k7 b k3 f1 rfl rfl rfl rfl rfl rfl d2,i9 f t b3 c1 c4 c9 hc d0 a5 a k4 k6 k5 k7 b k3 f1 rfl rfl rfl rfl rfl rfl d1,map_add];exact v4 a k4 k6 k5 k7 t5 b k3 f1 _ _
lemma p7 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {F D O N b9 e5:K} {t:(2:K)≠0} {b3:D≠0} {c1:F^2-4*D≠0} {c4:N≠0} {c9:O^2-4*N≠0} {m2:b9≠0} {hc:e5^2=b9^3} {d0:O = -2*b9*F} {a5:N=b9^2*(F^2-4*D)} {i1 g3 n2 l6 g9 j4:L} {h2':(2:L)≠0} {k4:g3≠0} {k6:i1^2-4*g3≠0} {k5:l6≠0} {k7:n2^2-4*l6≠0} {t5:g9≠0} {hc':j4^2=g9^3} {k3:n2 = -2*g9*i1} {f1:l6=g9^2*(i1^2-4*g3)} (p2:f F=i1) (o3:f D=g3) (o2:f O=n2) (o4:f N=l6) (G9:f b9=g9) (H0:f e5=j4):(d6 f o2 o4).comp (A8 F D O N b9 e5 t b3 c1 c4 c9 m2 hc d0 a5)=(A8 i1 g3 n2 l6 g9 j4 h2' k4 k6 k5 k7 t5 hc' k3 f1).comp (d6 f p2 o3):=by
 ext P
 exact i9 f t b3 c1 c4 c9 hc d0 a5
  h2' k4 k6 k5 k7 hc' k3 f1 p2 o3 o2 o4 G9 H0 P
lemma p8 {F D O N b9 e5:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (m2:b9≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)) {x y:K} (h:(curveAB K F D).toAffine.Nonsingular x y) (hx:x≠0):A8 F D O N b9 e5 t b3 c1 c4 c9 m2 hc d0 a5 (.some x y h) = .some (e4 F D b9 x) (y*iso2S D e5 x) (l7 t b3 c1 c4 c9 hc d0 a5 hx h):=by
 change g5 F D O N b9 e5 t b3 c1 c4 c9 hc d0 a5 (.some x y h)=_;simp [g5,hx]
lemma qcf {F D O N b9 e5:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (m2:b9≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)):A8 F D O N b9 e5 t b3 c1 c4 c9 m2 hc d0 a5 (l3 F D b3)=0:=by
 change g5 F D O N b9 e5 t b3 c1 c4 c9 hc d0 a5
  (.some 0 0 (g4 b3))=0
 simp [g5]
lemma s9 [IsAlgClosed K] {F D O N b9 e5 g9 j4:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (m2:b9≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)) (t5:g9≠0) (hc':j4^2=g9^3) (A5:F = -2*g9*O) (o8:D=g9^2*(O^2-4*N)) (G6:b9*g9=(4:K)⁻¹) (G7:e5*j4=(8:K)⁻¹):(A8 O N F D g9 j4 t c4 c9 b3 c1 t5 hc' A5 o8).comp (A8 F D O N b9 e5 t b3 c1 c4 c9 m2 hc d0 a5)=(2 : ℤ)•AddMonoidHom.id _:=by
 have:Infinite (curveAB K F D).toAffine.Point:=i4 t b3 c1;let c:K[X]:=X*(X^2+C F*X+C D)
 have v:c≠0:=by
  intro h0;have kl:=congr_arg (fun p:K[X]=>p.coeff 3) h0;simp [c,coeff_X_mul] at kl
 apply sub_eq_zero.mp
 refine j1
  (i8 (A:=F) (B:=D) c.roots.toFinset) _ ?_
 intro P hP
 cases P with
 | zero=>exact False.elim (hP trivial)
 | some x y h =>
  have i:x*(x^2+F*x+D)≠0:=by
   intro h0;apply hP;change x∈c.roots.toFinset;rw [Multiset.mem_toFinset,mem_roots v,IsRoot];simpa [c] using h0
  have n:x≠0:=left_ne_zero_of_mul i;have hq:x^2+F*x+D≠0:=right_ne_zero_of_mul i;have m:y^2=x^3+F*x^2+D*x:=(a8 t b3 c1).mp h
  have hy:y≠0:=by
   intro hy0;apply i;rw [hy0] at m;linear_combination -m
  have km:x^3+F*x^2+D*x≠0:=by rw [<- m];exact pow_ne_zero 2 hy
  have r:e4 F D b9 x≠0:=by
   simp only [e4]
   have:x+F+D/x=(x^2+F*x+D)/x :=
    (eq_div_iff n).mpr (by rw [add_mul,add_mul,div_mul_cancel₀ _ n];ring)
   rw [this];exact mul_ne_zero m2 (div_ne_zero hq n)
  change (A8 _ _ _ _ _ _ t c4 c9 b3 c1 t5 hc' A5 o8 (A8 _ _ _ _ _ _ t b3 c1 c4 c9 m2 hc d0 a5 (.some x y h))) -
   (2 : ℤ)•(.some x y h)=0
  rw [sub_eq_zero,p8 t b3 c1 c4 c9 m2 hc d0 a5 h n,p8 t c4 c9 b3 c1 t5 hc' A5 o8 _ r,two_zsmul]
  have k:y≠(curveAB K F D).toAffine.negY x y:=by
   simp only [b4];intro hneg
   have:(2:K)*y=0:=by linear_combination hneg
   exact hy ((mul_eq_zero.mp this).resolve_left t)
  rw [Point.add_self_of_Y_ne k];have h4:=n4 t;have h8:=n8 t
  have kj:g9=(4*b9)⁻¹ :=
   eq_inv_of_mul_eq_one_right (by rw [mul_assoc,G6];exact mul_inv_cancel₀ h4)
  have M4:e5≠0:=fun h0=>by
   have:b9^3=0:=by rw [<- hc,h0,zero_pow two_ne_zero]
   exact m2 (eq_zero_of_pow_eq_zero this)
  have kk:j4=(8*e5)⁻¹ :=
   eq_inv_of_mul_eq_one_right (by rw [mul_assoc,G7];exact mul_inv_cancel₀ h8)
  set q:K:=x^2+F*x+D with hq_def;have b:q≠0:=hq
  have a:x^3+F*x^2+D*x=x*q:=by rw [hq_def];ring
  have e:e4 F D b9 x=b9*q/x:=by
   simp only [e4];field_simp [n];rw [hq_def];ring
  have s:e4 O N g9 (e4 F D b9 x)=(x^2-D)^2/(4*(x^3+F*x^2+D*x)):=by
   rw [e,a];simp only [e4,d0,a5,kj];field_simp [n,h4,b,m2];rw [hq_def];ring
  have g:(curveAB K F D).toAffine.addX x x
   ((curveAB K F D).toAffine.slope x x y y) =
   (x^2-D)^2/(4*(x^3+F*x^2+D*x)):=by
   rw [slope_of_Y_ne rfl k];simp only [addX,f7,f8,n0,b4,zero_mul,sub_zero,add_zero];rw [show y - -y=2*y by ring,div_pow,mul_pow,m,a];field_simp [t,h4,n,b];rw [hq_def];ring
  have ki:e4 O N g9 (e4 F D b9 x)=(curveAB K F D).toAffine.addX x x
   ((curveAB K F D).toAffine.slope x x y y) :=
   s.trans g.symm
  rw [Point.some.injEq];refine ⟨ki,?_⟩;rw [addY,negAddY,g,slope_of_Y_ne rfl k];simp only [f7,f8,n0,b4,zero_mul,sub_zero];rw [show y - -y=2*y by ring]
  have u : -((3*x^2+2*F*x+D)/(2*y)*((x^2-D)^2/(4*(x^3+F*x^2+D*x))-x)+y)=y*(-(3*x^2+2*F*x+D)*((x^2-D)^2-4*x*(x^3+F*x^2+D*x))/(8*(x^3+F*x^2+D*x)^2)-1):=by
   rw [a];field_simp [hy,t,h4,h8,n,b];rw [m,a];ring
  rw [u,mul_assoc];congr 1;simp only [iso2S,a5,kk];rw [e,a];field_simp [n,t,h4,h8,m2,M4,b];rw [hq_def];ring
lemma v6 {F D O N b9 e5 g9 j4:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (m2:b9≠0) (hc:e5^2=b9^3) (d0:O = -2*b9*F) (a5:N=b9^2*(F^2-4*D)) (t5:g9≠0) (hc':j4^2=g9^3) (A5:F = -2*g9*O) (o8:D=g9^2*(O^2-4*N)) (G6:b9*g9=(4:K)⁻¹) (G7:e5*j4=(8:K)⁻¹):(A8 O N F D g9 j4 t c4 c9 b3 c1 t5 hc' A5 o8).comp (A8 F D O N b9 e5 t b3 c1 c4 c9 m2 hc d0 a5)=(2 : ℤ)•AddMonoidHom.id _:=by
 let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
 have b:(2:L)≠0:=by rw [<- map_ofNat f 2];exact map_ne_zero_iff f f.injective |>.mpr t
 have G2:f D≠0:=map_ne_zero_iff f f.injective |>.mpr b3
 have G4:f F^2-4*f D≠0:=by
  have:f F^2-4*f D=f (F^2-4*D):=by simp [map_ofNat]
  rw [this];exact map_ne_zero_iff f f.injective |>.mpr c1
 have G3:f N≠0:=map_ne_zero_iff f f.injective |>.mpr c4
 have G5:f O^2-4*f N≠0:=by
  have:f O^2-4*f N=f (O^2-4*N):=by simp [map_ofNat]
  rw [this];exact map_ne_zero_iff f f.injective |>.mpr c9
 have M0:f b9≠0:=map_ne_zero_iff f f.injective |>.mpr m2
 have c:f e5^2=f b9^3:=by rw [<- map_pow,<- map_pow,hc]
 have J6:f O = -2*f b9*f F:=by rw [d0];simp [map_ofNat];ring
 have D8:f N=f b9^2*(f F^2-4*f D):=by rw [a5];simp [map_ofNat]
 have L2:f g9≠0:=map_ne_zero_iff f f.injective |>.mpr t5
 have a:f j4^2=f g9^3:=by rw [<- map_pow,<- map_pow,hc']
 have J5:f F = -2*f g9*f O:=by rw [A5];simp [map_ofNat];ring
 have D7:f D=f g9^2*(f O^2-4*f N):=by rw [o8];simp [map_ofNat]
 have L0:f b9*f g9=(4:L)⁻¹:=by
  rw [<- map_mul,G6,map_inv₀,map_ofNat]
 have L1:f e5*f j4=(8:L)⁻¹:=by
  rw [<- map_mul,G7,map_inv₀,map_ofNat]
 have e:=s9 b G2 G4 G3 G5 M0 c J6 D8
  L2 a J5 D7 L0 L1
 ext P;apply g7 f (F:=F) (D:=D) rfl rfl;simp only [comp_apply,AddMonoidHom.smul_apply,id_apply,map_zsmul]
 change d6 f rfl rfl
  (g5 O N F D g9 j4 t c4 c9 b3 c1 hc' A5 o8 (g5 F D O N b9 e5 t b3 c1 c4 c9 hc d0 a5 P))=_
 rw [i9 f t c4 c9 b3 c1 hc' A5 o8 b G3 G5 G2 G4 a J5 D7 rfl rfl rfl rfl rfl rfl,i9 f t b3 c1 c4 c9 hc d0 a5 b G2 G4 G3 G5 c J6 D8 rfl rfl rfl rfl rfl rfl];exact DFunLike.congr_fun e (d6 f rfl rfl P)
end Iso2
section Velu3
variable {K:Type*} [Field K] [DecidableEq K]
def b0 (F D l:K):K:=2*(3*l^2+2*F*l+D)
def c7 (F D l:K):K:=4*(l^3+F*l^2+D*l)
def a0 (F D l:K):K := -b0 F D l/l+c7 F D l/l^2
def f3 (F D l x:K):K :=
 x+b0 F D l/(x-l)+c7 F D l/(x-l)^2
def i6 (F D l x:K):K :=
 1-b0 F D l/(x-l)^2-2*c7 F D l/(x-l)^3
def c3 (F D l μ x:K):K :=
 (f3 F D l x-a0 F D l) / μ
def f2 (F D l μ m9 x:K):K :=
 i6 F D l x/(μ*m9)
omit [DecidableEq K] in
lemma t0 {F D l x y:K} (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (hx:x≠l) (heq:y^2=x^3+F*x^2+D*x):let Xun:=f3 F D l x
 let Sun:=i6 F D l x;let p3:=b0 F D l;let s0:=c7 F D l
 (y*Sun)^2=Xun^3+F*Xun^2+(D-5*p3)*Xun-4*F*p3-7*(s0+l*p3):=by
 intro Xun Sun p3 s0;have a:x-l≠0:=sub_ne_zero.mpr hx;simp only [Xun,Sun,p3,s0,f3,i6,b0,c7];field_simp [a];linear_combination
  ((x-l)^3-2*(3*l^2+2*F*l+D)*(x-l)-8*(l^3+F*l^2+D*l))^2*heq +
  (-6*x^5+30*l*x^4-48*l^2*x^3+36*l^3*x^2-18*l^4*x+6*l^5+4*D*x^3-12*D*l^2*x+8*D*l^3+8*F*l*x^3-12*F*l^2*x^2+4*F*l^4)*c6
omit [DecidableEq K] in
lemma D2 {F D l:K} (f5:l≠0) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0):let p3:=b0 F D l
 let s0:=c7 F D l;let D5:=a0 F D l
 D5^3+F*D5^2+(D-5*p3)*D5-4*F*p3-7*(s0+l*p3)=0:=by
 intro p3 s0 D5;simp only [p3,s0,D5,a0,b0,c7];field_simp [f5];linear_combination (-6*l^2-4*F*l-8*D)*c6
omit [DecidableEq K] in
lemma B4 {F D O N l μ m9 x y:K} (f5:l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (c4:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2) (hx:x≠l) (heq:y^2=x^3+F*x^2+D*x):(y*f2 F D l μ m9 x)^2=(c3 F D l μ x)^3+O*(c3 F D l μ x)^2+N*c3 F D l μ x:=by
 have B2:m9≠0:=fun h0=>m3 (by rw [<- l2,h0,zero_pow two_ne_zero])
 have a:=t0 c6 hx heq;have b:=D2 f5 c6;simp only [c3,f2,d0,c4]
 have c:(y*(i6 F D l x/(μ*m9)))^2=(y*i6 F D l x)^2 / μ^3:=by
  rw [mul_div_assoc',div_pow,mul_pow,mul_pow,l2];field_simp [m3]
 rw [c];field_simp [m3];linear_combination a+b
omit [DecidableEq K] in
lemma f9 {F D O N l μ m9 x y:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2) (hx:x≠l) (h:(curveAB K F D).toAffine.Nonsingular x y):(curveAB K O N).toAffine.Nonsingular (c3 F D l μ x) (y*f2 F D l μ m9 x) :=
 (a8 t c4 c9).mpr
  (B4 f5 m3 l2 c6 d0 a5 hx ((a8 t b3 c1).mp h))
def uQ (F D O N l μ m9:K) (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2):(curveAB K F D).toAffine.Point->(curveAB K O N).toAffine.Point
 | 0=>0
 | .some x y h =>
  if hx:x=l then 0
  else .some (c3 F D l μ x) (y*f2 F D l μ m9 x)
   (f9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 hx h)
omit [DecidableEq K] in
lemma y4 {F D l m c x:K} (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (hx:x≠l) (J9:l^3+F*l^2+D*l-(m*l+c)^2≠0) (hgx:x^3+(F-m^2)*x^2+(D-2*m*c)*x-c^2=0):let p3:=b0 F D l
 let s0:=c7 F D l;let yL:=m*l+c;let F2:=l^3+F*l^2+D*l-yL^2;let k:=(s0*m-p3*yL)/F2;let M:=m-k;let d := -2*s0*yL/F2-k*l;let C:=3*(M-m)*l+c-k*(F-m^2)-d
 (m*x+c)*i6 F D l x=M*f3 F D l x+C:=by
 intro p3 s0 yL F2 k M d C;have a:x-l≠0:=sub_ne_zero.mpr hx;have M2:F2≠0:=J9;simp only [i6,f3,C,d,M,k];field_simp [a,M2];simp only [F2,yL,p3,s0,b0,c7];linear_combination
  ((4*(l^3+F*l^2+D*l)*m-2*(3*l^2+2*F*l+D)*(m*l+c))*x+(-8*(l^3+F*l^2+D*l)*(m*l+c)-(4*(l^3+F*l^2+D*l)*m-2*(3*l^2+2*F*l+D)*(m*l+c))*l))*hgx +
  2*(m*l+c)*(x-l)^2*c6
lemma u8 [IsAlgClosed K] {F D O N l μ m9:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (p6:l^3+F*l^2+D*l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2):let φ:=uQ F D O N l μ m9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5
 ∀ d2 d1,φ (d2+d1) = φ d2 + φ d1:=by
 let:DecidableEq (curveAB K F D).toAffine.Point:=Classical.decEq _;intro φ
 have B2:m9≠0:=fun h0=>m3 (by rw [<- l2,h0,zero_pow two_ne_zero])
 have:Infinite (curveAB K F D).toAffine.Point:=i4 t b3 c1;obtain ⟨s1,I4⟩:=IsAlgClosed.exists_eq_mul_self (l^3+F*l^2+D*l)
 have p0:s1^2=l^3+F*l^2+D*l:=by rw [sq,<- I4]
 have F5:s1≠0:=fun h0=>p6 (by rw [<- p0,h0,zero_pow two_ne_zero])
 have r7:(curveAB K F D).toAffine.Nonsingular l s1 :=
  (a8 t b3 c1).mpr p0
 let m0:(curveAB K F D).toAffine.Point := .some l s1 r7
 have x1:m0+m0 = -m0:=by
  have kl:s1≠(curveAB K F D).toAffine.negY l s1:=by
   simp only [b4];intro kq
   have:(2:K)*s1=0:=by linear_combination kq
   exact F5 ((mul_eq_zero.mp this).resolve_left t)
  have h4:=n4 t;rw [show m0 = .some l s1 r7 from rfl,Point.add_self_of_Y_ne kl,Point.neg_some]
  have qf:(curveAB K F D).toAffine.addX l l
   ((curveAB K F D).toAffine.slope l l s1 s1)=l:=by
   rw [slope_of_Y_ne rfl kl];simp only [addX,f7,f8,n0,b4];rw [show s1 - -s1=2*s1 by ring];field_simp [t,h4,F5];linear_combination -4*(F+3*l)*p0-c6
  rw [Point.some.injEq];refine ⟨qf,?_⟩;rw [addY,negAddY,qf];simp
 have s:(-m0)+(-m0)=m0:=by
  rw [<- neg_add,x1,neg_neg]
 let o7:Finset (curveAB K F D).toAffine.Point:={0,m0,-m0}
 have kt:(0:(curveAB K F D).toAffine.Point)∈o7:=by simp [o7]
 have km:∀ k∈o7,-k∈o7:=by
  intro k hk;simp only [o7,Finset.mem_insert,Finset.mem_singleton] at hk ⊢
  rcases hk with rfl | rfl | rfl
  · left;simp
  · right;right;rfl
  · right;left;simp
 have v:∀ H2∈o7,∀ H3∈o7,H2+H3∈o7:=by
  intro H2 F3 H3 F4;simp only [o7,Finset.mem_insert,Finset.mem_singleton] at F3 F4 ⊢
  rcases F3 with rfl | rfl | rfl <;> rcases F4 with rfl | rfl | rfl
  · left;simp
  · right;left;simp
  · right;right;simp
  · right;left;simp
  · right;right;exact x1
  · left;exact add_neg_cancel m0
  · right;right;simp
  · left;exact neg_add_cancel m0
  · right;left;exact s
 have C5:∀ k∈o7,φ k=0:=by
  intro k hk;simp only [o7,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rfl
  · simp [φ,uQ,m0]
  · simp [φ,uQ,m0]
 have w7:∀ P,φ (-P) = -φ P:=by
  rintro (_ | ⟨x,y,h⟩)
  · rfl
  · by_cases hx:x=l
    · simp [φ,uQ,hx]
    · simp only [φ,uQ,Point.neg_some,b4,dif_neg hx];congr 1;ring
 have e:∀ P:(curveAB K F D).toAffine.Point,P∉o7->∃ x y h,P = .some x y h /\ x≠l:=by
  intro P hP
  cases P with
  | zero=>exact False.elim (hP kt)
  | some x y h =>
   refine ⟨x,y,h,rfl,?_⟩;intro hx
   rcases (Point.X_eq_iff (h₁:=h) (h₂:=r7)).mp hx with h1 | qe
   · exact hP (by simp [o7,m0,h1])
   · exact hP (by simp [o7,m0,qe])
 have i:∀ (x y:K) (h:(curveAB K F D).toAffine.Nonsingular x y) (hx:x≠l),∃ I d5 h₁ b6 d9 h₂,Point.some x y h+m0 = .some I d5 h₁ /\ Point.some x y h+(-m0) = .some b6 d9 h₂ /\ f3 F D l x=x+I+b6-2*l /\ y*i6 F D l x=y+d5+d9:=by
  intro x y h hx;have qg:x-l≠0:=sub_ne_zero.mpr hx;have kn:y^2=x^3+F*x^2+D*x:=(a8 t b3 c1).mp h;have qb:=Point.add_of_X_ne (W:=(curveAB K F D).toAffine)
   (h₁:=h) (h₂:=r7) hx
  have qc:=Point.add_of_X_ne (W:=(curveAB K F D).toAffine)
   (h₁:=h) (h₂:=(nonsingular_neg ..).mpr r7) hx
  refine ⟨_,_,_,_,_,_,qb,qc,?_,?_⟩
  · rw [slope_of_X_ne hx,slope_of_X_ne hx];simp only [f3,b0,c7,addX,f7,f8,b4];field_simp [qg];linear_combination -2*kn-2*p0
  · rw [addY,negAddY,addY,negAddY,slope_of_X_ne hx,slope_of_X_ne hx];simp only [i6,b0,c7,addX,f7,f8,b4];field_simp [qg];linear_combination 2*y*kn+6*y*p0
 have t6:∀ P,φ (P+m0) = φ P:=by
  intro P
  by_cases hP:P∈o7
  · rw [C5 (P+m0) (v P hP m0 (by simp [o7])),C5 P hP]
  · have qq:P+m0∉o7:=fun hk =>
     hP (by have:=v _ hk (-m0) (by simp [o7]);simpa using this)
    obtain ⟨x,y,h,rfl,hx⟩:=e P hP;obtain ⟨x',y',h',hPQ_eq,hx'⟩:=e _ qq;obtain ⟨I,d5,h₁,b6,d9,h₂,hP1,hP2,hXun,hYun⟩:=i x y h hx;obtain ⟨N0,K3,L8,N1,K4,L9,hP1',hP2',hXun',hYun'⟩:=i x' y' h' hx'
    have qh:(x',y')=(I,d5):=by
     have:=hPQ_eq.symm.trans hP1;exact Prod.ext (Point.some.inj this).1
      (Point.some.inj this).2
    have qi:(N0,K3)=(b6,d9):=by
     have ki:Point.some x' y' h'+m0=Point.some x y h+(-m0):=by
      rw [<- hPQ_eq,add_assoc,x1]
     have:=hP1'.symm.trans (ki.trans hP2);exact Prod.ext (Point.some.inj this).1
      (Point.some.inj this).2
    have qj:(N1,K4)=(x,y):=by
     have ki:Point.some x' y' h'+(-m0)=Point.some x y h:=by
      rw [<- hPQ_eq,add_assoc,add_neg_cancel,add_zero]
     have:=hP2'.symm.trans ki;exact Prod.ext (Point.some.inj this).1
      (Point.some.inj this).2
    rcases Prod.mk.inj qh with ⟨hx'1,hy'1⟩;rcases Prod.mk.inj qi with ⟨hx1'2,hy1'2⟩;rcases Prod.mk.inj qj with ⟨hx2'0,hy2'0⟩;rw [hPQ_eq];simp only [φ,uQ,dif_neg hx',dif_neg hx,c3,f2];congr 1
    · rw [hXun',hXun,hx'1,hx1'2,hx2'0];ring
    · rw [mul_div_assoc',mul_div_assoc',hYun',hYun,hy'1,hy1'2,hy2'0];ring
 have r8:∀ P,∀ k∈o7,φ (P+k) = φ P:=by
  intro P k hk;simp only [o7,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · simp
  · exact t6 P
  · rw [<- x1,<- add_assoc,t6,t6]
 refine q6 (j0 F D t)
  o7 kt km v φ C5 w7 r8 ?_
 intro d2 d1 h1 h2_notK h12 horb12 horb13 horb23
 have n:∀ {I d5 b6 d9:K} {ha:(curveAB K F D).toAffine.Nonsingular I d5}
  {hb:(curveAB K F D).toAffine.Nonsingular b6 d9},I≠l->b6≠l ->
  (∀ k∈o7,Point.some I d5 ha≠Point.some b6 d9 hb+k /\ Point.some I d5 ha ≠ -Point.some b6 d9 hb+k) ->
  c3 F D l μ I≠c3 F D l μ b6:=by
  intro I d5 b6 d9 ha hb m8 o9 horb heqX
  have qd:f3 F D l I=f3 F D l b6:=by
   simp only [c3] at heqX;have:=(div_left_inj' m3).mp heqX;exact sub_left_inj.mp this
  obtain ⟨xp,yp,hp,xm,ym,hm,haddp,haddm,_,_⟩:=i I d5 ha m8;have J7:I-l≠0:=sub_ne_zero.mpr m8;have M1:b6-l≠0:=sub_ne_zero.mpr o9;have G8:d5^2=I^3+F*I^2+D*I:=(a8 t b3 c1).mp ha
  have ku:xp=((d5-s1)/(I-l))^2-F-I-l:=by
   have h1:=Point.add_of_X_ne (W:=(curveAB K F D).toAffine)
    (h₁:=ha) (h₂:=r7) m8
   have p:=Point.some.inj (haddp.symm.trans h1);rw [slope_of_X_ne m8] at p;simpa [addX] using p.1
  have kv:xm=((d5+s1)/(I-l))^2-F-I-l:=by
   have qe:=Point.add_of_X_ne (W:=(curveAB K F D).toAffine)
    (h₁:=ha) (h₂:=(nonsingular_neg ..).mpr r7) m8
   have p:=Point.some.inj (haddm.symm.trans qe);rw [slope_of_X_ne m8] at p;simpa [addX,b4] using p.1
  have u:(b6-I)*(b6-xp)*(b6-xm)=0:=by
   have ko:f3 F D l b6-f3 F D l I=0:=sub_eq_zero.mpr qd.symm;simp only [f3,b0,c7] at ko;have kp:=congr_arg (·*((I-l)^4*(b6-l)^2)) ko;rw [zero_mul] at kp
   have kw:(I-l)^4*((b6-I)*(b6-xp)*(b6-xm))=0:=by
    rw [ku,kv];field_simp [J7,M1] at kp ⊢
    have qk:d5^4=(I^3+F*I^2+D*I)^2:=by
     linear_combination (d5^2+(I^3+F*I^2+D*I))*G8
    have ql:s1^4=(l^3+F*l^2+D*l)^2:=by
     linear_combination (s1^2+(l^3+F*l^2+D*l))*p0
    have kx:d5^2*s1^2=(I^3+F*I^2+D*I)*(l^3+F*l^2+D*l):=by
     linear_combination s1^2*G8+(I^3+F*I^2+D*I)*p0
    linear_combination kp -
     (b6-I)*(I-l)^2*c6 +
     (b6-I)*(qk+ql-2*kx-2*(F+I+l+b6)*(I-l)^2*(G8+p0))
   exact (mul_eq_zero.mp kw).resolve_left (pow_ne_zero 4 J7)
  rcases mul_eq_zero.mp u with h12' | hxm'
  · rcases mul_eq_zero.mp h12' with r | hxp'
    · have q:I=b6:=(sub_eq_zero.mp r).symm
      rcases (Point.X_eq_iff (h₁:=ha) (h₂:=hb)).mp q with he | hn
      · exact (horb 0 kt).1 (by simpa using he)
      · exact (horb 0 kt).2 (by simpa using hn)
    · have q:b6=xp:=sub_eq_zero.mp hxp'
      rcases (Point.X_eq_iff (h₁:=hb) (h₂:=hp)).mp q with he | hn
      · have:Point.some I d5 ha=Point.some b6 d9 hb+(-m0):=by
         rw [he,<- haddp,add_assoc,add_neg_cancel,add_zero]
        exact (horb (-m0) (by simp [o7])).1 this
      · have:Point.some I d5 ha = -Point.some b6 d9 hb+(-m0):=by
         rw [hn,neg_neg,<- haddp,add_assoc,add_neg_cancel,add_zero]
        exact (horb (-m0) (by simp [o7])).2 this
  · have q:b6=xm:=sub_eq_zero.mp hxm'
    rcases (Point.X_eq_iff (h₁:=hb) (h₂:=hm)).mp q with he | hn
    · have:Point.some I d5 ha=Point.some b6 d9 hb+m0:=by
       rw [he,<- haddm,add_assoc,neg_add_cancel,add_zero]
      exact (horb m0 (by simp [o7])).1 this
    · have:Point.some I d5 ha = -Point.some b6 d9 hb+m0:=by
       rw [hn,neg_neg,<- haddm,add_assoc,neg_add_cancel,add_zero]
      exact (horb m0 (by simp [o7])).2 this
 obtain ⟨I,d5,u4,rfl,m8⟩:=e d2 h1;obtain ⟨b6,d9,u5,rfl,o9⟩:=e d1 h2_notK;obtain ⟨i5,p4,u6,hP3_eq,w6⟩:=e (-(Point.some I d5 u4+Point.some b6 d9 u5)) (fun hk=>h12 (by simpa using km _ hk));have ky:c3 F D l μ I≠c3 F D l μ b6:=n m8 o9 horb12
 have kz:c3 F D l μ I≠c3 F D l μ i5:=by
  refine n (ha:=u4) (hb:=u6) m8 w6 fun k hk => ?_
  rw [<- hP3_eq,neg_neg];exact horb13 k hk
 have qa:c3 F D l μ b6≠c3 F D l μ i5:=by
  refine n (ha:=u5) (hb:=u6) o9 w6 fun k hk => ?_
  rw [<- hP3_eq,neg_neg];exact horb23 k hk
 have r:I≠b6:=fun h=>ky (by rw [h])
 have qm:I≠i5:=fun h=>kz (by rw [h])
 have qn:b6≠i5:=fun h=>qa (by rw [h])
 let m:K:=(d5-d9)/(I-b6);let c:K:=d5-m*I
 have w5:d5=m*I+c:=by simp [c]
 have A6:d9=m*b6+c:=by
  simp only [c,m];field_simp [sub_ne_zero.mpr r];ring
 have kj:Point.some I d5 u4+Point.some b6 d9 u5 = -Point.some i5 p4 u6:=by
  rw [<- hP3_eq,neg_neg]
 rw [Point.add_of_X_ne r,Point.neg_some] at kj;have p:=Point.some.inj kj
 have qr:(curveAB K F D).toAffine.slope I b6 d5 d9=m :=
  slope_of_X_ne r
 have A7:p4=m*i5+c:=by
  have:=p.2;rw [addY,negAddY,p.1,qr,b4,b4] at this;have kq:m*(i5-I)+d5=p4:=neg_inj.mp this;linear_combination -kq+w5
 have hg:∀ x y,(curveAB K F D).toAffine.Equation x y->y=m*x+c->x^3+(F-m^2)*x^2+(D-2*m*c)*x-c^2=0:=by
  intro x y kn hl;rw [g6] at kn;linear_combination -kn+(y+m*x+c)*hl
 have y1:=hg I d5 u4.1 w5;have C2:=hg b6 d9 u5.1 A6;have C3:=hg i5 p4 u6.1 A7
 have K0:l^3+F*l^2+D*l-(m*l+c)^2≠0:=by
  intro J9
  have qo:l^3+(F-m^2)*l^2+(D-2*m*c)*l-c^2=0:=by
   linear_combination J9
  have kr:∀ a b,a≠b->a^3+(F-m^2)*a^2+(D-2*m*c)*a-c^2=0->b^3+(F-m^2)*b^2+(D-2*m*c)*b-c^2=0->a^2+a*b+b^2+(F-m^2)*(a+b)+(D-2*m*c)=0:=by
   intro a b hab ha0 hb0;apply mul_left_cancel₀ (sub_ne_zero.mpr hab);linear_combination ha0-hb0
  have qp:=kr I b6 r y1 C2;have qs:=kr I i5 qm y1 C3;have qt:=kr I l m8 y1 qo
  have qu:I+b6+i5+(F-m^2)=0:=by
   apply mul_left_cancel₀ (sub_ne_zero.mpr qn);linear_combination qp-qs
  have qv:I+b6+l+(F-m^2)=0:=by
   apply mul_left_cancel₀ (sub_ne_zero.mpr o9);linear_combination qp-qt
  exact w6 (by linear_combination qu-qv)
 let p3:=b0 F D l;let s0:=c7 F D l;let yL:=m*l+c;let F2:=l^3+F*l^2+D*l-yL^2;let k:=(s0*m-p3*yL)/F2;let M:=m-k;let d := -2*s0*yL/F2-k*l;let C:=3*(M-m)*l+c-k*(F-m^2)-d;let M':=M/m9;let C':=(M*a0 F D l+C)/(μ*m9)
 have g:∀ x y,x≠l->y=m*x+c->x^3+(F-m^2)*x^2+(D-2*m*c)*x-c^2=0->y*f2 F D l μ m9 x=M'*c3 F D l μ x+C':=by
  intro x y hx hl hgx;have qw:=y4 c6 hx K0 hgx;rw [hl];simp only [f2,c3,M',C'];rw [mul_div_assoc',qw];field_simp [m3,B2];ring
 have kk : φ (.some I d5 u4) + φ (.some b6 d9 u5) + φ (.some i5 p4 u6)=0:=by
  simp only [φ,uQ,dif_neg m8,dif_neg o9,dif_neg w6];exact l0 ky kz qa
   (g I d5 m8 w5 y1) (g b6 d9 o9 A6 C2) (g i5 p4 w6 A7 C3)
 have ks : φ (.some I d5 u4 + .some b6 d9 u5) = -φ (.some i5 p4 u6):=by
  rw [<- w7,<- hP3_eq,neg_neg]
 rw [ks,neg_eq_iff_add_eq_zero,add_comm];exact kk
lemma l8 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {F D O N l μ m9:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2) {i1 g3 n2 l6 k8 I7 H4:L} (h2':(2:L)≠0) (k4:g3≠0) (k6:i1^2-4*g3≠0) (k5:l6≠0) (k7:n2^2-4*l6≠0) (v0:k8≠0) (E3:I7≠0) (z7:H4^2=I7) (n3:3*k8^4+4*i1*k8^3+6*g3*k8^2-g3^2=0) (k3:n2=(i1+3*a0 i1 g3 k8)/I7) (f1:l6=(g3-5*b0 i1 g3 k8+2*i1*a0 i1 g3 k8+3*(a0 i1 g3 k8)^2)/I7^2) (p2:f F=i1) (o3:f D=g3) (o2:f O=n2) (o4:f N=l6) (A3:f l=k8) (L3:f μ=I7) (J8:f m9=H4) (P:(curveAB K F D).toAffine.Point):d6 f o2 o4 (uQ F D O N l μ m9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 P)=uQ i1 g3 n2 l6 k8 I7 H4 h2' k4 k6 k5 k7 v0 E3 z7 n3 k3 f1 (d6 f p2 o3 P):=by
 cases P with
 | zero=>rfl
 | some x y h =>
  by_cases hx:x=l
  · change d6 f o2 o4 (uQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some x y h))=uQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some (f x) (f y) _);simp [uQ,hx,A3]
  · have a:f x≠k8:=fun h0=>hx (f.injective (h0.trans A3.symm));change d6 f o2 o4 (uQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some x y h))=uQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.some (f x) (f y) _);simp only [uQ,dif_neg hx,dif_neg a,c3,f2,f3,i6,b0,c7,a0];change Point.some _ _ _=_;rw [Point.some.injEq];refine ⟨?_,?_⟩
    · simp [p2,o3,A3,L3,map_ofNat]
    · simp [p2,o3,A3,L3,J8,map_ofNat]
def y9 (F D O N l μ m9:K) (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (p6:l^3+F*l^2+D*l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2):(curveAB K F D).toAffine.Point →+ (curveAB K O N).toAffine.Point where
 toFun:=uQ F D O N l μ m9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5
 map_zero':=rfl
 map_add' d2 d1:=by
  let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
  have a:(2:L)≠0:=by
   rw [<- map_ofNat f 2];exact (map_ne_zero_iff f f.injective).mpr t
  have k4:f D≠0:=(map_ne_zero_iff f f.injective).mpr b3
  have k6:f F^2-4*f D≠0:=by
   have:f F^2-4*f D=f (F^2-4*D):=by simp [map_ofNat]
   rw [this];exact (map_ne_zero_iff f f.injective).mpr c1
  have k5:f N≠0:=(map_ne_zero_iff f f.injective).mpr c4
  have k7:f O^2-4*f N≠0:=by
   have:f O^2-4*f N=f (O^2-4*N):=by simp [map_ofNat]
   rw [this];exact (map_ne_zero_iff f f.injective).mpr c9
  have v0:f l≠0:=(map_ne_zero_iff f f.injective).mpr f5
  have H1:f l^3+f F*f l^2+f D*f l≠0:=by
   have:f l^3+f F*f l^2+f D*f l=f (l^3+F*l^2+D*l):=by
    simp
   rw [this];exact (map_ne_zero_iff f f.injective).mpr p6
  have E3:f μ≠0:=(map_ne_zero_iff f f.injective).mpr m3
  have z7:f m9^2=f μ:=by rw [<- map_pow,l2]
  have n3:3*f l^4+4*f F*f l^3+6*f D*f l^2-f D^2=0:=by
   have:=congr_arg f c6;simpa [map_ofNat] using this
  have L7:b0 (f F) (f D) (f l)=f (b0 F D l):=by simp [b0,map_ofNat]
  have K1:c7 (f F) (f D) (f l)=f (c7 F D l):=by simp [c7,map_ofNat]
  have L6:a0 (f F) (f D) (f l)=f (a0 F D l):=by simp [a0,L7,K1]
  have k3:f O=(f F+3*a0 (f F) (f D) (f l))/f μ:=by
   rw [d0,L6];simp [map_ofNat]
  have f1:f N=(f D-5*b0 (f F) (f D) (f l)+2*f F*a0 (f F) (f D) (f l)+3*(a0 (f F) (f D) (f l))^2)/f μ^2:=by
   rw [a5,L7,L6];simp [map_ofNat]
  apply g7 f (F:=O) (D:=N) rfl rfl;rw [map_add,l8 f t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 a k4 k6 k5 k7 v0 E3 z7 n3 k3 f1 rfl rfl rfl rfl rfl rfl rfl (d2+d1),l8 f t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 a k4 k6 k5 k7 v0 E3 z7 n3 k3 f1 rfl rfl rfl rfl rfl rfl rfl d2,l8 f t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 a k4 k6 k5 k7 v0 E3 z7 n3 k3 f1 rfl rfl rfl rfl rfl rfl rfl d1,map_add];exact u8 a k4 k6 k5 k7 v0 H1 E3 z7 n3 k3 f1 _ _
lemma m1 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {F D O N l μ m9:K} {t:(2:K)≠0} {b3:D≠0} {c1:F^2-4*D≠0} {c4:N≠0} {c9:O^2-4*N≠0} {f5:l≠0} {p6:l^3+F*l^2+D*l≠0} {m3 : μ≠0} {l2:m9^2 = μ} {c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0} {d0:O=(F+3*a0 F D l) / μ} {a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2} {i1 g3 n2 l6 k8 I7 H4:L} {h2':(2:L)≠0} {k4:g3≠0} {k6:i1^2-4*g3≠0} {k5:l6≠0} {k7:n2^2-4*l6≠0} {v0:k8≠0} {H1:k8^3+i1*k8^2+g3*k8≠0} {E3:I7≠0} {z7:H4^2=I7} {n3:3*k8^4+4*i1*k8^3+6*g3*k8^2-g3^2=0} {k3:n2=(i1+3*a0 i1 g3 k8)/I7} {f1:l6=(g3-5*b0 i1 g3 k8+2*i1*a0 i1 g3 k8+3*(a0 i1 g3 k8)^2)/I7^2} (p2:f F=i1) (o3:f D=g3) (o2:f O=n2) (o4:f N=l6) (A3:f l=k8) (L3:f μ=I7) (J8:f m9=H4):(d6 f o2 o4).comp (y9 F D O N l μ m9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5)=(y9 i1 g3 n2 l6 k8 I7 H4 h2' k4 k6 k5 k7 v0 H1 E3 z7 n3 k3 f1).comp (d6 f p2 o3):=by
 ext P
 exact l8 f t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5
  h2' k4 k6 k5 k7 v0 E3 z7 n3 k3 f1
  p2 o3 o2 o4 A3 L3 J8 P
lemma k9 {F D O N l μ m9:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (p6:l^3+F*l^2+D*l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2) {x y:K} (h:(curveAB K F D).toAffine.Nonsingular x y) (hx:x≠l):y9 F D O N l μ m9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5 (.some x y h) = .some (c3 F D l μ x) (y*f2 F D l μ m9 x) (f9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 hx h):=by
 change uQ F D O N l μ m9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 (.some x y h)=_;simp [uQ,hx]
lemma qb5 {F D O N l μ m9:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (p6:l^3+F*l^2+D*l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2):y9 F D O N l μ m9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5 (l3 F D b3)=l3 O N c4:=by
 rw [l3,k9 _ _ _ _ _ _ _ _ _ _ _ _ _ f5.symm];simp only [l3,c3,f3,a0,zero_mul];congr 1;field_simp [f5,m3];ring
lemma A0 [IsAlgClosed K] {F D O N l μ m9:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (p6:l^3+F*l^2+D*l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2):Function.Surjective (y9 F D O N l μ m9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5):=by
 intro Q
 cases Q with
 | zero=>exact ⟨0,map_zero _⟩
 | some X' Y' hQ =>
  let p3:=b0 F D l;let s0:=c7 F D l;let D5:=a0 F D l;let a:K[X]:=X-C l;let q:K[X]:=(X-C (D5 + μ*X'))*a^2+C p3*a+C s0
  have b:q.degree≠0:=by
   have v:((X-C (D5 + μ*X'))*a^2:K[X]).Monic :=
    (monic_X_sub_C _).mul ((monic_X_sub_C _).pow 2)
   have p:((X-C (D5 + μ*X'))*a^2:K[X]).natDegree=3:=by
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ((monic_X_sub_C _).pow 2).ne_zero,natDegree_X_sub_C,natDegree_pow,natDegree_X_sub_C]
   have r:(C p3*a+C s0:K[X]).natDegree < 3:=by
    calc (C p3*a+C s0:K[X]).natDegree
     <= max (C p3*a:K[X]).natDegree (C s0:K[X]).natDegree :=
      natDegree_add_le _ _
     _ < 3:=by
      apply max_lt
      · calc (C p3*a:K[X]).natDegree
         <= (C p3:K[X]).natDegree+a.natDegree:=natDegree_mul_le
         _=0+1:=by simp [a]
         _ < 3:=by norm_num
      · rw [natDegree_C];norm_num
   have i:q=(X-C (D5 + μ*X'))*a^2+(C p3*a+C s0):=by ring
   have k:q.natDegree=3:=by
    rw [i,natDegree_add_eq_left_of_natDegree_lt (p ▸ r),p]
   have m:q≠0:=by
    intro h0;rw [h0,natDegree_zero] at k;norm_num at k
   rw [degree_eq_natDegree m,k];decide
  obtain ⟨x,hxroot⟩:=IsAlgClosed.exists_root q b;rw [IsRoot] at hxroot
  have s:x≠l:=by
   intro hxx0;rw [hxx0] at hxroot;simp only [q,a,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C,sub_self,zero_pow two_ne_zero,mul_zero,zero_add] at hxroot
   have K1:s0≠0:=by
    have h4:=n4 t;exact mul_ne_zero h4 p6
   exact K1 hxroot
  have u:c3 F D l μ x=X':=by
   have c:x-l≠0:=sub_ne_zero.mpr s;simp only [q,a,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C] at hxroot;simp only [c3,f3];field_simp [c,m3];linear_combination hxroot
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_eq_mul_self (x^3+F*x^2+D*x)
  have e:(curveAB K F D).toAffine.Nonsingular x y :=
   (a8 t b3 c1).mpr (by rw [sq,<- hy])
  have g:=k9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5 e s;have n:=(Point.X_eq_iff (h₁:=f9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 s e) (h₂:=hQ)).mp u
  rcases n with heq | hneg
  · exact ⟨.some x y e,g.trans heq⟩
  · refine ⟨-.some x y e,?_⟩;rw [map_neg,g,hneg,neg_neg]
noncomputable def qaS (F D l:K):K[X] :=
 (X-C (a0 F D l))*(X-C l)^2+C (b0 F D l)*(X-C l)+C (c7 F D l)
noncomputable def tK (l μ:K):K[X]:=C μ*(X-C l)^2
noncomputable def qaT (F D l:K):K[X] :=
 (X-C l)^3-C (b0 F D l)*(X-C l)-C (2*c7 F D l)
noncomputable def qak (l μ m9:K):K[X]:=C (μ*m9)*(X-C l)^3
omit [DecidableEq K] in
lemma qaB {l μ:K} (m3 : μ≠0):tK l μ≠0 :=
 mul_ne_zero (C_ne_zero.mpr m3) ((monic_X_sub_C l).pow 2).ne_zero
omit [DecidableEq K] in
lemma qaC {l μ m9:K} (m3 : μ≠0) (l2:m9≠0):qak l μ m9≠0 :=
 mul_ne_zero (C_ne_zero.mpr (mul_ne_zero m3 l2))
  ((monic_X_sub_C l).pow 3).ne_zero
lemma qb4 {F D O N l μ m9:K} (t:(2:K)≠0) (b3:D≠0) (c1:F^2-4*D≠0) (c4:N≠0) (c9:O^2-4*N≠0) (f5:l≠0) (p6:l^3+F*l^2+D*l≠0) (m3 : μ≠0) (l2:m9^2 = μ) (c6:3*l^4+4*F*l^3+6*D*l^2-D^2=0) (d0:O=(F+3*a0 F D l) / μ) (a5:N=(D-5*b0 F D l+2*F*a0 F D l+3*(a0 F D l)^2) / μ^2) {x y:K} (h:(curveAB K F D).toAffine.Nonsingular x y) (hq:(tK l μ).eval x≠0):∃ h',y9 F D O N l μ m9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5 (.some x y h) = .some ((qaS F D l).eval x/(tK l μ).eval x) (y*((qaT F D l).eval x/(qak l μ m9).eval x)) h':=by
 have B2:m9≠0:=fun h0=>m3 (by rw [<- l2,h0,zero_pow two_ne_zero])
 have e:x≠l:=by
  intro hxx0;apply hq;simp [tK,hxx0]
 have a:x-l≠0:=sub_ne_zero.mpr e
 have b:(qaS F D l).eval x/(tK l μ).eval x=c3 F D l μ x:=by
  simp only [qaS,tK,c3,f3,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C];field_simp [a,m3];ring
 have c:(qaT F D l).eval x/(qak l μ m9).eval x=f2 F D l μ m9 x:=by
  simp only [qaT,qak,f2,i6,eval_sub,eval_mul,eval_pow,eval_X,eval_C];field_simp [a,m3,B2]
 rw [b,c];exact ⟨f9 t b3 c1 c4 c9 f5 m3 l2 c6 d0 a5 e h,k9 t b3 c1 c4 c9 f5 p6 m3 l2 c6 d0 a5 h e⟩
end Velu3
section Z4Engine
structure Z4 where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
def A1:Z4:=⟨0,0,0,0⟩
def I9:Z4:=⟨1,0,0,0⟩
def J0 (x y:Z4):Z4:=⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def J1 (x:Z4):Z4:=⟨-x.a,-x.b,-x.c,-x.d⟩
def H5 (x y:Z4):Z4:=⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def D6 (x y:Z4):Z4 :=
 ⟨x.a*y.a+5*x.b*y.b-x.c*y.c-5*x.d*y.d,x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,x.a*y.c+5*x.b*y.d+x.c*y.a+5*x.d*y.b,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def H6 (x:Z4) : ℕ->Z4
 | 0=>I9
 | n+1=>D6 (H6 x n) x
def z0 (x:Z4):Bool:=x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0
abbrev z (a b c d : ℤ):Z4:=⟨a,b,c,d⟩
def j2:List Z4->List Z4->List Z4
 | [],q=>q
 | p,[]=>p
 | a :: as,b :: bs=>J0 a b :: j2 as bs
def w8:List Z4->List Z4
 | []=>[]
 | a :: as=>J1 a :: w8 as
def j5:List Z4->List Z4->List Z4
 | [],q=>w8 q
 | p,[]=>p
 | a :: as,b :: bs=>H5 a b :: j5 as bs
def a9 (c:Z4):List Z4->List Z4
 | []=>[]
 | a :: as=>D6 c a :: a9 c as
def b1:List Z4->List Z4->List Z4
 | [],_=>[]
 | a :: as,q=>j2 (a9 a q) (A1 :: b1 as q)
def q7:List Z4->Bool
 | []=>true
 | c :: cs=>z0 c && q7 cs
variable {K:Type*} [CommRing K]
def Z (w j:K) (x:Z4):K :=
 (x.a:K)+(x.b:K)*w+(x.c:K)*j+(x.d:K)*w*j
lemma y5 (w j:K):Z w j A1=0:=by
 simp [Z,A1]
lemma I1 (w j:K):Z w j I9=1:=by
 simp [Z,I9]
lemma u0 (w j:K) (x y:Z4):Z w j (J0 x y)=Z w j x+Z w j y:=by
 simp only [Z,J0,Int.cast_add];ring
lemma I2 (w j:K) (x:Z4):Z w j (J1 x) = -Z w j x:=by
 simp only [Z,J1,Int.cast_neg];ring
lemma w9 (w j:K) (x y:Z4):Z w j (H5 x y)=Z w j x-Z w j y:=by
 simp only [Z,H5,Int.cast_sub];ring
lemma h7 {w j:K} (H:w^2=5) (J:j^2 = -1) (x y:Z4):Z w j (D6 x y)=Z w j x*Z w j y:=by
 simp only [Z,D6,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat];linear_combination
  -((x.b:K)*(y.b:K)+(x.d:K)*(y.d:K)*j^2+((x.b:K)*(y.d:K)+(x.d:K)*(y.b:K))*j)*H -
  ((x.c:K)*(y.c:K)+5*(x.d:K)*(y.d:K)+((x.c:K)*(y.d:K)+(x.d:K)*(y.c:K))*w)*J
lemma m4 {w j:K} (H:w^2=5) (J:j^2 = -1) (x:Z4) (n : ℕ):Z w j (H6 x n)=(Z w j x)^n:=by
 induction n with
 | zero=>simp [H6,I1]
 | succ k ih=>rw [H6,h7 H J,ih,pow_succ]
lemma i0 (w j:K) {x:Z4} (hx:z0 x=true):Z w j x=0:=by
 simp only [z0,Bool.and_eq_true,beq_iff_eq] at hx;rcases hx with ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩;simp [Z,ha,hb,hc,hd]
lemma d3 {w j:K} (H:w^2=5) (J:j^2 = -1) {x cof:Z4} {n : ℤ} (hmul:z0 (H5 (D6 x cof) (z n 0 0 0))=true) (hn:(n:K)≠0):Z w j x≠0:=by
 intro h0;have a:=i0 w j hmul;rw [w9,h7 H J,h0,zero_mul] at a;simp only [Z,Int.cast_zero,zero_mul,add_zero,zero_sub,neg_eq_zero] at a;exact hn a
def U (w j x:K):List Z4->K
 | []=>0
 | c :: cs=>Z w j c+x*U w j x cs
@[simp] lemma e0 (w j x:K):U w j x []=0:=rfl
@[simp] lemma b5 (w j x:K) (c:Z4) (cs:List Z4):U w j x (c :: cs)=Z w j c+x*U w j x cs:=rfl
lemma e8 (w j x:K) (p q:List Z4):U w j x (j2 p q)=U w j x p+U w j x q:=by
 induction p generalizing q with
 | nil=>simp [j2]
 | cons a as ih =>
  cases q with
  | nil=>simp [j2]
  | cons b bs =>
   simp only [j2,b5,u0,ih];ring
lemma x4 (w j x:K) (p:List Z4):U w j x (w8 p) = -U w j x p:=by
 induction p with
 | nil=>simp [w8]
 | cons a as ih =>
  simp only [w8,b5,I2,ih];ring
lemma f6 (w j x:K) (p q:List Z4):U w j x (j5 p q)=U w j x p-U w j x q:=by
 induction p generalizing q with
 | nil=>simp [j5,x4]
 | cons a as ih =>
  cases q with
  | nil=>simp [j5]
  | cons b bs =>
   simp only [j5,b5,w9,ih];ring
lemma a7 {w j:K} (H:w^2=5) (J:j^2 = -1) (x:K) (c:Z4) (p:List Z4):U w j x (a9 c p)=Z w j c*U w j x p:=by
 induction p with
 | nil=>simp [a9]
 | cons a as ih =>
  simp only [a9,b5,h7 H J,ih];ring
lemma b7 {w j:K} (H:w^2=5) (J:j^2 = -1) (x:K) (p q:List Z4):U w j x (b1 p q)=U w j x p*U w j x q:=by
 induction p with
 | nil=>simp [b1]
 | cons a as ih =>
  simp only [b1,e8,a7 H J,b5,y5,zero_add,ih];ring
lemma p9 (w j x:K) {p:List Z4} (hp:q7 p=true):U w j x p=0:=by
 induction p with
 | nil=>rfl
 | cons c cs ih =>
  simp only [q7,Bool.and_eq_true] at hp;rw [b5,i0 w j hp.1,ih hp.2,mul_zero,add_zero]
lemma b8 (w j x:K) {p q:List Z4} (h:q7 (j5 p q)=true):U w j x p=U w j x q:=by
 have a:=p9 w j x h;rw [f6] at a;exact sub_eq_zero.mp a
def c5 (w j:K):List Z4->K[X]
 | []=>0
 | c :: cs=>C (Z w j c)+X*c5 w j cs
lemma d4 (w j x:K) (p:List Z4):(c5 w j p).eval x=U w j x p:=by
 induction p with
 | nil=>simp [c5]
 | cons c cs ih =>
  simp [c5,ih]
lemma c0 (w j:K):∀ (p:List Z4) (k : ℕ),(c5 w j p).coeff k=match p[k]? with | none=>0 | some c=>Z w j c
 | [],k=>by simp [c5]
 | c :: cs,0=>by simp [c5]
 | c :: cs,k+1=>by
  simp [c5,coeff_X_mul,c0 w j cs k]
lemma f4 (w j:K):∀ (p:List Z4),(c5 w j p).natDegree <= p.length-1
 | []=>by simp [c5]
 | [c]=>by simp [c5]
 | c :: d :: cs=>by
  have ih:=f4 w j (d :: cs);simp only [c5,List.length_cons] at ih ⊢;refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · simp
  · refine le_trans natDegree_mul_le ?_;have hx:(X:K[X]).natDegree <= 1:=natDegree_X_le;omega
end Z4Engine
section CMCurves
def E {K:Type*} [CommRing K] (w j:K):WeierstrassCurve K :=
 curveAB K (4*(1+j)) (2*j*(2-w))
def Esig {K:Type*} [CommRing K] (w j:K):WeierstrassCurve K :=
 curveAB K (4*(1-j)) (-2*j*(2+w))
lemma J2 {K:Type*} [CommRing K] (w j x y:K):(E w j).toAffine.negY x y = -y:=b4 _ _ x y
lemma y6 {K:Type*} [Field K] (w j x y:K) (h:(E w j).toAffine.Nonsingular x y) : -(Point.some x y h)=Point.some x (-y) (by
 have h':=(nonsingular_neg x y).mpr h
 rwa [J2] at h'):=by
 rw [Point.neg_some,Point.some.injEq];exact ⟨rfl,J2 w j x y⟩
section CurveNonsingular
variable {K:Type*} [Field K] {w j:K}
lemma x0 (H:w^2=5):w^3=5*w:=by linear_combination w*H
lemma j6 (J:j^2 = -1):j^3 = -j:=by linear_combination j*J
lemma H7 (J:j^2 = -1):j^4=1:=by linear_combination (j^2-1)*J
lemma l5 (J:j^2 = -1):j≠0:=by
 intro h0;rw [h0,zero_pow two_ne_zero] at J;exact one_ne_zero (neg_eq_zero.mp J.symm)
lemma F7 (H:w^2=5) (h5:(5:K)≠0):w≠0:=by
 intro h0;rw [h0,zero_pow two_ne_zero] at H;exact h5 H.symm
lemma q8 (H:w^2=5):(2-w:K)≠0:=by
 intro h0
 have a:(2-w)*(2+w) = -1:=by linear_combination -H
 rw [h0,zero_mul] at a;exact one_ne_zero (neg_eq_zero.mp a.symm)
lemma q9 (H:w^2=5):(2+w:K)≠0:=by
 intro h0
 have a:(2-w)*(2+w) = -1:=by linear_combination -H
 rw [h0,mul_zero] at a;exact one_ne_zero (neg_eq_zero.mp a.symm)
lemma e6 (J:j^2 = -1) (t:(2:K)≠0):(1+j:K)≠0:=by
 intro h0
 have a:(1+j)*(1-j)=2:=by linear_combination -J
 rw [h0,zero_mul] at a;exact t a.symm
lemma e2 (J:j^2 = -1) (t:(2:K)≠0):(1-j:K)≠0:=by
 intro h0
 have a:(1+j)*(1-j)=2:=by linear_combination -J
 rw [h0,mul_zero] at a;exact t a.symm
lemma E_B_ne_zero (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(2*j*(2-w):K)≠0 :=
 mul_ne_zero (mul_ne_zero t (l5 J)) (q8 H)
lemma I3 (J:j^2 = -1):((4*(1+j))^2-4*(2*j*(2-w)):K)=8*j*(2+w):=by
 linear_combination 16*J
lemma E_disc_ne_zero (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):((4*(1+j))^2-4*(2*j*(2-w)):K)≠0:=by
 rw [I3 J];have a:=n8 t;exact mul_ne_zero (mul_ne_zero a (l5 J)) (q9 H)
lemma n1 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (x y:K):(E w j).toAffine.Nonsingular x y↔y^2=x^3+4*(1+j)*x^2+2*j*(2-w)*x :=
 a8 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
lemma Esig_B_ne_zero (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(-2*j*(2+w):K)≠0 :=
 mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr t) (l5 J)) (q9 H)
lemma E1 (J:j^2 = -1):((4*(1-j))^2-4*(-2*j*(2+w)):K) = -8*j*(2-w):=by
 linear_combination 16*J
lemma Esig_disc_ne_zero (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):((4*(1-j))^2-4*(-2*j*(2+w)):K)≠0:=by
 rw [E1 J]
 have a:(-8:K)≠0:=by
  have:(-8:K) = -(2^3):=by norm_num
  rw [this];exact neg_ne_zero.mpr (pow_ne_zero 3 t)
 exact mul_ne_zero (mul_ne_zero a (l5 J)) (q8 H)
def eta_x₀ (w j:K):K:=(-2+w-5*j+2*j*w)/3
def eta_μ (w j:K):K:=w+2*j
def eta_sμ (w j:K):K:=(1+w)/2+j*(w-1)/2
def etaSig_x₀ (w j:K):K:=(-2-w+5*j+2*j*w)/3
def e9 (w j:K):K := -w-2*j
def g2 (w j:K):K:=(1-w)/2+j*(w+1)/2
def ud (w j:K):K:=(-5-2*w+2*j+j*w)/3
def us (w j:K):K:=w-2*j
def uR (w j:K):K:=(1+w)/2-j*(w-1)/2
lemma uH (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):eta_x₀ w j≠0:=by
 intro h0
 have a:eta_x₀ w j*(1+w/2+5*j/2+j*w)=1:=by
  simp only [eta_x₀];field_simp [t,o];ring_nf;rw [H,J];ring
 rw [h0,zero_mul] at a;exact zero_ne_one a
lemma A4 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):(eta_x₀ w j)^3+4*(1+j)*(eta_x₀ w j)^2+2*j*(2-w)*eta_x₀ w j=(-20+8*w+56*j-28*j*w)/27:=by
 have a:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 simp only [eta_x₀];field_simp [o,a];ring_nf;rw [x0 H,H,j6 J,J];ring
lemma uZ (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(eta_x₀ w j)^3+4*(1+j)*(eta_x₀ w j)^2+2*j*(2-w)*eta_x₀ w j≠0:=by
 rw [A4 H J o]
 have c:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 have a:((216 : ℤ):K)≠0:=by
  have:((216 : ℤ):K)=2^3*3^3:=by norm_num
  rw [this];exact mul_ne_zero (pow_ne_zero 3 t) (pow_ne_zero 3 o)
 have b:(-20+8*w+56*j-28*j*w:K)≠0:=by
  have e:(-20+8*w+56*j-28*j*w:K)=Z w j (z (-20) 8 56 (-28)):=by
   simp [Z];ring
  rw [e];exact d3 H J (cof:=z (-5) (-2) 14 7) (n:=216) rfl a
 exact div_ne_zero b c
lemma un (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):eta_μ w j≠0:=by
 intro h0
 have a:eta_μ w j*(w-2*j)=9:=by
  simp only [eta_μ];linear_combination H-4*J
 rw [h0,zero_mul] at a;have b:=n9 o;exact b a.symm
lemma tf (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(eta_sμ w j)^2=eta_μ w j:=by
 simp only [eta_sμ,eta_μ];have a:=n4 t;field_simp [t,a];linear_combination (1+2*j+j^2)*H+(6-2*w)*J
lemma tI (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):3*(eta_x₀ w j)^4+4*(4*(1+j))*(eta_x₀ w j)^3+6*(2*j*(2-w))*(eta_x₀ w j)^2-(2*j*(2-w))^2=0:=by
 have c:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 simp only [eta_x₀];field_simp [o,c]
 have g:(-2+w-5*j+2*j*w:K)=Z w j ⟨-2,1,-5,2⟩:=by
  simp [Z];ring
 have i:(4*(1+j):K)=Z w j ⟨4,0,4,0⟩:=by simp [Z];ring
 have k:(2*j*(2-w):K)=Z w j ⟨0,0,4,-2⟩:=by simp [Z];ring
 have e:(4:K)=Z w j ⟨4,0,0,0⟩:=by simp [Z]
 have a:(18:K)=Z w j ⟨18,0,0,0⟩:=by simp [Z]
 have b:(27:K)=Z w j ⟨27,0,0,0⟩:=by simp [Z]
 have m:(-2+w-5*j+2*j*w)^4+4*(4*(1+j))*(-2+w-5*j+2*j*w)^3+18*(2*j*(2-w))*(-2+w-5*j+2*j*w)^2 -
  27*(2*j*(2-w))^2=0:=by
  rw [g,i,k,e,a,b,<- m4 H J _ 4,<- m4 H J _ 3,<- m4 H J _ 2,<- m4 H J _ 2,<- h7 H J,<- h7 H J,<- h7 H J,<- h7 H J,<- h7 H J,<- u0,<- u0,<- w9];exact i0 w j rfl
 linear_combination m
lemma z1 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):b0 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j)=(-24+16*w-8*j)/3:=by
 simp only [b0,eta_x₀];field_simp [o];ring_nf;rw [H,J];ring
lemma B5 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):c7 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j)=(-80+32*w+224*j-112*j*w)/27:=by
 simp only [c7];rw [A4 H J o];ring
lemma B6 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):a0 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j)=(4+4*w+4*j-4*j*w)/3:=by
 have f5:=uH H J t o
 have a:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 simp only [a0];rw [z1 H J o,B5 H J o];field_simp [f5,o,a];simp only [eta_x₀];field_simp [o];ring_nf;rw [x0 H,H,j6 J,J];ring
lemma qau (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):4*(1-j)=(4*(1+j)+3*a0 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j))/eta_μ w j:=by
 have m3:=un H J o;rw [eta_μ] at m3;rw [B6 H J t o,eta_μ,eq_div_iff m3];field_simp [o];ring_nf;rw [J];ring
lemma qat (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) : -2*j*(2+w)=(2*j*(2-w)-5*b0 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j)+2*(4*(1+j))*a0 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j)+3*(a0 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j))^2)/(eta_μ w j)^2:=by
 have m3:=un H J o;rw [eta_μ] at m3;rw [z1 H J o,B6 H J t o,eta_μ,eq_div_iff (pow_ne_zero 2 m3)];field_simp [o];ring_nf;rw [x0 H,H,j6 J,J];ring
lemma g0 (w j:K):etaSig_x₀ w j=eta_x₀ (-w) (-j):=by
 simp only [etaSig_x₀,eta_x₀];ring
lemma l9 (w j:K):e9 w j=eta_μ (-w) (-j):=by
 simp only [e9,eta_μ];ring
lemma x5 (w j:K):g2 w j=eta_sμ (-w) (-j):=by
 simp only [g2,eta_sμ];ring
lemma uj (H:w^2=5):(-w)^2=5:=by rw [neg_sq,H]
lemma uf (J:j^2 = -1):(-j)^2 = -1:=by rw [neg_sq,J]
lemma tj (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):etaSig_x₀ w j≠0:=by
 rw [g0];exact uH (uj H) (uf J) t o
lemma tx (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(etaSig_x₀ w j)^3+4*(1-j)*(etaSig_x₀ w j)^2+(-2*j*(2+w))*etaSig_x₀ w j≠0:=by
 have h:=uZ (uj H) (uf J) t o;rw [g0];convert h using 1;ring
lemma ts (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):e9 w j≠0:=by
 rw [l9];exact un (uj H) (uf J) o
lemma qa3 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(g2 w j)^2=e9 w j:=by
 rw [x5,l9];exact tf (uj H) (uf J) t
lemma qa4 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):3*(etaSig_x₀ w j)^4+4*(4*(1-j))*(etaSig_x₀ w j)^3+6*(-2*j*(2+w))*(etaSig_x₀ w j)^2-(-2*j*(2+w))^2=0:=by
 have h:=tI (uj H) (uf J) o;rw [g0];convert h using 1;ring
lemma qaG (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):4*(1+j)=(4*(1-j)+3*a0 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j))/e9 w j:=by
 have h:=qau (uj H) (uf J) t o;rw [g0,l9]
 have a:(4*(1-j):K)=4*(1 + -j):=by ring
 have b:(-2*j*(2+w):K)=2 * -j*(2 - -w):=by ring
 have c:(4*(1+j):K)=4*(1 - -j):=by ring
 rw [a,b,c];exact h
lemma qaF (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):2*j*(2-w)=(-2*j*(2+w)-5*b0 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j)+2*(4*(1-j))*a0 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j)+3*(a0 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j))^2)/(e9 w j)^2:=by
 have h:=qat (uj H) (uf J) t o;rw [g0,l9]
 have a:(4*(1-j):K)=4*(1 + -j):=by ring
 have b:(-2*j*(2+w):K)=2 * -j*(2 - -w):=by ring
 have c:(2*j*(2-w):K) = -2 * -j*(2 + -w):=by ring
 rw [a,b,c];exact h
lemma E5 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):b0 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j)=(-24-16*w+8*j)/3:=by
 have h:=z1 (uj H) (uf J) o;rw [g0]
 have a:(4*(1-j):K)=4*(1 + -j):=by ring
 have b:(-2*j*(2+w):K)=2 * -j*(2 - -w):=by ring
 rw [a,b,h];ring
lemma E6 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):c7 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j)=(-80-32*w-224*j-112*j*w)/27:=by
 have h:=B5 (uj H) (uf J) o;rw [g0]
 have a:(4*(1-j):K)=4*(1 + -j):=by ring
 have b:(-2*j*(2+w):K)=2 * -j*(2 - -w):=by ring
 rw [a,b,h];ring
lemma uX (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):ud w j≠0:=by
 intro h0
 have a:ud w j*(-5/2+w+j-j*w/2)=1:=by
  simp only [ud];field_simp [t,o];ring_nf;rw [H,J];ring
 rw [h0,zero_mul] at a;exact zero_ne_one a
lemma v7 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):(ud w j)^3+4*(1-j)*(ud w j)^2+(-2*j*(2+w))*ud w j=(-56-28*w-20*j-8*j*w)/27:=by
 have a:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 simp only [ud];field_simp [o,a];ring_nf;rw [x0 H,H,j6 J,J];ring
lemma ty (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(ud w j)^3+4*(1-j)*(ud w j)^2+(-2*j*(2+w))*ud w j≠0:=by
 rw [v7 H J o]
 have c:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 have a:((216 : ℤ):K)≠0:=by
  have:((216 : ℤ):K)=2^3*3^3:=by norm_num
  rw [this];exact mul_ne_zero (pow_ne_zero 3 t) (pow_ne_zero 3 o)
 have b:(-56-28*w-20*j-8*j*w:K)≠0:=by
  have e:(-56-28*w-20*j-8*j*w:K)=Z w j (z (-56) (-28) (-20) (-8)):=by simp [Z];ring
  rw [e];exact d3 H J (cof:=z 14 (-7) 5 (-2)) (n:=216) rfl a
 exact div_ne_zero b c
lemma uw (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):us w j≠0:=by
 intro h0
 have a:us w j*(w+2*j)=9:=by
  simp only [us];linear_combination H-4*J
 rw [h0,zero_mul] at a;have b:=n9 o;exact b a.symm
lemma tE (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(uR w j)^2=us w j:=by
 simp only [uR,us];have a:=n4 t;field_simp [t,a];linear_combination (1-2*j+j^2)*H+(6-2*w)*J
lemma qa5 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):3*(ud w j)^4+4*(4*(1-j))*(ud w j)^3+6*(-2*j*(2+w))*(ud w j)^2-(-2*j*(2+w))^2=0:=by
 have c:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 simp only [ud];field_simp [o,c]
 have g:(-5-2*w+2*j+j*w:K)=Z w j ⟨-5,-2,2,1⟩:=by
  simp [Z];ring
 have i:(4*(1-j):K)=Z w j ⟨4,0,-4,0⟩:=by simp [Z];ring
 have k:(-2*j*(2+w):K)=Z w j ⟨0,0,-4,-2⟩:=by simp [Z];ring
 have e:(4:K)=Z w j ⟨4,0,0,0⟩:=by simp [Z]
 have a:(18:K)=Z w j ⟨18,0,0,0⟩:=by simp [Z]
 have b:(27:K)=Z w j ⟨27,0,0,0⟩:=by simp [Z]
 have m:(-5-2*w+2*j+j*w)^4+4*(4*(1-j))*(-5-2*w+2*j+j*w)^3+18*(-2*j*(2+w))*(-5-2*w+2*j+j*w)^2 -
  27*(-2*j*(2+w))^2=0:=by
  rw [g,i,k,e,a,b,<- m4 H J _ 4,<- m4 H J _ 3,<- m4 H J _ 2,<- m4 H J _ 2,<- h7 H J,<- h7 H J,<- h7 H J,<- h7 H J,<- h7 H J,<- u0,<- u0,<- w9];exact i0 w j rfl
 linear_combination m
lemma s3 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):b0 (4*(1-j)) (-2*j*(2+w)) (ud w j)=(24+16*w+8*j)/3:=by
 simp only [b0,ud];field_simp [o];ring_nf;rw [H,J];ring
lemma v8 (H:w^2=5) (J:j^2 = -1) (o:(3:K)≠0):c7 (4*(1-j)) (-2*j*(2+w)) (ud w j)=(-224-112*w-80*j-32*j*w)/27:=by
 simp only [c7];rw [v7 H J o];ring
lemma v9 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):a0 (4*(1-j)) (-2*j*(2+w)) (ud w j)=(4+4*w-4*j+4*j*w)/3:=by
 have f5:=uX H J t o
 have a:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this];exact pow_ne_zero 3 o
 simp only [a0];rw [s3 H J o,v8 H J o];field_simp [f5,o,a];simp only [ud];field_simp [o];ring_nf;rw [x0 H,H,j6 J,J];ring
lemma qaI (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):4*(1+j)=(4*(1-j)+3*a0 (4*(1-j)) (-2*j*(2+w)) (ud w j))/us w j:=by
 have m3:=uw H J o;rw [us] at m3;rw [v9 H J t o,us,eq_div_iff m3];field_simp [o];ring_nf;rw [J];ring
lemma qaH (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):2*j*(2-w)=(-2*j*(2+w)-5*b0 (4*(1-j)) (-2*j*(2+w)) (ud w j)+2*(4*(1-j))*a0 (4*(1-j)) (-2*j*(2+w)) (ud w j)+3*(a0 (4*(1-j)) (-2*j*(2+w)) (ud w j))^2)/(us w j)^2:=by
 have m3:=uw H J o;rw [us] at m3;rw [s3 H J o,v9 H J t o,us,eq_div_iff (pow_ne_zero 2 m3)];field_simp [o];ring_nf;rw [x0 H,H,j6 J,J];ring
end CurveNonsingular
section CMIsogenies
variable {K:Type*} [Field K] [DecidableEq K]
omit [DecidableEq K] in
lemma B7 {j:K} (J:j^2 = -1) (t:(2:K)≠0):((-1+j)/4)^2=(j/2)^3:=by
 have a:=n4 t;field_simp [t,a];ring_nf;rw [j6 J,J];ring
omit [DecidableEq K] in
lemma B8 {j:K} (J:j^2 = -1) (t:(2:K)≠0):4*(1-j) = -2*(j/2)*(4*(1+j)):=by
 field_simp [t];ring_nf;rw [J];ring
omit [DecidableEq K] in
lemma B9 {w j:K} (J:j^2 = -1) (t:(2:K)≠0) : -2*j*(2+w)=(j/2)^2*((4*(1+j))^2-4*(2*j*(2-w))):=by
 field_simp [t];ring_nf;rw [H7 J,j6 J,J];ring
omit [DecidableEq K] in
lemma x6 {j:K} (J:j^2 = -1) (t:(2:K)≠0):((-1-j)/4)^2=(-j/2)^3:=by
 have a:=n4 t;field_simp [t,a];ring_nf;rw [j6 J,J];ring
omit [DecidableEq K] in
lemma x7 {j:K} (J:j^2 = -1) (t:(2:K)≠0):4*(1+j) = -2*(-j/2)*(4*(1-j)):=by
 field_simp [t];ring_nf;rw [J];ring
omit [DecidableEq K] in
lemma x8 {w j:K} (J:j^2 = -1) (t:(2:K)≠0):2*j*(2-w)=(-j/2)^2*((4*(1-j))^2-4*(-2*j*(2+w))):=by
 field_simp [t];ring_nf;rw [H7 J,j6 J,J];ring
def phi2 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(E w j).toAffine.Point →+ (Esig w j).toAffine.Point :=
 A8 (4*(1+j)) (2*j*(2-w)) (4*(1-j)) (-2*j*(2+w))
  (j/2) ((-1+j)/4)
  t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (div_ne_zero (l5 J) t)
  (B7 J t) (B8 J t) (B9 J t)
def phi2Sig {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(Esig w j).toAffine.Point →+ (E w j).toAffine.Point :=
 A8 (4*(1-j)) (-2*j*(2+w)) (4*(1+j)) (2*j*(2-w))
  (-j/2) ((-1-j)/4)
  t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (div_ne_zero (neg_ne_zero.mpr (l5 J)) t)
  (x6 J t) (x7 J t) (x8 J t)
def eta {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(E w j).toAffine.Point →+ (Esig w j).toAffine.Point :=
 y9 (4*(1+j)) (2*j*(2-w)) (4*(1-j)) (-2*j*(2+w))
  (eta_x₀ w j) (eta_μ w j) (eta_sμ w j)
  t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (uH H J t o) (uZ H J t o)
  (un H J o) (tf H J t)
  (tI H J o) (qau H J t o) (qat H J t o)
def etaSig {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(Esig w j).toAffine.Point →+ (E w j).toAffine.Point :=
 y9 (4*(1-j)) (-2*j*(2+w)) (4*(1+j)) (2*j*(2-w))
  (etaSig_x₀ w j) (e9 w j) (g2 w j)
  t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (tj H J t o) (tx H J t o)
  (ts H J o) (qa3 H J t)
  (qa4 H J o) (qaG H J t o) (qaF H J t o)
def etaHat {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(Esig w j).toAffine.Point →+ (E w j).toAffine.Point :=
 y9 (4*(1-j)) (-2*j*(2+w)) (4*(1+j)) (2*j*(2-w))
  (ud w j) (us w j) (uR w j)
  t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (uX H J t o) (ty H J t o)
  (uw H J o) (tE H J t)
  (qa5 H J o) (qaI H J t o) (qaH H J t o)
def iota {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(E w j).toAffine.Point →+ (E w j).toAffine.Point :=
 (phi2Sig H J t).comp (eta H J t o)-AddMonoidHom.id _
def iotaSig {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(Esig w j).toAffine.Point →+ (Esig w j).toAffine.Point :=
 (phi2 H J t).comp (etaSig H J t o)-AddMonoidHom.id _
lemma phi2_some_ne {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) {x y:K} (h:(E w j).toAffine.Nonsingular x y) (hx:x≠0):phi2 H J t (.some x y h) = .some (e4 (4*(1+j)) (2*j*(2-w)) (j/2) x) (y*iso2S (2*j*(2-w)) ((-1+j)/4) x) (show (Esig w j).toAffine.Nonsingular _ _ from l7 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t) (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) (B7 J t) (B8 J t) (B9 J t) hx h) :=
 p8 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) _ _ _ _ h hx
lemma phi2Sig_some_ne {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) {x y:K} (h:(Esig w j).toAffine.Nonsingular x y) (hx:x≠0):phi2Sig H J t (.some x y h) = .some (e4 (4*(1-j)) (-2*j*(2+w)) (-j/2) x) (y*iso2S (-2*j*(2+w)) ((-1-j)/4) x) (show (E w j).toAffine.Nonsingular _ _ from l7 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) (E_B_ne_zero H J t) (E_disc_ne_zero H J t) (x6 J t) (x7 J t) (x8 J t) hx h) :=
 p8 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t) _ _ _ _ h hx
lemma qaa {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {x y:K} (h:(E w j).toAffine.Nonsingular x y) (hx:x≠eta_x₀ w j):eta H J t o (.some x y h) = .some (c3 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j) (eta_μ w j) x) (y*f2 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j) (eta_μ w j) (eta_sμ w j) x) (show (Esig w j).toAffine.Nonsingular _ _ from f9 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t) (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) (uH H J t o) (un H J o) (tf H J t) (tI H J o) (qau H J t o) (qat H J t o) hx h) :=
 k9 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (uH H J t o) (uZ H J t o)
  (un H J o) (tf H J t)
  (tI H J o) (qau H J t o) (qat H J t o) h hx
lemma tv {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {x y:K} (h:(Esig w j).toAffine.Nonsingular x y) (hx:x≠etaSig_x₀ w j):etaSig H J t o (.some x y h) = .some (c3 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j) (e9 w j) x) (y*f2 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j) (e9 w j) (g2 w j) x) (show (E w j).toAffine.Nonsingular _ _ from f9 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) (E_B_ne_zero H J t) (E_disc_ne_zero H J t) (tj H J t o) (ts H J o) (qa3 H J t) (qa4 H J o) (qaG H J t o) (qaF H J t o) hx h) :=
 k9 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (tj H J t o) (tx H J t o)
  (ts H J o) (qa3 H J t)
  (qa4 H J o) (qaG H J t o) (qaF H J t o) h hx
lemma r0 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {x y:K} (h:(Esig w j).toAffine.Nonsingular x y) (hx:x≠ud w j):etaHat H J t o (.some x y h) = .some (c3 (4*(1-j)) (-2*j*(2+w)) (ud w j) (us w j) x) (y*f2 (4*(1-j)) (-2*j*(2+w)) (ud w j) (us w j) (uR w j) x) (show (E w j).toAffine.Nonsingular _ _ from f9 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) (E_B_ne_zero H J t) (E_disc_ne_zero H J t) (uX H J t o) (uw H J o) (tE H J t) (qa5 H J o) (qaI H J t o) (qaH H J t o) hx h) :=
 k9 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (uX H J t o) (ty H J t o)
  (uw H J o) (tE H J t)
  (qa5 H J o) (qaI H J t o) (qaH H J t o) h hx
def EMap {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im'):(E w j).toAffine.Point →+ (E s5' im').toAffine.Point :=
 d6 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
def s4 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im'):(Esig w j).toAffine.Point →+ (Esig s5' im').toAffine.Point :=
 d6 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
lemma r1 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im'):Function.Injective (EMap f hs hi) :=
 g7 f _ _
lemma z2 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im'):Function.Injective (s4 f hs hi) :=
 g7 f _ _
lemma E2 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im') (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (hs5':s5'^2=5) (him':im'^2 = -1) (h2':(2:L)≠0):(s4 f hs hi).comp (phi2 H J t)=(phi2 hs5' him' h2').comp (EMap f hs hi) :=
 p7 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hi,map_ofNat])
lemma p1 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im') (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (hs5':s5'^2=5) (him':im'^2 = -1) (h2':(2:L)≠0):(EMap f hs hi).comp (phi2Sig H J t)=(phi2Sig hs5' him' h2').comp (s4 f hs hi) :=
 p7 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hi,map_ofNat])
lemma s6 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im') (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (hs5':s5'^2=5) (him':im'^2 = -1) (h2':(2:L)≠0) (h3':(3:L)≠0):(s4 f hs hi).comp (eta H J t o)=(eta hs5' him' h2' h3').comp (EMap f hs hi) :=
 m1 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [eta_x₀,hs,hi,map_ofNat]) (by simp [eta_μ,hs,hi,map_ofNat])
  (by simp [eta_sμ,hs,hi,map_ofNat])
lemma w0 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im') (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (hs5':s5'^2=5) (him':im'^2 = -1) (h2':(2:L)≠0) (h3':(3:L)≠0):(EMap f hs hi).comp (etaSig H J t o)=(etaSig hs5' him' h2' h3').comp (s4 f hs hi) :=
 m1 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [etaSig_x₀,hs,hi,map_ofNat]) (by simp [e9,hs,hi,map_ofNat])
  (by simp [g2,hs,hi,map_ofNat])
lemma r2 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im') (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (hs5':s5'^2=5) (him':im'^2 = -1) (h2':(2:L)≠0) (h3':(3:L)≠0):(EMap f hs hi).comp (etaHat H J t o)=(etaHat hs5' him' h2' h3').comp (s4 f hs hi) :=
 m1 f (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [hi,map_ofNat]) (by simp [hs,hi,map_ofNat])
  (by simp [ud,hs,hi,map_ofNat]) (by simp [us,hs,hi,map_ofNat])
  (by simp [uR,hs,hi,map_ofNat])
lemma qc2 {L:Type*} [Field L] [DecidableEq L] (f:K →+* L) {w j:K} {s5' im':L} (hs:f w=s5') (hi:f j=im') (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (hs5':s5'^2=5) (him':im'^2 = -1) (h2':(2:L)≠0) (h3':(3:L)≠0):(EMap f hs hi).comp (iota H J t o)=(iota hs5' him' h2' h3').comp (EMap f hs hi):=by
 ext P;simp only [iota,comp_apply,AddMonoidHom.sub_apply,id_apply,map_sub]
 have b:=DFunLike.congr_fun (p1 f hs hi H J t hs5' him' h2')
  (eta H J t o P)
 have a:=DFunLike.congr_fun (s6 f hs hi H J t o hs5' him' h2' h3') P;simp only [comp_apply] at b a;rw [b,a]
def uP (w j:K):(E (-w) (-j)).toAffine.Point →+ (Esig w j).toAffine.Point :=
 d6 (RingHom.id K) (by simp only [RingHom.id_apply];ring)
  (by simp only [RingHom.id_apply];ring)
def ur (w j:K):(Esig w j).toAffine.Point →+ (E (-w) (-j)).toAffine.Point :=
 d6 (RingHom.id K) (by simp only [RingHom.id_apply];ring)
  (by simp only [RingHom.id_apply];ring)
def q0 (w j:K):(Esig (-w) (-j)).toAffine.Point →+ (E w j).toAffine.Point :=
 d6 (RingHom.id K) (by simp only [RingHom.id_apply];ring)
  (by simp only [RingHom.id_apply];ring)
def i3 (w j:K):(E w j).toAffine.Point →+ (Esig (-w) (-j)).toAffine.Point :=
 d6 (RingHom.id K) (by simp only [RingHom.id_apply];ring)
  (by simp only [RingHom.id_apply];ring)
lemma k1 (w j:K):(uP w j).comp (ur w j)=AddMonoidHom.id _:=by
 ext P;cases P <;> rfl
lemma qar (w j:K):(ur w j).comp (uP w j)=AddMonoidHom.id _:=by
 ext P;cases P <;> rfl
lemma o0 (w j:K):(q0 w j).comp (i3 w j)=AddMonoidHom.id _:=by
 ext P;cases P <;> rfl
lemma l1 (w j:K):(i3 w j).comp (q0 w j)=AddMonoidHom.id _:=by
 ext P;cases P <;> rfl
lemma w1 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):phi2Sig H J t=(q0 w j).comp ((phi2 (uj H) (uf J) t).comp (ur w j)):=by
 have b:(i3 w j).comp (phi2Sig H J t)=(phi2 (uj H) (uf J) t).comp (ur w j) :=
  p7 (RingHom.id K)
   (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring)
   rfl (by dsimp only [RingHom.id_apply];ring)
 ext P;have a:=DFunLike.congr_fun (o0 w j) (phi2Sig H J t P);have c:=DFunLike.congr_fun b P;simp only [comp_apply,id_apply] at a c ⊢;rw [<- a,c]
lemma o5 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):phi2 H J t=(uP w j).comp ((phi2Sig (uj H) (uf J) t).comp (i3 w j)):=by
 have b:(ur w j).comp (phi2 H J t)=(phi2Sig (uj H) (uf J) t).comp (i3 w j) :=
  p7 (RingHom.id K)
   (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring)
   (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring)
 ext P;have a:=DFunLike.congr_fun (k1 w j) (phi2 H J t P);have c:=DFunLike.congr_fun b P;simp only [comp_apply,id_apply] at a c ⊢;rw [<- a,c]
lemma r3 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):etaSig H J t o=(q0 w j).comp ((eta (uj H) (uf J) t o).comp (ur w j)):=by
 have b:(i3 w j).comp (etaSig H J t o)=(eta (uj H) (uf J) t o).comp (ur w j) :=
  m1 (RingHom.id K)
   (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring)
   (by simp only [RingHom.id_apply,g0])
   (by simp only [RingHom.id_apply,l9])
   (by simp only [RingHom.id_apply,x5])
 ext P;have a:=DFunLike.congr_fun (o0 w j) (etaSig H J t o P);have c:=DFunLike.congr_fun b P;simp only [comp_apply,id_apply] at a c ⊢;rw [<- a,c]
lemma y7 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):eta H J t o=(uP w j).comp ((etaSig (uj H) (uf J) t o).comp (i3 w j)):=by
 have b:(ur w j).comp (eta H J t o)=(etaSig (uj H) (uf J) t o).comp (i3 w j) :=
  m1 (RingHom.id K)
   (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring) (by dsimp only [RingHom.id_apply];ring)
   (by simp only [RingHom.id_apply,etaSig_x₀,eta_x₀];ring)
   (by simp only [RingHom.id_apply,e9,eta_μ];ring)
   (by simp only [RingHom.id_apply,g2,eta_sμ];ring)
 ext P;have a:=DFunLike.congr_fun (k1 w j) (eta H J t o P);have c:=DFunLike.congr_fun b P;simp only [comp_apply,id_apply] at a c ⊢;rw [<- a,c]
lemma qa8 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):iotaSig H J t o=(uP w j).comp ((iota (uj H) (uf J) t o).comp (ur w j)):=by
 ext P;simp only [iotaSig,iota,comp_apply,AddMonoidHom.sub_apply,id_apply,map_sub];have c:=DFunLike.congr_fun (o5 H J t) (etaSig H J t o P);have e:=DFunLike.congr_fun (r3 H J t o) P
 have a:=DFunLike.congr_fun (l1 w j)
  (eta (uj H) (uf J) t o (ur w j P))
 have b:=DFunLike.congr_fun (k1 w j) P;simp only [comp_apply,id_apply] at c e a b;rw [c,e,a,b]
end CMIsogenies
end CMCurves
section NormalizedAndCompositions
def k2 {K:Type*} [Field K] (j x:K):K:=x/(1+j)
def t1 {K:Type*} [Field K] (j x:K):K:=x/(1-j)
section NormLists
def g1:List Z4:=[z 0 0 0 0,z 0 0 (-9) 0,z (-3) (-3) (-3) 3,z 2 0 0 1]
def e7:List Z4:=[z 20 (-9) 18 (-8),z 21 (-9) 9 (-3),z 9 0 0 0]
def A9:List Z4:=[z 7 (-3) 3 (-1),z 6 0 0 0]
def p5:List Z4:=[z 0 0 0 0,z 0 0 9 0,z (-3) 3 3 3,z 2 0 0 1]
def j3:List Z4:=[z 20 9 (-18) (-8),z 21 9 (-9) (-3),z 9 0 0 0]
def i7:List Z4:=[z 7 3 (-3) (-1),z 6 0 0 0]
def s7:List Z4:=[z 0 0 0 0,z 0 0 (-9) 0,z (-3) 3 (-3) (-3),z 2 0 0 (-1)]
def j9:List Z4:=[z 20 9 18 8,z 21 9 9 3,z 9 0 0 0]
def i2:List Z4:=[z 7 3 3 1,z 6 0 0 0]
def m5:Z4:=z 7 1 (-7) 1
def m6:Z4:=z 7 (-1) (-7) (-1)
def v2:List Z4:=[z 7 3 3 1,z 16 6 (-4) 0,z 7 3 (-3) (-1),z 2 0 0 0]
def C0:List Z4:=[z 7 3 (-3) (-1),z 16 6 4 0,z 7 3 3 1,z 2 0 0 0]
def r4:List Z4:=[z (-2) (-1) 0 0,z (-4) 0 0 0,z (-1) 0 0 0]
def r5:List Z4:=[z 0 0 0 0,z 2 0 0 0]
def m7:List Z4:=[z (-2) (-1) (-2) (-1),z 0 0 0 0,z 1 0 1 0]
def c8:List Z4:=[z (-2) 1 0 0,z (-4) 0 0 0,z (-1) 0 0 0]
def c2:List Z4:=[z 0 0 0 0,z 2 0 0 0]
def d7:List Z4 :=
 [z 0 0 0 0,z 1449 (-648) 0 0,z 3648 (-1632) 0 0,z 3672 (-1636) 0 0,z 1728 (-768) 0 0,z 270 (-120) 0 0,z (-64) 32 0 0,z (-24) 12 0 0,z 0 0 0 0,z 1 0 0 0]
def b2:List Z4 :=
 [z (-9) 4 0 0,z 0 0 0 0,z 12 (-6) 0 0,z 16 0 0 0,z 3 0 0 0]
def e1:List Z4:=[z 0 0 0 0,z 2 (-1) 0 0,z 4 0 0 0,z 1 0 0 0]
def z3:List Z4:=[z 2 (-1) 0 0,z 8 0 0 0,z 3 0 0 0]
def u1:List Z4:=j5 (b1 s7 j3) (b1 p5 j9)
def u2:List Z4:=j5 (b1 r4 j3) (b1 p5 r5)
def z4:List Z4:=j5 (b1 r4 j9) (b1 s7 r5)
def w2:List Z4 :=
 j2 (j2 (a9 (z 20 9 (-18) (-8)) (b1 c2 c2)) (a9 (z 21 9 (-9) (-3)) (b1 c8 c2)))
  (a9 (z 9 0 0 0) (b1 c8 c8))
def F8:List Z4 :=
 j5 (b1 z3 b2) (a9 (z 16 0 0 0) (b1 e1 e1))
end NormLists
section NormFormulas
variable {K:Type*} [Field K] {w j:K}
lemma E7 (J:j^2 = -1) (t:(2:K)≠0) {u:K} (hu:u≠0):t1 j (e4 (4*(1+j)) (2*j*(2-w)) (j/2) ((1+j)*u)) = -(u^2+4*u+(2-w))/(2*u):=by
 have a:=e6 J t;have b:=e2 J t;simp only [t1,e4];field_simp [t,a,b,hu];ring_nf;rw [j6 J,J];ring
lemma w3 (J:j^2 = -1) (t:(2:K)≠0) {v:K} (hv:v≠0):k2 j (e4 (4*(1-j)) (-2*j*(2+w)) (-j/2) ((1-j)*v)) = -(v^2+4*v+(2+w))/(2*v):=by
 have a:=e6 J t;have b:=e2 J t;simp only [k2,e4];field_simp [t,a,b,hv];ring_nf;rw [j6 J,J];ring
lemma E8 (J:j^2 = -1) (t:(2:K)≠0) {v:K} (hv:v≠0):iso2S (-2*j*(2+w)) ((-1-j)/4) ((1-j)*v)=((-1-j)/4)*(v^2-(2+w))/v^2:=by
 have a:=e2 J t;have b:=n4 t;simp only [iso2S];field_simp [t,b,a,hv];ring_nf;rw [j6 J,J];ring
lemma B1 (H:w^2=5) (J:j^2 = -1) (u:K):(U w j u A9)^2=4*U w j u e7:=by
 rw [sq,<- b7 H J,show (4:K)=Z w j (z 4 0 0 0) by simp [Z],<- a7 H J]
 exact b8 w j u rfl
lemma E9 (H:w^2=5) (J:j^2 = -1) (v:K):(U w j v i7)^2=4*U w j v j3:=by
 rw [sq,<- b7 H J,show (4:K)=Z w j (z 4 0 0 0) by simp [Z],<- a7 H J]
 exact b8 w j v rfl
lemma w4 (H:w^2=5) (J:j^2 = -1) (v:K):(U w j v i2)^2=4*U w j v j9:=by
 rw [sq,<- b7 H J,show (4:K)=Z w j (z 4 0 0 0) by simp [Z],<- a7 H J]
 exact b8 w j v rfl
lemma A2 (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (u:K):(1+j)*u-eta_x₀ w j=(1+j)*U w j u A9/6:=by
 have a:=n6 t o;simp only [eta_x₀,A9,b5,e0,Z];field_simp [t,o,a];ring_nf;rw [J];ring
lemma u9 (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (v:K):(1-j)*v-etaSig_x₀ w j=(1-j)*U w j v i7/6:=by
 have a:=n6 t o;simp only [etaSig_x₀,i7,b5,e0,Z];field_simp [t,o,a];ring_nf;rw [J];ring
lemma q1 (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (v:K):(1-j)*v-ud w j=(1-j)*U w j v i2/6:=by
 have a:=n6 t o;simp only [ud,i2,b5,e0,Z];field_simp [t,o,a];ring_nf;rw [J];ring
lemma y8 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {u:K} (hd:U w j u e7≠0):t1 j (c3 (4*(1+j)) (2*j*(2-w)) (eta_x₀ w j) (eta_μ w j) ((1+j)*u))=U w j u g1/U w j u e7:=by
 have s:=e6 J t;have v:=e2 J t;have m3:=un H J o;have h4:=n4 t;have x:=n6 t o;have r:=n9 o
 have i:(27:K)≠0:=by rw [show (27:K)=3^3 by norm_num];exact pow_ne_zero 3 o
 have y:(36:K)≠0:=by rw [show (36:K)=4*9 by norm_num];exact mul_ne_zero h4 r
 have c:U w j u A9≠0:=fun h0=>by
  have p:=B1 H J u;rw [h0,zero_pow two_ne_zero] at p;exact hd ((mul_eq_zero.mp p.symm).resolve_left h4)
 set g:=(1+j)*u-eta_x₀ w j;have a:g=(1+j)*U w j u A9/6:=A2 J t o u
 have b:g≠0:=by rw [a];exact div_ne_zero (mul_ne_zero s c) x
 have q:g^2=2*j*U w j u e7/9:=by
  rw [a,div_pow,mul_pow,B1 H J u];field_simp [t,o,x,r,y];ring_nf;rw [J];ring
 simp only [t1,c3,f3];rw [z1 H J o,B5 H J o,B6 H J t o,eta_μ];rw [eta_μ] at m3;rw [div_div,eq_div_iff hd,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero m3 v)];apply mul_right_cancel₀ (pow_ne_zero 2 b)
 have k:((1+j)*u+(-24+16*w-8*j)/3/g+(-80+32*w+224*j-112*j*w)/27/g^2-(4+4*w+4*j-4*j*w)/3)*g^2=((1+j)*u-(4+4*w+4*j-4*j*w)/3)*g^2+(-24+16*w-8*j)/3*g+(-80+32*w+224*j-112*j*w)/27:=by
  field_simp [b,o,i];ring
 have m:27*(((1+j)*u-(4+4*w+4*j-4*j*w)/3)*(2*j*U w j u e7/9)+(-24+16*w-8*j)/3*((1+j)*U w j u A9/6)+(-80+32*w+224*j-112*j*w)/27)=27*(U w j u g1*((w+2*j)*(1-j))*(2*j/9)):=by
  have ki:27*(((1+j)*u-(4+4*w+4*j-4*j*w)/3)*(2*j*U w j u e7/9))=U w j u (b1 [z (-8) (-8) (-8) 8,z 6 0 6 0] (a9 (z 0 0 1 0) e7)):=by
   rw [b7 H J,a7 H J];simp only [b5,e0,Z];field_simp [o,r];ring
  have kj:27*((-24+16*w-8*j)/3*((1+j)*U w j u A9/6))=U w j u (a9 (z (-24) 24 (-48) 24) A9):=by
   rw [a7 H J]
   have n:(27*((-24+16*w-8*j)/3)*((1+j)/6):K)=Z w j (z (-24) 24 (-48) 24):=by
    simp only [Z];field_simp [t,o,x];ring_nf;rw [J];ring
   rw [<- n];ring
  have kk:27*((-80+32*w+224*j-112*j*w)/27:K)=U w j u [z (-80) 32 224 (-112)]:=by
   simp only [b5,e0,Z];field_simp [i];ring
  have kl:27*(U w j u g1*((w+2*j)*(1-j))*(2*j/9))=U w j u (a9 (z (-12) 6 12 6) g1):=by
   rw [a7 H J]
   have n:(27*((w+2*j)*(1-j))*(2*j/9):K)=Z w j (z (-12) 6 12 6):=by
    simp only [Z];field_simp [o,r];ring_nf;rw [j6 J,J];ring
   rw [<- n];ring
  rw [mul_add,mul_add,ki,kj,kk,kl,<- e8,<- e8];exact b8 w j u rfl
 have e:=mul_left_cancel₀ i m;linear_combination (U w j u e7)*k+(U w j u e7)*e+(U w j u e7*((1+j)*u-(4+4*w+4*j-4*j*w)/3)-U w j u g1*((w+2*j)*(1-j)))*q+(U w j u e7*((-24+16*w-8*j)/3))*a
lemma x9 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {v:K} (hd:U w j v j3≠0):k2 j (c3 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j) (e9 w j) ((1-j)*v))=U w j v p5/U w j v j3:=by
 have b:U (-w) (-j) v g1=U w j v p5:=by simp [g1,p5,Z]
 have a:U (-w) (-j) v e7=U w j v j3:=by simp [e7,j3,Z]
 have h:=y8 (uj H) (uf J) t o (u:=v) (a.symm ▸ hd);rw [b,a] at h;rw [<- h];simp only [k2,t1,g0,l9]
 rw [show (4*(1 + -j):K)=4*(1-j) by ring,show (2 * -j*(2 - -w):K) = -2*j*(2+w) by ring,show ((1 + -j)*v:K)=(1-j)*v by ring,show (1 - -j:K)=1+j by ring]
lemma y0 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {v:K} (hd:U w j v j9≠0):k2 j (c3 (4*(1-j)) (-2*j*(2+w)) (ud w j) (us w j) ((1-j)*v))=U w j v s7/U w j v j9:=by
 have s:=e6 J t;have u:=e2 J t;have m3:=uw H J o;have h4:=n4 t;have x:=n6 t o;have r:=n9 o
 have i:(27:K)≠0:=by rw [show (27:K)=3^3 by norm_num];exact pow_ne_zero 3 o
 have y:(36:K)≠0:=by rw [show (36:K)=4*9 by norm_num];exact mul_ne_zero h4 r
 have c:U w j v i2≠0:=fun h0=>by
  have p:=w4 H J v;rw [h0,zero_pow two_ne_zero] at p;exact hd ((mul_eq_zero.mp p.symm).resolve_left h4)
 set g:=(1-j)*v-ud w j;have a:g=(1-j)*U w j v i2/6:=q1 J t o v
 have b:g≠0:=by rw [a];exact div_ne_zero (mul_ne_zero u c) x
 have q:g^2 = -2*j*U w j v j9/9:=by
  rw [a,div_pow,mul_pow,w4 H J v];field_simp [t,o,x,r,y];ring_nf;rw [J];ring
 simp only [k2,c3,f3];rw [s3 H J o,v8 H J o,v9 H J t o,us];rw [us] at m3;rw [div_div,eq_div_iff hd,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero m3 s)];apply mul_right_cancel₀ (pow_ne_zero 2 b)
 have k:((1-j)*v+(24+16*w+8*j)/3/g+(-224-112*w-80*j-32*j*w)/27/g^2-(4+4*w-4*j+4*j*w)/3)*g^2=((1-j)*v-(4+4*w-4*j+4*j*w)/3)*g^2+(24+16*w+8*j)/3*g+(-224-112*w-80*j-32*j*w)/27:=by
  field_simp [b,o,i];ring
 have m:27*(((1-j)*v-(4+4*w-4*j+4*j*w)/3)*(-2*j*U w j v j9/9)+(24+16*w+8*j)/3*((1-j)*U w j v i2/6)+(-224-112*w-80*j-32*j*w)/27)=27*(U w j v s7*((w-2*j)*(1+j))*(-2*j/9)):=by
  have ki:27*(((1-j)*v-(4+4*w-4*j+4*j*w)/3)*(-2*j*U w j v j9/9))=U w j v (b1 [z 8 8 (-8) 8,z (-6) 0 6 0] (a9 (z 0 0 1 0) j9)):=by
   rw [b7 H J,a7 H J];simp only [b5,e0,Z];field_simp [o,r];ring
  have kj:27*((24+16*w+8*j)/3*((1-j)*U w j v i2/6))=U w j v (a9 (z 48 24 (-24) (-24)) i2):=by
   rw [a7 H J]
   have n:(27*((24+16*w+8*j)/3)*((1-j)/6):K)=Z w j (z 48 24 (-24) (-24)):=by
    simp only [Z];field_simp [t,o,x];ring_nf;rw [J];ring
   rw [<- n];ring
  have kk:27*((-224-112*w-80*j-32*j*w)/27:K)=U w j v [z (-224) (-112) (-80) (-32)]:=by
   simp only [b5,e0,Z];field_simp [i];ring
  have kl:27*(U w j v s7*((w-2*j)*(1+j))*(-2*j/9))=U w j v (a9 (z (-12) 6 (-12) (-6)) s7):=by
   rw [a7 H J]
   have n:(27*((w-2*j)*(1+j))*(-2*j/9):K)=Z w j (z (-12) 6 (-12) (-6)):=by
    simp only [Z];field_simp [o,r];ring_nf;rw [j6 J,J];ring
   rw [<- n];ring
  rw [mul_add,mul_add,ki,kj,kk,kl,<- e8,<- e8];exact b8 w j v rfl
 have e:=mul_left_cancel₀ i m;linear_combination (U w j v j9)*k+(U w j v j9)*e+(U w j v j9*((1-j)*v-(4+4*w-4*j+4*j*w)/3)-U w j v s7*((w-2*j)*(1+j)))*q+(U w j v j9*((24+16*w+8*j)/3))*a
lemma F0 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):Z w j m5=2*e9 w j*g2 w j:=by
 simp only [m5,Z,e9,g2];field_simp [t];ring_nf;rw [H,J];ring
lemma F1 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):Z w j m6=2*us w j*uR w j:=by
 simp only [m6,Z,us,uR];field_simp [t];ring_nf;rw [H,J];ring
lemma t2 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):Z w j m5≠0:=by
 have a:((108 : ℤ):K)≠0:=by
  have:((108 : ℤ):K)=2^2*3^3:=by norm_num
  rw [this];exact mul_ne_zero (pow_ne_zero 2 t) (pow_ne_zero 3 o)
 exact d3 H J (cof:=z 7 1 7 (-1)) (n:=108) rfl a
lemma t3 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):Z w j m6≠0:=by
 have a:((108 : ℤ):K)≠0:=by
  have:((108 : ℤ):K)=2^2*3^3:=by norm_num
  rw [this];exact mul_ne_zero (pow_ne_zero 2 t) (pow_ne_zero 3 o)
 exact d3 H J (cof:=z 7 (-1) 7 1) (n:=108) rfl a
lemma v3 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {l μ m9 v:K} {c_z4 t_sc u_z4:Z4} {dv nS:List Z4} (hc:Z w j c_z4=2 * μ*m9) (hc_ne:Z w j c_z4≠0) (hdx_eq:(1-j)*v-l=(1-j)*U w j v dv/6) (hdv:U w j v dv≠0) (ht:108*(b0 (4*(1-j)) (-2*j*(2+w)) l*((1-j)/6))=Z w j t_sc) (hu:108*(2*c7 (4*(1-j)) (-2*j*(2+w)) l)=Z w j u_z4) (hcert:q7 (j5 (j5 (j5 (a9 (z (-1) 0 (-1) 0) (b1 (b1 dv dv) dv)) (a9 t_sc dv)) [u_z4]) (a9 (z (-108) 0 (-108) 0) nS))=true):f2 (4*(1-j)) (-2*j*(2+w)) l μ m9 ((1-j)*v)=216*U w j v nS/(Z w j c_z4*(U w j v dv)^3):=by
 have p:=e2 J t;have q:=n6 t o
 have m:(108:K)≠0:=by
  have:(108:K)=2^2*3^3:=by norm_num
  rw [this];exact mul_ne_zero (pow_ne_zero 2 t) (pow_ne_zero 3 o)
 have e:(216:K)≠0:=by
  have:(216:K)=2^3*3^3:=by norm_num
  rw [this];exact mul_ne_zero (pow_ne_zero 3 t) (pow_ne_zero 3 o)
 set b:=(1-j)*v-l
 have a:b≠0:=by rw [hdx_eq];exact div_ne_zero (mul_ne_zero p hdv) q
 have N3 : μ*m9≠0:=fun h0=>hc_ne (by rw [hc,mul_assoc,h0,mul_zero])
 have g:((1-j)^3:K) = -2-2*j:=by linear_combination (3-j)*J
 simp only [f2,i6];rw [eq_div_iff (mul_ne_zero hc_ne (pow_ne_zero 3 hdv)),div_mul_eq_mul_div,div_eq_iff N3,hc];apply mul_right_cancel₀ (pow_ne_zero 3 a)
 have i:(1-b0 (4*(1-j)) (-2*j*(2+w)) l/b^2-2*c7 (4*(1-j)) (-2*j*(2+w)) l/b^3)*b^3=b^3-b0 (4*(1-j)) (-2*j*(2+w)) l*b -
  2*c7 (4*(1-j)) (-2*j*(2+w)) l:=by
  field_simp [a]
 have k:108*(b^3-b0 (4*(1-j)) (-2*j*(2+w)) l*b-2*c7 (4*(1-j)) (-2*j*(2+w)) l)=108*((1-j)^3/2*U w j v nS):=by
  have r:108*b^3=U w j v (a9 (z (-1) 0 (-1) 0) (b1 (b1 dv dv) dv)):=by
   rw [hdx_eq,div_pow,mul_pow,g,a7 H J,b7 H J,b7 H J];simp only [Z];field_simp [t,o,q,e];ring
  have s:108*(b0 (4*(1-j)) (-2*j*(2+w)) l*b)=U w j v (a9 t_sc dv):=by
   rw [hdx_eq,a7 H J,<- ht];ring
  have u:108*(2*c7 (4*(1-j)) (-2*j*(2+w)) l)=U w j v [u_z4]:=by
   simp only [b5,e0,mul_zero,add_zero,hu]
  have x:108*((1-j)^3/2*U w j v nS)=U w j v (a9 (z (-108) 0 (-108) 0) nS):=by
   rw [g,a7 H J];simp only [Z];field_simp [t];ring
  rw [mul_sub,mul_sub,r,s,u,x,<- f6,<- f6];exact b8 w j v hcert
 have c:=mul_left_cancel₀ m k
 have n:216*U w j v nS*(μ*m9)*b^3=((1-j)^3/2*U w j v nS)*(2 * μ*m9*U w j v dv^3):=by
  rw [hdx_eq,div_pow,mul_pow];field_simp [t,o,q,e];ring
 linear_combination (2 * μ*m9*U w j v dv^3)*i+(2 * μ*m9*U w j v dv^3)*c-n
lemma F9 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {v:K} (hdv:U w j v i7≠0):f2 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j) (e9 w j) (g2 w j) ((1-j)*v)=216*U w j v v2/(Z w j m5*(U w j v i7)^3):=by
 have b:=n6 t o
 have a:(27:K)≠0:=by rw [show (27:K)=3^3 by norm_num];exact pow_ne_zero 3 o
 exact v3 H J t o (t_sc:=z (-96) (-96) 192 96)
  (u_z4:=z (-640) (-256) (-1792) (-896))
  (F0 H J t) (t2 H J t o)
  (u9 J t o v) hdv
  (by rw [E5 H J o];simp only [Z];field_simp [t,o,b];ring_nf;rw [J];ring)
  (by rw [E6 H J o];simp only [Z];field_simp [a];ring) rfl
lemma G0 (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) {v:K} (hdv:U w j v i2≠0):f2 (4*(1-j)) (-2*j*(2+w)) (ud w j) (us w j) (uR w j) ((1-j)*v)=216*U w j v C0/(Z w j m6*(U w j v i2)^3):=by
 have b:=n6 t o
 have a:(27:K)≠0:=by rw [show (27:K)=3^3 by norm_num];exact pow_ne_zero 3 o
 exact v3 H J t o (t_sc:=z 192 96 (-96) (-96))
  (u_z4:=z (-1792) (-896) (-640) (-256))
  (F1 H J t) (t3 H J t o)
  (q1 J t o v) hdv
  (by rw [s3 H J o];simp only [Z];field_simp [t,o,b];ring_nf;rw [J];ring)
  (by rw [v8 H J o];simp only [Z];field_simp [a];ring) rfl
lemma B0 (H:w^2=5) (J:j^2 = -1) (v:K):let E:=U w j v
 (216*(Z w j m5*(E C0*E i7^3)-Z w j m6*(E v2*E i2^3))) *
 ((E r4*E j3-E p5*E r5)*v) =
 (Z w j m5*(E m7*E i7^3)-864*v^2*E v2) *
 ((E s7*E j3-E p5*E j9)*(2*Z w j m6*E i2)):=by
 intro E
 have a:(216*(Z w j m5*(E C0*E i7^3)-Z w j m6*(E v2*E i2^3)))*((E r4*E j3-E p5*E r5)*v)=E (b1 (a9 (z 216 0 0 0) (j5 (a9 m5 (b1 C0 (b1 (b1 i7 i7) i7))) (a9 m6 (b1 v2 (b1 (b1 i2 i2) i2))))) (A1 :: u2)):=by
  simp only [E,u2,b7 H J,a7 H J,f6,b5,y5,zero_add];simp only [Z];ring
 have b:(Z w j m5*(E m7*E i7^3)-864*v^2*E v2)*((E s7*E j3-E p5*E j9)*(2*Z w j m6*E i2))=E (b1 (j5 (a9 m5 (b1 m7 (b1 (b1 i7 i7) i7))) (A1 :: A1 :: a9 (z 864 0 0 0) v2)) (b1 u1 (a9 (D6 (z 2 0 0 0) m6) i2))):=by
  simp only [E,u1,b7 H J,a7 H J,f6,b5,y5,zero_add,h7 H J];simp only [Z];ring
 rw [a,b];exact b8 w j v rfl
lemma K6 (H:w^2=5) (J:j^2 = -1) (u:K):let np:=U w j u c8
 let dp:=U w j u c2;let nv:=U w j u g1;let dv:=U w j u e7
 9*(Z w j (z 0 0 9 0)*np*dp^2+Z w j (z (-3) 3 3 3)*np^2*dp+Z w j (z 2 0 0 1)*np^3)=(2-w*j)*(-(nv^2+4*nv*dv+(2+w)*dv^2)) /\
 9*dp*(Z w j (z 20 9 (-18) (-8))*dp^2+Z w j (z 21 9 (-9) (-3))*np*dp+9*np^2)=(2-w*j)*(2*nv*dv):=by
 intro np dp nv dv;constructor
 · have a:9*(Z w j (z 0 0 9 0)*np*dp^2+Z w j (z (-3) 3 3 3)*np^2*dp+Z w j (z 2 0 0 1)*np^3)=U w j u (a9 (z 9 0 0 0) (j2 (j2 (a9 (z 0 0 9 0) (b1 c8 (b1 c2 c2))) (a9 (z (-3) 3 3 3) (b1 (b1 c8 c8) c2))) (a9 (z 2 0 0 1) (b1 (b1 c8 c8) c8)))):=by
    simp only [np,dp,a7 H J,e8,b7 H J];simp only [Z];ring
   have b:(2-w*j)*(-(nv^2+4*nv*dv+(2+w)*dv^2))=U w j u (a9 (z 2 0 0 (-1)) (w8 (j2 (j2 (b1 g1 g1) (a9 (z 4 0 0 0) (b1 g1 e7))) (a9 (z 2 1 0 0) (b1 e7 e7))))):=by
    simp only [nv,dv,a7 H J,x4,e8,b7 H J];simp only [Z];ring
   rw [a,b];exact b8 w j u rfl
 · have a:9*dp*(Z w j (z 20 9 (-18) (-8))*dp^2+Z w j (z 21 9 (-9) (-3))*np*dp+9*np^2)=U w j u (a9 (z 9 0 0 0) (b1 c2 w2)):=by
    simp only [np,dp,w2,a7 H J,e8,b7 H J];simp only [Z];ring
   have b:(2-w*j)*(2*nv*dv)=U w j u (a9 (z 4 0 0 (-2)) (b1 g1 e7)):=by
    simp only [nv,dv,a7 H J,b7 H J];simp only [Z];ring
   rw [a,b];exact b8 w j u rfl
lemma H8 (H:w^2=5) (J:j^2 = -1) (u:K):let nv:=U w j u g1
 let dv:=U w j u e7
 (Z w j (z 0 0 (-9) 0)*nv*dv^2+Z w j (z (-3) 3 (-3) (-3))*nv^2*dv+Z w j (z 2 0 0 (-1))*nv^3)=(-9+36*w*j)*U w j u d7 /\
 dv*(Z w j (z 20 9 18 8)*dv^2+Z w j (z 21 9 9 3)*nv*dv+9*nv^2)=(-9+36*w*j)*(U w j u b2)^2:=by
 intro nv dv;constructor
 · have a:Z w j (z 0 0 (-9) 0)*nv*dv^2+Z w j (z (-3) 3 (-3) (-3))*nv^2*dv+Z w j (z 2 0 0 (-1))*nv^3=U w j u (j2 (j2 (a9 (z 0 0 (-9) 0) (b1 g1 (b1 e7 e7))) (a9 (z (-3) 3 (-3) (-3)) (b1 (b1 g1 g1) e7))) (a9 (z 2 0 0 (-1)) (b1 (b1 g1 g1) g1))):=by
    simp only [nv,dv,e8,a7 H J,b7 H J];simp only [Z];ring
   have b:(-9+36*w*j)*U w j u d7=U w j u (a9 (z (-9) 0 0 36) d7):=by
    rw [a7 H J];simp only [Z];ring
   rw [a,b];exact b8 w j u rfl
 · have a:dv*(Z w j (z 20 9 18 8)*dv^2+Z w j (z 21 9 9 3)*nv*dv+9*nv^2)=U w j u (b1 e7 (j2 (j2 (a9 (z 20 9 18 8) (b1 e7 e7)) (a9 (z 21 9 9 3) (b1 g1 e7))) (a9 (z 9 0 0 0) (b1 g1 g1)))):=by
    simp only [nv,dv,b7 H J,e8,a7 H J];simp only [Z];ring
   have b:(-9+36*w*j)*(U w j u b2)^2=U w j u (a9 (z (-9) 0 0 36) (b1 b2 b2)):=by
    simp only [a7 H J,b7 H J];simp only [Z];ring
   rw [a,b];exact b8 w j u rfl
lemma J3 (H:w^2=5) (J:j^2 = -1) (u:K):let f0:=U w j u e1
 let fp0:=U w j u z3;let psi:=U w j u b2
 (fp0*psi-16*f0^2)^2-(4*(4+u)*f0+(u^2-(2-w))^2)*psi^2=4*f0*U w j u d7:=by
 intro f0 fp0 psi;let a:List Z4:=[z (-2) 1 0 0,z 0 0 0 0,z 1 0 0 0]
 have b:(fp0*psi-16*f0^2)^2-(4*(4+u)*f0+(u^2-(2-w))^2)*psi^2=U w j u (j5 (b1 F8 F8) (b1 (j2 (b1 [z 16 0 0 0,z 4 0 0 0] e1) (b1 a a)) (b1 b2 b2))):=by
  simp only [f0,fp0,psi,F8,a,f6,b7 H J,e8,a7 H J,b5,e0];simp only [Z];ring
 have c:4*f0*U w j u d7=U w j u (a9 (z 4 0 0 0) (b1 e1 d7)):=by
  simp only [f0,a7 H J,b7 H J];simp only [Z];ring
 rw [b,c];exact b8 w j u rfl
end NormFormulas
section Compositions
variable {K:Type*} [Field K] [DecidableEq K]
theorem phi2Sig_comp_phi2 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(phi2Sig H J t).comp (phi2 H J t)=(2 : ℤ)•AddMonoidHom.id _ :=
 v6 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
  (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t) _ _ _ _ _ _ _ _
  (by
   have h4:=n4 t
   field_simp [t,h4];rw [J];ring)
  (by
   have h4:=n4 t;have h8:=n8 t;have h16:=N2 t
   field_simp [t,h4,h8,h16];ring_nf;rw [J];ring)
theorem z5 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0):(phi2 H J t).comp (phi2Sig H J t)=(2 : ℤ)•AddMonoidHom.id _ :=
 v6 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
  (E_B_ne_zero H J t) (E_disc_ne_zero H J t) _ _ _ _ _ _ _ _
  (by
   have h4:=n4 t
   field_simp [t,h4];rw [J];ring)
  (by
   have h4:=n4 t;have h8:=n8 t;have h16:=N2 t
   field_simp [t,h4,h8,h16];ring_nf;rw [J];ring)
lemma q3 [IsAlgClosed K] {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (h5:(5:K)≠0):etaSig H J t o+etaHat H J t o=phi2Sig H J t:=by
 have:Infinite (curveAB K (4*(1-j)) (-2*j*(2+w))).toAffine.Point :=
  i4 t (Esig_B_ne_zero H J t) (Esig_disc_ne_zero H J t)
 have ki:=e6 J t;have km:=e2 J t;have kv:=t2 H J t o;have kw:=t3 H J t o;have h4:=n4 t;have h6:=n6 t o;have h8:=n8 t
 have h9:((9 : ℤ):K)≠0:=by rw [show ((9 : ℤ):K)=3^2 by norm_num];exact pow_ne_zero 2 o
 let kx:K[X]:=c5 w j u1;let ky:K[X]:=c5 w j u2;let kz:K[X]:=c5 w j z4;let qa:K[X]:=c5 w j i7;let qb:K[X]:=c5 w j i2;let pf:K[X]:=X^3+C 4*X^2+C (2+w)*X
 have qc:kx≠0:=fun h0=>by
  have i:=congr_arg (fun p:K[X]=>p.coeff 5) h0;rw [coeff_zero,c0,show u1[5]?=some (z 0 0 0 (-18)) from rfl] at i;simp only [Z,Int.cast_zero,zero_mul,add_zero,zero_add] at i
  have qd:((-18 : ℤ):K)≠0:=by
   have:((-18 : ℤ):K) = -(2*3^2):=by norm_num
   rw [this];exact neg_ne_zero.mpr (mul_ne_zero t (pow_ne_zero 2 o))
  exact mul_ne_zero (mul_ne_zero qd (F7 H h5)) (l5 J) (by linear_combination i)
 have qe:ky≠0:=fun h0=>by
  have i:=congr_arg (fun p:K[X]=>p.coeff 0) h0;rw [coeff_zero,c0,show u2[0]?=some (z (-85) (-38) 76 34) from rfl] at i;exact d3 H J (cof:=z (-85) 38 76 (-34)) (n:=9) rfl h9 i
 have qf:kz≠0:=fun h0=>by
  have i:=congr_arg (fun p:K[X]=>p.coeff 0) h0;rw [coeff_zero,c0,show z4[0]?=some (z (-85) (-38) (-76) (-34)) from rfl] at i;exact d3 H J (cof:=z (-85) 38 (-76) 34) (n:=9) rfl h9 i
 have qg:qa≠0:=fun h0=>by
  have i:=congr_arg (fun p:K[X]=>p.coeff 1) h0;rw [coeff_zero,c0,show i7[1]?=some (z 6 0 0 0) from rfl] at i;simp only [Z] at i;exact h6 (by linear_combination i)
 have qh:qb≠0:=fun h0=>by
  have i:=congr_arg (fun p:K[X]=>p.coeff 1) h0;rw [coeff_zero,c0,show i2[1]?=some (z 6 0 0 0) from rfl] at i;simp only [Z] at i;exact h6 (by linear_combination i)
 have qx:pf≠0:=fun h0=>by have i:=congr_arg (fun p:K[X]=>p.coeff 3) h0;simp [pf] at i
 let kk:Finset K :=
  kx.roots.toFinset∪ky.roots.toFinset∪kz.roots.toFinset ∪
  qa.roots.toFinset∪qb.roots.toFinset∪pf.roots.toFinset
 let qi:Finset K:=kk.image (fun v=>(1-j)*v);apply sub_eq_zero.mp
 refine j1
  (i8 (A:=4*(1-j)) (B := -2*j*(2+w)) qi) _ ?_
 intro Q hQ
 cases Q with
 | zero=>exact False.elim (hQ trivial)
 | some x y h =>
  let v:K:=t1 j x;let E:=U w j v
  have a:x=(1-j)*v:=by simp only [v,t1];field_simp [km]
  have u:v∉kk:=fun hv=>hQ (Finset.mem_image.mpr ⟨v,hv,a.symm⟩);simp only [kk,Finset.mem_union,not_or] at u;rcases u with ⟨⟨⟨⟨⟨hn12,hn31⟩,hn32⟩,hndves⟩,hndveh⟩,hnfsig⟩
  have kj:∀ {p:K[X]},p≠0->v∉p.roots.toFinset->p.eval v≠0:=fun hp hnot hev =>
   hnot (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hev))
  have qj:E u1≠0:=by dsimp only [E];rw [<- d4];exact kj qc hn12
  have qk:E u2≠0:=by dsimp only [E];rw [<- d4];exact kj qe hn31
  have ql:E z4≠0:=by dsimp only [E];rw [<- d4];exact kj qf hn32
  have c:E i7≠0:=by dsimp only [E];rw [<- d4];exact kj qg hndves
  have e:E i2≠0:=by dsimp only [E];rw [<- d4];exact kj qh hndveh
  have kp:v^3+4*v^2+(2+w)*v≠0:=by simpa [pf] using kj qx hnfsig
  have b:v≠0:=fun h0=>kp (by rw [h0];ring)
  have kq:x≠0:=by rw [a];exact mul_ne_zero km b
  have g:E j3≠0:=fun h0=>by
   have r:=E9 H J v;change E i7^2=4*E j3 at r;rw [h0,mul_zero] at r;exact c (eq_zero_of_pow_eq_zero r)
  have k:E j9≠0:=fun h0=>by
   have r:=w4 H J v;change E i2^2=4*E j9 at r;rw [h0,mul_zero] at r;exact e (eq_zero_of_pow_eq_zero r)
  have kn:x≠etaSig_x₀ w j:=fun h0=>by
   have:=u9 (w:=w) J t o v;rw [<- a,h0,sub_self] at this;exact mul_ne_zero km c ((div_eq_zero_iff.mp this.symm).resolve_right h6)
  have ko:x≠ud w j:=fun h0=>by
   have:=q1 (w:=w) J t o v;rw [<- a,h0,sub_self] at this;exact mul_ne_zero km e ((div_eq_zero_iff.mp this.symm).resolve_right h6)
  change etaSig H J t o (.some x y h)+etaHat H J t o (.some x y h) -
   phi2Sig H J t (.some x y h)=0
  rw [sub_eq_add_neg,tv H J t o h kn,r0 H J t o h ko,phi2Sig_some_ne H J t h kq,y6];let E4:K:=E p5/E j3;let I5:K:=E s7/E j9;let I6:K := -(v^2+4*v+(2+w))/(2*v);let G1:K:=216*E v2/(Z w j m5*(E i7)^3);let K8:K:=216*E C0/(Z w j m6*(E i2)^3);let K9:K := -(((-1-j)/4)*(v^2-(2+w))/v^2)
  have kr:c3 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j) (e9 w j) x=(1+j)*E4:=by
   have qm:=x9 H J t o g;rw [<- a,k2,div_eq_iff ki] at qm;rw [qm];ring
  have ks:c3 (4*(1-j)) (-2*j*(2+w)) (ud w j) (us w j) x=(1+j)*I5:=by
   have qn:=y0 H J t o k;rw [<- a,k2,div_eq_iff ki] at qn;rw [qn];ring
  have kt:e4 (4*(1-j)) (-2*j*(2+w)) (-j/2) x=(1+j)*I6:=by
   have qo:=w3 (w:=w) J t b;rw [<- a,k2,div_eq_iff ki] at qo;rw [qo];ring
  have qy:f2 (4*(1-j)) (-2*j*(2+w)) (etaSig_x₀ w j) (e9 w j) (g2 w j) x=G1:=by
   rw [a];exact F9 H J t o c
  have qz:f2 (4*(1-j)) (-2*j*(2+w)) (ud w j) (us w j) (uR w j) x=K8:=by
   rw [a];exact G0 H J t o e
  have va : -(y*iso2S (-2*j*(2+w)) ((-1-j)/4) x)=y*K9:=by
   rw [a,E8 J t b];ring
  have m:E r4 = -(v^2+4*v+(2+w)):=by simp [E,r4,Z];ring
  have q:E r5=2*v:=by simp [E,r5,Z];ring
  have qp:E4≠I5:=fun heq=>qj (by
   simp only [E,u1,f6,b7 H J]
   have kl:=(div_eq_div_iff g k).mp heq;linear_combination -kl)
  have qq:E4≠I6:=fun heq=>qk (by
   simp only [E,u2,f6,b7 H J];dsimp only [E] at m q;rw [m,q]
   have kl:=(div_eq_div_iff g (mul_ne_zero t b)).mp heq;linear_combination -kl)
  have qr:I5≠I6:=fun heq=>ql (by
   simp only [E,z4,f6,b7 H J];dsimp only [E] at m q;rw [m,q]
   have kl:=(div_eq_div_iff k (mul_ne_zero t b)).mp heq;linear_combination -kl)
  apply u7
  · rw [kr,ks];exact fun h0=>qp (mul_left_cancel₀ ki h0)
  · rw [kr,kt];exact fun h0=>qq (mul_left_cancel₀ ki h0)
  · rw [ks,kt];exact fun h0=>qr (mul_left_cancel₀ ki h0)
  · rw [kr,ks,kt,qy,qz,va]
    have qs:(K8-G1)*(I6-E4)=(K9-G1)*(I5-E4):=by
     have s:=B0 H J v
     have qt:E m7=(1+j)*(v^2-(2+w)):=by simp [E,m7,Z];ring
     change (216*(Z w j m5*(E C0*E i7^3)-Z w j m6*(E v2*E i2^3)))*((E r4*E j3-E p5*E r5)*v)=(Z w j m5*(E m7*E i7^3)-864*v^2*E v2)*((E s7*E j3-E p5*E j9)*(2*Z w j m6*E i2)) at s;rw [m,q,qt] at s;have ku:=w4 H J v
     have qu:(K8-G1)*(I6-E4)=(216*(Z w j m5*(E C0*E i7^3)-Z w j m6*(E v2*E i2^3))*((-(v^2+4*v+(2+w))*E j3-E p5*(2*v))*v))/(2*v^2*E j3*Z w j m5*Z w j m6*E i7^3*E i2^3):=by
      simp only [E4,I6,G1,K8];field_simp [t,b,g,kv,kw,c,e]
     have qv:(K9-G1)*(I5-E4)=((Z w j m5*((1+j)*(v^2-(2+w))*E i7^3)-864*v^2*E v2)*((E s7*E j3-E p5*E j9)*(2*Z w j m6*E i2)))/(2*v^2*E j3*Z w j m5*Z w j m6*E i7^3*E i2^3):=by
      have qw:2*v^2*E j3*Z w j m5*Z w j m6*E i7^3*E i2^3=8*v^2*E j3*E j9*Z w j m5*Z w j m6*E i7^3*E i2:=by
       linear_combination 2*v^2*E j3*Z w j m5*Z w j m6*E i7^3*E i2*ku
      rw [qw];simp only [E4,I5,G1,K9];field_simp [t,h4,h8,b,g,k,kv,kw,c,e];ring
     rw [qu,qv,s]
    linear_combination y*(1+j)*qs
lemma s8 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (h5:(5:K)≠0):etaSig H J t o+etaHat H J t o=phi2Sig H J t:=by
 let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
 have a:(f w)^2=5:=by rw [<- map_pow,H,map_ofNat]
 have b:(f j)^2 = -1:=by rw [<- map_pow,J,map_neg,map_one]
 have c:(2:L)≠0:=by rw [<- map_ofNat f 2];exact (map_ne_zero_iff f f.injective).mpr t
 have e:(3:L)≠0:=by rw [<- map_ofNat f 3];exact (map_ne_zero_iff f f.injective).mpr o
 have k:(5:L)≠0:=by rw [<- map_ofNat f 5];exact (map_ne_zero_iff f f.injective).mpr h5
 have n:=q3 a b c e k;ext Q;apply r1 f rfl rfl;have m:=DFunLike.congr_fun (w0 f rfl rfl H J t o a b c e) Q;have g:=DFunLike.congr_fun (r2 f rfl rfl H J t o a b c e) Q;have i:=DFunLike.congr_fun (p1 f rfl rfl H J t a b c) Q;simp only [AddMonoidHom.add_apply,comp_apply,map_add] at m g i ⊢;rw [m,g,i];exact DFunLike.congr_fun n (s4 f rfl rfl Q)
lemma r6 [IsAlgClosed K] {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(etaSig H J t o).comp (phi2 H J t)=(phi2Sig H J t).comp (eta H J t o):=by
 have:Infinite (curveAB K (4*(1+j)) (2*j*(2-w))).toAffine.Point :=
  i4 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
 have xd:Infinite K:=j7;have qf:=e6 J t;have qr:=e2 J t;have h4:=n4 t;have h6:=n6 t o;have h9:=n9 o
 have kt:(2-w*j:K)≠0:=by
  rw [show (2-w*j:K)=Z w j (z 2 0 0 (-1)) by simp [Z];ring];exact d3 H J (cof:=z 2 0 0 1) (n:=9) rfl (by exact_mod_cast h9)
 let F:K:=4*(1+j);let D:K:=2*j*(2-w);let O:K:=4*(1-j);let N:K := -2*j*(2+w);let b9:K:=j/2;let e5:K:=(-1+j)/4;let j4:K:=(-1-j)/4;let e3:=eta_x₀ w j;let t7:=eta_μ w j;let q4:=eta_sμ w j;let z9:=etaSig_x₀ w j;let K5:=e9 w j;let D4:=g2 w j;let qg:=c5 w j g1;let qh:=c5 w j e7;let ku:=c5 w j w2;let vd:=c5 w j e1
 have qs:qg≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 3) h0;rw [coeff_zero,c0,show g1[3]?=some (z 2 0 0 1) from rfl] at hc;exact d3 H J (cof:=z 2 0 0 (-1)) (n:=9) rfl (by exact_mod_cast h9) hc
 have qt:qh≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 2) h0;rw [coeff_zero,c0,show e7[2]?=some (z 9 0 0 0) from rfl] at hc;simp only [Z] at hc;exact h9 (by linear_combination hc)
 have qi:ku≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 4) h0;rw [coeff_zero,c0,show w2[4]?=some (z 9 0 0 0) from rfl] at hc;simp only [Z] at hc;exact h9 (by linear_combination hc)
 have vh:vd≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 3) h0;rw [coeff_zero,c0,show e1[3]?=some (z 1 0 0 0) from rfl] at hc;simp only [Z] at hc;exact one_ne_zero (by linear_combination hc)
 let qj:Finset K :=
  {0}∪qg.roots.toFinset∪qh.roots.toFinset∪ku.roots.toFinset∪vd.roots.toFinset
 let qk:Finset K:=qj.image (fun u=>(1+j)*u)
 have qu:∀ {p:K[X]} {u:K},p≠0->u∉p.roots.toFinset->p.eval u≠0:=fun hp hnot qv =>
  hnot (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr qv))
 have ql:∀ x:K,x∉qk ->
  let u:=k2 j x;let E:=U w j u
  x=(1+j)*u /\ E g1≠0 /\ E e7≠0 /\ E w2≠0 /\ E e1≠0 /\
  x≠0 /\ x≠e3 /\ e4 F D b9 x≠z9 /\ c3 F D e3 t7 x≠0 /\
  e4 F D b9 x=(1-j)*(E c8/E c2) /\
  E c2≠0 /\
  U w j (E c8/E c2) j3≠0 /\
  c3 F D e3 t7 x=(1-j)*(E g1/E e7):=by
  intro x hx_bad;let u:=k2 j x;let E:=U w j u
  have m:x=(1+j)*u:=by simp only [u,k2];field_simp [qf]
  have kv:u∉qj:=fun hu=>hx_bad (Finset.mem_image.mpr ⟨u,hu,m.symm⟩);simp only [qj,Finset.mem_union,Finset.mem_singleton,not_or] at kv;rcases kv with ⟨⟨⟨⟨hu0,hnve⟩,hdve⟩,hBhed⟩,vm⟩
  have g:E g1≠0:=by dsimp only [E];rw [<- d4];exact qu qs hnve
  have c:E e7≠0:=by dsimp only [E];rw [<- d4];exact qu qt hdve
  have kl:E w2≠0:=by dsimp only [E];rw [<- d4];exact qu qi hBhed
  have kp:E e1≠0:=by dsimp only [E];rw [<- d4];exact qu vh vm
  have k:x≠0:=by rw [m];exact mul_ne_zero qf hu0
  have e:x≠e3:=fun h0=>by
   have vi:E A9=0:=by
    have:=A2 (w:=w) J t o u;rw [<- m,h0,sub_self] at this;exact (mul_eq_zero.mp ((div_eq_zero_iff.mp this.symm).resolve_right h6)).resolve_left qf
   have qb:=B1 H J u;change E A9^2=4*E e7 at qb;rw [vi,zero_pow two_ne_zero] at qb;exact c ((mul_eq_zero.mp qb.symm).resolve_left h4)
  have kw:E c2=2*u:=by simp [E,c2,Z];ring
  have kj:E c2≠0:=by rw [kw];exact mul_ne_zero t hu0
  have kk:e4 F D b9 x=(1-j)*(E c8/E c2):=by
   have hv:=E7 (w:=w) J t hu0;rw [<- m,t1,div_eq_iff qr] at hv;rw [hv,show E c8 = -(u^2+4*u+(2-w)) by simp [E,c8,Z];ring,kw];ring
  have q:U w j (E c8/E c2) j3≠0:=fun h0=>by
   have r:U w j u c2≠0:=kj
   have qv:U w j (E c8/E c2) j3*(E c2)^2=E w2:=by
    simp only [E,w2,j3,e8,a7 H J,b7 H J,b5,e0];field_simp [r];simp only [Z];ring
   rw [h0,zero_mul] at qv;exact kl qv.symm
  have a:e4 F D b9 x≠z9:=by
   rw [kk];intro h0;have:=u9 (w:=w) J t o (E c8/E c2);rw [h0,sub_self] at this
   have vq:U w j (E c8/E c2) i7=0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp this.symm).resolve_right h6)).resolve_left qr
   have qb:=E9 H J (E c8/E c2);rw [vq,zero_pow two_ne_zero] at qb;exact q ((mul_eq_zero.mp qb.symm).resolve_left h4)
  have kq:c3 F D e3 t7 x=(1-j)*(E g1/E e7):=by
   have hv:=y8 H J t o c;rw [<- m,t1,div_eq_iff qr] at hv;rw [hv];ring
  have b:c3 F D e3 t7 x≠0:=by
   rw [kq];exact mul_ne_zero qr (div_ne_zero g c)
  exact ⟨m,g,c,kl,kp,k,e,a,b,kk,kj,q,kq⟩
 have xe:(etaSig H J t o).comp (phi2 H J t)=(phi2Sig H J t).comp (eta H J t o) \/ (etaSig H J t o).comp (phi2 H J t) = -((phi2Sig H J t).comp (eta H J t o)):=by
  refine k0 _ _ qk ?_;intro x y h hx_bad
  rcases ql x hx_bad with ⟨_,g,c,_,_,k,e,a,b,kk,kj,q,kq⟩;let u:=k2 j x;let i:=U w j u;have r:i c2≠0:=kj;have km:i g1≠0:=g;have kn:i e7≠0:=c
  have xf:c3 O N z9 K5 (e4 F D b9 x)=e4 O N (-j/2) (c3 F D e3 t7 x):=by
   rw [kk,kq];have vr:=x9 H J t o q;have vs:=w3 (w:=w) J t (div_ne_zero g c);rw [k2,div_eq_iff qf] at vr vs;rw [vr,vs];congr 1;obtain ⟨hB1,hB2⟩:=K6 H J u
   have qm:Z w j (z 20 9 (-18) (-8))*i c2^2+Z w j (z 21 9 (-9) (-3))*i c8*i c2+9*i c8^2≠0:=by
    intro h0;rw [h0,mul_zero] at hB2;exact mul_ne_zero kt (mul_ne_zero (mul_ne_zero t g) c) hB2.symm
   have qw:U w j (i c8/i c2) p5/U w j (i c8/i c2) j3=(Z w j (z 0 0 9 0)*i c8*i c2^2+Z w j (z (-3) 3 3 3)*i c8^2*i c2+Z w j (z 2 0 0 1)*i c8^3)/(i c2*(Z w j (z 20 9 (-18) (-8))*i c2^2+Z w j (z 21 9 (-9) (-3))*i c8*i c2+9*i c8^2)):=by
    rw [div_eq_div_iff q (mul_ne_zero r qm)];simp only [p5,j3,b5,e0];field_simp [r];simp only [Z];ring
   have vj:2*i g1*i e7≠0:=mul_ne_zero (mul_ne_zero t km) kn
   have qx : -((i g1/i e7)^2+4*(i g1/i e7)+(2+w))/(2*(i g1/i e7)) = -(i g1^2+4*i g1*i e7+(2+w)*i e7^2)/(2*i g1*i e7):=by
    field_simp [t,km,kn]
   rw [qw,qx,div_eq_div_iff (mul_ne_zero r qm) vj];apply mul_left_cancel₀ (mul_ne_zero h9 kt)
   linear_combination (2*i g1*i e7)*(2-w*j)*hB1 -
    (-(i g1^2+4*i g1*i e7+(2+w)*i e7^2))*(2-w*j)*hB2
  change ∃ x' d5 d9 h₁ h₂,etaSig H J t o (phi2 H J t (.some x y h)) = .some x' d5 h₁ /\ phi2Sig H J t (eta H J t o (.some x y h)) = .some x' d9 h₂;rw [phi2_some_ne H J t h k,tv H J t o _ a,qaa H J t o h e,phi2Sig_some_ne H J t _ b];exact n7 xf
 rcases xe with hpos | hneg
 · exact hpos
 · exfalso;let C8:=b0 F D e3;let C9:=c7 F D e3;let C7:=a0 F D e3;let M7:=b0 O N z9;let M9:=c7 O N z9;let qn:K[X]:=C b9*(X^2+C F*X+C D);let ki:K[X]:=qn-C z9*X;let qy:K[X]:=C e5*(X^2-C D)*(ki^3-C M7*ki*X^2-C (2*M9)*X^3);let qc:K[X]:=X^2*(C (K5*D4)*ki^3);let s:K[X]:=(X-C C7)*(X-C e3)^2+C C8*(X-C e3)+C C9;let v:K[X]:=C t7*(X-C e3)^2;let kr:K[X]:=(X-C e3)^3-C C8*(X-C e3)-C (2*C9);let qz:K[X]:=C j4*(s^2-C N*v^2)*kr;let qd:K[X]:=s^2*(C (t7*q4)*(X-C e3)^3);let ks:K[X]:=qy*qd+qz*qc;have C4:t7≠0:=un H J o
   have I0:K5*D4≠0:=fun h0=>by
    have:=F0 H J t;rw [mul_assoc,h0,mul_zero] at this;exact t2 H J t o this
   have z8:t7*q4≠0:=mul_ne_zero C4 fun h0=>un H J o (by
    rw [<- tf H J t];change q4^2=0;rw [h0,zero_pow two_ne_zero])
   have qo:ks=0:=by
    refine j8 qk fun x hx_bad => ?_
    rcases ql x hx_bad with ⟨m,_,_,_,kp,k,e,a,b,_⟩;let u:=k2 j x;obtain ⟨y,hy⟩:=IsAlgClosed.exists_eq_mul_self (x^3+F*x^2+D*x)
    have vk:(E w j).toAffine.Nonsingular x y :=
     (n1 H J t x y).mpr (by simp only [F,D] at hy;linear_combination -hy)
    have vl:y≠0:=fun hy0=>by
     have vm:U w j u e1=u^3+4*u^2+(2-w)*u:=by
      simp [e1,Z];ring
     have vt:x^3+F*x^2+D*x=(1+j)^3*U w j u e1:=by
      rw [m,vm];simp only [u,F,D];linear_combination -(2-w)*k2 j x*(1+j)*J
     rw [hy0,mul_zero,vt] at hy;exact mul_ne_zero (pow_ne_zero 3 qf) kp hy
    have qp:=DFunLike.congr_fun hneg (.some x y vk);simp only [comp_apply,AddMonoidHom.neg_apply] at qp;rw [phi2_some_ne H J t vk k,tv H J t o _ a,qaa H J t o vk e,phi2Sig_some_ne H J t _ b,y6,Point.some.injEq] at qp
    have kx:iso2S D e5 x*f2 O N z9 K5 D4 (e4 F D b9 x)+f2 F D e3 t7 q4 x*iso2S N j4 (c3 F D e3 t7 x)=0 :=
     (mul_eq_zero.mp (by linear_combination qp.2)).resolve_left vl
    have vu:ki.eval x=(e4 F D b9 x-z9)*x:=by
     simp only [ki,qn,e4,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C];field_simp [k]
    have qq:ki.eval x≠0:=by rw [vu];exact mul_ne_zero (sub_ne_zero.mpr a) k
    have ky:v.eval x≠0:=by
     simp only [v,eval_mul,eval_pow,eval_sub,eval_X,eval_C];exact mul_ne_zero C4 (pow_ne_zero 2 (sub_ne_zero.mpr e))
    have vv:s.eval x=c3 F D e3 t7 x*v.eval x:=by
     simp only [s,v,C7,C8,C9,c3,f3,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C];field_simp [sub_ne_zero.mpr e,C4];ring
    have qe:s.eval x≠0:=by rw [vv];exact mul_ne_zero b ky
    have kz:qc.eval x≠0:=by
     simp only [qc,eval_mul,eval_pow,eval_X,eval_C];exact mul_ne_zero (pow_ne_zero 2 k) (mul_ne_zero I0 (pow_ne_zero 3 qq))
    have qa:qd.eval x≠0:=by
     simp only [qd,eval_mul,eval_pow,eval_sub,eval_X,eval_C];exact mul_ne_zero (pow_ne_zero 2 qe) (mul_ne_zero z8 (pow_ne_zero 3 (sub_ne_zero.mpr e)))
    have xg:qy.eval x/qc.eval x=iso2S D e5 x*f2 O N z9 K5 D4 (e4 F D b9 x):=by
     simp only [qy,qc,eval_mul,eval_sub,eval_pow,eval_X,eval_C,vu,iso2S,f2,i6];field_simp [k,sub_ne_zero.mpr a,I0];ring
    have xh:qz.eval x/qd.eval x=f2 F D e3 t7 q4 x*iso2S N j4 (c3 F D e3 t7 x):=by
     simp only [qz,qd,kr,eval_mul,eval_sub,eval_pow,eval_X,eval_C,vv,iso2S,f2,i6];field_simp [sub_ne_zero.mpr e,b,ky,z8];ring
    simp only [ks,eval_add,eval_mul];rw [<- xg,<- xh] at kx;have vw:=(div_eq_zero_iff.mp ((div_add_div _ _ kz qa).symm.trans kx)).resolve_right
     (mul_ne_zero kz qa)
    linear_combination vw
   have va:d8 (X^2:K[X]) 2 1:=(d8.X.pow 2).cast (by norm_num) (by norm_num);have xi:d8 (X^3:K[X]) 3 1:=(d8.X.pow 3).cast (by norm_num) (by norm_num)
   have ve:d8 ki 2 b9 :=
    ((d8.C_mul b9 ((va.add_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp))).add_lt (by rw [natDegree_C];omega))).cast rfl (by ring)).sub_lt
     (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp))
   have vx:d8 (ki^3) 6 (b9^3):=(ve.pow 3).cast (by omega) rfl
   have xj:d8 qy 8 (e5*b9^3) :=
    (((d8.C_mul e5 (va.sub_lt (by rw [natDegree_C];omega))).cast rfl (by ring)).mul ((vx.sub_lt (lt_of_le_of_lt (l4 (le_trans (natDegree_C_mul_le _ _) ve.1) va.1) (by omega))).sub_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) xi.1) (by omega)))).cast
     (by omega) rfl
   have xk:d8 qc 8 (K5*D4*b9^3) :=
    (va.mul (d8.C_mul (K5*D4) vx)).cast (by omega) (by ring)
   have vb:d8 (X-C e3:K[X]) 1 1:=d8.X.sub_lt (by rw [natDegree_C];omega);have vy:d8 (X-C C7:K[X]) 1 1:=d8.X.sub_lt (by rw [natDegree_C];omega);have vf:d8 ((X-C e3)^2:K[X]) 2 1:=(vb.pow 2).cast (by omega) (by ring);have vg:d8 ((X-C e3)^3:K[X]) 3 1:=(vb.pow 3).cast (by omega) (by ring)
   have vn:d8 s 3 1 :=
    (((vy.mul vf).cast (by omega) (by ring)).add_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) vb.1) (by omega))).add_lt
     (by rw [natDegree_C];omega)
   have vo:v.natDegree <= 2:=le_trans (natDegree_C_mul_le _ _) vf.1
   have vc:d8 kr 3 1 :=
    (vg.sub_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) vb.1) (by omega))).sub_lt
     (by rw [natDegree_C];omega)
   have vz:d8 (s^2) 6 1:=(vn.pow 2).cast (by omega) (by ring)
   have xl:d8 qz 9 j4 :=
    ((d8.C_mul j4 (vz.sub_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) (g8 2 vo)) (by omega)))).mul vc).cast (by omega) (by ring)
   have xn:d8 qd 9 (t7*q4) :=
    (vz.mul (d8.C_mul (t7*q4) vg)).cast (by omega) (by ring)
   have xa:d8 ks 17 (b9^3*(e5*(t7*q4)+j4*(K5*D4))) :=
    ((xj.mul xn).add ((xl.mul xk).cast (by omega) rfl)).cast rfl (by ring)
   have ko:=xa.2;rw [qo,coeff_zero] at ko
   have vp:e5*(t7*q4)+j4*(K5*D4)≠0:=fun h0=>by
    have xb:4*(e5*(t7*q4)+j4*(K5*D4)) = -14-2*w*j:=by
     simp only [e5,j4,t7,q4,K5,D4,eta_μ,eta_sμ,e9,g2];field_simp [t,h4];ring_nf;rw [H,j6 J,J];ring
    rw [h0,mul_zero] at xb
    have xc:((216 : ℤ):K)≠0:=by
     have:((216 : ℤ):K)=2^3*3^3:=by norm_num
     rw [this];exact mul_ne_zero (pow_ne_zero 3 t) (pow_ne_zero 3 o)
    have xo:(-14-2*w*j:K)≠0:=by
     rw [show (-14-2*w*j:K)=Z w j (z (-14) 0 0 (-2)) by simp [Z];ring];exact d3 H J (cof:=z (-14) 0 0 2) (n:=216) rfl xc
    exact xo xb.symm
   exact mul_ne_zero (pow_ne_zero 3 (div_ne_zero (l5 J) t)) vp ko.symm
lemma u3 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(etaSig H J t o).comp (phi2 H J t)=(phi2Sig H J t).comp (eta H J t o):=by
 let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
 have a:(f w)^2=5:=by rw [<- map_pow,H,map_ofNat]
 have b:(f j)^2 = -1:=by rw [<- map_pow,J,map_neg,map_one]
 have c:(2:L)≠0:=by rw [<- map_ofNat f 2];exact (map_ne_zero_iff f f.injective).mpr t
 have e:(3:L)≠0:=by rw [<- map_ofNat f 3];exact (map_ne_zero_iff f f.injective).mpr o
 have n:=r6 a b c e;ext P;apply r1 f rfl rfl;have m:=DFunLike.congr_fun (w0 f rfl rfl H J t o a b c e) (phi2 H J t P);have g:=DFunLike.congr_fun (E2 f rfl rfl H J t a b c) P;have i:=DFunLike.congr_fun (p1 f rfl rfl H J t a b c) (eta H J t o P);have k:=DFunLike.congr_fun (s6 f rfl rfl H J t o a b c e) P;simp only [comp_apply] at m g i k ⊢;rw [m,g,i,k];exact DFunLike.congr_fun n (EMap f rfl rfl P)
lemma o1 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(eta H J t o).comp (phi2Sig H J t)=(phi2 H J t).comp (etaSig H J t o):=by
 have a:=u3 (uj H) (uf J) t o;ext Q;simp only [comp_apply];rw [y7 H J t o,w1 H J t,o5 H J t,r3 H J t o];simp only [comp_apply];have c:=DFunLike.congr_fun (l1 w j)
  (phi2 (uj H) (uf J) t (ur w j Q))
 have b:=DFunLike.congr_fun (l1 w j)
  (eta (uj H) (uf J) t o (ur w j Q))
 simp only [comp_apply,id_apply] at c b;rw [c,b];exact congr_arg (uP w j) (DFunLike.congr_fun a (ur w j Q))
lemma o6 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (u y:K) (h:(E w j).toAffine.Nonsingular ((1+j)*u) y) (hf0_ne:U w j u e1≠0) (hpsi_ne:U w j u b2≠0):∃ h3n,(3 : ℤ)•(Point.some ((1+j)*u) y h) = .some ((1+j)*(U w j u d7/(U w j u b2)^2)) (y*((-U w j u F8*(u*(U w j u b2)^2-U w j u d7)-2*U w j u e1*(U w j u b2)^3)/(2*U w j u e1*(U w j u b2)^3))) h3n:=by
 have s:=e6 J t;have h4:=n4 t;have h8:=n8 t;let b:=U w j u e1;let i:=U w j u z3;let a:=U w j u b2;have c:b≠0:=hf0_ne;have e:a≠0:=hpsi_ne
 have k:b=u^3+4*u^2+(2-w)*u:=by simp [b,e1,Z];ring
 have m:i=3*u^2+8*u+(2-w):=by simp [i,z3,Z];ring
 have x:a=3*u^4+16*u^3+6*(2-w)*u^2-(2-w)^2:=by
  simp only [a,b2,b5,e0,Z];linear_combination H
 have ki:y^2=(1+j)^3*b:=by
  have km:=(n1 H J t ((1+j)*u) y).mp h;rw [km,k];linear_combination -(2-w)*u*(1+j)*J
 have p:y≠0:=fun hy0=>by
  rw [hy0,zero_pow two_ne_zero] at ki;exact mul_ne_zero (pow_ne_zero 3 s) hf0_ne ki.symm
 have q:y≠(E w j).toAffine.negY ((1+j)*u) y:=by
  simp only [E,b4];intro hneg;exact p ((mul_eq_zero.mp (by linear_combination hneg:(2:K)*y=0)).resolve_left t)
 have ko:(3 : ℤ)•(Point.some ((1+j)*u) y h)=Point.some ((1+j)*u) y h+(Point.some ((1+j)*u) y h+Point.some ((1+j)*u) y h):=by
  rw [show (3 : ℤ)=1+2 from rfl,add_zsmul,one_zsmul,two_zsmul]
 rw [ko,Point.add_self_of_Y_ne q]
 have kj:(E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y=(1+j)^2*i/(2*y):=by
  rw [slope_of_Y_ne rfl q];simp only [E,f7,f8,n0,b4];rw [show y - -y=2*y by ring,m];field_simp [t,p];ring_nf;rw [J];ring
 have kl:(E w j).toAffine.addX ((1+j)*u) ((1+j)*u)
  ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y) =
  (1+j)*((u^2-(2-w))^2/(4*b)):=by
  rw [kj];simp only [addX,E,f7,f8,zero_mul,add_zero];rw [div_pow,mul_pow,mul_pow,ki];field_simp [t,h4,s,c];rw [k,m];ring
 have g:(1+j)*((u^2-(2-w))^2/(4*b))-(1+j)*u=(1+j)*(-a/(4*b)):=by
  field_simp [h4,c];rw [k,x];ring
 have r:(1+j)*u≠(E w j).toAffine.addX ((1+j)*u) ((1+j)*u)
  ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y):=by
  rw [kl];intro km;have h0:(1+j)*((u^2-(2-w))^2/(4*b))-(1+j)*u=0:=sub_eq_zero.mpr km.symm;rw [g] at h0;exact mul_ne_zero s (div_ne_zero (neg_ne_zero.mpr hpsi_ne) (mul_ne_zero h4 hf0_ne)) h0
 have kr:(E w j).toAffine.addY ((1+j)*u) ((1+j)*u) y
  ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y) =
  y*((i*a-8*b^2)/(8*b^2)):=by
  rw [addY,negAddY,kl,kj];simp only [E,b4];rw [g];field_simp [t,h4,h8,p,c];rw [ki];ring
 rw [Point.add_some (fun hpair=>r hpair.1)]
 have n:U w j u F8=i*a-16*b^2:=by
  simp only [F8,b,i,a,f6,b7 H J,a7 H J];simp only [Z];ring
 have kk:(E w j).toAffine.slope ((1+j)*u)
  ((E w j).toAffine.addX ((1+j)*u) ((1+j)*u) ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y)) y
  ((E w j).toAffine.addY ((1+j)*u) ((1+j)*u) y ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y)) =
  -y*U w j u F8/(2*(1+j)*b*a):=by
  rw [slope_of_X_ne r,kl,kr,n]
  have kp:(1+j)*u-(1+j)*((u^2-(2-w))^2/(4*b))=(1+j)*(a/(4*b)):=by
   linear_combination -g
  rw [kp];field_simp [t,h4,h8,s,c,e];ring
 have kq:(E w j).toAffine.addX ((1+j)*u)
  ((E w j).toAffine.addX ((1+j)*u) ((1+j)*u) ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y))
  ((E w j).toAffine.slope ((1+j)*u) ((E w j).toAffine.addX ((1+j)*u) ((1+j)*u) ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y)) y ((E w j).toAffine.addY ((1+j)*u) ((1+j)*u) y ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y))) =
  (1+j)*(U w j u d7/a^2):=by
  rw [kk,kl];simp only [addX,E,f7,f8,zero_mul,add_zero]
  have v:(-y*U w j u F8/(2*(1+j)*b*a))^2=(1+j)*((i*a-16*b^2)^2/(4*b*a^2)):=by
   rw [n];field_simp [t,h4,s,c,e];rw [ki];ring
  rw [v]
  have kn:(1+j)*((i*a-16*b^2)^2/(4*b*a^2)) -
   4*(1+j)-(1+j)*u-(1+j)*((u^2-(2-w))^2/(4*b)) =
   (1+j)*(((i*a-16*b^2)^2-(4*(4+u)*b+(u^2-(2-w))^2)*a^2)/(4*b*a^2)):=by
   field_simp [h4,c,e];ring
  rw [kn,J3 H J u];field_simp [h4,c,e];ring
 have ks:(E w j).toAffine.addY ((1+j)*u)
  ((E w j).toAffine.addX ((1+j)*u) ((1+j)*u) ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y)) y
  ((E w j).toAffine.slope ((1+j)*u) ((E w j).toAffine.addX ((1+j)*u) ((1+j)*u) ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y)) y ((E w j).toAffine.addY ((1+j)*u) ((1+j)*u) y ((E w j).toAffine.slope ((1+j)*u) ((1+j)*u) y y))) =
  y*((-U w j u F8*(u*a^2-U w j u d7)-2*b*a^3)/(2*b*a^3)):=by
  rw [addY,negAddY,kq,kk];simp only [E,b4];field_simp [t,s,c,e];ring
 exact v5 _ kq ks
lemma r9 [IsAlgClosed K] {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(etaHat H J t o).comp (eta H J t o)=(3 : ℤ)•AddMonoidHom.id _:=by
 have:Infinite (curveAB K (4*(1+j)) (2*j*(2-w))).toAffine.Point :=
  i4 t (E_B_ne_zero H J t) (E_disc_ne_zero H J t)
 have vx:Infinite K:=j7;have qh:=e6 J t;have vi:=e2 J t;have h4:=n4 t;have h6:=n6 t o;have h9:=n9 o
 have vj:((729 : ℤ):K)≠0:=by rw [show ((729 : ℤ):K)=3^6 by norm_num];exact pow_ne_zero 6 o
 have kn:(-9+36*w*j:K)≠0:=by
  rw [show (-9+36*w*j:K)=Z w j (z (-9) 0 0 36) by simp [Z]];exact d3 H J (cof:=z (-1) 0 0 (-4)) (n:=729) rfl vj
 let F:K:=4*(1+j);let D:K:=2*j*(2-w);let O:K:=4*(1-j);let N:K := -2*j*(2+w);let e3:=eta_x₀ w j;let t7:=eta_μ w j;let q4:=eta_sμ w j;let y2:=ud w j;let I8:=us w j;let C6:=uR w j;let qi:=c5 w j e7;let e:=c5 w j b2;let kk:=c5 w j e1
 have qr:qi≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 2) h0;rw [coeff_zero,c0,show e7[2]?=some (z 9 0 0 0) from rfl] at hc;simp only [Z] at hc;exact h9 (by linear_combination hc)
 have qj:e≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 4) h0;rw [coeff_zero,c0,show b2[4]?=some (z 3 0 0 0) from rfl] at hc;simp only [Z] at hc;exact o (by linear_combination hc)
 have qx:kk≠0:=fun h0=>by
  have hc:=congr_arg (fun p:K[X]=>p.coeff 3) h0;rw [coeff_zero,c0,show e1[3]?=some (z 1 0 0 0) from rfl] at hc;simp only [Z] at hc;exact one_ne_zero (by linear_combination hc)
 let kq:Finset K:=qi.roots.toFinset∪e.roots.toFinset∪kk.roots.toFinset;let vk:Finset K:=kq.image (fun u=>(1+j)*u)
 have qy:∀ {p:K[X]} {u:K},p≠0->u∉p.roots.toFinset->p.eval u≠0:=fun hp hnot hev =>
  hnot (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hev))
 have qk:∀ u:K,u∉kq ->
  let x:=(1+j)*u;let E:=U w j u
  E e7≠0 /\ E b2≠0 /\ E e1≠0 /\
  x≠e3 /\ c3 F D e3 t7 x≠y2 /\
  c3 F D e3 t7 x=(1-j)*(E g1/E e7) /\
  U w j (E g1/E e7) j9≠0:=by
  intro u v;let x:=(1+j)*u;let E:=U w j u;simp only [kq,Finset.mem_union,not_or] at v;rcases v with ⟨⟨hdve,hpsi3⟩,vf⟩
  have g:E e7≠0:=by dsimp only [E];rw [<- d4];exact qy qr hdve
  have b:E b2≠0:=by dsimp only [E];rw [<- d4];exact qy qj hpsi3
  have i:E e1≠0:=by dsimp only [E];rw [<- d4];exact qy qx vf
  have k:x≠e3:=fun h0=>by
   have qz:E A9=0:=by
    have:=A2 (w:=w) J t o u;dsimp only [x,e3] at h0;rw [h0,sub_self] at this;exact (mul_eq_zero.mp ((div_eq_zero_iff.mp this.symm).resolve_right h6)).resolve_left qh
   have qd:=B1 H J u;change E A9^2=4*E e7 at qd;rw [qz,zero_pow two_ne_zero] at qd;exact g ((mul_eq_zero.mp qd.symm).resolve_left h4)
  have kl:c3 F D e3 t7 x=(1-j)*(E g1/E e7):=by
   have hv:=y8 H J t o g;rw [t1,div_eq_iff vi] at hv;rw [hv];ring
  have qe:=(H8 H J u).2
  have m:U w j (E g1/E e7) j9≠0:=fun h0=>by
   have s:U w j u e7≠0:=g
   have vy:Z w j (z 20 9 18 8)*E e7^2+Z w j (z 21 9 9 3)*E g1*E e7+9*E g1^2=0:=by
    have:U w j (E g1/E e7) j9*E e7^2=0:=by rw [h0,zero_mul]
    rw [<- this];simp only [E,j9,b5,e0];field_simp [s];simp only [Z];ring
   rw [vy,mul_zero] at qe;exact mul_ne_zero kn (pow_ne_zero 2 b) qe.symm
  have a:c3 F D e3 t7 x≠y2:=by
   rw [kl];intro h0;have:=q1 (w:=w) J t o (E g1/E e7);rw [h0,sub_self] at this
   have vl:U w j (E g1/E e7) i2=0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp this.symm).resolve_right h6)).resolve_left vi
   have qd:=w4 H J (E g1/E e7);rw [vl,zero_pow two_ne_zero] at qd;exact m ((mul_eq_zero.mp qd.symm).resolve_left h4)
  exact ⟨g,b,i,k,a,kl,m⟩
 have vz:(etaHat H J t o).comp (eta H J t o)=(3 : ℤ)•AddMonoidHom.id _ \/ (etaHat H J t o).comp (eta H J t o) = -((3 : ℤ)•AddMonoidHom.id _):=by
  refine k0 _ _ vk ?_;intro x y h hx_bad;let u:=k2 j x;let c:=U w j u
  have ko:x=(1+j)*u:=by simp only [u,k2];field_simp [qh]
  have v:u∉kq:=fun hu=>hx_bad (Finset.mem_image.mpr ⟨u,hu,ko.symm⟩);rcases qk u v with ⟨g,b,i,k,a,kl,m⟩;rw [<- ko] at k a kl;obtain ⟨hC1,qe⟩:=H8 H J u
  have xa:c3 O N y2 I8 (c3 F D e3 t7 x)=(1+j)*(c d7/(c b2)^2):=by
   rw [kl];have hv:=y0 H J t o m;rw [k2,div_eq_iff qh] at hv;rw [hv,mul_comm];congr 1
   have va:Z w j (z 20 9 18 8)*c e7^2+Z w j (z 21 9 9 3)*c g1*c e7+9*c g1^2≠0:=fun h0=>by
    rw [h0,mul_zero] at qe;exact mul_ne_zero kn (pow_ne_zero 2 b) qe.symm
   have vm:U w j (c g1/c e7) s7/U w j (c g1/c e7) j9=(Z w j (z 0 0 (-9) 0)*c g1*c e7^2+Z w j (z (-3) 3 (-3) (-3))*c g1^2*c e7+Z w j (z 2 0 0 (-1))*c g1^3)/(c e7*(Z w j (z 20 9 18 8)*c e7^2+Z w j (z 21 9 9 3)*c g1*c e7+9*c g1^2)):=by
    have s:c e7≠0:=g;rw [div_eq_div_iff m (mul_ne_zero s va)];simp only [s7,j9,b5,e0];field_simp [s];simp only [Z];ring
   rw [vm,hC1,qe];dsimp only [c];field_simp [kn,b]
  have hE:(E w j).toAffine.Nonsingular x y:=h;obtain ⟨h3n,h3eq⟩:=o6 H J t u y (ko ▸ hE) i b
  have vb:(3 : ℤ)•(Point.some x y hE) = .some ((1+j)*(c d7/(c b2)^2))
   (y*((-c F8*(u*(c b2)^2-c d7)-2*c e1*(c b2)^3)/(2*c e1*(c b2)^3))) h3n:=by
   have vc:Point.some x y hE=Point.some ((1+j)*u) y (ko ▸ hE):=by congr 1
   rw [vc];exact h3eq
  change ∃ (x' d5 d9:K) (h₁:(E w j).toAffine.Nonsingular x' d5)
   (h₂:(E w j).toAffine.Nonsingular x' d9),etaHat H J t o (eta H J t o (.some x y hE)) = .some x' d5 h₁ /\
   (3 : ℤ)•(Point.some x y hE) = .some x' d9 h₂
  rw [qaa H J t o hE k,r0 H J t o _ a,vb];exact n7 xa
 rcases vz with hpos | hneg
 · exact hpos
 · exfalso;let C8:=b0 F D e3;let C9:=c7 F D e3;let C7:=a0 F D e3;let M6:=b0 O N y2;let M8:=c7 O N y2;let ki:K[X]:=C (1+j)*X;let ks:K[X]:=(ki-C C7)*(ki-C e3)^2+C C8*(ki-C e3)+C C9;let q:K[X]:=C t7*(ki-C e3)^2;let kp:K[X]:=(ki-C e3)^3-C C8*(ki-C e3)-C (2*C9);let kr:K[X]:=ks-C y2*q;let qs:K[X]:=kp*(kr^3-C M6*kr*q^2-C (2*M8)*q^3);let qf:K[X]:=(C (t7*q4)*(ki-C e3)^3)*(C (I8*C6)*kr^3);let kt:K[X]:=c5 w j F8;let ql:K[X]:=c5 w j d7;let qt:K[X] := -kt*(X*e^2-ql)-C 2*kk*e^3;let qg:K[X]:=C 2*kk*e^3;let ku:K[X]:=qs*qg+qt*qf;have C4:t7≠0:=un H J o
   have z8:t7*q4≠0:=mul_ne_zero C4 fun h0=>un H J o (by
    rw [<- tf H J t];change q4^2=0;rw [h0,zero_pow two_ne_zero])
   have H9:I8*C6≠0:=fun h0=>by
    have:=F1 H J t;rw [mul_assoc,h0,mul_zero] at this;exact t3 H J t o this
   have qm:ku=0:=by
    refine j8 kq fun u v => ?_
    rcases qk u v with ⟨_,b,i,k,a,_,_⟩;let x:=(1+j)*u;let c:=U w j u;obtain ⟨y,hy⟩:=IsAlgClosed.exists_eq_mul_self (x^3+F*x^2+D*x)
    have vd:(E w j).toAffine.Nonsingular x y :=
     (n1 H J t x y).mpr (by simp only [F,D] at hy;linear_combination -hy)
    have ve:y≠0:=fun hy0=>by
     have vf:c e1=u^3+4*u^2+(2-w)*u:=by simp [c,e1,Z];ring
     have vn:x^3+F*x^2+D*x=(1+j)^3*c e1:=by
      rw [vf];simp only [x,F,D];linear_combination -(2-w)*u*(1+j)*J
     rw [hy0,mul_zero,vn] at hy;exact mul_ne_zero (pow_ne_zero 3 qh) i hy
    obtain ⟨h3n,h3eq⟩:=o6 H J t u y vd i b;have qn:=DFunLike.congr_fun hneg (.some x y vd);simp only [comp_apply,AddMonoidHom.neg_apply,zsmul_apply,id_apply] at qn;rw [qaa H J t o vd k,r0 H J t o _ a,h3eq,y6,Point.some.injEq] at qn
    have kx:f2 F D e3 t7 q4 x*f2 O N y2 I8 C6 (c3 F D e3 t7 x)+(-c F8*(u*(c b2)^2-c d7)-2*c e1*(c b2)^3)/(2*c e1*(c b2)^3)=0 :=
     (mul_eq_zero.mp (by linear_combination qn.2)).resolve_left ve
    have kj:x≠e3:=k;have r:c3 F D e3 t7 x≠y2:=a
    have kv:ki.eval u=x:=by simp [ki,x]
    have ky:q.eval u≠0:=by
     simp only [q,eval_mul,eval_pow,eval_sub,eval_C,kv];exact mul_ne_zero C4 (pow_ne_zero 2 (sub_ne_zero.mpr kj))
    have kz:kr.eval u=(c3 F D e3 t7 x-y2)*q.eval u:=by
     simp only [kr,ks,q,C7,C8,C9,c3,f3,eval_add,eval_sub,eval_mul,eval_pow,eval_C,kv];field_simp [sub_ne_zero.mpr kj,C4];ring
    have qu:kr.eval u≠0:=by rw [kz];exact mul_ne_zero (sub_ne_zero.mpr r) ky
    have qa:qf.eval u≠0:=by
     simp only [qf,eval_mul,eval_pow,eval_sub,eval_C,kv];exact mul_ne_zero (mul_ne_zero z8 (pow_ne_zero 3 (sub_ne_zero.mpr kj)))
      (mul_ne_zero H9 (pow_ne_zero 3 qu))
    have qb:qg.eval u≠0:=by
     simp only [qg,eval_mul,eval_pow,eval_C,kk,e,d4];exact mul_ne_zero (mul_ne_zero t i) (pow_ne_zero 3 b)
    have xb:qs.eval u/qf.eval u=f2 F D e3 t7 q4 x*f2 O N y2 I8 C6 (c3 F D e3 t7 x):=by
     simp only [qs,qf,kp,eval_mul,eval_sub,eval_pow,eval_C,kv,kz,f2,i6];field_simp [sub_ne_zero.mpr kj,sub_ne_zero.mpr r,ky,z8,H9];ring
    have xc:qt.eval u/qg.eval u=(-c F8*(u*(c b2)^2-c d7)-2*c e1*(c b2)^3)/(2*c e1*(c b2)^3):=by
     simp only [c,qt,qg,eval_sub,eval_mul,eval_neg,eval_pow,eval_X,eval_C,kt,e,ql,kk,d4]
    simp only [ku,eval_add,eval_mul];rw [<- xb,<- xc] at kx;have vo:=(div_eq_zero_iff.mp ((div_add_div _ _ qa qb).symm.trans kx)).resolve_right
     (mul_ne_zero qa qb)
    linear_combination vo
   have kv:d8 ki 1 (1+j):=(d8.C_mul (1+j) d8.X).cast rfl (by ring);have qc:d8 (ki-C e3) 1 (1+j):=kv.sub_lt (by rw [natDegree_C];omega);have vp:d8 (ki-C C7) 1 (1+j):=kv.sub_lt (by rw [natDegree_C];omega);have qo:d8 ((ki-C e3)^2) 2 ((1+j)^2):=(qc.pow 2).cast (by omega) rfl;have qp:d8 ((ki-C e3)^3) 3 ((1+j)^3):=(qc.pow 3).cast (by omega) rfl
   have vg:d8 ks 3 ((1+j)^3) :=
    (((vp.mul qo).cast (by omega) (by ring)).add_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) qc.1) (by omega))).add_lt
     (by rw [natDegree_C];omega)
   have kw:q.natDegree <= 2:=le_trans (natDegree_C_mul_le _ _) qo.1
   have qv:d8 kp 3 ((1+j)^3) :=
    (qp.sub_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) qc.1) (by omega))).sub_lt
     (by rw [natDegree_C];omega)
   have vq:d8 kr 3 ((1+j)^3) :=
    vg.sub_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) kw) (by omega))
   have qw:d8 (kr^3) 9 ((1+j)^9):=(vq.pow 3).cast (by omega) (by ring)
   have xd:d8 qs 12 ((1+j)^12) :=
    (qv.mul ((qw.sub_lt (lt_of_le_of_lt (l4 (le_trans (natDegree_C_mul_le _ _) vq.1) (g8 2 kw)) (by omega))).sub_lt (lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) (g8 3 kw)) (by omega)))).cast (by omega) (by ring)
   have xe:d8 qf 12 ((t7*q4)*(I8*C6)*(1+j)^12) :=
    ((d8.C_mul (t7*q4) qp).mul (d8.C_mul (I8*C6) qw)).cast (by omega) (by ring)
   have vr:d8 kk 3 1 :=
    ⟨le_trans (f4 w j e1) (by decide),by
     rw [c0,show e1[3]?=some (z 1 0 0 0) from rfl];simp [Z]⟩
   have qq:d8 e 4 3 :=
    ⟨le_trans (f4 w j b2) (by decide),by
     rw [c0,show b2[4]?=some (z 3 0 0 0) from rfl];simp [Z]⟩
   have vh:d8 kt 6 (-7) :=
    ⟨le_trans (f4 w j F8) (by decide),by
     rw [c0,show F8[6]?=some (z (-7) 0 0 0) from rfl];simp [Z]⟩
   have vs:d8 ql 9 1 :=
    ⟨le_trans (f4 w j d7) (by decide),by
     rw [c0,show d7[9]?=some (z 1 0 0 0) from rfl];simp [Z]⟩
   have vt:d8 qg 15 54 :=
    ((d8.C_mul 2 vr).mul (qq.pow 3)).cast (by omega) (by norm_num)
   have vu:d8 (X*e^2) 9 9 :=
    (d8.X.mul (qq.pow 2)).cast (by omega) (by norm_num)
   have xf:d8 qt 15 2 :=
    (((vh.neg.mul (vu.sub vs)).cast (by omega) rfl).sub vt).cast rfl (by norm_num)
   have L4:(t7*q4)*(I8*C6)=27:=by
    have h1:t7*I8=9:=by simp only [t7,I8,eta_μ,us];linear_combination H-4*J
    have xg:q4*C6=3:=by
     simp only [q4,C6,eta_sμ,uR];field_simp [t,h4];linear_combination (1-j^2)*H-(6-2*w)*J
    calc (t7*q4)*(I8*C6)=(t7*I8)*(q4*C6):=by ring
     _=9*3:=by rw [h1,xg]
     _=27:=by norm_num
   have vv:d8 ku 27 (108*(1+j)^12) :=
    ((xd.mul vt).add ((xf.mul xe).cast (by omega) rfl)).cast rfl (by rw [L4];ring)
   have km:=vv.2;rw [qm,coeff_zero] at km
   have vw:(108:K)≠0:=by
    have:(108:K)=2^2*3^3:=by norm_num
    rw [this];exact mul_ne_zero (pow_ne_zero 2 t) (pow_ne_zero 3 o)
   exact mul_ne_zero vw (pow_ne_zero 12 qh) km.symm
theorem etaHat_comp_eta {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(etaHat H J t o).comp (eta H J t o)=(3 : ℤ)•AddMonoidHom.id _:=by
 let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
 have a:(f w)^2=5:=by rw [<- map_pow,H,map_ofNat]
 have b:(f j)^2 = -1:=by rw [<- map_pow,J,map_neg,map_one]
 have c:(2:L)≠0:=by rw [<- map_ofNat f 2];exact (map_ne_zero_iff f f.injective).mpr t
 have e:(3:L)≠0:=by rw [<- map_ofNat f 3];exact (map_ne_zero_iff f f.injective).mpr o
 have k:=r9 a b c e;ext P;apply r1 f rfl rfl;have i:=DFunLike.congr_fun (r2 f rfl rfl H J t o a b c e) (eta H J t o P);have g:=DFunLike.congr_fun (s6 f rfl rfl H J t o a b c e) P;simp only [comp_apply,zsmul_apply,id_apply,map_zsmul] at i g ⊢;rw [i,g];exact DFunLike.congr_fun k (EMap f rfl rfl P)
theorem eta_comp_etaHat {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(eta H J t o).comp (etaHat H J t o)=(3 : ℤ)•AddMonoidHom.id _:=by
 let L:=AlgebraicClosure K;let:DecidableEq L:=Classical.decEq L;let f:K →+* L:=algebraMap K L
 have a:(f w)^2=5:=by rw [<- map_pow,H,map_ofNat]
 have b:(f j)^2 = -1:=by rw [<- map_pow,J,map_neg,map_one]
 have c:(2:L)≠0:=by rw [<- map_ofNat f 2];exact (map_ne_zero_iff f f.injective).mpr t
 have e:(3:L)≠0:=by rw [<- map_ofNat f 3];exact (map_ne_zero_iff f f.injective).mpr o
 have n:(eta a b c e).comp (etaHat a b c e)=(3 : ℤ)•AddMonoidHom.id _:=by
  have g:Function.Surjective (eta a b c e) :=
   A0 c (E_B_ne_zero a b c) (E_disc_ne_zero a b c)
    (Esig_B_ne_zero a b c) (Esig_disc_ne_zero a b c)
    (uH a b c e) (uZ a b c e)
    (un a b e) (tf a b c)
    (tI a b e) (qau a b c e) (qat a b c e)
  ext Q;obtain ⟨P,rfl⟩:=g Q;simp only [comp_apply,zsmul_apply,id_apply];have i:=DFunLike.congr_fun (etaHat_comp_eta a b c e) P;simp only [comp_apply,zsmul_apply,id_apply] at i;rw [i,map_zsmul]
 ext Q;apply z2 f rfl rfl;have m:=DFunLike.congr_fun (s6 f rfl rfl H J t o a b c e) (etaHat H J t o Q);have k:=DFunLike.congr_fun (r2 f rfl rfl H J t o a b c e) Q;simp only [comp_apply,zsmul_apply,id_apply,map_zsmul] at m k ⊢;rw [m,k];exact DFunLike.congr_fun n (s4 f rfl rfl Q)
theorem etaHat_comp_phi2 {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (h5:(5:K)≠0):(etaHat H J t o).comp (phi2 H J t)=AddMonoidHom.id _-iota H J t o:=by
 have c:=s8 H J t o h5;have e:=phi2Sig_comp_phi2 H J t;have a:=u3 H J t o;ext P;have k:=DFunLike.congr_fun c (phi2 H J t P);have b:=DFunLike.congr_fun e P;have g:=DFunLike.congr_fun a P;simp only [AddMonoidHom.add_apply,comp_apply,AddMonoidHom.sub_apply,id_apply,zsmul_apply,iota] at k b g ⊢;rw [two_zsmul] at b
 have i:etaHat H J t o (phi2 H J t P)=phi2Sig H J t (phi2 H J t P)-etaSig H J t o (phi2 H J t P) :=
  eq_sub_of_add_eq' k
 rw [i,b,g];abel
theorem iota_comp_iota {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (h5:(5:K)≠0):(iota H J t o).comp (iota H J t o)=(-5 : ℤ)•AddMonoidHom.id _:=by
 have a:=etaHat_comp_phi2 H J t o h5;have i:=z5 H J t;have k:=etaHat_comp_eta H J t o;ext P
 have b:(phi2Sig H J t) (eta H J t o P)=P+iota H J t o P:=by simp [iota]
 have n:(etaHat H J t o) (phi2 H J t ((phi2Sig H J t) (eta H J t o P)))=P-iota H J t o (iota H J t o P):=by
  have m:=DFunLike.congr_fun a ((phi2Sig H J t) (eta H J t o P));simp only [comp_apply,AddMonoidHom.sub_apply,id_apply] at m;rw [m,b,map_add];abel
 have p:(etaHat H J t o) (phi2 H J t ((phi2Sig H J t) (eta H J t o P)))=(6 : ℤ)•P:=by
  have e:=DFunLike.congr_fun i (eta H J t o P);have g:=DFunLike.congr_fun k P;simp only [comp_apply,zsmul_apply,id_apply] at e g;rw [e,map_zsmul,g,smul_smul,show (2 : ℤ)*3=6 by norm_num]
 have c:P-iota H J t o (iota H J t o P)=(6 : ℤ)•P:=n.symm.trans p;simp only [comp_apply,zsmul_apply,id_apply]
 have:iota H J t o (iota H J t o P)=P-(6 : ℤ)•P:=by rw [<- c];abel
 rw [this,show P-(6 : ℤ)•P=(1 : ℤ)•P-(6 : ℤ)•P by rw [one_zsmul],<- sub_smul];norm_num
theorem iotaSig_comp_iotaSig {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (h5:(5:K)≠0):(iotaSig H J t o).comp (iotaSig H J t o)=(-5 : ℤ)•AddMonoidHom.id _:=by
 have c:=iota_comp_iota (uj H) (uf J) t o h5;ext Q;simp only [comp_apply,zsmul_apply,id_apply];rw [qa8 H J t o];simp only [comp_apply];have b:=DFunLike.congr_fun (qar w j)
  (iota (uj H) (uf J) t o (ur w j Q))
 simp only [comp_apply,id_apply] at b;rw [b];have e:=DFunLike.congr_fun c (ur w j Q);simp only [comp_apply,zsmul_apply,id_apply] at e;rw [e,map_zsmul];have a:=DFunLike.congr_fun (k1 w j) Q;simp only [comp_apply,id_apply] at a;rw [a]
theorem phi2Sig_comp_iotaSig {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(phi2Sig H J t).comp (iotaSig H J t o)=(iota H J t o).comp (phi2Sig H J t):=by
 have a:=o1 H J t o;ext Q;have b:=DFunLike.congr_fun a Q;simp only [comp_apply] at b;simp only [iotaSig,iota,comp_apply,AddMonoidHom.sub_apply,id_apply,map_sub,<- b]
theorem eta_comp_iota {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0):(eta H J t o).comp (iota H J t o)=(iotaSig H J t o).comp (eta H J t o):=by
 have a:=o1 H J t o;ext P;have b:=DFunLike.congr_fun a (eta H J t o P);simp only [comp_apply] at b;simp only [iota,iotaSig,comp_apply,AddMonoidHom.sub_apply,id_apply,map_sub,b]
theorem eta_comp_etaSig {w j:K} (H:w^2=5) (J:j^2 = -1) (t:(2:K)≠0) (o:(3:K)≠0) (h5:(5:K)≠0):(eta H J t o).comp (etaSig H J t o)=(-2 : ℤ)•AddMonoidHom.id _+iotaSig H J t o:=by
 have b:=s8 H J t o h5;have i:=eta_comp_etaHat H J t o;have a:=o1 H J t o;ext Q;have m:=DFunLike.congr_fun b Q;have c:=DFunLike.congr_fun i Q;have e:=DFunLike.congr_fun a Q;simp only [AddMonoidHom.add_apply,comp_apply,zsmul_apply,id_apply,iotaSig,AddMonoidHom.sub_apply] at m c e ⊢;have k:etaSig H J t o Q=phi2Sig H J t Q-etaHat H J t o Q:=eq_sub_of_add_eq m
 conv_lhs=>rw [k,map_sub,e,c]
 have g:phi2 H J t (etaSig H J t o Q)-(3 : ℤ)•Q=(-2 : ℤ)•Q+(phi2 H J t (etaSig H J t o Q)-Q):=by
  rw [show (-2 : ℤ)•Q = -((2 : ℤ)•Q) by rw [neg_zsmul],show (3 : ℤ)•Q=(2 : ℤ)•Q+Q by rw [show (3 : ℤ)=2+1 from rfl,add_zsmul,one_zsmul]]
  abel
 exact g
end Compositions
end NormalizedAndCompositions
end
end CM
namespace CE
open AddMonoidHom (comp_apply id_apply zsmul_apply)
open Polynomial WeierstrassCurve
noncomputable section
def curveAB (K:Type*) [CommRing K] (A B:K):WeierstrassCurve K where
 a₁:=0
 a₂:=A
 a₃:=0
 a₄:=B
 a₆:=0
def E {K:Type*} [CommRing K] (s5 im:K):WeierstrassCurve K :=
 curveAB K (4*(1+im)) (2*im*(2-s5))
def Esig {K:Type*} [CommRing K] (s5 im:K):WeierstrassCurve K :=
 curveAB K (4*(1-im)) (-2*im*(2+s5))
def etaNum {K:Type*} [CommRing K] (s5 im:K):Polynomial K :=
 C (2+im*s5)*X^3-C (3*(1+s5+im-im*s5))*X^2-C (9*im)*X
def etaDen {K:Type*} [CommRing K] (s5 im:K):Polynomial K :=
 C 9*X^2+C (3*(7-3*s5+3*im-im*s5))*X +
  C (20-9*s5+18*im-8*im*s5)
def iotaSigNum {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 -X*(X^4+C (10+2*s5)*X^3+C (40+14*s5)*X^2+C (70+30*s5)*X+C (45+20*s5))
def iotaSigDen {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 C 5*X^4+C (10+10*s5)*X^3+C (40+14*s5)*X^2 +
  C (30+14*s5)*X+C (9+4*s5)
def iso2X {K:Type*} [Field K] (A₁ B₁ c₁ x:K):K:=c₁*(x+A₁+B₁/x)
def iso2S {K:Type*} [Field K] (B₁ c₂ x:K):K:=c₂*(1-B₁/x^2)
def qaQ {K:Type*} [Field K] (A₁ B₁ x₀:K):K:=2*(3*x₀^2+2*A₁*x₀+B₁)
def qaP {K:Type*} [Field K] (A₁ B₁ x₀:K):K:=4*(x₀^3+A₁*x₀^2+B₁*x₀)
def qbQ {K:Type*} [Field K] (A₁ B₁ x₀:K):K :=
 -qaQ A₁ B₁ x₀/x₀+qaP A₁ B₁ x₀/x₀^2
def qcb {K:Type*} [Field K] (A₁ B₁ x₀ x:K):K :=
 x+qaQ A₁ B₁ x₀/(x-x₀)+qaP A₁ B₁ x₀/(x-x₀)^2
def qcc {K:Type*} [Field K] (A₁ B₁ x₀ x:K):K :=
 1-qaQ A₁ B₁ x₀/(x-x₀)^2-2*qaP A₁ B₁ x₀/(x-x₀)^3
def qcm {K:Type*} [Field K] (A₁ B₁ x₀ μ x:K):K :=
 (qcb A₁ B₁ x₀ x-qbQ A₁ B₁ x₀) / μ
def qcx {K:Type*} [Field K] (A₁ B₁ x₀ μ sμ x:K):K :=
 qcc A₁ B₁ x₀ x/(μ * sμ)
def eta_x₀ {K:Type*} [Field K] (s5 im:K):K:=(-2+s5-5*im+2*im*s5)/3
def eta_μ {K:Type*} [Field K] (s5 im:K):K:=s5+2*im
def eta_sμ {K:Type*} [Field K] (s5 im:K):K:=(1+s5)/2+im*(s5-1)/2
def etaSig_x₀ {K:Type*} [Field K] (s5 im:K):K:=(-2-s5+5*im+2*im*s5)/3
def tZ {K:Type*} [Field K] (s5 im:K):K := -s5-2*im
def qb3 {K:Type*} [Field K] (s5 im:K):K:=(1-s5)/2+im*(s5+1)/2
def qap {K:Type*} [Field K] (s5 im u:K):K :=
 ((-1+im)/4)*(u^2-(2-s5))/u^2
def uk {K:Type*} [CommRing K] (s5 im v:K):K :=
 6*v+(7+3*s5-3*im-im*s5)
def tJ {K:Type*} [CommRing K] (s5 im v:K):K :=
 2*v^3+(7+3*s5-3*im-im*s5)*v^2 +
  (16+6*s5-4*im)*v+(7+3*s5+3*im+im*s5)
def uv {K:Type*} [CommRing K] (s5 im:K):K :=
 7+s5-7*im+im*s5
def uY {K:Type*} [Field K] (s5 im v:K):K :=
 216*tJ s5 im v/(uv s5 im*(uk s5 im v)^3)
section CurveHelpers
variable {K:Type*} [Field K]
lemma curveAB_negY (A B x y:K):(curveAB K A B).toAffine.negY x y = -y:=by
 simp [Affine.negY,curveAB]
lemma curveAB_Δ (A B:K):(curveAB K A B).Δ = 16*B^2*(A^2-4*B):=by
 simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,curveAB];ring
lemma curveAB_Δ_ne_zero {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):(curveAB K A B).Δ ≠ 0:=by
 rw [curveAB_Δ]
 have h16:(16:K)≠0:=by
  have:(16:K)=2^4:=by norm_num
  rw [this]; exact pow_ne_zero 4 h2
 exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hB)) hD
lemma curveAB_equation_iff (A B x y:K):(curveAB K A B).toAffine.Equation x y<->y^2=x^3+A*x^2+B*x:=by
 rw [Affine.equation_iff];simp [curveAB]
lemma curveAB_nonsingular_iff {A B x y:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):(curveAB K A B).toAffine.Nonsingular x y<->y^2=x^3+A*x^2+B*x:=by
 rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero (curveAB_Δ_ne_zero h2 hB hD),curveAB_equation_iff]
lemma tg {A B:K} (hB:B≠0):(curveAB K A B).toAffine.Nonsingular 0 0:=by
 rw [Affine.nonsingular_zero];exact ⟨rfl,Or.inr hB⟩
def qaM (A B:K) (hB:B≠0):(curveAB K A B).toAffine.Point :=
 .some 0 0 (tg hB)
lemma qcq {A B:K} (hB:B≠0) : -qaM A B hB=qaM A B hB:=by
 rw [qaM,Affine.Point.neg_some];congr 1;simp [curveAB]
lemma qbB [DecidableEq K] {A B:K} (hB:B≠0):(2 : ℤ)•qaM A B hB=0:=by
 rw [two_zsmul]
 exact Affine.Point.add_self_of_Y_eq (by simp [curveAB])
lemma qas {im:K} (him:im^2 = -1):im≠0:=by
 intro h0;rw [h0,zero_pow two_ne_zero] at him;exact one_ne_zero (neg_eq_zero.mp him.symm)
lemma qal {s5:K} (hs5:s5^2=5):(2-s5:K)≠0:=by
 intro h0
 have h1:(2-s5)*(2+s5) = -1:=by linear_combination -hs5
 rw [h0,zero_mul] at h1;exact one_ne_zero (neg_eq_zero.mp h1.symm)
lemma qam {s5:K} (hs5:s5^2=5):(2+s5:K)≠0:=by
 intro h0
 have h1:(2-s5)*(2+s5) = -1:=by linear_combination -hs5
 rw [h0,mul_zero] at h1;exact one_ne_zero (neg_eq_zero.mp h1.symm)
lemma tn {im:K} (him:im^2 = -1) (h2:(2:K)≠0):(1+im:K)≠0:=by
 intro h0
 have h1:(1+im)*(1-im)=2:=by linear_combination -him
 rw [h0,zero_mul] at h1;exact h2 h1.symm
lemma tm {im:K} (him:im^2 = -1) (h2:(2:K)≠0):(1-im:K)≠0:=by
 intro h0
 have h1:(1+im)*(1-im)=2:=by linear_combination -him
 rw [h0,mul_zero] at h1;exact h2 h1.symm
lemma E_B_ne_zero {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):(2*im*(2-s5):K)≠0 :=
 mul_ne_zero (mul_ne_zero h2 (qas him)) (qal hs5)
lemma E_disc_ne_zero {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):((4*(1+im))^2-4*(2*im*(2-s5)):K)≠0:=by
 have heq:((4*(1+im))^2-4*(2*im*(2-s5)):K)=8*im*(2+s5):=by
  linear_combination 16*him
 rw [heq]
 have h8:(8:K)≠0:=by
  have:(8:K)=2^3:=by norm_num
  rw [this]; exact pow_ne_zero 3 h2
 exact mul_ne_zero (mul_ne_zero h8 (qas him)) (qam hs5)
lemma Esig_B_ne_zero {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):(-2*im*(2+s5):K)≠0 :=
 mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) (qas him)) (qam hs5)
lemma Esig_disc_ne_zero {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):((4*(1-im))^2-4*(-2*im*(2+s5)):K)≠0:=by
 have heq:((4*(1-im))^2-4*(-2*im*(2+s5)):K) = -8*im*(2-s5):=by
  linear_combination 16*him
 rw [heq]
 have h8:(-8:K)≠0:=by
  have:(-8:K) = -(2^3):=by norm_num
  rw [this]; exact neg_ne_zero.mpr (pow_ne_zero 3 h2)
 exact mul_ne_zero (mul_ne_zero h8 (qas him)) (qal hs5)
end CurveHelpers
section Z4AndIotaSig
structure Z4 where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
def qS:Z4:=⟨0,0,0,0⟩
def qZ (x y:Z4):Z4:=⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def zY (x:Z4):Z4:=⟨-x.a,-x.b,-x.c,-x.d⟩
def qW (x y:Z4):Z4:=⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def qY (x y:Z4):Z4 :=
 ⟨x.a*y.a+5*x.b*y.b-x.c*y.c-5*x.d*y.d,x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,x.a*y.c+5*x.b*y.d+x.c*y.a+5*x.d*y.b,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def qM:List Z4->List Z4->List Z4
 | [],q=>q
 | p,[]=>p
 | a :: as,b :: bs=>qZ a b :: qM as bs
def qI:List Z4->List Z4
 | []=>[]
 | a :: as=>zY a :: qI as
def qH:List Z4->List Z4->List Z4
 | [],q=>qI q
 | p,[]=>p
 | a :: as,b :: bs=>qW a b :: qH as bs
def qC (c:Z4):List Z4->List Z4
 | []=>[]
 | a :: as=>qY c a :: qC c as
def qO:List Z4->List Z4->List Z4
 | [],_=>[]
 | a :: as,q=>qM (qC a q) (qS :: qO as q)
def qE:List Z4->Prop
 | []=>True
 | c :: cs=>c.a=0/\c.b=0/\c.c=0/\c.d=0/\qE cs
def qJ {K:Type*} [CommRing K] (s5 im:K) (x:Z4):K :=
 (x.a:K)+(x.b:K)*s5+(x.c:K)*im+(x.d:K)*s5*im
lemma zM {K:Type*} [CommRing K] (s5 im:K):qJ s5 im qS=0:=by
 simp [qJ,qS]
lemma kd {K:Type*} [CommRing K] (s5 im:K) (x y:Z4):qJ s5 im (qZ x y)=qJ s5 im x+qJ s5 im y:=by
 simp only [qJ,qZ,Int.cast_add]; ring
lemma kb {K:Type*} [CommRing K] (s5 im:K) (x:Z4):qJ s5 im (zY x) = -qJ s5 im x:=by
 simp only [qJ,zY,Int.cast_neg]; ring
lemma ka {K:Type*} [CommRing K] (s5 im:K) (x y:Z4):qJ s5 im (qW x y)=qJ s5 im x-qJ s5 im y:=by
 simp only [qJ,qW,Int.cast_sub]; ring
lemma kc {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (x y:Z4):qJ s5 im (qY x y)=qJ s5 im x*qJ s5 im y:=by
 simp only [qJ,qY,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat];linear_combination
  -((x.b:K)*(y.b:K)+(x.d:K)*(y.d:K)*im^2+((x.b:K)*(y.d:K)+(x.d:K)*(y.b:K))*im)*hs5 -
  ((x.c:K)*(y.c:K)+5*(x.d:K)*(y.d:K)+((x.c:K)*(y.d:K)+(x.d:K)*(y.c:K))*s5)*him
def qB {K:Type*} [CommRing K] (s5 im x:K):List Z4->K
 | []=>0
 | c :: cs=>qJ s5 im c+x*qB s5 im x cs
lemma zc {K:Type*} [CommRing K] (s5 im x:K) (p q:List Z4):qB s5 im x (qM p q)=qB s5 im x p+qB s5 im x q:=by
 induction p generalizing q with
 | nil=>simp [qM,qB]
 | cons a as ih =>
   cases q with
   | nil=>simp [qM,qB]
   | cons b bs =>
     simp only [qM,qB,kd,ih];ring
lemma zz {K:Type*} [CommRing K] (s5 im x:K) (p:List Z4):qB s5 im x (qI p) = -qB s5 im x p:=by
 induction p with
 | nil=>simp [qI,qB]
 | cons a as ih =>
   simp only [qI,qB,kb,ih];ring
lemma zh {K:Type*} [CommRing K] (s5 im x:K) (p q:List Z4):qB s5 im x (qH p q)=qB s5 im x p-qB s5 im x q:=by
 induction p generalizing q with
 | nil=>simp [qH,qB,zz]
 | cons a as ih =>
   cases q with
   | nil=>simp [qH,qB]
   | cons b bs =>
     simp only [qH,qB,ka,ih];ring
lemma qG {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (x:K) (c:Z4) (p:List Z4):qB s5 im x (qC c p)=qJ s5 im c*qB s5 im x p:=by
 induction p with
 | nil=>simp [qC,qB]
 | cons a as ih =>
   simp only [qC,qB,kc hs5 him,ih];ring
lemma zb {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (x:K) (p q:List Z4):qB s5 im x (qO p q)=qB s5 im x p*qB s5 im x q:=by
 induction p with
 | nil=>simp [qO,qB]
 | cons a as ih =>
   simp only [qO,zc,qG hs5 him,qB,zM,zero_add,ih];ring
lemma zg {K:Type*} [CommRing K] (s5 im x:K) {p:List Z4} (hp:qE p):qB s5 im x p=0:=by
 induction p with
 | nil=>rfl
 | cons c cs ih =>
   rcases hp with ⟨ha,hb,hc,hd,hcs⟩;simp only [qB,qJ,ha,hb,hc,hd,Int.cast_zero,zero_mul,add_zero,ih hcs,mul_zero]
lemma qD {K:Type*} [CommRing K] (s5 im x:K) {p q:List Z4} (h:qE (qH p q)):qB s5 im x p=qB s5 im x q:=by
 have h0:=zg s5 im x h;rw [zh] at h0;exact sub_eq_zero.mp h0
lemma qF {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (x:K) {p q r:List Z4} (h:qE (qH (qO p q) r)):qB s5 im x p*qB s5 im x q=qB s5 im x r:=by
 rw [← zb hs5 him];exact qD s5 im x h
def qK:List Z4 :=
 [⟨0,0,0,0⟩,⟨0,0,9,0⟩,⟨-3,3,3,3⟩,⟨2,0,0,1⟩]
def qN:List Z4 :=
 [⟨20,9,-18,-8⟩,⟨21,9,-9,-3⟩,⟨9,0,0,0⟩]
def qQ:List Z4 :=
 [⟨7,3,-3,-1⟩,⟨6,0,0,0⟩]
def zw:List Z4 :=
 [⟨7,-3,3,-1⟩,⟨6,0,0,0⟩]
def zS:List Z4 :=
 [⟨20,-9,18,-8⟩,⟨21,-9,9,-3⟩,⟨9,0,0,0⟩]
def zx:List Z4 :=
 [⟨7,3,3,1⟩,⟨16,6,-4,0⟩,⟨7,3,-3,-1⟩,⟨2,0,0,0⟩]
def zk:List Z4 :=
 [⟨0,0,0,0⟩,⟨-45,-20,0,0⟩,⟨-70,-30,0,0⟩,⟨-40,-14,0,0⟩,⟨-10,-2,0,0⟩,⟨-1,0,0,0⟩]
def qX:List Z4 :=
 [⟨9,4,0,0⟩,⟨30,14,0,0⟩,⟨40,14,0,0⟩,⟨10,10,0,0⟩,⟨5,0,0,0⟩]
def qP:List Z4 :=
 [⟨5,2,0,0⟩,⟨5,5,0,0⟩,⟨5,0,0,0⟩]
def ke:List Z4 :=
 [⟨20,9,-180,-80⟩,⟨-245,-105,-330,-154⟩,⟨-245,-149,-260,-154⟩,⟨-55,-79,-40,-104⟩,⟨-35,0,0,-22⟩]
def zd:List Z4 :=
 [⟨-255,-114,-15,-6⟩,⟨-365,-186,-330,-133⟩,⟨-550,-200,-590,-392⟩,⟨-650,-120,-840,-154⟩,⟨-5,-172,-205,-88⟩,⟨-55,0,0,-23⟩]
def zR:List Z4 :=
 [⟨0,0,0,0⟩,⟨2,1,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩]
def zl:List Z4 :=
 [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨-81,0,0,0⟩,⟨-54,-54,-54,54⟩,⟨0,-54,108,0⟩,⟨-42,6,42,6⟩,⟨-1,0,0,4⟩]
def zf:List Z4 :=
 [⟨0,0,0,0⟩,⟨162,72,180,81⟩,⟨330,138,318,138⟩,⟨224,108,270,76⟩,⟨30,54,54,42⟩,⟨18,0,0,9⟩]
def zj:List Z4 :=
 [⟨161,72,-1440,-644⟩,⟨1086,486,-2106,-942⟩,⟨1080,486,-972,-432⟩,⟨378,162,-162,-54⟩,⟨81,0,0,0⟩]
def zv:List Z4 :=
 [⟨724,324,-1404,-628⟩,⟨1440,648,-1296,-576⟩,⟨756,324,-324,-108⟩,⟨216,0,0,0⟩]
def za:List Z4 :=
 [⟨38,17,-340,-152⟩,⟨-390,-174,-1218,-546⟩,⟨-969,-444,-1488,-660⟩,⟨-788,-324,-972,-412⟩,⟨-282,-81,-324,-168⟩,⟨-30,-6,-42,-42⟩,⟨1,0,0,-4⟩]
def qT:List Z4 :=
 [⟨0,0,0,0⟩,⟨324,144,360,162⟩,⟨660,276,636,276⟩,⟨448,216,540,152⟩,⟨60,108,108,84⟩,⟨36,0,0,18⟩]
def qR:List Z4 :=
 [⟨38,17,-340,-152⟩,⟨-390,-174,-1218,-546⟩,⟨-1293,-588,-1848,-822⟩,⟨-1448,-600,-1608,-688⟩,⟨-730,-297,-864,-320⟩,⟨-90,-114,-150,-126⟩,⟨-35,0,0,-22⟩]
def zL:List Z4 :=
 [⟨38,17,-340,-152⟩,⟨258,114,-498,-222⟩,⟨189,108,-216,-108⟩,⟨0,0,0,0⟩,⟨-162,27,108,0⟩,⟨-42,6,42,6⟩,⟨-1,0,0,4⟩]
def zG:List Z4 :=
 [⟨116640,52164,365148,163296⟩,⟨526284,235440,1161108,519264⟩,⟨762264,338904,1672488,747576⟩,⟨534816,244944,1224720,555120⟩,⟨195048,81648,326592,147096⟩,⟨-48600,0,-192456,-50544⟩,⟨-77112,-22680,-158760,-58968⟩,⟨-23328,-15984,-65232,-11664⟩,⟨-4104,-3348,-11772,-1080⟩,⟨108,-432,-108,-432⟩]
def zF:List Z4 :=
 [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,1329696,594864⟩,⟨519048,227448,4391496,1965384⟩,⟨1353024,583200,6286896,2776032⟩,⟨1312200,704376,5105592,2187000⟩,⟨706752,438912,2209248,1197072⟩,⟨476280,36936,678456,351864⟩,⟨46656,23328,198288,23328⟩,⟨-5832,5832,5832,5832⟩]
def zq:List Z4 :=
 [⟨116640,52164,365148,163296⟩,⟨526284,235440,1161108,519264⟩,⟨762264,338904,3002184,1342440⟩,⟨1053864,472392,5616216,2520504⟩,⟨1548072,664848,6613488,2923128⟩,⟨1263600,704376,4913136,2136456⟩,⟨629640,416232,2050488,1138104⟩,⟨452952,20952,613224,340200⟩,⟨42552,19980,186516,22248⟩,⟨-5724,5400,5724,5400⟩]
def zy:List Z4 :=
 [⟨1104840,494100,3458700,1546776⟩,⟨6873120,3073788,16906320,7560756⟩,⟨16300980,7288488,49048200,21934908⟩,⟨24908580,11152728,107663580,48154392⟩,⟨35279280,15746184,168403320,75238416⟩,⟨42992640,19475640,180156960,80794152⟩,⟨38978280,16504560,132678000,59655096⟩,⟨22346280,9761904,69738840,29552688⟩,⟨6349320,4635684,22978620,10941912⟩,⟨3002400,432972,4637520,2783268⟩,⟨319140,98280,1096200,166860⟩,⟨-28620,27000,28620,27000⟩]
def zP:List Z4 :=
 [⟨129600,57960,14490,6480⟩,⟨380310,170130,342030,153030⟩,⟨576140,256560,1264560,566890⟩,⟨296600,129640,2419480,1065400⟩,⟨-488240,-154480,3136580,1441040⟩,⟨-541980,-421620,3042660,1424340⟩,⟨-557480,-170800,2437520,818900⟩,⟨-296680,8680,756280,522520⟩,⟨103280,-59800,273410,118240⟩,⟨-19690,9490,62110,9910⟩,⟨380,0,0,2530⟩]
def T1_L:List Z4 :=
 [⟨0,0,0,0⟩,⟨549000,245520,61380,27450⟩,⟨2129670,952410,1507170,674010⟩,⟨4085920,1827740,6746180,3016940⟩,⟨3926270,1752250,15566230,6970870⟩,⟨13660,-22080,24420840,10847150⟩,⟨-4848420,-1873500,28172820,12720900⟩,⟨-4625120,-2740040,24276760,11213720⟩,⟨-3321860,-1384140,16917900,6501260⟩,⟨-1836640,-152400,6600660,3418870⟩,⟨124510,-231230,2023690,1077410⟩,⟨25280,-21460,534500,162940⟩,⟨-18170,9490,62110,20030⟩,⟨380,0,0,2530⟩]
def zT:List Z4 :=
 [⟨38,17,-340,-152⟩,⟨906,402,222,102⟩,⟨1995,804,1416,606⟩,⟨1664,816,1824,472⟩,⟨406,567,648,320⟩,⟨174,102,66,114⟩,⟨37,0,0,14⟩]
def zi:List Z4 :=
 [⟨0,0,0,0⟩,⟨0,0,81,36⟩,⟨33,15,357,165⟩,⟨138,56,680,267⟩,⟨150,106,490,282⟩,⟨200,28,295,100⟩,⟨5,35,65,25⟩,⟨10,0,0,5⟩]
def T2_L:List Z4 :=
 [⟨0,0,0,0⟩,⟨549000,245520,61380,27450⟩,⟨2129670,952410,1507170,674010⟩,⟨1169920,523640,9354380,4183340⟩,⟨-7659430,-3429050,28723330,12854170⟩,⟨-20233640,-9072480,53213640,23718590⟩,⟨-25352820,-11010540,64433220,28934100⟩,⟨-17942720,-8635440,53454120,24321080⟩,⟨-8997820,-3970980,32603220,13636900⟩,⟨-3387240,-956080,12422900,6018390⟩,⟨-176050,-388110,3521850,1689970⟩,⟨-33600,-31240,778700,255900⟩,⟨-26750,10750,80650,30050⟩,⟨200,0,0,3250⟩]
def zN:List Z4 :=
 [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨-1620,-729,1458,648⟩,⟨-4023,-1755,5211,2241⟩,⟨-4455,-1512,6912,3240⟩,⟨-1518,-1110,4218,2670⟩,⟨-4,-495,2610,664⟩,⟨-339,81,567,141⟩,⟨-9,0,0,36⟩]
def T3_L:List Z4 :=
 [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨2916000,1304100,-2608200,-1166400⟩,⟨11585700,5181300,-13157100,-5883300⟩,⟨20247300,9050400,-28792800,-12871440⟩,⟨20504400,9137040,-36260400,-16213200⟩,⟨13317600,5895400,-29177360,-13107360⟩,⟨5675960,2586840,-15685320,-7135640⟩,⟨1550600,803680,-5822240,-2599520⟩,⟨300560,156880,-1498160,-612560⟩,⟨58880,9780,-244200,-92960⟩,⟨8580,-1260,-18540,-10020⟩,⟨180,0,0,-720⟩]
lemma qU {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v qK=(etaNum (-s5) (-im)).eval v:=by
 simp only [qK,etaNum,qB,qJ,eval_sub,eval_mul,eval_pow,eval_C,eval_X];push_cast; ring
lemma qL {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v qN=(etaDen (-s5) (-im)).eval v:=by
 simp only [qN,etaDen,qB,qJ,eval_add,eval_mul,eval_pow,eval_C,eval_X];push_cast; ring
lemma zO {K:Type*} [CommRing K] (s5 im u:K):qB s5 im u zS=(etaDen s5 im).eval u:=by
 simp only [zS,etaDen,qB,qJ,eval_add,eval_mul,eval_pow,eval_C,eval_X];push_cast; ring
lemma qV {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v qQ=uk s5 im v:=by
 simp only [qQ,uk,qB,qJ]; push_cast; ring
lemma zI {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v zx=tJ s5 im v:=by
 simp only [zx,tJ,qB,qJ]; push_cast; ring
lemma zB {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v zk=(iotaSigNum s5).eval v:=by
 simp only [zk,iotaSigNum,qB,qJ,eval_mul,eval_neg,eval_add,eval_pow,eval_C,eval_X];push_cast; ring
lemma q2 {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v qX=(iotaSigDen s5).eval v:=by
 simp only [qX,iotaSigDen,qB,qJ,eval_add,eval_mul,eval_pow,eval_C,eval_X];push_cast; ring
lemma zJ {K:Type*} [CommRing K] (s5 im v:K):qB s5 im v zR=v^3+4*v^2+(2+s5)*v:=by
 simp only [zR,qB,qJ]; push_cast; ring
lemma zZ {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (u:K):(qB s5 im u zw)^2=4*(etaDen s5 im).eval u:=by
 rw [sq,← zO s5 im u];have h:=qF hs5 him u (p:=zw) (q:=zw)
  (r:=qC ⟨4,0,0,0⟩ zS) (by
   simp only [zw,zS,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [h,qG hs5 him];simp [qJ]
lemma zm {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(uk s5 im v)^2=4*(etaDen (-s5) (-im)).eval v:=by
 rw [← qV s5 im v,← qL s5 im v,sq];have h:=qF hs5 him v (p:=qQ) (q:=qQ)
  (r:=qC ⟨4,0,0,0⟩ qN) (by
   simp only [qQ,qN,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [h,qG hs5 him];simp [qJ]
lemma zD {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(qB s5 im v qP)^2=5*(iotaSigDen s5).eval v:=by
 rw [sq,← q2 s5 im v];have h:=qF hs5 him v (p:=qP) (q:=qP)
  (r:=qC ⟨5,0,0,0⟩ qX) (by
   simp only [qP,qX,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [h,qG hs5 him];simp [qJ]
lemma zQ {K:Type*} [Field K] (s5:K) {im:K} (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (u:K):(1+im)*u-eta_x₀ s5 im=(1+im)*qB s5 im u zw/6:=by
 have h6:(6:K)≠0:=by
  have:(6:K)=2*3:=by norm_num
  rw [this]; exact mul_ne_zero h2 h3
 simp only [eta_x₀,zw,qB,qJ];push_cast;field_simp [h2,h3,h6];ring_nf;rw [him];ring
lemma zr {K:Type*} [Field K] (s5:K) {im:K} (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (v:K):(1-im)*v-etaSig_x₀ s5 im=(1-im)*uk s5 im v/6:=by
 have h6:(6:K)≠0:=by
  have:(6:K)=2*3:=by norm_num
  rw [this]; exact mul_ne_zero h2 h3
 simp only [etaSig_x₀,uk];field_simp [h2,h3,h6];ring_nf;rw [him];ring
lemma zo {K:Type*} [Field K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0):uv s5 im≠0:=by
 intro h0
 have h1:uv s5 im*(7+s5+7*im-im*s5)=108:=by
  simp only [uv];ring_nf;rw [hs5,him];ring
 rw [h0,zero_mul] at h1
 have h108:(108:K)≠0:=by
  have:(108:K)=2^2*3^3:=by norm_num
  rw [this]; exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)
 exact h108 h1.symm
lemma zn {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(qB s5 im v qK)^2=qB s5 im v zl:=by
 rw [sq]
 exact qF hs5 him v (by
  simp only [qK,zl,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
  norm_num)
lemma zA {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):qB s5 im v qK*qB s5 im v qN=qB s5 im v zf :=
 qF hs5 him v (by
  simp only [qK,qN,zf,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
  norm_num)
lemma zH {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(qB s5 im v qN)^2=qB s5 im v zj:=by
 rw [sq]
 exact qF hs5 him v (by
  simp only [qN,zj,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
  norm_num)
lemma zU {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(qB s5 im v qQ)^3=qB s5 im v zv:=by
 have h2:(qB s5 im v qQ)^2=4*qB s5 im v qN:=by
  rw [qV,qL]; exact zm hs5 him v
 rw [pow_succ,h2];have h:=qF hs5 him v (p:=qC ⟨4,0,0,0⟩ qN) (q:=qQ)
  (r:=zv) (by
   simp only [qN,qQ,zv,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [qG hs5 him] at h
 simpa [qJ] using h
lemma zs {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K) : -((qB s5 im v qK)^2+4*(qB s5 im v qK*qB s5 im v qN)+(2-s5)*(qB s5 im v qN)^2)=qB s5 im v za:=by
 rw [zn hs5 him v,zA hs5 him v,zH hs5 him v]
 have h1:(4:K)*qB s5 im v zf =
   qB s5 im v (qC ⟨4,0,0,0⟩ zf):=by
  rw [qG hs5 him]; simp [qJ]
 have h2:(2-s5:K)*qB s5 im v zj =
   qB s5 im v (qC ⟨2,-1,0,0⟩ zj):=by
  rw [qG hs5 him]; simp [qJ]; ring
 rw [h1,h2,← zc,← zc,← zz]
 exact qD s5 im v (by
  simp only [zl,zf,zj,za,qE,qH,qM,qC,qI,qW,qZ,qY,zY]
  norm_num)
lemma ze {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):2*(qB s5 im v qK*qB s5 im v qN)=qB s5 im v qT:=by
 rw [zA hs5 him v]
 have h:(2:K)*qB s5 im v zf =
   qB s5 im v (qC ⟨2,0,0,0⟩ zf):=by
  rw [qG hs5 him]; simp [qJ]
 rw [h]
 exact qD s5 im v (by
  simp only [zf,qT,qE,qH,qC,qI,qW,qY]
  norm_num)
lemma zp {K:Type*} [CommRing K] {s5 im:K} (v:K):qB s5 im v za-v*qB s5 im v qT=qB s5 im v qR:=by
 have hv:v*qB s5 im v qT=qB s5 im v (qS :: qT):=by
  simp [qB,zM]
 rw [hv,← zh]
 exact qD s5 im v (by
  simp only [za,qT,qR,qE,qH,qI,qW,qS]
  norm_num)
lemma zK {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):5*qB s5 im v qR=qB s5 im v qP*qB s5 im v ke:=by
 have hL:(5:K)*qB s5 im v qR =
   qB s5 im v (qC ⟨5,0,0,0⟩ qR):=by
  rw [qG hs5 him]; simp [qJ]
 rw [hL,← zb hs5 him]
 exact qD s5 im v (by
  simp only [qR,qP,ke,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
  norm_num)
lemma zX {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(qB s5 im v qK)^2-(2-s5)*(qB s5 im v qN)^2=qB s5 im v zL:=by
 rw [zn hs5 him v,zH hs5 him v]
 have h:(2-s5:K)*qB s5 im v zj =
   qB s5 im v (qC ⟨2,-1,0,0⟩ zj):=by
  rw [qG hs5 him]; simp [qJ]; ring
 rw [h,← zh]
 exact qD s5 im v (by
  simp only [zl,zj,zL,qE,qH,qC,qI,qW,qY]
  norm_num)
lemma zV {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):54*(-1+im)*((qB s5 im v qK)^2-(2-s5)*(qB s5 im v qN)^2)*qB s5 im v zx+uv s5 im*(qB s5 im v qK)^2*(qB s5 im v qQ)^3=qB s5 im v zq:=by
 rw [zX hs5 him v,zn hs5 him v,zU hs5 him v]
 have h1:54*(-1+im)*qB s5 im v zL*qB s5 im v zx =
   qB s5 im v zG:=by
  have hs:54*(-1+im:K)=qJ s5 im ⟨-54,0,54,0⟩:=by
   simp [qJ]; ring
  rw [mul_assoc,hs,← zb hs5 him,← qG hs5 him]
  exact qD s5 im v (by
   simp only [zL,zx,zG,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have h2:uv s5 im*qB s5 im v zl*qB s5 im v zv =
   qB s5 im v zF:=by
  have hc:uv s5 im=qJ s5 im ⟨7,1,-7,1⟩:=by
   simp [uv,qJ]; ring
  rw [mul_assoc,hc,← zb hs5 him,← qG hs5 him]
  exact qD s5 im v (by
   simp only [zl,zv,zF,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [h1,h2,← zc]
 exact qD s5 im v (by
  simp only [zG,zF,zq,qE,qH,qM,qI,qW,qZ]
  norm_num)
lemma zE {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):qB s5 im v zd*(2*uv s5 im*qB s5 im v qR)=qB s5 im v qP*qB s5 im v zq:=by
 have hL:qB s5 im v zd*(2*uv s5 im*qB s5 im v qR) =
   qB s5 im v zy:=by
  have hc:2*uv s5 im=qJ s5 im ⟨14,2,-14,2⟩:=by
   simp [uv,qJ]; ring
  rw [hc,← qG hs5 him]
  exact qF hs5 him v (by
   simp only [zd,qR,zy,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hR:qB s5 im v qP*qB s5 im v zq =
   qB s5 im v zy :=
  qF hs5 him v (by
   simp only [qP,zq,zy,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [hL,hR]
lemma zC {K:Type*} [CommRing K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (v:K):(v^3+4*v^2+(2+s5)*v)*(qB s5 im v zd)^2-10*qB s5 im v qK*qB s5 im v qX*((v+4)*qB s5 im v qT+qB s5 im v za)=20*(qB s5 im v qK)^2*qB s5 im v qN*qB s5 im v zk:=by
 have hM2:(qB s5 im v zd)^2=qB s5 im v zP:=by
  rw [sq]
  exact qF hs5 him v (by
   simp only [zd,zP,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hT1:(v^3+4*v^2+(2+s5)*v)*(qB s5 im v zd)^2 =
   qB s5 im v T1_L:=by
  rw [← zJ s5 im v,hM2]
  exact qF hs5 him v (by
   simp only [zR,zP,T1_L,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hVmid:(v+4)*qB s5 im v qT+qB s5 im v za =
   qB s5 im v zT:=by
  have hv4:v+4=qB s5 im v [⟨4,0,0,0⟩,⟨1,0,0,0⟩]:=by
   simp [qB,qJ]; ring
  rw [hv4,← zb hs5 him,← zc]
  exact qD s5 im v (by
   simp only [qT,za,zT,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hniD:qB s5 im v qK*qB s5 im v qX =
   qB s5 im v zi :=
  qF hs5 him v (by
   simp only [qK,qX,zi,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hT2:10*qB s5 im v qK*qB s5 im v qX *
   ((v+4)*qB s5 im v qT+qB s5 im v za) =
   qB s5 im v T2_L:=by
  rw [mul_assoc 10,hniD,hVmid]
  have h10:(10:K)*qB s5 im v zi =
    qB s5 im v (qC ⟨10,0,0,0⟩ zi):=by
   rw [qG hs5 him]; simp [qJ]
  rw [h10]
  exact qF hs5 him v (by
   simp only [zi,zT,T2_L,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hn2d:(qB s5 im v qK)^2*qB s5 im v qN =
   qB s5 im v zN:=by
  rw [zn hs5 him v]
  exact qF hs5 him v (by
   simp only [zl,qN,zN,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 have hT3:20*(qB s5 im v qK)^2*qB s5 im v qN *
   qB s5 im v zk=qB s5 im v T3_L:=by
  rw [mul_assoc 20,hn2d]
  have h20:(20:K)*qB s5 im v zN =
    qB s5 im v (qC ⟨20,0,0,0⟩ zN):=by
   rw [qG hs5 him]; simp [qJ]
  rw [h20]
  exact qF hs5 him v (by
   simp only [zN,zk,T3_L,qE,qH,qO,qM,qC,qI,qW,qZ,qY,qS]
   norm_num)
 rw [hT1,hT2,hT3,← zh]
 exact qD s5 im v (by
  simp only [T1_L,T2_L,T3_L,qE,qH,qI,qW]
  norm_num)
lemma qbZ {K:Type*} [Field K] {s5 im u:K} (him:im^2 = -1) (h2:(2:K)≠0) (hu:u≠0):iso2X (4*(1+im)) (2*im*(2-s5)) (im/2) ((1+im)*u)=(1-im)*(-(u^2+4*u+(2-s5))/(2*u)):=by
 simp only [iso2X];field_simp [h2,tn him h2,hu];ring_nf
 rw [show im^3 = -im by linear_combination im*him,him]
 ring
lemma qbk {K:Type*} [Field K] {s5 im u:K} (him:im^2 = -1) (h2:(2:K)≠0) (hu:u≠0):iso2S (2*im*(2-s5)) ((-1+im)/4) ((1+im)*u)=qap s5 im u:=by
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 simp only [iso2S,qap];field_simp [h2,h4,tn him h2,hu];ring_nf
 rw [show im^3 = -im by linear_combination im*him,him]
 ring
lemma tD {K:Type*} [Field K] {s5 im u:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (hd:(etaDen s5 im).eval u≠0):(1+im)*u≠eta_x₀ s5 im:=by
 intro heq;have hdx:(1+im)*u-eta_x₀ s5 im=0:=sub_eq_zero.mpr heq;rw [zQ s5 him h2 h3 u] at hdx
 have h6:(6:K)≠0:=by
  have:(6:K)=2*3:=by norm_num
  rw [this]; exact mul_ne_zero h2 h3
 have hdv0:qB s5 im u zw=0 :=
  (mul_eq_zero.mp ((div_eq_zero_iff.mp hdx).resolve_right h6)).resolve_left
   (tn him h2)
 have hsq:=zZ hs5 him u;rw [hdv0,zero_pow two_ne_zero] at hsq
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 exact hd ((mul_eq_zero.mp hsq.symm).resolve_left h4)
lemma tt {K:Type*} [Field K] {s5 im v:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (hd:(etaDen (-s5) (-im)).eval v≠0):(1-im)*v≠etaSig_x₀ s5 im:=by
 intro heq;have hdx:(1-im)*v-etaSig_x₀ s5 im=0:=sub_eq_zero.mpr heq;rw [zr s5 him h2 h3 v] at hdx
 have h6:(6:K)≠0:=by
  have:(6:K)=2*3:=by norm_num
  rw [this]; exact mul_ne_zero h2 h3
 have hdv0:uk s5 im v=0 :=
  (mul_eq_zero.mp ((div_eq_zero_iff.mp hdx).resolve_right h6)).resolve_left
   (tm him h2)
 have hsq:=zm hs5 him v;rw [hdv0,zero_pow two_ne_zero] at hsq
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 exact hd ((mul_eq_zero.mp hsq.symm).resolve_left h4)
lemma zu {K:Type*} [Field K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h3:(3:K)≠0):qaQ (4*(1+im)) (2*im*(2-s5)) (eta_x₀ s5 im)=(-24+16*s5-8*im)/3:=by
 simp only [qaQ,eta_x₀];field_simp [h3];ring_nf;rw [hs5,him];ring
lemma zt {K:Type*} [Field K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h3:(3:K)≠0):qaP (4*(1+im)) (2*im*(2-s5)) (eta_x₀ s5 im)=(-80+32*s5+224*im-112*im*s5)/27:=by
 have h27:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this]; exact pow_ne_zero 3 h3
 simp only [qaP,eta_x₀];field_simp [h3,h27];ring_nf
 rw [show s5^3=5*s5 by linear_combination s5*hs5,hs5,show im^3 = -im by linear_combination im*him,him]
 ring
lemma zW {K:Type*} [Field K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0):qbQ (4*(1+im)) (2*im*(2-s5)) (eta_x₀ s5 im)=(4+4*s5+4*im-4*im*s5)/3:=by
 have h6:(6:K)≠0:=by
  have:(6:K)=2*3:=by norm_num
  rw [this]; exact mul_ne_zero h2 h3
 have h27:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this]; exact pow_ne_zero 3 h3
 have h1:eta_x₀ s5 im≠0:=by
  intro h0
  have h4:3*eta_x₀ s5 im*(-2+s5+5*im-2*im*s5)*(9+4*s5)=6:=by
   simp only [eta_x₀];field_simp [h3];ring_nf
   rw [show s5^3=5*s5 by linear_combination s5*hs5,hs5,him]
   ring
  rw [h0,mul_zero,zero_mul,zero_mul] at h4;exact h6 h4.symm
 simp only [qbQ,zu hs5 him h3,zt hs5 him h3];apply mul_right_cancel₀ (pow_ne_zero 2 h1)
 have hmul:(-((-24+16*s5-8*im)/3)/eta_x₀ s5 im +
   (-80+32*s5+224*im-112*im*s5)/27/(eta_x₀ s5 im)^2) *
   (eta_x₀ s5 im)^2 =
   -((-24+16*s5-8*im)/3)*eta_x₀ s5 im +
   (-80+32*s5+224*im-112*im*s5)/27:=by
  field_simp [h1,h3,h27]
 rw [hmul];simp only [eta_x₀];field_simp [h3,h27];ring_nf
 rw [show s5^3=5*s5 by linear_combination s5*hs5,hs5,show im^3 = -im by linear_combination im*him,him]
 ring
theorem qbo {K:Type*} [Field K] {s5 im u:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (hd:(etaDen s5 im).eval u≠0):qcm (4*(1+im)) (2*im*(2-s5)) (eta_x₀ s5 im) (eta_μ s5 im) ((1+im)*u)=(1-im)*((etaNum s5 im).eval u/(etaDen s5 im).eval u):=by
 have h1:(1+im)*u-eta_x₀ s5 im≠0 :=
  sub_ne_zero.mpr (tD hs5 him h2 h3 hd)
 have h9:(9:K)≠0:=by
  have:(9:K)=3^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h3
 have h27:(27:K)≠0:=by
  have:(27:K)=3^3:=by norm_num
  rw [this]; exact pow_ne_zero 3 h3
 have h6:(6:K)≠0:=by
  have:(6:K)=2*3:=by norm_num
  rw [this]; exact mul_ne_zero h2 h3
 have hμ_ne:eta_μ s5 im≠0:=by
  intro h0
  have h5:eta_μ s5 im*(s5-2*im)=9:=by
   simp only [eta_μ]; ring_nf; rw [hs5,him]; ring
  rw [h0,zero_mul] at h5;exact h9 h5.symm
 have h4:=zQ s5 him h2 h3 u
 have hdx2:((1+im)*u-eta_x₀ s5 im)^2=2*im*(etaDen s5 im).eval u/9:=by
  rw [h4,div_pow,mul_pow,zZ hs5 him u];field_simp [h2,h3,h6,h9];ring_nf; rw [him]; ring
 simp only [qcm,qcb,zu hs5 him h3,zt hs5 him h3,zW hs5 him h2 h3];rw [div_eq_iff hμ_ne];apply mul_right_cancel₀ (pow_ne_zero 2 h1)
 have hL:((1+im)*u+(-24+16*s5-8*im)/3/((1+im)*u-eta_x₀ s5 im) +
   (-80+32*s5+224*im-112*im*s5)/27/((1+im)*u-eta_x₀ s5 im)^2 -
   (4+4*s5+4*im-4*im*s5)/3)*((1+im)*u-eta_x₀ s5 im)^2 =
   ((1+im)*u-(4+4*s5+4*im-4*im*s5)/3) *
    ((1+im)*u-eta_x₀ s5 im)^2 +
   (-24+16*s5-8*im)/3*((1+im)*u-eta_x₀ s5 im) +
   (-80+32*s5+224*im-112*im*s5)/27:=by
  field_simp [h1,h3,h27]; ring
 have hR:(1-im)*((etaNum s5 im).eval u/(etaDen s5 im).eval u)*eta_μ s5 im *
   ((1+im)*u-eta_x₀ s5 im)^2 =
   (1-im)*(etaNum s5 im).eval u*eta_μ s5 im*(2*im/9):=by
  rw [hdx2];field_simp [hd,h9]
 rw [hL,hR,hdx2,h4];simp only [etaNum,etaDen,eta_μ,zw,qB,qJ,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X];push_cast;field_simp [h2,h3,h6,h9,h27];ring_nf
 rw [hs5,show im^4=1 by linear_combination (im^2-1)*him,show im^3 = -im by linear_combination im*him,him]
 ring
theorem qaR {K:Type*} [Field K] {s5 im v:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (hd:(etaDen (-s5) (-im)).eval v≠0):qcm (4*(1-im)) (-2*im*(2+s5)) (etaSig_x₀ s5 im) (tZ s5 im) ((1-im)*v)=(1+im)*((etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v):=by
 have hs5':(-s5)^2=5:=by rw [neg_sq,hs5]
 have him':(-im)^2 = -1:=by rw [neg_sq,him]
 have h:=qbo hs5' him' h2 h3 hd
 have hA:(4*(1 + -im):K)=4*(1-im):=by ring
 have hB:(2 * -im*(2 - -s5):K) = -2*im*(2+s5):=by ring
 have hx0:eta_x₀ (-s5) (-im)=etaSig_x₀ s5 im:=by simp only [eta_x₀,etaSig_x₀]; ring
 have hμ : eta_μ (-s5) (-im)=tZ s5 im:=by simp only [eta_μ,tZ]; ring
 have hx:((1 + -im)*v:K)=(1-im)*v:=by ring
 have h1p:(1 - -im:K)=1+im:=by ring
 rw [hA,hB,hx0,hμ,hx,h1p] at h;exact h
theorem qaK {K:Type*} [Field K] {s5 im v:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (hd:(etaDen (-s5) (-im)).eval v≠0):qcx (4*(1-im)) (-2*im*(2+s5)) (etaSig_x₀ s5 im) (tZ s5 im) (qb3 s5 im) ((1-im)*v)=uY s5 im v:=by
 have hs5':(-s5)^2=5:=by rw [neg_sq,hs5]
 have him':(-im)^2 = -1:=by rw [neg_sq,him]
 have hA:(4*(1 + -im):K)=4*(1-im):=by ring
 have hB:(2 * -im*(2 - -s5):K) = -2*im*(2+s5):=by ring
 have hx0:eta_x₀ (-s5) (-im)=etaSig_x₀ s5 im:=by simp only [eta_x₀,etaSig_x₀]; ring
 have ht0:qaQ (4*(1-im)) (-2*im*(2+s5)) (etaSig_x₀ s5 im) =
     (-24-16*s5+8*im)/3:=by
   have h:=zu hs5' him' h3;rw [hA,hB,hx0] at h;rw [h]; ring
 have hu0:qaP (4*(1-im)) (-2*im*(2+s5)) (etaSig_x₀ s5 im) =
     (-80-32*s5-224*im-112*im*s5)/27:=by
   have h:=zt hs5' him' h3;rw [hA,hB,hx0] at h;rw [h]; ring
 have h2ms:2*(tZ s5 im*qb3 s5 im)=uv s5 im:=by
   simp only [tZ,qb3,uv];field_simp [h2];ring_nf; rw [hs5,him]; ring
 have h5:uv s5 im≠0:=zo hs5 him h2 h3
 have h1:uk s5 im v≠0:=by
   intro h0;have hsq:=zm hs5 him v;rw [h0,zero_pow two_ne_zero] at hsq
   have h4:(4:K)≠0:=by
     have:(4:K)=2^2:=by norm_num
     rw [this]; exact pow_ne_zero 2 h2
   exact hd ((mul_eq_zero.mp hsq.symm).resolve_left h4)
 have h1m:(1-im:K)≠0:=tm him h2
 have h6:(6:K)≠0:=by
   have:(6:K)=2*3:=by norm_num
   rw [this]; exact mul_ne_zero h2 h3
 have h27:(27:K)≠0:=by
   have:(27:K)=3^3:=by norm_num
   rw [this]; exact pow_ne_zero 3 h3
 have h8:=zr s5 him h2 h3 v;simp only [qcx,qcc,uY,ht0,hu0]
 rw [show tZ s5 im*qb3 s5 im=uv s5 im/2 by
   rw [← h2ms,mul_div_cancel_left₀ _ h2]]
 rw [div_div_eq_mul_div,div_eq_div_iff h5 (mul_ne_zero h5 (pow_ne_zero 3 h1))]
 have hgoal:(1-(-24-16*s5+8*im)/3/((1-im)*v-etaSig_x₀ s5 im)^2 -
     2*((-80-32*s5-224*im-112*im*s5)/27) /
       ((1-im)*v-etaSig_x₀ s5 im)^3)*(uk s5 im v)^3 =
     108*tJ s5 im v:=by
   apply mul_left_cancel₀ (pow_ne_zero 3 h1m)
   have hmul:(1-im)^3 *
       ((1-(-24-16*s5+8*im)/3/((1-im)*v-etaSig_x₀ s5 im)^2-2*((-80-32*s5-224*im-112*im*s5)/27)/((1-im)*v-etaSig_x₀ s5 im)^3)*(uk s5 im v)^3) =
       (1-im)^3*(uk s5 im v)^3 -
         36*((-24-16*s5+8*im)/3)*(1-im)*uk s5 im v -
         432*((-80-32*s5-224*im-112*im*s5)/27):=by
     rw [h8];field_simp [h1m,h1,h2,h3,h6,h27];ring
   rw [hmul];simp only [uk,tJ];field_simp [h3,h27];ring_nf
   rw [show s5^3=5*s5 by linear_combination s5*hs5,hs5,show im^6 = -1 by linear_combination (im^4-im^2+1)*him,show im^5=im by linear_combination (im^3-im)*him,show im^4=1 by linear_combination (im^2-1)*him,show im^3 = -im by linear_combination im*him,him]
   ring
 calc (1-(-24-16*s5+8*im)/3/((1-im)*v-etaSig_x₀ s5 im)^2 -
         2*((-80-32*s5-224*im-112*im*s5)/27) /
           ((1-im)*v-etaSig_x₀ s5 im)^3)*2 *
         (uv s5 im*(uk s5 im v)^3)
     = 2*uv s5 im *
         ((1-(-24-16*s5+8*im)/3/((1-im)*v-etaSig_x₀ s5 im)^2 -
           2*((-80-32*s5-224*im-112*im*s5)/27) /
             ((1-im)*v-etaSig_x₀ s5 im)^3)*(uk s5 im v)^3):=by ring
   _=2*uv s5 im*(108*tJ s5 im v):=by rw [hgoal]
   _=216*tJ s5 im v*uv s5 im:=by ring
theorem qaj {K:Type*} [Field K] {s5 im v:K}
  (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h5:(5:K)≠0)
  (hd:(etaDen (-s5) (-im)).eval v≠0)
  (hn:(etaNum (-s5) (-im)).eval v≠0)
  (hv2:let u1:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v;
   -(u1^2+4*u1+(2-s5))/(2*u1)≠v) :
  (iotaSigDen s5).eval v≠0:=by
 intro hden0
 have hk2:(qB s5 im v qP)^2=0:=by
  rw [zD hs5 him v,hden0,mul_zero]
 have hk0:qB s5 im v qP=0:=sq_eq_zero_iff.mp hk2;have h1:=zK hs5 him v;rw [hk0,zero_mul] at h1;have h0:qB s5 im v qR=0:=(mul_eq_zero.mp h1).resolve_left h5;rw [← zp v,← zs hs5 him v,← ze hs5 him v,qU,qL] at h0;apply hv2
 have h3:(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v≠0 :=
  div_ne_zero hn hd
 field_simp [h2,hd,hn,h3];linear_combination h0
theorem qaW {K:Type*} [Field K] [DecidableEq K] {s5 im v Y:K}
   (hs5:s5^2=5) (him:im^2 = -1)
   (h2:(2:K)≠0) (h3:(3:K)≠0) (h5:(5:K)≠0)
   (hQ:(Esig s5 im).toAffine.Nonsingular ((1-im)*v) Y)
   (hd:(etaDen (-s5) (-im)).eval v≠0)
   (hn:(etaNum (-s5) (-im)).eval v≠0)
   (hv2:let u1:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v;
     -(u1^2+4*u1+(2-s5))/(2*u1)≠v)
   (h2N:let u1:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v;
     let v2 := -(u1^2+4*u1+(2-s5))/(2*u1);
     (Esig s5 im).toAffine.Nonsingular ((1-im)*v2)
       (Y*uY s5 im v*qap s5 im u1)) :
   let u1:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v;let v2 := -(u1^2+4*u1+(2-s5))/(2*u1)
   (iotaSigDen s5).eval v≠0 ∧
     ∃ Y' hQ',Affine.Point.some ((1-im)*v2)
           (Y*uY s5 im v*qap s5 im u1) h2N -
         Affine.Point.some ((1-im)*v) Y hQ =
       .some ((1-im)*((iotaSigNum s5).eval v/(iotaSigDen s5).eval v)) Y' hQ':=by
 have he:(iotaSigDen s5).eval v≠0 :=
   qaj hs5 him h2 h5 hd hn hv2
 refine ⟨he,?_⟩
 set u1:K:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v;set v2:K := -(u1^2+4*u1+(2-s5))/(2*u1);have h1m:(1-im:K)≠0:=tm him h2;have hXne:(1-im)*v2≠(1-im)*v:=fun h=>hv2 (mul_left_cancel₀ h1m h)
 have hk:(Esig s5 im).toAffine.Nonsingular ((1-im)*v) (-Y):=by
   rw [Esig,curveAB_nonsingular_iff h2 (Esig_B_ne_zero hs5 him h2) (Esig_disc_ne_zero hs5 him h2),neg_sq];exact (curveAB_nonsingular_iff h2 (Esig_B_ne_zero hs5 him h2) (Esig_disc_ne_zero hs5 him h2)).mp hQ
 have hsub:Affine.Point.some ((1-im)*v2)
     (Y*uY s5 im v*qap s5 im u1) h2N -
     Affine.Point.some ((1-im)*v) Y hQ =
     Affine.Point.some ((1-im)*v2)
       (Y*uY s5 im v*qap s5 im u1) h2N +
     Affine.Point.some ((1-im)*v) (-Y) hk:=by
   rw [sub_eq_add_neg,Affine.Point.neg_some];congr 1;rw [Affine.Point.some.injEq]
   exact ⟨rfl,by simp [Esig,curveAB]⟩
 rw [hsub,Affine.Point.add_of_X_ne hXne]
 have hX:(Esig s5 im).toAffine.addX ((1-im)*v2) ((1-im)*v)
     ((Esig s5 im).toAffine.slope ((1-im)*v2) ((1-im)*v) (Y*uY s5 im v*qap s5 im u1) (-Y)) =
     (1-im)*((iotaSigNum s5).eval v/(iotaSigDen s5).eval v):=by
   have hY2:Y^2=(1-im)^3*(v^3+4*v^2+(2+s5)*v):=by
     have heq:=(curveAB_nonsingular_iff h2 (Esig_B_ne_zero hs5 him h2)
       (Esig_disc_ne_zero hs5 him h2)).mp hQ
     rw [heq];linear_combination (-2*v-s5*v+2*im*v+im*s5*v)*him
   set Stot:K:=uY s5 im v*qap s5 im u1
   have hq:uk s5 im v≠0:=by
     intro h0;have hsq:=zm hs5 him v;rw [h0,zero_pow two_ne_zero] at hsq
     have h4:(4:K)≠0:=by
       have:(4:K)=2^2:=by norm_num
       rw [this]; exact pow_ne_zero 2 h2
     exact hd ((mul_eq_zero.mp hsq.symm).resolve_left h4)
   have ha:uv s5 im≠0:=zo hs5 him h2 h3;have h8:u1≠0:=div_ne_zero hn hd
   have hg:qB s5 im v qR≠0:=by
     intro h0;rw [← zp v,← zs hs5 him v,← ze hs5 him v,qU,qL] at h0;apply hv2;change v2=v;dsimp only [v2,u1];field_simp [h2,hd,hn,h8];linear_combination h0
   have hk_ne:qB s5 im v qP≠0:=by
     intro h0;have hsq:=zD hs5 him v;rw [h0,zero_pow two_ne_zero] at hsq;exact he ((mul_eq_zero.mp hsq.symm).resolve_left h5)
   have hf:v2=qB s5 im v za/qB s5 im v qT:=by
     rw [← zs hs5 him v,← ze hs5 him v,qU,qL];dsimp only [v2,u1];field_simp [h2,hd,hn,h8]
   have hi:v2-v=qB s5 im v qR/qB s5 im v qT:=by
     have hv2d_ne:qB s5 im v qT≠0:=by
       rw [← ze hs5 him v,qU,qL];exact mul_ne_zero h2 (mul_ne_zero hn hd)
     rw [hf,← zp v];field_simp [hv2d_ne]
   have hc:qB s5 im v qQ≠0:=by rwa [qV]
   have h6:qB s5 im v qK≠0:=by rwa [qU]
   have h9:qB s5 im v qN≠0:=by rwa [qL]
   have hr:Stot+1=qB s5 im v zq /
       (uv s5 im*(qB s5 im v qK)^2*(qB s5 im v qQ)^3):=by
     have h4:(4:K)≠0:=by
       have:(4:K)=2^2:=by norm_num
       rw [this]; exact pow_ne_zero 2 h2
     have hh:Stot=54*(-1+im) *
         ((qB s5 im v qK)^2-(2-s5)*(qB s5 im v qN)^2) *
         qB s5 im v zx /
         (uv s5 im*(qB s5 im v qK)^2*(qB s5 im v qQ)^3):=by
       dsimp only [Stot,uY,qap,u1];rw [qU,qL,zI,qV];field_simp [h2,h4,hd,hn,hq,ha,h8];ring
     rw [hh,← zV hs5 him v];field_simp [ha,h6,hc]
   have hp:(Stot+1)/(v2-v) =
       qB s5 im v zd /
         (qB s5 im v qK*qB s5 im v qQ*qB s5 im v qP):=by
     rw [hr,hi,← ze hs5 him v]
     have hdv2:(qB s5 im v qQ)^2=4*qB s5 im v qN:=by
       rw [qV,qL]; exact zm hs5 him v
     have hII:=zE hs5 him v;field_simp [h2,ha,h6,h9,hc,hg,hk_ne];rw [hdv2];linear_combination -(2*qB s5 im v qN)*hII
   rw [Affine.slope_of_X_ne hXne];simp only [Affine.addX,Esig,curveAB,zero_mul,add_zero,sub_neg_eq_add]
   have ho:(Y*uY s5 im v*qap s5 im u1+Y)/((1-im)*v2-(1-im)*v) =
       Y*((Stot+1)/(v2-v))/(1-im):=by
     have hv2v:v2-v≠0:=sub_ne_zero.mpr hv2;dsimp only [Stot];field_simp [h1m,hv2v]
   rw [ho,div_pow,mul_pow,hY2,hp]
   have hnorm:(1-im)^3*(v^3+4*v^2+(2+s5)*v) *
       (qB s5 im v zd/(qB s5 im v qK*qB s5 im v qQ*qB s5 im v qP))^2 /
       (1-im)^2-4*(1-im)-(1-im)*v2-(1-im)*v =
       (1-im)*((v^3+4*v^2+(2+s5)*v) *
         (qB s5 im v zd/(qB s5 im v qK*qB s5 im v qQ*qB s5 im v qP))^2 -
         (v+4)-v2):=by
     have h32:(1-im)^3/(1-im)^2=1-im:=by
       rw [pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero 2 h1m)]
     calc _=((1-im)^3/(1-im)^2)*((v^3+4*v^2+(2+s5)*v) *
           (qB s5 im v zd /
             (qB s5 im v qK*qB s5 im v qQ *
               qB s5 im v qP))^2) -
           4*(1-im)-(1-im)*v2-(1-im)*v:=by ring
       _=_:=by rw [h32]; ring
   rw [hnorm];congr 1;rw [hf,← zB s5 im v,← q2 s5 im v]
   have hdv2:(qB s5 im v qQ)^2=4*qB s5 im v qN:=by
     rw [qV,qL]; exact zm hs5 him v
   have hk2:(qB s5 im v qP)^2=5*qB s5 im v qX:=by
     rw [q2]; exact zD hs5 him v
   have hb:qB s5 im v qX≠0:=by rwa [q2]
   have h1:=ze hs5 him v
   have hv2d_ne:qB s5 im v qT≠0:=by
     rw [← h1];exact mul_ne_zero h2 (mul_ne_zero h6 h9)
   have hIII:=zC hs5 him v;set nK:K:=qB s5 im v qK;set dK:K:=qB s5 im v qN;set dvK:K:=qB s5 im v qQ;set kK:K:=qB s5 im v qP;set MK:K:=qB s5 im v zd;set v2nK:K:=qB s5 im v za;set v2dK:K:=qB s5 im v qT;set iNK:K:=qB s5 im v zk;set iDK:K:=qB s5 im v qX
   have hj:(nK*dvK*kK)^2=20*nK^2*dK*iDK:=by
     calc (nK*dvK*kK)^2=nK^2*dvK^2*kK^2:=by ring
       _=nK^2*(4*dK)*(5*iDK):=by rw [hdv2,hk2]
       _=20*nK^2*dK*iDK:=by ring
   rw [div_pow,hj]
   have h20:(20:K)≠0:=by
     have:(20:K)=2^2*5:=by norm_num
     rw [this]; exact mul_ne_zero (pow_ne_zero 2 h2) h5
   have hbig:20*nK^2*dK*iDK≠0 :=
     mul_ne_zero (mul_ne_zero (mul_ne_zero h20 (pow_ne_zero 2 h6)) h9) hb
   apply mul_right_cancel₀ hbig
   have hm:(v^3+4*v^2+(2+s5)*v)*(MK^2/(20*nK^2*dK*iDK)) *
       (20*nK^2*dK*iDK)=(v^3+4*v^2+(2+s5)*v)*MK^2:=by
     rw [mul_assoc,div_mul_cancel₀ _ hbig]
   have hl:v2nK/v2dK*(20*nK^2*dK*iDK)=v2nK*(10*nK*iDK):=by
     have hfac:20*nK^2*dK*iDK=v2dK*(10*nK*iDK):=by
       rw [← h1]; ring
     rw [hfac,← mul_assoc,div_mul_cancel₀ _ hv2d_ne]
   have hrhs:iNK/iDK*(20*nK^2*dK*iDK)=20*nK^2*dK*iNK:=by
     have hfac:20*nK^2*dK*iDK=iDK*(20*nK^2*dK):=by ring
     rw [hfac,← mul_assoc,div_mul_cancel₀ _ hb];ring
   rw [sub_mul,sub_mul,hm,hl,hrhs];linear_combination hIII-(10*nK*iDK*(v+4))*h1
 refine ⟨(Esig s5 im).toAffine.addY ((1-im)*v2) ((1-im)*v) (Y*uY s5 im v*qap s5 im u1) ((Esig s5 im).toAffine.slope ((1-im)*v2) ((1-im)*v) (Y*uY s5 im v*qap s5 im u1) (-Y)),?_,?_⟩
 · rw [← hX];exact Affine.nonsingular_add h2N hk (fun h=>hXne h.1)
 · rw [Affine.Point.some.injEq];exact ⟨hX,rfl⟩
theorem eta_ne_zero_of_eight_torsion {G₁ G₂:Type*} [AddCommGroup G₁] [AddCommGroup G₂] {eta:G₁ →+ G₂} {etaHat:G₂ →+ G₁} (hcomp:etaHat.comp eta=(3 : ℤ)•AddMonoidHom.id G₁) {P:G₁} (h8:(8 : ℤ)•P=0) (hP:P≠0):eta P≠0:=by
 intro h0
 have h3:(3 : ℤ)•P=0:=by
   have h:=DFunLike.congr_fun hcomp P;simp only [comp_apply,zsmul_apply,id_apply] at h;rw [← h,h0,map_zero]
 apply hP
 calc P=(1 : ℤ)•P:=(one_zsmul P).symm
   _=(3*3-8 : ℤ)•P:=by norm_num
   _=(3 : ℤ)•((3 : ℤ)•P)-(8 : ℤ)•P:=by rw [sub_zsmul,mul_zsmul,sub_eq_add_neg]
   _=0:=by rw [h3,h8,smul_zero,sub_self]
theorem uV {G₁ G₂:Type*} [AddCommGroup G₁] [AddCommGroup G₂] {eta:G₁ →+ G₂} {etaSig:G₂ →+ G₁} {phi2:G₁ →+ G₂} {iotaSig:G₂ →+ G₂} (hiotaSig:iotaSig=phi2.comp etaSig-AddMonoidHom.id G₂) (heta_etaSig:eta.comp etaSig=(-2 : ℤ)•AddMonoidHom.id G₂+iotaSig) {Q:G₂} (h0:etaSig Q=0):(3 : ℤ)•Q=0:=by
 have h:=DFunLike.congr_fun heta_etaSig Q;simp only [comp_apply,AddMonoidHom.add_apply,zsmul_apply,id_apply,hiotaSig,AddMonoidHom.sub_apply,h0,map_zero,zero_sub] at h
 have h1:(-3 : ℤ)•Q=0:=by
   calc (-3 : ℤ)•Q=(-2 : ℤ)•Q + -Q:=by
         rw [show (-3 : ℤ)=(-2)+(-1) by norm_num,add_zsmul,neg_one_zsmul]
     _=0:=h.symm
 rw [neg_zsmul,neg_eq_zero] at h1;exact h1
theorem tU {G₁ G₂:Type*} [AddCommGroup G₁] [AddCommGroup G₂] {eta:G₁ →+ G₂} {etaSig:G₂ →+ G₁} {phi2:G₁ →+ G₂} {iotaSig:G₂ →+ G₂} (hiotaSig:iotaSig=phi2.comp etaSig-AddMonoidHom.id G₂) (heta_etaSig:eta.comp etaSig=(-2 : ℤ)•AddMonoidHom.id G₂+iotaSig) {Q:G₂} (h8:(8 : ℤ)•Q=0) (hQ:Q≠0):etaSig Q≠0:=by
 intro h0;have h3:=uV hiotaSig heta_etaSig h0;apply hQ
 calc Q=(1 : ℤ)•Q:=(one_zsmul Q).symm
   _=(3*3-8 : ℤ)•Q:=by norm_num
   _=(3 : ℤ)•((3 : ℤ)•Q)-(8 : ℤ)•Q:=by rw [sub_zsmul,mul_zsmul,sub_eq_add_neg]
   _=0:=by rw [h3,h8,smul_zero,sub_self]
theorem tP {G:Type*} [AddCommGroup G] {iotaSig:G →+ G} (hsq:iotaSig.comp iotaSig=(-5 : ℤ)•AddMonoidHom.id G) {Q:G} (h8:(8 : ℤ)•Q=0) (hQ:Q≠0):iotaSig Q≠0:=by
 intro h0
 have h5:(5 : ℤ)•Q=0:=by
   have h:=DFunLike.congr_fun hsq Q;simp only [comp_apply,zsmul_apply,id_apply] at h;rw [h0,map_zero,neg_zsmul] at h;exact neg_eq_zero.mp h.symm
 apply hQ
 calc Q=(1 : ℤ)•Q:=(one_zsmul Q).symm
   _=(2*8-3*5 : ℤ)•Q:=by norm_num
   _=(2 : ℤ)•((8 : ℤ)•Q)-(3 : ℤ)•((5 : ℤ)•Q):=by
       rw [sub_zsmul,mul_zsmul,mul_zsmul,sub_eq_add_neg]
   _=0:=by rw [h8,h5,smul_zero,smul_zero,sub_self]
theorem qaz {K:Type*} [Field K] [DecidableEq K] {s5 im v Y:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) {eta:(E s5 im).toAffine.Point →+ (Esig s5 im).toAffine.Point} {etaSig:(Esig s5 im).toAffine.Point →+ (E s5 im).toAffine.Point} {phi2:(E s5 im).toAffine.Point →+ (Esig s5 im).toAffine.Point} {iotaSig:(Esig s5 im).toAffine.Point →+ (Esig s5 im).toAffine.Point} (hiotaSig:iotaSig=phi2.comp etaSig-AddMonoidHom.id _) (heta_etaSig:eta.comp etaSig=(-2 : ℤ)•AddMonoidHom.id _+iotaSig) (hetaSig_ker : ∀ (y:K) (h:(Esig s5 im).toAffine.Nonsingular (etaSig_x₀ s5 im) y),etaSig (.some (etaSig_x₀ s5 im) y h)=0) (hetaSig_form : ∀ (v' y:K) (h:(Esig s5 im).toAffine.Nonsingular ((1-im)*v') y),(etaDen (-s5) (-im)).eval v'≠0 → ∃ h',etaSig (.some ((1-im)*v') y h) = .some ((1+im)*((etaNum (-s5) (-im)).eval v'/(etaDen (-s5) (-im)).eval v')) (y*uY s5 im v') h') (hQ:(Esig s5 im).toAffine.Nonsingular ((1-im)*v) Y) (h8:(8 : ℤ)•(Affine.Point.some ((1-im)*v) Y hQ)=0):(etaDen (-s5) (-im)).eval v≠0 ∧ ∃ h',etaSig (.some ((1-im)*v) Y hQ) = .some ((1+im)*((etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v)) (Y*uY s5 im v) h':=by
 have hden:(etaDen (-s5) (-im)).eval v≠0:=by
  intro h0
  have hdv2:(uk s5 im v)^2=0:=by
   rw [zm hs5 him v,h0,mul_zero]
  have hdv0:uk s5 im v=0:=sq_eq_zero_iff.mp hdv2
  have hx:(1-im)*v=etaSig_x₀ s5 im:=by
   have hdx:=zr s5 him h2 h3 v;rw [hdv0,mul_zero,zero_div] at hdx;exact sub_eq_zero.mp hdx
  have h1:etaSig (.some ((1-im)*v) Y hQ)=0:=by
   have hQ':(Esig s5 im).toAffine.Nonsingular (etaSig_x₀ s5 im) Y:=hx ▸ hQ
   have hpt:Affine.Point.some ((1-im)*v) Y hQ =
     Affine.Point.some (etaSig_x₀ s5 im) Y hQ':=by
    congr 1
   rw [hpt];exact hetaSig_ker Y hQ'
  exact tU hiotaSig heta_etaSig h8
   (Affine.Point.some_ne_zero hQ) h1
 exact ⟨hden,hetaSig_form v Y hQ hden⟩
theorem qaq {K:Type*} [Field K] [DecidableEq K] {s5 im v Y:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (h5:(5:K)≠0) {eta:(E s5 im).toAffine.Point →+ (Esig s5 im).toAffine.Point} {etaSig:(Esig s5 im).toAffine.Point →+ (E s5 im).toAffine.Point} {phi2:(E s5 im).toAffine.Point →+ (Esig s5 im).toAffine.Point} {iotaSig:(Esig s5 im).toAffine.Point →+ (Esig s5 im).toAffine.Point} (hiotaSig:iotaSig=phi2.comp etaSig-AddMonoidHom.id _) (hiotaSig_sq:iotaSig.comp iotaSig=(-5 : ℤ)•AddMonoidHom.id _) (heta_etaSig:eta.comp etaSig=(-2 : ℤ)•AddMonoidHom.id _+iotaSig) (hphi2_ptZero:phi2 (qaM (4*(1+im)) (2*im*(2-s5)) (E_B_ne_zero hs5 him h2))=0) (hphi2_form : ∀ (u' y:K) (h:(E s5 im).toAffine.Nonsingular ((1+im)*u') y),u'≠0 → ∃ h',phi2 (.some ((1+im)*u') y h) = .some ((1-im)*(-(u'^2+4*u'+(2-s5))/(2*u'))) (y*qap s5 im u') h') (hetaSig_ptZero:etaSig (qaM (4*(1-im)) (-2*im*(2+s5)) (Esig_B_ne_zero hs5 him h2))=qaM (4*(1+im)) (2*im*(2-s5)) (E_B_ne_zero hs5 him h2)) (hetaSig_ker : ∀ (y:K) (h:(Esig s5 im).toAffine.Nonsingular (etaSig_x₀ s5 im) y),etaSig (.some (etaSig_x₀ s5 im) y h)=0) (hetaSig_form : ∀ (v' y:K) (h:(Esig s5 im).toAffine.Nonsingular ((1-im)*v') y),(etaDen (-s5) (-im)).eval v'≠0 → ∃ h',etaSig (.some ((1-im)*v') y h) = .some ((1+im)*((etaNum (-s5) (-im)).eval v'/(etaDen (-s5) (-im)).eval v')) (y*uY s5 im v') h') (hQ:(Esig s5 im).toAffine.Nonsingular ((1-im)*v) Y) (h8:(8 : ℤ)•(Affine.Point.some ((1-im)*v) Y hQ)=0):(etaDen (-s5) (-im)).eval v≠0/\(iotaSigDen s5).eval v≠0 ∧ ∃ Y' hQ',iotaSig (.some ((1-im)*v) Y hQ) = .some ((1-im)*((iotaSigNum s5).eval v/(iotaSigDen s5).eval v)) Y' hQ':=by
 obtain ⟨hd,h1N,hetaSigQ⟩ :=
   qaz hs5 him h2 h3 hiotaSig heta_etaSig hetaSig_ker hetaSig_form hQ h8
 set Q:(Esig s5 im).toAffine.Point := .some ((1-im)*v) Y hQ
 have hP0E:(E s5 im).toAffine.Nonsingular 0 0 :=
   tg (E_B_ne_zero hs5 him h2)
 have hh:(Esig s5 im).toAffine.Nonsingular 0 0 :=
   tg (Esig_B_ne_zero hs5 him h2)
 let P0E:(E s5 im).toAffine.Point := .some 0 0 hP0E;let P0Es:(Esig s5 im).toAffine.Point := .some 0 0 hh;have ha:phi2 P0E=0:=hphi2_ptZero;have h6:etaSig P0Es=P0E:=hetaSig_ptZero;have hb : -P0Es=P0Es:=qcq (Esig_B_ne_zero hs5 him h2);have hg:(2 : ℤ)•P0Es=0:=qbB (Esig_B_ne_zero hs5 him h2)
 by_cases hv0:v=0
 · subst hv0
   have hY0:Y=0:=by
     have heq:=(curveAB_nonsingular_iff h2 (Esig_B_ne_zero hs5 him h2)
       (Esig_disc_ne_zero hs5 him h2)).mp hQ
     simp only [mul_zero,zero_pow two_ne_zero,zero_pow (by decide:3≠0),add_zero] at heq
     exact sq_eq_zero_iff.mp heq
   have hQpt:Q=P0Es:=by
     dsimp only [Q,P0Es];rw [Affine.Point.some.injEq]
     exact ⟨by ring,hY0⟩
   have hc:(iotaSigDen s5).eval 0≠0:=by
     intro h0
     simp only [iotaSigDen,eval_add,eval_mul,eval_pow,eval_C,eval_X,zero_pow (by decide:4≠0),zero_pow (by decide:3≠0),zero_pow two_ne_zero,mul_zero,zero_add] at h0
     have h1:(9+4*s5)*(9-4*s5)=1:=by linear_combination -16*hs5
     rw [h0,zero_mul] at h1;exact zero_ne_one h1
   have h9:(iotaSigNum s5).eval 0=0:=by
     simp [iotaSigNum]
   have hiotaQ:iotaSig Q=P0Es:=by
     rw [hiotaSig];change phi2 (etaSig Q)-Q=P0Es;rw [hQpt,h6,ha,zero_sub,hb]
   refine ⟨hd,hc,0,?_,?_⟩
   · rw [h9,zero_div,mul_zero];exact hh
   · rw [hiotaQ];dsimp only [P0Es];rw [Affine.Point.some.injEq]
     exact ⟨by rw [h9,zero_div,mul_zero],rfl⟩
 ·
   set u1:K:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v
   have hn:(etaNum (-s5) (-im)).eval v≠0:=by
     intro hn0
     have hu10:u1=0:=by simp [u1,hn0]
     have hY1_0:Y*uY s5 im v=0:=by
       have heq:=(curveAB_nonsingular_iff h2 (E_B_ne_zero hs5 him h2)
         (E_disc_ne_zero hs5 him h2)).mp h1N
       rw [hu10] at heq
       simp only [mul_zero,zero_pow two_ne_zero,zero_pow (by decide:3≠0),add_zero] at heq
       exact sq_eq_zero_iff.mp heq
     have h4:etaSig Q=P0E:=by
       rw [hetaSigQ];dsimp only [P0E];rw [Affine.Point.some.injEq]
       refine ⟨?_,hY1_0⟩
       change (1+im)*u1=0;rw [hu10,mul_zero]
     have hiotaQ:iotaSig Q = -Q:=by
       rw [hiotaSig];change phi2 (etaSig Q)-Q = -Q;rw [h4,ha,zero_sub]
     have h6Q:(6 : ℤ)•Q=0:=by
       have hsq:=DFunLike.congr_fun hiotaSig_sq Q;simp only [comp_apply,zsmul_apply,id_apply,hiotaQ,map_neg,neg_neg] at hsq
       calc (6 : ℤ)•Q=Q-(-5 : ℤ)•Q:=by
             rw [neg_zsmul,sub_neg_eq_add,show (6 : ℤ)=1+5 by norm_num,add_zsmul,one_zsmul]
         _=0:=sub_eq_zero.mpr hsq
     have h2Q:(2 : ℤ)•Q=0:=by
       calc (2 : ℤ)•Q=(8 : ℤ)•Q-(6 : ℤ)•Q:=by
             rw [sub_eq_add_neg,← sub_zsmul]; norm_num
         _=0:=by rw [h8,h6Q,sub_self]
     let R:(Esig s5 im).toAffine.Point:=Q-P0Es
     have h2R:(2 : ℤ)•R=0:=by
       dsimp only [R];rw [smul_sub,h2Q,hg,sub_self]
     have he:etaSig R=0:=by
       dsimp only [R];rw [map_sub,h4,h6,sub_self]
     have h3R:(3 : ℤ)•R=0 :=
       uV hiotaSig heta_etaSig he
     have hR0:R=0:=by
       calc R=(1 : ℤ)•R:=(one_zsmul R).symm
         _=(3 : ℤ)•R-(2 : ℤ)•R:=by rw [sub_eq_add_neg,← sub_zsmul]; norm_num
         _=0:=by rw [h3R,h2R,sub_self]
     have hQeq:Q=P0Es:=sub_eq_zero.mp hR0;have hX0:(1-im)*v=0:=(Affine.Point.some.inj hQeq).1;exact hv0 ((mul_eq_zero.mp hX0).resolve_left (tm him h2))
   have hj:u1≠0:=div_ne_zero hn hd;obtain ⟨h2N,hphi2_eq⟩:=hphi2_form u1 (Y*uY s5 im v) h1N hj;set v2:K := -(u1^2+4*u1+(2-s5))/(2*u1)
   have hi:v2≠v:=by
     intro hv2_eq;have hXeq:(1-im)*v2=(1-im)*v:=congr_arg ((1-im) * ·) hv2_eq;have hor:=(Affine.Point.X_eq_iff (h₁:=h2N) (h₂:=hQ)).mp hXeq
     have hf:phi2 (etaSig Q) =
         .some ((1-im)*v2) (Y*uY s5 im v*qap s5 im u1) h2N:=by
       rw [hetaSigQ,hphi2_eq]
     rcases hor with hpos | hneg
     ·
       have hi0:iotaSig Q=0:=by
         rw [hiotaSig];change phi2 (etaSig Q)-Q=0;rw [hf,hpos];exact sub_self Q
       exact tP hiotaSig_sq h8
         (Affine.Point.some_ne_zero hQ) hi0
     ·
       have hi2:iotaSig Q=(-2 : ℤ)•Q:=by
         rw [hiotaSig];change phi2 (etaSig Q)-Q=(-2 : ℤ)•Q;rw [hf,hneg];change -Q-Q=(-2 : ℤ)•Q;rw [neg_zsmul,two_zsmul];abel
       have h9Q:(9 : ℤ)•Q=0:=by
         have hsq:=DFunLike.congr_fun hiotaSig_sq Q;simp only [comp_apply,zsmul_apply,id_apply,hi2,map_zsmul,smul_smul] at hsq
         have h4eq:(4 : ℤ)•Q=(-5 : ℤ)•Q:=by
           simpa [show (-2 : ℤ)*(-2)=4 by norm_num] using hsq
         calc (9 : ℤ)•Q=(4 : ℤ)•Q-(-5 : ℤ)•Q:=by
               rw [sub_eq_add_neg,← sub_zsmul]; norm_num
           _=0:=sub_eq_zero.mpr h4eq
       have hQ0:Q=0:=by
         calc Q=(1 : ℤ)•Q:=(one_zsmul Q).symm
           _=(9 : ℤ)•Q-(8 : ℤ)•Q:=by rw [sub_eq_add_neg,← sub_zsmul]; norm_num
           _=0:=by rw [h9Q,h8,sub_self]
       exact Affine.Point.some_ne_zero hQ hQ0
   obtain ⟨hiotaDen_ne,Y',hQ',hsub_eq⟩ :=
     qaW hs5 him h2 h3 h5 hQ hd hn hi h2N
   refine ⟨hd,hiotaDen_ne,Y',hQ',?_⟩
   rw [hiotaSig];simp only [AddMonoidHom.sub_apply,comp_apply,id_apply];rw [hetaSigQ,hphi2_eq];exact hsub_eq
end Z4AndIotaSig
end
end CE
namespace RE
open AddMonoidHom (comp_apply id_apply zsmul_apply)
open Polynomial WeierstrassCurve
def curveAB (K:Type*) [CommRing K] (A B:K):WeierstrassCurve K where
 a₁:=0
 a₂:=A
 a₃:=0
 a₄:=B
 a₆:=0
abbrev Pt (K:Type*) [CommRing K] (A B:K):=(curveAB K A B).toAffine.Point
abbrev RF:=RatFunc
abbrev IF:=IntermediateField
section CurveBasics
variable {K:Type*} [Field K]
lemma curveAB_Δ (A B:K):(curveAB K A B).Δ = 16*B^2*(A^2-4*B):=by
 simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,curveAB];ring
lemma curveAB_Δ_ne_zero {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):(curveAB K A B).Δ ≠ 0:=by
 rw [curveAB_Δ]
 have h16:(16:K)≠0:=by
  have:(16:K)=2^4:=by norm_num
  rw [this];exact pow_ne_zero 4 h2
 exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hB)) hD
lemma curveAB_equation_iff (A B x y:K):(curveAB K A B).toAffine.Equation x y<->y^2=x^3+A*x^2+B*x:=by
 rw [Affine.equation_iff];simp only [curveAB,zero_mul,add_zero]
lemma curveAB_nonsingular_iff {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (x y:K):(curveAB K A B).toAffine.Nonsingular x y<->y^2=x^3+A*x^2+B*x:=by
 rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero (curveAB_Δ_ne_zero h2 hB hD),curveAB_equation_iff]
lemma curveAB_negY (A B x y:K):(curveAB K A B).toAffine.negY x y = -y:=by
 simp [Affine.negY,curveAB]
lemma uA {A B:K} (hB:B≠0):(curveAB K A B).toAffine.Nonsingular 0 0:=by
 rw [Affine.nonsingular_zero];exact ⟨rfl,Or.inr hB⟩
def pt00 (A B:K) (hB:B≠0):(Pt K A B) :=
 .some 0 0 (uA hB)
lemma qbp [DecidableEq K] (A B:K) (hB:B≠0):(2 : ℤ)•pt00 A B hB=0:=by
 rw [two_zsmul]
 exact Affine.Point.add_self_of_Y_eq (by simp [curveAB])
lemma uc {A B:K} {P:(Pt K A B)} {x₁ y₁ x₂ y₂:K} (h1:(curveAB K A B).toAffine.Nonsingular x₁ y₁) (hP:P = .some x₁ y₁ h1) (hx:x₁=x₂) (hy:y₁=y₂) : ∃ h2:(curveAB K A B).toAffine.Nonsingular x₂ y₂,P = .some x₂ y₂ h2:=by
 subst hx;subst hy;exact ⟨h1,hP⟩
lemma qae (A B:K):(Polynomial.X^3+Polynomial.C A*Polynomial.X^2+Polynomial.C B*Polynomial.X:Polynomial K).natDegree=3:=by
 have hlt:(Polynomial.C A*Polynomial.X^2+Polynomial.C B*Polynomial.X:Polynomial K).natDegree <
     (Polynomial.X^3:Polynomial K).natDegree:=by
   rw [Polynomial.natDegree_X_pow]
   refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
   · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le A _) (by simp)
   · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le B _) (by simp)
 rw [add_assoc,Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,Polynomial.natDegree_X_pow]
lemma tF (A B:K):(Polynomial.X^3+Polynomial.C A*Polynomial.X^2+Polynomial.C B*Polynomial.X:Polynomial K)≠0:=by
 intro h0;have hdeg:=qae A B;rw [h0,Polynomial.natDegree_zero] at hdeg;omega
lemma ul [IsAlgClosed K] {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (x:K) : ∃ y:K,(curveAB K A B).toAffine.Nonsingular x y:=by
 obtain ⟨y,hy⟩:=IsAlgClosed.exists_eq_mul_self (x^3+A*x^2+B*x)
 refine ⟨y,(curveAB_nonsingular_iff h2 hB hD x y).mpr ?_⟩
 rw [sq,← hy]
lemma qb6 [IsAlgClosed K] {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):Infinite (Pt K A B):=by
 let f:K->(Pt K A B):=fun x =>
  let hy:=ul h2 hB hD x
  .some x hy.choose hy.choose_spec
 have hf:Function.Injective f:=by
  intro x₁ x₂ h;dsimp [f] at h;exact (Affine.Point.some.inj h).1
 exact Infinite.of_injective f hf
lemma ug (P:Polynomial K) (hP:P≠0):{x:K | P.eval x=0}.Finite:=by
 classical
 have hsub:{x:K | P.eval x=0} ⊆ (P.roots.toFinset:Set K):=by
  intro x hx;simp only [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hP];exact hx
 exact (P.roots.toFinset.finite_toSet).subset hsub
lemma ut [Infinite K] (P:Polynomial K) (S:Set K) (hS:S.Finite) (hP : ∀ x,x ∉ S->P.eval x=0):P=0:=by
 by_contra hne
 have hfin:(S ∪ {x:K | P.eval x=0}).Finite:=hS.union (ug P hne);obtain ⟨x,hx⟩:=hfin.exists_notMem;have hxS:x ∉ S:=fun h=>hx (Or.inl h);exact hx (Or.inr (hP x hxS))
lemma tG (A B:K) (S:Set K) (hS:S.Finite):{P:(Pt K A B) | P=0 ∨ ∃ x y h,P = .some x y h/\x ∈ S}.Finite:=by
 have h0:({(0:(Pt K A B))}:Set _).Finite:=Set.finite_singleton 0
 have h1:(⋃ x ∈ S,{P:(Pt K A B) |
     ∃ y h,P = .some x y h}).Finite:=by
   refine hS.biUnion fun x _ => ?_
   by_cases hne : ∃ P:(Pt K A B),∃ y h,P = .some x y h
   · obtain ⟨P₀,y₀,h₀,rfl⟩:=hne
     have hsub:{P:(Pt K A B) | ∃ y h,P = .some x y h} ⊆
         ({.some x y₀ h₀,-(.some x y₀ h₀)}:Set _):=by
       rintro P ⟨y,h,rfl⟩;exact Affine.Point.X_eq_iff.mp rfl
     exact (Set.toFinite _).subset hsub
   · have hemp:{P:(Pt K A B) | ∃ y h,P = .some x y h} = ∅ := by
       ext P
       simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false];intro hP;exact hne ⟨P,hP⟩
     rw [hemp];exact Set.finite_empty
 refine (h0.union h1).subset ?_
 rintro P (rfl | ⟨x,y,h,rfl,hx⟩)
 · exact Or.inl rfl
 · exact Or.inr (Set.mem_biUnion hx ⟨y,h,rfl⟩)
lemma qaU {G:Type*} [AddCommGroup G] [Infinite G] (H₁ H₂:AddSubgroup G) (S:Set G) (hS:S.Finite) (h : ∀ x,x ∉ S->x ∈ H₁\/x ∈ H₂):(∀ x,x ∈ H₁)\/(∀ x,x ∈ H₂):=by
 by_contra hnot
 push Not at hnot
 obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=hnot
 suffices hinf:({x:G | x ∉ H₁/\x ∉ H₂}).Infinite by
   have hsub:{x:G | x ∉ H₁/\x ∉ H₂} ⊆ S:=by
     intro x hx
     by_contra hxS
     rcases h x hxS with h1 | h2
     · exact hx.1 h1
     · exact hx.2 h2
   exact hinf (hS.subset hsub)
 by_cases h1f:(H₁:Set G).Finite
 · by_cases h2f:(H₂:Set G).Finite
   · have hu:((H₁:Set G) ∪ (H₂:Set G)).Finite:=h1f.union h2f;have hcomp:(((H₁:Set G) ∪ (H₂:Set G))ᶜ).Infinite:=hu.infinite_compl
     refine hcomp.mono ?_
     intro x hx;simp only [Set.mem_compl_iff,Set.mem_union,SetLike.mem_coe,not_or] at hx;exact hx
   · have h2i:(H₂:Set G).Infinite:=h2f
     have hcos:((fun y=>b+y) '' (H₂:Set G)).Infinite :=
       h2i.image (fun x _ y _ hxy=>add_left_cancel hxy)
     refine (hcos.sdiff h1f).mono ?_
     rintro x ⟨⟨y,hy,rfl⟩,hx1⟩
     refine ⟨hx1,fun h2=>hb ?_⟩
     have:b=(b+y)-y:=by abel
     rw [this];exact H₂.sub_mem h2 hy
 · have h1i:(H₁:Set G).Infinite:=h1f
   by_cases h2f:(H₂:Set G).Finite
   · have hcos:((fun y=>a+y) '' (H₁:Set G)).Infinite :=
       h1i.image (fun x _ y _ hxy=>add_left_cancel hxy)
     refine (hcos.sdiff h2f).mono ?_
     rintro x ⟨⟨y,hy,rfl⟩,hx2⟩
     refine ⟨fun h1=>ha ?_,hx2⟩
     have:a=(a+y)-y:=by abel
     rw [this];exact H₁.sub_mem h1 hy
   · have h2i:(H₂:Set G).Infinite:=h2f
     by_cases hsub21 : ∀ y ∈ H₂,y ∈ H₁
     · have hcos:((fun y=>a+y) '' (H₁:Set G)).Infinite :=
         h1i.image (fun x _ y _ hxy=>add_left_cancel hxy)
       refine hcos.mono ?_
       rintro x ⟨y,hy,rfl⟩
       have h3:a+y ∉ H₁:=fun h1=>ha (by
         have:a=(a+y)-y:=by abel
         rw [this]
         exact H₁.sub_mem h1 hy)
       exact ⟨h3,fun h2=>h3 (hsub21 _ h2)⟩
     · by_cases hsub12 : ∀ y ∈ H₁,y ∈ H₂
       · have hcos:((fun y=>b+y) '' (H₂:Set G)).Infinite :=
           h2i.image (fun x _ y _ hxy=>add_left_cancel hxy)
         refine hcos.mono ?_
         rintro x ⟨y,hy,rfl⟩
         have h0:b+y ∉ H₂:=fun h2=>hb (by
           have:b=(b+y)-y:=by abel
           rw [this]
           exact H₂.sub_mem h2 hy)
         exact ⟨fun h1=>h0 (hsub12 _ h1),h0⟩
       · push Not at hsub21 hsub12
         obtain ⟨v,hv2,hv1⟩:=hsub21;obtain ⟨u,hu1,hu2⟩:=hsub12
         have h4:(H₂:Set G)=((H₂:Set G) ∩ (H₁:Set G)) ∪ ((H₂:Set G) \ (H₁:Set G)):=by
           ext x
           simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
           tauto
         rw [h4,Set.infinite_union] at h2i
         rcases h2i with hcap | hdiff
         · have hcos:((fun y=>u+v+y) '' ((H₂:Set G) ∩ (H₁:Set G))).Infinite :=
             hcap.image (fun x _ y _ hxy=>add_left_cancel hxy)
           refine hcos.mono ?_
           rintro x ⟨y,⟨hy2,hy1⟩,rfl⟩
           refine ⟨fun h1=>hv1 ?_,fun h2=>hu2 ?_⟩
           · have:v=(u+v+y)-u-y:=by abel
             rw [this];exact H₁.sub_mem (H₁.sub_mem h1 hu1) hy1
           · have:u=(u+v+y)-v-y:=by abel
             rw [this];exact H₂.sub_mem (H₂.sub_mem h2 hv2) hy2
         · have hcos:((fun y=>u+y) '' ((H₂:Set G) \ (H₁:Set G))).Infinite :=
             hdiff.image (fun x _ y _ hxy=>add_left_cancel hxy)
           refine hcos.mono ?_
           rintro x ⟨y,⟨hy2,hy1⟩,rfl⟩
           refine ⟨fun h1=>hy1 ?_,fun h2=>hu2 ?_⟩
           · have:y=(u+y)-u:=by abel
             rw [this];exact H₁.sub_mem h1 hu1
           · have:u=(u+y)-y:=by abel
             rw [this];exact H₂.sub_mem h2 hy2
lemma qab [DecidableEq K] [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (S:Set (Pt K A₁ B₁)) (hS:S.Finite) (h : ∀ P,P ∉ S->(f P).xRep=(g P).xRep):f=g\/f = -g:=by
 have:Infinite (Pt K A₁ B₁):=qb6 h2 hB₁ hD₁
 have hmem : ∀ P,P ∉ S->P ∈ (f-g).ker\/P ∈ (f+g).ker:=by
   intro P hP
   rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (h P hP) with h1 | h2'
   · left;change f P-g P=0;exact sub_eq_zero.mpr h1
   · right;change f P+g P=0;rw [h2',neg_add_cancel]
 rcases qaU (f-g).ker (f+g).ker S hS hmem with h1 | h2'
 · left
   ext P
   exact sub_eq_zero.mp (h1 P)
 · right
   ext P
   exact eq_neg_of_add_eq_zero_left (h2' P)
end CurveBasics
section RatFuncHelpers
variable {K:Type*} [Field K]
noncomputable def ua (x:K) (r:RF K):K :=
 r.num.eval x/r.denom.eval x
lemma uz (x:K) (r:RF K):ua x r=RatFunc.eval (RingHom.id K) x r :=
 rfl
lemma uq {r:RF K} {p q:Polynomial K} (x:K) (hr:r=algebraMap K[X] (RF K) p/algebraMap K[X] (RF K) q) (hq:q.eval x≠0):r.denom.eval x≠0/\ua x r=p.eval x/q.eval x:=by
 have hq0:q≠0:=fun h=>hq (by simp [h])
 have hdvd:r.denom ∣ q:=by
  rw [hr];exact RatFunc.denom_div_dvd p q
 have h1:r.denom.eval x≠0:=by
  intro h0;obtain ⟨c,hc⟩:=hdvd;apply hq;rw [hc,eval_mul,h0,zero_mul]
 refine ⟨h1,?_⟩
 have hmul:r.num*q=p*r.denom:=(RatFunc.num_mul_eq_mul_denom_iff hq0).mpr hr
 have hev:r.num.eval x*q.eval x=p.eval x*r.denom.eval x:=by
  simpa only [eval_mul] using congr_arg (Polynomial.eval x) hmul
 rw [ua,div_eq_div_iff h1 hq];exact hev
lemma qcz (x c:K):ua x (RatFunc.C c)=c:=by
 simp [ua]
lemma qbS {r₁ r₂:RF K} {x:K} (h1:r₁.denom.eval x≠0) (h2:r₂.denom.eval x≠0):(r₁+r₂).denom.eval x≠0/\ua x (r₁+r₂)=ua x r₁+ua x r₂:=by
 have hdvd:=RatFunc.denom_add_dvd r₁ r₂
 have hd:(r₁+r₂).denom.eval x≠0:=by
  intro h0;obtain ⟨c,hc⟩:=hdvd
  have hmul:(r₁.denom*r₂.denom).eval x=0:=by rw [hc,eval_mul,h0,zero_mul]
  rw [eval_mul] at hmul;exact mul_ne_zero h1 h2 hmul
 refine ⟨hd,?_⟩
 rw [uz,uz,uz];exact RatFunc.eval_add (RingHom.id K) x h1 h2
lemma tY {r₁ r₂:RF K} {x:K} (h1:r₁.denom.eval x≠0) (h2:r₂.denom.eval x≠0):(r₁*r₂).denom.eval x≠0/\ua x (r₁*r₂)=ua x r₁*ua x r₂:=by
 have hdvd:=RatFunc.denom_mul_dvd r₁ r₂
 have hd:(r₁*r₂).denom.eval x≠0:=by
  intro h0;obtain ⟨c,hc⟩:=hdvd
  have hmul:(r₁.denom*r₂.denom).eval x=0:=by rw [hc,eval_mul,h0,zero_mul]
  rw [eval_mul] at hmul;exact mul_ne_zero h1 h2 hmul
 refine ⟨hd,?_⟩
 rw [uz,uz,uz];exact RatFunc.eval_mul (RingHom.id K) x h1 h2
lemma qbR {r:RF K} {x:K} (h1:r.denom.eval x≠0):(-r).denom.eval x≠0/\ua x (-r) = -ua x r:=by
 have heq : -r=algebraMap K[X] (RF K) (-r.num)/algebraMap K[X] (RF K) r.denom:=by
  rw [map_neg,neg_div,RatFunc.num_div_denom]
 obtain ⟨hd,hv⟩:=uq x heq h1
 refine ⟨hd,?_⟩
 rw [hv,eval_neg,neg_div,ua]
lemma tX {r₁ r₂:RF K} {x:K} (h1:r₁.denom.eval x≠0) (h2:r₂.denom.eval x≠0):(r₁-r₂).denom.eval x≠0/\ua x (r₁-r₂)=ua x r₁-ua x r₂:=by
 rw [sub_eq_add_neg];obtain ⟨hn,hnv⟩:=qbR h2;obtain ⟨ha,hav⟩:=qbS h1 hn
 exact ⟨ha,by rw [hav,hnv,sub_eq_add_neg]⟩
lemma qco {r:RF K} {x:K} (hnum:r.num.eval x≠0):r⁻¹.denom.eval x≠0/\ua x r⁻¹ = (ua x r)⁻¹ := by
 have heq:r⁻¹ = algebraMap K[X] (RF K) r.denom/algebraMap K[X] (RF K) r.num:=by
  conv_lhs=>rw [← RatFunc.num_div_denom r]
  rw [inv_div]
 obtain ⟨hd,hv⟩:=uq x heq hnum
 refine ⟨hd,?_⟩
 rw [hv,ua,inv_div]
lemma qcp {r₁ r₂:RF K} {x:K} (h1:r₁.denom.eval x≠0) (h2n:r₂.num.eval x≠0):(r₁/r₂).denom.eval x≠0/\ua x (r₁/r₂)=ua x r₁/ua x r₂:=by
 rw [div_eq_mul_inv];obtain ⟨hi,hiv⟩:=qco h2n;obtain ⟨hm,hmv⟩:=tY h1 hi
 exact ⟨hm,by rw [hmv,hiv,div_eq_mul_inv]⟩
lemma qcn {r:RF K} {x:K} (n : ℕ) (h1:r.denom.eval x≠0):(r^n).denom.eval x≠0/\ua x (r^n)=(ua x r)^n:=by
 induction n with
 | zero =>
   simp [ua]
 | succ k ih =>
   rw [pow_succ,pow_succ];obtain ⟨hm,hmv⟩:=tY ih.1 h1
   exact ⟨hm,by rw [hmv,ih.2]⟩
lemma qaD (p:Polynomial K) (x:K):(algebraMap K[X] (RF K) p).denom.eval x≠0/\ua x (algebraMap K[X] (RF K) p)=p.eval x:=by
 simp [ua]
noncomputable def uu (p₁ p₂ q₂:Polynomial K) (d : ℕ):Polynomial K :=
 ∑ i ∈ Finset.range (d+1),Polynomial.C (p₁.coeff i)*p₂^i*q₂^(d-i)
lemma um (p₁ p₂ q₂:Polynomial K) {d : ℕ} (hd:p₁.natDegree<=d) {x:K} (hq:q₂.eval x≠0):(uu p₁ p₂ q₂ d).eval x=(q₂.eval x)^d*p₁.eval (p₂.eval x/q₂.eval x):=by
 rw [uu,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
 refine Finset.sum_congr rfl fun i hi => ?_
 have hid:i<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi);simp only [eval_mul,eval_C,eval_pow];rw [div_pow]
 have h0:q₂.eval x^d=q₂.eval x^(d-i)*q₂.eval x^i:=by
  rw [← pow_add,Nat.sub_add_cancel hid]
 rw [h0];have hqi:q₂.eval x^i≠0:=pow_ne_zero i hq;field_simp [hqi]
lemma ui (p₁ p₂ q₂:Polynomial K) (d : ℕ) (hd:p₁.natDegree<=d) (hq:q₂≠0):algebraMap K[X] (RF K) (uu p₁ p₂ q₂ d)=(algebraMap K[X] (RF K) q₂)^d*Polynomial.aeval (algebraMap K[X] (RF K) p₂/algebraMap K[X] (RF K) q₂) p₁:=by
 have hq':algebraMap K[X] (RF K) q₂≠0:=RatFunc.algebraMap_ne_zero hq;rw [uu,map_sum,Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
 refine Finset.sum_congr rfl fun i hi => ?_
 have hid:i<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi);simp only [map_mul,map_pow,RatFunc.algebraMap_C,Algebra.smul_def,RatFunc.algebraMap_eq_C];rw [div_pow]
 have h0:(algebraMap K[X] (RF K) q₂)^d =
   (algebraMap K[X] (RF K) q₂)^(d-i)*(algebraMap K[X] (RF K) q₂)^i:=by
  rw [← pow_add,Nat.sub_add_cancel hid]
 rw [h0];have hqi:(algebraMap K[X] (RF K) q₂)^i≠0:=pow_ne_zero i hq';field_simp [hqi]
lemma tL {p q:Polynomial K} (h:Associated p q):p.natDegree=q.natDegree:=by
 obtain ⟨u,rfl⟩:=h;obtain ⟨c,hc,huc⟩:=Polynomial.isUnit_iff.mp u.isUnit;have hu:(u:Polynomial K)=Polynomial.C c:=huc.symm;rw [hu,Polynomial.natDegree_mul_C hc.ne_zero]
lemma tb {r:RF K} {p q:Polynomial K} (hq:q≠0) (hcop:IsCoprime p q) (hr:r=algebraMap K[X] (RF K) p/algebraMap K[X] (RF K) q):r.num.natDegree=p.natDegree/\r.denom.natDegree=q.natDegree:=by
 have hmul:r.num*q=p*r.denom:=(RatFunc.num_mul_eq_mul_denom_iff hq).mpr hr;have h0:IsCoprime r.num r.denom:=RatFunc.isCoprime_num_denom r
 have hdvd1:r.num ∣ p:=by
  have:r.num ∣ p*r.denom:=⟨q,hmul.symm⟩;exact h0.dvd_of_dvd_mul_right this
 have hdvd2:p ∣ r.num:=by
  have:p ∣ r.num*q:=⟨r.denom,hmul⟩;exact hcop.dvd_of_dvd_mul_right this
 have hdvd3:r.denom ∣ q:=by
  have:r.denom ∣ r.num*q:=⟨p,by rw [mul_comm r.denom,← hmul,mul_comm]⟩
  exact h0.symm.dvd_of_dvd_mul_left this
 have hdvd4:q ∣ r.denom:=by
  have:q ∣ p*r.denom:=⟨r.num,by rw [mul_comm q,hmul,mul_comm]⟩
  exact hcop.symm.dvd_of_dvd_mul_left this
 exact ⟨tL (associated_of_dvd_dvd hdvd1 hdvd2),tL (associated_of_dvd_dvd hdvd3 hdvd4)⟩
end RatFuncHelpers
section IsRatHomDef
variable {K:Type*} [Field K] [DecidableEq K]
def ub (A₁ B₁ A₂ B₂:K) (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)):Prop :=
 f=0 ∨ ∃ (p q u v:Polynomial K),q≠0/\v≠0 ∧
  ∀ (X Y:K) (h:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),q.eval X≠0->v.eval X≠0 →
   ∃ h':(curveAB K A₂ B₂).toAffine.Nonsingular
    (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)),f (.some X Y h) = .some (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)) h'
abbrev ta (A B:K) (f:(Pt K A B) →+ (Pt K A B)):Prop :=
 ub A B A B f
lemma uW {A₁ B₁ A₂ B₂:K} {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (R S:RF K) (BadX:Set K) (hBad:BadX.Finite) (hf : ∀ (X Y:K) (h:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),X ∉ BadX->R.denom.eval X≠0->S.denom.eval X≠0 → ∃ h':(curveAB K A₂ B₂).toAffine.Nonsingular (ua X R) (Y*ua X S),f (.some X Y h) = .some (ua X R) (Y*ua X S) h'):ub A₁ B₁ A₂ B₂ f:=by
 right;let D:Polynomial K := ∏ a ∈ hBad.toFinset,(Polynomial.X-Polynomial.C a)
 have h0:D≠0:=by
   rw [Finset.prod_ne_zero_iff];intro a _;exact Polynomial.X_sub_C_ne_zero a
 refine ⟨R.num*D,R.denom*D,S.num*D,S.denom*D,mul_ne_zero R.denom_ne_zero h0,mul_ne_zero S.denom_ne_zero h0,?_⟩
 intro X Y h hq hv;rw [eval_mul] at hq hv;have hRd:R.denom.eval X≠0:=left_ne_zero_of_mul hq;have hSd:S.denom.eval X≠0:=left_ne_zero_of_mul hv;have hDX:D.eval X≠0:=right_ne_zero_of_mul hq
 have hX:X ∉ BadX:=by
   intro hmem;apply hDX;dsimp [D];rw [eval_prod]
   exact Finset.prod_eq_zero (hBad.mem_toFinset.mpr hmem) (by simp)
 obtain ⟨h',hEq⟩:=hf X Y h hX hRd hSd
 have hpx:(R.num*D).eval X/(R.denom*D).eval X=ua X R:=by
   rw [eval_mul,eval_mul,mul_div_mul_right _ _ hDX,ua]
 have hux:(S.num*D).eval X/(S.denom*D).eval X=ua X S:=by
   rw [eval_mul,eval_mul,mul_div_mul_right _ _ hDX,ua]
 exact uc h' hEq hpx.symm (congr_arg (Y * ·) hux.symm)
open Classical in
noncomputable def ratX {A₁ B₁ A₂ B₂:K} (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)):RF K :=
 if h:f≠0/\ub A₁ B₁ A₂ B₂ f then
  let hex : ∃ (p q u v:Polynomial K),q≠0/\v≠0 ∧
    ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),q.eval X≠0->v.eval X≠0 →
     ∃ h':(curveAB K A₂ B₂).toAffine.Nonsingular
      (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)),f (.some X Y hN) = .some (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)) h' :=
   h.2.resolve_left h.1
  algebraMap K[X] (RF K) hex.choose/algebraMap K[X] (RF K) hex.choose_spec.choose
 else 0
open Classical in
noncomputable def ratY {A₁ B₁ A₂ B₂:K} (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)):RF K :=
 if h:f≠0/\ub A₁ B₁ A₂ B₂ f then
  let hex : ∃ (p q u v:Polynomial K),q≠0/\v≠0 ∧
    ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),q.eval X≠0->v.eval X≠0 →
     ∃ h':(curveAB K A₂ B₂).toAffine.Nonsingular
      (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)),f (.some X Y hN) = .some (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)) h' :=
   h.2.resolve_left h.1
  let hq:=hex.choose_spec;let hu:=hq.choose_spec
  algebraMap K[X] (RF K) hu.choose/algebraMap K[X] (RF K) hu.choose_spec.choose
 else 0
open Classical in
noncomputable def deg {A₁ B₁ A₂ B₂:K} (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) : ℕ :=
 if f=0 then 0 else max (ratX f).num.natDegree (ratX f).denom.natDegree
lemma tS (A₁ B₁ A₂ B₂:K):deg (0:(Pt K A₁ B₁) →+ (Pt K A₂ B₂))=0:=by
 simp [deg]
lemma qbC [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} {p₁ q₁ u₁ v₁ p₂ q₂ u₂ v₂:Polynomial K} (hq₁:q₁≠0) (hv₁:v₁≠0) (hq₂:q₂≠0) (hv₂:v₂≠0) (h1 : ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),q₁.eval X≠0->v₁.eval X≠0 → ∃ h',f (.some X Y hN) = .some (p₁.eval X/q₁.eval X) (Y*(u₁.eval X/v₁.eval X)) h') (h2f : ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),q₂.eval X≠0->v₂.eval X≠0 → ∃ h',f (.some X Y hN) = .some (p₂.eval X/q₂.eval X) (Y*(u₂.eval X/v₂.eval X)) h'):algebraMap K[X] (RF K) p₁/algebraMap K[X] (RF K) q₁=algebraMap K[X] (RF K) p₂/algebraMap K[X] (RF K) q₂/\algebraMap K[X] (RF K) u₁/algebraMap K[X] (RF K) v₁=algebraMap K[X] (RF K) u₂/algebraMap K[X] (RF K) v₂:=by
 have hbad:({x:K | q₁.eval x=0} ∪ {x:K | v₁.eval x=0} ∪
     {x:K | q₂.eval x=0} ∪ {x:K | v₂.eval x=0}).Finite :=
   (((ug q₁ hq₁).union (ug v₁ hv₁)).union (ug q₂ hq₂)).union (ug v₂ hv₂)
 have hXeq:p₁*q₂-p₂*q₁=0:=by
   refine ut (p₁*q₂-p₂*q₁) _ hbad fun X hX => ?_
   simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨⟨hq1X,hv1X⟩,hq2X⟩,hv2X⟩:=hX;obtain ⟨Y,hN⟩:=ul h2 hB₁ hD₁ X;obtain ⟨_,e1⟩:=h1 X Y hN hq1X hv1X;obtain ⟨_,e2⟩:=h2f X Y hN hq2X hv2X;have he:=e1.symm.trans e2
   have hdiv:p₁.eval X/q₁.eval X=p₂.eval X/q₂.eval X :=
     (Affine.Point.some.inj he).1
   rw [div_eq_div_iff hq1X hq2X] at hdiv;simp [hdiv]
 have hbad2:=hbad.union (ug _ (tF A₁ B₁))
 have hYeq:u₁*v₂-u₂*v₁=0:=by
   refine ut (u₁*v₂-u₂*v₁) _ hbad2 fun X hX => ?_
   simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨⟨⟨hq1X,hv1X⟩,hq2X⟩,hv2X⟩,hFX⟩:=hX;obtain ⟨Y,hN⟩:=ul h2 hB₁ hD₁ X
   have hY2:Y^2=X^3+A₁*X^2+B₁*X :=
     (curveAB_nonsingular_iff h2 hB₁ hD₁ X Y).mp hN
   have hYne:Y≠0:=by
     intro hY0;apply hFX;rw [hY0,zero_pow two_ne_zero] at hY2;simp [← hY2]
   obtain ⟨_,e1⟩:=h1 X Y hN hq1X hv1X;obtain ⟨_,e2⟩:=h2f X Y hN hq2X hv2X;have he:=e1.symm.trans e2
   have hmulY:Y*(u₁.eval X/v₁.eval X)=Y*(u₂.eval X/v₂.eval X) :=
     (Affine.Point.some.inj he).2
   have hdiv:u₁.eval X/v₁.eval X=u₂.eval X/v₂.eval X:=mul_left_cancel₀ hYne hmulY;rw [div_eq_div_iff hv1X hv2X] at hdiv;simp [hdiv]
 constructor
 · rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq₁) (RatFunc.algebraMap_ne_zero hq₂),← map_mul,← map_mul,sub_eq_zero.mp hXeq]
 · rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hv₁) (RatFunc.algebraMap_ne_zero hv₂),← map_mul,← map_mul,sub_eq_zero.mp hYeq]
lemma uo [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf0:f≠0) {p q u v:Polynomial K} (hq:q≠0) (hv:v≠0) (hw : ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),q.eval X≠0->v.eval X≠0 → ∃ h',f (.some X Y hN) = .some (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)) h'):ratX f=algebraMap K[X] (RF K) p/algebraMap K[X] (RF K) q/\ratY f=algebraMap K[X] (RF K) u/algebraMap K[X] (RF K) v:=by
 have hrat:ub A₁ B₁ A₂ B₂ f:=Or.inr ⟨p,q,u,v,hq,hv,hw⟩;have h1:f≠0/\ub A₁ B₁ A₂ B₂ f:=⟨hf0,hrat⟩;simp only [ratX,ratY,dif_pos h1];set hex:=h1.2.resolve_left h1.1;have h0:=hex.choose_spec.choose_spec.choose_spec.choose_spec;exact qbC h2 hB₁ hD₁ h0.1 h0.2.1 hq hv h0.2.2 hw
lemma uh [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf0:f≠0) (hf:ub A₁ B₁ A₂ B₂ f) : ∃ BadX:Set K,BadX.Finite ∧ ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),X ∉ BadX->(ratX f).denom.eval X≠0/\(ratY f).denom.eval X≠0 ∧ ∃ h':(curveAB K A₂ B₂).toAffine.Nonsingular (ua X (ratX f)) (Y*ua X (ratY f)),f (.some X Y hN) = .some (ua X (ratX f)) (Y*ua X (ratY f)) h':=by
 obtain ⟨p,q,u,v,hq,hv,hw⟩:=hf.resolve_left hf0;obtain ⟨hR,hS⟩:=uo h2 hB₁ hD₁ hf0 hq hv hw
 refine ⟨{x:K | q.eval x=0} ∪ {x:K | v.eval x=0},(ug q hq).union (ug v hv),?_⟩
 intro X Y hN hX;simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨hqX,hvX⟩:=hX;obtain ⟨hRd,hRv⟩:=uq X hR hqX;obtain ⟨hSd,hSv⟩:=uq X hS hvX;obtain ⟨h',hEq⟩:=hw X Y hN hqX hvX;exact ⟨hRd,hSd,uc h' hEq hRv.symm (congr_arg (Y * ·) hSv.symm)⟩
lemma tk [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf0:f≠0) {p q:Polynomial K} (hq:q≠0) (hcop:IsCoprime p q) (hR:ratX f=algebraMap K[X] (RF K) p/algebraMap K[X] (RF K) q):deg f=max p.natDegree q.natDegree:=by
 rw [deg,if_neg hf0];obtain ⟨hn,hd⟩:=tb hq hcop hR;rw [hn,hd]
theorem qad [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):deg f=0<->f=0:=by
 constructor
 · intro hdeg
   by_contra hf0
   rw [deg,if_neg hf0,Nat.max_eq_zero_iff] at hdeg;obtain ⟨c,hc⟩:=(RatFunc.eq_C_iff (ratX f)).mpr hdeg;obtain ⟨p,q,u,v,hq,hv,hw⟩:=hf.resolve_left hf0;obtain ⟨hR,_⟩:=uo h2 hB₁ hD₁ hf0 hq hv hw
   have hpq:p=Polynomial.C c*q:=by
     have h1:algebraMap K[X] (RF K) p=algebraMap K[X] (RF K) (Polynomial.C c*q):=by
       rw [map_mul,RatFunc.algebraMap_C,← hc,hR,div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hq)]
     exact RatFunc.algebraMap_injective K h1
   let F₁:Polynomial K:=Polynomial.X^3+Polynomial.C A₁*Polynomial.X^2 +
     Polynomial.C B₁*Polynomial.X
   let d:K:=c^3+A₂*c^2+B₂*c
   have hbad:({x:K | q.eval x=0} ∪ {x:K | v.eval x=0}).Finite :=
     (ug q hq).union (ug v hv)
   have hpoly:F₁*u^2-Polynomial.C d*v^2=0:=by
     refine ut _ _ hbad fun X hX => ?_
     simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨hqX,hvX⟩:=hX;obtain ⟨Y,hN⟩:=ul h2 hB₁ hD₁ X;obtain ⟨h',_⟩:=hw X Y hN hqX hvX
     have hpX:p.eval X/q.eval X=c:=by
       rw [hpq,eval_mul,eval_C,mul_div_cancel_right₀ _ hqX]
     have hY1:Y^2=F₁.eval X:=by
       have:=(curveAB_nonsingular_iff h2 hB₁ hD₁ X Y).mp hN
       simpa [F₁,eval_add,eval_mul,eval_pow,eval_C,eval_X] using this
     have hY2:(Y*(u.eval X/v.eval X))^2=d:=by
       have:=(curveAB_nonsingular_iff h2 hB₂ hD₂ _ _).mp h';rw [hpX] at this;exact this
     simp only [eval_sub,eval_mul,eval_pow,eval_C];rw [← hY1,← hY2];field_simp [hvX];ring
   have hu0:u=0:=by
     by_contra hune
     have h4:F₁.natDegree=3:=qae A₁ B₁;have h3:F₁≠0:=tF A₁ B₁;have heq:F₁*u^2=Polynomial.C d*v^2:=sub_eq_zero.mp hpoly
     have hd0:d≠0:=by
       intro hd0;rw [hd0,map_zero,zero_mul] at heq;exact mul_ne_zero h3 (pow_ne_zero 2 hune) heq
     have h5:=congr_arg Polynomial.natDegree heq;rw [Polynomial.natDegree_mul h3 (pow_ne_zero 2 hune),Polynomial.natDegree_C_mul hd0,Polynomial.natDegree_pow,Polynomial.natDegree_pow,h4] at h5;omega
   let BadPts:Set (Pt K A₁ B₁) :=
     {P | P=0 ∨ ∃ x y h,P = .some x y h/\x ∈ ({x:K | q.eval x=0} ∪ {x:K | v.eval x=0})}
   have h0:BadPts.Finite:=tG A₁ B₁ _ hbad;have:Infinite (Pt K A₁ B₁):=qb6 h2 hB₁ hD₁;obtain ⟨Q,hQ⟩:=h0.exists_notMem
   have hbad2:(BadPts ∪ ((fun x=>x-Q) '' BadPts)).Finite :=
     h0.union (h0.image _)
   obtain ⟨P,hP⟩:=hbad2.exists_notMem;have hP1:P ∉ BadPts:=fun h=>hP (Or.inl h);have hPQ1:P+Q ∉ BadPts:=fun h=>hP (Or.inr ⟨P+Q,h,add_sub_cancel_right P Q⟩)
   have hval : ∀ R:(Pt K A₁ B₁),R ∉ BadPts →
       ∃ hcN:(curveAB K A₂ B₂).toAffine.Nonsingular c 0,f R = .some c 0 hcN:=by
     rintro (_ | ⟨x,y,hN⟩) hR
     · exact absurd (Or.inl rfl) hR
     · have hx:x ∉ ({x:K | q.eval x=0} ∪ {x:K | v.eval x=0}) :=
         fun hm=>hR (Or.inr ⟨x,y,hN,rfl,hm⟩)
       simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at hx;obtain ⟨h',hEq⟩:=hw x y hN hx.1 hx.2
       have hpx:p.eval x/q.eval x=c:=by
         rw [hpq,eval_mul,eval_C,mul_div_cancel_right₀ _ hx.1]
       have huy:y*(u.eval x/v.eval x)=0:=by simp [hu0]
       exact uc h' hEq hpx huy
   obtain ⟨hcP,hfP⟩:=hval P hP1;obtain ⟨hcQ,hfQ⟩:=hval Q hQ;obtain ⟨hcPQ,hfPQ⟩:=hval (P+Q) hPQ1
   have hsum:f (P+Q)=0:=by
     rw [map_add,hfP,hfQ]
     exact Affine.Point.add_of_Y_eq rfl (by simp [curveAB])
   rw [hfPQ] at hsum;exact Affine.Point.some_ne_zero hcPQ hsum
 · rintro rfl;exact tS A₁ B₁ A₂ B₂
lemma qao [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hf0:f≠0) : ¬ ∃ c:K,ratX f=RatFunc.C c:=by
 intro hC
 have hdeg:deg f=0:=by
  rw [deg,if_neg hf0,Nat.max_eq_zero_iff];exact (RatFunc.eq_C_iff (ratX f)).mp hC
 exact hf0 ((qad h2 hB₁ hD₁ hB₂ hD₂ hf).mp hdeg)
lemma qbv [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hf0:f≠0):ratX f≠0:=by
 intro h0
 exact qao h2 hB₁ hD₁ hB₂ hD₂ hf hf0 ⟨0,by simp [h0]⟩
lemma tC (A₁ B₁ A₂ B₂:K):ub A₁ B₁ A₂ B₂ (0:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) :=
 Or.inl rfl
lemma qa7 (A B:K):ub A B A B (AddMonoidHom.id (Pt K A B)):=by
 right
 refine ⟨Polynomial.X,1,1,1,one_ne_zero,one_ne_zero,?_⟩
 intro X Y h _ _
 refine ⟨by simpa using h,?_⟩
 simp
lemma qbV {A B:K} (hB:B≠0):(AddMonoidHom.id (Pt K A B))≠0:=by
 intro h;have:=congr_arg (fun f:(Pt K A B) →+ _=>f (pt00 A B hB)) h;exact Affine.Point.some_ne_zero (uA hB) this
lemma qcE [IsAlgClosed K] {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):ratX (AddMonoidHom.id (Pt K A B))=RatFunc.X:=by
 have hw:=uo h2 hB hD (qbV hB)
  (p:=Polynomial.X) (q:=1) (u:=1) (v:=1) one_ne_zero one_ne_zero
  (fun X Y h _ _=>⟨by simpa using h,by simp⟩)
 rw [hw.1,map_one,div_one];rfl
lemma qca [IsAlgClosed K] {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):deg (AddMonoidHom.id (Pt K A B))=1:=by
 rw [deg,if_neg (qbV hB),qcE h2 hB hD];simp only [RatFunc.num_X,RatFunc.denom_X,Polynomial.natDegree_X,Polynomial.natDegree_one];norm_num
lemma qai {A₁ B₁ A₂ B₂:K} {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):ub A₁ B₁ A₂ B₂ (-f):=by
 rcases hf with rfl | ⟨p,q,u,v,hq,hv,hw⟩
 · left; simp
 · right
   refine ⟨p,q,-u,v,hq,hv,?_⟩
   intro X Y h hqX hvX;obtain ⟨h',hEq⟩:=hw X Y h hqX hvX
   have hneg : -(Y*(u.eval X/v.eval X))=Y*((-u).eval X/v.eval X):=by
     simp [neg_div]
   have hns:=(Affine.nonsingular_neg _ _).mpr h';rw [curveAB_negY] at hns
   have hEq':(-f) (.some X Y h) =
       .some (p.eval X/q.eval X) (-(Y*(u.eval X/v.eval X))) hns:=by
     change -(f (.some X Y h))=_;rw [hEq,Affine.Point.neg_some];congr 1;exact curveAB_negY A₂ B₂ _ _
   exact uc hns hEq' rfl hneg
lemma qcA [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):ratX (-f)=ratX f:=by
 by_cases hf0:f=0
 · subst hf0; simp
 · obtain ⟨p,q,u,v,hq,hv,hw⟩:=hf.resolve_left hf0;have hfR:=(uo h2 hB₁ hD₁ hf0 hq hv hw).1;have hnf0 : -f≠0:=neg_ne_zero.mpr hf0
   have hnfR:=(uo h2 hB₁ hD₁ hnf0 hq hv (p:=p) (u := -u) (fun X Y h hqX hvX=>by
     obtain ⟨h',hEq⟩:=hw X Y h hqX hvX
     have hneg : -(Y*(u.eval X/v.eval X))=Y*((-u).eval X/v.eval X):=by
       simp [neg_div]
     have hns:=(Affine.nonsingular_neg _ _).mpr h';rw [curveAB_negY] at hns
     have hEq':(-f) (.some X Y h) =
         .some (p.eval X/q.eval X) (-(Y*(u.eval X/v.eval X))) hns:=by
       change -(f (.some X Y h))=_;rw [hEq,Affine.Point.neg_some];congr 1;exact curveAB_negY A₂ B₂ _ _
     exact uc hns hEq' rfl hneg)).1
   rw [hnfR,hfR]
lemma qbO [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):deg (-f)=deg f:=by
 by_cases hf0:f=0
 · subst hf0; simp
 · rw [deg,deg,if_neg (neg_ne_zero.mpr hf0),if_neg hf0,qcA h2 hB₁ hD₁ hf]
lemma qag {A B:K} (h2:(2:K)≠0)
  (hB:B≠0) (hD:A^2-4*B≠0) :
  let F:Polynomial K:=Polynomial.X^3+Polynomial.C A*Polynomial.X^2 +
   Polynomial.C B*Polynomial.X
  let F':Polynomial K:=Polynomial.C 3*Polynomial.X^2 +
   Polynomial.C (2*A)*Polynomial.X+Polynomial.C B
  let p:Polynomial K:=(Polynomial.X^2-Polynomial.C B)^2;let q:Polynomial K:=Polynomial.C 4*F;let u:Polynomial K := -(F'*(p-Polynomial.C 4*Polynomial.X*F)+Polynomial.C 8*F^2);let v:Polynomial K:=Polynomial.C 8*F^2
  q≠0/\v≠0 ∧
   ∀ (X Y:K) (h:(curveAB K A B).toAffine.Nonsingular X Y),q.eval X≠0->v.eval X≠0 →
    ∃ h',((2 : ℤ)•AddMonoidHom.id (Pt K A B)) (.some X Y h) =
     .some (p.eval X/q.eval X) (Y*(u.eval X/v.eval X)) h':=by
 intro F F' p q u v
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 have h8:(8:K)≠0:=by
  have:(8:K)=2^3:=by norm_num
  rw [this]; exact pow_ne_zero 3 h2
 have hFne:F≠0:=tF A B
 refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr h4) hFne,mul_ne_zero (Polynomial.C_ne_zero.mpr h8) (pow_ne_zero 2 hFne),?_⟩
 intro X Y h hqX _;have hY2:Y^2=X^3+A*X^2+B*X:=(curveAB_nonsingular_iff h2 hB hD X Y).mp h
 have hFX:F.eval X≠0:=fun h0=>hqX (by simp [q,h0])
 have hFX':X^3+A*X^2+B*X≠0:=by
  simpa [F,eval_add,eval_mul,eval_pow,eval_C,eval_X] using hFX
 have hYne:Y≠0:=by
  intro hY0;apply hFX';rw [← hY2,hY0,zero_pow two_ne_zero]
 have h3:Y≠(curveAB K A B).toAffine.negY X Y:=by
  rw [curveAB_negY];intro hneg
  exact mul_ne_zero h2 hYne (by linear_combination hneg)
 have h2P:((2 : ℤ)•AddMonoidHom.id (Pt K A B)) (.some X Y h) =
   .some X Y h + .some X Y h:=by
  change (2 : ℤ)•(Affine.Point.some X Y h)=_;rw [two_zsmul]
 have h1:(curveAB K A B).toAffine.slope X X Y Y=F'.eval X/(2*Y):=by
  rw [Affine.slope_of_Y_ne rfl h3,curveAB_negY];simp only [F',curveAB,eval_add,eval_mul,eval_pow,eval_C,eval_X,zero_mul,sub_zero];congr 1;ring
 have h6:(curveAB K A B).toAffine.addX X X ((curveAB K A B).toAffine.slope X X Y Y) =
   p.eval X/q.eval X:=by
  rw [h1,Affine.addX];simp only [p,q,F,F',curveAB,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,zero_mul,add_zero];rw [div_pow,mul_pow,hY2];set fval:K:=X^3+A*X^2+B*X;have hfval:fval≠0:=hFX'
  have h2sq:(2:K)^2=4:=by norm_num
  rw [h2sq];field_simp [h4,hfval];dsimp only [fval];ring
 have haddY:(curveAB K A B).toAffine.addY X X Y ((curveAB K A B).toAffine.slope X X Y Y) =
   Y*(u.eval X/v.eval X):=by
  rw [Affine.addY,curveAB_negY,Affine.negAddY,h6,h1]
  have h5:F'.eval X/(2*Y)=Y*(F'.eval X/(2*Y^2)):=by
   field_simp [h2,hYne]
  rw [h5,hY2];simp only [u,v,p,q,F,F',eval_neg,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X];set fval:K:=X^3+A*X^2+B*X;have hfval:fval≠0:=hFX';field_simp [h2,h4,h8,hfval];dsimp only [fval];ring
 have hns:=Affine.nonsingular_add h h (fun hxy=>h3 hxy.2)
 have hEq:((2 : ℤ)•AddMonoidHom.id (Pt K A B)) (.some X Y h) =
   .some _ _ hns:=by
  rw [h2P,Affine.Point.add_self_of_Y_ne h3]
 exact uc hns hEq h6 haddY
lemma qa6 {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):ub A B A B ((2 : ℤ)•AddMonoidHom.id (Pt K A B)):=by
 obtain ⟨hq,hv,hw⟩:=qag h2 hB hD;exact Or.inr ⟨_,_,_,_,hq,hv,hw⟩
lemma qbL [IsAlgClosed K] {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0):deg ((2 : ℤ)•AddMonoidHom.id (Pt K A B))=4:=by
 let F:Polynomial K:=Polynomial.X^3+Polynomial.C A*Polynomial.X^2 +
  Polynomial.C B*Polynomial.X
 let p:Polynomial K:=(Polynomial.X^2-Polynomial.C B)^2;let q:Polynomial K:=Polynomial.C 4*F
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 have hFne:F≠0:=tF A B
 have h2ne:((2 : ℤ)•AddMonoidHom.id (Pt K A B))≠0:=by
  intro h0;obtain ⟨X,hX⟩:=(ug F hFne).exists_notMem;obtain ⟨Y,hN⟩:=ul h2 hB hD X;have hY2:Y^2=X^3+A*X^2+B*X:=(curveAB_nonsingular_iff h2 hB hD X Y).mp hN
  have hYne:Y≠0:=by
   intro hY0;apply hX;rw [hY0,zero_pow two_ne_zero] at hY2;simp [F,← hY2]
  have hYneg:Y≠(curveAB K A B).toAffine.negY X Y:=by
   rw [curveAB_negY];intro heq
   exact mul_ne_zero h2 hYne (by linear_combination heq)
  have hpt:=congr_arg (fun f:(Pt K A B) →+ _=>f (.some X Y hN)) h0;change (2 : ℤ)•(Affine.Point.some X Y hN)=0 at hpt;rw [two_zsmul,Affine.Point.add_self_of_Y_ne hYneg] at hpt;exact Affine.Point.some_ne_zero _ hpt
 obtain ⟨hq,hv,hw⟩:=qag h2 hB hD;have hR:=(uo h2 hB hD h2ne hq hv hw).1
 have hcop:IsCoprime p q:=by
  have hcop1:IsCoprime (Polynomial.X^2-Polynomial.C B) Polynomial.X:=by
   refine ⟨-Polynomial.C B⁻¹,Polynomial.C B⁻¹ * Polynomial.X,?_⟩
   have hinv:Polynomial.C B⁻¹ * Polynomial.C B=(1:Polynomial K):=by
    rw [← map_mul,inv_mul_cancel₀ hB,map_one]
   linear_combination hinv
  have hcop2:IsCoprime (Polynomial.X^2-Polynomial.C B)
    (Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B):=by
   let c:=(B*(A^2-4*B))⁻¹
   refine ⟨-Polynomial.C c*(Polynomial.C A*Polynomial.X-Polynomial.C (2*B)+Polynomial.C (A^2)),Polynomial.C c*(Polynomial.C A*Polynomial.X-Polynomial.C (2*B)),?_⟩
   have hc:Polynomial.C c*Polynomial.C (B*(A^2-4*B))=(1:Polynomial K):=by
    rw [← map_mul,inv_mul_cancel₀ (mul_ne_zero hB hD),map_one]
   have hid : -Polynomial.C c*(Polynomial.C A*Polynomial.X-Polynomial.C (2*B)+Polynomial.C (A^2)) *
     (Polynomial.X^2-Polynomial.C B) +
     Polynomial.C c*(Polynomial.C A*Polynomial.X-Polynomial.C (2*B)) *
     (Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B) =
     Polynomial.C c*Polynomial.C (B*(A^2-4*B)):=by
    simp only [map_mul,map_sub,map_pow,map_ofNat];ring
   rw [hid,hc]
  have h5:q=Polynomial.C 4*Polynomial.X *
    (Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B):=by
   dsimp [q,F]; ring
  rw [h5]
  have hcop4:IsCoprime (Polynomial.X^2-Polynomial.C B) (Polynomial.C 4) :=
   ⟨0,Polynomial.C 4⁻¹,by
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ h4,map_one]⟩
  exact ((hcop4.mul_right hcop1).mul_right hcop2).pow_left
 rw [tk h2ne hq hcop hR]
 have h3:p.natDegree=4:=by
  dsimp [p];rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_pow_sub_C]
 have h1:q.natDegree=3:=by
  dsimp [q,F];rw [Polynomial.natDegree_C_mul h4,qae]
 rw [h3,h1];norm_num
lemma tO [IsAlgClosed K] {A₁ B₁ A₂ B₂ A₃ B₃:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (_hB₃:B₃≠0) (_hD₃:A₃^2-4*B₃≠0) {f:(Pt K A₂ B₂) →+ (Pt K A₃ B₃)} {g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₂ B₂ A₃ B₃ f) (hg:ub A₁ B₁ A₂ B₂ g):ub A₁ B₁ A₃ B₃ (f.comp g)/\(f≠0->g≠0->f.comp g≠0/\ratX (f.comp g)=Polynomial.aeval (ratX g) (ratX f).num/Polynomial.aeval (ratX g) (ratX f).denom):=by
 by_cases hf0:f=0
 · subst hf0
   exact ⟨by simpa using tC A₁ B₁ A₃ B₃,fun h=>(h rfl).elim⟩
 by_cases hg0:g=0
 · subst hg0
   exact ⟨by simpa using tC A₁ B₁ A₃ B₃,fun _ h=>(h rfl).elim⟩
 have htr:Transcendental K (ratX g) :=
   RatFunc.transcendental_of_ne_C (ratX g) (qao h2 hB₁ hD₁ hB₂ hD₂ hg hg0)
 obtain ⟨Badg,hBadg,hgev⟩:=uh h2 hB₁ hD₁ hg0 hg;obtain ⟨Badf,hBadf,hfev⟩:=uh h2 hB₂ hD₂ hf0 hf;let p₁:=(ratX f).num;let q₁:=(ratX f).denom;let u₁:=(ratY f).num;let v₁:=(ratY f).denom;let p₂:=(ratX g).num;let q₂:=(ratX g).denom;let dX:=max p₁.natDegree q₁.natDegree;let dY:=max u₁.natDegree v₁.natDegree;let P:=uu p₁ p₂ q₂ dX;let Q:=uu q₁ p₂ q₂ dX;let U:=uu u₁ p₂ q₂ dY;let V:=uu v₁ p₂ q₂ dY
 have h6:algebraMap K[X] (RF K) Q =
     (algebraMap K[X] (RF K) q₂)^dX*Polynomial.aeval (ratX g) q₁:=by
   have h:=ui q₁ p₂ q₂ dX (le_max_right _ _) (RatFunc.denom_ne_zero (ratX g));rwa [RatFunc.num_div_denom] at h
 have hi:algebraMap K[X] (RF K) P =
     (algebraMap K[X] (RF K) q₂)^dX*Polynomial.aeval (ratX g) p₁:=by
   have h:=ui p₁ p₂ q₂ dX (le_max_left _ _) (RatFunc.denom_ne_zero (ratX g));rwa [RatFunc.num_div_denom] at h
 have hd:algebraMap K[X] (RF K) V =
     (algebraMap K[X] (RF K) q₂)^dY*Polynomial.aeval (ratX g) v₁:=by
   have h:=ui v₁ p₂ q₂ dY (le_max_right _ _) (RatFunc.denom_ne_zero (ratX g));rwa [RatFunc.num_div_denom] at h
 have hU_aeval:algebraMap K[X] (RF K) U =
     (algebraMap K[X] (RF K) q₂)^dY*Polynomial.aeval (ratX g) u₁:=by
   have h:=ui u₁ p₂ q₂ dY (le_max_left _ _) (RatFunc.denom_ne_zero (ratX g));rwa [RatFunc.num_div_denom] at h
 have hc:Polynomial.aeval (ratX g) q₁≠0 :=
   fun h=>htr ⟨q₁,RatFunc.denom_ne_zero (ratX f),h⟩
 have ha:Polynomial.aeval (ratX g) v₁≠0 :=
   fun h=>htr ⟨v₁,RatFunc.denom_ne_zero (ratY f),h⟩
 have hQ_ne:Q≠0:=by
   intro h0;have h1:=congr_arg (algebraMap K[X] (RF K)) h0;rw [map_zero,h6] at h1
   have hne:(algebraMap K[X] (RF K) q₂)^dX*Polynomial.aeval (ratX g) q₁≠0 :=
     mul_ne_zero (pow_ne_zero dX (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (ratX g)))) hc
   exact hne h1
 have hV_ne:V≠0:=by
   intro h0;have h1:=congr_arg (algebraMap K[X] (RF K)) h0;rw [map_zero,hd] at h1
   have hne:(algebraMap K[X] (RF K) q₂)^dY*Polynomial.aeval (ratX g) v₁≠0 :=
     mul_ne_zero (pow_ne_zero dY (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (ratX g)))) ha
   exact hne h1
 let Rcomp:RF K:=algebraMap K[X] (RF K) P/algebraMap K[X] (RF K) Q;let Scomp:RF K:=ratY g*(algebraMap K[X] (RF K) U/algebraMap K[X] (RF K) V)
 have h8:Rcomp=Polynomial.aeval (ratX g) p₁/Polynomial.aeval (ratX g) q₁:=by
   dsimp [Rcomp];rw [hi,h6,mul_div_mul_left _ _ (pow_ne_zero dX (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (ratX g))))]
 have h9:{x:K | q₂.eval x≠0/\ua x (ratX g) ∈ Badf}.Finite:=by
   refine Set.Finite.subset (hBadf.biUnion fun a _ =>
     ug (p₂-Polynomial.C a*q₂) (by
       intro h0
       have hC:ratX g=RatFunc.C a:=by
         have:=sub_eq_zero.mp h0;rw [← RatFunc.num_div_denom (ratX g)];change algebraMap K[X] (RF K) p₂/algebraMap K[X] (RF K) q₂=_;rw [this,map_mul,RatFunc.algebraMap_C,mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (ratX g)))]
       exact qao h2 hB₁ hD₁ hB₂ hD₂ hg hg0 ⟨a,hC⟩)) ?_
   rintro x ⟨hq2x,hmem⟩
   refine Set.mem_biUnion hmem ?_
   simp only [Set.mem_ofPred_eq,eval_sub,eval_mul,eval_C];have:p₂.eval x/q₂.eval x=ua x (ratX g):=rfl;rw [sub_eq_zero];exact (div_eq_iff hq2x).mp this
 let BadAll:Set K:=Badg ∪ {x:K | Q.eval x=0} ∪ {x:K | V.eval x=0} ∪
   {x:K | q₂.eval x≠0/\ua x (ratX g) ∈ Badf}
 have h4:BadAll.Finite :=
   ((hBadg.union (ug Q hQ_ne)).union (ug V hV_ne)).union h9
 have h3 : ∀ (X Y:K) (hN:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),X ∉ BadAll->Rcomp.denom.eval X≠0->Scomp.denom.eval X≠0 →
     ∃ h':(curveAB K A₃ B₃).toAffine.Nonsingular (ua X Rcomp) (Y*ua X Scomp),(f.comp g) (.some X Y hN) = .some (ua X Rcomp) (Y*ua X Scomp) h':=by
   intro X Y hN hX _ _;simp only [BadAll,Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨⟨hXg,hQX⟩,hVX⟩,hXpre⟩:=hX;obtain ⟨hq2X,hSgX,hgN,hgEq⟩:=hgev X Y hN hXg;have hn:ua X (ratX g) ∉ Badf:=fun hm=>hXpre ⟨hq2X,hm⟩;obtain ⟨_,_,hfN,hfEq⟩:=hfev (ua X (ratX g)) (Y*ua X (ratY g)) hgN hn
   have hh:ua X Rcomp=ua (ua X (ratX g)) (ratX f):=by
     have h1:=(uq (r:=Rcomp) X rfl hQX).2;rw [h1,um p₁ p₂ q₂ (le_max_left _ _) hq2X,um q₁ p₂ q₂ (le_max_right _ _) hq2X,mul_div_mul_left _ _ (pow_ne_zero dX hq2X)];rfl
   have ho:ua X (algebraMap K[X] (RF K) U/algebraMap K[X] (RF K) V) =
       ua (ua X (ratX g)) (ratY f):=by
     have h1:=(uq
       (r:=algebraMap K[X] (RF K) U/algebraMap K[X] (RF K) V) X rfl hVX).2
     rw [h1,um u₁ p₂ q₂ (le_max_left _ _) hq2X,um v₁ p₂ q₂ (le_max_right _ _) hq2X,mul_div_mul_left _ _ (pow_ne_zero dY hq2X)];rfl
   have hk:(algebraMap K[X] (RF K) U/algebraMap K[X] (RF K) V).denom.eval X≠0 :=
     (uq
       (r:=algebraMap K[X] (RF K) U/algebraMap K[X] (RF K) V) X rfl hVX).1
   have he:ua X Scomp=ua X (ratY g)*ua (ua X (ratX g)) (ratY f):=by
     rw [(tY hSgX hk).2,ho]
   have hYeq:Y*ua X (ratY g)*ua (ua X (ratX g)) (ratY f) =
       Y*ua X Scomp:=by
     rw [he,mul_assoc]
   have hfgEq:(f.comp g) (.some X Y hN) =
       .some (ua (ua X (ratX g)) (ratX f))
         (Y*ua X (ratY g)*ua (ua X (ratX g)) (ratY f)) hfN:=by
     change f (g (.some X Y hN))=_;rw [hgEq,hfEq]
   exact uc hfN hfgEq hh.symm hYeq
 have hl:ub A₁ B₁ A₃ B₃ (f.comp g) :=
   uW Rcomp Scomp BadAll h4 h3
 have h5:f.comp g≠0:=by
   intro h0;have hfin:=(h4.union (ug Rcomp.denom Rcomp.denom_ne_zero)).union
     (ug Scomp.denom Scomp.denom_ne_zero)
   obtain ⟨X,hX⟩:=hfin.exists_notMem;simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨hX1,hX2⟩,hX3⟩:=hX;obtain ⟨Y,hN⟩:=ul h2 hB₁ hD₁ X;obtain ⟨h',hEq⟩:=h3 X Y hN hX1 hX2 hX3;have hpt:=congr_arg (fun F:(Pt K A₁ B₁) →+ _=>F (.some X Y hN)) h0;rw [hEq] at hpt;exact Affine.Point.some_ne_zero h' hpt
 refine ⟨hl,fun _ _=>⟨h5,?_⟩⟩
 let D:Polynomial K := ∏ a ∈ h4.toFinset,(Polynomial.X-Polynomial.C a)
 have hj:D≠0:=by
   rw [Finset.prod_ne_zero_iff];intro a _;exact Polynomial.X_sub_C_ne_zero a
 have hb:ratX (f.comp g)=Rcomp:=by
   have h1:=(uo h2 hB₁ hD₁ h5
     (p:=Rcomp.num*D) (q:=Rcomp.denom*D) (u:=Scomp.num*D) (v:=Scomp.denom*D)
     (mul_ne_zero Rcomp.denom_ne_zero hj) (mul_ne_zero Scomp.denom_ne_zero hj)
     (fun X Y hN hqX hvX=>by
       rw [eval_mul] at hqX hvX;have hRd:=left_ne_zero_of_mul hqX;have hSd:=left_ne_zero_of_mul hvX;have hDX:=right_ne_zero_of_mul hqX
       have hX:X ∉ BadAll:=fun hm=>hDX (by
         dsimp [D]; rw [eval_prod]
         exact Finset.prod_eq_zero (h4.mem_toFinset.mpr hm) (by simp))
       obtain ⟨h',hEq⟩:=h3 X Y hN hX hRd hSd
       have hpx:(Rcomp.num*D).eval X/(Rcomp.denom*D).eval X=ua X Rcomp:=by
         rw [eval_mul,eval_mul,mul_div_mul_right _ _ hDX,ua]
       have hux:(Scomp.num*D).eval X/(Scomp.denom*D).eval X=ua X Scomp:=by
         rw [eval_mul,eval_mul,mul_div_mul_right _ _ hDX,ua]
       exact uc h' hEq hpx.symm (congr_arg (Y * ·) hux.symm))).1
   rw [h1,map_mul,map_mul,mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hj),RatFunc.num_div_denom]
 rw [hb,h8]
lemma tp [IsAlgClosed K] {A₁ B₁ A₂ B₂ A₃ B₃:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (hB₃:B₃≠0) (hD₃:A₃^2-4*B₃≠0) {f:(Pt K A₂ B₂) →+ (Pt K A₃ B₃)} {g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₂ B₂ A₃ B₃ f) (hg:ub A₁ B₁ A₂ B₂ g):ub A₁ B₁ A₃ B₃ (f.comp g) :=
 (tO h2 hB₁ hD₁ hB₂ hD₂ hB₃ hD₃ hf hg).1
lemma tA [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g) (hf0:f≠0) (hg0:g≠0) (hne:f≠g) (hneneg:f ≠ -g):ratX f≠ratX g:=by
 intro heq;obtain ⟨Badf,hBadf,hfev⟩:=uh h2 hB₁ hD₁ hf0 hf;obtain ⟨Badg,hBadg,hgev⟩:=uh h2 hB₁ hD₁ hg0 hg
 let BadPts:Set (Pt K A₁ B₁) :=
   {P | P=0 ∨ ∃ x y h,P = .some x y h/\x ∈ Badf ∪ Badg}
 have h0:BadPts.Finite :=
   tG A₁ B₁ (Badf ∪ Badg) (hBadf.union hBadg)
 have hxRep : ∀ P,P ∉ BadPts->(f P).xRep=(g P).xRep:=by
   rintro (_ | ⟨x,y,hN⟩) hP
   · exact absurd (Or.inl rfl) hP
   · have hx:x ∉ Badf ∪ Badg:=fun hm=>hP (Or.inr ⟨x,y,hN,rfl,hm⟩);simp only [Set.mem_union,not_or] at hx;obtain ⟨_,_,_,hfEq⟩:=hfev x y hN hx.1;obtain ⟨_,_,_,hgEq⟩:=hgev x y hN hx.2;rw [hfEq,hgEq];simp [heq]
 rcases qab h2 hB₁ hD₁ f g BadPts h0 hxRep with rfl | rfl
 · exact hne rfl
 · exact hneneg rfl
lemma uU [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):ub A₁ B₁ A₂ B₂ (f+g):=by
 by_cases hf0:f=0
 · subst hf0; simpa using hg
 by_cases hg0:g=0
 · subst hg0; simpa using hf
 by_cases hfg0:f+g=0
 · exact Or.inl hfg0
 by_cases hfg:f=g
 · subst hfg
   have h2eq:f+f=((2 : ℤ)•AddMonoidHom.id (Pt K A₂ B₂)).comp f:=by
     ext P
     simp [two_zsmul]
   rw [h2eq];exact tp h2 hB₁ hD₁ hB₂ hD₂ hB₂ hD₂ (qa6 h2 hB₂ hD₂) hf
 have h6:f ≠ -g:=by
   intro h;apply hfg0;rw [h,neg_add_cancel]
 have hrne:ratX f≠ratX g :=
   tA h2 hB₁ hD₁ hf hg hf0 hg0 hfg h6
 obtain ⟨Badf,hBadf,hfev⟩:=uh h2 hB₁ hD₁ hf0 hf;obtain ⟨Badg,hBadg,hgev⟩:=uh h2 hB₁ hD₁ hg0 hg;let r₁:=ratX f;let s₁:=ratY f;let r₂:=ratX g;let s₂:=ratY g;let F₁:RF K:=RatFunc.X^3+RatFunc.C A₁*RatFunc.X^2+RatFunc.C B₁*RatFunc.X;let L:RF K:=(s₁-s₂)/(r₁-r₂);let R₃:RF K:=F₁*L^2-RatFunc.C A₂-r₁-r₂;let S₃:RF K := -(L*(R₃-r₁)+s₁);have h1:(r₁-r₂).num≠0:=RatFunc.num_ne_zero (sub_ne_zero.mpr hrne);let BadAll:Set K:=Badf ∪ Badg ∪ {x:K | (r₁-r₂).num.eval x=0}
 have h4:BadAll.Finite :=
   (hBadf.union hBadg).union (ug _ h1)
 refine uW R₃ S₃ BadAll h4 ?_
 intro X Y hN hX _ _;simp only [BadAll,Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨hXf,hXg⟩,hXdiff⟩:=hX;obtain ⟨hr1d,hs1d,hfN,hfEq⟩:=hfev X Y hN hXf;obtain ⟨hr2d,hs2d,hgN,hgEq⟩:=hgev X Y hN hXg;obtain ⟨hrdiff_d,hrdiff_v⟩:=tX hr1d hr2d;obtain ⟨hsdiff_d,hsdiff_v⟩:=tX hs1d hs2d
 have hxne:ua X r₁≠ua X r₂:=by
   intro heq;apply hXdiff
   have:ua X (r₁-r₂)=0:=by rw [hrdiff_v,heq,sub_self]
   rw [ua,div_eq_zero_iff] at this;exact this.resolve_right hrdiff_d
 obtain ⟨hLd,hLv⟩:=qcp hsdiff_d hXdiff
 have h3:F₁=algebraMap K[X] (RF K)
     (Polynomial.X^3+Polynomial.C A₁*Polynomial.X^2+Polynomial.C B₁*Polynomial.X):=by
   simp only [F₁,map_add,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
 have hF1d:F₁.denom.eval X≠0:=by
   rw [h3]; exact (qaD _ X).1
 have hF1v:ua X F₁=Y^2:=by
   rw [h3,(qaD _ X).2];have hY2:=(curveAB_nonsingular_iff h2 hB₁ hD₁ X Y).mp hN;simp [eval_add,eval_mul,eval_pow,eval_C,eval_X,hY2]
 obtain ⟨hL2d,hL2v⟩:=qcn 2 hLd;obtain ⟨hFL2d,hFL2v⟩:=tY hF1d hL2d
 have hC2d:(RatFunc.C A₂).denom.eval X≠0:=by simp
 obtain ⟨h1d,h1v⟩:=tX hFL2d hC2d;obtain ⟨h2d,h2v⟩:=tX h1d hr1d;obtain ⟨hR3d,hR3v⟩:=tX h2d hr2d;obtain ⟨hR3r1d,hR3r1v⟩:=tX hR3d hr1d;obtain ⟨hLRd,hLRv⟩:=tY hLd hR3r1d;obtain ⟨hLRsd,hLRsv⟩:=qbS hLRd hs1d;obtain ⟨_,hS3v⟩:=qbR hLRsd
 have h0:(curveAB K A₂ B₂).toAffine.slope (ua X r₁) (ua X r₂)
     (Y*ua X s₁) (Y*ua X s₂)=Y*ua X L:=by
   rw [Affine.slope_of_X_ne hxne,hLv,hsdiff_v,hrdiff_v];ring
 have h5:(curveAB K A₂ B₂).toAffine.addX (ua X r₁) (ua X r₂)
     ((curveAB K A₂ B₂).toAffine.slope (ua X r₁) (ua X r₂)
       (Y*ua X s₁) (Y*ua X s₂))=ua X R₃:=by
   rw [h0,Affine.addX];change (Y*ua X L)^2+0*(Y*ua X L)-A₂-ua X r₁-ua X r₂=_;rw [hR3v,h2v,h1v,hFL2v,hF1v,hL2v,qcz];ring
 have haddY:(curveAB K A₂ B₂).toAffine.addY (ua X r₁) (ua X r₂)
     (Y*ua X s₁) ((curveAB K A₂ B₂).toAffine.slope (ua X r₁) (ua X r₂)
       (Y*ua X s₁) (Y*ua X s₂))=Y*ua X S₃:=by
   rw [Affine.addY,curveAB_negY,Affine.negAddY,h5,h0,hS3v,hLRsv,hLRv,hR3r1v];ring
 have hns:=Affine.nonsingular_add hfN hgN (fun hxy=>hxne hxy.1)
 have hEq:(f+g) (.some X Y hN) = .some _ _ hns:=by
   change f (.some X Y hN)+g (.some X Y hN)=_;rw [hfEq,hgEq,Affine.Point.add_of_X_ne hxne]
 exact uc hns hEq h5 haddY
lemma uD [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):ub A₁ B₁ A₂ B₂ (f-g):=by
 rw [sub_eq_add_neg];exact uU h2 hB₁ hD₁ hB₂ hD₂ hf (qai hg)
lemma tN [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (n : ℕ) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):ub A₁ B₁ A₂ B₂ (n•f):=by
 induction n with
 | zero=>simpa using tC A₁ B₁ A₂ B₂
 | succ k ih =>
   rw [succ_nsmul];exact uU h2 hB₁ hD₁ hB₂ hD₂ ih hf
lemma ue [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (n : ℤ) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):ub A₁ B₁ A₂ B₂ (n•f):=by
 cases n with
 | ofNat k =>
   simpa using tN h2 hB₁ hD₁ hB₂ hD₂ k hf
 | negSucc k =>
   rw [negSucc_zsmul];exact qai (tN h2 hB₁ hD₁ hB₂ hD₂ (k+1) hf)
lemma qb2 [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {ι : Type*} (s:Finset ι) (f : ι → (Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (hf : ∀ i ∈ s,ub A₁ B₁ A₂ B₂ (f i)):ub A₁ B₁ A₂ B₂ (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using tC A₁ B₁ A₂ B₂
 | insert a s ha ih =>
   rw [Finset.sum_insert ha];exact uU h2 hB₁ hD₁ hB₂ hD₂
     (hf a (Finset.mem_insert_self a s))
     (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
omit [DecidableEq K] in
lemma tV {p : ℕ} [CharP K p] [Fact p.Prime] {A₁ B₁ A₂ B₂:K} (hA:A₁^p=A₂) (hB:B₁^p=B₂):(curveAB K A₁ B₁).toAffine.map (frobenius K p)=(curveAB K A₂ B₂).toAffine:=by
 have hp0:p≠0:=(Fact.out:p.Prime).ne_zero
 ext <;> simp [curveAB,WeierstrassCurve.map,frobenius_def,zero_pow hp0,hA,hB]
def qa2 {p : ℕ} [CharP K p] [Fact p.Prime] {A₁ B₁ A₂ B₂:K}
   (hA:A₁^p=A₂) (hB:B₁^p=B₂) :
   (Pt K A₁ B₁) →+ (Pt K A₂ B₂) where
 toFun P:=match P with
   | 0=>0
   | .some x y h => .some (x^p) (y^p) (by
       have hm:=(curveAB K A₁ B₁).toAffine.map_nonsingular (frobenius K p).injective x y;rw [tV hA hB,frobenius_def,frobenius_def] at hm
       exact hm.mpr h)
 map_zero':=rfl
 map_add':=by
   have hinj:Function.Injective (frobenius K p):=(frobenius K p).injective;have hmap:=tV hA hB;rintro (_ | ⟨x₁,y₁,h₁⟩) (_ | ⟨x₂,y₂,h₂⟩)
   · rfl
   · rfl
   · rfl
   · by_cases hxy:x₁=x₂/\y₁=(curveAB K A₁ B₁).toAffine.negY x₂ y₂
     · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
       have hy':y₁^p=(curveAB K A₂ B₂).toAffine.negY (x₂^p) (y₂^p):=by
         have:=(curveAB K A₁ B₁).toAffine.map_negY (frobenius K p) x₂ y₂;rw [hmap] at this
         simpa [frobenius_def,hxy.2] using this.symm
       exact (Affine.Point.add_of_Y_eq (congr_arg (· ^ p) hxy.1) hy').symm
     · rw [Affine.Point.add_some hxy];dsimp only
       have hxy' : ¬ (x₁^p=x₂^p/\y₁^p=(curveAB K A₂ B₂).toAffine.negY (x₂^p) (y₂^p)):=by
         rintro ⟨hx,hy⟩;apply hxy
         refine ⟨hinj hx,?_⟩
         rw [curveAB_negY] at hy ⊢
         have hny:(frobenius K p) (-y₂) = -(y₂^p):=by
           rw [map_neg,frobenius_def]
         exact hinj (by rw [frobenius_def,hy,hny])
       rw [Affine.Point.add_some hxy'];congr 1
       · have hsl:=(curveAB K A₁ B₁).toAffine.map_slope (frobenius K p) x₁ x₂ y₁ y₂;have hax:=(curveAB K A₁ B₁).toAffine.map_addX (frobenius K p) x₁ x₂
           ((curveAB K A₁ B₁).toAffine.slope x₁ x₂ y₁ y₂)
         rw [hmap] at hsl hax;simp only [frobenius_def] at hsl hax;rw [hsl,hax]
       · have hsl:=(curveAB K A₁ B₁).toAffine.map_slope (frobenius K p) x₁ x₂ y₁ y₂;have hay:=(curveAB K A₁ B₁).toAffine.map_addY (frobenius K p) (x₁:=x₁) (x₂:=x₂) (y₁:=y₁)
           ((curveAB K A₁ B₁).toAffine.slope x₁ x₂ y₁ y₂)
         rw [hmap] at hsl hay;simp only [frobenius_def] at hsl hay;rw [hsl,hay]
lemma qbE {p : ℕ} {A₁ B₁ A₂ B₂:K} (hp:p.Prime) (hp2:p≠2) (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (hf : ∀ (X Y:K) (h:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),∃ h',f (.some X Y h) = .some (X^p) (Y^p) h'):ub A₁ B₁ A₂ B₂ f:=by
 right
 let F:Polynomial K:=Polynomial.X^3+Polynomial.C A₁*Polynomial.X^2 +
   Polynomial.C B₁*Polynomial.X
 refine ⟨Polynomial.X^p,1,F^((p-1)/2),1,one_ne_zero,one_ne_zero,?_⟩
 intro X Y h _ _;obtain ⟨h',hEq⟩:=hf X Y h
 have hY2:Y^2=X^3+A₁*X^2+B₁*X :=
   (curveAB_equation_iff A₁ B₁ X Y).mp h.1
 have hodd:2*((p-1)/2)+1=p:=by
   rcases hp.eq_two_or_odd with rfl | ho
   · exact (hp2 rfl).elim
   · omega
 have hYp:Y^p=Y*((F^((p-1)/2)).eval X/(1:Polynomial K).eval X):=by
   simp only [F,eval_pow,eval_add,eval_mul,eval_C,eval_X,eval_one,div_one,← hY2,← pow_mul];rw [← pow_succ',hodd]
 have hXp:X^p=(Polynomial.X^p:Polynomial K).eval X/(1:Polynomial K).eval X:=by
   simp
 exact uc h' hEq hXp hYp
lemma qcj [IsAlgClosed K] {p : ℕ} {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hp:p.Prime) (hp2:p≠2) (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (hf : ∀ (X Y:K) (h:(curveAB K A₁ B₁).toAffine.Nonsingular X Y),∃ h',f (.some X Y h) = .some (X^p) (Y^p) h'):deg f=p:=by
 have hf0:f≠0:=by
   intro h0;obtain ⟨h',hEq⟩:=hf 0 0 (uA hB₁)
   have hpt:=congr_arg (fun g:(Pt K A₁ B₁) →+ _ =>
     g (pt00 A₁ B₁ hB₁)) h0
   change f (.some 0 0 (uA hB₁))=0 at hpt;rw [hEq] at hpt;exact Affine.Point.some_ne_zero h' hpt
 let F:Polynomial K:=Polynomial.X^3+Polynomial.C A₁*Polynomial.X^2 +
   Polynomial.C B₁*Polynomial.X
 have hR:=(uo h2 hB₁ hD₁ hf0
   (p:=Polynomial.X^p) (q:=1) (u:=F^((p-1)/2)) (v:=1)
   one_ne_zero one_ne_zero (fun X Y h _ _=>by
     obtain ⟨h',hEq⟩:=hf X Y h
     have hY2:Y^2=X^3+A₁*X^2+B₁*X :=
       (curveAB_equation_iff A₁ B₁ X Y).mp h.1
     have hodd:2*((p-1)/2)+1=p:=by
       rcases hp.eq_two_or_odd with rfl | ho
       · exact (hp2 rfl).elim
       · omega
     have hYp:Y^p=Y*((F^((p-1)/2)).eval X/(1:Polynomial K).eval X):=by
       simp only [F,eval_pow,eval_add,eval_mul,eval_C,eval_X,eval_one,div_one,← hY2,← pow_mul];rw [← pow_succ',hodd]
     have hXp:X^p=(Polynomial.X^p:Polynomial K).eval X/(1:Polynomial K).eval X:=by
       simp
     exact uc h' hEq hXp hYp)).1
 rw [tk hf0 one_ne_zero isCoprime_one_right hR];simp
lemma qbF {p : ℕ} [CharP K p] [Fact p.Prime] {A₁ B₁ A₂ B₂:K} (hp2:p≠2) (hA:A₁^p=A₂) (hB:B₁^p=B₂):ub A₁ B₁ A₂ B₂ (qa2 hA hB) :=
 qbE Fact.out hp2 (qa2 hA hB) (fun _ _ _=>⟨_,rfl⟩)
lemma qck [IsAlgClosed K] {p : ℕ} [CharP K p] [Fact p.Prime] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hp2:p≠2) (hA:A₁^p=A₂) (hB:B₁^p=B₂):deg (qa2 hA hB)=p :=
 qcj h2 hB₁ hD₁ Fact.out hp2 (qa2 hA hB) (fun _ _ _=>⟨_,rfl⟩)
omit [DecidableEq K] in
lemma qbb {r₁ r₂:RF K}
   (_hr₁ : ¬ ∃ c:K,r₁=RatFunc.C c) (hr₂ : ¬ ∃ c:K,r₂=RatFunc.C c) :
   let r₁₂:RF K:=Polynomial.aeval r₂ r₁.num/Polynomial.aeval r₂ r₁.denom
   max r₁₂.num.natDegree r₁₂.denom.natDegree =
     max r₁.num.natDegree r₁.denom.natDegree*max r₂.num.natDegree r₂.denom.natDegree:=by
 intro r₁₂;have htr₂:Transcendental K r₂:=RatFunc.transcendental_of_ne_C r₂ hr₂
 let e:RF K ≃ₐ[K] IntermediateField.adjoin K ({r₂}:Set (RF K)) :=
   RatFunc.algEquivOfTranscendental r₂ htr₂
 have her₁:(e r₁:RF K)=r₁₂:=by
   have h:=RatFunc.algEquivOfTranscendental_apply r₂ htr₂ r₁
   simpa [e,r₁₂] using h
 have hmem:r₁₂ ∈ IntermediateField.adjoin K ({r₂}:Set (RF K)):=by
   rw [← her₁];exact (e r₁).2
 have hle:IntermediateField.adjoin K ({r₁₂}:Set (RF K)) ≤
     IntermediateField.adjoin K ({r₂}:Set (RF K)) :=
   IntermediateField.adjoin_simple_le_iff.mpr hmem
 let _:Algebra (IntermediateField.adjoin K ({r₁₂}:Set (RF K)))
     (IntermediateField.adjoin K ({r₂}:Set (RF K))) :=
   (IntermediateField.inclusion hle).toRingHom.toAlgebra
 have _:IsScalarTower (IntermediateField.adjoin K ({r₁₂}:Set (RF K)))
     (IntermediateField.adjoin K ({r₂}:Set (RF K))) (RF K) :=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
 have hmul:=Module.finrank_mul_finrank
   (IntermediateField.adjoin K ({r₁₂}:Set (RF K)))
   (IntermediateField.adjoin K ({r₂}:Set (RF K)))
   (RF K)
 rw [RatFunc.finrank_eq_max_natDegree r₁₂,RatFunc.finrank_eq_max_natDegree r₂] at hmul;rw [← hmul];congr 1;rw [← RatFunc.finrank_eq_max_natDegree r₁]
 have h0 : ∀ x:RF K,x ∈ IntermediateField.adjoin K ({r₁}:Set (RF K)) →
     (e x:RF K) ∈ IntermediateField.adjoin K ({r₁₂}:Set (RF K)):=by
   intro x hx
   let φ : RF K →ₐ[K] RF K :=
     (IntermediateField.adjoin K ({r₂}:Set (RF K))).val.comp e.toAlgHom
   have hle':IntermediateField.adjoin K ({r₁}:Set (RF K)) ≤
       IntermediateField.comap φ (IntermediateField.adjoin K ({r₁₂}:Set (RF K))):=by
     rw [IntermediateField.adjoin_simple_le_iff];change (e r₁:RF K) ∈ IntermediateField.adjoin K ({r₁₂}:Set (RF K));rw [her₁];exact IntermediateField.mem_adjoin_simple_self K r₁₂
   exact hle' hx
 have h1 : ∀ (y:RF K) (hy:y ∈ IntermediateField.adjoin K ({r₁₂}:Set (RF K))),e.symm ⟨y,hle hy⟩ ∈ IntermediateField.adjoin K ({r₁}:Set (RF K)):=by
   intro y hy;let ψ : IntermediateField.adjoin K ({r₂}:Set (RF K)) →ₐ[K] RF K:=e.symm.toAlgHom
   have hle':IntermediateField.adjoin K ({r₁₂}:Set (RF K)) ≤
       IntermediateField.map (IntermediateField.adjoin K ({r₂}:Set (RF K))).val
         (IntermediateField.comap ψ (IntermediateField.adjoin K ({r₁}:Set (RF K)))):=by
     rw [IntermediateField.adjoin_simple_le_iff]
     refine ⟨⟨r₁₂,hmem⟩,?_,rfl⟩
     change e.symm ⟨r₁₂,hmem⟩ ∈ IntermediateField.adjoin K ({r₁}:Set (RF K))
     have heq:(⟨r₁₂,hmem⟩:IntermediateField.adjoin K ({r₂}:Set (RF K)))=e r₁ :=
       Subtype.ext her₁.symm
     rw [heq,AlgEquiv.symm_apply_apply];exact IntermediateField.mem_adjoin_simple_self K r₁
   obtain ⟨⟨z,hz2⟩,hz1,hzy⟩:=hle' hy
   have hzeq:(⟨y,hle hy⟩:IntermediateField.adjoin K ({r₂}:Set (RF K)))=⟨z,hz2⟩ :=
     Subtype.ext hzy.symm
   rw [hzeq];exact hz1
 let e₀:IntermediateField.adjoin K ({r₁}:Set (RF K)) ≃+*
     IntermediateField.adjoin K ({r₁₂}:Set (RF K)) :=
   { toFun:=fun x=>⟨(e x.1:RF K),h0 x.1 x.2⟩
     invFun:=fun y=>⟨e.symm ⟨y.1,hle y.2⟩,h1 y.1 y.2⟩
     left_inv:=fun x=>Subtype.ext (by simp)
     right_inv:=fun y=>Subtype.ext
       (congr_arg (fun z:IntermediateField.adjoin K ({r₂}:Set (RF K))=>(z:RF K)) (e.apply_symm_apply ⟨y.1,hle y.2⟩))
     map_mul':=fun x y=>Subtype.ext (by simp)
     map_add':=fun x y=>Subtype.ext (by simp) }
 exact (Algebra.finrank_eq_of_equiv_equiv e₀ e.toRingEquiv (RingHom.ext fun x=>Subtype.ext rfl)).symm
theorem qaZ [IsAlgClosed K] {A₁ B₁ A₂ B₂ A₃ B₃:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (hB₃:B₃≠0) (hD₃:A₃^2-4*B₃≠0) {f:(Pt K A₂ B₂) →+ (Pt K A₃ B₃)} {g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₂ B₂ A₃ B₃ f) (hg:ub A₁ B₁ A₂ B₂ g):deg (f.comp g)=deg f*deg g:=by
 by_cases hf0:f=0
 · subst hf0; simp [tS]
 by_cases hg0:g=0
 · subst hg0; simp [tS]
 obtain ⟨hcomp_ne,hratX⟩ :=
   (tO h2 hB₁ hD₁ hB₂ hD₂ hB₃ hD₃ hf hg).2 hf0 hg0
 rw [deg,if_neg hcomp_ne,deg,if_neg hf0,deg,if_neg hg0,hratX];exact qbb
   (qao h2 hB₂ hD₂ hB₃ hD₃ hf hf0)
   (qao h2 hB₁ hD₁ hB₂ hD₂ hg hg0)
lemma tT [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):deg ((2 : ℤ)•f)=4*deg f:=by
 have heq:(2 : ℤ)•f=((2 : ℤ)•AddMonoidHom.id (Pt K A₂ B₂)).comp f:=by
  ext P; simp [two_zsmul]
 rw [heq,qaZ h2 hB₁ hD₁ hB₂ hD₂ hB₂ hD₂ (qa6 h2 hB₂ hD₂) hf,qbL h2 hB₂ hD₂]
end IsRatHomDef
section ParallelogramAndBilin
variable {K:Type*} [Field K] [DecidableEq K]
omit [DecidableEq K] in
lemma qan {P₁ Q₁ P₂ Q₂:Polynomial K} (h1:IsCoprime P₁ Q₁) (h2:IsCoprime P₂ Q₂) {π : Polynomial K} (hπ : Irreducible π) (hd0 : π ∣ Q₁*Q₂) (hd1 : π ∣ P₁*Q₂+P₂*Q₁) (hd2 : π ∣ P₁*P₂):False:=by
 have hp:Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
 rcases hp.dvd_or_dvd hd0 with hQ1 | hQ2
 · have h3 : ¬ π ∣ P₁:=fun hP1=>hπ.not_isUnit (h1.isUnit_of_dvd' hP1 hQ1);have hP2 : π ∣ P₂:=(hp.dvd_or_dvd hd2).resolve_left h3
   have hP1Q2 : π ∣ P₁*Q₂:=by
     have h:=dvd_sub hd1 (dvd_mul_of_dvd_right hQ1 P₂)
     simpa using h
   have hQ2 : π ∣ Q₂:=(hp.dvd_or_dvd hP1Q2).resolve_left h3;exact hπ.not_isUnit (h2.isUnit_of_dvd' hP2 hQ2)
 · have h0 : ¬ π ∣ P₂:=fun hP2=>hπ.not_isUnit (h2.isUnit_of_dvd' hP2 hQ2);have hP1 : π ∣ P₁:=(hp.dvd_or_dvd hd2).resolve_right h0
   have hP2Q1 : π ∣ P₂*Q₁:=by
     have h:=dvd_sub hd1 (dvd_mul_of_dvd_right hQ2 P₁)
     simpa using h
   have hQ1 : π ∣ Q₁:=(hp.dvd_or_dvd hP2Q1).resolve_left h0;exact hπ.not_isUnit (h1.isUnit_of_dvd' hP1 hQ1)
lemma tR {A₀ A₁ A₂ F₀ F₁ F₂:Polynomial K} (hA0:A₀≠0) (hF0:F₀≠0) (heq1:F₁*A₀=F₀*A₁) (heq2:F₂*A₀=F₀*A₂) (hno : ∀ π : Polynomial K,Irreducible π → π ∣ A₀ → π ∣ A₁ → π ∣ A₂->False) : ∃ G:Polynomial K,G≠0/\F₀=G*A₀/\F₁=G*A₁/\F₂=G*A₂:=by
 set g:=EuclideanDomain.gcd F₀ A₀ with hg_def
 have h6:g≠0:=by
   intro h0;apply hA0;obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_right F₀ A₀;rw [← hg_def,h0,zero_mul] at hc;exact hc
 obtain ⟨f₀,hf₀⟩:=EuclideanDomain.gcd_dvd_left F₀ A₀;obtain ⟨a₀,ha₀⟩:=EuclideanDomain.gcd_dvd_right F₀ A₀;rw [← hg_def] at hf₀ ha₀
 have ha:a₀≠0:=fun h=>hA0 (by rw [ha₀,h,mul_zero])
 have hcop:IsCoprime f₀ a₀:=by
   refine ⟨EuclideanDomain.gcdA F₀ A₀,EuclideanDomain.gcdB F₀ A₀,?_⟩
   have hbez:g=F₀*EuclideanDomain.gcdA F₀ A₀+A₀*EuclideanDomain.gcdB F₀ A₀ :=
     EuclideanDomain.gcd_eq_gcd_ab F₀ A₀
   have hmul:g*(EuclideanDomain.gcdA F₀ A₀*f₀+EuclideanDomain.gcdB F₀ A₀*a₀)=g*1:=by
     calc g*(EuclideanDomain.gcdA F₀ A₀*f₀+EuclideanDomain.gcdB F₀ A₀*a₀)
         = (g*f₀)*EuclideanDomain.gcdA F₀ A₀+(g*a₀)*EuclideanDomain.gcdB F₀ A₀:=by ring
       _=F₀*EuclideanDomain.gcdA F₀ A₀+A₀*EuclideanDomain.gcdB F₀ A₀:=by rw [← hf₀,← ha₀]
       _=g:=hbez.symm
       _=g*1:=(mul_one g).symm
   exact mul_left_cancel₀ h6 hmul
 have h5:a₀ ∣ A₁:=by
   have h1:g*(F₁*a₀)=g*(f₀*A₁):=by
     calc g*(F₁*a₀)=F₁*(g*a₀):=by ring
       _=F₁*A₀:=by rw [← ha₀]
       _=F₀*A₁:=heq1
       _=(g*f₀)*A₁:=by rw [hf₀]
       _=g*(f₀*A₁):=by ring
   have h2:F₁*a₀=f₀*A₁:=mul_left_cancel₀ h6 h1
   exact hcop.symm.dvd_of_dvd_mul_left ⟨F₁,by rw [← h2,mul_comm]⟩
 have h4:a₀ ∣ A₂:=by
   have h1:g*(F₂*a₀)=g*(f₀*A₂):=by
     calc g*(F₂*a₀)=F₂*(g*a₀):=by ring
       _=F₂*A₀:=by rw [← ha₀]
       _=F₀*A₂:=heq2
       _=(g*f₀)*A₂:=by rw [hf₀]
       _=g*(f₀*A₂):=by ring
   have h2:F₂*a₀=f₀*A₂:=mul_left_cancel₀ h6 h1
   exact hcop.symm.dvd_of_dvd_mul_left ⟨F₂,by rw [← h2,mul_comm]⟩
 have h8:IsUnit a₀:=by
   by_contra hnu
   obtain ⟨π,hπ_irred,hπ_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu ha
   exact hno π hπ_irred (dvd_trans hπ_dvd ⟨g,by rw [ha₀,mul_comm]⟩)
     (dvd_trans hπ_dvd h5) (dvd_trans hπ_dvd h4)
 obtain ⟨u,hu⟩:=h8;let G:Polynomial K:=f₀*(u⁻¹ : (Polynomial K)ˣ).val
 have h3:F₀=G*A₀:=by
   dsimp [G];rw [hf₀,ha₀]
   have h9:(u⁻¹ : (Polynomial K)ˣ).val*a₀=1:=by
     rw [← hu];exact Units.inv_mul u
   calc g*f₀=g*f₀*1:=(mul_one _).symm
     _=g*f₀*((u⁻¹ : (Polynomial K)ˣ).val*a₀):=by rw [h9]
     _=f₀*(u⁻¹ : (Polynomial K)ˣ).val*(g*a₀):=by ring
 have hG_ne:G≠0:=fun h0=>hF0 (by rw [h3,h0,zero_mul])
 have hd:F₁=G*A₁:=by
   have h:F₁*A₀=(G*A₁)*A₀:=by
     rw [heq1,h3]; ring
   exact mul_right_cancel₀ hA0 h
 have hb:F₂=G*A₂:=by
   have h:F₂*A₀=(G*A₂)*A₀:=by
     rw [heq2,h3]; ring
   exact mul_right_cancel₀ hA0 h
 exact ⟨G,hG_ne,h3,hd,hb⟩
omit [DecidableEq K] in
lemma qb8 {P₁ Q₁ P₂ Q₂:Polynomial K} (hP1:P₁≠0) (hQ1:Q₁≠0) (hP2:P₂≠0) (hQ2:Q₂≠0):max P₁.natDegree Q₁.natDegree+max P₂.natDegree Q₂.natDegree<=max (Q₁*Q₂).natDegree (max (P₁*Q₂+P₂*Q₁).natDegree (P₁*P₂).natDegree):=by
 have hd0:(Q₁*Q₂).natDegree=Q₁.natDegree+Q₂.natDegree :=
   Polynomial.natDegree_mul hQ1 hQ2
 have hd2:(P₁*P₂).natDegree=P₁.natDegree+P₂.natDegree :=
   Polynomial.natDegree_mul hP1 hP2
 have hd1a:(P₁*Q₂).natDegree=P₁.natDegree+Q₂.natDegree :=
   Polynomial.natDegree_mul hP1 hQ2
 have hd1b:(P₂*Q₁).natDegree=P₂.natDegree+Q₁.natDegree :=
   Polynomial.natDegree_mul hP2 hQ1
 rcases le_or_gt P₁.natDegree Q₁.natDegree with h1 | h1
 · rcases le_or_gt P₂.natDegree Q₂.natDegree with h2 | h2
   · rw [max_eq_right h1,max_eq_right h2,← hd0];exact le_max_left _ _
   · rw [max_eq_right h1,max_eq_left h2.le]
     have hlt:(P₁*Q₂).natDegree < (P₂*Q₁).natDegree:=by omega
     have hmid:(P₁*Q₂+P₂*Q₁).natDegree=Q₁.natDegree+P₂.natDegree:=by
       rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,hd1b,add_comm]
     rw [← hmid];exact le_trans (le_max_left _ _) (le_max_right _ _)
 · rcases le_or_gt P₂.natDegree Q₂.natDegree with h2 | h2
   · rw [max_eq_left h1.le,max_eq_right h2]
     have hlt:(P₂*Q₁).natDegree < (P₁*Q₂).natDegree:=by omega
     have hmid:(P₁*Q₂+P₂*Q₁).natDegree=P₁.natDegree+Q₂.natDegree:=by
       rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,hd1a]
     rw [← hmid];exact le_trans (le_max_left _ _) (le_max_right _ _)
   · rw [max_eq_left h1.le,max_eq_left h2.le,← hd2];exact le_trans (le_max_right _ _) (le_max_right _ _)
omit [DecidableEq K] in
lemma qbX {A₂ B₂ x₁ y₁ x₂ y₂:K}
   (hy1:y₁^2=x₁^3+A₂*x₁^2+B₂*x₁)
   (hy2:y₂^2=x₂^3+A₂*x₂^2+B₂*x₂)
   (hx:x₁≠x₂) :
   let xP:=((y₁-y₂)/(x₁-x₂))^2-A₂-x₁-x₂;let xM:=((y₁+y₂)/(x₁-x₂))^2-A₂-x₁-x₂
   xP+xM=(2*(x₁*x₂+B₂)*(x₁+x₂)+4*A₂*x₁*x₂)/(x₁-x₂)^2 ∧
     xP*xM=(x₁*x₂-B₂)^2/(x₁-x₂)^2:=by
 intro xP xM;have hdx:x₁-x₂≠0:=sub_ne_zero.mpr hx
 constructor
 · dsimp [xP,xM];field_simp [hdx];linear_combination 2*hy1+2*hy2
 · dsimp [xP,xM]
   have hsum:(y₁-y₂)^2-(A₂+x₁+x₂)*(x₁-x₂)^2 =
       (x₁*x₂+B₂)*(x₁+x₂)+2*A₂*x₁*x₂-2*y₁*y₂:=by
     linear_combination hy1+hy2
   have hdiff:(y₁+y₂)^2-(A₂+x₁+x₂)*(x₁-x₂)^2 =
       (x₁*x₂+B₂)*(x₁+x₂)+2*A₂*x₁*x₂+2*y₁*y₂:=by
     linear_combination hy1+hy2
   have h1:((y₁-y₂)/(x₁-x₂))^2-A₂-x₁-x₂ =
       ((x₁*x₂+B₂)*(x₁+x₂)+2*A₂*x₁*x₂-2*y₁*y₂)/(x₁-x₂)^2:=by
     field_simp [hdx];linear_combination hsum
   have h2:((y₁+y₂)/(x₁-x₂))^2-A₂-x₁-x₂ =
       ((x₁*x₂+B₂)*(x₁+x₂)+2*A₂*x₁*x₂+2*y₁*y₂)/(x₁-x₂)^2:=by
     field_simp [hdx];linear_combination hdiff
   rw [h1,h2];field_simp [hdx]
   have hy12:y₁^2*y₂^2 =
       (x₁^3+A₂*x₁^2+B₂*x₁)*(x₂^3+A₂*x₂^2+B₂*x₂):=by
     rw [hy1,hy2]
   linear_combination -4*hy12
lemma qac [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):deg (f+g)+deg (f-g)<=2*deg f+2*deg g:=by
 by_cases hf0:f=0
 · subst hf0;simp [tS,qbO h2 hB₁ hD₁ hg];omega
 by_cases hg0:g=0
 · subst hg0;simp [tS];omega
 by_cases hfg:f=g
 · subst hfg;have h2f:f+f=(2 : ℤ)•f:=(two_zsmul f).symm;rw [h2f,sub_self,tS,tT h2 hB₁ hD₁ hB₂ hD₂ hf];omega
 by_cases hfng:f = -g
 · subst hfng
   have h2g:(-g)-g = -((2 : ℤ)•g):=by
     rw [two_zsmul]; abel
   rw [neg_add_cancel,tS,h2g,qbO h2 hB₁ hD₁ (ue h2 hB₁ hD₁ hB₂ hD₂ 2 hg),tT h2 hB₁ hD₁ hB₂ hD₂ hg,qbO h2 hB₁ hD₁ hg];omega
 have hb:f+g≠0:=by
   intro h0;exact hfng (eq_neg_of_add_eq_zero_left h0)
 have hc:f-g≠0:=sub_ne_zero.mpr hfg;have hd:ub A₁ B₁ A₂ B₂ (f+g):=uU h2 hB₁ hD₁ hB₂ hD₂ hf hg;have he:ub A₁ B₁ A₂ B₂ (f-g):=uD h2 hB₁ hD₁ hB₂ hD₂ hf hg
 have hrne:ratX f≠ratX g :=
   tA h2 hB₁ hD₁ hf hg hf0 hg0 hfg hfng
 let r₁:=ratX f;let r₂:=ratX g;let rP:=ratX (f+g);let rM:=ratX (f-g);let p₁:=r₁.num;let q₁:=r₁.denom;let p₂:=r₂.num;let q₂:=r₂.denom;let PP:=rP.num;let QP:=rP.denom;let PM:=rM.num;let QM:=rM.denom;let F₀:Polynomial K:=(p₁*q₂-p₂*q₁)^2
 let F₁:Polynomial K:=Polynomial.C 2*(p₁*p₂+Polynomial.C B₂*q₁*q₂) *
     (p₁*q₂+p₂*q₁)+Polynomial.C (4*A₂)*p₁*p₂*q₁*q₂
 let F₂:Polynomial K:=(p₁*p₂-Polynomial.C B₂*q₁*q₂)^2
 have hk:F₀≠0:=by
   refine pow_ne_zero 2 ?_
   intro h0;apply hrne;have hmul:p₁*q₂=p₂*q₁:=sub_eq_zero.mp h0;change r₁=r₂;rw [← RatFunc.num_div_denom r₁,← RatFunc.num_div_denom r₂]
   change algebraMap K[X] (RF K) p₁/algebraMap K[X] (RF K) q₁ =
     algebraMap K[X] (RF K) p₂/algebraMap K[X] (RF K) q₂
   rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero r₁.denom_ne_zero) (RatFunc.algebraMap_ne_zero r₂.denom_ne_zero),← map_mul,← map_mul,hmul]
 obtain ⟨Badf,hBadf,hfev⟩:=uh h2 hB₁ hD₁ hf0 hf;obtain ⟨Badg,hBadg,hgev⟩:=uh h2 hB₁ hD₁ hg0 hg;obtain ⟨BadP,hBadP,hPev⟩:=uh h2 hB₁ hD₁ hb hd;obtain ⟨BadM,hBadM,hMev⟩:=uh h2 hB₁ hD₁ hc he;let BadAll:Set K:=Badf ∪ Badg ∪ BadP ∪ BadM ∪ {x:K | F₀.eval x=0}
 have hi:BadAll.Finite :=
   (((hBadf.union hBadg).union hBadP).union hBadM).union (ug F₀ hk)
 have hj:F₁*(QP*QM)=F₀*(PP*QM+PM*QP) ∧
     F₂*(QP*QM)=F₀*(PP*PM):=by
   have hu : ∀ X:K,X ∉ BadAll →
       (F₁*(QP*QM)-F₀*(PP*QM+PM*QP)).eval X=0 ∧
       (F₂*(QP*QM)-F₀*(PP*PM)).eval X=0:=by
     intro X hX;simp only [BadAll,Set.mem_union,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨⟨⟨hXf,hXg⟩,hXP⟩,hXM⟩,hF0X⟩:=hX;obtain ⟨Y,hN⟩:=ul h2 hB₁ hD₁ X;obtain ⟨hq1X,_,hfN,hfEq⟩:=hfev X Y hN hXf;obtain ⟨hq2X,_,hgN,hgEq⟩:=hgev X Y hN hXg;obtain ⟨hQPX,_,_,hPEq⟩:=hPev X Y hN hXP;obtain ⟨hQMX,_,_,hMEq⟩:=hMev X Y hN hXM
     have h6:p₁.eval X*q₂.eval X-p₂.eval X*q₁.eval X≠0:=by
       intro h0;apply hF0X;simp [F₀,h0]
     have hxne:ua X r₁≠ua X r₂:=by
       intro heq;apply h6;have:=(div_eq_div_iff hq1X hq2X).mp heq;exact sub_eq_zero.mpr this
     have hy1:(Y*ua X (ratY f))^2 =
         (ua X r₁)^3+A₂*(ua X r₁)^2+B₂*(ua X r₁) :=
       (curveAB_nonsingular_iff h2 hB₂ hD₂ _ _).mp hfN
     have hy2:(Y*ua X (ratY g))^2 =
         (ua X r₂)^3+A₂*(ua X r₂)^2+B₂*(ua X r₂) :=
       (curveAB_nonsingular_iff h2 hB₂ hD₂ _ _).mp hgN
     have hxP:ua X rP =
         ((Y*ua X (ratY f)-Y*ua X (ratY g))/(ua X r₁-ua X r₂))^2 -
           A₂-ua X r₁-ua X r₂:=by
       have hsum:(f+g) (.some X Y hN)=f (.some X Y hN)+g (.some X Y hN):=rfl;rw [hPEq,hfEq,hgEq,Affine.Point.add_of_X_ne hxne] at hsum;have hinj:=(Affine.Point.some.inj hsum).1;rw [hinj,Affine.addX,Affine.slope_of_X_ne hxne];simp [curveAB]
     have hxM:ua X rM =
         ((Y*ua X (ratY f)+Y*ua X (ratY g))/(ua X r₁-ua X r₂))^2 -
           A₂-ua X r₁-ua X r₂:=by
       have hsub:(f-g) (.some X Y hN)=f (.some X Y hN) + -(g (.some X Y hN)):=by
         change f (.some X Y hN)-g (.some X Y hN)=_;rw [sub_eq_add_neg]
       rw [hMEq,hfEq,hgEq,Affine.Point.neg_some,Affine.Point.add_of_X_ne hxne] at hsub;have hinj:=(Affine.Point.some.inj hsub).1;rw [hinj,Affine.addX,Affine.slope_of_X_ne hxne,curveAB_negY];simp [curveAB,sub_neg_eq_add]
     obtain ⟨hsum_eq,hprod_eq⟩:=qbX hy1 hy2 hxne;rw [← hxP,← hxM] at hsum_eq hprod_eq
     have hh:F₀.eval X=(p₁.eval X*q₂.eval X-p₂.eval X*q₁.eval X)^2:=by
       simp [F₀]
     have hq:F₁.eval X =
         2*(p₁.eval X*p₂.eval X+B₂*q₁.eval X*q₂.eval X) *
           (p₁.eval X*q₂.eval X+p₂.eval X*q₁.eval X) +
         4*A₂*p₁.eval X*p₂.eval X*q₁.eval X*q₂.eval X:=by
       simp [F₁]
     have hn:F₂.eval X=(p₁.eval X*p₂.eval X-B₂*q₁.eval X*q₂.eval X)^2:=by
       simp [F₂]
     have hr:F₁.eval X/F₀.eval X=ua X rP+ua X rM:=by
       rw [hsum_eq,hq,hh];set a₁:=p₁.eval X;set b₁:=q₁.eval X;set a₂:=p₂.eval X;set b₂:=q₂.eval X
       change (2*(a₁*a₂+B₂*b₁*b₂)*(a₁*b₂+a₂*b₁)+4*A₂*a₁*a₂*b₁*b₂)/(a₁*b₂-a₂*b₁)^2 =
         (2*((a₁/b₁)*(a₂/b₂)+B₂)*(a₁/b₁+a₂/b₂)+4*A₂*(a₁/b₁)*(a₂/b₂))/(a₁/b₁-a₂/b₂)^2
       have hdx:a₁/b₁-a₂/b₂≠0:=sub_ne_zero.mpr hxne;have hdiff_ne':a₁*b₂-a₂*b₁≠0:=h6
       have hsub:a₁/b₁-a₂/b₂=(a₁*b₂-a₂*b₁)/(b₁*b₂):=by
         field_simp [hq1X,hq2X]
       rw [hsub];field_simp [hq1X,hq2X,hdiff_ne']
     have ho:F₂.eval X/F₀.eval X=ua X rP*ua X rM:=by
       rw [hprod_eq,hn,hh];set a₁:=p₁.eval X;set b₁:=q₁.eval X;set a₂:=p₂.eval X;set b₂:=q₂.eval X
       change (a₁*a₂-B₂*b₁*b₂)^2/(a₁*b₂-a₂*b₁)^2 =
         ((a₁/b₁)*(a₂/b₂)-B₂)^2/(a₁/b₁-a₂/b₂)^2
       have hdiff_ne':a₁*b₂-a₂*b₁≠0:=h6
       have hsub:a₁/b₁-a₂/b₂=(a₁*b₂-a₂*b₁)/(b₁*b₂):=by
         field_simp [hq1X,hq2X]
       rw [hsub];field_simp [hq1X,hq2X,hdiff_ne']
     constructor
     · simp only [eval_sub,eval_mul,eval_add,sub_eq_zero];have h:F₁.eval X/F₀.eval X=PP.eval X/QP.eval X+PM.eval X/QM.eval X:=hr;have hQPX':QP.eval X≠0:=hQPX;have hQMX':QM.eval X≠0:=hQMX
       have h2':F₁.eval X*(QP.eval X*QM.eval X) =
           F₀.eval X*(PP.eval X*QM.eval X+PM.eval X*QP.eval X):=by
         rw [div_add_div _ _ hQPX' hQMX',div_eq_div_iff hF0X (mul_ne_zero hQPX' hQMX')] at h;linear_combination h
       exact h2'
     · simp only [eval_sub,eval_mul,sub_eq_zero];have h:F₂.eval X/F₀.eval X=(PP.eval X/QP.eval X)*(PM.eval X/QM.eval X):=ho;have hQPX':QP.eval X≠0:=hQPX;have hQMX':QM.eval X≠0:=hQMX
       have h2':F₂.eval X*(QP.eval X*QM.eval X)=F₀.eval X*(PP.eval X*PM.eval X):=by
         rw [div_mul_div_comm,div_eq_div_iff hF0X (mul_ne_zero hQPX' hQMX')] at h;linear_combination h
       exact h2'
   constructor
   · exact sub_eq_zero.mp (ut _ BadAll hi fun X hX=>(hu X hX).1)
   · exact sub_eq_zero.mp (ut _ BadAll hi fun X hX=>(hu X hX).2)
 have hG:QP*QM≠0:=mul_ne_zero rP.denom_ne_zero rM.denom_ne_zero;obtain ⟨G,hG_ne,hG0,hG1,hG2⟩:=tR hG hk
   hj.1 hj.2 (fun π hπ hd0 hd1 hd2=>qan (RatFunc.isCoprime_num_denom rP) (RatFunc.isCoprime_num_denom rM) hπ hd0 hd1 hd2)
 have hC:PP≠0:=RatFunc.num_ne_zero (qbv h2 hB₁ hD₁ hB₂ hD₂ hd hb);have hD:PM≠0:=RatFunc.num_ne_zero (qbv h2 hB₁ hD₁ hB₂ hD₂ he hc)
 have h3 : ∀ A:Polynomial K,A.natDegree<=(G*A).natDegree:=by
   intro A
   by_cases hA:A=0
   · simp [hA]
   · rw [Polynomial.natDegree_mul hG_ne hA];omega
 have hH:(QP*QM).natDegree<=F₀.natDegree:=by rw [hG0]; exact h3 _
 have hF:(PP*QM+PM*QP).natDegree<=F₁.natDegree:=by rw [hG1]; exact h3 _
 have hE:(PP*PM).natDegree<=F₂.natDegree:=by rw [hG2]; exact h3 _
 let d₁:=max p₁.natDegree q₁.natDegree;let d₂:=max p₂.natDegree q₂.natDegree;have h5:p₁.natDegree<=d₁:=le_max_left _ _;have h8:q₁.natDegree<=d₁:=le_max_right _ _;have h9:p₂.natDegree<=d₂:=le_max_left _ _;have h4:q₂.natDegree<=d₂:=le_max_right _ _
 have ht:F₀.natDegree<=2*d₁+2*d₂:=by
   have h1:(p₁*q₂).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_mul_le) (add_le_add h5 h4)
   have h2':(p₂*q₁).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_mul_le) (by linarith)
   have hsub:(p₁*q₂-p₂*q₁).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2')
   have hpow:=Polynomial.natDegree_pow_le (p:=p₁*q₂-p₂*q₁) (n:=2);dsimp [F₀]; omega
 have hp:F₂.natDegree<=2*d₁+2*d₂:=by
   have h1:(p₁*p₂).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_mul_le) (add_le_add h5 h9)
   have h2':(Polynomial.C B₂*q₁*q₂).natDegree<=d₁+d₂:=by
     have ha:(Polynomial.C B₂*q₁).natDegree<=d₁ :=
       le_trans (Polynomial.natDegree_C_mul_le B₂ q₁) h8
     exact le_trans (Polynomial.natDegree_mul_le) (add_le_add ha h4)
   have hsub:(p₁*p₂-Polynomial.C B₂*q₁*q₂).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2')
   have hpow:=Polynomial.natDegree_pow_le (p:=p₁*p₂-Polynomial.C B₂*q₁*q₂) (n:=2);dsimp [F₂]; omega
 have hs:F₁.natDegree<=2*d₁+2*d₂:=by
   have ha1:(p₁*p₂).natDegree<=d₁+d₂ :=
     le_trans Polynomial.natDegree_mul_le (add_le_add h5 h9)
   have ha2:(Polynomial.C B₂*q₁*q₂).natDegree<=d₁+d₂:=by
     exact le_trans Polynomial.natDegree_mul_le
       (add_le_add (le_trans (Polynomial.natDegree_C_mul_le B₂ q₁) h8) h4)
   have hm:(Polynomial.C 2*(p₁*p₂+Polynomial.C B₂*q₁*q₂)).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_C_mul_le 2 _)
       (le_trans (Polynomial.natDegree_add_le _ _) (max_le ha1 ha2))
   have hl:(p₁*q₂+p₂*q₁).natDegree<=d₁+d₂ :=
     le_trans (Polynomial.natDegree_add_le _ _)
       (max_le (le_trans Polynomial.natDegree_mul_le (add_le_add h5 h4))
         (le_trans Polynomial.natDegree_mul_le (by linarith)))
   have hw:(Polynomial.C 2*(p₁*p₂+Polynomial.C B₂*q₁*q₂) *
       (p₁*q₂+p₂*q₁)).natDegree<=2*d₁+2*d₂:=by
     have:=le_trans Polynomial.natDegree_mul_le (add_le_add hm hl);omega
   have hv:(Polynomial.C (4*A₂)*p₁*p₂*q₁*q₂).natDegree<=2*d₁+2*d₂:=by
     have t1:(Polynomial.C (4*A₂)*p₁).natDegree<=d₁ :=
       le_trans (Polynomial.natDegree_C_mul_le _ _) h5
     have t2:(Polynomial.C (4*A₂)*p₁*p₂).natDegree<=d₁+d₂ :=
       le_trans Polynomial.natDegree_mul_le (add_le_add t1 h9)
     have t3:(Polynomial.C (4*A₂)*p₁*p₂*q₁).natDegree<=d₁+d₂+d₁ :=
       le_trans Polynomial.natDegree_mul_le (add_le_add t2 h8)
     have t4:(Polynomial.C (4*A₂)*p₁*p₂*q₁*q₂).natDegree<=d₁+d₂+d₁+d₂ :=
       le_trans Polynomial.natDegree_mul_le (add_le_add t3 h4)
     omega
   exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hw hv)
 have hmain:=qb8 hC rP.denom_ne_zero hD rM.denom_ne_zero
 have hx:deg (f+g)=max PP.natDegree QP.natDegree:=by rw [deg,if_neg hb]
 have hy:deg (f-g)=max PM.natDegree QM.natDegree:=by rw [deg,if_neg hc]
 have hB:deg f=d₁:=by rw [deg,if_neg hf0]
 have hz:deg g=d₂:=by rw [deg,if_neg hg0]
 rw [hx,hy,hB,hz];exact le_trans hmain (max_le (le_trans hH ht) (max_le (le_trans hF hs) (le_trans hE hp)))
theorem tc [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):deg (f+g)+deg (f-g)=2*deg f+2*deg g:=by
 have hle1:=qac h2 hB₁ hD₁ hB₂ hD₂ hf hg;have hle2:=qac h2 hB₁ hD₁ hB₂ hD₂
  (uU h2 hB₁ hD₁ hB₂ hD₂ hf hg)
  (uD h2 hB₁ hD₁ hB₂ hD₂ hf hg)
 have hadd:(f+g)+(f-g)=(2 : ℤ)•f:=by rw [two_zsmul]; abel
 have hsub:(f+g)-(f-g)=(2 : ℤ)•g:=by rw [two_zsmul]; abel
 rw [hadd,hsub,tT h2 hB₁ hD₁ hB₂ hD₂ hf,tT h2 hB₁ hD₁ hB₂ hD₂ hg] at hle2;omega
noncomputable def uy {A₁ B₁ A₂ B₂:K} (f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) : ℤ :=
 (deg (f+g) : ℤ)-(deg f : ℤ)-(deg g : ℤ)
lemma uS {A₁ B₁ A₂ B₂:K} (f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)):uy f g=uy g f:=by
 simp only [uy,add_comm];ring
lemma qaf {A₁ B₁ A₂ B₂:K} (g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)):uy 0 g=0:=by
 simp [uy,tS]
lemma qa0 [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):uy f f=2*(deg f : ℤ):=by
 have h2f:f+f=(2 : ℤ)•f:=(two_zsmul f).symm;rw [uy,h2f,tT h2 hB₁ hD₁ hB₂ hD₂ hf];push_cast;ring
lemma tl [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g h:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g) (hh:ub A₁ B₁ A₂ B₂ h):uy (f+g) h=uy f h+uy g h:=by
 have hfh:=uU h2 hB₁ hD₁ hB₂ hD₂ hf hh;have hgh:=uU h2 hB₁ hD₁ hB₂ hD₂ hg hh;have hfgm:=uD h2 hB₁ hD₁ hB₂ hD₂ hf hg;have hp1:=congr_arg (Nat.cast (R := ℤ)) (tc h2 hB₁ hD₁ hB₂ hD₂ hfh hg);have hp2:=congr_arg (Nat.cast (R := ℤ)) (tc h2 hB₁ hD₁ hB₂ hD₂ hgh hf);have hp3:=congr_arg (Nat.cast (R := ℤ)) (tc h2 hB₁ hD₁ hB₂ hD₂ hfgm hh);have hp4:=congr_arg (Nat.cast (R := ℤ)) (tc h2 hB₁ hD₁ hB₂ hD₂ hf hg)
 have he1:(f+h)+g=(f+g)+h:=by abel
 have he2:(f+h)-g=(f-g)+h:=by abel
 have he3:(g+h)+f=(f+g)+h:=by abel
 have he4:(g+h)-f = -((f-g)-h):=by abel
 rw [he1,he2] at hp1;rw [he3,he4,qbO h2 hB₁ hD₁ (uD h2 hB₁ hD₁ hB₂ hD₂ hfgm hh)] at hp2;push_cast at hp1 hp2 hp3 hp4;simp only [uy];linarith
lemma qb7 [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g h:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g) (hh:ub A₁ B₁ A₂ B₂ h):uy f (g+h)=uy f g+uy f h:=by
 rw [uS f (g+h),tl h2 hB₁ hD₁ hB₂ hD₂ hg hh hf,uS,uS h f]
lemma qbf [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):uy (-f) g = -uy f g:=by
 have h:=tl h2 hB₁ hD₁ hB₂ hD₂ (qai hf) hf hg;rw [neg_add_cancel,qaf] at h;linarith
lemma qbY [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g h:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g) (hh:ub A₁ B₁ A₂ B₂ h):uy (f-g) h=uy f h-uy g h:=by
 rw [sub_eq_add_neg,tl h2 hB₁ hD₁ hB₂ hD₂ hf (qai hg) hh,qbf h2 hB₁ hD₁ hB₂ hD₂ hg hh,sub_eq_add_neg]
lemma tH [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {f g h:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g) (hh:ub A₁ B₁ A₂ B₂ h):uy f (g-h)=uy f g-uy f h:=by
 rw [uS,qbY h2 hB₁ hD₁ hB₂ hD₂ hg hh hf,uS,uS h f]
lemma qb0 [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (n : ℕ) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):uy (n•f) g=(n : ℤ)*uy f g:=by
 induction n with
 | zero=>simp [qaf]
 | succ k ih =>
   rw [succ_nsmul,tl h2 hB₁ hD₁ hB₂ hD₂ (tN h2 hB₁ hD₁ hB₂ hD₂ k hf) hf hg,ih];push_cast;ring
lemma uI [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (n : ℤ) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):uy (n•f) g=n*uy f g:=by
 cases n with
 | ofNat k =>
   simpa using qb0 h2 hB₁ hD₁ hB₂ hD₂ k hf hg
 | negSucc k =>
   rw [negSucc_zsmul,qbf h2 hB₁ hD₁ hB₂ hD₂ (tN h2 hB₁ hD₁ hB₂ hD₂ (k+1) hf) hg,qb0 h2 hB₁ hD₁ hB₂ hD₂ (k+1) hf hg];have:(Int.negSucc k : ℤ) = -((k+1 : ℕ) : ℤ):=rfl;rw [this];ring
lemma up [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (n : ℤ) {f g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (hg:ub A₁ B₁ A₂ B₂ g):uy f (n•g)=n*uy f g:=by
 rw [uS,uI h2 hB₁ hD₁ hB₂ hD₂ n hg hf,uS]
lemma qbe [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {ι : Type*} (s:Finset ι) (f : ι → (Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (g:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (hf : ∀ i ∈ s,ub A₁ B₁ A₂ B₂ (f i)) (hg:ub A₁ B₁ A₂ B₂ g):uy (∑ i ∈ s,f i) g = ∑ i ∈ s,uy (f i) g:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [qaf]
 | insert a s ha ih =>
   rw [Finset.sum_insert ha,Finset.sum_insert ha,tl h2 hB₁ hD₁ hB₂ hD₂ (hf a (Finset.mem_insert_self a s))
       (qb2 h2 hB₁ hD₁ hB₂ hD₂ s f fun i hi=>hf i (Finset.mem_insert_of_mem hi)) hg,ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)]
lemma qbM [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {ι : Type*} (s:Finset ι) (f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (g : ι → (Pt K A₁ B₁) →+ (Pt K A₂ B₂)) (hf:ub A₁ B₁ A₂ B₂ f) (hg : ∀ i ∈ s,ub A₁ B₁ A₂ B₂ (g i)):uy f (∑ i ∈ s,g i) = ∑ i ∈ s,uy f (g i):=by
 rw [uS,qbe h2 hB₁ hD₁ hB₂ hD₂ s g f hg hf];exact Finset.sum_congr rfl fun i _=>uS (g i) f
lemma qbg [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) (n : ℤ) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f):(deg (n•f) : ℤ)=n^2*(deg f : ℤ):=by
 have h1:=qa0 h2 hB₁ hD₁ hB₂ hD₂ (ue h2 hB₁ hD₁ hB₂ hD₂ n hf);rw [uI h2 hB₁ hD₁ hB₂ hD₂ n hf (ue h2 hB₁ hD₁ hB₂ hD₂ n hf),up h2 hB₁ hD₁ hB₂ hD₂ n hf hf,qa0 h2 hB₁ hD₁ hB₂ hD₂ hf] at h1;linarith
lemma qb1 [IsAlgClosed K] {A₁ B₁ A₂ B₂:K} (h2:(2:K)≠0) (hB₁:B₁≠0) (hD₁:A₁^2-4*B₁≠0) (hB₂:B₂≠0) (hD₂:A₂^2-4*B₂≠0) {n : ℤ} (hn:n≠0) {f:(Pt K A₁ B₁) →+ (Pt K A₂ B₂)} (hf:ub A₁ B₁ A₂ B₂ f) (h0:n•f=0):f=0:=by
 have hd:=qbg h2 hB₁ hD₁ hB₂ hD₂ n hf;rw [h0,tS,Nat.cast_zero] at hd
 have hdeg0:(deg f : ℤ)=0:=by
   rcases mul_eq_zero.mp hd.symm with h | h
   · exact absurd (sq_eq_zero_iff.mp h) hn
   · exact h
 exact (qad h2 hB₁ hD₁ hB₂ hD₂ hf).mp (Int.ofNat_eq_zero.mp hdeg0)
end ParallelogramAndBilin
section TwoIsogenyFactoring
variable {K:Type*} [Field K] [DecidableEq K]
def ux (A B A' B':K) (φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point):Prop :=
 ∃ (c₁ c₂:K),c₁≠0/\c₂≠0 ∧
  ∀ (X Y:K) (h:(curveAB K A B).toAffine.Nonsingular X Y),X≠0 →
   ∃ h':(curveAB K A' B').toAffine.Nonsingular
    (c₁*(X+A+B/X)) (c₂*Y*(1-B/X^2)),φ (.some X Y h) = .some (c₁*(X+A+B/X)) (c₂*Y*(1-B/X^2)) h'
lemma qbq {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) {X Y:K} (h:(curveAB K A B).toAffine.Nonsingular X Y) (hX:X≠0) : ∃ h':(curveAB K A B).toAffine.Nonsingular (B/X) (-B*Y/X^2),Affine.Point.some X Y h+pt00 A B hB = .some (B/X) (-B*Y/X^2) h':=by
 have hY2:Y^2=X^3+A*X^2+B*X:=(curveAB_nonsingular_iff h2 hB hD X Y).mp h;have hns:=Affine.nonsingular_add h (uA hB)
  (fun hxy=>hX hxy.1)
 have hEq:Affine.Point.some X Y h+pt00 A B hB = .some _ _ hns :=
  Affine.Point.add_of_X_ne hX
 have h0:(curveAB K A B).toAffine.slope X 0 Y 0=Y/X:=by
  rw [Affine.slope_of_X_ne hX,sub_zero,sub_zero]
 have h1:(curveAB K A B).toAffine.addX X 0 ((curveAB K A B).toAffine.slope X 0 Y 0) =
   B/X:=by
  rw [h0,Affine.addX];simp only [curveAB,zero_mul,add_zero,sub_zero];rw [div_pow,hY2];field_simp [hX];ring
 have haddY:(curveAB K A B).toAffine.addY X 0 Y ((curveAB K A B).toAffine.slope X 0 Y 0) =
   -B*Y/X^2:=by
  rw [Affine.addY,curveAB_negY,Affine.negAddY,h1,h0];field_simp [hX];ring
 exact uc hns hEq h1 haddY
lemma uB {A B A' B':K} {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ):ub A B A' B' φ := by
 obtain ⟨c₁,c₂,_,_,hform⟩:=hφ;right;let p:Polynomial K:=Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B);let q:Polynomial K:=Polynomial.X;let u:Polynomial K:=Polynomial.C c₂*(Polynomial.X^2-Polynomial.C B);let v:Polynomial K:=Polynomial.X^2
 refine ⟨p,q,u,v,Polynomial.X_ne_zero,pow_ne_zero 2 Polynomial.X_ne_zero,?_⟩
 intro X Y h hqX _
 have hX:X≠0:=by simpa [q] using hqX
 obtain ⟨h',hEq⟩:=hform X Y h hX
 have hx:c₁*(X+A+B/X)=p.eval X/q.eval X:=by
  simp only [p,q,eval_mul,eval_add,eval_pow,eval_C,eval_X];field_simp [hX]
 have hy:c₂*Y*(1-B/X^2)=Y*(u.eval X/v.eval X):=by
  simp only [u,v,eval_mul,eval_sub,eval_pow,eval_C,eval_X];field_simp [hX]
 exact uc h' hEq hx hy
lemma qaV [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ) : φ ≠ 0:=by
 obtain ⟨_,_,_,_,hform⟩:=hφ;intro h0;obtain ⟨Y,hN⟩:=ul h2 hB hD 1;obtain ⟨h',hEq⟩:=hform 1 Y hN one_ne_zero;have hpt:=congr_arg (fun g:(Pt K A B) →+ _=>g (.some 1 Y hN)) h0;rw [hEq] at hpt;exact Affine.Point.some_ne_zero h' hpt
lemma tz [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ):deg φ = 2:=by
 have hφ0:=qaV h2 hB hD hφ;obtain ⟨c₁,c₂,hc₁,_,hform⟩:=hφ;let p:Polynomial K:=Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B);let q:Polynomial K:=Polynomial.X;let u:Polynomial K:=Polynomial.C c₂*(Polynomial.X^2-Polynomial.C B);let v:Polynomial K:=Polynomial.X^2
 have hR:=(uo h2 hB hD hφ0
   (p:=p) (q:=q) (u:=u) (v:=v)
   Polynomial.X_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
   (fun X Y h hqX _=>by
     have hX:X≠0:=by simpa [q] using hqX
     obtain ⟨h',hEq⟩:=hform X Y h hX
     have hx:c₁*(X+A+B/X)=p.eval X/q.eval X:=by
       simp only [p,q,eval_mul,eval_add,eval_pow,eval_C,eval_X];field_simp [hX]
     have hy:c₂*Y*(1-B/X^2)=Y*(u.eval X/v.eval X):=by
       simp only [u,v,eval_mul,eval_sub,eval_pow,eval_C,eval_X];field_simp [hX]
     exact uc h' hEq hx hy)).1
 have hcop:IsCoprime p q:=by
   let c:=(c₁*B)⁻¹
   refine ⟨Polynomial.C c,-(Polynomial.C c*Polynomial.C c₁*(Polynomial.X+Polynomial.C A)),?_⟩
   have hc:Polynomial.C c*Polynomial.C (c₁*B)=(1:Polynomial K):=by
     rw [← map_mul,inv_mul_cancel₀ (mul_ne_zero hc₁ hB),map_one]
   have hid:Polynomial.C c*p + -(Polynomial.C c*Polynomial.C c₁*(Polynomial.X+Polynomial.C A))*q =
       Polynomial.C c*Polynomial.C (c₁*B):=by
     dsimp [p,q];rw [map_mul];ring
   rw [hid,hc]
 rw [tk hφ0 Polynomial.X_ne_zero hcop hR]
 have h1:p.natDegree=2:=by
   dsimp [p];rw [Polynomial.natDegree_C_mul hc₁,add_assoc,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
   · exact Polynomial.natDegree_X_pow 2
   · rw [Polynomial.natDegree_X_pow]
     refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
     · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le A _) (by simp)
     · simp
 have h0:q.natDegree=1:=Polynomial.natDegree_X;rw [h1,h0];norm_num
lemma te [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ) : φ (pt00 A B hB)=0:=by
 obtain ⟨c₁,c₂,_,_,hform⟩:=hφ;obtain ⟨Y,hN⟩:=ul h2 hB hD 1;obtain ⟨h1',hEq1⟩:=hform 1 Y hN one_ne_zero;obtain ⟨haddN,haddEq⟩:=qbq h2 hB hD hN one_ne_zero
 have hB1:B/1≠0:=by simpa using hB
 obtain ⟨h2',hEq2⟩:=hform (B/1) (-B*Y/1^2) haddN hB1
 have hXeq:c₁*(B/1+A+B/(B/1))=c₁*(1+A+B/1):=by
  field_simp [hB];ring
 have hYeq:c₂*(-B*Y/1^2)*(1-B/(B/1)^2)=c₂*Y*(1-B/1^2):=by
  field_simp [hB];ring
 have h0 : φ (.some 1 Y hN+pt00 A B hB) = φ (.some 1 Y hN):=by
  rw [haddEq,hEq2,hEq1];congr 1
 rw [map_add] at h0;exact add_left_cancel (h0.trans (add_zero _).symm)
lemma tw [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ) (P:(Pt K A B)) : φ P=0<->P=0\/P=pt00 A B hB:=by
 constructor
 · intro hP
   rcases P with _ | ⟨X,Y,hN⟩
   · exact Or.inl rfl
   · by_cases hX:X=0
     · right;subst hX
       have hY2:Y^2=0:=by
         have:=(curveAB_equation_iff A B 0 Y).mp hN.1
         simpa using this
       have hY:Y=0:=sq_eq_zero_iff.mp hY2;subst hY;rfl
     · obtain ⟨_,_,_,_,hform⟩:=hφ;obtain ⟨h',hEq⟩:=hform X Y hN hX;rw [hEq] at hP;exact (Affine.Point.some_ne_zero h' hP).elim
 · rintro (rfl | rfl)
   · exact map_zero φ
   · exact te h2 hB hD hφ
lemma uJ [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ):Function.Surjective φ := by
 obtain ⟨c₁,c₂,hc₁,_,hform⟩:=hφ;rintro (_ | ⟨x',y',hQ⟩)
 · exact ⟨0,map_zero φ⟩
 · let Pq:Polynomial K:=Polynomial.X^2+Polynomial.C (A-x'/c₁)*Polynomial.X+Polynomial.C B
   have hPq_deg:Pq.natDegree=2:=by
     dsimp [Pq];rw [add_assoc,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
     · exact Polynomial.natDegree_X_pow 2
     · rw [Polynomial.natDegree_X_pow]
       refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
       · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
       · simp
   have h3:Pq.degree≠0:=by
     intro h0;have:=Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0);omega
   obtain ⟨X,hXroot⟩:=IsAlgClosed.exists_root Pq h3
   have hXeq:X^2+(A-x'/c₁)*X+B=0:=by
     simpa [Pq,Polynomial.IsRoot,eval_add,eval_mul,eval_pow,eval_C,eval_X] using hXroot
   have hXne:X≠0:=by
     intro h0;rw [h0] at hXeq
     exact hB (by linear_combination hXeq)
   have hphiX:c₁*(X+A+B/X)=x':=by
     have hXeq':c₁*X^2+(c₁*A-x')*X+c₁*B=0:=by
       field_simp [hc₁] at hXeq;linear_combination hXeq
     field_simp [hXne];linear_combination hXeq'
   obtain ⟨Y,hN⟩:=ul h2 hB hD X;obtain ⟨h',hEq⟩:=hform X Y hN hXne
   have h4:(φ (.some X Y hN)).xRep=(Affine.Point.some x' y' hQ).xRep:=by
     rw [hEq];simp [hphiX]
   rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h4 with h1 | h2'
   · exact ⟨.some X Y hN,h1⟩
   · refine ⟨-(.some X Y hN),?_⟩
     rw [map_neg,h2',neg_neg]
omit [DecidableEq K] in
lemma tq {B:K} (hB:B≠0) : ¬ ∃ c:K,(RatFunc.C B/RatFunc.X:RF K)=RatFunc.C c:=by
 rintro ⟨c,hc⟩
 have h1:(RatFunc.C B:RF K)=RatFunc.C c*RatFunc.X :=
  (div_eq_iff RatFunc.X_ne_zero).mp hc
 have h2:algebraMap K[X] (RF K) (Polynomial.C B) =
   algebraMap K[X] (RF K) (Polynomial.C c*Polynomial.X):=by
  simpa [RatFunc.algebraMap_C,RatFunc.algebraMap_X] using h1
 have h3:Polynomial.C B=Polynomial.C c*Polynomial.X:=RatFunc.algebraMap_injective K h2;have h4:=congr_arg (Polynomial.eval 0) h3;simp at h4;exact hB h4
noncomputable def uK {B:K} (hB:B≠0):RF K ≃ₐ[K] RF K :=
 let t:RF K:=RatFunc.C B/RatFunc.X;let htr:Transcendental K t:=RatFunc.transcendental_of_ne_C t (tq hB)
 let e:RF K ≃ₐ[K] IntermediateField.adjoin K ({t}:Set (RF K)) :=
  RatFunc.algEquivOfTranscendental t htr
 let htop:IntermediateField.adjoin K ({t}:Set (RF K)) = ⊤ := by
  rw [eq_top_iff,← RatFunc.adjoin_X,IntermediateField.adjoin_simple_le_iff]
  have hCB:(RatFunc.C B:RF K) ∈ IntermediateField.adjoin K ({t}:Set (RF K)) :=
   IntermediateField.algebraMap_mem _ B
  have ht:t ∈ IntermediateField.adjoin K ({t}:Set (RF K)) :=
   IntermediateField.mem_adjoin_simple_self K t
  have hXeq:(RatFunc.X:RF K)=RatFunc.C B/t:=by
   dsimp [t]
   have h0:(RatFunc.C B:RF K)≠0:=by
    rw [← RatFunc.algebraMap_C];exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hB)
   field_simp [h0,RatFunc.X_ne_zero]
  rw [hXeq];exact div_mem hCB ht
 (e.trans (IntermediateField.equivOfEq htop)).trans IntermediateField.topEquiv
omit [DecidableEq K] in
lemma ti {B:K} (hB:B≠0):uK hB RatFunc.X=RatFunc.C B/RatFunc.X:=by
 dsimp [uK];simp
omit [DecidableEq K] in
lemma tr {B:K} (hB:B≠0) (p q:Polynomial K):uK hB (algebraMap K[X] (RF K) p/algebraMap K[X] (RF K) q)=Polynomial.aeval (RatFunc.C B/RatFunc.X) p/Polynomial.aeval (RatFunc.C B/RatFunc.X) q:=by
 have h0 : ∀ r:Polynomial K,uK hB (algebraMap K[X] (RF K) r) =
       Polynomial.aeval (RatFunc.C B/RatFunc.X) r:=by
   intro r
   induction r using Polynomial.induction_on' with
   | add r₁ r₂ h1 h2=>simp only [map_add,h1,h2]
   | monomial n a =>
     simp only [RatFunc.algebraMap_monomial,map_mul,map_pow,← RatFunc.algebraMap_eq_C,AlgEquiv.commutes,ti,Polynomial.aeval_monomial]
 rw [map_div₀,h0,h0]
omit [DecidableEq K] in
lemma tB {A B c₁:K} (hB:B≠0) (hc₁:c₁≠0) {z:RF K} (hz:uK hB z=z):z ∈ IntermediateField.adjoin K ({RatFunc.C c₁*(RatFunc.X+RatFunc.C A+RatFunc.C B/RatFunc.X)}:Set (RF K)):=by
 let τ := uK hB;let x':RF K:=RatFunc.C c₁*(RatFunc.X+RatFunc.C A+RatFunc.C B/RatFunc.X)
 have hτx' : τ x'=x':=by
   dsimp [τ,x'];simp only [map_mul,map_add,map_div₀,← RatFunc.algebraMap_eq_C,AlgEquiv.commutes,ti]
   have h8:(RatFunc.C B:RF K)≠0:=by
     rw [← RatFunc.algebraMap_C];exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hB)
   field_simp [h8,RatFunc.X_ne_zero];ring
 have h5:x'=algebraMap K[X] (RF K)
     (Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B)) /
     algebraMap K[X] (RF K) Polynomial.X:=by
   dsimp [x'];simp only [map_mul,map_add,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X];field_simp [RatFunc.X_ne_zero]
 have hcop:IsCoprime
     (Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B))
     Polynomial.X:=by
   let c:=(c₁*B)⁻¹
   refine ⟨Polynomial.C c,-(Polynomial.C c*Polynomial.C c₁*(Polynomial.X+Polynomial.C A)),?_⟩
   have hc:Polynomial.C c*Polynomial.C (c₁*B)=(1:Polynomial K):=by
     rw [← map_mul,inv_mul_cancel₀ (mul_ne_zero hc₁ hB),map_one]
   have hid:Polynomial.C c*(Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B)) +
       -(Polynomial.C c*Polynomial.C c₁*(Polynomial.X+Polynomial.C A))*Polynomial.X =
       Polynomial.C c*Polynomial.C (c₁*B):=by
     rw [map_mul];ring
   rw [hid,hc]
 have hfin2:Module.finrank (IntermediateField.adjoin K ({x'}:Set (RF K))) (RF K)=2:=by
   rw [RatFunc.finrank_eq_max_natDegree x'];obtain ⟨hn,hd⟩:=tb Polynomial.X_ne_zero hcop h5;rw [hn,hd,Polynomial.natDegree_X]
   have h6:(Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B)).natDegree=2:=by
     rw [Polynomial.natDegree_C_mul hc₁,add_assoc,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
     · exact Polynomial.natDegree_X_pow 2
     · rw [Polynomial.natDegree_X_pow]
       refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
       · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le A _) (by simp)
       · simp
   rw [h6];norm_num
 by_contra hznot
 let L:IF K (RF K):=IntermediateField.adjoin K ({x',z}:Set (RF K))
 let Fix:IF K (RF K) :=
   { carrier:={w:RF K | τ w=w}
     mul_mem':=fun ha hb=>by simp only [Set.mem_ofPred_eq,map_mul] at ha hb ⊢; rw [ha,hb]
     one_mem':=by simp only [Set.mem_ofPred_eq,map_one]
     add_mem':=fun ha hb=>by simp only [Set.mem_ofPred_eq,map_add] at ha hb ⊢; rw [ha,hb]
     zero_mem':=by simp only [Set.mem_ofPred_eq,map_zero]
     inv_mem':=fun _ hx=>by simp only [Set.mem_ofPred_eq,map_inv₀] at hx ⊢; rw [hx]
     algebraMap_mem':=fun c=>by simp only [Set.mem_ofPred_eq,AlgEquiv.commutes] }
 have h3:L<=Fix:=by
   rw [IntermediateField.adjoin_le_iff];rintro w (rfl | rfl)
   · exact hτx'
   · exact hz
 have hle:IntermediateField.adjoin K ({x'}:Set (RF K))<=L:=by
   rw [IntermediateField.adjoin_simple_le_iff]
   exact IntermediateField.subset_adjoin K {x',z} (by simp)
 let _:Algebra (IntermediateField.adjoin K ({x'}:Set (RF K))) L :=
   (IntermediateField.inclusion hle).toRingHom.toAlgebra
 have _:IsScalarTower (IntermediateField.adjoin K ({x'}:Set (RF K))) L (RF K) :=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
 have hmul:=Module.finrank_mul_finrank
   (IntermediateField.adjoin K ({x'}:Set (RF K))) L (RF K)
 rw [hfin2] at hmul
 have hne1:Module.finrank (IntermediateField.adjoin K ({x'}:Set (RF K))) L≠1:=by
   intro h1
   have hspan_dim:Module.finrank (IntermediateField.adjoin K ({x'}:Set (RF K)))
       (Submodule.span (IntermediateField.adjoin K ({x'}:Set (RF K))) ({(1:L)}:Set L))=1 :=
     finrank_span_singleton one_ne_zero
   have hfin:Module.Finite (IntermediateField.adjoin K ({x'}:Set (RF K))) L :=
     Module.finite_of_finrank_pos (by omega)
   have htop:=Submodule.eq_top_of_finrank_eq (hspan_dim.trans h1.symm)
   have hzL:z ∈ L:=IntermediateField.subset_adjoin K {x',z} (by simp)
   have hmem:(⟨z,hzL⟩:L) ∈ Submodule.span (IntermediateField.adjoin K ({x'}:Set (RF K))) {(1:L)}:=by
     rw [htop]; trivial
   rw [Submodule.mem_span_singleton] at hmem;obtain ⟨c,hc⟩:=hmem
   have hzeq:z=c.1:=by
     have h1:=congr_arg Subtype.val hc;change (c.1:RF K)*1=z at h1
     simpa using h1.symm
   exact hznot (hzeq ▸ c.2)
 have h2:Module.finrank L (RF K)=1:=by
   have ha0:Module.finrank (IntermediateField.adjoin K ({x'}:Set (RF K))) L≠0:=by
     intro h0; rw [h0,zero_mul] at hmul; omega
   have hb0:Module.finrank L (RF K)≠0:=by
     intro h0; rw [h0,mul_zero] at hmul; omega
   have ha2:2<=Module.finrank (IntermediateField.adjoin K ({x'}:Set (RF K))) L:=by omega
   have hb1:1<=Module.finrank L (RF K):=by omega
   nlinarith
 have hspan_dim:Module.finrank L (Submodule.span L ({(1:RF K)}:Set (RF K)))=1 :=
   finrank_span_singleton one_ne_zero
 have hfinL:Module.Finite L (RF K):=Module.finite_of_finrank_pos (by omega)
 have htopL:=Submodule.eq_top_of_finrank_eq (hspan_dim.trans h2.symm)
 have h4:(RatFunc.X:RF K) ∈ Submodule.span L ({(1:RF K)}:Set (RF K)):=by
   rw [htopL]; trivial
 rw [Submodule.mem_span_singleton] at h4;obtain ⟨c,hc⟩:=h4
 have hXL:(RatFunc.X:RF K) ∈ L:=by
   have:(RatFunc.X:RF K)=c.1:=by
     simpa [Algebra.smul_def] using hc.symm
   rw [this]; exact c.2
 have hτX : τ RatFunc.X=RatFunc.X:=h3 hXL;rw [show τ RatFunc.X=RatFunc.C B/RatFunc.X from ti hB] at hτX
 have hX2:(RatFunc.X:RF K)^2=RatFunc.C B:=by
   have:=(div_eq_iff RatFunc.X_ne_zero).mp hτX;linear_combination -this
 have hpoly:(Polynomial.X:Polynomial K)^2=Polynomial.C B:=by
   apply RatFunc.algebraMap_injective K
   simpa only [map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] using hX2
 have hdeg:=congr_arg Polynomial.natDegree hpoly;simp at hdeg
theorem tQ [IsAlgClosed K] {A B A' B' A'' B'':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (_hB':B'≠0) (_hD':A'^2-4*B'≠0) {φ : (Pt K A B) →+ (curveAB K A' B').toAffine.Point} (hφ : ux A B A' B' φ) {f:(Pt K A B) →+ (curveAB K A'' B'').toAffine.Point} (hf:ub A B A'' B'' f) (hf00:f (pt00 A B hB)=0) : ∃ h:(curveAB K A' B').toAffine.Point →+ (curveAB K A'' B'').toAffine.Point,ub A' B' A'' B'' h/\f=h.comp φ := by
 by_cases hf0:f=0
 · subst hf0
   exact ⟨0,tC A' B' A'' B'',by ext; simp⟩
 have h4:=uJ h2 hB hD hφ;have hker:=tw h2 hB hD hφ
 have hx : ∀ P₁ P₂:(Pt K A B),φ P₁ = φ P₂->f P₁=f P₂:=by
   intro P₁ P₂ hEq
   have hsub : φ (P₁-P₂)=0:=by rw [map_sub,hEq,sub_self]
   rcases (hker (P₁-P₂)).mp hsub with h0 | h00
   · exact sub_eq_zero.mp (by rw [← map_sub,h0,map_zero])
   · exact sub_eq_zero.mp (by rw [← map_sub,h00,hf00])
 let h:(curveAB K A' B').toAffine.Point →+ (curveAB K A'' B'').toAffine.Point :=
   { toFun:=fun Q=>f (h4 Q).choose
     map_zero':=by
       have h0:=(h4 0).choose_spec
       rcases (hker _).mp h0 with h1 | h2'
       · rw [h1,map_zero]
       · rw [h2',hf00]
     map_add':=fun Q₁ Q₂=>by
       rw [← map_add];apply hx
       rw [map_add,(h4 (Q₁+Q₂)).choose_spec,(h4 Q₁).choose_spec,(h4 Q₂).choose_spec] }
 have hz:f=h.comp φ := by
   ext P
   change f P=f (h4 (φ P)).choose;exact hx P _ ((h4 (φ P)).choose_spec).symm
 refine ⟨h,?_,hz⟩
 have hφ00 : φ (pt00 A B hB)=0:=te h2 hB hD hφ;obtain ⟨c₁,c₂,hc₁,hc₂,hform⟩:=hφ;obtain ⟨Badf,hBadf,hfev⟩:=uh h2 hB hD hf0 hf;let R:=ratX f;let S:=ratY f;let τ := uK hB;let dR:=max R.num.natDegree R.denom.natDegree;let PR:=uu R.num (Polynomial.C B) Polynomial.X dR;let QR:=uu R.denom (Polynomial.C B) Polynomial.X dR;let dS:=max S.num.natDegree S.denom.natDegree;let PS:=uu S.num (Polynomial.C B) Polynomial.X dS;let QS:=uu S.denom (Polynomial.C B) Polynomial.X dS
 have hτR_eq : τ R=algebraMap K[X] (RF K) PR/algebraMap K[X] (RF K) QR:=by
   have h1:=ui R.num (Polynomial.C B) Polynomial.X dR (le_max_left _ _) Polynomial.X_ne_zero;have h2':=ui R.denom (Polynomial.C B) Polynomial.X dR (le_max_right _ _) Polynomial.X_ne_zero;simp only [RatFunc.algebraMap_C,RatFunc.algebraMap_X] at h1 h2';rw [h1,h2',mul_div_mul_left _ _ (pow_ne_zero dR RatFunc.X_ne_zero)]
   conv_lhs=>rw [← RatFunc.num_div_denom R]
   exact tr hB R.num R.denom
 have hτS_eq : τ S=algebraMap K[X] (RF K) PS/algebraMap K[X] (RF K) QS:=by
   have h1:=ui S.num (Polynomial.C B) Polynomial.X dS (le_max_left _ _) Polynomial.X_ne_zero;have h2':=ui S.denom (Polynomial.C B) Polynomial.X dS (le_max_right _ _) Polynomial.X_ne_zero;simp only [RatFunc.algebraMap_C,RatFunc.algebraMap_X] at h1 h2';rw [h1,h2',mul_div_mul_left _ _ (pow_ne_zero dS RatFunc.X_ne_zero)]
   conv_lhs=>rw [← RatFunc.num_div_denom S]
   exact tr hB S.num S.denom
 have hq:QR≠0:=by
   intro h0;have h1:=ui R.denom (Polynomial.C B) Polynomial.X dR (le_max_right _ _) Polynomial.X_ne_zero;change algebraMap K[X] (RF K) QR=_ at h1;rw [h0,map_zero] at h1
   have hae:Polynomial.aeval (RatFunc.C B/RatFunc.X) R.denom≠0:=by
     have htr:=RatFunc.transcendental_of_ne_C (RatFunc.C B/RatFunc.X) (tq hB);exact fun ha=>htr ⟨R.denom,R.denom_ne_zero,ha⟩
   simp only [RatFunc.algebraMap_C,RatFunc.algebraMap_X] at h1;exact mul_ne_zero (pow_ne_zero dR RatFunc.X_ne_zero) hae h1.symm
 have hp:QS≠0:=by
   intro h0;have h1:=ui S.denom (Polynomial.C B) Polynomial.X dS (le_max_right _ _) Polynomial.X_ne_zero;change algebraMap K[X] (RF K) QS=_ at h1;rw [h0,map_zero] at h1
   have hae:Polynomial.aeval (RatFunc.C B/RatFunc.X) S.denom≠0:=by
     have htr:=RatFunc.transcendental_of_ne_C (RatFunc.C B/RatFunc.X) (tq hB);exact fun ha=>htr ⟨S.denom,S.denom_ne_zero,ha⟩
   simp only [RatFunc.algebraMap_C,RatFunc.algebraMap_X] at h1;exact mul_ne_zero (pow_ne_zero dS RatFunc.X_ne_zero) hae h1.symm
 let BadInv:Set K:=Badf ∪ {0} ∪ ((fun a=>B/a) '' Badf) ∪
   {x:K | QR.eval x=0} ∪ {x:K | QS.eval x=0} ∪
   {x:K | (Polynomial.X^3+Polynomial.C A*Polynomial.X^2+Polynomial.C B*Polynomial.X).eval x=0}
 have hi:BadInv.Finite :=
   ((((hBadf.union (Set.finite_singleton 0)).union (hBadf.image _)).union (ug QR hq)).union (ug QS hp)).union
     (ug _ (tF A B))
 have h6 : ∀ X:K,X ∉ BadInv →
     PR.eval X*R.denom.eval X=R.num.eval X*QR.eval X ∧
     (-B*PS.eval X)*S.denom.eval X=S.num.eval X*(X^2*QS.eval X):=by
   intro X hX;simp only [BadInv,Set.mem_union,Set.mem_singleton_iff,Set.mem_image,Set.mem_ofPred_eq,not_or] at hX;obtain ⟨⟨⟨⟨⟨hXf,hX0⟩,hBXf⟩,hQRX⟩,hQSX⟩,hFX⟩:=hX
   have hJ:B/X ∉ Badf:=by
     intro hm;apply hBXf
     refine ⟨B/X,hm,?_⟩
     field_simp [hB,hX0]
   obtain ⟨Y,hN⟩:=ul h2 hB hD X;have hY2:Y^2=X^3+A*X^2+B*X:=(curveAB_nonsingular_iff h2 hB hD X Y).mp hN
   have hYne:Y≠0:=by
     intro hY0;apply hFX;rw [hY0,zero_pow two_ne_zero] at hY2;simp [← hY2]
   obtain ⟨hRd,hSd,_,hfEq1⟩:=hfev X Y hN hXf;obtain ⟨haddN,haddEq⟩:=qbq h2 hB hD hN hX0;obtain ⟨hRd2,hSd2,_,hfEq2⟩:=hfev (B/X) (-B*Y/X^2) haddN hJ
   have hy:f (.some (B/X) (-B*Y/X^2) haddN)=f (.some X Y hN):=by
     rw [← haddEq,map_add,hf00,add_zero]
   rw [hfEq2,hfEq1] at hy;have hinj:=Affine.Point.some.inj hy
   have hu:PR.eval X/QR.eval X=ua (B/X) R:=by
     rw [um R.num (Polynomial.C B) Polynomial.X (le_max_left _ _) (by simpa using hX0),um R.denom (Polynomial.C B) Polynomial.X (le_max_right _ _) (by simpa using hX0)]
     simp only [eval_C,eval_X];rw [mul_div_mul_left _ _ (pow_ne_zero dR hX0)];rfl
   have ht:PS.eval X/QS.eval X=ua (B/X) S:=by
     rw [um S.num (Polynomial.C B) Polynomial.X (le_max_left _ _) (by simpa using hX0),um S.denom (Polynomial.C B) Polynomial.X (le_max_right _ _) (by simpa using hX0)]
     simp only [eval_C,eval_X];rw [mul_div_mul_left _ _ (pow_ne_zero dS hX0)];rfl
   constructor
   · have h1:PR.eval X/QR.eval X=R.num.eval X/R.denom.eval X:=by
       rw [hu,hinj.1]; rfl
     exact (div_eq_div_iff hQRX hRd).mp h1
   · have h2':(-B*Y/X^2)*(PS.eval X/QS.eval X)=Y*(S.num.eval X/S.denom.eval X):=by
       rw [ht,hinj.2]; rfl
     have h2'':(-B/X^2)*(PS.eval X/QS.eval X)=S.num.eval X/S.denom.eval X:=by
       apply mul_left_cancel₀ hYne;linear_combination h2'
     rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hX0) hQSX) hSd] at h2'';linear_combination h2''
 have hτR : τ R=R:=by
   have hpoly:PR*R.denom-R.num*QR=0 :=
     ut _ BadInv hi fun X hX=>by
       simp [(h6 X hX).1]
   rw [hτR_eq,← RatFunc.num_div_denom R];rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero R.denom_ne_zero),← map_mul,← map_mul,sub_eq_zero.mp hpoly]
 have hτS:(-RatFunc.C B/RatFunc.X^2) * τ S=S:=by
   have hpoly:(-Polynomial.C B*PS)*S.denom-S.num*(Polynomial.X^2*QS)=0 :=
     ut _ BadInv hi fun X hX=>by
       have h:=(h6 X hX).2;simp only [eval_sub,eval_mul,eval_neg,eval_C,eval_pow,eval_X];linear_combination h
   rw [hτS_eq,← RatFunc.num_div_denom S]
   have hLHS:(-RatFunc.C B/RatFunc.X^2) *
       (algebraMap K[X] (RF K) PS/algebraMap K[X] (RF K) QS) =
       algebraMap K[X] (RF K) (-Polynomial.C B*PS) /
         algebraMap K[X] (RF K) (Polynomial.X^2*QS):=by
     simp only [map_mul,map_neg,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X];ring
   rw [hLHS,div_eq_div_iff (RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hp)) (RatFunc.algebraMap_ne_zero S.denom_ne_zero),← map_mul,← map_mul,sub_eq_zero.mp hpoly]
 let x':RF K:=RatFunc.C c₁*(RatFunc.X+RatFunc.C A+RatFunc.C B/RatFunc.X)
 have hh:(RatFunc.C c₂:RF K)≠0:=by
   rw [← RatFunc.algebraMap_C]; exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc₂)
 have h9:(RatFunc.C B:RF K)≠0:=by
   rw [← RatFunc.algebraMap_C]; exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hB)
 have he:(1-RatFunc.C B/RatFunc.X^2:RF K)≠0:=by
   intro h0
   have h1:(RatFunc.X:RF K)^2=RatFunc.C B:=by
     have:=sub_eq_zero.mp h0;have:=(div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp this.symm;linear_combination -this
   have h2':(Polynomial.X:Polynomial K)^2=Polynomial.C B:=by
     apply RatFunc.algebraMap_injective K
     simpa only [map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] using h1
   have hdeg:=congr_arg Polynomial.natDegree h2';simp at hdeg
 let W:RF K:=S/(RatFunc.C c₂*(1-RatFunc.C B/RatFunc.X^2))
 have hτW : τ W=W:=by
   have hτfac : τ (1-RatFunc.C B/RatFunc.X^2) =
       -(RatFunc.X^2/RatFunc.C B)*(1-RatFunc.C B/RatFunc.X^2):=by
     dsimp [τ];simp only [map_sub,map_one,map_div₀,map_pow,← RatFunc.algebraMap_eq_C,AlgEquiv.commutes,ti];field_simp [h9,RatFunc.X_ne_zero];ring
   dsimp [W];rw [map_div₀,map_mul,show τ (RatFunc.C c₂)=RatFunc.C c₂ from AlgEquiv.commutes τ c₂,hτfac]
   have hS' : τ S = -(RatFunc.X^2/RatFunc.C B)*S:=by
     calc τ S = -(RatFunc.X^2/RatFunc.C B)*((-RatFunc.C B/RatFunc.X^2) * τ S):=by
           field_simp [h9,RatFunc.X_ne_zero]
       _ = -(RatFunc.X^2/RatFunc.C B)*S:=by rw [hτS]
   rw [hS'];field_simp [hh,he,h9,RatFunc.X_ne_zero]
 have ho:R ∈ IntermediateField.adjoin K ({x'}:Set (RF K)) :=
   tB hB hc₁ hτR
 have hn:W ∈ IntermediateField.adjoin K ({x'}:Set (RF K)) :=
   tB hB hc₁ hτW
 have hk : ¬ ∃ c:K,x'=RatFunc.C c:=by
   rintro ⟨c,hc⟩
   have h1:RatFunc.C c₁*(RatFunc.X^2+RatFunc.C A*RatFunc.X+RatFunc.C B) =
       RatFunc.C c*RatFunc.X:=by
     dsimp [x'] at hc;have:=congr_arg (· * RatFunc.X) hc;field_simp [RatFunc.X_ne_zero] at this;linear_combination this
   have h2':Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B) =
       Polynomial.C c*Polynomial.X:=by
     apply RatFunc.algebraMap_injective K
     simpa only [map_mul,map_add,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using h1
   have hdeg:=congr_arg Polynomial.natDegree h2'
   have hl:(Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B)).natDegree=2:=by
     rw [Polynomial.natDegree_C_mul hc₁,add_assoc,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
     · exact Polynomial.natDegree_X_pow 2
     · rw [Polynomial.natDegree_X_pow]
       refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
       · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le A _) (by simp)
       · simp
   have hr:(Polynomial.C c*Polynomial.X).natDegree<=1 :=
     le_trans (Polynomial.natDegree_C_mul_le c _) (by simp)
   omega
 let ex':=RatFunc.algEquivOfTranscendental x' (RatFunc.transcendental_of_ne_C x' hk);let Rh:RF K:=ex'.symm ⟨R,ho⟩;let Sh:RF K:=ex'.symm ⟨W,hn⟩
 have hG:R=Polynomial.aeval x' Rh.num/Polynomial.aeval x' Rh.denom:=by
   have h1:=congr_arg Subtype.val (ex'.apply_symm_apply ⟨R,ho⟩);rw [RatFunc.algEquivOfTranscendental_apply] at h1;exact h1.symm
 have hE:W=Polynomial.aeval x' Sh.num/Polynomial.aeval x' Sh.denom:=by
   have h1:=congr_arg Subtype.val (ex'.apply_symm_apply ⟨W,hn⟩);rw [RatFunc.algEquivOfTranscendental_apply] at h1;exact h1.symm
 let pφ : Polynomial K:=Polynomial.C c₁*(Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B);let qφ : Polynomial K:=Polynomial.X
 have hb:x'=algebraMap K[X] (RF K) pφ / algebraMap K[X] (RF K) qφ := by
   dsimp [x',pφ,qφ];simp only [map_mul,map_add,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X];field_simp [RatFunc.X_ne_zero]
 let dRh:=max Rh.num.natDegree Rh.denom.natDegree;let PRh:=uu Rh.num pφ qφ dRh;let QRh:=uu Rh.denom pφ qφ dRh;let dSh:=max Sh.num.natDegree Sh.denom.natDegree;let PSh:=uu Sh.num pφ qφ dSh;let QSh:=uu Sh.denom pφ qφ dSh
 have hs:R=algebraMap K[X] (RF K) PRh/algebraMap K[X] (RF K) QRh:=by
   have h1:=ui Rh.num pφ qφ dRh (le_max_left _ _) Polynomial.X_ne_zero;have h2':=ui Rh.denom pφ qφ dRh (le_max_right _ _) Polynomial.X_ne_zero;rw [← hb] at h1 h2';rw [h1,h2',mul_div_mul_left _ _ (pow_ne_zero dRh (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)),← hG]
 have hg:W=algebraMap K[X] (RF K) PSh/algebraMap K[X] (RF K) QSh:=by
   have h1:=ui Sh.num pφ qφ dSh (le_max_left _ _) Polynomial.X_ne_zero;have h2':=ui Sh.denom pφ qφ dSh (le_max_right _ _) Polynomial.X_ne_zero;rw [← hb] at h1 h2';rw [h1,h2',mul_div_mul_left _ _ (pow_ne_zero dSh (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)),← hE]
 let BadX:Set K:=Badf ∪ {x:K | (Polynomial.X^2-Polynomial.C B).eval x=0}
 have hBadX:BadX.Finite :=
   hBadf.union (ug _ (by
     intro h0;have:=congr_arg Polynomial.natDegree h0;rw [Polynomial.natDegree_X_pow_sub_C,Polynomial.natDegree_zero] at this
     omega))
 let BadX':Set K:=(fun X:K=>c₁*(X+A+B/X)) '' BadX;have hI:BadX'.Finite:=hBadX.image _
 refine uW Rh Sh BadX' hI ?_
 intro x'val y'val hQ hx'Bad hRhd hShd;obtain ⟨P,hP⟩:=h4 (.some x'val y'val hQ)
 rcases P with _ | ⟨X,Y,hN⟩
 · change φ 0=_ at hP;rw [map_zero] at hP;exact (Affine.Point.some_ne_zero hQ hP.symm).elim
 have hXne:X≠0:=by
   intro h0;subst h0
   have hY2:Y^2=0:=by
     have:=(curveAB_equation_iff A B 0 Y).mp hN.1
     simpa using this
   have hY:Y=0:=sq_eq_zero_iff.mp hY2;subst hY;have hpt : φ (pt00 A B hB) = .some x'val y'val hQ:=hP;rw [hφ00] at hpt;exact Affine.Point.some_ne_zero hQ hpt.symm
 obtain ⟨hφN,hφEq⟩:=hform X Y hN hXne;have hφsame:=hφEq.symm.trans hP;have hφinj:=Affine.Point.some.inj hφsame;have hw:c₁*(X+A+B/X)=x'val:=hφinj.1;have hy'eq:c₂*Y*(1-B/X^2)=y'val:=hφinj.2;have h8:X ∉ BadX:=fun hm=>hx'Bad ⟨X,hm,hw⟩;simp only [BadX,Set.mem_union,Set.mem_ofPred_eq,not_or] at h8;obtain ⟨hXnotf,hX2B⟩:=h8;obtain ⟨_,_,hfN,hfEq⟩:=hfev X Y hN hXnotf
 have h3:pφ.eval X/qφ.eval X=x'val:=by
   rw [← hw];simp only [pφ,qφ,eval_mul,eval_add,eval_pow,eval_C,eval_X];field_simp [hXne]
 have hQRhX:QRh.eval X≠0:=by
   rw [um Rh.denom pφ qφ (le_max_right _ _) (by simpa [qφ] using hXne),h3]
   exact mul_ne_zero (pow_ne_zero dRh (by simpa [qφ] using hXne)) hRhd
 have hA:QSh.eval X≠0:=by
   rw [um Sh.denom pφ qφ (le_max_right _ _) (by simpa [qφ] using hXne),h3]
   exact mul_ne_zero (pow_ne_zero dSh (by simpa [qφ] using hXne)) hShd
 have hH:ua X R=ua x'val Rh:=by
   rw [(uq X hs hQRhX).2,um Rh.num pφ qφ (le_max_left _ _) (by simpa [qφ] using hXne),um Rh.denom pφ qφ (le_max_right _ _) (by simpa [qφ] using hXne),h3,mul_div_mul_left _ _ (pow_ne_zero dRh (by simpa [qφ] using hXne))]
   rfl
 have hC:ua X W=ua x'val Sh:=by
   rw [(uq X hg hA).2,um Sh.num pφ qφ (le_max_left _ _) (by simpa [qφ] using hXne),um Sh.denom pφ qφ (le_max_right _ _) (by simpa [qφ] using hXne),h3,mul_div_mul_left _ _ (pow_ne_zero dSh (by simpa [qφ] using hXne))]
   rfl
 have hj:S=RatFunc.C c₂*(1-RatFunc.C B/RatFunc.X^2)*W:=by
   dsimp [W];field_simp [hh,he]
 have hF:ua X S=c₂*(1-B/X^2)*ua x'val Sh:=by
   have h5:(RatFunc.C c₂*(1-RatFunc.C B/RatFunc.X^2):RF K).denom.eval X≠0 ∧
       ua X (RatFunc.C c₂*(1-RatFunc.C B/RatFunc.X^2))=c₂*(1-B/X^2):=by
     have hheq:(RatFunc.C c₂*(1-RatFunc.C B/RatFunc.X^2):RF K) =
         algebraMap K[X] (RF K) (Polynomial.C c₂*(Polynomial.X^2-Polynomial.C B)) /
         algebraMap K[X] (RF K) (Polynomial.X^2):=by
       simp only [map_mul,map_sub,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X];field_simp [RatFunc.X_ne_zero]
     obtain ⟨hd,hv⟩:=uq X hheq (by simp [pow_ne_zero 2 hXne])
     refine ⟨hd,?_⟩
     rw [hv];simp only [eval_mul,eval_sub,eval_pow,eval_C,eval_X];field_simp [hXne]
   have hWd:W.denom.eval X≠0:=(uq X hg hA).1;rw [hj,(tY h5.1 hWd).2,h5.2,hC]
 have hY_eq:Y*ua X S=y'val*ua x'val Sh:=by
   rw [hF,← hy'eq];ring
 have hhEq:h (.some x'val y'val hQ) = .some (ua X R) (Y*ua X S) hfN:=by
   rw [← hP];change (h.comp φ) (.some X Y hN)=_;rw [← hz];exact hfEq
 exact uc hfN hhEq hH hY_eq
theorem qa9 [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (hB':B'≠0) (hD':A'^2-4*B'≠0) {phi2:(Pt K A B) →+ (curveAB K A' B').toAffine.Point} {phi2Sig:(curveAB K A' B').toAffine.Point →+ (Pt K A B)} (hphi2:ux A B A' B' phi2) (hphi2Sig:ux A' B' A B phi2Sig) (hcomp:phi2Sig.comp phi2=(2 : ℤ)•AddMonoidHom.id (Pt K A B)) {f:(Pt K A B) →+ (Pt K A B)} (hf:ta A B f) (hkill : ∀ P:(Pt K A B),(2 : ℤ)•P=0->f P=0) : ∃ g:(Pt K A B) →+ (Pt K A B),ta A B g/\f=((2 : ℤ)•AddMonoidHom.id (Pt K A B)).comp g:=by
 have hf00:f (pt00 A B hB)=0:=hkill (pt00 A B hB) (qbp A B hB);obtain ⟨h,hh_rat,hfh⟩:=tQ h2 hB hD hB' hD' hphi2 hf hf00
 have hh00:h (pt00 A' B' hB')=0:=by
  obtain ⟨P,hP⟩:=uJ h2 hB hD hphi2 (pt00 A' B' hB')
  have h2P:(2 : ℤ)•P=0:=by
   have h1:=congr_arg (fun F:(Pt K A B) →+ _=>F P) hcomp;change phi2Sig (phi2 P)=(2 : ℤ)•P at h1;rw [← h1,hP,te h2 hB' hD' hphi2Sig]
  rw [← hP];change (h.comp phi2) P=0;rw [← hfh];exact hkill P h2P
 obtain ⟨g,hg_rat,hhg⟩:=tQ h2 hB' hD' hB hD hphi2Sig hh_rat hh00
 refine ⟨g,hg_rat,?_⟩
 ext P
 have h1:f P=g (phi2Sig (phi2 P)):=by
  rw [hfh,hhg]; rfl
 have h2':phi2Sig (phi2 P)=(2 : ℤ)•P :=
  congr_arg (fun F:(Pt K A B) →+ _=>F P) hcomp
 rw [h1,h2',map_zsmul];rfl
end TwoIsogenyFactoring
section FermatDescent
variable {K:Type*} [Field K] [DecidableEq K]
lemma qbh [IsAlgClosed K] {A B:K}
   (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) :
   ∃ (r₁ r₂:K)
     (_:r₁^2+A*r₁+B=0)
     (_:r₂ = -A-r₁)
     (hN₁:(curveAB K A B).toAffine.Nonsingular r₁ 0)
     (hN₂:(curveAB K A B).toAffine.Nonsingular r₂ 0),let P₁:(Pt K A B):=pt00 A B hB
     let P₂:(Pt K A B) := .some r₁ 0 hN₁;let P₃:(Pt K A B) := .some r₂ 0 hN₂
     (2 : ℤ)•P₂=0/\(2 : ℤ)•P₃=0/\P₂+P₃=P₁ ∧
     (∀ P:(Pt K A B),(2 : ℤ)•P=0 →
       P=0\/P=P₁\/P=P₂\/P=P₃):=by
 let Pq:Polynomial K:=Polynomial.X^2+Polynomial.C A*Polynomial.X+Polynomial.C B
 have hPq_deg:Pq.natDegree=2:=by
   dsimp [Pq];rw [add_assoc,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
   · exact Polynomial.natDegree_X_pow 2
   · rw [Polynomial.natDegree_X_pow]
     refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
     · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le A _) (by simp)
     · simp
 have h4:Pq.degree≠0:=by
   intro h0;have:=Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0);omega
 obtain ⟨r₁,hr₁_root⟩:=IsAlgClosed.exists_root Pq h4
 have hr₁:r₁^2+A*r₁+B=0:=by
   simpa [Pq,Polynomial.IsRoot,eval_add,eval_mul,eval_pow,eval_C,eval_X] using hr₁_root
 let r₂:K := -A-r₁
 have h1:r₂^2+A*r₂+B=0:=by
   dsimp [r₂]; linear_combination hr₁
 have hN₁:(curveAB K A B).toAffine.Nonsingular r₁ 0:=by
   rw [curveAB_nonsingular_iff h2 hB hD];linear_combination -r₁*hr₁
 have hN₂:(curveAB K A B).toAffine.Nonsingular r₂ 0:=by
   rw [curveAB_nonsingular_iff h2 hB hD];linear_combination -r₂*h1
 have h3:r₁≠r₂:=by
   intro heq;apply hD
   have h2r:2*r₁+A=0:=by dsimp [r₂] at heq; linear_combination heq
   linear_combination (2*r₁+A)*h2r-4*hr₁
 refine ⟨r₁,r₂,hr₁,rfl,hN₁,hN₂,?_,?_,?_,?_⟩
 · rw [two_zsmul]
   exact Affine.Point.add_self_of_Y_eq (by simp [curveAB])
 · rw [two_zsmul]
   exact Affine.Point.add_self_of_Y_eq (by simp [curveAB])
 · rw [Affine.Point.add_of_X_ne h3,pt00];congr 1
   · rw [Affine.addX,Affine.slope_of_X_ne h3];simp [curveAB,r₂]
   · rw [Affine.addY,curveAB_negY,Affine.negAddY,Affine.slope_of_X_ne h3];simp
 · rintro (_ | ⟨x,y,hN⟩) h2P
   · exact Or.inl rfl
   · have h5:Affine.Point.some x y hN + .some x y hN=0:=by
       simpa [two_zsmul] using h2P
     have hy0:y=0:=by
       by_contra hyne
       have hYneg:y≠(curveAB K A B).toAffine.negY x y:=by
         rw [curveAB_negY];intro heq
         exact mul_ne_zero h2 hyne (by linear_combination heq)
       rw [Affine.Point.add_self_of_Y_ne hYneg] at h5;exact Affine.Point.some_ne_zero _ h5
     subst hy0
     have hcub:x*(x^2+A*x+B)=0:=by
       have:=(curveAB_nonsingular_iff h2 hB hD x 0).mp hN;linear_combination -this
     rcases mul_eq_zero.mp hcub with rfl | hquad
     · exact Or.inr (Or.inl rfl)
     · have hfac:(x-r₁)*(x-r₂)=0:=by
         dsimp [r₂];linear_combination hquad-hr₁
       rcases mul_eq_zero.mp hfac with hx1 | hx2
       · have hx:x=r₁:=sub_eq_zero.mp hx1;subst hx;exact Or.inr (Or.inr (Or.inl rfl))
       · have hx:x=r₂:=sub_eq_zero.mp hx2;subst hx;exact Or.inr (Or.inr (Or.inr rfl))
noncomputable def qaE {A B:K} (v:Fin 3->(Pt K A B) →+ (Pt K A B)):Matrix (Fin 3) (Fin 3) ℤ :=
 Matrix.of fun i j=>uy (v i) (v j)
lemma qbw [IsAlgClosed K] {A B:K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (v:Fin 3->(Pt K A B) →+ (Pt K A B)) (hv : ∀ i,ta A B (v i)) (g:(Pt K A B) →+ (Pt K A B)) (hg:ta A B g) (ε : Fin 3 → ℤ) (k:Fin 3) (hεk : ε k=1 ∨ ε k = -1) (hw : ∑ i:Fin 3,ε i•v i=(2 : ℤ)•g):4*(qaE (Function.update v k g)).det=(qaE v).det:=by
 let v':=Function.update v k g
 have hv' : ∀ i,ta A B (v' i):=by
   intro i
   by_cases hi:i=k
   · subst hi; simpa [v'] using hg
   · simpa [v',hi] using hv i
 let d:Fin 3 → ℤ := fun i=>if i=k then 2 else 1;let D:Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal d
 let T:Matrix (Fin 3) (Fin 3) ℤ :=
   Matrix.of fun i j=>if i=k then ε j else if i=j then 1 else 0
 have hrow : ∀ i:Fin 3,d i•v' i = ∑ a:Fin 3,T i a•v a:=by
   intro i
   by_cases hi:i=k
   · subst hi;simp only [d,v',T,↓reduceIte,Function.update_self,Matrix.of_apply];exact hw.symm
   · simp only [d,v',T,hi,↓reduceIte,Function.update_of_ne hi,one_zsmul,Matrix.of_apply];rw [Finset.sum_eq_single i]
     · simp
     · intro b _ hbi;simp [hbi.symm]
     · intro hmem;exact (hmem (Finset.mem_univ i)).elim
 have hmat:D*qaE v'*D.transpose=T*qaE v*T.transpose:=by
   ext i j
   have hL:(D*qaE v'*D.transpose) i j=uy (d i•v' i) (d j•v' j):=by
     simp only [D,Matrix.diagonal_transpose,Matrix.mul_apply,Matrix.diagonal_apply,qaE,Matrix.of_apply];rw [Finset.sum_eq_single j]
     · simp only [↓reduceIte];rw [Finset.sum_eq_single i]
       · simp only [↓reduceIte];rw [uI h2 hB hD hB hD (d i) (hv' i) (ue h2 hB hD hB hD (d j) (hv' j)),up h2 hB hD hB hD (d j) (hv' i) (hv' j)];ring
       · intro a _ hai; simp [hai.symm]
       · intro hm; exact (hm (Finset.mem_univ i)).elim
     · intro b _ hbj; simp [hbj]
     · intro hm; exact (hm (Finset.mem_univ j)).elim
   have hR:(T*qaE v*T.transpose) i j =
       uy (∑ a:Fin 3,T i a•v a) (∑ b:Fin 3,T j b•v b):=by
     rw [qbe h2 hB hD hB hD Finset.univ _ _
       (fun a _=>ue h2 hB hD hB hD (T i a) (hv a))
       (qb2 h2 hB hD hB hD Finset.univ _ fun b _ =>
         ue h2 hB hD hB hD (T j b) (hv b))]
     simp only [Matrix.mul_apply,Matrix.transpose_apply,qaE,Matrix.of_apply]
     simp_rw [Finset.sum_mul]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun a _ => ?_
     rw [qbM h2 hB hD hB hD Finset.univ _ _
       (ue h2 hB hD hB hD (T i a) (hv a))
       (fun b _=>ue h2 hB hD hB hD (T j b) (hv b))]
     refine Finset.sum_congr rfl fun b _ => ?_
     rw [uI h2 hB hD hB hD (T i a) (hv a) (ue h2 hB hD hB hD (T j b) (hv b)),up h2 hB hD hB hD (T j b) (hv a) (hv b)];ring
   rw [hL,hR,hrow i,hrow j]
 have hdet:=congr_arg Matrix.det hmat;rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hdet
 have hDdet:D.det=2:=by
   rw [Matrix.det_diagonal]
   fin_cases k <;> decide
 have hTdet:T.det = ε k:=by
   rw [Matrix.det_fin_three]
   fin_cases k <;> simp [T]
 have hεsq : ε k * ε k=1:=by
   rcases hεk with h | h <;> rw [h] <;> norm_num
 rw [hDdet,hTdet] at hdet;linear_combination hdet+(qaE v).det*hεsq
theorem qbd [IsAlgClosed K] {A B A' B':K} (h2:(2:K)≠0) (hB:B≠0) (hD:A^2-4*B≠0) (hB':B'≠0) (hD':A'^2-4*B'≠0) {phi2:(Pt K A B) →+ (curveAB K A' B').toAffine.Point} {phi2Sig:(curveAB K A' B').toAffine.Point →+ (Pt K A B)} (hphi2:ux A B A' B' phi2) (hphi2Sig:ux A' B' A B phi2Sig) (hphi2_comp:phi2Sig.comp phi2=(2 : ℤ)•AddMonoidHom.id (Pt K A B)) {iota:(Pt K A B) →+ (Pt K A B)} (hiota_rat:ta A B iota) (hiota_deg:deg iota=5) (hiota_add_deg:deg (AddMonoidHom.id (Pt K A B)+iota)=6) (hiota_swap : ∀ (x:K),x^2+A*x+B=0 → ∀ (h1:(curveAB K A B).toAffine.Nonsingular x 0) (h2N:(curveAB K A B).toAffine.Nonsingular (-A-x) 0),iota (.some x 0 h1) = .some (-A-x) 0 h2N) {p : ℕ} {psi:(Pt K A B) →+ (Pt K A B)} (hpsi_rat:ta A B psi) (hpsi_deg:deg psi=2*p) (hpsi_comm:psi.comp iota=iota.comp psi) : ∃ x' y' : ℤ,2*(p : ℤ)=x'^2+5*y'^2/\psi=x'•AddMonoidHom.id (Pt K A B)+y'•iota:=by
 let idE:=AddMonoidHom.id (Pt K A B);have h3:ta A B idE:=qa7 A B;have hg:deg idE=1:=qca h2 hB hD
 have h9:uy idE idE=2:=by
   rw [qa0 h2 hB hD hB hD h3,hg]; norm_num
 have h5:uy iota iota=10:=by
   rw [qa0 h2 hB hD hB hD hiota_rat,hiota_deg]; norm_num
 have h6:uy idE iota=0:=by
   rw [uy,hiota_add_deg,hg,hiota_deg]; norm_num
 have h8:uy iota idE=0:=by
   rw [uS,h6]
 let s : ℤ := uy idE psi;let t : ℤ := uy iota psi
 let u:(Pt K A B) →+ (Pt K A B) :=
   (10 : ℤ)•psi-(5*s)•idE-t•iota
 have hl:ta A B u :=
   uD h2 hB hD hB hD
     (uD h2 hB hD hB hD (ue h2 hB hD hB hD 10 hpsi_rat) (ue h2 hB hD hB hD (5*s) h3))
     (ue h2 hB hD hB hD t hiota_rat)
 have hr:u.comp iota=iota.comp u:=by
   ext P
   have hpsiP:psi (iota P)=iota (psi P) :=
     congr_arg (fun F:(Pt K A B) →+ _=>F P) hpsi_comm
   simp only [u,idE,comp_apply,AddMonoidHom.sub_apply,zsmul_apply,id_apply,map_sub,map_zsmul,hpsiP]
 have hh:uy idE u=0:=by
   dsimp [u];rw [tH h2 hB hD hB hD h3 (uD h2 hB hD hB hD (ue h2 hB hD hB hD 10 hpsi_rat) (ue h2 hB hD hB hD (5*s) h3)) (ue h2 hB hD hB hD t hiota_rat),tH h2 hB hD hB hD h3 (ue h2 hB hD hB hD 10 hpsi_rat) (ue h2 hB hD hB hD (5*s) h3),up h2 hB hD hB hD 10 h3 hpsi_rat,up h2 hB hD hB hD (5*s) h3 h3,up h2 hB hD hB hD t h3 hiota_rat,h9,h6];dsimp [s]; ring
 have hd:uy iota u=0:=by
   dsimp [u];rw [tH h2 hB hD hB hD hiota_rat (uD h2 hB hD hB hD (ue h2 hB hD hB hD 10 hpsi_rat) (ue h2 hB hD hB hD (5*s) h3)) (ue h2 hB hD hB hD t hiota_rat),tH h2 hB hD hB hD hiota_rat (ue h2 hB hD hB hD 10 hpsi_rat) (ue h2 hB hD hB hD (5*s) h3),up h2 hB hD hB hD 10 hiota_rat hpsi_rat,up h2 hB hD hB hD (5*s) hiota_rat h3,up h2 hB hD hB hD t hiota_rat hiota_rat,h8,h5];dsimp [t]; ring
 have hu0:u=0:=by
   by_contra hu_ne
   let Pred : ℕ → Prop:=fun n =>
     0 < n ∧ ∃ v:Fin 3->(Pt K A B) →+ (Pt K A B),(∀ i,ta A B (v i))/\(∀ i,(v i).comp iota=iota.comp (v i)) ∧
       (qaE v).det=(n : ℤ)
   have hdeg_u_pos:0 < deg u:=by
     have h0:deg u≠0:=fun h=>hu_ne ((qad h2 hB hD hB hD hl).mp h);omega
   have hex : ∃ n,Pred n:=by
     refine ⟨40*deg u,by omega,![idE,iota,u],?_,?_,?_⟩
     · intro i; fin_cases i <;> assumption
     · intro i
       fin_cases i
       · ext P; rfl
       · rfl
       · exact hr
     · rw [Matrix.det_fin_three];simp only [qaE,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];rw [h9,h5,h6,h8,hh,hd,uS u idE,hh,uS u iota,hd,qa0 h2 hB hD hB hD hl];push_cast;ring
   classical
   let m:=Nat.find hex;obtain ⟨hm_pos,v,hv_rat,hv_comm,hv_det⟩:=Nat.find_spec hex;obtain ⟨r₁,r₂,hr₁,hr₂,hN₁,hN₂,h2P2,_,hP23,hclass⟩:=qbh h2 hB hD;let P₁:(Pt K A B):=pt00 A B hB;let P₂:(Pt K A B) := .some r₁ 0 hN₁;let P₃:(Pt K A B) := .some r₂ 0 hN₂
   have hv:iota P₂=P₃:=by
     dsimp [P₂,P₃];have:=hiota_swap r₁ hr₁ hN₁ (hr₂ ▸ hN₂);subst hr₂;exact this
   let f_fin:Fin 4->(Pt K A B) := ![0,P₁,P₂,P₃]
   let comb:(Fin 2 × Fin 2 × Fin 2)->(Pt K A B) →+ (Pt K A B) :=
     fun c=>(c.1.val : ℤ)•v 0+(c.2.1.val : ℤ)•v 1+(c.2.2.val : ℤ)•v 2
   have he : ∀ c:Fin 2 × Fin 2 × Fin 2,∃ j:Fin 4,f_fin j=comb c P₂:=by
     intro c
     have h2c:(2 : ℤ)•comb c P₂=0:=by rw [← map_zsmul,h2P2,map_zero]
     rcases hclass _ h2c with h1 | h1 | h1 | h1
     · exact ⟨0,h1.symm⟩
     · exact ⟨1,h1.symm⟩
     · exact ⟨2,h1.symm⟩
     · exact ⟨3,h1.symm⟩
   have hcard:Fintype.card (Fin 4) < Fintype.card (Fin 2 × Fin 2 × Fin 2):=by decide
   obtain ⟨c,c',hcc',hidx_eq⟩ :=
     Fintype.exists_ne_map_eq_of_card_lt (fun c=>(he c).choose) hcard
   have hn:comb c P₂=comb c' P₂:=by
     rw [← (he c).choose_spec,hidx_eq,(he c').choose_spec]
   let ε : Fin 3 → ℤ := ![((c.1.val : ℤ)-(c'.1.val : ℤ)),((c.2.1.val : ℤ)-(c'.2.1.val : ℤ)),((c.2.2.val : ℤ)-(c'.2.2.val : ℤ))]
   have hε_vals : ∀ i:Fin 3,ε i=0 ∨ ε i=1 ∨ ε i = -1:=by
     intro i
     fin_cases i
     · dsimp [ε]; have:=c.1.isLt; have:=c'.1.isLt; omega
     · dsimp [ε]; have:=c.2.1.isLt; have:=c'.2.1.isLt; omega
     · dsimp [ε]; have:=c.2.2.isLt; have:=c'.2.2.isLt; omega
   have hex_k : ∃ k:Fin 3,ε k=1 ∨ ε k = -1:=by
     by_contra hnone
     push Not at hnone
     have h0 : ε 0=0:=by rcases hε_vals 0 with h | h | h; exact h; exact ((hnone 0).1 h).elim; exact ((hnone 0).2 h).elim
     have h1 : ε 1=0:=by rcases hε_vals 1 with h | h | h; exact h; exact ((hnone 1).1 h).elim; exact ((hnone 1).2 h).elim
     have h2' : ε 2=0:=by rcases hε_vals 2 with h | h | h; exact h; exact ((hnone 2).1 h).elim; exact ((hnone 2).2 h).elim
     apply hcc';simp only [ε,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2'
     exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
   obtain ⟨k,hεk⟩:=hex_k
   let w:(Pt K A B) →+ (Pt K A B) :=
     ∑ i:Fin 3,ε i•v i
   have hj:w=comb c-comb c':=by
     ext P
     simp only [w,comb,Fin.sum_univ_three,ε,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,zsmul_apply];simp only [sub_zsmul];abel
   have hx:ta A B w :=
     qb2 h2 hB hD hB hD Finset.univ _ fun i _ =>
       ue h2 hB hD hB hD (ε i) (hv_rat i)
   have hf:w.comp iota=iota.comp w:=by
     ext P
     simp only [w,comp_apply,AddMonoidHom.finsetSum_apply,zsmul_apply,map_sum,map_zsmul]
     refine Finset.sum_congr rfl fun i _ => ?_
     have hi:=congr_arg (fun F:(Pt K A B) →+ _=>F P) (hv_comm i);exact congr_arg (ε i • ·) hi
   have hwP2:w P₂=0:=by
     rw [hj];change comb c P₂-comb c' P₂=0;exact sub_eq_zero.mpr hn
   have hwP3:w P₃=0:=by
     rw [← hv];have hc:=congr_arg (fun F:(Pt K A B) →+ _=>F P₂) hf;change w (iota P₂)=iota (w P₂) at hc;rw [hc,hwP2,map_zero]
   have hq : ∀ P:(Pt K A B),(2 : ℤ)•P=0->w P=0:=by
     intro P h2P
     rcases hclass P h2P with rfl | rfl | rfl | rfl
     · exact map_zero w
     · rw [← hP23,map_add];change w P₂+w P₃=0;rw [hwP2,hwP3,add_zero]
     · exact hwP2
     · exact hwP3
   obtain ⟨g,hg_rat,hwg⟩ :=
     qa9 h2 hB hD hB' hD' hphi2 hphi2Sig hphi2_comp hx hq
   have hwg2:w=(2 : ℤ)•g:=by
     ext P
     have:=congr_arg (fun F:(Pt K A B) →+ _=>F P) hwg
     simpa using this
   have hw:g.comp iota=iota.comp g:=by
     apply sub_eq_zero.mp
     refine qb1 h2 hB hD hB hD (n:=2) (by norm_num)
       (uD h2 hB hD hB hD (tp h2 hB hD hB hD hB hD hg_rat hiota_rat) (tp h2 hB hD hB hD hB hD hiota_rat hg_rat)) ?_
     ext P
     have h1:=congr_arg (fun F:(Pt K A B) →+ _=>F P) hf;have h2':=congr_arg (fun F:(Pt K A B) →+ _=>F (iota P)) hwg2;have h3':=congr_arg (fun F:(Pt K A B) →+ _=>F P) hwg2;simp only [comp_apply,zsmul_apply,AddMonoidHom.sub_apply,AddMonoidHom.zero_apply] at h1 h2' h3' ⊢;rw [smul_sub,← h2',h1,h3',map_zsmul,sub_self]
   have hdet4:=qbw h2 hB hD v hv_rat g hg_rat ε k hεk hwg2;rw [hv_det] at hdet4
   have hu:0 < (qaE (Function.update v k g)).det:=by omega
   let m' : ℕ := (qaE (Function.update v k g)).det.toNat;have hm:(m' : ℤ)=(qaE (Function.update v k g)).det:=Int.toNat_of_nonneg hu.le
   have hy:m' < m:=by omega
   have ho:Pred m':=by
     refine ⟨by omega,Function.update v k g,?_,?_,hm.symm⟩
     · intro i
       by_cases hi:i=k
       · subst hi; simpa using hg_rat
       · simpa [hi] using hv_rat i
     · intro i
       by_cases hi:i=k
       · subst hi; simpa using hw
       · simpa [hi] using hv_comm i
   exact Nat.find_min hex hy ho
 have hp:(10 : ℤ)•psi=(5*s)•idE+t•iota:=by
   have h0:(10 : ℤ)•psi-((5*s)•idE+t•iota)=0:=by
     rw [sub_add_eq_sub_sub];exact hu0
   exact sub_eq_zero.mp h0
 have hk : ∀ a b : ℤ,uy (a•idE+b•iota) (a•idE+b•iota)=2*(a^2+5*b^2):=by
   intro a b;have ha:=ue h2 hB hD hB hD a h3;have hb:=ue h2 hB hD hB hD b hiota_rat
   rw [tl h2 hB hD hB hD ha hb (uU h2 hB hD hB hD ha hb),qb7 h2 hB hD hB hD ha ha hb,qb7 h2 hB hD hB hD hb ha hb,uI h2 hB hD hB hD a h3 ha,up h2 hB hD hB hD a h3 h3,uI h2 hB hD hB hD a h3 hb,up h2 hB hD hB hD b h3 hiota_rat,uI h2 hB hD hB hD b hiota_rat ha,up h2 hB hD hB hD a hiota_rat h3,uI h2 hB hD hB hD b hiota_rat hb,up h2 hB hD hB hD b hiota_rat hiota_rat,h9,h5,h6,h8]
   ring
 have hB10:=congr_arg (fun F=>uy F F) hp;rw [qa0 h2 hB hD hB hD (ue h2 hB hD hB hD 10 hpsi_rat),qbg h2 hB hD hB hD 10 hpsi_rat,hpsi_deg,hk] at hB10
 have h40p:40*(p : ℤ)=5*s^2+t^2:=by
   push_cast at hB10;linarith
 have ht5:5 ∣ t:=by
   have hmod:(t % 5)^2 % 5=0:=by
     have h1:(5*s^2+t^2) % 5=0:=by rw [← h40p]; omega
     have h2':t^2 % 5=0:=by omega
     have h3':(t % 5)^2 % 5=t^2 % 5:=by
       rw [sq,sq,Int.mul_emod,Int.emod_emod,← Int.mul_emod]
     omega
   have hlo:0<=t % 5:=Int.emod_nonneg t (by norm_num)
   have hhi:t % 5 < 5:=Int.emod_lt_of_pos t (by norm_num)
   have ht0:t % 5=0:=by
     interval_cases h:t % 5 <;> omega
   exact Int.dvd_of_emod_eq_zero ht0
 obtain ⟨t',ht'⟩:=ht5
 have h8p:8*(p : ℤ)=s^2+5*t'^2:=by
   rw [ht'] at h40p;linarith
 have hs2:2 ∣ s/\2 ∣ t':=by
   have hsq : ∀ z : ℤ,z^2 % 4=(z % 2)^2 % 4:=by
     intro z
     have hdiv:2*(z/2)+z % 2=z:=by omega
     have h4:z^2=4*((z/2)^2+(z/2)*(z % 2))+(z % 2)^2:=by
       linear_combination (z+2*(z/2)+z % 2)*hdiv.symm
     omega
   have hmod:((s % 2)^2+5*(t' % 2)^2) % 4=0:=by
     have hs4:=hsq s;have ht4:=hsq t';omega
   have hs_lo:0<=s % 2:=Int.emod_nonneg s (by norm_num)
   have hs_hi:s % 2 < 2:=Int.emod_lt_of_pos s (by norm_num)
   have ht_lo:0<=t' % 2:=Int.emod_nonneg t' (by norm_num)
   have ht_hi:t' % 2 < 2:=Int.emod_lt_of_pos t' (by norm_num)
   constructor
   · apply Int.dvd_of_emod_eq_zero
     interval_cases hs:s % 2 <;> interval_cases ht:t' % 2 <;> omega
   · apply Int.dvd_of_emod_eq_zero
     interval_cases hs:s % 2 <;> interval_cases ht:t' % 2 <;> omega
 obtain ⟨⟨x',hx'⟩,⟨y',hy'⟩⟩:=hs2
 refine ⟨x',y',?_,?_⟩
 · rw [hx',hy'] at h8p;linarith
 · apply sub_eq_zero.mp
   refine qb1 h2 hB hD hB hD (n:=10) (by norm_num)
     (uD h2 hB hD hB hD hpsi_rat (uU h2 hB hD hB hD (ue h2 hB hD hB hD x' h3) (ue h2 hB hD hB hD y' hiota_rat))) ?_
   ext P
   have h1:=congr_arg (fun F:(Pt K A B) →+ _=>F P) hp;simp only [zsmul_apply,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.zero_apply] at h1 ⊢;rw [smul_sub,h1,hx',ht',hy',smul_add,← mul_zsmul,← mul_zsmul]
   have h10x:5*(2*x')=10*x':=by ring
   have h10y:5*(2*y')=10*y':=by ring
   rw [h10x,h10y,sub_self]
theorem tM [IsAlgClosed K] {A B A' B':K}
  (h2:(2:K)≠0)
  (hB:B≠0) (hD:A^2-4*B≠0)
  (hB':B'≠0) (hD':A'^2-4*B'≠0)
  {phi2:(Pt K A B) →+ (curveAB K A' B').toAffine.Point}
  {phi2Sig:(curveAB K A' B').toAffine.Point →+ (Pt K A B)}
  (hphi2:ux A B A' B' phi2)
  (hphi2_comp:phi2Sig.comp phi2=(2 : ℤ)•AddMonoidHom.id (Pt K A B))
  {phi_p:(Pt K A B) →+ (curveAB K A' B').toAffine.Point}
  (hphip_rat:ub A B A' B' phi_p)
  {eta:(Pt K A B) →+ (curveAB K A' B').toAffine.Point}
  {etaHat:(curveAB K A' B').toAffine.Point →+ (Pt K A B)}
  (hetaHat_rat:ub A' B' A B etaHat)
  (heta_etaHat:eta.comp etaHat=(3 : ℤ)•AddMonoidHom.id (curveAB K A' B').toAffine.Point)
  {iota:(Pt K A B) →+ (Pt K A B)}
  (hiota_rat:ta A B iota)
  (hiota_sq:iota.comp iota=(-5 : ℤ)•AddMonoidHom.id (Pt K A B))
  (hetaHat_phi2:etaHat.comp phi2=AddMonoidHom.id (Pt K A B)-iota)
  {p : ℕ} (hp_odd:p % 2=1) {x' y' : ℤ}
  (hrep:2*(p : ℤ)=x'^2+5*y'^2)
  (hpsi:phi2Sig.comp phi_p=x'•AddMonoidHom.id (Pt K A B)+y'•iota) :
  let a : ℤ := (x'+5*y')/2;let b : ℤ := (y'-x')/2
  2*a=x'+5*y'/\2*b=y'-x' ∧
   (3 : ℤ)•phi_p=eta.comp (a•AddMonoidHom.id (Pt K A B)+b•iota):=by
 intro a b
 have hodd_xy:x' % 2=1/\y' % 2=1:=by
  have hsq : ∀ z : ℤ,z^2 % 4=(z % 2)^2 % 4:=by
   intro z
   have hdiv:2*(z/2)+z % 2=z:=by omega
   have h4:z^2=4*((z/2)^2+(z/2)*(z % 2))+(z % 2)^2:=by
    linear_combination (z+2*(z/2)+z % 2)*hdiv.symm
   omega
  have hmod:((x' % 2)^2+5*(y' % 2)^2) % 4=2:=by
   have hx4:=hsq x';have hy4:=hsq y';omega
  have hx_lo:0<=x' % 2:=Int.emod_nonneg x' (by norm_num)
  have hx_hi:x' % 2 < 2:=Int.emod_lt_of_pos x' (by norm_num)
  have hy_lo:0<=y' % 2:=Int.emod_nonneg y' (by norm_num)
  have hy_hi:y' % 2 < 2:=Int.emod_lt_of_pos y' (by norm_num)
  interval_cases hx:x' % 2 <;> interval_cases hy:y' % 2 <;> omega
 have ha2:2*a=x'+5*y':=by dsimp [a]; omega
 have hb2:2*b=y'-x':=by dsimp [b]; omega
 refine ⟨ha2,hb2,?_⟩
 have h0:phi2.comp phi2Sig=(2 : ℤ)•AddMonoidHom.id (curveAB K A' B').toAffine.Point:=by
  ext Q
  obtain ⟨P,rfl⟩:=uJ h2 hB hD hphi2 Q;have h1:=congr_arg (fun F:(Pt K A B) →+ _=>F P) hphi2_comp;change phi2 (phi2Sig (phi2 P))=(2 : ℤ)•phi2 P;change phi2Sig (phi2 P)=(2 : ℤ)•P at h1;rw [h1,map_zsmul]
 let idE:=AddMonoidHom.id (Pt K A B)
 have h2eq:(2 : ℤ)•(etaHat.comp phi_p)=(2 : ℤ)•(a•idE+b•iota):=by
  ext P
  have hL:((2 : ℤ)•(etaHat.comp phi_p)) P=etaHat (phi2 (phi2Sig (phi_p P))):=by
   have h1:=congr_arg (fun F:(curveAB K A' B').toAffine.Point →+ _=>F (phi_p P)) h0;change phi2 (phi2Sig (phi_p P))=(2 : ℤ)•phi_p P at h1;rw [h1,map_zsmul];rfl
  have hR1:etaHat (phi2 (phi2Sig (phi_p P)))=(idE-iota) (x'•P+y'•iota P):=by
   have h1:=congr_arg (fun F:(Pt K A B) →+ _=>F P) hpsi;change phi2Sig (phi_p P)=x'•P+y'•iota P at h1;have h2':=congr_arg (fun F:(Pt K A B) →+ _=>F (phi2Sig (phi_p P))) hetaHat_phi2;change etaHat (phi2 (phi2Sig (phi_p P)))=(idE-iota) (phi2Sig (phi_p P)) at h2';rw [h2',h1]
  have h3:iota (iota P)=(-5 : ℤ)•P :=
   congr_arg (fun F:(Pt K A B) →+ _=>F P) hiota_sq
  rw [hL,hR1];simp only [idE,AddMonoidHom.sub_apply,id_apply,zsmul_apply,AddMonoidHom.add_apply,map_add,map_zsmul,h3]
  rw [smul_add,← mul_zsmul,← mul_zsmul,ha2,hb2,smul_sub,smul_sub,← mul_zsmul,show y' * -5 = -(5*y') by ring,neg_zsmul,sub_neg_eq_add,add_zsmul,sub_zsmul]
  abel
 have hbeta:etaHat.comp phi_p=a•idE+b•iota:=by
  apply sub_eq_zero.mp
  refine qb1 h2 hB hD hB hD (n:=2) (by norm_num)
   (uD h2 hB hD hB hD (tp h2 hB hD hB' hD' hB hD hetaHat_rat hphip_rat) (uU h2 hB hD hB hD (ue h2 hB hD hB hD a (qa7 A B)) (ue h2 hB hD hB hD b hiota_rat))) ?_
  rw [smul_sub,h2eq,sub_self]
 ext P
 have h1:=congr_arg (fun F:(Pt K A B) →+ _=>eta (F P)) hbeta;have h2':=congr_arg (fun F:(curveAB K A' B').toAffine.Point →+ _=>F (phi_p P)) heta_etaHat;change (3 : ℤ)•phi_p P=eta ((a•idE+b•iota) P);change eta (etaHat (phi_p P))=(3 : ℤ)•phi_p P at h2';rw [← h2'];exact h1
end FermatDescent
end RE
namespace QC
open Polynomial
structure Z2 where
 a : ℤ
 b : ℤ
def Z2.zero:Z2:=⟨0,0⟩
def Z2.one:Z2:=⟨1,0⟩
def Z2.add (x y:Z2):Z2:=⟨x.a+y.a,x.b+y.b⟩
def Z2.neg (x:Z2):Z2:=⟨-x.a,-x.b⟩
def Z2.mul (x y:Z2):Z2:=⟨x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a⟩
def Z2.mulW4 (x:Z2):Z2:=⟨x.a+5*x.b,x.a+x.b⟩
lemma Z2.ext {x y:Z2} (ha:x.a=y.a) (hb:x.b=y.b):x=y:=by
 cases x; cases y; simp only at ha hb; rw [ha,hb]
instance:Zero Z2:=⟨Z2.zero⟩
instance:One Z2:=⟨Z2.one⟩
instance:Add Z2:=⟨Z2.add⟩
instance:Neg Z2:=⟨Z2.neg⟩
instance:Mul Z2:=⟨Z2.mul⟩
lemma Z2.zero_def:(0:Z2)=⟨0,0⟩:=rfl
lemma Z2.one_def:(1:Z2)=⟨1,0⟩:=rfl
lemma Z2.add_def (x y:Z2):x+y=⟨x.a+y.a,x.b+y.b⟩:=rfl
lemma Z2.neg_def (x:Z2) : -x=⟨-x.a,-x.b⟩:=rfl
lemma Z2.mul_def (x y:Z2):x*y=⟨x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a⟩:=rfl
instance:CommRing Z2 :=
 CommRing.ofMinimalAxioms
  (fun x y z=>by apply Z2.ext <;> simp only [Z2.add_def] <;> ring)
  (fun x=>by apply Z2.ext <;> simp only [Z2.add_def,Z2.zero_def] <;> ring)
  (fun x=>by apply Z2.ext <;> simp only [Z2.add_def,Z2.neg_def,Z2.zero_def] <;> ring)
  (fun x y z=>by apply Z2.ext <;> simp only [Z2.mul_def] <;> ring)
  (fun x y=>by apply Z2.ext <;> simp only [Z2.mul_def] <;> ring)
  (fun x=>by apply Z2.ext <;> simp only [Z2.mul_def,Z2.one_def] <;> ring)
  (fun x y z=>by apply Z2.ext <;> simp only [Z2.add_def,Z2.mul_def] <;> ring)
def Z2.eval {K:Type*} [CommRing K] (s5:K) (x:Z2):K :=
 (x.a:K)+(x.b:K)*s5
def Z2.evalHom {K:Type*} [CommRing K] (s5:K) (hs5:s5^2=5):Z2 →+* K where
 toFun:=Z2.eval s5
 map_one':=by simp [Z2.eval,Z2.one_def]
 map_mul' x y:=by
   simp only [Z2.eval,Z2.mul_def];push_cast;linear_combination (x.b:K)*(y.b:K)*(-hs5)
 map_zero':=by simp [Z2.eval,Z2.zero_def]
 map_add' x y:=by
   simp only [Z2.eval,Z2.add_def];push_cast;ring
structure Z4 where
 a : ℤ
 b : ℤ
 c : ℤ
 d : ℤ
def Z4.zero:Z4:=⟨0,0,0,0⟩
def Z4.one:Z4:=⟨1,0,0,0⟩
def Z4.add (x y:Z4):Z4:=⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def Z4.neg (x:Z4):Z4:=⟨-x.a,-x.b,-x.c,-x.d⟩
def Z4.mul (x y:Z4):Z4 :=
 ⟨x.a*y.a+5*x.b*y.b-x.c*y.c-5*x.d*y.d,x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,x.a*y.c+5*x.b*y.d+x.c*y.a+5*x.d*y.b,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def Z4.mulW4 (x:Z4):Z4:=⟨x.a+5*x.b,x.a+x.b,x.c+5*x.d,x.c+x.d⟩
lemma Z4.ext {x y:Z4} (ha:x.a=y.a) (hb:x.b=y.b) (hc:x.c=y.c) (hd:x.d=y.d):x=y:=by
 cases x; cases y; simp only at ha hb hc hd; rw [ha,hb,hc,hd]
instance:Zero Z4:=⟨Z4.zero⟩
instance:One Z4:=⟨Z4.one⟩
instance:Add Z4:=⟨Z4.add⟩
instance:Neg Z4:=⟨Z4.neg⟩
instance:Mul Z4:=⟨Z4.mul⟩
lemma Z4.zero_def:(0:Z4)=⟨0,0,0,0⟩:=rfl
lemma Z4.one_def:(1:Z4)=⟨1,0,0,0⟩:=rfl
lemma Z4.add_def (x y:Z4):x+y=⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩:=rfl
lemma Z4.neg_def (x:Z4) : -x=⟨-x.a,-x.b,-x.c,-x.d⟩:=rfl
lemma Z4.mul_def (x y:Z4):x*y=⟨x.a*y.a+5*x.b*y.b-x.c*y.c-5*x.d*y.d,x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,x.a*y.c+5*x.b*y.d+x.c*y.a+5*x.d*y.b,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩:=rfl
instance:CommRing Z4 :=
 CommRing.ofMinimalAxioms
  (fun x y z=>by apply Z4.ext <;> simp only [Z4.add_def] <;> ring)
  (fun x=>by apply Z4.ext <;> simp only [Z4.add_def,Z4.zero_def] <;> ring)
  (fun x=>by apply Z4.ext <;> simp only [Z4.add_def,Z4.neg_def,Z4.zero_def] <;> ring)
  (fun x y z=>by apply Z4.ext <;> simp only [Z4.mul_def] <;> ring)
  (fun x y=>by apply Z4.ext <;> simp only [Z4.mul_def] <;> ring)
  (fun x=>by apply Z4.ext <;> simp only [Z4.mul_def,Z4.one_def] <;> ring)
  (fun x y z=>by apply Z4.ext <;> simp only [Z4.add_def,Z4.mul_def] <;> ring)
def Z4.eval {K:Type*} [CommRing K] (s5 im:K) (x:Z4):K :=
 (x.a:K)+(x.b:K)*s5+(x.c:K)*im+(x.d:K)*im*s5
def Z4.evalHom {K:Type*} [CommRing K] (s5 im:K)
   (hs5:s5^2=5) (him:im^2 = -1):Z4 →+* K where
 toFun:=Z4.eval s5 im
 map_one':=by simp [Z4.eval,Z4.one_def]
 map_mul' x y:=by
   simp only [Z4.eval,Z4.mul_def];push_cast;linear_combination
     (-(x.b:K)*(y.b:K)+(x.d:K)*(y.d:K)-((x.b:K)*(y.d:K)+(x.d:K)*(y.b:K))*im)*hs5 +
     (-((x.c:K)*(y.c:K))-(x.d:K)*(y.d:K)*s5^2-((x.c:K)*(y.d:K)+(x.d:K)*(y.c:K))*s5)*him
 map_zero':=by simp [Z4.eval,Z4.zero_def]
 map_add' x y:=by
   simp only [Z4.eval,Z4.add_def];push_cast;ring
structure Z8 where
 c0:Z2
 c1:Z2
 c2:Z2
 c3:Z2
def Z8.zero:Z8:=⟨Z2.zero,Z2.zero,Z2.zero,Z2.zero⟩
def Z8.one:Z8:=⟨Z2.one,Z2.zero,Z2.zero,Z2.zero⟩
def Z8.add (x y:Z8):Z8 :=
 ⟨Z2.add x.c0 y.c0,Z2.add x.c1 y.c1,Z2.add x.c2 y.c2,Z2.add x.c3 y.c3⟩
def Z8.neg (x:Z8):Z8 :=
 ⟨Z2.neg x.c0,Z2.neg x.c1,Z2.neg x.c2,Z2.neg x.c3⟩
def Z8.mul (x y:Z8):Z8 :=
 ⟨Z2.add (Z2.mul x.c0 y.c0) (Z2.mulW4 (Z2.add (Z2.add (Z2.mul x.c1 y.c3) (Z2.mul x.c2 y.c2)) (Z2.mul x.c3 y.c1))),Z2.add (Z2.add (Z2.mul x.c0 y.c1) (Z2.mul x.c1 y.c0)) (Z2.mulW4 (Z2.add (Z2.mul x.c2 y.c3) (Z2.mul x.c3 y.c2))),Z2.add (Z2.add (Z2.add (Z2.mul x.c0 y.c2) (Z2.mul x.c1 y.c1)) (Z2.mul x.c2 y.c0)) (Z2.mulW4 (Z2.mul x.c3 y.c3)),Z2.add (Z2.add (Z2.add (Z2.mul x.c0 y.c3) (Z2.mul x.c1 y.c2)) (Z2.mul x.c2 y.c1)) (Z2.mul x.c3 y.c0)⟩
def Z8.ofZ2 (x:Z2):Z8:=⟨x,Z2.zero,Z2.zero,Z2.zero⟩
def Z8.smulZ2 (c:Z2) (x:Z8):Z8 :=
 ⟨Z2.mul c x.c0,Z2.mul c x.c1,Z2.mul c x.c2,Z2.mul c x.c3⟩
lemma Z8.ext {x y:Z8} (h0:x.c0=y.c0) (h1:x.c1=y.c1) (h2:x.c2=y.c2) (h3:x.c3=y.c3):x=y:=by
 cases x; cases y; simp only at h0 h1 h2 h3; rw [h0,h1,h2,h3]
lemma Z2.mulW4_eq (x:Z2):Z2.mulW4 x=⟨1,1⟩*x:=by
 apply Z2.ext <;> simp only [Z2.mul_def,Z2.mulW4] <;> ring
instance:Zero Z8:=⟨Z8.zero⟩
instance:One Z8:=⟨Z8.one⟩
instance:Add Z8:=⟨Z8.add⟩
instance:Neg Z8:=⟨Z8.neg⟩
instance:Mul Z8:=⟨Z8.mul⟩
lemma Z8.zero_def:(0:Z8)=⟨0,0,0,0⟩:=rfl
lemma Z8.one_def:(1:Z8)=⟨1,0,0,0⟩:=rfl
lemma Z8.add_def (x y:Z8):x+y=⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2,x.c3+y.c3⟩:=rfl
lemma Z8.neg_def (x:Z8) : -x=⟨-x.c0,-x.c1,-x.c2,-x.c3⟩:=rfl
lemma Z8.mul_def (x y:Z8):x*y=⟨x.c0*y.c0+⟨1,1⟩*(x.c1*y.c3+x.c2*y.c2+x.c3*y.c1),x.c0*y.c1+x.c1*y.c0+⟨1,1⟩*(x.c2*y.c3+x.c3*y.c2),x.c0*y.c2+x.c1*y.c1+x.c2*y.c0+⟨1,1⟩*(x.c3*y.c3),x.c0*y.c3+x.c1*y.c2+x.c2*y.c1+x.c3*y.c0⟩:=by
 apply Z8.ext
 · change Z2.add (Z2.mul x.c0 y.c0)
     (Z2.mulW4 (Z2.add (Z2.add (Z2.mul x.c1 y.c3) (Z2.mul x.c2 y.c2)) (Z2.mul x.c3 y.c1)))=_
   rw [Z2.mulW4_eq]; rfl
 · change Z2.add (Z2.add (Z2.mul x.c0 y.c1) (Z2.mul x.c1 y.c0))
     (Z2.mulW4 (Z2.add (Z2.mul x.c2 y.c3) (Z2.mul x.c3 y.c2)))=_
   rw [Z2.mulW4_eq]; rfl
 · change Z2.add (Z2.add (Z2.add (Z2.mul x.c0 y.c2) (Z2.mul x.c1 y.c1)) (Z2.mul x.c2 y.c0))
     (Z2.mulW4 (Z2.mul x.c3 y.c3))=_
   rw [Z2.mulW4_eq]; rfl
 · rfl
instance:CommRing Z8 :=
 CommRing.ofMinimalAxioms
  (fun x y z=>by apply Z8.ext <;> simp only [Z8.add_def] <;> ring)
  (fun x=>by apply Z8.ext <;> simp only [Z8.add_def,Z8.zero_def] <;> ring)
  (fun x=>by apply Z8.ext <;> simp only [Z8.add_def,Z8.neg_def,Z8.zero_def] <;> ring)
  (fun x y z=>by apply Z8.ext <;> simp only [Z8.mul_def] <;> ring)
  (fun x y=>by apply Z8.ext <;> simp only [Z8.mul_def] <;> ring)
  (fun x=>by apply Z8.ext <;> simp only [Z8.mul_def,Z8.one_def] <;> ring)
  (fun x y z=>by apply Z8.ext <;> simp only [Z8.add_def,Z8.mul_def] <;> ring)
def Z8.ofZ2Hom:Z2 →+* Z8 where
 toFun:=Z8.ofZ2
 map_one':=rfl
 map_mul' x y:=by
   have hz:Z2.zero=(0:Z2):=rfl;apply Z8.ext <;> simp only [Z8.mul_def,Z8.ofZ2,hz] <;> ring
 map_zero':=rfl
 map_add' x y:=by
   have hz:Z2.zero=(0:Z2):=rfl;apply Z8.ext <;> simp only [Z8.add_def,Z8.ofZ2,hz] <;> ring
lemma Z8.ofZ2Hom_apply (x:Z2):Z8.ofZ2Hom x=Z8.ofZ2 x:=rfl
lemma Z8.smulZ2_eq (c:Z2) (x:Z8):Z8.smulZ2 c x=Z8.ofZ2Hom c*x:=by
 have hz:Z2.zero=(0:Z2):=rfl;have hmul : ∀ a b:Z2,Z2.mul a b=a*b:=fun _ _=>rfl;apply Z8.ext <;> simp only [Z8.mul_def,Z8.ofZ2Hom_apply,Z8.ofZ2,Z8.smulZ2,hz,hmul] <;> ring
def Z8.eval {K:Type*} [CommRing K] (s5 w:K) (x:Z8):K :=
 Z2.eval s5 x.c0+Z2.eval s5 x.c1*w+Z2.eval s5 x.c2*w^2+Z2.eval s5 x.c3*w^3
def Z8.evalHom {K:Type*} [CommRing K] (s5 w:K)
   (hs5:s5^2=5) (hw4:w^4=1+s5):Z8 →+* K where
 toFun:=Z8.eval s5 w
 map_one':=by
   simp [Z8.eval,Z8.one_def,Z2.eval,Z2.one_def,Z2.zero_def]
 map_mul' x y:=by
   let f:=Z2.evalHom s5 hs5
   have h11:f ⟨1,1⟩=1+s5:=by simp [f,Z2.evalHom,Z2.eval]
   change f (x*y).c0+f (x*y).c1*w+f (x*y).c2*w^2+f (x*y).c3*w^3 =
     (f x.c0+f x.c1*w+f x.c2*w^2+f x.c3*w^3) *
     (f y.c0+f y.c1*w+f y.c2*w^2+f y.c3*w^3)
   simp only [Z8.mul_def,map_add,map_mul,h11];linear_combination
     -(f x.c1*f y.c3+f x.c2*f y.c2+f x.c3*f y.c1+(f x.c2*f y.c3+f x.c3*f y.c2)*w+(f x.c3*f y.c3)*w^2)*hw4
 map_zero':=by
   simp [Z8.eval,Z8.zero_def,Z2.eval,Z2.zero_def]
 map_add' x y:=by
   let f:=Z2.evalHom s5 hs5
   change f (x+y).c0+f (x+y).c1*w+f (x+y).c2*w^2+f (x+y).c3*w^3 =
     (f x.c0+f x.c1*w+f x.c2*w^2+f x.c3*w^3) +
     (f y.c0+f y.c1*w+f y.c2*w^2+f y.c3*w^3)
   simp only [Z8.add_def,map_add];ring
lemma Z8.evalHom_apply {K:Type*} [CommRing K] (s5 w:K) (hs5:s5^2=5) (hw4:w^4=1+s5) (x:Z8):Z8.evalHom s5 w hs5 hw4 x=Z8.eval s5 w x:=rfl
lemma Z8.evalHom_comp_ofZ2Hom {K:Type*} [CommRing K] (s5 w:K) (hs5:s5^2=5) (hw4:w^4=1+s5):(Z8.evalHom s5 w hs5 hw4).comp Z8.ofZ2Hom=Z2.evalHom s5 hs5:=by
 ext x
 simp only [RingHom.comp_apply,Z8.evalHom_apply,Z8.ofZ2Hom_apply,Z8.eval,Z8.ofZ2]
 change Z2.eval s5 x+Z2.eval s5 Z2.zero*w +
  Z2.eval s5 Z2.zero*w^2+Z2.eval s5 Z2.zero*w^3=Z2.eval s5 x
 simp [Z2.eval,Z2.zero]
structure Z16 where
 c0:Z4
 c1:Z4
 c2:Z4
 c3:Z4
def Z16.zero:Z16:=⟨Z4.zero,Z4.zero,Z4.zero,Z4.zero⟩
def Z16.one:Z16:=⟨Z4.one,Z4.zero,Z4.zero,Z4.zero⟩
def Z16.add (x y:Z16):Z16 :=
 ⟨Z4.add x.c0 y.c0,Z4.add x.c1 y.c1,Z4.add x.c2 y.c2,Z4.add x.c3 y.c3⟩
def Z16.neg (x:Z16):Z16 :=
 ⟨Z4.neg x.c0,Z4.neg x.c1,Z4.neg x.c2,Z4.neg x.c3⟩
def Z16.mul (x y:Z16):Z16 :=
 ⟨Z4.add (Z4.mul x.c0 y.c0) (Z4.mulW4 (Z4.add (Z4.add (Z4.mul x.c1 y.c3) (Z4.mul x.c2 y.c2)) (Z4.mul x.c3 y.c1))),Z4.add (Z4.add (Z4.mul x.c0 y.c1) (Z4.mul x.c1 y.c0)) (Z4.mulW4 (Z4.add (Z4.mul x.c2 y.c3) (Z4.mul x.c3 y.c2))),Z4.add (Z4.add (Z4.add (Z4.mul x.c0 y.c2) (Z4.mul x.c1 y.c1)) (Z4.mul x.c2 y.c0)) (Z4.mulW4 (Z4.mul x.c3 y.c3)),Z4.add (Z4.add (Z4.add (Z4.mul x.c0 y.c3) (Z4.mul x.c1 y.c2)) (Z4.mul x.c2 y.c1)) (Z4.mul x.c3 y.c0)⟩
def Z16.ofZ4 (x:Z4):Z16:=⟨x,Z4.zero,Z4.zero,Z4.zero⟩
def Z16.smulZ4 (c:Z4) (x:Z16):Z16 :=
 ⟨Z4.mul c x.c0,Z4.mul c x.c1,Z4.mul c x.c2,Z4.mul c x.c3⟩
lemma Z16.ext {x y:Z16} (h0:x.c0=y.c0) (h1:x.c1=y.c1) (h2:x.c2=y.c2) (h3:x.c3=y.c3):x=y:=by
 cases x; cases y; simp only at h0 h1 h2 h3; rw [h0,h1,h2,h3]
lemma Z4.mulW4_eq (x:Z4):Z4.mulW4 x=⟨1,1,0,0⟩*x:=by
 apply Z4.ext <;> simp only [Z4.mul_def,Z4.mulW4] <;> ring
instance:Zero Z16:=⟨Z16.zero⟩
instance:One Z16:=⟨Z16.one⟩
instance:Add Z16:=⟨Z16.add⟩
instance:Neg Z16:=⟨Z16.neg⟩
instance:Mul Z16:=⟨Z16.mul⟩
lemma Z16.zero_def:(0:Z16)=⟨0,0,0,0⟩:=rfl
lemma Z16.one_def:(1:Z16)=⟨1,0,0,0⟩:=rfl
lemma Z16.add_def (x y:Z16):x+y=⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2,x.c3+y.c3⟩:=rfl
lemma Z16.neg_def (x:Z16) : -x=⟨-x.c0,-x.c1,-x.c2,-x.c3⟩:=rfl
lemma Z16.mul_def (x y:Z16):x*y=⟨x.c0*y.c0+⟨1,1,0,0⟩*(x.c1*y.c3+x.c2*y.c2+x.c3*y.c1),x.c0*y.c1+x.c1*y.c0+⟨1,1,0,0⟩*(x.c2*y.c3+x.c3*y.c2),x.c0*y.c2+x.c1*y.c1+x.c2*y.c0+⟨1,1,0,0⟩*(x.c3*y.c3),x.c0*y.c3+x.c1*y.c2+x.c2*y.c1+x.c3*y.c0⟩:=by
 apply Z16.ext
 · change Z4.add (Z4.mul x.c0 y.c0)
     (Z4.mulW4 (Z4.add (Z4.add (Z4.mul x.c1 y.c3) (Z4.mul x.c2 y.c2)) (Z4.mul x.c3 y.c1)))=_
   rw [Z4.mulW4_eq]; rfl
 · change Z4.add (Z4.add (Z4.mul x.c0 y.c1) (Z4.mul x.c1 y.c0))
     (Z4.mulW4 (Z4.add (Z4.mul x.c2 y.c3) (Z4.mul x.c3 y.c2)))=_
   rw [Z4.mulW4_eq]; rfl
 · change Z4.add (Z4.add (Z4.add (Z4.mul x.c0 y.c2) (Z4.mul x.c1 y.c1)) (Z4.mul x.c2 y.c0))
     (Z4.mulW4 (Z4.mul x.c3 y.c3))=_
   rw [Z4.mulW4_eq]; rfl
 · rfl
instance:CommRing Z16 :=
 CommRing.ofMinimalAxioms
  (fun x y z=>by apply Z16.ext <;> simp only [Z16.add_def] <;> ring)
  (fun x=>by apply Z16.ext <;> simp only [Z16.add_def,Z16.zero_def] <;> ring)
  (fun x=>by apply Z16.ext <;> simp only [Z16.add_def,Z16.neg_def,Z16.zero_def] <;> ring)
  (fun x y z=>by apply Z16.ext <;> simp only [Z16.mul_def] <;> ring)
  (fun x y=>by apply Z16.ext <;> simp only [Z16.mul_def] <;> ring)
  (fun x=>by apply Z16.ext <;> simp only [Z16.mul_def,Z16.one_def] <;> ring)
  (fun x y z=>by apply Z16.ext <;> simp only [Z16.add_def,Z16.mul_def] <;> ring)
def Z16.ofZ4Hom:Z4 →+* Z16 where
 toFun:=Z16.ofZ4
 map_one':=rfl
 map_mul' x y:=by
   have hz:Z4.zero=(0:Z4):=rfl;apply Z16.ext <;> simp only [Z16.mul_def,Z16.ofZ4,hz] <;> ring
 map_zero':=rfl
 map_add' x y:=by
   have hz:Z4.zero=(0:Z4):=rfl;apply Z16.ext <;> simp only [Z16.add_def,Z16.ofZ4,hz] <;> ring
lemma Z16.ofZ4Hom_apply (x:Z4):Z16.ofZ4Hom x=Z16.ofZ4 x:=rfl
lemma Z16.smulZ4_eq (c:Z4) (x:Z16):Z16.smulZ4 c x=Z16.ofZ4Hom c*x:=by
 have hz:Z4.zero=(0:Z4):=rfl;have hmul : ∀ a b:Z4,Z4.mul a b=a*b:=fun _ _=>rfl;apply Z16.ext <;> simp only [Z16.mul_def,Z16.ofZ4Hom_apply,Z16.ofZ4,Z16.smulZ4,hz,hmul] <;> ring
def Z16.eval {K:Type*} [CommRing K] (s5 im w:K) (x:Z16):K :=
 Z4.eval s5 im x.c0+Z4.eval s5 im x.c1*w +
  Z4.eval s5 im x.c2*w^2+Z4.eval s5 im x.c3*w^3
def Z16.evalHom {K:Type*} [CommRing K] (s5 im w:K)
   (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5):Z16 →+* K where
 toFun:=Z16.eval s5 im w
 map_one':=by
   simp [Z16.eval,Z16.one_def,Z4.eval,Z4.one_def,Z4.zero_def]
 map_mul' x y:=by
   let f:=Z4.evalHom s5 im hs5 him
   have h11:f ⟨1,1,0,0⟩=1+s5:=by simp [f,Z4.evalHom,Z4.eval]
   change f (x*y).c0+f (x*y).c1*w+f (x*y).c2*w^2+f (x*y).c3*w^3 =
     (f x.c0+f x.c1*w+f x.c2*w^2+f x.c3*w^3) *
     (f y.c0+f y.c1*w+f y.c2*w^2+f y.c3*w^3)
   simp only [Z16.mul_def,map_add,map_mul,h11];linear_combination
     -(f x.c1*f y.c3+f x.c2*f y.c2+f x.c3*f y.c1+(f x.c2*f y.c3+f x.c3*f y.c2)*w+(f x.c3*f y.c3)*w^2)*hw4
 map_zero':=by
   simp [Z16.eval,Z16.zero_def,Z4.eval,Z4.zero_def]
 map_add' x y:=by
   let f:=Z4.evalHom s5 im hs5 him
   change f (x+y).c0+f (x+y).c1*w+f (x+y).c2*w^2+f (x+y).c3*w^3 =
     (f x.c0+f x.c1*w+f x.c2*w^2+f x.c3*w^3) +
     (f y.c0+f y.c1*w+f y.c2*w^2+f y.c3*w^3)
   simp only [Z16.add_def,map_add];ring
lemma Z16.evalHom_apply {K:Type*} [CommRing K] (s5 im w:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5) (x:Z16):Z16.evalHom s5 im w hs5 him hw4 x=Z16.eval s5 im w x:=rfl
lemma Z16.evalHom_comp_ofZ4Hom {K:Type*} [CommRing K] (s5 im w:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5):(Z16.evalHom s5 im w hs5 him hw4).comp Z16.ofZ4Hom=Z4.evalHom s5 im hs5 him:=by
 ext x
 simp only [RingHom.comp_apply,Z16.evalHom_apply,Z16.ofZ4Hom_apply,Z16.eval,Z16.ofZ4]
 change Z4.eval s5 im x+Z4.eval s5 im Z4.zero*w +
  Z4.eval s5 im Z4.zero*w^2+Z4.eval s5 im Z4.zero*w^3=Z4.eval s5 im x
 simp [Z4.eval,Z4.zero]
noncomputable def kg {R:Type*} [CommSemiring R]:List R->Polynomial R
 | []=>0
 | a :: l=>C a+X*kg l
lemma kI {R K:Type*} [CommSemiring R] [CommSemiring K]
   (f:R →+* K) : ∀ l:List R,(kg l).map f=kg (l.map f)
 | []=>by simp [kg]
 | a :: l=>by simp [kg,kI f l]
def kA {α : Type*} (add : α → α → α):List α → List α → List α
 | [],l=>l
 | l,[]=>l
 | a :: l₁,b :: l₂=>add a b :: kA add l₁ l₂
def kB {α β : Type*} (smul : α → β → β) (c : α):List β → List β
 | []=>[]
 | a :: l=>smul c a :: kB smul c l
def kh {α β : Type*} (zero : β) (add : β → β → β) (smul : α → β → β) :
   List α → List β → List β
 | [],_=>[]
 | a :: l₁,l₂=>kA add (kB smul a l₂) (zero :: kh zero add smul l₁ l₂)
lemma kf {α : Type*} {a b : α} {l₁ l₂:List α} (h₁:a=b) (h₂:l₁=l₂):a :: l₁=b :: l₂:=by
 rw [h₁,h₂]
lemma kF {R:Type*} [CommSemiring R] (add:R->R->R)
   (hadd : ∀ a b,add a b=a+b) :
   ∀ l₁ l₂:List R,kg (kA add l₁ l₂)=kg l₁+kg l₂
 | [],l=>by simp [kA,kg]
 | a :: l₁,[]=>by simp [kA,kg]
 | a :: l₁,b :: l₂=>by
     simp only [kA,kg,hadd,map_add,kF add hadd l₁ l₂];ring
lemma jd {R S:Type*} [CommSemiring R] [CommSemiring S]
   (f:R →+* S) (smul:R->S->S) (hsmul : ∀ a b,smul a b=f a*b) (c:R) :
   ∀ l:List S,kg (kB smul c l)=C (f c)*kg l
 | []=>by simp [kB,kg]
 | a :: l=>by
     simp only [kB,kg,hsmul,map_mul,jd f smul hsmul c l];ring
lemma kN {R S:Type*} [CommSemiring R] [CommSemiring S]
   (f:R →+* S) (zero:S) (add:S->S->S) (smul:R->S->S)
   (hzero:zero=0) (hadd : ∀ a b,add a b=a+b) (hsmul : ∀ a b,smul a b=f a*b) :
   ∀ l₁:List R,∀ l₂:List S,kg (kh zero add smul l₁ l₂)=(kg l₁).map f*kg l₂
 | [],l₂=>by simp [kh,kg]
 | a :: l₁,l₂=>by
     rw [kh,kF add hadd,jd f smul hsmul,kg,kN f zero add smul hzero hadd hsmul l₁ l₂];simp only [hzero,map_zero,zero_add,kg,Polynomial.map_add,Polynomial.map_mul,map_C,map_X];ring
lemma kD {R:Type*} [CommSemiring R] (zero:R) (add:R->R->R) (mul:R->R->R) (hzero:zero=0) (hadd : ∀ a b,add a b=a+b) (hmul : ∀ a b,mul a b=a*b) (l₁ l₂:List R):kg (kh zero add mul l₁ l₂)=kg l₁*kg l₂:=by
 simpa using kN (RingHom.id R) zero add mul hzero hadd hmul l₁ l₂
lemma kZ {R:Type*} [CommSemiring R] (mul:R->R->R) (hmul : ∀ a b,mul a b=a*b) (c:R) (l:List R):kg (kB mul c l)=C c*kg l :=
 jd (RingHom.id R) mul hmul c l
def qS1 {K:Type*} [CommRing K] (s5 w:K):K :=
 -8-4*w-4*w^2-(1+s5)*w^3
def qS2 {K:Type*} [CommRing K] (s5 w:K):K :=
 (12-6*s5)+(8-4*s5)*w+(8-4*s5)*w^2+(-3+s5)*w^3
def qS3 {K:Type*} [CommRing K] (s5 w:K):K :=
 (48+40*s5)+(40+28*s5)*w+(32+20*s5)*w^2+(37+9*s5)*w^3
def qS4 {K:Type*} [CommRing K] (s5 w:K):K :=
 (25-4*s5)+12*w+4*s5*w^2+(-9+7*s5)*w^3
noncomputable def Q {K:Type*} [CommRing K] (s5 w:K):Polynomial K :=
 X^4-C (qS1 s5 w)*X^3+C (qS2 s5 w)*X^2-C (qS3 s5 w)*X+C (qS4 s5 w)
lemma qcl {K:Type*} [CommRing K] [Nontrivial K] (s5 w:K):(Q s5 w).natDegree=4:=by
 have hlt:(-C (qS1 s5 w)*X^3+C (qS2 s5 w)*X^2 -
   C (qS3 s5 w)*X+C (qS4 s5 w)).natDegree < (X^4:Polynomial K).natDegree:=by
  rw [natDegree_X_pow]
  compute_degree!
 have hQ:Q s5 w=X^4+(-C (qS1 s5 w)*X^3+C (qS2 s5 w)*X^2 -
   C (qS3 s5 w)*X+C (qS4 s5 w)):=by
  unfold Q; ring
 rw [hQ,natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_X_pow]
noncomputable def uT {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 -(X^2+C 4*X+C (2-s5))
noncomputable def uM (K:Type*) [CommRing K]:Polynomial K :=
 C 2*X
noncomputable def uE {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 -(X^2+C 4*X+C (2+s5))
noncomputable def uF (K:Type*) [CommRing K]:Polynomial K :=
 C 2*X
noncomputable def etaNum {K:Type*} [CommRing K] (s5 im:K):Polynomial K :=
 C (2+im*s5)*X^3-C (3*(1+s5+im-im*s5))*X^2-C (9*im)*X
noncomputable def etaDen {K:Type*} [CommRing K] (s5 im:K):Polynomial K :=
 C 9*X^2+C (3*(7-3*s5+3*im-im*s5))*X +
  C (20-9*s5+18*im-8*im*s5)
noncomputable def iotaSigNum {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 -X*(X^4+C (10+2*s5)*X^3+C (40+14*s5)*X^2+C (70+30*s5)*X+C (45+20*s5))
noncomputable def iotaSigDen {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 C 5*X^4+C (10+10*s5)*X^3+C (40+14*s5)*X^2 +
  C (30+14*s5)*X+C (9+4*s5)
noncomputable def uL {K:Type*} [CommRing K] (d : ℕ) (P num den:Polynomial K):Polynomial K :=
 ∑ k ∈ Finset.range (d+1),C (P.coeff k)*num^k*den^(d-k)
noncomputable def Phi3 {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 X^2-C (2+s5)
noncomputable def Phi4 {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 uL 2 (Phi3 s5) (uT s5) (uM K)
noncomputable def Phi5 {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 uL 4 (Phi4 s5) (uE s5) (uF K)
noncomputable def Phi8 {K:Type*} [CommRing K] (s5:K):Polynomial K :=
 uL 8 (Phi5 s5) (uT s5) (uM K)
noncomputable def td {K:Type*} [CommRing K] (s5 w:K) (num den:Polynomial K):Polynomial K :=
 num^4-C (qS1 s5 w)*num^3*den+C (qS2 s5 w)*num^2*den^2 -
  C (qS3 s5 w)*num*den^3+C (qS4 s5 w)*den^4
noncomputable def kJ {R:Type*} [CommRing R] (c0 c1 c2 c3:R) (num den:Polynomial R):Polynomial R :=
 num^4+C c3*num^3*den+C c2*num^2*den^2 +
  C c1*num*den^3+C c0*den^4
lemma jx {K:Type*} [CommRing K] (s5 w:K) (num den:Polynomial K):td s5 w num den=kJ (qS4 s5 w) (-qS3 s5 w) (qS2 s5 w) (-qS1 s5 w) num den:=by
 unfold td kJ;simp only [map_neg];ring
lemma je {R:Type*} [CommRing R] (c0 c1 c2 c3:R) (num den:Polynomial R):kJ c0 c1 c2 c3 num den=(num*num)*(num*num+C c3*(num*den)+C c2*(den*den))+(den*den)*(C c1*(num*den)+C c0*(den*den)):=by
 unfold kJ;ring
lemma jv {R K:Type*} [CommRing R] [CommRing K] (f:R →+* K) (c0 c1 c2 c3:R) (num den:Polynomial R):(kJ c0 c1 c2 c3 num den).map f=kJ (f c0) (f c1) (f c2) (f c3) (num.map f) (den.map f):=by
 simp [kJ]
lemma qaJ {K:Type*} [Field K] (s5 w:K) (num den:Polynomial K) {u:K} (hden:den.eval u≠0):(td s5 w num den).eval u=(den.eval u)^4*(Q s5 w).eval (num.eval u/den.eval u):=by
 simp only [td,Q,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X];field_simp [hden]
lemma wy {R K:Type*} [CommRing R] [CommRing K] (f:R →+* K) (d : ℕ) (P num den:Polynomial R):(uL d P num den).map f=uL d (P.map f) (num.map f) (den.map f):=by
 unfold uL;rw [Polynomial.map_sum]
 refine Finset.sum_congr rfl fun k _ => ?_
 simp [coeff_map]
lemma kE {R:Type*} [CommRing R] (n : ℕ) (a:R) (l:List R) (num den:Polynomial R):uL (n+1) (kg (a :: l)) num den=C a*den^(n+1)+num*uL n (kg l) num den:=by
 unfold uL;rw [Finset.sum_range_succ',add_comm,Finset.mul_sum];congr 1
 · have hc0:(kg (a :: l)).coeff 0=a:=by simp [kg]
   simp [hc0]
 · refine Finset.sum_congr rfl fun k _ => ?_
   have hc:(kg (a :: l)).coeff (k+1)=(kg l).coeff k:=by
     simp [kg,coeff_X_mul]
   rw [hc]
   have hsub:n+1-(k+1)=n-k:=by omega
   rw [hsub];ring
lemma kY {R:Type*} [CommRing R] (a:R) (num den:Polynomial R):uL 0 (kg [a]) num den=kg [a]:=by
 simp [uL,kg]
lemma jF {K:Type*} [Field K] {d : ℕ} {P:Polynomial K} (num:Polynomial K) {den:Polynomial K} (hdeg:P.natDegree<=d) {u:K} (hden:den.eval u≠0):(uL d P num den).eval u=(den.eval u)^d*P.eval (num.eval u/den.eval u):=by
 unfold uL;rw [eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),Finset.mul_sum]
 refine Finset.sum_congr rfl fun k hk => ?_
 have hk':k<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk);simp only [eval_mul,eval_C,eval_pow,div_pow]
 have hpow:(den.eval u)^d=(den.eval u)^k*(den.eval u)^(d-k):=by
  rw [← pow_add,Nat.add_sub_of_le hk']
 rw [hpow];field_simp [pow_ne_zero k hden]
lemma kQ {K:Type*} [CommRing K] (d : ℕ) (P num:Polynomial K):(uL d P num (C 2*X)).eval 0=P.coeff d*(num.eval 0)^d:=by
 unfold uL;rw [eval_finsetSum,Finset.sum_range_succ]
 have hzero : ∑ k ∈ Finset.range d,(C (P.coeff k)*num^k*(C 2*X)^(d-k)).eval 0=0:=by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk':k < d:=Finset.mem_range.mp hk;have hpos:0 < d-k:=Nat.sub_pos_of_lt hk';simp [zero_pow (Nat.ne_of_gt hpos)]
 rw [hzero,zero_add];simp
def Q_Z8:List Z8:=[ ⟨⟨25,-4⟩,⟨12,0⟩,⟨0,4⟩,⟨-9,7⟩⟩,⟨⟨-48,-40⟩,⟨-40,-28⟩,⟨-32,-20⟩,⟨-37,-9⟩⟩,⟨⟨12,-6⟩,⟨8,-4⟩,⟨8,-4⟩,⟨-3,1⟩⟩,⟨⟨8,0⟩,⟨4,0⟩,⟨4,0⟩,⟨1,1⟩⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ]
def jc:List Z8:=[ ⟨⟨25,-4⟩,⟨-12,0⟩,⟨0,4⟩,⟨9,-7⟩⟩,⟨⟨-48,-40⟩,⟨40,28⟩,⟨-32,-20⟩,⟨37,9⟩⟩,⟨⟨12,-6⟩,⟨-8,4⟩,⟨8,-4⟩,⟨3,-1⟩⟩,⟨⟨8,0⟩,⟨-4,0⟩,⟨4,0⟩,⟨-1,-1⟩⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ]
def kR:List Z2:=[ ⟨161,-72⟩,⟨608,-272⟩,⟨744,-332⟩,⟨496,-192⟩,⟨-42,-216⟩,⟨-32,-112⟩,⟨56,-12⟩,⟨16,0⟩,⟨1,0⟩ ]
def kP:List Z2:=[ ⟨0,0⟩,⟨304,-136⟩,⟨752,-336⟩,⟨824,-352⟩,⟨352,-288⟩,⟨112,-120⟩,⟨48,-16⟩,⟨8,0⟩,⟨0,0⟩ ]
def jz:List Z8:=[ ⟨⟨161,-72⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨⟨608,-272⟩,⟨0,0⟩,⟨304,-136⟩,⟨0,0⟩⟩,⟨⟨744,-332⟩,⟨0,0⟩,⟨752,-336⟩,⟨0,0⟩⟩,⟨⟨496,-192⟩,⟨0,0⟩,⟨824,-352⟩,⟨0,0⟩⟩,⟨⟨-42,-216⟩,⟨0,0⟩,⟨352,-288⟩,⟨0,0⟩⟩,⟨⟨-32,-112⟩,⟨0,0⟩,⟨112,-120⟩,⟨0,0⟩⟩,⟨⟨56,-12⟩,⟨0,0⟩,⟨48,-16⟩,⟨0,0⟩⟩,⟨⟨16,0⟩,⟨0,0⟩,⟨8,0⟩,⟨0,0⟩⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ]
def kH:List Z2:=[ ⟨-2,1⟩,⟨-4,0⟩,⟨-1,0⟩ ]
def kL:List Z2:=[ ⟨-2,-1⟩,⟨-4,0⟩,⟨-1,0⟩ ]
def wC:List Z2:=[ ⟨-2,-1⟩,⟨0,0⟩,⟨1,0⟩ ]
def ju:List Z2:=[ ⟨-2,1⟩,⟨-4,0⟩,⟨-1,0⟩ ]
def wj:List Z2:=[ ⟨9,-4⟩,⟨16,-8⟩,⟨12,-6⟩,⟨8,0⟩,⟨1,0⟩ ]
def jt:List Z2:=[ ⟨-2,-1⟩,⟨12,0⟩,⟨-1,0⟩ ]
def js:List Z2:=[ ⟨9,4⟩,⟨-16,-8⟩,⟨4,-22⟩,⟨-8,0⟩,⟨1,0⟩ ]
def jr:List Z2:=[ ⟨-38,-17⟩,⟨36,16⟩,⟨157,68⟩,⟨144,40⟩,⟨26,21⟩,⟨4,0⟩,⟨-1,0⟩ ]
def wi:List Z2:=[ ⟨161,72⟩,⟨0,0⟩,⟨-760,-340⟩,⟨-1152,-512⟩,⟨-746,-360⟩,⟨-256,-128⟩,⟨-40,-20⟩,⟨0,0⟩,⟨1,0⟩ ]
def jq:List Z2:=[ ⟨-2,1⟩,⟨-4,0⟩,⟨-1,0⟩ ]
def jp:List Z2:=[ ⟨9,-4⟩,⟨16,-8⟩,⟨-140,-82⟩,⟨8,0⟩,⟨1,0⟩ ]
def jo:List Z2:=[ ⟨-38,17⟩,⟨-108,48⟩,⟨-203,60⟩,⟨-1520,-680⟩,⟨106,83⟩,⟨-12,0⟩,⟨-1,0⟩ ]
def jn:List Z2:=[ ⟨161,-72⟩,⟨608,-272⟩,⟨1176,-532⟩,⟨560,-448⟩,⟨-5450,-3160⟩,⟨1120,336⟩,⟨-56,-84⟩,⟨16,0⟩,⟨1,0⟩ ]
def jm:List Z2:=[ ⟨-682,305⟩,⟨-3220,1440⟩,⟨-7605,3400⟩,⟨-8672,3856⟩,⟨-8316,3194⟩,⟨-16184,-2848⟩,⟨662,1928⟩,⟨-928,16⟩,⟨-10,85⟩,⟨-20,0⟩,⟨-1,0⟩ ]
def jl:List Z2:=[ ⟨2889,-1292⟩,⟨16368,-7320⟩,⟨45772,-20470⟩,⟨70264,-31424⟩,⟨74895,-33528⟩,⟨60064,-27120⟩,⟨32728,-16756⟩,⟨15472,-5824⟩,⟨3495,-2172⟩,⟨1008,-376⟩,⟨92,-86⟩,⟨24,0⟩,⟨1,0⟩ ]
def jk:List Z2:=[ ⟨-12238,5473⟩,⟨-80892,36176⟩,⟨-262255,117284⟩,⟨-497104,222312⟩,⟨-644258,288117⟩,⟨-625572,279840⟩,⟨-464387,208248⟩,⟨-251040,121264⟩,⟨-112466,47891⟩,⟨-33348,16272⟩,⟨-8141,3940⟩,⟨-1424,744⟩,⟨-190,87⟩,⟨-28,0⟩,⟨-1,0⟩ ]
def jL:List Z2:=[ ⟨51841,-23184⟩,⟨391616,-175136⟩,⟨1446736,-647000⟩,⟨3235680,-1447040⟩,⟨4979772,-2227024⟩,⟨5724480,-2560032⟩,⟨5116560,-2288360⟩,⟨3591520,-1606400⟩,⟨1974150,-883120⟩,⟨848960,-378720⟩,⟨281840,-129000⟩,⟨72480,-34944⟩,⟨14652,-7280⟩,⟨2240,-1120⟩,⟨304,-88⟩,⟨32,0⟩,⟨1,0⟩ ]
def kC (n : ℕ):List Z2 :=
 List.replicate n Z2.zero ++ [⟨(2 : ℤ)^n,0⟩]
lemma jH (m : ℕ) : ∀ n : ℕ,List.replicate n Z2.zero ++ [⟨(2 : ℤ)^(m+1),0⟩] =
     kB Z2.mul ⟨2,0⟩ (List.replicate n Z2.zero ++ [⟨(2 : ℤ)^m,0⟩])
 | 0=>by
     dsimp [kB,Z2.mul]
     refine kf ?_ rfl
     apply Z2.ext <;> dsimp <;> ring
 | n+1=>by
     simp only [List.replicate_succ,List.cons_append,kB]
     refine kf ?_ (jH m n)
     apply Z2.ext <;> dsimp [Z2.zero,Z2.mul]
lemma jW (n : ℕ):kg (kC n)=(C (⟨2,0⟩:Z2)*X)^n:=by
 induction n with
 | zero =>
     simp only [kC,List.replicate_zero,List.nil_append,pow_zero,kg,mul_zero,add_zero];exact map_one C
 | succ k ih =>
     have hrep:kC (k+1) =
         Z2.zero :: kB Z2.mul ⟨2,0⟩ (kC k):=by
       simp only [kC,List.replicate_succ,List.cons_append];exact kf rfl (jH k k)
     rw [hrep];simp only [kg];rw [kZ Z2.mul (fun _ _=>rfl),ih];have hz:Z2.zero=(0:Z2):=rfl;rw [hz,map_zero,zero_add];ring
lemma kM (c:Z2) (n : ℕ) (num prev nxt:List Z2) (h:kA Z2.add (kB Z2.mul c (kC n)) (kh Z2.zero Z2.add Z2.mul num prev)=nxt):C c*(C (⟨2,0⟩:Z2)*X)^n+kg num*kg prev=kg nxt:=by
 rw [← h,kF Z2.add (fun _ _=>rfl),kZ Z2.mul (fun _ _=>rfl),jW,kD Z2.zero Z2.add Z2.mul rfl (fun _ _=>rfl) (fun _ _=>rfl)]
lemma jj:(2:Z2)=⟨2,0⟩:=by
 rw [show (2:Z2)=1+1 by ring]
 apply Z2.ext <;> simp only [Z2.add_def,Z2.one_def] <;> ring
lemma wk:(4:Z2)=⟨4,0⟩:=by
 rw [show (4:Z2)=2+2 by ring,jj]
 apply Z2.ext <;> simp only [Z2.add_def] <;> ring
lemma jU:uT (⟨0,1⟩:Z2)=kg kH:=by
 simp only [uT,kH,kg];have hm1:(⟨-1,0⟩:Z2) = -1:=rfl
 have hm4:(⟨-4,0⟩:Z2) = -4:=by
  rw [wk]; refine Z2.ext ?_ rfl; simp only [Z2.neg_def]
 have hm2:(⟨-2,1⟩:Z2) = -(2-⟨0,1⟩):=by
  rw [sub_eq_add_neg,jj]; apply Z2.ext <;> (simp only [Z2.add_def,Z2.neg_def]; ring)
 rw [hm1,hm4,hm2]; simp; ring
lemma wf:uE (⟨0,1⟩:Z2)=kg kL:=by
 simp only [uE,kL,kg];have hm1:(⟨-1,0⟩:Z2) = -1:=rfl
 have hm4:(⟨-4,0⟩:Z2) = -4:=by
  rw [wk]; refine Z2.ext ?_ rfl; simp only [Z2.neg_def]
 have hm2:(⟨-2,-1⟩:Z2) = -(2+⟨0,1⟩):=by
  rw [jj]; apply Z2.ext <;> (simp only [Z2.add_def,Z2.neg_def]; ring)
 rw [hm1,hm4,hm2]; simp; ring
lemma wQ:Phi4 (⟨0,1⟩:Z2)=kg wj:=by
 have h3:Phi3 (⟨0,1⟩:Z2)=kg wC:=by
  simp only [Phi3,wC,kg];have h0:(⟨0,0⟩:Z2)=0:=rfl;have h1:(⟨1,0⟩:Z2)=1:=rfl
  have h2:(⟨-2,-1⟩:Z2) = -(2+⟨0,1⟩):=by
   rw [jj]; apply Z2.ext <;> (simp only [Z2.add_def,Z2.neg_def]; ring)
  rw [h0,h1,h2]; simp [sub_eq_add_neg]; ring
 have hden:uM Z2=C (⟨2,0⟩:Z2)*X:=by
  unfold uM; rw [jj]
 rw [Phi4,h3,jU,hden]
 have hs1:kA Z2.add (kB Z2.mul ⟨0,0⟩ (kC 1))
   (kh Z2.zero Z2.add Z2.mul kH [⟨1,0⟩])=ju:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,ju,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (rfl)))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs2:kA Z2.add (kB Z2.mul ⟨-2,-1⟩ (kC 2))
   (kh Z2.zero Z2.add Z2.mul kH ju)=wj:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,ju,wj,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 dsimp only [wC];rw [kE 1,kE 0,kY];rw [kM _ 1 _ _ _ hs1,kM _ 2 _ _ _ hs2]
lemma wP:Phi5 (⟨0,1⟩:Z2)=kg wi:=by
 have hden:uF Z2=C (⟨2,0⟩:Z2)*X:=by
  unfold uF; rw [jj]
 rw [Phi5,wQ,wf,hden]
 have hs1:kA Z2.add (kB Z2.mul ⟨8,0⟩ (kC 1))
   (kh Z2.zero Z2.add Z2.mul kL [⟨1,0⟩])=jt:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kL,jt,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (rfl)))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs2:kA Z2.add (kB Z2.mul ⟨12,-6⟩ (kC 2))
   (kh Z2.zero Z2.add Z2.mul kL jt)=js:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kL,jt,js,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs3:kA Z2.add (kB Z2.mul ⟨16,-8⟩ (kC 3))
   (kh Z2.zero Z2.add Z2.mul kL js)=jr:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kL,js,jr,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs4:kA Z2.add (kB Z2.mul ⟨9,-4⟩ (kC 4))
   (kh Z2.zero Z2.add Z2.mul kL jr)=wi:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kL,jr,wi,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 dsimp only [wj];rw [kE 3,kE 2,kE 1,kE 0,kY];rw [kM _ 1 _ _ _ hs1,kM _ 2 _ _ _ hs2,kM _ 3 _ _ _ hs3,kM _ 4 _ _ _ hs4]
lemma wO:Phi8 (⟨0,1⟩:Z2)=kg jL:=by
 have hden:uM Z2=C (⟨2,0⟩:Z2)*X:=by
  unfold uM; rw [jj]
 rw [Phi8,wP,jU,hden]
 have hs1:kA Z2.add (kB Z2.mul ⟨0,0⟩ (kC 1))
   (kh Z2.zero Z2.add Z2.mul kH [⟨1,0⟩])=jq:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jq,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (rfl)))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs2:kA Z2.add (kB Z2.mul ⟨-40,-20⟩ (kC 2))
   (kh Z2.zero Z2.add Z2.mul kH jq)=jp:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jq,jp,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs3:kA Z2.add (kB Z2.mul ⟨-256,-128⟩ (kC 3))
   (kh Z2.zero Z2.add Z2.mul kH jp)=jo:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jp,jo,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs4:kA Z2.add (kB Z2.mul ⟨-746,-360⟩ (kC 4))
   (kh Z2.zero Z2.add Z2.mul kH jo)=jn:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jo,jn,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs5:kA Z2.add (kB Z2.mul ⟨-1152,-512⟩ (kC 5))
   (kh Z2.zero Z2.add Z2.mul kH jn)=jm:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jn,jm,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs6:kA Z2.add (kB Z2.mul ⟨-760,-340⟩ (kC 6))
   (kh Z2.zero Z2.add Z2.mul kH jm)=jl:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jm,jl,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs7:kA Z2.add (kB Z2.mul ⟨0,0⟩ (kC 7))
   (kh Z2.zero Z2.add Z2.mul kH jl)=jk:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jl,jk,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 have hs8:kA Z2.add (kB Z2.mul ⟨161,72⟩ (kC 8))
   (kh Z2.zero Z2.add Z2.mul kH jk)=jL:=by
  dsimp only [kC,List.replicate,List.cons_append,List.nil_append,kH,jk,jL,kh,kA,kB]
  refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))))))))
  all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
 dsimp only [wi];rw [kE 7,kE 6,kE 5,kE 4,kE 3,kE 2,kE 1,kE 0,kY];rw [kM _ 1 _ _ _ hs1,kM _ 2 _ _ _ hs2,kM _ 3 _ _ _ hs3,kM _ 4 _ _ _ hs4,kM _ 5 _ _ _ hs5,kM _ 6 _ _ _ hs6,kM _ 7 _ _ _ hs7,kM _ 8 _ _ _ hs8]
lemma wb:kh Z8.zero Z8.add Z8.mul Q_Z8 jc=jz:=by
 dsimp only [Q_Z8,jc,jz,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))
 all_goals (dsimp only [Z8.zero,Z8.add,Z8.mul,Z2.zero,Z2.add,Z2.mul,Z2.mulW4]; simp only [Z8.mk.injEq,Z2.mk.injEq]; try norm_num)
lemma wg:kA Z2.add (kh Z2.zero Z2.add Z2.mul kR kR) (kB Z2.mul ⟨-1,-1⟩ (kh Z2.zero Z2.add Z2.mul kP kP))=jL:=by
 dsimp only [kR,kP,jL,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))))))))
 all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
lemma jZ {K:Type*} [CommRing K] (s5 w:K) (hs5:s5^2=5) (hw4:w^4=1+s5):(kg Q_Z8).map (Z8.evalHom s5 w hs5 hw4)=Q s5 w:=by
 rw [kI];dsimp only [Q_Z8,List.map,kg,Z8.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z8.eval,Z2.eval];unfold Q qS1 qS2 qS3 qS4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one];simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,map_zero];ring
lemma jE {K:Type*} [CommRing K] (s5 w:K) (hs5:s5^2=5) (hw4:w^4=1+s5):(kg jc).map (Z8.evalHom s5 w hs5 hw4)=Q s5 (-w):=by
 rw [kI];dsimp only [jc,List.map,kg,Z8.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z8.eval,Z2.eval];unfold Q qS1 qS2 qS3 qS4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one];simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,map_zero];ring
lemma jV {K:Type*} [CommRing K] (s5 w:K) (hs5:s5^2=5) (hw4:w^4=1+s5):(kg jz).map (Z8.evalHom s5 w hs5 hw4)=(kg kR).map (Z2.evalHom s5 hs5)+C (w^2)*(kg kP).map (Z2.evalHom s5 hs5):=by
 rw [kI,kI,kI];dsimp only [jz,kR,kP,List.map,kg,Z8.evalHom,Z2.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z8.eval,Z2.eval];simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,mul_zero,add_zero,map_add,map_mul,map_zero];ring
lemma wE {K:Type*} [CommRing K] (s5:K) (hs5:s5^2=5):(kg jL).map (Z2.evalHom s5 hs5)=Phi8 s5:=by
 have h1:(Phi8 (⟨0,1⟩:Z2)).map (Z2.evalHom s5 hs5)=Phi8 s5:=by
  have hs:Z2.evalHom s5 hs5 ⟨0,1⟩=s5:=by simp [Z2.evalHom,Z2.eval]
  have h2:Z2.evalHom s5 hs5 2=2:=map_ofNat _ 2;have h4:Z2.evalHom s5 hs5 4=4:=map_ofNat _ 4
  have hphi3:(Phi3 (⟨0,1⟩:Z2)).map (Z2.evalHom s5 hs5)=Phi3 s5:=by
   simp [Phi3,hs,h2]
  have hnum:(uT (⟨0,1⟩:Z2)).map (Z2.evalHom s5 hs5)=uT s5:=by
   simp [uT,hs,h2,h4]
  have hden:(uM Z2).map (Z2.evalHom s5 hs5)=uM K:=by
   simp [uM,h2]
  have hsnum:(uE (⟨0,1⟩:Z2)).map (Z2.evalHom s5 hs5)=uE s5:=by
   simp [uE,hs,h2,h4]
  have hsden:(uF Z2).map (Z2.evalHom s5 hs5)=uF K:=by
   simp [uF,h2]
  simp only [Phi8,Phi5,Phi4,wy,hphi3,hnum,hden,hsnum,hsden]
 rw [← wO,h1]
theorem qbi {K:Type*} [CommRing K] (s5 im w:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5):Phi8 s5=Q s5 w*Q s5 (-im*w)*Q s5 (-w)*Q s5 (im*w):=by
 have hiw4:(im*w)^4=1+s5:=by
   calc (im*w)^4=(im^2)^2*w^4:=by ring
     _=(-1)^2*(1+s5):=by rw [him,hw4]
     _=1+s5:=by ring
 have hP1:Q s5 w*Q s5 (-w) =
     (kg kR).map (Z2.evalHom s5 hs5) +
     C (w^2)*(kg kP).map (Z2.evalHom s5 hs5):=by
   have hZ:kg Q_Z8*kg jc=kg jz:=by
     rw [← kD Z8.zero Z8.add Z8.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wb]
   have h:=congrArg (Polynomial.map (Z8.evalHom s5 w hs5 hw4)) hZ;rw [Polynomial.map_mul,jZ,jE,jV] at h;exact h
 have hP2:Q s5 (im*w)*Q s5 (-im*w) =
     (kg kR).map (Z2.evalHom s5 hs5) -
     C (w^2)*(kg kP).map (Z2.evalHom s5 hs5):=by
   have hZ:kg Q_Z8*kg jc=kg jz:=by
     rw [← kD Z8.zero Z8.add Z8.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wb]
   have h:=congrArg (Polynomial.map (Z8.evalHom s5 (im*w) hs5 hiw4)) hZ;rw [Polynomial.map_mul,jZ,jE,jV] at h
   have hneg : -(im*w) = -im*w:=by ring
   have hsq:(im*w)^2 = -(w^2):=by linear_combination w^2*him
   rw [hneg,hsq,map_neg] at h
   simpa [sub_eq_add_neg] using h
 have hAB:(kg kR).map (Z2.evalHom s5 hs5)^2 -
     C (1+s5)*(kg kP).map (Z2.evalHom s5 hs5)^2=Phi8 s5:=by
   have hZ2:kg kR*kg kR +
       C (⟨-1,-1⟩:Z2)*(kg kP*kg kP)=kg jL:=by
     rw [← kD Z2.zero Z2.add Z2.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),← kD Z2.zero Z2.add Z2.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),← kZ Z2.mul (fun _ _=>rfl),← kF Z2.add (fun _ _=>rfl),wg]
   have hK:=congrArg (Polynomial.map (Z2.evalHom s5 hs5)) hZ2
   have hm11:Z2.evalHom s5 hs5 ⟨-1,-1⟩ = -(1+s5):=by
     simp only [Z2.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z2.eval];push_cast; ring
   simp only [Polynomial.map_add,Polynomial.map_mul,map_C,hm11,map_neg,wE] at hK;linear_combination hK
 calc Phi8 s5
     = (kg kR).map (Z2.evalHom s5 hs5)^2 -
         C (1+s5)*(kg kP).map (Z2.evalHom s5 hs5)^2:=hAB.symm
   _=((kg kR).map (Z2.evalHom s5 hs5)+C (w^2)*(kg kP).map (Z2.evalHom s5 hs5)) *
       ((kg kR).map (Z2.evalHom s5 hs5) -
         C (w^2)*(kg kP).map (Z2.evalHom s5 hs5)):=by
         have hw4':C (w^2)*C (w^2)=C (1+s5):=by
           rw [← map_mul]; congr 1; linear_combination hw4
         linear_combination (kg kP).map (Z2.evalHom s5 hs5)^2*hw4'
   _=(Q s5 w*Q s5 (-w))*(Q s5 (im*w)*Q s5 (-im*w)):=by rw [hP1,hP2]
   _=Q s5 w*Q s5 (-im*w)*Q s5 (-w)*Q s5 (im*w):=by ring
lemma we {K:Type*} [CommRing K] (s5:K):(Phi3 s5).natDegree<=2:=by
 unfold Phi3; compute_degree!
lemma jP {K:Type*} [CommRing K] (s5:K):(Phi3 s5).coeff 2=1:=by
 simp [Phi3]
lemma ji {K:Type*} [CommRing K] (d : ℕ) (P num den:Polynomial K) (hnum:num.natDegree<=2) (hden:den.natDegree<=1):(uL d P num den).natDegree<=2*d:=by
 unfold uL
 refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
 have hk':k<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 calc (C (P.coeff k)*num^k*den^(d-k)).natDegree
     ≤ (C (P.coeff k)*num^k).natDegree+(den^(d-k)).natDegree:=natDegree_mul_le
   _<=(C (P.coeff k)).natDegree+(num^k).natDegree+(den^(d-k)).natDegree:=by
       gcongr; exact natDegree_mul_le
   _<=0+k*num.natDegree+(d-k)*den.natDegree:=by
       simp only [natDegree_C]
       gcongr
       · exact natDegree_pow_le
       · exact natDegree_pow_le
   _<=0+k*2+(d-k)*1:=by gcongr
   _<=2*d:=by omega
lemma jg {K:Type*} [CommRing K] (d : ℕ) (P:Polynomial K) (c:K):(uL d P (-(X^2+C 4*X+C c)) (C 2*X)).coeff (2*d)=(-1)^d*P.coeff d:=by
 nontriviality K
 unfold uL;rw [finsetSum_coeff,Finset.sum_range_succ]
 have hlt : ∑ k ∈ Finset.range d,(C (P.coeff k)*(-(X^2+C 4*X+C c))^k*(C 2*X)^(d-k)).coeff (2*d)=0:=by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk':k < d:=Finset.mem_range.mp hk
  refine coeff_eq_zero_of_natDegree_lt ?_
  have hnum:(-(X^2+C 4*X+C c):Polynomial K).natDegree<=2:=by
   rw [natDegree_neg]; compute_degree!
  have hden:(C (2:K)*X:Polynomial K).natDegree<=1:=by compute_degree!
  have h1:(C (P.coeff k)*(-(X^2+C 4*X+C c))^k *
    (C (2:K)*X)^(d-k)).natDegree ≤
    (C (P.coeff k)*(-(X^2+C 4*X+C c))^k).natDegree +
     ((C (2:K)*X)^(d-k)).natDegree:=natDegree_mul_le
  have h2:(C (P.coeff k)*(-(X^2+C 4*X+C c))^k).natDegree ≤
    (C (P.coeff k)).natDegree+((-(X^2+C 4*X+C c))^k).natDegree:=natDegree_mul_le
  have h3:((-(X^2+C 4*X+C c))^k).natDegree ≤
    k*(-(X^2+C 4*X+C c):Polynomial K).natDegree:=natDegree_pow_le
  have h4:((C (2:K)*X:Polynomial K)^(d-k)).natDegree ≤
    (d-k)*(C (2:K)*X:Polynomial K).natDegree:=natDegree_pow_le
  have h3':k*(-(X^2+C 4*X+C c):Polynomial K).natDegree<=k*2 :=
   Nat.mul_le_mul_left k hnum
  have h4':(d-k)*(C (2:K)*X:Polynomial K).natDegree<=(d-k)*1 :=
   Nat.mul_le_mul_left (d-k) hden
  have hC:(C (P.coeff k)).natDegree=0:=natDegree_C _;omega
 rw [hlt,zero_add,Nat.sub_self,pow_zero,mul_one,coeff_C_mul]
 have hpow:((-(X^2+C 4*X+C c):Polynomial K)^d).coeff (2*d)=(-1)^d:=by
  have hneg:(-(X^2+C 4*X+C c):Polynomial K)^d =
    C ((-1:K)^d)*(X^2+C 4*X+C c)^d:=by
   rw [neg_eq_neg_one_mul,mul_pow,← C_1,← map_neg,← map_pow]
  rw [hneg,coeff_C_mul]
  have hmon:(X^2+C 4*X+C c:Polynomial K).Monic:=by
   have h1:(C 4*X+C c:Polynomial K).degree < (X^2:Polynomial K).degree:=by
    compute_degree!
   rw [add_assoc];exact (monic_X_pow 2).add_of_left h1
  have hd2:(X^2+C 4*X+C c:Polynomial K).natDegree=2:=by
   have h1:(C 4*X+C c:Polynomial K).natDegree < (X^2:Polynomial K).natDegree:=by
    rw [natDegree_X_pow]; compute_degree!
   rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt h1,natDegree_X_pow]
  have h5:((X^2+C 4*X+C c:Polynomial K)^d).Monic:=hmon.pow d
  have h0:((X^2+C 4*X+C c:Polynomial K)^d).natDegree=2*d:=by
   rw [hmon.natDegree_pow,hd2,mul_comm]
  rw [← h0];simp [Monic.coeff_natDegree h5]
 rw [hpow,mul_comm]
theorem qav {K:Type*} [Field K] (s5 u0:K)
  (hs5:s5^2=5) (h2:(2:K)≠0) (hu0:(Phi8 s5).eval u0=0) :
  let v1 := -(u0^2+4*u0+(2-s5))/(2*u0);let u2 := -(v1^2+4*v1+(2+s5))/(2*v1);let v3 := -(u2^2+4*u2+(2-s5))/(2*u2)
  u0≠0/\v1≠0/\u2≠0/\v3≠0/\v3^2=2+s5:=by
 have h6:(2-s5:K)≠0:=by
  intro h
  have:(2-s5)*(2+s5) = -1:=by linear_combination -hs5
  rw [h,zero_mul] at this;exact one_ne_zero (neg_eq_zero.mp this.symm)
 have h5:(2+s5:K)≠0:=by
  intro h
  have:(2-s5)*(2+s5) = -1:=by linear_combination -hs5
  rw [h,mul_zero] at this;exact one_ne_zero (neg_eq_zero.mp this.symm)
 have hg:(uT s5).natDegree<=2:=by
  unfold uT; rw [natDegree_neg]; compute_degree!
 have h9:(uE s5).natDegree<=2:=by
  unfold uE; rw [natDegree_neg]; compute_degree!
 have hh:(uM K).natDegree<=1:=by unfold uM; compute_degree!
 have ha:(uF K).natDegree<=1:=by unfold uF; compute_degree!
 have hc:(Phi4 s5).natDegree<=4 :=
  ji 2 (Phi3 s5) (uT s5) (uM K) hg hh
 have hb:(Phi5 s5).natDegree<=8 :=
  ji 4 (Phi4 s5) (uE s5) (uF K) h9 ha
 have h3:(Phi4 s5).coeff 4=1:=by
  have h:=jg 2 (Phi3 s5) (2-s5);rw [jP] at h
  simpa [Phi4,uT,uM] using h
 have hi:(Phi5 s5).coeff 8=1:=by
  have h:=jg 4 (Phi4 s5) (2+s5);rw [h3] at h
  have hm:(-1:K)^4*1=1:=by norm_num
  rw [hm] at h
  simpa [Phi5,uE,uF] using h
 have hf:u0≠0:=by
  intro hz;rw [hz,Phi8,uM,kQ,hi] at hu0
  have hev:(uT s5).eval 0 = -(2-s5):=by simp [uT]
  rw [hev,one_mul,Even.neg_pow (even_iff_two_dvd.mpr (by decide:2 ∣ 8))] at hu0
  exact pow_ne_zero 8 h6 hu0
 dsimp only;set v1 := -(u0^2+4*u0+(2-s5))/(2*u0)
 have h0:(Phi5 s5).eval v1=0:=by
  have hl:(uM K).eval u0≠0:=by
   simp only [uM,eval_mul,eval_C,eval_X];exact mul_ne_zero h2 hf
  have hev:=jF (uT s5) hb hl;rw [← Phi8,hu0] at hev
  have hv1:(uT s5).eval u0/(uM K).eval u0=v1:=by
   simp [uT,uM,v1]
  rw [hv1] at hev;exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 8 hl)
 have hd:v1≠0:=by
  intro hz;rw [hz,Phi5,uF,kQ,h3] at h0
  have hev:(uE s5).eval 0 = -(2+s5):=by simp [uE]
  rw [hev,one_mul,Even.neg_pow (even_iff_two_dvd.mpr (by decide:2 ∣ 4))] at h0
  exact pow_ne_zero 4 h5 h0
 set u2 := -(v1^2+4*v1+(2+s5))/(2*v1)
 have h1:(Phi4 s5).eval u2=0:=by
  have hk:(uF K).eval v1≠0:=by
   simp only [uF,eval_mul,eval_C,eval_X];exact mul_ne_zero h2 hd
  have hev:=jF (uE s5) hc hk;rw [← Phi5,h0] at hev
  have hu2:(uE s5).eval v1/(uF K).eval v1=u2:=by
   simp [uE,uF,u2]
  rw [hu2] at hev;exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 4 hk)
 have he:u2≠0:=by
  intro hz;rw [hz,Phi4,uM,kQ,jP] at h1
  have hev:(uT s5).eval 0 = -(2-s5):=by simp [uT]
  rw [hev,one_mul,Even.neg_pow (even_iff_two_dvd.mpr (by decide:2 ∣ 2))] at h1
  exact pow_ne_zero 2 h6 h1
 set v3 := -(u2^2+4*u2+(2-s5))/(2*u2)
 have h4:(Phi3 s5).eval v3=0:=by
  have hj:(uM K).eval u2≠0:=by
   simp only [uM,eval_mul,eval_C,eval_X];exact mul_ne_zero h2 he
  have hev:=jF (uT s5) (we s5) hj;rw [← Phi4,h1] at hev
  have hv3:(uT s5).eval u2/(uM K).eval u2=v3:=by
   simp [uT,uM,v3]
  rw [hv3] at hev;exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 2 hj)
 have h8:v3^2=2+s5:=by
  simp only [Phi3,eval_sub,eval_pow,eval_X,eval_C] at h4;exact sub_eq_zero.mp h4
 have hn:v3≠0:=by
  intro hz
  rw [hz,zero_pow (by decide:2≠0)] at h8
  exact h5 h8.symm
 exact ⟨hf,hd,he,hn,h8⟩
theorem qaY {K:Type*} [Field K] (s5 im w u0:K)
  (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5)
  (h2:(2:K)≠0) (hu0:(Q s5 w).eval u0=0) :
  let v1 := -(u0^2+4*u0+(2-s5))/(2*u0);let u2 := -(v1^2+4*v1+(2+s5))/(2*v1);let v3 := -(u2^2+4*u2+(2-s5))/(2*u2)
  u0≠0/\v1≠0/\u2≠0/\v3≠0/\v3^2=2+s5:=by
 have hPhi:(Phi8 s5).eval u0=0:=by
  rw [qbi s5 im w hs5 him hw4];simp [hu0]
 exact qav s5 u0 hs5 h2 hPhi
def kW:List Z4:=[ ⟨0,0,0,0⟩,⟨0,0,-9,0⟩,⟨-3,-3,-3,3⟩,⟨2,0,0,1⟩ ]
def kX:List Z4:=[ ⟨20,-9,18,-8⟩,⟨21,-9,9,-3⟩,⟨9,0,0,0⟩ ]
def jw:List Z4:=[ ⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨-81,0,0,0⟩,⟨-54,54,54,54⟩,⟨0,54,-108,0⟩,⟨-42,-6,-42,6⟩,⟨-1,0,0,4⟩ ]
def jh:List Z4:=[ ⟨0,0,0,0⟩,⟨162,-72,-180,81⟩,⟨330,-138,-318,138⟩,⟨224,-108,-270,76⟩,⟨30,-54,-54,42⟩,⟨18,0,0,9⟩ ]
def ja:List Z4:=[ ⟨161,-72,1440,-644⟩,⟨1086,-486,2106,-942⟩,⟨1080,-486,972,-432⟩,⟨378,-162,162,-54⟩,⟨81,0,0,0⟩ ]
def jD:Z16:=⟨⟨25,4,0,0⟩,⟨13,1,-13,-1⟩,⟨0,0,-10,2⟩,⟨-3,3,-3,3⟩⟩
def jC:Z16:=⟨⟨-48,40,0,0⟩,⟨-41,23,41,-23⟩,⟨0,0,66,-26⟩,⟨45,-17,45,-17⟩⟩
def jB:Z16:=⟨⟨12,6,0,0⟩,⟨1,1,-1,-1⟩,⟨0,0,6,2⟩,⟨3,1,3,1⟩⟩
def jA:Z16:=⟨⟨8,0,0,0⟩,⟨3,-1,-3,1⟩,⟨0,0,-2,2⟩,⟨-1,1,-1,1⟩⟩
def jO:List Z16:=[ ⟨⟨25,-4,0,0⟩,⟨12,0,0,0⟩,⟨0,4,0,0⟩,⟨-9,7,0,0⟩⟩,⟨⟨-48,-40,0,0⟩,⟨-40,-28,0,0⟩,⟨-32,-20,0,0⟩,⟨-37,-9,0,0⟩⟩,⟨⟨12,-6,0,0⟩,⟨8,-4,0,0⟩,⟨8,-4,0,0⟩,⟨-3,1,0,0⟩⟩,⟨⟨8,0,0,0⟩,⟨4,0,0,0⟩,⟨4,0,0,0⟩,⟨1,1,0,0⟩⟩,⟨⟨1,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩ ]
def jJ:List Z16:=[ ⟨⟨-228,102,-2040,912⟩,⟨-1979,885,-1581,707⟩,⟨-2200,984,246,-110⟩,⟨-977,437,1223,-547⟩⟩,⟨⟨-252,108,-4428,1980⟩,⟨-4047,1809,-3051,1365⟩,⟨-4386,1962,612,-276⟩,⟨-1887,843,2499,-1119⟩⟩,⟨⟨939,-456,-3840,1752⟩,⟨-2502,1122,-3162,1422⟩,⟨-3528,1560,-420,180⟩,⟨-1974,870,1554,-690⟩⟩,⟨⟨1414,-486,-1782,986⟩,⟨-518,274,-2078,938⟩,⟨-1732,692,-880,448⟩,⟨-1306,570,426,-122⟩⟩,⟨⟨1212,108,-540,336⟩,⟨69,69,-813,291⟩,⟨-528,192,-114,330⟩,⟨-321,261,207,69⟩⟩,⟨⟨102,-6,-42,78⟩,⟨9,9,-99,45⟩,⟨-90,18,-36,36⟩,⟨-63,27,27,9⟩⟩,⟨⟨-1,0,0,4⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩ ]
def jI:List Z16:=[ ⟨⟨2585,-1156,23120,-10340⟩,⟨17233,-7707,13767,-6157⟩,⟨20840,-9320,-2330,1042⟩,⟨12417,-5553,-15543,6951⟩⟩,⟨⟨-4746,2130,58650,-26214⟩,⟨36129,-16155,42597,-19047⟩,⟨52890,-23658,4332,-1932⟩,⟨38295,-17127,-32571,14571⟩⟩,⟨⟨-26160,11994,58524,-26256⟩,⟨21594,-9606,57174,-25626⟩,⟨52968,-23640,24060,-10668⟩,⟨51486,-22950,-19386,8706⟩⟩,⟨⟨-26142,11606,31130,-15150⟩,⟨4146,-2014,39146,-17718⟩,⟨29860,-12900,23424,-10576⟩,⟨35602,-15706,-4210,1610⟩⟩,⟨⟨-10215,4116,10992,-4176⟩,⟨657,21,13431,-5949⟩,⟨9024,-4176,8190,-4182⟩,⟨11697,-5505,-303,111⟩⟩,⟨⟨-864,720,1800,-432⟩,⟨297,45,1773,-783⟩,⟨1170,-594,1188,-468⟩,⟨1575,-711,45,99⟩⟩ ]
def wm:List Z16:=[ ⟨⟨-997607,446136,-95016,42488⟩,⟨-740155,331013,591575,-264557⟩,⟨-102448,45812,909014,-406526⟩,⟨553210,-247400,671605,-300349⟩⟩,⟨⟨-3135436,1402388,385508,-172340⟩,⟨-1864491,833693,2339513,-1046307⟩,⟨317866,-142054,2851124,-1275028⟩,⟨2144164,-958974,1680321,-751489⟩⟩,⟨⟨-3610712,1614540,1367616,-612136⟩,⟨-1527371,683209,3330187,-1489045⟩,⟨1212984,-542636,3281974,-1467918⟩,⟨3021464,-1351102,1366667,-610991⟩⟩,⟨⟨-1959404,876516,1366332,-610684⟩,⟨-416135,185685,2236641,-999631⟩,⟨1231322,-550302,1784676,-798500⟩,⟨2012310,-900072,358911,-160731⟩⟩,⟨⟨-521874,231432,594888,-262800⟩,⟨42771,-15869,751297,-335595⟩,⟨542216,-241052,474418,-214010⟩,⟨666446,-300112,-47893,21229⟩⟩,⟨⟨-68180,27212,115100,-45772⟩,⟨30859,-10381,119735,-50941⟩,⟨104198,-44714,56092,-28316⟩,⟨99564,-46482,-31425,12657⟩⟩,⟨⟨-6632,2332,6496,-1336⟩,⟨-341,679,7237,-2443⟩,⟨5312,-2076,4098,-2618⟩,⟨4704,-2394,-963,-105⟩⟩,⟨⟨-1108,348,-156,220⟩,⟨-593,387,279,23⟩,⟨-314,126,396,-364⟩,⟨-38,-56,553,-253⟩⟩,⟨⟨-79,0,0,-8⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩ ]
noncomputable def qA {K:Type*} [CommRing K] (s5 im w:K):Polynomial K :=
 kg (wm.map (Z16.eval s5 im w))
lemma wK:kh Z4.zero Z4.add Z4.mul kW kW=jw:=by
 dsimp only [kW,jw,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))
 all_goals (dsimp only [Z4.zero,Z4.add,Z4.mul]; simp only [Z4.mk.injEq]; try norm_num)
lemma wJ:kh Z4.zero Z4.add Z4.mul kW kX=jh:=by
 dsimp only [kW,kX,jh,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl))))))
 all_goals (dsimp only [Z4.zero,Z4.add,Z4.mul]; simp only [Z4.mk.injEq]; try norm_num)
lemma wL:kh Z4.zero Z4.add Z4.mul kX kX=ja:=by
 dsimp only [kX,ja,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))
 all_goals (dsimp only [Z4.zero,Z4.add,Z4.mul]; simp only [Z4.mk.injEq]; try norm_num)
lemma wI:kA Z16.add (kA Z16.add (jw.map Z16.ofZ4) (jh.map (fun x=>Z16.smulZ4 x jA))) (ja.map (fun x=>Z16.smulZ4 x jB))=jJ:=by
 dsimp only [jw,jh,ja,jA,jB,jJ,List.map,kA]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))
 all_goals (dsimp only [Z16.ofZ4,Z16.add,Z16.smulZ4,Z4.zero,Z4.add,Z4.mul] <;> simp only [Z16.mk.injEq,Z4.mk.injEq] <;> norm_num)
lemma wH:kA Z16.add (jh.map (fun x=>Z16.smulZ4 x jC)) (ja.map (fun x=>Z16.smulZ4 x jD))=jI:=by
 dsimp only [jh,ja,jC,jD,jI,List.map,kA]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl))))))
 all_goals (dsimp only [Z16.add,Z16.smulZ4,Z4.zero,Z4.add,Z4.mul]; simp only [Z16.mk.injEq,Z4.mk.injEq]; try norm_num)
lemma wr:kA Z16.add (kh Z16.zero Z16.add Z16.smulZ4 jw jJ) (kh Z16.zero Z16.add Z16.smulZ4 ja jI)=kh Z16.zero Z16.add Z16.mul jO wm:=by
 dsimp only [jw,ja,jJ,jI,jO,wm,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))))
 all_goals (dsimp only [Z16.zero,Z16.add,Z16.mul,Z16.smulZ4,Z4.zero,Z4.add,Z4.mul,Z4.mulW4]; simp only [Z16.mk.injEq,Z4.mk.injEq]; try norm_num)
lemma wq:kJ jD jC jB jA ((kg kW).map Z16.ofZ4Hom) ((kg kX).map Z16.ofZ4Hom)=kg jO*kg wm:=by
 have hN2:kg kW*kg kW=kg jw:=by
   rw [← kD Z4.zero Z4.add Z4.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wK]
 have hND:kg kW*kg kX=kg jh:=by
   rw [← kD Z4.zero Z4.add Z4.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wJ]
 have hD2:kg kX*kg kX=kg ja:=by
   rw [← kD Z4.zero Z4.add Z4.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wL]
 have h0 : ∀ (c:Z16) (l:List Z4),kg (l.map (fun x=>Z16.smulZ4 x c))=C c*(kg l).map Z16.ofZ4Hom:=by
   intro c l
   induction l with
   | nil=>simp [kg]
   | cons x t ih =>
       simp only [List.map_cons,kg,ih,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]
       have hx:Z16.smulZ4 x c=c*Z16.ofZ4Hom x:=by
         rw [Z16.smulZ4_eq,mul_comm]
       rw [hx,map_mul];ring
 have hmid1:(kg jw).map Z16.ofZ4Hom +
     C jA*(kg jh).map Z16.ofZ4Hom +
     C jB*(kg ja).map Z16.ofZ4Hom=kg jJ:=by
   rw [← wI,kF Z16.add (fun _ _=>rfl),kF Z16.add (fun _ _=>rfl),h0,h0,kI];rfl
 have hmid2:C jC*(kg jh).map Z16.ofZ4Hom +
     C jD*(kg ja).map Z16.ofZ4Hom=kg jI:=by
   rw [← wH,kF Z16.add (fun _ _=>rfl),h0,h0]
 rw [je,← Polynomial.map_mul,hN2,← Polynomial.map_mul,hND,← Polynomial.map_mul,hD2,hmid1,hmid2];rw [← kN Z16.ofZ4Hom Z16.zero Z16.add Z16.smulZ4 rfl (fun _ _=>rfl) Z16.smulZ4_eq,← kN Z16.ofZ4Hom Z16.zero Z16.add Z16.smulZ4 rfl (fun _ _=>rfl) Z16.smulZ4_eq,← kF Z16.add (fun _ _=>rfl),wr,kD Z16.zero Z16.add Z16.mul rfl (fun _ _=>rfl) (fun _ _=>rfl)]
lemma wu {K:Type*} [CommRing K] (s5 im:K) (hs5:s5^2=5) (him:im^2 = -1):(kg kW).map (Z4.evalHom s5 im hs5 him)=etaNum s5 im:=by
 rw [kI];dsimp only [kW,List.map,kg,Z4.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z4.eval];unfold etaNum;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one];simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_zero];ring
lemma wv {K:Type*} [CommRing K] (s5 im:K) (hs5:s5^2=5) (him:im^2 = -1):(kg kX).map (Z4.evalHom s5 im hs5 him)=etaDen s5 im:=by
 rw [kI];dsimp only [kX,List.map,kg,Z4.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z4.eval];unfold etaDen;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero];simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,map_zero];ring
lemma wp {K:Type*} [CommRing K] (s5 im w:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5):(kg jO).map (Z16.evalHom s5 im w hs5 him hw4)=Q s5 w:=by
 rw [kI];dsimp only [jO,List.map,kg,Z16.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z16.eval,Z4.eval];unfold Q qS1 qS2 qS3 qS4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one];simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,map_zero];ring
lemma wh {K:Type*} [CommRing K] (s5 im w s:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5) (hws:w*s=1+im) (hs4:s^4=1-s5):2*qS4 (-s5) s=2*Z16.eval s5 im w jD/\2*(-qS3 (-s5) s)=2*Z16.eval s5 im w jC/\2*qS2 (-s5) s=2*Z16.eval s5 im w jB/\2*(-qS1 (-s5) s)=2*Z16.eval s5 im w jA:=by
 have h4s:4*s=(1+im)*(s5-1)*w^3:=by
   calc 4*s=(s5^2-1)*s:=by rw [hs5]; ring
     _=(s5-1)*(1+s5)*s:=by ring
     _=(s5-1)*w^4*s:=by rw [← hw4]
     _=(w*s)*(s5-1)*w^3:=by ring
     _=(1+im)*(s5-1)*w^3:=by rw [hws]
 have h4s2:4*s^2=2*im*(s5-1)*w^2:=by
   calc 4*s^2=(s5^2-1)*s^2:=by rw [hs5]; ring
     _=(s5-1)*(1+s5)*s^2:=by ring
     _=(s5-1)*w^4*s^2:=by rw [← hw4]
     _=(w*s)^2*(s5-1)*w^2:=by ring
     _=(1+im)^2*(s5-1)*w^2:=by rw [hws]
     _=(1+2*im+im^2)*(s5-1)*w^2:=by ring
     _=2*im*(s5-1)*w^2:=by rw [him]; ring
 have h2s3:2*s^3=(1-im)*(1-s5)*w:=by
   calc 2*s^3=(1-im^2)*s^3:=by rw [him]; ring
     _=(1-im)*(1+im)*s^3:=by ring
     _=(1-im)*(w*s)*s^3:=by rw [← hws]
     _=(1-im)*s^4*w:=by ring
     _=(1-im)*(1-s5)*w:=by rw [hs4]
 have aux : ∀ (a0 a1 a2 a3:K),2*(a0+4*a1*s+4*a2*s^2+a3*s^3) =
     2*a0+2*a1*((1+im)*(s5-1)*w^3) +
     2*a2*(2*im*(s5-1)*w^2)+a3*((1-im)*(1-s5)*w):=by
   intro a0 a1 a2 a3;linear_combination 2*a1*h4s+2*a2*h4s2+a3*h2s3
 refine ⟨?_,?_,?_,?_⟩
 · have h0:=aux (25+4*s5) 3 (-s5) (-9-7*s5)
   have hL:2*qS4 (-s5) s =
       2*(25+4*s5+4*3*s+4 * -s5*s^2+(-9-7*s5)*s^3):=by
     unfold qS4; ring
   rw [hL,h0];dsimp only [jD,Z16.eval,Z4.eval]; push_cast; ring_nf; rw [hs5]; ring
 · have h1:=aux (-48+40*s5) (-10+7*s5) (-8+5*s5) (-37+9*s5)
   have hL:2*(-qS3 (-s5) s) =
       2*(-48+40*s5+4*(-10+7*s5)*s+4*(-8+5*s5)*s^2 +
         (-37+9*s5)*s^3):=by
     unfold qS3; ring
   rw [hL,h1];dsimp only [jC,Z16.eval,Z4.eval]; push_cast; ring_nf; rw [hs5]; ring
 · have h2:=aux (12+6*s5) (2+s5) (2+s5) (-3-s5)
   have hL:2*qS2 (-s5) s =
       2*(12+6*s5+4*(2+s5)*s+4*(2+s5)*s^2+(-3-s5)*s^3):=by
     unfold qS2; ring
   rw [hL,h2];dsimp only [jB,Z16.eval,Z4.eval]; push_cast; ring_nf; rw [hs5]; ring
 · have h3:=aux 8 1 1 (1-s5)
   have hL:2*(-qS1 (-s5) s) =
       2*(8+4*1*s+4*1*s^2+(1-s5)*s^3):=by
     unfold qS1; ring
   rw [hL,h3];dsimp only [jA,Z16.eval,Z4.eval]; push_cast; ring_nf; rw [hs5]; ring
theorem qci {K:Type*} [CommRing K] (s5 im w s:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5) (hws:w*s=1+im) (hs4:s^4=1-s5):C 2*td (-s5) s (etaNum s5 im) (etaDen s5 im)=Q s5 w*(C 2*qA s5 im w):=by
 let f:=Z16.evalHom s5 im w hs5 him hw4;have hmap:=congrArg (Polynomial.map f) wq;rw [jv,Polynomial.map_map,Z16.evalHom_comp_ofZ4Hom,Polynomial.map_map,Z16.evalHom_comp_ofZ4Hom,wu,wv,Polynomial.map_mul,wp] at hmap
 have hqA:(kg wm).map f=qA s5 im w:=by
  rw [kI]; rfl
 rw [hqA] at hmap;obtain ⟨h0,h1,h2,h3⟩:=wh s5 im w s hs5 him hw4 hws hs4
 have hC : ∀ a b:K,2*a=2*b->C (2:K)*C a=C (2:K)*C b:=by
  intro a b hab;rw [← map_mul,← map_mul,hab]
 have hLHS:C 2*td (-s5) s (etaNum s5 im) (etaDen s5 im) =
   C 2*kJ (f jD) (f jC) (f jB) (f jA)
    (etaNum s5 im) (etaDen s5 im):=by
  rw [jx];unfold kJ;have hc0:C (2:K)*C (qS4 (-s5) s)=C 2*C (f jD):=hC _ _ h0;have hc1:C (2:K)*C (-qS3 (-s5) s)=C 2*C (f jC):=hC _ _ h1;have hc2:C (2:K)*C (qS2 (-s5) s)=C 2*C (f jB):=hC _ _ h2;have hc3:C (2:K)*C (-qS1 (-s5) s)=C 2*C (f jA):=hC _ _ h3;linear_combination
   (etaDen s5 im)^4*hc0+(etaNum s5 im*(etaDen s5 im)^3)*hc1 +
   ((etaNum s5 im)^2*(etaDen s5 im)^2)*hc2 +
   ((etaNum s5 im)^3*etaDen s5 im)*hc3
 rw [hLHS,hmap];ring
theorem qbc {K:Type*} [Field K] (s5 im w s:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5) (hws:w*s=1+im) (hs4:s^4=1-s5) (h2:(2:K)≠0) (u:K) (hden:(etaDen s5 im).eval u≠0) (hQ:(Q s5 w).eval u=0):(Q (-s5) s).eval ((etaNum s5 im).eval u/(etaDen s5 im).eval u)=0:=by
 have h0:=congrArg (Polynomial.eval u) (qci s5 im w s hs5 him hw4 hws hs4);simp only [eval_mul,eval_C,hQ,zero_mul] at h0
 have hcl:(td (-s5) s (etaNum s5 im) (etaDen s5 im)).eval u=0 :=
  (mul_eq_zero.mp h0).resolve_left h2
 rw [qaJ (-s5) s (etaNum s5 im) (etaDen s5 im) hden] at hcl;exact (mul_eq_zero.mp hcl).resolve_left (pow_ne_zero 4 hden)
theorem qc7 {K:Type*} [Field K] (s5 im w s:K) (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5) (hws:w*s=1+im) (hs4:s^4=1-s5) (h2:(2:K)≠0) (m : ℕ) (v:K) (hden:(etaDen (-s5) (-im)).eval v≠0) (hQ:(Q (-s5) (im^m*s)).eval v=0):(Q s5 ((-im)^(m+1)*w)).eval ((etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v)=0:=by
 have hs5':(-s5)^2=5:=by linear_combination hs5
 have him':(-im)^2 = -1:=by linear_combination him
 have him4:im^4=1:=by
   calc im^4=(im^2)^2:=by ring
     _=(-1)^2:=by rw [him]
     _=1:=by ring
 have hnim4:(-im)^4=1:=by
   calc (-im)^4=((-im)^2)^2:=by ring
     _=(-1)^2:=by rw [him']
     _=1:=by ring
 have h0:im*(-im)=1:=by linear_combination -him
 have hw4':(im^m*s)^4=1+(-s5):=by
   rw [mul_pow,← pow_mul,mul_comm m 4,pow_mul,him4,one_pow,one_mul,hs4]; ring
 have hs4':((-im)^(m+1)*w)^4=1-(-s5):=by
   rw [mul_pow,← pow_mul,mul_comm (m+1) 4,pow_mul,hnim4,one_pow,one_mul,hw4]; ring
 have hws':(im^m*s)*((-im)^(m+1)*w)=1+(-im):=by
   calc (im^m*s)*((-im)^(m+1)*w)
       = (im*(-im))^m*(-im)*(w*s):=by rw [mul_pow,pow_succ]; ring
     _=1^m*(-im)*(1+im):=by rw [h0,hws]
     _=1+(-im):=by linear_combination -him
 have h:=qbc (-s5) (-im) (im^m*s) ((-im)^(m+1)*w)
   hs5' him' hw4' hws' hs4' h2 v hden hQ
 simpa only [neg_neg] using h
theorem qc4 {K:Type*} [Field K] (s5 im w s:K)
   (hs5:s5^2=5) (him:im^2 = -1) (hw4:w^4=1+s5)
   (hws:w*s=1+im) (hs4:s^4=1-s5)
   (h2:(2:K)≠0) (m : ℕ) (v:K)
   (hden1:(etaDen (-s5) (-im)).eval v≠0)
   (hden2:(etaDen s5 im).eval ((etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v)≠0)
   (hQ:(Q (-s5) (im^m*s)).eval v=0) :
   let u:=(etaNum (-s5) (-im)).eval v/(etaDen (-s5) (-im)).eval v
   (Q (-s5) (im^(m+1)*s)).eval ((etaNum s5 im).eval u/(etaDen s5 im).eval u)=0:=by
 have hu:=qc7 s5 im w s hs5 him hw4 hws hs4 h2 m v hden1 hQ
 have him4:im^4=1:=by
   calc im^4=(im^2)^2:=by ring
     _=(-1)^2:=by rw [him]
     _=1:=by ring
 have hnim4:(-im)^4=1:=by
   calc (-im)^4=(im^2)^2:=by ring
     _=(-1)^2:=by rw [him]
     _=1:=by ring
 have h0:(-im)*im=1:=by linear_combination -him
 have hw4':((-im)^(m+1)*w)^4=1+s5:=by
   rw [mul_pow,← pow_mul,mul_comm (m+1) 4,pow_mul,hnim4,one_pow,one_mul,hw4]
 have hs4':(im^(m+1)*s)^4=1-s5:=by
   rw [mul_pow,← pow_mul,mul_comm (m+1) 4,pow_mul,him4,one_pow,one_mul,hs4]
 have hws':((-im)^(m+1)*w)*(im^(m+1)*s)=1+im:=by
   calc ((-im)^(m+1)*w)*(im^(m+1)*s)
       = ((-im)*im)^(m+1)*(w*s):=by rw [mul_pow]; ring
     _=1^(m+1)*(1+im):=by rw [h0,hws]
     _=1+im:=by ring
 exact qbc s5 im ((-im)^(m+1)*w) (im^(m+1)*s)
   hs5 him hw4' hws' hs4' h2 _ hden2 hu
def kS:List Z2:=[ ⟨0,0⟩,⟨-45,20⟩,⟨-70,30⟩,⟨-40,14⟩,⟨-10,2⟩,⟨-1,0⟩ ]
def kT:List Z2:=[ ⟨9,-4⟩,⟨30,-14⟩,⟨40,-14⟩,⟨10,-10⟩,⟨5,0⟩ ]
def jf:List Z2:=[ ⟨0,0⟩,⟨0,0⟩,⟨4025,-1800⟩,⟨12300,-5500⟩,⟨15800,-7060⟩,⟨11100,-4940⟩,⟨4670,-2040⟩,⟨1220,-500⟩,⟨200,-68⟩,⟨20,-4⟩,⟨1,0⟩ ]
def jb:List Z2:=[ ⟨0,0⟩,⟨-805,360⟩,⟨-3980,1780⟩,⟨-8040,3596⟩,⟨-8660,3868⟩,⟨-5454,2424⟩,⟨-2020,924⟩,⟨-440,204⟩,⟨-60,20⟩,⟨-5,0⟩ ]
def kV:List Z2:=[ ⟨161,-72⟩,⟨1100,-492⟩,⟨3160,-1412⟩,⟨4940,-2220⟩,⟨4670,-2040⟩,⟨2500,-1220⟩,⟨1000,-340⟩,⟨100,-100⟩,⟨25,0⟩ ]
def jT:Z8:=⟨⟨25,-4⟩,⟨12,0⟩,⟨0,4⟩,⟨-9,7⟩⟩
def jS:Z8:=⟨⟨-48,-40⟩,⟨-40,-28⟩,⟨-32,-20⟩,⟨-37,-9⟩⟩
def jR:Z8:=⟨⟨12,-6⟩,⟨8,-4⟩,⟨8,-4⟩,⟨-3,1⟩⟩
def jQ:Z8:=⟨⟨8,0⟩,⟨4,0⟩,⟨4,0⟩,⟨1,1⟩⟩
def jN:List Z8:=[ ⟨⟨4092,-1830⟩,⟨2728,-1220⟩,⟨2728,-1220⟩,⟨-843,377⟩⟩,⟨⟨21520,-9624⟩,⟨15420,-6896⟩,⟨15420,-6896⟩,⟨-4765,2131⟩⟩,⟨⟨52465,-23464⟩,⟨37600,-16816⟩,⟨37600,-16816⟩,⟨-11620,5196⟩⟩,⟨⟨73860,-33012⟩,⟨51760,-23136⟩,⟨51760,-23136⟩,⟨-15980,7156⟩⟩,⟨⟨63760,-28616⟩,⟨43520,-19528⟩,⟨43520,-19528⟩,⟨-13530,5998⟩⟩,⟨⟨34068,-15188⟩,⟨22584,-10064⟩,⟨22584,-10064⟩,⟨-6934,3130⟩⟩,⟨⟨10710,-4728⟩,⟨6720,-3024⟩,⟨6720,-3024⟩,⟨-2100,924⟩⟩,⟨⟨1900,-668⟩,⟨1040,-384⟩,⟨1040,-384⟩,⟨-220,164⟩⟩,⟨⟨20,-58⟩,⟨-40,-20⟩,⟨-40,-20⟩,⟨-35,-15⟩⟩,⟨⟨-20,-4⟩,⟨-20,0⟩,⟨-20,0⟩,⟨-5,-5⟩⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ]
def jM:List Z8:=[ ⟨⟨5465,-2444⟩,⟨1932,-864⟩,⟨-1440,644⟩,⟨-3969,1775⟩⟩,⟨⟨3980,-1780⟩,⟨-5000,2236⟩,⟨-20080,8980⟩,⟨-13535,6053⟩⟩,⟨⟨-57720,25820⟩,⟨-52080,23296⟩,⟨-78880,35280⟩,⟨-10700,4788⟩⟩,⟨⟨-165380,73732⟩,⟨-122560,54640⟩,⟨-146720,65488⟩,⟨13500,-6132⟩⟩,⟨⟨-200370,91056⟩,⟨-139080,63280⟩,⟨-150480,68104⟩,⟨32930,-14126⟩⟩,⟨⟨-136108,61308⟩,⟨-91200,41112⟩,⟨-92272,41512⟩,⟨27518,-12122⟩⟩,⟨⟨-56040,23948⟩,⟨-36560,15520⟩,⟨-34560,14832⟩,⟨12260,-5948⟩⟩,⟨⟨-15180,4908⟩,⟨-9760,2960⟩,⟨-8320,2672⟩,⟨2700,-1988⟩⟩,⟨⟨-495,1340⟩,⟨-100,880⟩,⟨-80,660⟩,⟨1095,-25⟩⟩,⟨⟨240,200⟩,⟨200,140⟩,⟨160,100⟩,⟨185,45⟩⟩ ]
def wl:List Z8:=[ ⟨⟨51841,-23184⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨⟨121016,-54120⟩,⟨293712,-131352⟩,⟨-293712,131352⟩,⟨-90762,40590⟩⟩,⟨⟨92144,-41208⟩,⟨1055424,-472000⟩,⟨-1022688,457360⟩,⟨-946304,423200⟩⟩,⟨⟨463368,-207224⟩,⟨1463640,-654560⟩,⟨-1461064,653408⟩,⟨-3168594,1417038⟩⟩,⟨⟨1990396,-890128⟩,⟨800256,-357888⟩,⟨-1036960,463744⟩,⟨-5546880,2480640⟩⟩,⟨⟨4079128,-1824264⟩,⟨-210832,94280⟩,⟨-283248,126680⟩,⟨-5901946,2639422⟩⟩,⟨⟨5024624,-2246856⟩,⟨-554304,247872⟩,⟨115872,-51856⟩,⟨-3936256,1760416⟩⟩,⟨⟨4137704,-1850904⟩,⟨-285640,127680⟩,⟨152184,-68032⟩,⟨-1452962,649502⟩⟩,⟨⟨2390022,-1066032⟩,⟨0,0⟩,⟨87360,-39424⟩,⟨0,0⟩⟩,⟨⟨979112,-435896⟩,⟨67120,-30280⟩,⟨35792,-16120⟩,⟨341586,-153958⟩⟩,⟨⟨284496,-123208⟩,⟨31296,-13632⟩,⟨5728,-3216⟩,⟨217984,-98720⟩⟩,⟨⟨55576,-23144⟩,⟨2184,-1504⟩,⟨-4376,1376⟩,⟨76922,-35046⟩⟩,⟨⟨7676,-2096⟩,⟨-1536,1536⟩,⟨-2720,1664⟩,⟨17280,-7680⟩⟩,⟨⟨-376,-472⟩,⟨-1520,280⟩,⟨-1552,264⟩,⟨1842,-1254⟩⟩,⟨⟨336,136⟩,⟨64,192⟩,⟨-32,144⟩,⟨256,-32⟩⟩,⟨⟨-8,-8⟩,⟨-24,0⟩,⟨-24,0⟩,⟨-6,-6⟩⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ]
noncomputable def qB1 {K:Type*} [CommRing K] (s5 s':K):Polynomial K :=
 kg (wl.map (Z8.eval (-s5) s'))
lemma wA:kh Z2.zero Z2.add Z2.mul kS kS=jf:=by
 dsimp only [kS,jf,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))
 all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
lemma wz:kh Z2.zero Z2.add Z2.mul kS kT=jb:=by
 dsimp only [kS,kT,jb,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl))))))))))
 all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
lemma wB:kh Z2.zero Z2.add Z2.mul kT kT=kV:=by
 dsimp only [kT,kV,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))
 all_goals (dsimp only [Z2.zero,Z2.add,Z2.mul]; simp only [Z2.mk.injEq]; try norm_num)
lemma wG:kA Z8.add (kA Z8.add (jf.map Z8.ofZ2) (jb.map (fun x=>Z8.smulZ2 x jQ))) (kV.map (fun x=>Z8.smulZ2 x jR))=jN:=by
 dsimp only [jf,jb,kV,jQ,jR,jN,List.map,kA]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))
 all_goals (dsimp only [Z8.ofZ2,Z8.add,Z8.smulZ2,Z2.zero,Z2.add,Z2.mul] <;> simp only [Z8.mk.injEq,Z2.mk.injEq] <;> norm_num)
lemma wF:kA Z8.add (jb.map (fun x=>Z8.smulZ2 x jS)) (kV.map (fun x=>Z8.smulZ2 x jT))=jM:=by
 dsimp only [jb,kV,jS,jT,jM,List.map,kA]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl))))))))))
 all_goals (dsimp only [Z8.add,Z8.smulZ2,Z2.zero,Z2.add,Z2.mul]; simp only [Z8.mk.injEq,Z2.mk.injEq]; try norm_num)
lemma wx:kA Z8.add (kh Z8.zero Z8.add Z8.smulZ2 jf jN) (kh Z8.zero Z8.add Z8.smulZ2 kV jM)=kh Z8.zero Z8.add Z8.mul Q_Z8 wl:=by
 dsimp only [jf,kV,jN,jM,Q_Z8,wl,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl)))))))))))))))))))))
 all_goals (dsimp only [Z8.zero,Z8.add,Z8.mul,Z8.smulZ2,Z2.zero,Z2.add,Z2.mul,Z2.mulW4]; simp only [Z8.mk.injEq,Z2.mk.injEq]; try norm_num)
lemma ww:kJ jT jS jR jQ ((kg kS).map Z8.ofZ2Hom) ((kg kT).map Z8.ofZ2Hom)=kg Q_Z8*kg wl:=by
 have hN2:kg kS*kg kS=kg jf:=by
   rw [← kD Z2.zero Z2.add Z2.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wA]
 have hND:kg kS*kg kT=kg jb:=by
   rw [← kD Z2.zero Z2.add Z2.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wz]
 have hD2:kg kT*kg kT=kg kV:=by
   rw [← kD Z2.zero Z2.add Z2.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),wB]
 have h0 : ∀ (c:Z8) (l:List Z2),kg (l.map (fun x=>Z8.smulZ2 x c))=C c*(kg l).map Z8.ofZ2Hom:=by
   intro c l
   induction l with
   | nil=>simp [kg]
   | cons x t ih =>
       simp only [List.map_cons,kg,ih,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]
       have hx:Z8.smulZ2 x c=c*Z8.ofZ2Hom x:=by
         rw [Z8.smulZ2_eq,mul_comm]
       rw [hx,map_mul];ring
 have hmid1:(kg jf).map Z8.ofZ2Hom +
     C jQ*(kg jb).map Z8.ofZ2Hom +
     C jR*(kg kV).map Z8.ofZ2Hom=kg jN:=by
   rw [← wG,kF Z8.add (fun _ _=>rfl),kF Z8.add (fun _ _=>rfl),h0,h0,kI];rfl
 have hmid2:C jS*(kg jb).map Z8.ofZ2Hom +
     C jT*(kg kV).map Z8.ofZ2Hom=kg jM:=by
   rw [← wF,kF Z8.add (fun _ _=>rfl),h0,h0]
 rw [je,← Polynomial.map_mul,hN2,← Polynomial.map_mul,hND,← Polynomial.map_mul,hD2,hmid1,hmid2];rw [← kN Z8.ofZ2Hom Z8.zero Z8.add Z8.smulZ2 rfl (fun _ _=>rfl) Z8.smulZ2_eq,← kN Z8.ofZ2Hom Z8.zero Z8.add Z8.smulZ2 rfl (fun _ _=>rfl) Z8.smulZ2_eq,← kF Z8.add (fun _ _=>rfl),wx,kD Z8.zero Z8.add Z8.mul rfl (fun _ _=>rfl) (fun _ _=>rfl)]
lemma wn {K:Type*} [CommRing K] (s5:K) (hs5:(-s5)^2=5):(kg kS).map (Z2.evalHom (-s5) hs5)=iotaSigNum s5:=by
 rw [kI];dsimp only [kS,List.map,kg,Z2.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z2.eval];unfold iotaSigNum;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one];simp only [map_add,map_mul,map_neg,map_ofNat,map_one,map_zero];ring
lemma wo {K:Type*} [CommRing K] (s5:K) (hs5:(-s5)^2=5):(kg kT).map (Z2.evalHom (-s5) hs5)=iotaSigDen s5:=by
 rw [kI];dsimp only [kT,List.map,kg,Z2.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z2.eval];unfold iotaSigDen;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero];simp only [map_add,map_mul,map_neg,map_ofNat,map_zero];ring
theorem qc5 {K:Type*} [CommRing K] (s5 s':K) (hs5:s5^2=5) (hs4:s'^4=1-s5):td (-s5) s' (iotaSigNum s5) (iotaSigDen s5)=Q (-s5) s'*qB1 s5 s':=by
 have hs5':(-s5)^2=5:=by linear_combination hs5
 have hw4':s'^4=1+(-s5):=by linear_combination hs4
 let f:=Z8.evalHom (-s5) s' hs5' hw4';have hmap:=congrArg (Polynomial.map f) ww;rw [jv,Polynomial.map_map,Z8.evalHom_comp_ofZ2Hom,Polynomial.map_map,Z8.evalHom_comp_ofZ2Hom,wn,wo,Polynomial.map_mul,jZ] at hmap
 have hqB1:(kg wl).map f=qB1 s5 s':=by
  rw [kI]; rfl
 rw [hqB1] at hmap;rw [jx]
 have hc0:f jT=qS4 (-s5) s':=by
  dsimp [f,Z8.evalHom,Z8.eval,Z2.eval,jT,qS4]; push_cast; ring
 have hc1:f jS = -qS3 (-s5) s':=by
  dsimp [f,Z8.evalHom,Z8.eval,Z2.eval,jS,qS3]; push_cast; ring
 have hc2:f jR=qS2 (-s5) s':=by
  dsimp [f,Z8.evalHom,Z8.eval,Z2.eval,jR,qS2]; push_cast; ring
 have hc3:f jQ = -qS1 (-s5) s':=by
  dsimp [f,Z8.evalHom,Z8.eval,Z2.eval,jQ,qS1]; push_cast; ring
 rw [hc0,hc1,hc2,hc3] at hmap;exact hmap
theorem qc6 {K:Type*} [Field K] (s5 s':K) (hs5:s5^2=5) (hs4:s'^4=1-s5) (v:K) (hden:(iotaSigDen s5).eval v≠0) (hQ:(Q (-s5) s').eval v=0):(Q (-s5) s').eval ((iotaSigNum s5).eval v/(iotaSigDen s5).eval v)=0:=by
 have h0:=congrArg (Polynomial.eval v) (qc5 s5 s' hs5 hs4);simp only [eval_mul,hQ,zero_mul] at h0;rw [qaJ (-s5) s' (iotaSigNum s5) (iotaSigDen s5) hden] at h0;exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 hden)
def wt:List Z16:=[ ⟨⟨-12428,-5588,12944,5776⟩,⟨8494,3856,-9326,-4176⟩,⟨-6688,-3040,7316,3276⟩,⟨5417,2439,-5623,-2521⟩⟩,⟨⟨6352,2768,8632,3880⟩,⟨-4752,-2054,-11472,-5146⟩,⟨-236,-140,8576,3824⟩,⟨235,77,-3621,-1587⟩⟩,⟨⟨-1396,-652,-26896,-12016⟩,⟨57748,25854,-180,-94⟩,⟨-58120,-26008,-42132,-18844⟩,⟨11829,5279,42645,19087⟩⟩,⟨⟨0,0,25712,11504⟩,⟨27938,12500,-27938,-12500⟩,⟨-27364,-12244,0,0⟩,⟨4871,2181,4871,2181⟩⟩ ]
def ws:List Z16:=[ ⟨⟨-12428,-5588,-12944,-5776⟩,⟨-9326,-4176,8494,3856⟩,⟨6688,3040,7316,3276⟩,⟨5623,2521,-5417,-2439⟩⟩,⟨⟨6352,2768,-8632,-3880⟩,⟨-11472,-5146,-4752,-2054⟩,⟨236,140,8576,3824⟩,⟨3621,1587,-235,-77⟩⟩,⟨⟨-1396,-652,26896,12016⟩,⟨-180,-94,57748,25854⟩,⟨58120,26008,-42132,-18844⟩,⟨-42645,-19087,-11829,-5279⟩⟩,⟨⟨0,0,-25712,-11504⟩,⟨-27938,-12500,27938,12500⟩,⟨27364,12244,0,0⟩,⟨-4871,-2181,-4871,-2181⟩⟩ ]
def wd:List Z16:=[ ⟨⟨25,-4,0,0⟩,⟨0,0,12,0⟩,⟨0,-4,0,0⟩,⟨0,0,9,-7⟩⟩,⟨⟨-48,-40,0,0⟩,⟨0,0,-40,-28⟩,⟨32,20,0,0⟩,⟨0,0,37,9⟩⟩,⟨⟨12,-6,0,0⟩,⟨0,0,8,-4⟩,⟨-8,4,0,0⟩,⟨0,0,3,-1⟩⟩,⟨⟨8,0,0,0⟩,⟨0,0,4,0⟩,⟨-4,0,0,0⟩,⟨0,0,-1,-1⟩⟩,⟨⟨1,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩ ]
def wN:List Z8:=[ ⟨⟨23320,10408⟩,⟨-18532,-8288⟩,⟨13464,6040⟩,⟨-9376,-4220⟩⟩,⟨⟨-736,-352⟩,⟨-528,-204⟩,⟨576,256⟩,⟨196,72⟩⟩,⟨⟨3368,1496⟩,⟨-184,-68⟩,⟨-3128,-1400⟩,⟨1196,528⟩⟩,⟨⟨0,0⟩,⟨-1308,-584⟩,⟨0,0⟩,⟨800,356⟩⟩ ]
def wM:List Z8:=[ ⟨⟨23320,10408⟩,⟨18532,8288⟩,⟨13464,6040⟩,⟨9376,4220⟩⟩,⟨⟨-736,-352⟩,⟨528,204⟩,⟨576,256⟩,⟨-196,-72⟩⟩,⟨⟨3368,1496⟩,⟨184,68⟩,⟨-3128,-1400⟩,⟨-1196,-528⟩⟩,⟨⟨0,0⟩,⟨1308,584⟩,⟨0,0⟩,⟨-800,-356⟩⟩ ]
noncomputable def A1 {K:Type*} [CommRing K] (s5 im s:K):Polynomial K :=
 kg (wt.map (Z16.eval (-s5) im s))
noncomputable def B1 {K:Type*} [CommRing K] (s5 im s:K):Polynomial K :=
 kg (ws.map (Z16.eval (-s5) im s))
noncomputable def A2 {K:Type*} [CommRing K] (s5 s:K):Polynomial K :=
 kg (wN.map (Z8.eval (-s5) s))
noncomputable def B2 {K:Type*} [CommRing K] (s5 s:K):Polynomial K :=
 kg (wM.map (Z8.eval (-s5) s))
lemma jX:kA Z16.add (kh Z16.zero Z16.add Z16.mul wt jO) (kh Z16.zero Z16.add Z16.mul ws wd)=[⟨⟨256,0,0,0⟩,Z4.zero,Z4.zero,Z4.zero⟩,Z16.zero,Z16.zero,Z16.zero,Z16.zero,Z16.zero,Z16.zero,Z16.zero]:=by
 dsimp only [wt,ws,jO,wd,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl))))))))
 all_goals (dsimp only [Z16.zero,Z16.add,Z16.mul,Z4.zero,Z4.add,Z4.mul,Z4.mulW4]; simp only [Z16.mk.injEq,Z4.mk.injEq]; try norm_num)
lemma wa:kA Z8.add (kh Z8.zero Z8.add Z8.mul wN Q_Z8) (kh Z8.zero Z8.add Z8.mul wM jc)=[⟨⟨512,0⟩,Z2.zero,Z2.zero,Z2.zero⟩,Z8.zero,Z8.zero,Z8.zero,Z8.zero,Z8.zero,Z8.zero,Z8.zero]:=by
 dsimp only [wN,wM,Q_Z8,jc,kh,kA,kB]
 refine kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (kf ?_ (rfl))))))))
 all_goals (dsimp only [Z8.zero,Z8.add,Z8.mul,Z2.zero,Z2.add,Z2.mul,Z2.mulW4]; simp only [Z8.mk.injEq,Z2.mk.injEq]; try norm_num)
lemma wD {K:Type*} [CommRing K] (s5 im s:K) (hs5:(-s5)^2=5) (him:im^2 = -1) (hs4:s^4=1+(-s5)):(kg wd).map (Z16.evalHom (-s5) im s hs5 him hs4)=Q (-s5) (im*s):=by
 rw [kI];dsimp only [wd,List.map,kg,Z16.evalHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Z16.eval,Z4.eval];unfold Q qS1 qS2 qS3 qS4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one];simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,map_zero]
 have h0:(C im:Polynomial K)^2 = -1:=by
  rw [← map_pow,him,map_neg,map_one]
 have hCim3:(C im:Polynomial K)^3 = -C im:=by
  rw [pow_succ,h0]; ring
 ring_nf;rw [h0,hCim3];ring
theorem qbK {K:Type*} [CommRing K] (s5 im s:K) (hs5:s5^2=5) (him:im^2 = -1) (hs4:s^4=1-s5):A1 s5 im s*Q (-s5) s+B1 s5 im s*Q (-s5) (im*s)=C 256:=by
 have hs5':(-s5)^2=5:=by linear_combination hs5
 have hw4':s^4=1+(-s5):=by linear_combination hs4
 let f:=Z16.evalHom (-s5) im s hs5' him hw4'
 have hZ:kg wt*kg jO+kg ws*kg wd =
   C (⟨⟨256,0,0,0⟩,Z4.zero,Z4.zero,Z4.zero⟩:Z16):=by
  rw [← kD Z16.zero Z16.add Z16.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),← kD Z16.zero Z16.add Z16.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),← kF Z16.add (fun _ _=>rfl),jX];have hz:Z16.zero=(0:Z16):=rfl;simp [kg,hz]
 have hK:=congrArg (Polynomial.map f) hZ;rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,wp,wD] at hK
 have hA1:(kg wt).map f=A1 s5 im s:=by rw [kI]; rfl
 have hB1:(kg ws).map f=B1 s5 im s:=by rw [kI]; rfl
 have h256:f ⟨⟨256,0,0,0⟩,Z4.zero,Z4.zero,Z4.zero⟩=256:=by
  simp [f,Z16.evalHom,Z16.eval,Z4.eval,Z4.zero]
 rw [hA1,hB1,h256] at hK;exact hK
theorem qbJ {K:Type*} [CommRing K] (s5 s:K) (hs5:s5^2=5) (hs4:s^4=1-s5):A2 s5 s*Q (-s5) s+B2 s5 s*Q (-s5) (-s)=C 512:=by
 have hs5':(-s5)^2=5:=by linear_combination hs5
 have hw4':s^4=1+(-s5):=by linear_combination hs4
 let f:=Z8.evalHom (-s5) s hs5' hw4'
 have hZ:kg wN*kg Q_Z8+kg wM*kg jc =
   C (⟨⟨512,0⟩,Z2.zero,Z2.zero,Z2.zero⟩:Z8):=by
  rw [← kD Z8.zero Z8.add Z8.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),← kD Z8.zero Z8.add Z8.mul rfl (fun _ _=>rfl) (fun _ _=>rfl),← kF Z8.add (fun _ _=>rfl),wa];have hz:Z8.zero=(0:Z8):=rfl;simp [kg,hz]
 have hK:=congrArg (Polynomial.map f) hZ;rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,jZ,jE] at hK
 have hA2:(kg wN).map f=A2 s5 s:=by rw [kI]; rfl
 have hB2:(kg wM).map f=B2 s5 s:=by rw [kI]; rfl
 have h512:f ⟨⟨512,0⟩,Z2.zero,Z2.zero,Z2.zero⟩=512:=by
  simp [f,Z8.evalHom,Z8.eval,Z2.eval,Z2.zero]
 rw [hA2,hB2,h512] at hK;exact hK
lemma kG {K:Type*} [Field K] (s5 im s':K) (hs5:s5^2=5) (him:im^2 = -1) (hs4:s'^4=1-s5) (h2:(2:K)≠0):IsCoprime (Q (-s5) s') (Q (-s5) (im*s')):=by
 have h256:(256:K)≠0:=by
   have:(256:K)=(2:K)^8:=by norm_num
   rw [this]; exact pow_ne_zero 8 h2
 refine ⟨C (256:K)⁻¹ * A1 s5 im s',C (256:K)⁻¹ * B1 s5 im s',?_⟩
 have h:=qbK s5 im s' hs5 him hs4
 calc C (256:K)⁻¹ * A1 s5 im s'*Q (-s5) s' +
       C (256:K)⁻¹ * B1 s5 im s'*Q (-s5) (im*s')
     = C (256:K)⁻¹ * (A1 s5 im s'*Q (-s5) s'+B1 s5 im s'*Q (-s5) (im*s')):=by ring
   _=C (256:K)⁻¹ * C 256:=by rw [h]
   _=1:=by rw [← map_mul,inv_mul_cancel₀ h256,map_one]
lemma kO {K:Type*} [Field K] (s5 s':K) (hs5:s5^2=5) (hs4:s'^4=1-s5) (h2:(2:K)≠0):IsCoprime (Q (-s5) s') (Q (-s5) (-s')):=by
 have h512:(512:K)≠0:=by
   have:(512:K)=(2:K)^9:=by norm_num
   rw [this]; exact pow_ne_zero 9 h2
 refine ⟨C (512:K)⁻¹ * A2 s5 s',C (512:K)⁻¹ * B2 s5 s',?_⟩
 have h:=qbJ s5 s' hs5 hs4
 calc C (512:K)⁻¹ * A2 s5 s'*Q (-s5) s' +
       C (512:K)⁻¹ * B2 s5 s'*Q (-s5) (-s')
     = C (512:K)⁻¹ * (A2 s5 s'*Q (-s5) s'+B2 s5 s'*Q (-s5) (-s')):=by ring
   _=C (512:K)⁻¹ * C 512:=by rw [h]
   _=1:=by rw [← map_mul,inv_mul_cancel₀ h512,map_one]
theorem qbN {K:Type*} [Field K] (s5 im s:K) (hs5:s5^2=5) (him:im^2 = -1) (hs4:s^4=1-s5) (h2:(2:K)≠0) {j₁ j₂:Fin 4} (hne:j₁≠j₂):IsCoprime (Q (-s5) (im^j₁.val*s)) (Q (-s5) (im^j₂.val*s)):=by
 have him4:im^4=1:=by
   calc im^4=(im^2)^2:=by ring
     _=(-1)^2:=by rw [him]
     _=1:=by ring
 have h0 : ∀ k : ℕ,(im^k*s)^4=1-s5:=fun k=>by
   rw [mul_pow,← pow_mul,mul_comm k 4,pow_mul,him4,one_pow,one_mul,hs4]
 have h1:(im*s)^4=1-s5:=by simpa using h0 1
 have him2:im^2*s = -s:=by linear_combination s*him
 have him3:im^3*s = -(im*s):=by linear_combination im*s*him
 fin_cases j₁ <;> fin_cases j₂
 · exact absurd rfl hne
 · simpa using kG s5 im s hs5 him hs4 h2
 · simpa [him2] using kO s5 s hs5 hs4 h2
 · have h:=(kG s5 im (im^3*s) hs5 him (h0 3) h2).symm
   have h4:im*(im^3*s)=s:=by
     calc im*(im^3*s)=im^4*s:=by ring
       _=s:=by rw [him4,one_mul]
   simpa [h4] using h
 · simpa using (kG s5 im s hs5 him hs4 h2).symm
 · exact absurd rfl hne
 · have h:=kG s5 im (im*s) hs5 him h1 h2
   have h2':im*(im*s)=im^2*s:=by ring
   simpa [h2'] using h
 · simpa [him3] using kO s5 (im*s) hs5 h1 h2
 · simpa [him2] using (kO s5 s hs5 hs4 h2).symm
 · have h:=(kG s5 im (im*s) hs5 him h1 h2).symm
   have h2':im*(im*s)=im^2*s:=by ring
   simpa [h2'] using h
 · exact absurd rfl hne
 · have h:=kG s5 im (im^2*s) hs5 him (h0 2) h2
   have h3':im*(im^2*s)=im^3*s:=by ring
   simpa [h3'] using h
 · have h:=kG s5 im (im^3*s) hs5 him (h0 3) h2
   have h4:im*(im^3*s)=s:=by
     calc im*(im^3*s)=im^4*s:=by ring
       _=s:=by rw [him4,one_mul]
   simpa [h4] using h
 · simpa [him3] using (kO s5 (im*s) hs5 h1 h2).symm
 · have h:=(kG s5 im (im^2*s) hs5 him (h0 2) h2).symm
   have h3':im*(im^2*s)=im^3*s:=by ring
   simpa [h3'] using h
 · exact absurd rfl hne
theorem qax {K:Type*} [Field K] (s5 im s:K) (hs5:s5^2=5) (him:im^2 = -1) (hs4:s^4=1-s5) (h2:(2:K)≠0) (j₁ j₂:Fin 4) (v:K) (h1:(Q (-s5) (im^j₁.val*s)).eval v=0) (h2v:(Q (-s5) (im^j₂.val*s)).eval v=0):j₁=j₂:=by
 by_contra hne
 obtain ⟨a,b,hab⟩:=qbN s5 im s hs5 him hs4 h2 hne;have hev:=congrArg (Polynomial.eval v) hab;simp only [eval_add,eval_mul,h1,h2v,mul_zero,add_zero,eval_one] at hev;exact zero_ne_one hev
theorem qaL {p : ℕ} (hp:p.Prime) {x y x' y' : ℤ} (h1:2*(p : ℤ)=x^2+5*y^2) (h2:2*(p : ℤ)=x'^2+5*y'^2):(x'=x\/x' = -x)/\(y'=y\/y' = -y):=by
 have h4:(0 : ℤ) < p:=Nat.cast_pos.mpr hp.pos;have h3:Prime (p : ℤ):=Nat.prime_iff_prime_int.mp hp
 have hprod:(x*y'+y*x')*(x*y'-y*x')=2*(p : ℤ)*(y'^2-y^2):=by
   linear_combination y'^2*(-h1)+y^2*h2
 have hdvd:(p : ℤ) ∣ (x*y'+y*x')*(x*y'-y*x') :=
   ⟨2*(y'^2-y^2),by linear_combination hprod⟩
 have h0:x*y'=y*x'\/x*y' = -(y*x'):=by
   rcases h3.dvd_or_dvd hdvd with ⟨k,hk⟩ | ⟨k,hk⟩
   · right
     have hbrah:(x*x'-5*y*y')^2+5*(x*y'+y*x')^2=4*(p : ℤ)^2:=by
       linear_combination -(x'^2+5*y'^2)*h1-2*(p : ℤ)*h2
     rw [hk] at hbrah
     have hle:5*((p : ℤ)*k)^2<=4*(p : ℤ)^2:=by
       nlinarith [sq_nonneg (x*x'-5*y*y')]
     have hk2:5*k^2<=4:=by
       have hp2:(0 : ℤ) < (p : ℤ)^2:=sq_pos_of_pos h4;nlinarith
     have hk0:k=0:=by nlinarith
     rw [hk0,mul_zero] at hk;linarith
   · left
     have hbrah:(x*x'+5*y*y')^2+5*(x*y'-y*x')^2=4*(p : ℤ)^2:=by
       linear_combination -(x'^2+5*y'^2)*h1-2*(p : ℤ)*h2
     rw [hk] at hbrah
     have hle:5*((p : ℤ)*k)^2<=4*(p : ℤ)^2:=by
       nlinarith [sq_nonneg (x*x'+5*y*y')]
     have hk2:5*k^2<=4:=by
       have hp2:(0 : ℤ) < (p : ℤ)^2:=sq_pos_of_pos h4;nlinarith
     have hk0:k=0:=by nlinarith
     rw [hk0,mul_zero] at hk;linarith
 have hxsq:x'^2=x^2:=by
   have hmul:2*(p : ℤ)*x^2=2*(p : ℤ)*x'^2:=by
     rcases h0 with h | h
     · linear_combination x^2*h2-x'^2*h1+5*(x*y'+y*x')*h
     · linear_combination x^2*h2-x'^2*h1+5*(x*y'-y*x')*h
   have h2p:(2*(p : ℤ))≠0:=by positivity
   exact (mul_left_cancel₀ h2p hmul).symm
 have hysq:y'^2=y^2:=by
   linarith
 exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hxsq,sq_eq_sq_iff_eq_or_eq_neg.mp hysq⟩
def qaA (u v : ℤ × ℤ) : ℤ × ℤ :=
 (u.1*v.1-5*u.2*v.2,u.1*v.2+u.2*v.1)
def th (u : ℤ × ℤ) : ℕ → ℤ × ℤ
 | 0=>(1,0)
 | n+1=>qaA (th u n) u
def uC {M:Type*} [AddCommGroup M] (ι : M →+ M) (u : ℤ × ℤ) (x:M):M :=
 u.1•x+u.2 • ι x
lemma qbA {M:Type*} [AddCommGroup M] (ι : M →+ M) (hι : ∀ x,ι (ι x)=(-5 : ℤ)•x) (u v : ℤ × ℤ) (x:M):uC ι (qaA u v) x=uC ι u (uC ι v x):=by
 simp only [uC,qaA,map_add,map_zsmul,hι,smul_add,smul_smul,sub_smul,add_smul]
 have h1:(u.1*v.1)•x-(5*u.2*v.2)•x =
   (u.1*v.1)•x+(u.2*(v.2 * -5))•x:=by
  rw [sub_eq_add_neg,← neg_smul];congr 2; ring
 rw [h1];abel
lemma qbz {M:Type*} [AddCommGroup M] (ι : M →+ M) (hι : ∀ x,ι (ι x)=(-5 : ℤ)•x) (u : ℤ × ℤ) (n : ℕ) (x:M):uC ι (th u n) x=(uC ι u)^[n] x:=by
 induction n generalizing x with
 | zero=>simp [th,uC]
 | succ k ih =>
     rw [th,qbA ι hι,ih,Function.iterate_succ_apply]
lemma qbm {M:Type*} [AddCommGroup M] (ι : M →+ M) {u v : ℤ × ℤ} {x:M} (h8:(8 : ℤ)•x=0) (h1:u.1 ≡ v.1 [ZMOD 8]) (h2:u.2 ≡ v.2 [ZMOD 8]):uC ι u x=uC ι v x:=by
 obtain ⟨k1,hk1⟩:=Int.modEq_iff_dvd.mp h1.symm;obtain ⟨k2,hk2⟩:=Int.modEq_iff_dvd.mp h2.symm
 have hu1:u.1=v.1+8*k1:=by linarith
 have hu2:u.2=v.2+8*k2:=by linarith
 have h8ι : (8 : ℤ) • ι x=0:=by rw [← map_zsmul,h8,map_zero]
 simp only [uC,hu1,hu2,add_zsmul];rw [mul_comm 8 k1,mul_zsmul,h8,smul_zero,add_zero,mul_comm 8 k2,mul_zsmul,h8ι,smul_zero,add_zero]
def jY (u v:ZMod 8 × ZMod 8):ZMod 8 × ZMod 8 :=
 (u.1*v.1-5*u.2*v.2,u.1*v.2+u.2*v.1)
def jG (u:ZMod 8 × ZMod 8) : ℕ → ZMod 8 × ZMod 8
 | 0=>(1,0)
 | n+1=>jY (jG u n) u
lemma jK (u v : ℤ × ℤ):(((qaA u v).1:ZMod 8),((qaA u v).2:ZMod 8))=jY ((u.1:ZMod 8),(u.2:ZMod 8)) ((v.1:ZMod 8),(v.2:ZMod 8)):=by
 simp [qaA,jY]
lemma jy (u : ℤ × ℤ) (n : ℕ):(((th u n).1:ZMod 8),((th u n).2:ZMod 8))=jG ((u.1:ZMod 8),(u.2:ZMod 8)) n:=by
 induction n with
 | zero=>simp [th,jG]
 | succ k ih =>
     simp only [th,jG,jK,ih]
lemma wc :
  ∀ u v:ZMod 8,∃ (sg:Bool) (e1 e2:Fin 4),let s:ZMod 8:=if sg then 1 else -1
   let prod:=jY (jG (0,1) e1.val) (jG (-2,1) e2.val)
   (3*(u+5*v+3)=s*prod.1) ∧
   (3*(v-u)=s*prod.2) ∧
   ((e2.val=0\/e2.val=3) ↔
    (2*v+1=u^2+u+5*v^2+5*v+1 ∨
     2*v+1 = -(u^2+u+5*v^2+5*v+1))):=by
 decide
lemma kU (a b : ℤ):a ≡ b [ZMOD 8]<->(a:ZMod 8)=(b:ZMod 8) :=
 (ZMod.intCast_eq_intCast_iff a b 8).symm
theorem qaw {p : ℕ} (hp:p % 20=3\/p % 20=7)
   {x y x' y' : ℤ}
   (hrep:2*(p : ℤ)=x^2+5*y^2)
   (hx:x'=x\/x' = -x) (hy:y'=y\/y' = -y) :
   let a:=(x'+5*y')/2;let b:=(y'-x')/2
   2*a=x'+5*y' ∧
   2*b=y'-x' ∧
   ∃ (sg : ℤ) (e1 e2:Fin 4),(sg=1\/sg = -1) ∧
     let prod:=qaA (th (0,1) e1.val) (th (-2,1) e2.val)
     (3*a ≡ sg*prod.1 [ZMOD 8]) ∧
     (3*b ≡ sg*prod.2 [ZMOD 8]) ∧
     ((e2.val=0\/e2.val=3) ↔
       (y ≡ ((p : ℤ)-1)/2 [ZMOD 8]\/y ≡ -(((p : ℤ)-1)/2) [ZMOD 8])):=by
 have hrep':2*(p : ℤ)=x'^2+5*y'^2:=by
   rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linear_combination hrep
 have hp4:(p : ℤ) % 4=3:=by omega
 have hodd_xy:x' % 2=1/\y' % 2=1:=by
   have hmod:(x'^2+5*y'^2) % 4=2:=by omega
   have hxq:x'=2*(x'/2)+x' % 2:=by omega
   have hyq:y'=2*(y'/2)+y' % 2:=by omega
   have hxr:x' % 2=0\/x' % 2=1:=by omega
   have hyr:y' % 2=0\/y' % 2=1:=by omega
   rcases hxr with h0 | h1 <;> rcases hyr with h2 | h3
   · exfalso
     have:(x'^2+5*y'^2) % 4=0:=by
       rw [hxq,hyq,h0,h2]; ring_nf; omega
     omega
   · exfalso
     have:(x'^2+5*y'^2) % 4=1:=by
       rw [hxq,hyq,h0,h3]; ring_nf; omega
     omega
   · exfalso
     have:(x'^2+5*y'^2) % 4=1:=by
       rw [hxq,hyq,h1,h2]; ring_nf; omega
     omega
   · exact ⟨h1,h3⟩
 set u : ℤ := x'/2;set v : ℤ := y'/2
 have hx':x'=2*u+1:=by omega
 have hy':y'=2*v+1:=by omega
 have ha_eq:(x'+5*y')/2=u+5*v+3:=by omega
 have hb_eq:(y'-x')/2=v-u:=by omega
 have h2a:2*((x'+5*y')/2)=x'+5*y':=by omega
 have h2b:2*((y'-x')/2)=y'-x':=by omega
 have hp_eq:(p : ℤ)=2*u^2+2*u+10*v^2+10*v+3:=by
   have h:2*(p : ℤ)=2*(2*u^2+2*u+10*v^2+10*v+3):=by
     rw [hrep',hx',hy']; ring
   linarith
 have hh_eq:((p : ℤ)-1)/2=u^2+u+5*v^2+5*v+1:=by
   rw [hp_eq]; omega
 obtain ⟨sgB,e1,e2,hc1,hc2,hiff⟩:=wc (u:ZMod 8) (v:ZMod 8)
 refine ⟨h2a,h2b,if sgB then 1 else -1,e1,e2,?_,?_,?_,?_⟩
 · cases sgB <;> simp
 · rw [ha_eq,kU];have hprod:=jK (th (0,1) e1.val) (th (-2,1) e2.val);rw [jy,jy] at hprod;have h1:=congrArg Prod.fst hprod;dsimp only at h1 hc1 ⊢;push_cast;rw [h1]
   simpa using hc1
 · rw [hb_eq,kU];have hprod:=jK (th (0,1) e1.val) (th (-2,1) e2.val);rw [jy,jy] at hprod;have h2:=congrArg Prod.snd hprod;dsimp only at h2 hc2 ⊢;push_cast;rw [h2]
   simpa using hc2
 · rw [hh_eq]
   have h4:(y ≡ u^2+u+5*v^2+5*v+1 [ZMOD 8] ∨
       y ≡ -(u^2+u+5*v^2+5*v+1) [ZMOD 8]) ↔
       (y' ≡ u^2+u+5*v^2+5*v+1 [ZMOD 8] ∨
        y' ≡ -(u^2+u+5*v^2+5*v+1) [ZMOD 8]):=by
     rcases hy with rfl | rfl
     · rfl
     · constructor <;> intro h <;> rcases h with h | h
       · right; exact h.neg
       · left; simpa using h.neg
       · right; simpa using h.neg
       · left; simpa using h.neg
   rw [h4,hy',kU,kU];push_cast;exact hiff
end QC
namespace MA
open Polynomial WeierstrassCurve
noncomputable section
structure CMData {K:Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
   {p : ℕ} [CharP K p] [Fact p.Prime]
   (s5 im:K)
   (hs5:s5^2=5) (him:im^2 = -1)
   (h2:(2:K)≠0) (h3:(3:K)≠0) (h5:(5:K)≠0)
   (hAp:(4*(1+im))^p=4*(1-im))
   (hBp:(2*im*(2-s5))^p = -2*im*(2+s5)) where
 phi2 :
   (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point →+
     (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point
 phi2Sig :
   (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point →+
     (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point
 eta :
   (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point →+
     (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point
 etaSig :
   (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point →+
     (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point
 etaHat :
   (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point →+
     (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point
 iota :
   (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point →+
     (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point
 iotaSig :
   (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point →+
     (RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point
 phi2_some_ne :
   ∀ (X Y:K)
     (h:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular X Y),X≠0 →
     ∃ h':(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular
         ((im/2)*(X+4*(1+im)+2*im*(2-s5)/X))
         (((-1+im)/4)*Y*(1-2*im*(2-s5)/X^2)),phi2 (.some X Y h) =
         .some ((im/2)*(X+4*(1+im)+2*im*(2-s5)/X))
           (((-1+im)/4)*Y*(1-2*im*(2-s5)/X^2)) h'
 phi2Sig_some_ne :
   ∀ (X Y:K)
     (h:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular X Y),X≠0 →
     ∃ h':(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular
         ((-im/2)*(X+4*(1-im)+(-2*im*(2+s5))/X))
         (((-1-im)/4)*Y*(1-(-2*im*(2+s5))/X^2)),phi2Sig (.some X Y h) =
         .some ((-im/2)*(X+4*(1-im)+(-2*im*(2+s5))/X))
           (((-1-im)/4)*Y*(1-(-2*im*(2+s5))/X^2)) h'
 eta_rat :
   RE.ub
     (4*(1+im)) (2*im*(2-s5)) (4*(1-im)) (-2*im*(2+s5)) eta
 etaHat_rat :
   RE.ub
     (4*(1-im)) (-2*im*(2+s5)) (4*(1+im)) (2*im*(2-s5)) etaHat
 iota_def:iota=phi2Sig.comp eta-AddMonoidHom.id _
 phi2Sig_comp_phi2:phi2Sig.comp phi2=(2 : ℤ)•AddMonoidHom.id _
 etaHat_comp_eta:etaHat.comp eta=(3 : ℤ)•AddMonoidHom.id _
 eta_comp_etaHat:eta.comp etaHat=(3 : ℤ)•AddMonoidHom.id _
 etaHat_comp_phi2:etaHat.comp phi2=AddMonoidHom.id _-iota
 iota_comp_iota:iota.comp iota=(-5 : ℤ)•AddMonoidHom.id _
 iotaSig_comp_iotaSig:iotaSig.comp iotaSig=(-5 : ℤ)•AddMonoidHom.id _
 phi2Sig_comp_iotaSig:phi2Sig.comp iotaSig=iota.comp phi2Sig
 eta_comp_iota:eta.comp iota=iotaSig.comp eta
 eta_comp_etaSig:eta.comp etaSig=(-2 : ℤ)•AddMonoidHom.id _+iotaSig
 eta_pt00 :
   ∀ (hB:(2*im*(2-s5):K)≠0) (hB':(-2*im*(2+s5):K)≠0),eta (RE.pt00 (4*(1+im)) (2*im*(2-s5)) hB) =
       RE.pt00 (4*(1-im)) (-2*im*(2+s5)) hB'
 frob_comp_iota :
   (RE.qa2 hAp hBp).comp iota =
     iotaSig.comp (RE.qa2 hAp hBp)
 eta_norm_eval :
   ∀ (u Y:K)
     (h:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular ((1+im)*u) Y),eta (.some ((1+im)*u) Y h)≠0 →
     (QC.etaDen s5 im).eval u≠0 ∧
     ∃ (Y':K)
       (h':(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular ((1-im)*((QC.etaNum s5 im).eval u/(QC.etaDen s5 im).eval u)) Y'),eta (.some ((1+im)*u) Y h) =
         .some ((1-im)*((QC.etaNum s5 im).eval u/(QC.etaDen s5 im).eval u)) Y' h'
 etaSig_norm_eval :
   ∀ (v Y:K)
     (h:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular ((1-im)*v) Y),etaSig (.some ((1-im)*v) Y h)≠0 →
     (QC.etaDen (-s5) (-im)).eval v≠0 ∧
     ∃ (Y':K)
       (h':(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular ((1+im)*((QC.etaNum (-s5) (-im)).eval v/(QC.etaDen (-s5) (-im)).eval v)) Y'),etaSig (.some ((1-im)*v) Y h) =
         .some ((1+im)*((QC.etaNum (-s5) (-im)).eval v/(QC.etaDen (-s5) (-im)).eval v)) Y' h'
 iotaSig_norm_eval :
   ∀ (v Y:K)
     (h:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular ((1-im)*v) Y),(8 : ℤ)•(Affine.Point.some ((1-im)*v) Y h)=0 →
     (∃ s':K,s'^4=1-s5/\(QC.Q (-s5) s').eval v=0) →
     (QC.iotaSigDen s5).eval v≠0 ∧
     ∃ (Y':K)
       (h':(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular ((1-im)*((QC.iotaSigNum s5).eval v/(QC.iotaSigDen s5).eval v)) Y'),iotaSig (.some ((1-im)*v) Y h) =
         .some ((1-im)*((QC.iotaSigNum s5).eval v/(QC.iotaSigDen s5).eval v)) Y' h'
section BasicFieldHelpers
variable {K:Type*} [Field K] {s5 im:K}
lemma vD (him:im^2 = -1):im≠0:=by
 intro h0;rw [h0,zero_pow two_ne_zero] at him;exact one_ne_zero (neg_eq_zero.mp him.symm)
lemma wZ (him:im^2 = -1) (h2:(2:K)≠0):(1+im:K)≠0:=by
 intro h0
 have h1:(1+im)*(1-im)=2:=by linear_combination -him
 rw [h0,zero_mul] at h1;exact h2 h1.symm
lemma wY (him:im^2 = -1) (h2:(2:K)≠0):(1-im:K)≠0:=by
 intro h0
 have h1:(1+im)*(1-im)=2:=by linear_combination -him
 rw [h0,mul_zero] at h1;exact h2 h1.symm
lemma vG (hs5:s5^2=5):(2-s5:K)≠0:=by
 intro h0
 have h1:(2-s5)*(2+s5) = -1:=by linear_combination -hs5
 rw [h0,zero_mul] at h1;exact one_ne_zero (neg_eq_zero.mp h1.symm)
lemma vH (hs5:s5^2=5):(2+s5:K)≠0:=by
 intro h0
 have h1:(2-s5)*(2+s5) = -1:=by linear_combination -hs5
 rw [h0,mul_zero] at h1;exact one_ne_zero (neg_eq_zero.mp h1.symm)
lemma wS (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):(2*im*(2-s5):K)≠0 :=
 mul_ne_zero (mul_ne_zero h2 (vD him)) (vG hs5)
lemma wR (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):((4*(1+im))^2-4*(2*im*(2-s5)):K)≠0:=by
 have heq:((4*(1+im))^2-4*(2*im*(2-s5)):K)=8*im*(2+s5):=by
  linear_combination 16*him
 rw [heq]
 have h8:(8:K)≠0:=by
  have:(8:K)=2^3:=by norm_num
  rw [this]; exact pow_ne_zero 3 h2
 exact mul_ne_zero (mul_ne_zero h8 (vD him)) (vH hs5)
lemma wV (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):(-2*im*(2+s5):K)≠0 :=
 mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) (vD him)) (vH hs5)
lemma wU (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0):((4*(1-im))^2-4*(-2*im*(2+s5)):K)≠0:=by
 have heq:((4*(1-im))^2-4*(-2*im*(2+s5)):K) = -8*im*(2-s5):=by
  linear_combination 16*him
 rw [heq]
 have h8:(-8:K)≠0:=by
  have:(-8:K) = -(2^3):=by norm_num
  rw [this]; exact neg_ne_zero.mpr (pow_ne_zero 3 h2)
 exact mul_ne_zero (mul_ne_zero h8 (vD him)) (vG hs5)
lemma vB (him:im^2 = -1) (h2:(2:K)≠0):((-1+im)/4:K)≠0:=by
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 have hnum:(-1+im:K)≠0:=by
  intro h0
  have h1:(-1+im)*(-1-im)=2:=by linear_combination -him
  rw [h0,zero_mul] at h1;exact h2 h1.symm
 exact div_ne_zero hnum h4
lemma vA (him:im^2 = -1) (h2:(2:K)≠0):((-1-im)/4:K)≠0:=by
 have h4:(4:K)≠0:=by
  have:(4:K)=2^2:=by norm_num
  rw [this]; exact pow_ne_zero 2 h2
 have hnum:(-1-im:K)≠0:=by
  intro h0
  have h1:(-1-im)*(-1+im)=2:=by linear_combination -him
  rw [h0,zero_mul] at h1;exact h2 h1.symm
 exact div_ne_zero hnum h4
lemma vO (him:im^2 = -1) (h2:(2:K)≠0) {u:K} (hu:u≠0):(im/2)*((1+im)*u+4*(1+im)+2*im*(2-s5)/((1+im)*u))=(1-im)*(-(u^2+4*u+(2-s5))/(2*u)):=by
 have h1p:=wZ him h2
 have him3:im^3 = -im:=by linear_combination im*him
 field_simp [h2,h1p,hu];ring_nf;rw [him3,him];ring
lemma vR (him:im^2 = -1) (h2:(2:K)≠0) {v:K} (hv:v≠0):(-im/2)*((1-im)*v+4*(1-im)+(-2*im*(2+s5))/((1-im)*v))=(1+im)*(-(v^2+4*v+(2+s5))/(2*v)):=by
 have h1m:=wY him h2
 have him3:im^3 = -im:=by linear_combination im*him
 field_simp [h2,h1m,hv];ring_nf;rw [him3,him];ring
end BasicFieldHelpers
section CMDataDerived
variable {K:Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
variable {p : ℕ} [CharP K p] [Fact p.Prime]
variable {s5 im:K}
variable {hs5:s5^2=5} {him:im^2 = -1}
variable {h2:(2:K)≠0} {h3:(3:K)≠0} {h5:(5:K)≠0}
variable {hAp:(4*(1+im))^p=4*(1-im)}
variable {hBp:(2*im*(2-s5))^p = -2*im*(2+s5)}
lemma wX (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp):RE.ux (4*(1+im)) (2*im*(2-s5)) (4*(1-im)) (-2*im*(2+s5)) D.phi2 :=
 ⟨im/2,(-1+im)/4,div_ne_zero (vD him) h2,vB him h2,D.phi2_some_ne⟩
lemma wT (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp):RE.ux (4*(1-im)) (-2*im*(2+s5)) (4*(1+im)) (2*im*(2-s5)) D.phi2Sig :=
 ⟨-im/2,(-1-im)/4,div_ne_zero (neg_ne_zero.mpr (vD him)) h2,vA him h2,D.phi2Sig_some_ne⟩
lemma vE (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp):RE.ta (4*(1+im)) (2*im*(2-s5)) D.iota:=by
 have hB:=wS hs5 him h2;have hD:=wR hs5 him h2;have hB':=wV hs5 him h2;have hD':=wU hs5 him h2;rw [D.iota_def];exact RE.uD h2 hB hD hB hD
  (RE.tp h2 hB hD hB' hD' hB hD (RE.uB (wT D)) D.eta_rat)
  (RE.qa7 _ _)
lemma vJ (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp):RE.deg D.iota=5:=by
 let idE:=AddMonoidHom.id
  (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point
 have hB:=wS hs5 him h2;have hD:=wR hs5 him h2;have h0:=vE D;have hcomp:=RE.qaZ h2 hB hD hB hD hB hD h0 h0;have h1:=RE.qbg h2 hB hD hB hD (-5)
  (RE.qa7 (4*(1+im)) (2*im*(2-s5)))
 change (RE.deg ((-5 : ℤ)•idE) : ℤ)=(-5 : ℤ)^2*(RE.deg idE : ℤ)
  at h1
 have h4:RE.deg ((-5 : ℤ)•idE) =
   RE.deg D.iota*RE.deg D.iota:=by
  rw [← D.iota_comp_iota]; exact hcomp
 rw [RE.qca h2 hB hD] at h1
 have hneg5':(RE.deg ((-5 : ℤ)•idE) : ℤ)=25:=by
  push_cast at h1; linarith
 have hsq:(RE.deg D.iota : ℤ)^2=25:=by
  have hcompZ:(RE.deg ((-5 : ℤ)•idE) : ℤ) =
    (RE.deg D.iota : ℤ)^2:=by
   rw [h4,sq]; push_cast; rfl
  linarith
 have hnn:(0 : ℤ)<=(RE.deg D.iota : ℤ):=Nat.cast_nonneg _
 have h5z:(RE.deg D.iota : ℤ)=5:=by nlinarith
 exact Int.ofNat.inj h5z
lemma vL (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp):RE.deg (AddMonoidHom.id _+D.iota)=6:=by
 let idE:=AddMonoidHom.id
  (RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point
 have hB:=wS hs5 him h2;have hD:=wR hs5 him h2;have hB':=wV hs5 him h2;have hD':=wU hs5 him h2
 have h4:RE.ta (4*(1+im)) (2*im*(2-s5)) idE :=
  RE.qa7 (4*(1+im)) (2*im*(2-s5))
 have ha:=vE D;have hd:=wX D;have h0:=wT D
 have hc:idE+D.iota=D.phi2Sig.comp D.eta:=by
  change AddMonoidHom.id _+D.iota=_;rw [D.iota_def]; abel
 have hf:idE-D.iota=D.etaHat.comp D.phi2 :=
  D.etaHat_comp_phi2.symm
 have hpar:=RE.tc h2 hB hD hB hD h4 ha;rw [RE.qca h2 hB hD,vJ D,hc,hf] at hpar;have h6:=RE.qaZ h2 hB hD hB' hD' hB hD
  (RE.uB h0) D.eta_rat
 have hb:=RE.qaZ h2 hB hD hB' hD' hB hD
  D.etaHat_rat (RE.uB hd)
 rw [RE.tz h2 hB' hD' h0] at h6;rw [RE.tz h2 hB hD hd] at hb
 have hsum:RE.deg D.eta+RE.deg D.etaHat=6:=by omega
 have h8:=RE.qaZ h2 hB hD hB' hD' hB hD D.etaHat_rat D.eta_rat
 have hprod_eq:RE.deg ((3 : ℤ)•idE) =
   RE.deg D.etaHat*RE.deg D.eta:=by
  rw [← D.etaHat_comp_eta]; exact h8
 have he:=RE.qbg h2 hB hD hB hD 3 h4;rw [RE.qca h2 hB hD] at he
 have hprod:RE.deg D.etaHat*RE.deg D.eta=9:=by
  have h9:(RE.deg ((3 : ℤ)•idE) : ℤ)=9:=by
   push_cast at he ⊢; linarith
  have h9n:RE.deg ((3 : ℤ)•idE)=9:=Int.ofNat.inj h9;omega
 have heta3:RE.deg D.eta=3:=by
  have h1:(RE.deg D.eta : ℤ)+(RE.deg D.etaHat : ℤ)=6:=by
   exact_mod_cast hsum
  have h2':(RE.deg D.etaHat : ℤ)*(RE.deg D.eta : ℤ)=9:=by
   exact_mod_cast hprod
  have hsq:((RE.deg D.eta : ℤ)-3)^2=0:=by nlinarith
  have heq:(RE.deg D.eta : ℤ)=3:=by nlinarith
  exact Int.ofNat.inj heq
 change RE.deg (idE+D.iota)=6;rw [hc,h6,heta3]
lemma vQ (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp):D.phi2.comp D.phi2Sig=(2 : ℤ)•AddMonoidHom.id _:=by
 have hB:=wS hs5 him h2;have hD:=wR hs5 him h2
 ext Q
 obtain ⟨P,rfl⟩:=RE.uJ h2 hB hD (wX D) Q;have h1:=congr_arg (fun F:_ →+ _=>F P) D.phi2Sig_comp_phi2;change D.phi2 (D.phi2Sig (D.phi2 P))=(2 : ℤ)•D.phi2 P;change D.phi2Sig (D.phi2 P)=(2 : ℤ)•P at h1;rw [h1,map_zsmul]
lemma vN (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp) : ∀ (x:K),x^2+4*(1+im)*x+2*im*(2-s5)=0 → ∀ (h1:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular x 0) (h2N:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular (-(4*(1+im))-x) 0),D.iota (.some x 0 h1) = .some (-(4*(1+im))-x) 0 h2N:=by
 have hB:=wS hs5 him h2;have hD:=wR hs5 him h2;have hB':=wV hs5 him h2;have hD':=wU hs5 him h2;intro x hquad h1 h2N
 have hx0:x≠0:=by
   intro h0; rw [h0] at hquad
   exact hB (by linear_combination hquad)
 let P:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point :=
   .some x 0 h1
 let P0:=RE.pt00 (4*(1+im)) (2*im*(2-s5)) hB;let Q0:=RE.pt00 (4*(1-im)) (-2*im*(2+s5)) hB'
 have h2P:(2 : ℤ)•P=0:=by
   rw [two_zsmul]
   exact Affine.Point.add_self_of_Y_eq (by simp [RE.curveAB])
 have h2P0:(2 : ℤ)•P0=0:=RE.qbp _ _ hB
 have h3P:(3 : ℤ)•P=P:=by
   rw [show (3 : ℤ)=2+1 from rfl,add_zsmul,h2P,zero_add,one_zsmul]
 have h3P0:(3 : ℤ)•P0=P0:=by
   rw [show (3 : ℤ)=2+1 from rfl,add_zsmul,h2P0,zero_add,one_zsmul]
 have he:P≠0:=Affine.Point.some_ne_zero h1
 have hc:P≠P0:=by
   intro heq;exact hx0 (Affine.Point.some.inj heq).1
 have hb:(2 : ℤ)•D.eta P=0:=by
   rw [← map_zsmul,h2P,map_zero]
 have ha:D.eta P≠0:=by
   intro h0;have h3:=congr_arg (fun F:_ →+ _=>F P) D.etaHat_comp_eta;change D.etaHat (D.eta P)=(3 : ℤ)•P at h3;rw [h0,map_zero,h3P] at h3;exact he h3.symm
 have h9:D.eta P≠Q0:=by
   intro hq;have h3a:=congr_arg (fun F:_ →+ _=>F P) D.etaHat_comp_eta;have h3b:=congr_arg (fun F:_ →+ _=>F P0) D.etaHat_comp_eta;change D.etaHat (D.eta P)=(3 : ℤ)•P at h3a;change D.etaHat (D.eta P0)=(3 : ℤ)•P0 at h3b;rw [D.eta_pt00 hB hB',h3P0] at h3b;rw [hq,h3P,h3b] at h3a;exact hc h3a.symm
 have h4:D.phi2Sig (D.eta P)≠0:=by
   intro h0
   rcases (RE.tw h2 hB' hD' (wT D)
     (D.eta P)).mp h0 with h | h
   · exact ha h
   · exact h9 h
 have h8:D.phi2 (D.phi2Sig (D.eta P))=0:=by
   have h:=congr_arg (fun F:_ →+ _=>F (D.eta P)) (vQ D);change D.phi2 (D.phi2Sig (D.eta P))=(2 : ℤ)•D.eta P at h;rw [h,hb]
 have h6:D.phi2Sig (D.eta P)=P0:=by
   rcases (RE.tw h2 hB hD (wX D)
     (D.phi2Sig (D.eta P))).mp h8 with h | h
   · exact (h4 h).elim
   · exact h
 have hd:D.iota P=P+P0:=by
   have h:=congr_arg (fun F:_ →+ _=>F P) D.iota_def;change D.iota P=D.phi2Sig (D.eta P)-P at h;rw [h,h6]
   have hP2:P+P=0:=by simpa [two_zsmul] using h2P
   calc P0-P=P0-P+(P+P):=by rw [hP2,add_zero]
     _=P+P0:=by abel
 rw [hd]
 change Affine.Point.some x 0 h1 +
     .some 0 0 (RE.uA hB)=_
 rw [Affine.Point.add_of_X_ne hx0];congr 1
 · rw [Affine.addX,Affine.slope_of_X_ne hx0];simp [RE.curveAB]
 · rw [Affine.addY,RE.curveAB_negY,Affine.negAddY,Affine.slope_of_X_ne hx0];simp
lemma vT {M:Type*} [AddCommGroup M] (x:M):(4 : ℤ)•x=(2 : ℤ)•((2 : ℤ)•x):=by
 rw [← mul_zsmul]; rfl
lemma vS {M:Type*} [AddCommGroup M] (x:M):(8 : ℤ)•x=(2 : ℤ)•((4 : ℤ)•x):=by
 rw [← mul_zsmul]; rfl
lemma vF (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp) {w u0 Y0:K} (hw4:w^4=1+s5) (hu0:(QC.Q s5 w).eval u0=0) (hP:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular ((1+im)*u0) Y0):(8 : ℤ)•(Affine.Point.some ((1+im)*u0) Y0 hP)=0:=by
 have h1p:=wZ him h2;have h1m:=wY him h2;have h8:=QC.qaY s5 im w u0 hs5 him hw4 h2 hu0;dsimp only at h8;obtain ⟨hu0_ne,hv1_ne,hu2_ne,hv3_ne,hv3_sq⟩:=h8
 generalize hv1_def : -(u0^2+4*u0+(2-s5))/(2*u0)=v1 at hv1_ne hu2_ne hv3_ne hv3_sq
 generalize hu2_def : -(v1^2+4*v1+(2+s5))/(2*v1)=u2 at hu2_ne hv3_ne hv3_sq
 generalize hv3_def : -(u2^2+4*u2+(2-s5))/(2*u2)=v3 at hv3_ne hv3_sq
 let P:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point :=
   .some ((1+im)*u0) Y0 hP
 have hc : ∃ (Y1:K)
     (h1:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular ((1-im)*v1) Y1),D.phi2 P = .some ((1-im)*v1) Y1 h1:=by
   obtain ⟨hQ1,hQ1_eq⟩:=D.phi2_some_ne ((1+im)*u0) Y0 hP (mul_ne_zero h1p hu0_ne);have hX1:=(vO (s5:=s5) him h2 hu0_ne).trans (congr_arg ((1-im) * ·) hv1_def);exact ⟨_,RE.uc hQ1 hQ1_eq hX1 rfl⟩
 obtain ⟨Y1,h1,hQ1_eq⟩:=hc
 have he : ∃ (Y2:K)
     (h2N:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular ((1+im)*u2) Y2),D.phi2Sig (.some ((1-im)*v1) Y1 h1) = .some ((1+im)*u2) Y2 h2N:=by
   obtain ⟨hP2,hP2_eq⟩:=D.phi2Sig_some_ne ((1-im)*v1) Y1 h1 (mul_ne_zero h1m hv1_ne);have hX2:=(vR (s5:=s5) him h2 hv1_ne).trans (congr_arg ((1+im) * ·) hu2_def);exact ⟨_,RE.uc hP2 hP2_eq hX2 rfl⟩
 obtain ⟨Y2,h2N,hP2_eq⟩:=he
 have h4:(2 : ℤ)•P = .some ((1+im)*u2) Y2 h2N:=by
   have h2eq:=congr_arg (fun F:_ →+ _=>F P) D.phi2Sig_comp_phi2;change D.phi2Sig (D.phi2 P)=(2 : ℤ)•P at h2eq;rw [← h2eq,hQ1_eq,hP2_eq]
 have hb : ∃ (Y3:K)
     (h3N:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Nonsingular ((1-im)*v3) Y3),D.phi2 (.some ((1+im)*u2) Y2 h2N) = .some ((1-im)*v3) Y3 h3N:=by
   obtain ⟨hQ3,hQ3_eq⟩:=D.phi2_some_ne ((1+im)*u2) Y2 h2N (mul_ne_zero h1p hu2_ne);have hX3:=(vO (s5:=s5) him h2 hu2_ne).trans (congr_arg ((1-im) * ·) hv3_def);exact ⟨_,RE.uc hQ3 hQ3_eq hX3 rfl⟩
 obtain ⟨Y3,h3N,hQ3_eq⟩:=hb;have h9:(1-im)*v3≠0:=mul_ne_zero h1m hv3_ne
 have hd : ∃ (X4:K)
     (h4N:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Nonsingular X4 0),D.phi2Sig (.some ((1-im)*v3) Y3 h3N) = .some X4 0 h4N:=by
   obtain ⟨hP4,hP4_eq⟩:=D.phi2Sig_some_ne ((1-im)*v3) Y3 h3N h9
   have ha:((1-im)*v3)^2 = -2*im*(2+s5):=by
     calc ((1-im)*v3)^2=(1-2*im+im^2)*v3^2:=by ring
       _=(-2*im)*(2+s5):=by rw [him,hv3_sq]; ring
       _ = -2*im*(2+s5):=by ring
   have h6 :
       ((-1-im)/4)*Y3*(1-(-2*im*(2+s5))/((1-im)*v3)^2)=0:=by
     rw [← ha,div_self (pow_ne_zero 2 h9),sub_self,mul_zero]
   exact ⟨_,RE.uc hP4 hP4_eq rfl h6⟩
 obtain ⟨X4,h4N,hP4_eq⟩:=hd
 have h0:(4 : ℤ)•P = .some X4 0 h4N:=by
   rw [vT P,h4];have h2eq:=congr_arg (fun F:_ →+ _=>F (.some ((1+im)*u2) Y2 h2N)) D.phi2Sig_comp_phi2
   change D.phi2Sig (D.phi2 (.some ((1+im)*u2) Y2 h2N)) =
       (2 : ℤ)•(Affine.Point.some ((1+im)*u2) Y2 h2N) at h2eq
   rw [← h2eq,hQ3_eq,hP4_eq]
 rw [vS P,h0,two_zsmul]
 exact Affine.Point.add_self_of_Y_eq (by simp [RE.curveAB])
lemma wW (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp) {P:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point} (h8:(8 : ℤ)•P=0) (hP:P≠0):D.eta P≠0:=by
 intro h0
 have h3P:(3 : ℤ)•P=0:=by
   have h:=congr_arg (fun F:_ →+ _=>F P) D.etaHat_comp_eta;change D.etaHat (D.eta P)=(3 : ℤ)•P at h;rw [← h,h0,map_zero]
 have h9P:(9 : ℤ)•P=0:=by
   rw [show (9 : ℤ)=3*3 from rfl,mul_zsmul,h3P,smul_zero]
 apply hP
 calc P=(1 : ℤ)•P:=(one_zsmul P).symm
   _=(9-8 : ℤ)•P:=by norm_num
   _=(9 : ℤ)•P-(8 : ℤ)•P:=sub_zsmul P 9 8
   _=0:=by rw [h9P,h8,sub_self]
lemma vC (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp) {Q:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point} (h8:(8 : ℤ)•Q=0) (hQ:Q≠0):D.etaSig Q≠0:=by
 intro h0;have h4:=congr_arg (fun F:_ →+ _=>F Q) D.eta_comp_etaSig;change D.eta (D.etaSig Q)=(-2 : ℤ)•Q+D.iotaSig Q at h4;rw [h0,map_zero] at h4
 have h1:D.iotaSig Q=(2 : ℤ)•Q:=by
   have hsum:(-2 : ℤ)•Q+D.iotaSig Q=0:=h4.symm;rw [neg_zsmul] at hsum
   calc D.iotaSig Q=(2 : ℤ)•Q+(-((2 : ℤ)•Q)+D.iotaSig Q):=by abel
     _=(2 : ℤ)•Q:=by rw [hsum,add_zero]
 have hsq:=congr_arg (fun F:_ →+ _=>F Q) D.iotaSig_comp_iotaSig;change D.iotaSig (D.iotaSig Q)=(-5 : ℤ)•Q at hsq;rw [h1,map_zsmul,h1,← mul_zsmul] at hsq
 have h9Q:(9 : ℤ)•Q=0:=by
   calc (9 : ℤ)•Q=(4-(-5) : ℤ)•Q:=by norm_num
     _=(4 : ℤ)•Q-(-5 : ℤ)•Q:=sub_zsmul Q 4 (-5)
     _=(2*2 : ℤ)•Q-(-5 : ℤ)•Q:=by norm_num
     _=0:=by rw [hsq,sub_self]
 apply hQ
 calc Q=(1 : ℤ)•Q:=(one_zsmul Q).symm
   _=(9-8 : ℤ)•Q:=by norm_num
   _=(9 : ℤ)•Q-(8 : ℤ)•Q:=sub_zsmul Q 9 8
   _=0:=by rw [h9Q,h8,sub_self]
end CMDataDerived
section QuarticTracking
lemma vU {K:Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime] {s5 w s5' w' u0:K} (hs5p:s5^p=s5') (hwp:w^p=w') (hQ:(QC.Q s5 w).eval u0=0):(QC.Q s5' w').eval (u0^p)=0:=by
 let f:K →+* K:=frobenius K p
 have hf_s5:f s5=s5':=by simpa [f,frobenius_def] using hs5p
 have hf_w:f w=w':=by simpa [f,frobenius_def] using hwp
 have hf_u0:f u0=u0^p:=frobenius_def p u0;simp only [QC.Q,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] at hQ ⊢;have hev:=congr_arg f hQ;rw [map_zero] at hev;simp only [QC.qS1,QC.qS2,QC.qS3,QC.qS4,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,hf_s5,hf_w,hf_u0] at hev ⊢;exact hev
lemma vK {K:Type*} [Field K] [DecidableEq K] [IsAlgClosed K] {p : ℕ} [CharP K p] [Fact p.Prime] {s5 im w s:K} {hs5:s5^2=5} {him:im^2 = -1} {h2:(2:K)≠0} {h3:(3:K)≠0} {h5:(5:K)≠0} {hAp:(4*(1+im))^p=4*(1-im)} {hBp:(2*im*(2-s5))^p = -2*im*(2+s5)} (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp) (hw4:w^4=1+s5) (hws:w*s=1+im) (hs4:s^4=1-s5) {R0:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point} (h8R0:(8 : ℤ)•R0=0) (hR0 : ∃ (v0 Y0:K) (h0:_),R0 = .some ((1-im)*v0) Y0 h0/\(QC.Q (-s5) s).eval v0=0) (m : ℕ):(8 : ℤ)•((fun R=>D.eta (D.etaSig R))^[m] R0)=0 ∧ ∃ (v Y:K) (h:_),(fun R=>D.eta (D.etaSig R))^[m] R0 = .some ((1-im)*v) Y h/\(QC.Q (-s5) (im^m*s)).eval v=0:=by
 induction m with
 | zero =>
   refine ⟨h8R0,?_⟩
   rcases hR0 with ⟨v0,Y0,h0,hEq,hQv0⟩
   exact ⟨v0,Y0,h0,hEq,by simpa using hQv0⟩
 | succ k ih =>
   rcases ih with ⟨h8k,vk,Yk,hk,hRk,hQvk⟩;rw [Function.iterate_succ_apply']
   have ha:(8 : ℤ)•D.eta (D.etaSig ((fun R=>D.eta (D.etaSig R))^[k] R0))=0:=by
     rw [← map_zsmul,← map_zsmul,h8k,map_zero,map_zero]
   refine ⟨ha,?_⟩
   have h9:(fun R=>D.eta (D.etaSig R))^[k] R0≠0:=by
     rw [hRk]; exact Affine.Point.some_ne_zero hk
   have h4:D.etaSig ((fun R=>D.eta (D.etaSig R))^[k] R0)≠0 :=
     vC D h8k h9
   rw [hRk] at h4 ⊢;obtain ⟨hden1,Y1,h1,hEq1⟩:=D.etaSig_norm_eval vk Yk hk h4
   have hb:(8 : ℤ)•D.etaSig (.some ((1-im)*vk) Yk hk)=0:=by
     rw [← map_zsmul,← hRk,h8k,map_zero]
   have h8:D.etaSig (.some ((1-im)*vk) Yk hk)≠0:=h4
   have h6:D.eta (D.etaSig (.some ((1-im)*vk) Yk hk))≠0 :=
     wW D hb h8
   rw [hEq1] at h6 ⊢;obtain ⟨hden2,Y2,h2N,hEq2⟩:=D.eta_norm_eval _ Y1 h1 h6;have hQv2:=QC.qc4 s5 im w s hs5 him hw4 hws hs4 h2 k vk
     hden1 hden2 hQvk
   exact ⟨_,Y2,h2N,hEq2,hQv2⟩
lemma vP {K:Type*} [Field K] [DecidableEq K] [IsAlgClosed K] {p : ℕ} [CharP K p] [Fact p.Prime] {s5 im s':K} {hs5:s5^2=5} {him:im^2 = -1} {h2:(2:K)≠0} {h3:(3:K)≠0} {h5:(5:K)≠0} {hAp:(4*(1+im))^p=4*(1-im)} {hBp:(2*im*(2-s5))^p = -2*im*(2+s5)} (D:CMData s5 im hs5 him h2 h3 h5 hAp hBp) (hs'4:s'^4=1-s5) {T0:(RE.curveAB K (4*(1-im)) (-2*im*(2+s5))).toAffine.Point} (h8T0:(8 : ℤ)•T0=0) (hT0 : ∃ (v0 Y0:K) (h0:_),T0 = .some ((1-im)*v0) Y0 h0/\(QC.Q (-s5) s').eval v0=0) (n : ℕ):(8 : ℤ)•(D.iotaSig^[n] T0)=0 ∧ ∃ (v Y:K) (h:_),D.iotaSig^[n] T0 = .some ((1-im)*v) Y h/\(QC.Q (-s5) s').eval v=0:=by
 induction n with
 | zero=>exact ⟨h8T0,hT0⟩
 | succ k ih =>
   rcases ih with ⟨h8k,vk,Yk,hk,hTk,hQvk⟩;rw [Function.iterate_succ_apply']
   have h1:(8 : ℤ)•D.iotaSig (D.iotaSig^[k] T0)=0:=by
     rw [← map_zsmul,h8k,map_zero]
   refine ⟨h1,?_⟩
   rw [hTk] at h8k ⊢;obtain ⟨hden,Y',h',hEq'⟩:=D.iotaSig_norm_eval vk Yk hk h8k ⟨s',hs'4,hQvk⟩;have hQv':=QC.qc6 s5 s' hs5 hs'4 vk hden hQvk;exact ⟨_,Y',h',hEq',hQv'⟩
end QuarticTracking
lemma vI {p : ℕ} [Fact p.Prime] (hp20:p % 20=3\/p % 20=7) {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2) : ∃ j:Fin 4,E0.uG p x y^((p+1)/4)=(E0.Fp2.I (p:=p))^j.val*(1+E0.Fp2.I):=by
 rcases E0.qbI hp20 hxy with h | h | h | h
 · refine ⟨0,?_⟩
   rw [h]; apply E0.Fp2.ext <;> simp
 · refine ⟨3,?_⟩
   rw [h,show (3:Fin 4).val=3 from rfl,E0.Fp2.I_pow_three];apply E0.Fp2.ext <;> simp
 · refine ⟨1,?_⟩
   rw [h]; apply E0.Fp2.ext <;> simp
 · refine ⟨2,?_⟩
   rw [h,show (2:Fin 4).val=2 from rfl,E0.Fp2.I_sq];apply E0.Fp2.ext <;> simp
lemma vM (p : ℕ) (j:Fin 4):((E0.Fp2.I (p:=p))^j.val*(1+E0.Fp2.I)).re =
     if (j.val=0\/j.val=3) then (1:ZMod p) else (-1:ZMod p):=by
 fin_cases j
 · simp
 · simp
 · simp [E0.Fp2.I_sq]
 · simp [E0.Fp2.I_pow_three]
theorem qbj {p : ℕ} [Fact p.Prime]
   (hp3:3 < p) (hp20:p % 20=3\/p % 20=7)
   {x y : ℤ} (hxy:2*(p : ℤ)=x^2+5*y^2)
   (hCM :
     letI:Fact (p % 4=3):=⟨E0.uN hp20⟩
     letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
     let K:=AlgebraicClosure (E0.Fp2 p)
     letI:DecidableEq K:=Classical.decEq K
     letI:CharP K p :=
       (Algebra.charP_iff (E0.Fp2 p) K p).mp inferInstance
     let φ : E0.Fp2 p →+* K:=algebraMap (E0.Fp2 p) K;let s5:K := φ (E0.s5 p x y);let im:K := φ (E0.Fp2.I (p:=p))
     ∀ (hs5:s5^2=5) (him:im^2 = -1)
       (h2:(2:K)≠0) (h3:(3:K)≠0) (h5:(5:K)≠0)
       (hAp:(4*(1+im))^p=4*(1-im))
       (hBp:(2*im*(2-s5))^p = -2*im*(2+s5)),CMData s5 im hs5 him h2 h3 h5 hAp hBp) :
   (E0.uG p x y^((p+1)/4)).re =
     E0.tu p y:=by
 have hp:p.Prime:=Fact.out;have hp4:p % 4=3:=E0.uN hp20;have hp2:p≠2:=E0.qcB hp20
 have hA:p % 2=1:=by omega
 let:Fact (p % 4=3):=⟨hp4⟩;let:NeZero p:=⟨hp.ne_zero⟩;let K:=AlgebraicClosure (E0.Fp2 p);let:DecidableEq K:=Classical.decEq K
 let:CharP K p :=
   (Algebra.charP_iff (E0.Fp2 p) K p).mp inferInstance
 let φ : E0.Fp2 p →+* K:=algebraMap (E0.Fp2 p) K;let s5:K := φ (E0.s5 p x y);let im:K := φ (E0.Fp2.I (p:=p))
 have hs5:s5^2=5:=by
   have h:=congr_arg φ (E0.s5_sq hp20 hxy)
   simpa [s5,map_pow,map_ofNat] using h
 have him:im^2 = -1:=by
   have h:=congr_arg φ (E0.Fp2.I_sq (p:=p))
   simpa [im,map_pow,map_neg,map_one] using h
 have hy:s5^p = -s5:=by
   have h:=congr_arg φ (E0.qcy hp20 x y)
   simpa [s5,map_pow,map_neg] using h
 have hr:im^p = -im:=by
   have h:=congr_arg φ (E0.Fp2.I_pow_p hp4)
   simpa [im,map_pow,map_neg] using h
 have ha : ∀ (n : ℕ),(n:ZMod p)≠0->(n:K)≠0:=by
   intro n hn h0
   have hfp2:(n:E0.Fp2 p)=0 :=
     φ.injective (by simpa [map_natCast] using h0)
   have hre:=congr_arg E0.Fp2.re hfp2
   exact hn (by simpa using hre)
 have h2:(2:K)≠0:=by
   simpa using ha 2 (by simpa using E0.tW hp20)
 have h3:(3:K)≠0:=by
   simpa using ha 3 (by simpa using E0.qbr hp3)
 have h5:(5:K)≠0:=by
   simpa using ha 5 (by simpa using E0.qby hp20)
 have hAp:(4*(1+im))^p=4*(1-im):=by
   calc (4*(1+im))^p=frobenius K p (4*(1+im)):=(frobenius_def p _).symm
     _=4*(1+im^p):=by rw [map_mul,map_add,map_ofNat,map_one,frobenius_def]
     _=4*(1-im):=by rw [hr]; ring
 have hBp:(2*im*(2-s5))^p = -2*im*(2+s5):=by
   calc (2*im*(2-s5))^p=frobenius K p (2*im*(2-s5)):=(frobenius_def p _).symm
     _=2*im^p*(2-s5^p):=by
         rw [map_mul,map_mul,map_sub,map_ofNat,frobenius_def,frobenius_def]
     _ = -2*im*(2+s5):=by rw [hr,hy]; ring
 have h1p:=wZ him h2;have h1m:=wY him h2;have hB:=wS hs5 him h2;have hD:=wR hs5 him h2;have hB':=wV hs5 him h2;have hD':=wU hs5 him h2;let D:CMData s5 im hs5 him h2 h3 h5 hAp hBp:=hCM hs5 him h2 h3 h5 hAp hBp;obtain ⟨j,hj_fp2⟩:=vI hp20 hxy
 have hj_K:(1+s5)^((p+1)/4)=im^j.val*(1+im):=by
   have h:=congr_arg φ hj_fp2;rw [E0.qbl] at h
   simpa [s5,im,map_pow,map_mul,map_add,map_one] using h
 let pw:K[X]:=X^4-C (1+s5)
 have hv:pw.degree≠0:=by
   have hd:pw.natDegree=4:=by
     dsimp [pw];rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt]
     · exact natDegree_X_pow 4
     · rw [natDegree_X_pow,natDegree_neg,natDegree_C];norm_num
   have hne:pw≠0:=fun h0=>by rw [h0,natDegree_zero] at hd; norm_num at hd
   rw [degree_eq_natDegree hne,hd];decide
 obtain ⟨w,hw_root⟩:=IsAlgClosed.exists_root pw hv
 have hw4:w^4=1+s5:=by
   have:w^4-(1+s5)=0:=by simpa [pw,IsRoot] using hw_root
   exact sub_eq_zero.mp this
 have hk:w≠0:=by
   intro hw0
   rw [hw0,zero_pow (by decide:4≠0)] at hw4
   have h4:(4:K)=0:=by
     have hs5m:s5 = -1:=by linear_combination -hw4
     have hsq1:s5^2=1:=by rw [hs5m]; ring
     linear_combination -hs5+hsq1
   have h22:(2:K)*2=0:=by linear_combination h4
   exact mul_ne_zero h2 h2 h22
 let s:K:=(1+im)/w;have hws:w*s=1+im:=mul_div_cancel₀ (1+im) hk
 have hs4:s^4=1-s5:=by
   have h1p4:(1+im)^4 = -4:=by
     have h1p2:(1+im)^2=2*im:=by linear_combination him
     calc (1+im)^4=((1+im)^2)^2:=by ring
       _=(2*im)^2:=by rw [h1p2]
       _ = -4:=by linear_combination 4*him
   have hmul:w^4*s^4=w^4*(1-s5):=by
     calc w^4*s^4=(w*s)^4:=(mul_pow w s 4).symm
       _=(1+im)^4:=by rw [hws]
       _ = -4:=h1p4
       _=(1+s5)*(1-s5):=by linear_combination hs5
       _=w^4*(1-s5):=by rw [hw4]
   exact mul_left_cancel₀ (pow_ne_zero 4 hk) hmul
 have hw_p:w^p=im^j.val*s:=by
   apply mul_left_cancel₀ hk
   calc w*w^p=w^(p+1):=by rw [pow_succ']
     _=w^(4*((p+1)/4)):=by rw [E0.qbW hp20]
     _=(w^4)^((p+1)/4):=by rw [pow_mul]
     _=(1+s5)^((p+1)/4):=by rw [hw4]
     _=im^j.val*(1+im):=hj_K
     _=im^j.val*(w*s):=by rw [hws]
     _=w*(im^j.val*s):=by ring
 have hE:(QC.Q s5 w).degree≠0:=by
   have hd:(QC.Q s5 w).natDegree=4:=QC.qcl s5 w
   have hne:QC.Q s5 w≠0:=fun h0=>by
     rw [h0,natDegree_zero] at hd; norm_num at hd
   rw [degree_eq_natDegree hne,hd];decide
 obtain ⟨u0,hu0_root⟩:=IsAlgClosed.exists_root (QC.Q s5 w) hE;have hu0:(QC.Q s5 w).eval u0=0:=hu0_root;obtain ⟨Y0,hP⟩:=RE.ul h2 hB hD ((1+im)*u0)
 let P:(RE.curveAB K (4*(1+im)) (2*im*(2-s5))).toAffine.Point :=
   .some ((1+im)*u0) Y0 hP
 have h8P:(8 : ℤ)•P=0:=vF D hw4 hu0 hP
 have hw:(QC.Q (-s5) (im^j.val*s)).eval (u0^p)=0 :=
   vU hy hw_p hu0
 let frob:=RE.qa2 hAp hBp;have h9:=RE.qbF hp2 hAp hBp;have hg:=RE.qck h2 hB hD hp2 hAp hBp
 have hh : ∃ (Yf:K) (hfN:_),frob P = .some ((1-im)*u0^p) Yf hfN:=by
   have h1p_p:(1+im)^p=1-im:=by
     calc (1+im)^p=frobenius K p (1+im):=(frobenius_def p _).symm
       _=1+im^p:=by rw [map_add,map_one,frobenius_def]
       _=1-im:=by rw [hr]; ring
   have hXp:((1+im)*u0)^p=(1-im)*u0^p:=by
     rw [mul_pow,h1p_p]
   exact ⟨Y0^p,RE.uc (h1:=_) rfl hXp rfl⟩
 let psi:=D.phi2Sig.comp frob;have hz:=wX D;have h8:=wT D
 have hm:RE.ta (4*(1+im)) (2*im*(2-s5)) psi :=
   RE.tp h2 hB hD hB' hD' hB hD
     (RE.uB h8) h9
 have ho:RE.deg psi=2*p:=by
   rw [RE.qaZ h2 hB hD hB' hD' hB hD (RE.uB h8) h9,RE.tz h2 hB' hD' h8,hg]
 have hf:psi.comp D.iota=D.iota.comp psi:=by
   ext R
   have h1:=congr_arg (fun F:_ →+ _=>F R) D.frob_comp_iota;have h2c:=congr_arg (fun F:_ →+ _=>F (frob R)) D.phi2Sig_comp_iotaSig;change D.phi2Sig (frob (D.iota R))=D.iota (D.phi2Sig (frob R));change frob (D.iota R)=D.iotaSig (frob R) at h1;change D.phi2Sig (D.iotaSig (frob R))=D.iota (D.phi2Sig (frob R)) at h2c;rw [h1,h2c]
 obtain ⟨x',y',hrep',hpsi_lin⟩ :=
   RE.qbd h2 hB hD hB' hD'
     hz h8 D.phi2Sig_comp_phi2
     (vE D) (vJ D) (vL D)
     (vN D)
     hm ho hf
 obtain ⟨hx',hy'⟩:=QC.qaL hp hxy hrep'
 obtain ⟨_,_,h3frob⟩ :=
   RE.tM h2 hB hD hB' hD'
     hz D.phi2Sig_comp_phi2 h9 D.etaHat_rat D.eta_comp_etaHat
     (vE D) D.iota_comp_iota D.etaHat_comp_phi2 hA hrep' hpsi_lin
 set a : ℤ := (x'+5*y')/2;set b : ℤ := (y'-x')/2
 have hx:(8 : ℤ)•frob P=0:=by rw [← map_zsmul,h8P,map_zero]
 have hu:(8 : ℤ)•D.eta P=0:=by rw [← map_zsmul,h8P,map_zero]
 have hc :
     frob P=QC.uC D.iotaSig (3*a,3*b) (D.eta P):=by
   have h3P:=congr_arg (fun F:_ →+ _=>F P) h3frob;change (3 : ℤ)•frob P=D.eta (a•P+b•D.iota P) at h3P;have ht:=congr_arg (fun F:_ →+ _=>F P) D.eta_comp_iota;change D.eta (D.iota P)=D.iotaSig (D.eta P) at ht;rw [map_add,map_zsmul,map_zsmul,ht] at h3P
   have hF:(9 : ℤ)•frob P=frob P:=by
     calc (9 : ℤ)•frob P=(8+1 : ℤ)•frob P:=by norm_num
       _=(8 : ℤ)•frob P+(1 : ℤ)•frob P:=add_zsmul (frob P) 8 1
       _=frob P:=by rw [hx,zero_add,one_zsmul]
   calc frob P=(9 : ℤ)•frob P:=hF.symm
     _=(3 : ℤ)•((3 : ℤ)•frob P):=by rw [← mul_zsmul]; norm_num
     _=(3 : ℤ)•(a•D.eta P+b•D.iotaSig (D.eta P)):=by rw [h3P]
     _=(3*a)•D.eta P+(3*b)•D.iotaSig (D.eta P):=by
         rw [smul_add,← mul_zsmul,← mul_zsmul]
     _=QC.uC D.iotaSig (3*a,3*b) (D.eta P):=rfl
 obtain ⟨_,_,sg,e1,e2,hsg,hc1,hc2,hiff⟩ :=
   QC.qaw hp20 hxy hx' hy'
 let prod:=QC.qaA
   (QC.th (0,1) e1.val) (QC.th (-2,1) e2.val)
 have h6 : ∀ R,D.iotaSig (D.iotaSig R)=(-5 : ℤ)•R:=fun R =>
   congr_arg (fun F:_ →+ _=>F R) D.iotaSig_comp_iotaSig
 have hs:QC.uC D.iotaSig (0,1)=fun R=>D.iotaSig R:=by
   funext R; simp [QC.uC]
 have hi:QC.uC D.iotaSig (-2,1)=fun R=>D.eta (D.etaSig R):=by
   funext R
   have h:=congr_arg (fun F:_ →+ _=>F R) D.eta_comp_etaSig
   simpa [QC.uC] using h.symm
 have hb :
     frob P=sg•(D.iotaSig^[e1.val] ((fun R=>D.eta (D.etaSig R))^[e2.val] (D.eta P))):=by
   have heq8:QC.uC D.iotaSig (3*a,3*b) (D.eta P) =
       QC.uC D.iotaSig (sg*prod.1,sg*prod.2) (D.eta P) :=
     QC.qbm D.iotaSig hu
       (u:=(3*a,3*b)) (v:=(sg*prod.1,sg*prod.2)) hc1 hc2
   rw [hc,heq8]
   have hsmul:QC.uC D.iotaSig (sg*prod.1,sg*prod.2) (D.eta P) =
       sg•QC.uC D.iotaSig prod (D.eta P):=by
     simp only [QC.uC,smul_add,mul_zsmul]
   rw [hsmul,QC.qbA D.iotaSig h6,QC.qbz D.iotaSig h6,QC.qbz D.iotaSig h6,hs,hi]
 have hj:D.eta P≠0 :=
   wW D h8P (Affine.Point.some_ne_zero hP)
 obtain ⟨hdenA,Yeta,hetaN,hetaEq⟩:=D.eta_norm_eval u0 Y0 hP hj
 have hC:(QC.Q (-s5) s).eval
     ((QC.etaNum s5 im).eval u0/(QC.etaDen s5 im).eval u0)=0 :=
   QC.qbc s5 im w s hs5 him hw4 hws hs4 h2 u0 hdenA hu0
 obtain ⟨h8_e2,v_e2,Y_e2,h_e2,hEq_e2,hQ_e2⟩ :=
   vK D hw4 hws hs4 hu ⟨_,Yeta,hetaN,hetaEq,hC⟩ e2.val
 have hl:(im^e2.val*s)^4=1-s5:=by
   have him4:im^4=1:=by
     calc im^4=(im^2)^2:=by ring
       _=(-1)^2:=by rw [him]
       _=1:=by ring
   rw [mul_pow,← pow_mul,mul_comm e2.val 4,pow_mul,him4,one_pow,one_mul,hs4]
 obtain ⟨_,v_fin,Y_fin,h_fin,hEq_fin,hQ_fin⟩ :=
   vP D hl h8_e2 ⟨v_e2,Y_e2,h_e2,hEq_e2,hQ_e2⟩ e1.val
 have he : ∃ (Y_it:K) (h_it:_),frob P = .some ((1-im)*v_fin) Y_it h_it:=by
   rw [hb,hEq_fin]
   rcases hsg with rfl | rfl
   · exact ⟨Y_fin,h_fin,one_zsmul _⟩
   · rw [neg_one_zsmul,Affine.Point.neg_some];exact ⟨_,_,rfl⟩
 obtain ⟨Yf,hfN,hEqF⟩:=hh;obtain ⟨Y_it,h_it,hEqIt⟩:=he
 have hx_eq:(1-im)*u0^p=(1-im)*v_fin :=
   (Affine.Point.some.inj (hEqF.symm.trans hEqIt)).1
 have hv_eq:u0^p=v_fin:=mul_left_cancel₀ h1m hx_eq;rw [← hv_eq] at hQ_fin
 have hq:j=e2 :=
   QC.qax s5 im s hs5 him hs4 h2 j e2 (u0^p) hw hQ_fin
 rw [hj_fp2,vM,hq];unfold E0.tu;simp only [hiff]
theorem qbU
  (mkCM : ∀ (p : ℕ) [Fact p.Prime],3 < p → ∀ (hp20:p % 20=3\/p % 20=7),∀ (x y : ℤ),2*(p : ℤ)=x^2+5*y^2 →
   letI:Fact (p % 4=3):=⟨E0.uN hp20⟩
   letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
   let K:=AlgebraicClosure (E0.Fp2 p)
   letI:DecidableEq K:=Classical.decEq K
   letI:CharP K p :=
    (Algebra.charP_iff (E0.Fp2 p) K p).mp inferInstance
   let φ : E0.Fp2 p →+* K:=algebraMap (E0.Fp2 p) K;let s5:K := φ (E0.s5 p x y);let im:K := φ (E0.Fp2.I (p:=p))
   ∀ (hs5:s5^2=5) (him:im^2 = -1)
    (h2:(2:K)≠0) (h3:(3:K)≠0) (h5:(5:K)≠0)
    (hAp:(4*(1+im))^p=4*(1-im))
    (hBp:(2*im*(2-s5))^p = -2*im*(2+s5)),CMData s5 im hs5 him h2 h3 h5 hAp hBp) :
  ∀ (p : ℕ),p.Prime->(p % 20=3\/p % 20=7) →
   ∀ (x y : ℤ),2*(p : ℤ)=x^2+5*y^2 →
    let k:=(p+1)/4
    if (y ≡ ((p : ℤ)-1)/2 [ZMOD 8]\/y ≡ -(((p : ℤ)-1)/2) [ZMOD 8]) then
     OMA.S_mse_453864.lucas k ≡ (-2 : ℤ)^k [ZMOD (p : ℤ)]
    else
     OMA.S_mse_453864.lucas k ≡ -((-2 : ℤ)^k) [ZMOD (p : ℤ)] :=
 E0.qb9 fun p _ hp3 hp20 x y hxy =>
  qbj hp3 hp20 hxy (mkCM p hp3 hp20 x y hxy)
end
end MA
namespace MW
open Polynomial WeierstrassCurve
noncomputable section
lemma vZ {K:Type*} [Field K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0):CM.eta_sμ s5 im≠0:=fun h0 =>
 CM.un hs5 him h3 (by
  have hs:=CM.tf hs5 him h2;rw [h0,zero_pow two_ne_zero] at hs
  exact hs.symm)
lemma vY {K:Type*} [Field K] {s5 im:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0):CM.uR s5 im≠0:=fun h0 =>
 CM.uw hs5 him h3 (by
  have hs:=CM.tE hs5 him h2;rw [h0,zero_pow two_ne_zero] at hs
  exact hs.symm)
lemma qc8 {K:Type*} [Field K] [DecidableEq K] {s5 im y:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (h:(CM.E s5 im).toAffine.Nonsingular (CM.eta_x₀ s5 im) y):CM.eta hs5 him h2 h3 (.some (CM.eta_x₀ s5 im) y h)=0 :=
 dif_pos rfl
lemma vW {K:Type*} [Field K] [DecidableEq K] {s5 im y:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (h:(CM.Esig s5 im).toAffine.Nonsingular (CM.etaSig_x₀ s5 im) y):CM.etaSig hs5 him h2 h3 (.some (CM.etaSig_x₀ s5 im) y h)=0 :=
 dif_pos rfl
lemma vX {K:Type*} [Field K] [DecidableEq K] {s5 im u Y:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (h:(CM.E s5 im).toAffine.Nonsingular ((1+im)*u) Y) (hne:CM.eta hs5 him h2 h3 (.some ((1+im)*u) Y h)≠0):(QC.etaDen s5 im).eval u≠0:=by
 intro h0
 have hsq:(6*u+7-3*s5+3*im-im*s5)^2 =
   4*(QC.etaDen s5 im).eval u:=by
  simp only [QC.etaDen,eval_add,eval_mul,eval_pow,eval_C,eval_X];ring_nf;rw [hs5,him];ring
 rw [h0,mul_zero] at hsq;have hlin:6*u+7-3*s5+3*im-im*s5=0:=sq_eq_zero_iff.mp hsq
 have hx:(1+im)*u=CM.eta_x₀ s5 im:=by
  have h6:(6:K)≠0:=by
   have:(6:K)=2*3:=by norm_num
   rw [this]; exact mul_ne_zero h2 h3
  have h1:(1+im)*u-CM.eta_x₀ s5 im =
    (1+im)*(6*u+7-3*s5+3*im-im*s5)/6:=by
   simp only [CM.eta_x₀];field_simp [h2,h3,h6];ring_nf;rw [him];ring
  rw [hlin,mul_zero,zero_div] at h1;exact sub_eq_zero.mp h1
 apply hne
 have hpt:Affine.Point.some ((1+im)*u) Y h =
   Affine.Point.some (CM.eta_x₀ s5 im) Y (hx ▸ h):=by
  rw [Affine.Point.some.injEq];exact ⟨hx,rfl⟩
 rw [hpt];exact qc8 hs5 him h2 h3 (hx ▸ h)
lemma vV {K:Type*} [Field K] [DecidableEq K] {s5 im v Y:K} (hs5:s5^2=5) (him:im^2 = -1) (h2:(2:K)≠0) (h3:(3:K)≠0) (h:(CM.Esig s5 im).toAffine.Nonsingular ((1-im)*v) Y) (hne:CM.etaSig hs5 him h2 h3 (.some ((1-im)*v) Y h)≠0):(QC.etaDen (-s5) (-im)).eval v≠0:=by
 intro h0
 have hsq:(6*v+7+3*s5-3*im-im*s5)^2 =
   4*(QC.etaDen (-s5) (-im)).eval v:=by
  simp only [QC.etaDen,eval_add,eval_mul,eval_pow,eval_C,eval_X];ring_nf;rw [hs5,him];ring
 rw [h0,mul_zero] at hsq;have hlin:6*v+7+3*s5-3*im-im*s5=0:=sq_eq_zero_iff.mp hsq
 have hx:(1-im)*v=CM.etaSig_x₀ s5 im:=by
  have h6:(6:K)≠0:=by
   have:(6:K)=2*3:=by norm_num
   rw [this]; exact mul_ne_zero h2 h3
  have h1:(1-im)*v-CM.etaSig_x₀ s5 im =
    (1-im)*(6*v+7+3*s5-3*im-im*s5)/6:=by
   simp only [CM.etaSig_x₀];field_simp [h2,h3,h6];ring_nf;rw [him];ring
  rw [hlin,mul_zero,zero_div] at h1;exact sub_eq_zero.mp h1
 apply hne
 have hpt:Affine.Point.some ((1-im)*v) Y h =
   Affine.Point.some (CM.etaSig_x₀ s5 im) Y (hx ▸ h):=by
  rw [Affine.Point.some.injEq];exact ⟨hx,rfl⟩
 rw [hpt];exact vW hs5 him h2 h3 (hx ▸ h)
def qcC {K:Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
   {p : ℕ} [CharP K p] [Fact p.Prime]
   {s5 im:K}
   (hs5:s5^2=5) (him:im^2 = -1)
   (h2:(2:K)≠0) (h3:(3:K)≠0) (h5:(5:K)≠0)
   (hAp:(4*(1+im))^p=4*(1-im))
   (hBp:(2*im*(2-s5))^p = -2*im*(2+s5)) :
   MA.CMData s5 im hs5 him h2 h3 h5 hAp hBp where
 phi2:=CM.phi2 hs5 him h2
 phi2Sig:=CM.phi2Sig hs5 him h2
 eta:=CM.eta hs5 him h2 h3
 etaSig:=CM.etaSig hs5 him h2 h3
 etaHat:=CM.etaHat hs5 him h2 h3
 iota:=CM.iota hs5 him h2 h3
 iotaSig:=CM.iotaSig hs5 him h2 h3
 phi2_some_ne:=fun X Y h hX=>by
   have hres:=CM.phi2_some_ne hs5 him h2 h hX
   have hYeq:Y*CM.iso2S (2*im*(2-s5)) ((-1+im)/4) X =
       ((-1+im)/4)*Y*(1-2*im*(2-s5)/X^2):=by
     simp only [CM.iso2S]; ring
   exact RE.uc _ hres rfl hYeq
 phi2Sig_some_ne:=fun X Y h hX=>by
   have hres:=CM.phi2Sig_some_ne hs5 him h2 h hX
   have hYeq:Y*CM.iso2S (-2*im*(2+s5)) ((-1-im)/4) X =
       ((-1-im)/4)*Y*(1-(-2*im*(2+s5))/X^2):=by
     simp only [CM.iso2S]; ring
   exact RE.uc _ hres rfl hYeq
 eta_rat:=Or.inr
   ⟨CM.qaS (4*(1+im)) (2*im*(2-s5)) (CM.eta_x₀ s5 im),CM.tK (CM.eta_x₀ s5 im) (CM.eta_μ s5 im),CM.qaT (4*(1+im)) (2*im*(2-s5)) (CM.eta_x₀ s5 im),CM.qak (CM.eta_x₀ s5 im) (CM.eta_μ s5 im)
      (CM.eta_sμ s5 im),CM.qaB (CM.un hs5 him h3),CM.qaC (CM.un hs5 him h3)
      (vZ hs5 him h2 h3),fun X Y h hq _=>CM.qb4 h2
      (CM.E_B_ne_zero hs5 him h2) (CM.E_disc_ne_zero hs5 him h2)
      (CM.Esig_B_ne_zero hs5 him h2) (CM.Esig_disc_ne_zero hs5 him h2)
      (CM.uH hs5 him h2 h3) (CM.uZ hs5 him h2 h3)
      (CM.un hs5 him h3) (CM.tf hs5 him h2)
      (CM.tI hs5 him h3) (CM.qau hs5 him h2 h3)
      (CM.qat hs5 him h2 h3) h hq⟩
 etaHat_rat:=Or.inr
   ⟨CM.qaS (4*(1-im)) (-2*im*(2+s5)) (CM.ud s5 im),CM.tK (CM.ud s5 im) (CM.us s5 im),CM.qaT (4*(1-im)) (-2*im*(2+s5)) (CM.ud s5 im),CM.qak (CM.ud s5 im) (CM.us s5 im)
      (CM.uR s5 im),CM.qaB (CM.uw hs5 him h3),CM.qaC (CM.uw hs5 him h3)
      (vY hs5 him h2 h3),fun X Y h hq _=>CM.qb4 h2
      (CM.Esig_B_ne_zero hs5 him h2) (CM.Esig_disc_ne_zero hs5 him h2)
      (CM.E_B_ne_zero hs5 him h2) (CM.E_disc_ne_zero hs5 him h2)
      (CM.uX hs5 him h2 h3) (CM.ty hs5 him h2 h3)
      (CM.uw hs5 him h3) (CM.tE hs5 him h2)
      (CM.qa5 hs5 him h3) (CM.qaI hs5 him h2 h3)
      (CM.qaH hs5 him h2 h3) h hq⟩
 iota_def:=rfl
 phi2Sig_comp_phi2:=CM.phi2Sig_comp_phi2 hs5 him h2
 etaHat_comp_eta:=CM.etaHat_comp_eta hs5 him h2 h3
 eta_comp_etaHat:=CM.eta_comp_etaHat hs5 him h2 h3
 etaHat_comp_phi2:=CM.etaHat_comp_phi2 hs5 him h2 h3 h5
 iota_comp_iota:=CM.iota_comp_iota hs5 him h2 h3 h5
 iotaSig_comp_iotaSig:=CM.iotaSig_comp_iotaSig hs5 him h2 h3 h5
 phi2Sig_comp_iotaSig:=CM.phi2Sig_comp_iotaSig hs5 him h2 h3
 eta_comp_iota:=CM.eta_comp_iota hs5 him h2 h3
 eta_comp_etaSig:=CM.eta_comp_etaSig hs5 him h2 h3 h5
 eta_pt00:=fun _ _ =>
   CM.qb5 h2
     (CM.E_B_ne_zero hs5 him h2) (CM.E_disc_ne_zero hs5 him h2)
     (CM.Esig_B_ne_zero hs5 him h2) (CM.Esig_disc_ne_zero hs5 him h2)
     (CM.uH hs5 him h2 h3) (CM.uZ hs5 him h2 h3)
     (CM.un hs5 him h3) (CM.tf hs5 him h2)
     (CM.tI hs5 him h3) (CM.qau hs5 him h2 h3)
     (CM.qat hs5 him h2 h3)
 frob_comp_iota:=by
   have h4:(4:K)≠0:=by
     have:(4:K)=2^2:=by norm_num
     rw [this]; exact pow_ne_zero 2 h2
   have hAp':(4*(1+im))^p=4*(1+im^p):=by
     change frobenius K p (4*(1+im))=_;simp only [map_mul,map_add,map_one,map_ofNat,frobenius_def]
   have himp:(frobenius K p) im = -im:=by
     rw [frobenius_def];have h1:1+im^p=1-im:=mul_left_cancel₀ h4 (hAp'.symm.trans hAp);linear_combination h1
   have hBp':(2*im*(2-s5))^p = -2*im*(2-s5^p):=by
     change frobenius K p (2*im*(2-s5))=_;simp only [map_mul,map_sub,map_ofNat,himp,frobenius_def];ring
   have hs5p:(frobenius K p) s5 = -s5:=by
     rw [frobenius_def]
     have h2im:(-2*im:K)≠0 :=
       mul_ne_zero (neg_ne_zero.mpr h2) (CE.qas him)
     have h2s:2-s5^p=2+s5:=mul_left_cancel₀ h2im (hBp'.symm.trans hBp);linear_combination -h2s
   have hb : ∀ (Q:(CM.E s5 im).toAffine.Point),RE.qa2 hAp hBp Q =
         CM.uP s5 im
           (CM.EMap (frobenius K p) hs5p himp Q):=by
     intro Q
     cases Q with
     | zero=>rfl
     | some x y h=>rfl
   ext P
   let Q:(CM.E s5 im).toAffine.Point:=P
   have hL:RE.qa2 hAp hBp (CM.iota hs5 him h2 h3 Q) =
       CM.uP s5 im
         (CM.EMap (frobenius K p) hs5p himp (CM.iota hs5 him h2 h3 Q)) :=
     hb (CM.iota hs5 him h2 h3 Q)
   have hR:RE.qa2 hAp hBp Q =
       CM.uP s5 im
         (CM.EMap (frobenius K p) hs5p himp Q):=hb Q
   have hnat:CM.EMap (frobenius K p) hs5p himp (CM.iota hs5 him h2 h3 Q) =
       CM.iota (CM.uj hs5) (CM.uf him) h2 h3
         (CM.EMap (frobenius K p) hs5p himp Q) :=
     DFunLike.congr_fun
       (CM.qc2 (frobenius K p) hs5p himp hs5 him h2 h3 (CM.uj hs5) (CM.uf him) h2 h3) Q
   have hconj:CM.iotaSig hs5 him h2 h3
         (CM.uP s5 im (CM.EMap (frobenius K p) hs5p himp Q)) =
       CM.uP s5 im
         (CM.iota (CM.uj hs5) (CM.uf him) h2 h3
           (CM.ur s5 im
             (CM.uP s5 im (CM.EMap (frobenius K p) hs5p himp Q)))) :=
     DFunLike.congr_fun (CM.qa8 hs5 him h2 h3)
       (CM.uP s5 im (CM.EMap (frobenius K p) hs5p himp Q))
   have hinv:CM.ur s5 im
         (CM.uP s5 im (CM.EMap (frobenius K p) hs5p himp Q)) =
       CM.EMap (frobenius K p) hs5p himp Q :=
     DFunLike.congr_fun (CM.qar s5 im)
       (CM.EMap (frobenius K p) hs5p himp Q)
   exact hL.trans ((congrArg (CM.uP s5 im) hnat).trans ((congrArg (CM.uP s5 im) (congrArg (CM.iota (CM.uj hs5) (CM.uf him) h2 h3) hinv.symm)).trans (hconj.symm.trans (congrArg (CM.iotaSig hs5 him h2 h3) hR.symm))))
 eta_norm_eval:=fun u Y h hne=>by
   have hden:=vX hs5 him h2 h3 h hne;have hx:=CE.tD hs5 him h2 h3 hden;have hres:=CM.qaa hs5 him h2 h3 h hx;have hXeq:=CE.qbo hs5 him h2 h3 hden;exact ⟨hden,_,RE.uc _ hres hXeq rfl⟩
 etaSig_norm_eval:=fun v Y h hne=>by
   have hden:=vV hs5 him h2 h3 h hne;have hx:=CE.tt hs5 him h2 h3 hden;have hres:=CM.tv hs5 him h2 h3 h hx;have hXeq:=CE.qaR hs5 him h2 h3 hden;exact ⟨hden,_,RE.uc _ hres hXeq rfl⟩
 iotaSig_norm_eval:=fun v Y h h8 _=>by
   have ha :
       CM.phi2 hs5 him h2
         (CE.qaM (4*(1+im)) (2*im*(2-s5))
           (CE.E_B_ne_zero hs5 him h2))=0 :=
     CM.qcf h2
       (CM.E_B_ne_zero hs5 him h2) (CM.E_disc_ne_zero hs5 him h2)
       (CM.Esig_B_ne_zero hs5 him h2) (CM.Esig_disc_ne_zero hs5 him h2)
       _ _ _ _
   have h9 :
       ∀ (u' y:K) (h':(CE.E s5 im).toAffine.Nonsingular ((1+im)*u') y),u'≠0 →
         ∃ h'',CM.phi2 hs5 him h2 (.some ((1+im)*u') y h') =
           .some ((1-im)*(-(u'^2+4*u'+(2-s5))/(2*u')))
             (y*CE.qap s5 im u') h'':=fun u' y h' hu'=>by
     have hx:(1+im)*u'≠0 :=
       mul_ne_zero (CE.tn him h2) hu'
     have hres:=CM.phi2_some_ne hs5 him h2 h' hx;exact RE.uc _ hres
       (CE.qbZ him h2 hu')
       (congr_arg (y * ·) (CE.qbk him h2 hu'))
   have h6 :
       CM.etaSig hs5 him h2 h3
         (CE.qaM (4*(1-im)) (-2*im*(2+s5)) (CE.Esig_B_ne_zero hs5 him h2)) =
         CE.qaM (4*(1+im)) (2*im*(2-s5))
           (CE.E_B_ne_zero hs5 him h2) :=
     CM.qb5 h2
       (CM.Esig_B_ne_zero hs5 him h2) (CM.Esig_disc_ne_zero hs5 him h2)
       (CM.E_B_ne_zero hs5 him h2) (CM.E_disc_ne_zero hs5 him h2)
       (CM.tj hs5 him h2 h3)
       (CM.tx hs5 him h2 h3)
       (CM.ts hs5 him h3) (CM.qa3 hs5 him h2)
       (CM.qa4 hs5 him h3) (CM.qaG hs5 him h2 h3)
       (CM.qaF hs5 him h2 h3)
   have h0 :
       ∀ (v' y:K) (h':(CE.Esig s5 im).toAffine.Nonsingular ((1-im)*v') y),(CE.etaDen (-s5) (-im)).eval v'≠0 →
         ∃ h'',CM.etaSig hs5 him h2 h3 (.some ((1-im)*v') y h') =
           .some ((1+im)*((CE.etaNum (-s5) (-im)).eval v'/(CE.etaDen (-s5) (-im)).eval v'))
             (y*CE.uY s5 im v') h'':=fun v' y h' hd=>by
     have hx:=CE.tt hs5 him h2 h3 hd;have hres:=CM.tv hs5 him h2 h3 h' hx;exact RE.uc _ hres
       (CE.qaR hs5 him h2 h3 hd)
       (congr_arg (y * ·) (CE.qaK hs5 him h2 h3 hd))
   obtain ⟨_,hiD,hres⟩:=CE.qaq hs5 him h2 h3 h5
     rfl (CM.iotaSig_comp_iotaSig hs5 him h2 h3 h5)
     (CM.eta_comp_etaSig hs5 him h2 h3 h5)
     ha h9 h6
     (fun y h'=>vW hs5 him h2 h3 h')
     h0 h h8
   exact ⟨hiD,hres⟩
end
end MW
theorem OMA.solution : type_of% @OMA.S_mse_453864.main :=
 MA.qbU fun p hp _ hp20 _ _ _ hs5 him h2 h3 h5 hAp hBp =>
  letI:Fact p.Prime:=hp
  letI:Fact (p % 4=3):=⟨E0.uN hp20⟩
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  letI:DecidableEq (AlgebraicClosure (E0.Fp2 p)):=Classical.decEq _
  letI:CharP (AlgebraicClosure (E0.Fp2 p)) p :=
   (Algebra.charP_iff (E0.Fp2 p) _ p).mp inferInstance
  MW.qcC hs5 him h2 h3 h5 hAp hBp
